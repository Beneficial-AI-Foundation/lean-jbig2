import JBIG2.Text
import JBIG2.Generic
import JBIG2.Mmr
import JBIG2Spec.SymbolDict

/-!
# The fast symbol dictionary decoder (T.88 6.5)

Plan.md §4 (C9), §5.2 "Symbol dictionaries and text regions", §6 (performance). T.88
(08/2018) 6.5: the decoding procedure (6.5.5), height class delta height (6.5.6), delta width
(6.5.7), the symbol bitmap (6.5.8: direct 6.5.8.1, refinement/aggregate 6.5.8.2), the height
class collective bitmap (6.5.9) and the exported symbols (6.5.10). **Secondary-source caveat:**
no T.88 text has been read in this project (`docs/standard.md` §1); the procedure is the
specification's (`JBIG2.Spec.SymbolDict`, `JBIG2Spec/SymbolDict.lean`, after SerenityOS,
jbig2dec and hayro — see its module doc, which also lists the strictness choices followed here).

## Shape: the specification, step for step

Every function of the specification's procedure has a namesake here with the same recursion,
the same fuel, the same order of decoding calls and the same strictness (task 5.8 relates
them one to one), working in `Except Error` and failing exactly where the specification
returns `none`:

| `JBIG2.Spec.SymbolDict` | here |
|---|---|
| `Params` (`List` symbols), `Params.ofHeader` | `Params` (`Array`, plus `limits`), `Params.ofHeader` |
| `Source σ` (`Option`) | `Source σ` (`Except Error`, plus `offset` for error data) |
| `genericParams`, `refineParams`, `aggParams` | same names (packed parameters) |
| `refineOne`, `symbolBitmap` | same names |
| `addSymbol`, `classLoop`, `finishClass` | same names; `prior ++ bs` is **one** `Array` |
| `columns`, `splitColumns` | same names (whole bytes, `Bitmap.setByte`) |
| `nextHeight`, `ceilLog2` | **reused** from the specification |
| `Loop`, `Loop.addClass`, `heightLoop` | same names (`syms` = SDINSYMS ++ SDNEWSYMS) |
| `exportLoop` (flags), `selectExported`, `finish` | `exportLoop` (indices), `finish` |
| `decode`, `arithSource`, `decodeArith` | same names |
| `huffSource`, `huffCollective`, `decodeHuffman` | same names (`BitReader`, `FastTable`) |

The fast components: `IntDecode.decodeIAx`/`decodeIAID` (C3), `Generic.decode` (C6),
`Refine.decode` (C8), `Text.decodeE` / `Text.decodeWith` with `Text.huffSource` (5.3/5.7),
`Mmr.decodeRows` (C7), `Huffman.FastTable.decode` (C4), `Text.huffRefine`.

## Symbols are shared, never copied

A `Bitmap` is a reference-counted `ByteArray`: putting it into an `Array` shares it. The
decoder keeps **one** array `syms` = SDINSYMS ++ the new symbols decoded so far: it starts as
the caller's input array (import: no copy of any bitmap; the first `push` copies the array of
pointers at most once if the caller still holds it), each new symbol is pushed, each
refinement/aggregate reads its reference symbols from it by index, and the aggregate text
region receives it as its SBSYMS. Export (6.5.10) records **indices** into `syms`
(`Result.exportIndices`); `Result.exported` holds the same bitmaps by reference.

## Context layout of the arithmetic decoder (for 5.6 and 5.8)

The state is `ArithState { d : Dec, gb : ByteArray }`. Exactly one of the two bitmap context
sets is used by a dictionary: the generic set GB_stats when SDREFAGG = 0 (direct symbols), the
refinement set GR_stats when SDREFAGG = 1 (refinements and aggregates); the specification
passes the unused one through unchanged.

* **SDREFAGG = 0** (`refineContextCount p = 0`): `d.cx` holds the integer contexts in
  exactly `JBIG2.IntDecode`'s layout (`IAx` kind `t` at `t.offset`, `IAID` at `iaidOffset`,
  `2^SBSYMCODELEN` contexts; `contextsSize p = intContextsSize p.codeLen`). The generic
  contexts live in their own array `gb` (`genericContextCount p` = `2^bits` of SDTEMPLATE).
  `JBIG2.Generic.decode` indexes contexts from 0 and cannot be offset, so for each direct
  symbol the arrays are **swapped**: `Generic.decode` runs on `{ d with cx := gb }`, and
  afterwards the integer array is put back (`{ d' with cx := ints }`, `gb := d'.cx`). Both
  swaps move a pointer; both arrays stay uniquely owned and are updated in place.
* **SDREFAGG = 1** (`R = refineContextCount p`: `2^13` for SDRTEMPLATE 0, `2^10` for 1, 0 if
  invalid): `d.cx` is exactly the layout of `JBIG2.Text` for the aggregate's text region
  parameters (`refine = true`, same SDRTEMPLATE, SBSYMCODELEN = `p.codeLen`): the refinement
  contexts at `[0, R)`, the integer contexts at `R + …` (`IAx` kind `t` at `R + t.offset`,
  `IAID` at `R + iaidOffset`). One-instance refinements run `Refine.decode` on `d` (contexts
  at 0), aggregates run `Text.decodeE` on `d` — the nested text regions share the
  dictionary's integer and refinement contexts, as the specification's `arithSource`. `gb` is
  carried through unchanged.

**How 5.8 relates this to the specification** (`Spec.SymbolDict.ArithState { mq, ints, gb,
gr }`), for SDREFAGG = 0: `d` and `(mq, ints)` by `IntCodeEquiv.LayoutRel start p.codeLen d
mq ints` (base 0 — `call_layout`, `c3_interleaved_rel` and `layoutRel_init` apply as they
are; `LayoutRel` does not constrain bytes past `intContextsSize`), and `gb` with the spec's
`gb` by `MQEquiv.CxRel` (the whole array, as C6's `Rel` needs). A direct symbol: from
`Regs start d mq` and `CxRel gb gbs`, `Rel start { d with cx := gb } mq gbs` holds, C6
(`c6_generic_fast_some`) gives the bitmap and `Rel start d' mq' gbs'`; then `Regs start
{ d' with cx := ints } mq'` and the integer slices are unchanged (`ints` was not touched),
so `LayoutRel` holds again, and `CxRel d'.cx gbs'` relates the new `gb`. The spec's `gr` is
unchanged on both sides (never used). For SDREFAGG = 1 (task 8.2 and later), the layout is
`JBIG2.Text`'s and needs the base-offset `LayoutRel` noted there.

`freshContexts p` / `freshGeneric p` give a dictionary's fresh contexts (E.3.7). Context
retention between dictionaries (7.4.2.1.1 bits 8–9) is the segment layer's (task 5.6): it
passes the retained set as `gb` (SDREFAGG = 0) or as the prefix `[0, R)` of `d.cx`
(SDREFAGG = 1), and keeps the returned one.

## Limits

`Params.limits = none` (the default) is the specification's behaviour: nothing is checked and
bitmaps are allocated unchecked. With `some L` (as `decodeRegion` sets it), before each
allocation: every symbol (SYMWIDTH × HCHEIGHT: direct, refined, aggregate, and in collective
mode each width) against `maxSymbolSide` and `checkBitmapSize`; REFAGGNINST against
`maxTextInstances`; the collective bitmap's area TOTWIDTH · HCHEIGHT against `maxPageArea`
(not its sides: TOTWIDTH may exceed `maxPageSide`; each width and HCHEIGHT is a symbol side);
and the aggregate's refined instances through `Text.Params.refineLimits`. Before each symbol
also the dictionary's **work** (task 6.9): Σ SYMWIDTH · HCHEIGHT over the new symbols so far,
this one included, against `maxWork` (`limitExceeded .work`, `a` = that sum) — the pixels the
dictionary decides (direct, refined, aggregate or collective) and a bound on the bytes of its
symbols; without it a dictionary's work was bounded only by `maxSymbolsPerDict · maxPageArea`
(2⁴⁸ by default). The work is carried through `heightLoop`/`classLoop` (`classWork` per class),
so the check is O(1) per symbol. BMSIZE against the
remaining data is checked always (as the specification). `decodeRegion` /
`decodeRegionHuffman` check first SDNUMNEWSYMS and SDNUMEXSYMS against `maxSymbolsPerDict`,
SDNUMINSYMS + SDNUMNEWSYMS (in `Nat`) against `maxSymbolsTotal`, and SBSYMCODELEN ≤ 63
(where `decodeIAID` equals the specification; `2^SBSYMCODELEN < 2 · total`).

Two structural work limits apply independently of the symbol pixel budget.
`emptyClassLimit numNewSyms` allows one empty height class per new symbol plus
1024 more, checked after the class's collective data. `exportRunLimit total`
includes 1024 extra runs for redundant flag toggles. Exhaustion returns
`limitExceeded .work` with `a` = requested count and `b` = structural bound.

Error details (`malformed`, stage `symbolDict`): `b` = 1 OOB where a value is required (`a` =
the `IAx` kind index), 2 refinement ID out of range (`a` = ID), 3 REFAGGNINST ≤ 0, 4 a symbol
beyond SDNUMNEWSYMS, 5 negative SYMWIDTH, 8 negative HCHEIGHT, 9 bad export run
(`a` = EXINDEX), 10 exported count ≠
SDNUMEXSYMS (`a` = count), 11 generic parameters refused (`a` = SDTEMPLATE), 12 refinement
parameters refused (`a` = SDRTEMPLATE), 13 a procedure the coder does not have (`a` = kind
index, 14 for direct, 15 for collective), 16 negative or OOB BMSIZE. Truncated collective
data: `truncated`. Nested text regions report their own errors (stage `text`).
-/

namespace JBIG2.SymbolDict

open JBIG2.MQ (Dec)
open JBIG2.IntDecode (IAxKind)
open JBIG2.Spec.SymbolDict (ceilLog2 nextHeight emptyClassLimit heightClassFuel exportRunLimit)

/-! ## Parameters -/

/-- The parameters of the symbol dictionary decoding procedure (6.5.2, Table 13), as
`Spec.SymbolDict.Params` with the input symbols in an `Array`, plus the optional limits. -/
structure Params where
  /-- SDHUFF. -/
  huff : Bool
  /-- SDREFAGG. -/
  refAgg : Bool
  /-- SDTEMPLATE. -/
  template : Nat
  /-- SDAT. -/
  atPixels : List ATPixel
  /-- SDRTEMPLATE. -/
  rTemplate : Nat
  /-- SDRAT. -/
  rAtPixels : List ATPixel
  /-- SDINSYMS (shared, never copied). -/
  inputSymbols : Array Bitmap
  /-- SDNUMNEWSYMS. -/
  numNewSyms : Nat
  /-- SDNUMEXSYMS. -/
  numExSyms : Nat
  /-- Limits checked before each allocation (module doc); `none` = as the specification. -/
  limits : Option Limits := none

namespace Params

/-- The specification's parameters: symbols through `Bitmap.toSpec`. -/
def toSpec (p : Params) : Spec.SymbolDict.Params where
  huff := p.huff
  refAgg := p.refAgg
  template := p.template
  atPixels := p.atPixels
  rTemplate := p.rTemplate
  rAtPixels := p.rAtPixels
  inputSymbols := p.inputSymbols.toList.map Bitmap.toSpec
  numNewSyms := p.numNewSyms
  numExSyms := p.numExSyms

/-- The parameters from a parsed symbol dictionary header (7.4.2.1), the input symbols and the
limits. -/
def ofHeader (hd : SymbolDictHeader) (inputs : Array Bitmap) (limits : Option Limits := none) :
    Params where
  huff := hd.flags.huff
  refAgg := hd.flags.refAgg
  template := hd.flags.template
  atPixels := hd.atPixels
  rTemplate := hd.flags.rTemplate
  rAtPixels := hd.refAtPixels
  inputSymbols := inputs
  numNewSyms := hd.numNewSyms
  numExSyms := hd.numExSyms
  limits := limits

/-- SDNUMINSYMS + SDNUMNEWSYMS. -/
def total (p : Params) : Nat := p.inputSymbols.size + p.numNewSyms

/-- SBSYMCODELEN of 6.5.8.2.3: ⌈log₂(SDNUMINSYMS + SDNUMNEWSYMS)⌉. -/
def codeLen (p : Params) : Nat := ceilLog2 p.total

/-- SDHUFF = 1 and SDREFAGG = 0: symbols from collective bitmaps (6.5.9). -/
def collective (p : Params) : Bool := p.huff && !p.refAgg

end Params

/-- Table 16: the generic region parameters of a direct-coded `w × h` symbol (as
`Spec.SymbolDict.genericParams`). -/
def genericParams (p : Params) (w h : Nat) : Generic.Params where
  width := w
  height := h
  gbTemplate := p.template
  ext := false
  tpgdon := false
  atPixels := p.atPixels
  skip := none

/-- Table 18: the refinement parameters of a one-instance refinement (as
`Spec.SymbolDict.refineParams`; the reference is shared). -/
def refineParams (p : Params) (w h : Nat) (ref : Bitmap) (rdx rdy : Int) : Refine.Params where
  width := w
  height := h
  grTemplate := p.rTemplate
  reference := ref
  refDX := rdx
  refDY := rdy
  tpgron := false
  atPixels := p.rAtPixels

/-- Table 17: the text region parameters of an aggregate symbol (as
`Spec.SymbolDict.aggParams`; SBSYMS is the shared symbol array; refined instances checked
against the dictionary's limits). -/
def aggParams (p : Params) (w h n : Nat) (syms : Array Bitmap) : Text.Params where
  width := w
  height := h
  numInstances := n
  logStrips := 0
  refCorner := .topLeft
  transposed := false
  combOp := .or
  defPixel := false
  dsOffset := 0
  refine := true
  rTemplate := p.rTemplate
  rAtPixels := p.rAtPixels
  symbols := syms
  symCodeLen := p.codeLen
  refineLimits := p.limits

/-! ## Limit checks (no-ops when `limits = none`) -/

/-- A `w × h` symbol: both sides against `maxSymbolSide`, then `checkBitmapSize`. -/
def checkSymbol (p : Params) (w h offset : Nat) : Except Error Unit :=
  match p.limits with
  | none => .ok ()
  | some L => do
    L.check .symbolSide w .symbolDict offset
    L.check .symbolSide h .symbolDict offset
    checkBitmapSize L w h .symbolDict offset

/-- The dictionary's work after a symbol (Σ SYMWIDTH · HCHEIGHT over the new symbols so far,
this one included) against `maxWork` (task 6.9). -/
def checkWork (p : Params) (work offset : Nat) : Except Error Unit :=
  match p.limits with
  | none => .ok ()
  | some L => L.check .work work .symbolDict offset

/-- The checks before a `w × h` symbol is decoded when the dictionary's work before it is
`work`: `checkSymbol`, then `checkWork` of `work + w · h`. -/
def checkAdd (p : Params) (work w h offset : Nat) : Except Error Unit := do
  checkSymbol p w h offset
  checkWork p (work + w * h) offset

/-- The work of a height class of height `h` and widths `ws`: Σ w · h. -/
def classWork (h : Nat) (ws : Array Nat) : Nat := ws.foldl (fun a w => a + w * h) 0

/-- REFAGGNINST against `maxTextInstances`. -/
def checkInstances (p : Params) (n offset : Nat) : Except Error Unit :=
  match p.limits with
  | none => .ok ()
  | some L => L.check .textInstances n .symbolDict offset

/-- The `w × h` collective bitmap: its area against `maxPageArea`. Not its sides: it is an
intermediate buffer TOTWIDTH (Σ widths) wide, so its width may well exceed `maxPageSide`
(serenity `bitmap-symbol-symhuff-texthuff-manysyms`: 2359296 px); each cut symbol's width
and HCHEIGHT have already passed `checkSymbol`. -/
def checkCollective (p : Params) (w h offset : Nat) : Except Error Unit :=
  match p.limits with
  | none => .ok ()
  | some L => L.check .pageArea (w * h) .symbolDict offset

/-! ## The decoding back end -/

/-- A fast decoding back end with state `σ` (as `Spec.SymbolDict.Source`, in `Except Error`). -/
structure Source (σ : Type) where
  /-- Decode an integer of this kind: `.ok (none, _)` = OOB. -/
  int : IAxKind → σ → Except Error (Option Int × σ)
  /-- Decode the symbol ID of a one-instance refinement (6.5.8.2.2). -/
  symbolId : σ → Except Error (Nat × σ)
  /-- Decode a direct-coded `w × h` symbol bitmap (6.5.8.1). -/
  direct : Nat → Nat → σ → Except Error (Bitmap × σ)
  /-- Decode a refinement region with these parameters (6.5.8.2.2). -/
  refine : Refine.Params → σ → Except Error (Bitmap × σ)
  /-- Decode an aggregate symbol as a text region with these parameters (Table 17). -/
  aggregate : Text.Params → σ → Except Error (Bitmap × σ)
  /-- Decode the `TOTWIDTH × HCHEIGHT` collective bitmap of a height class (6.5.9). -/
  collective : Nat → Nat → σ → Except Error (Bitmap × σ)
  /-- The byte offset reported in errors. -/
  offset : σ → Nat

/-- An integer that must not be OOB: OOB is an error (`malformed`, `a` = kind index, `b` = 1). -/
@[inline] def Source.value {σ : Type} (src : Source σ) (t : IAxKind) (s : σ) :
    Except Error (Int × σ) :=
  match src.int t s with
  | .ok (some v, s') => .ok (v, s')
  | .ok (none, _) => .error (Error.malformed .symbolDict (src.offset s) t.index 1)
  | .error e => .error e

/-! ## Symbol bitmaps (6.5.8) -/

/-- 6.5.8.2.2 (as `Spec.SymbolDict.refineOne`): ID, RDX, RDY, then the refinement of
`syms[ID]` (an error when ID is out of range: `b` = 2). -/
def refineOne {σ : Type} (p : Params) (src : Source σ) (w h : Nat) (syms : Array Bitmap)
    (s : σ) : Except Error (Bitmap × σ) :=
  match src.symbolId s with
  | .error e => .error e
  | .ok (id, s) =>
    match src.value .iardx s with
    | .error e => .error e
    | .ok (rdx, s) =>
      match src.value .iardy s with
      | .error e => .error e
      | .ok (rdy, s) =>
        match syms[id]? with
        | none => .error (Error.malformed .symbolDict (src.offset s) id 2)
        | some ref => src.refine (refineParams p w h ref rdx rdy) s

/-- 6.5.8 (as `Spec.SymbolDict.symbolBitmap`): direct-coded, or REFAGGNINST then one
refinement (= 1) or an aggregate (> 1; checked against `maxTextInstances` when limited);
REFAGGNINST ≤ 0 is an error (`b` = 3). `syms` = SDINSYMS ++ the new symbols so far. -/
def symbolBitmap {σ : Type} (p : Params) (src : Source σ) (w h : Nat) (syms : Array Bitmap)
    (s : σ) : Except Error (Bitmap × σ) :=
  if p.refAgg then
    match src.value .iaai s with
    | .error e => .error e
    | .ok (n, s) =>
      if n ≤ 0 then .error (Error.malformed .symbolDict (src.offset s) 0 3)
      else if n = 1 then refineOne p src w h syms s
      else
        match checkInstances p n.toNat (src.offset s) with
        | .error e => .error e
        | .ok () => src.aggregate (aggParams p w h n.toNat syms) s
  else src.direct w h s

/-! ## Height classes (6.5.5 step 4) -/

/-- 6.5.5 step 4 c ii–iii (as `Spec.SymbolDict.addSymbol`): the size and the dictionary's
work `work + w · h` are checked (when limited, `checkAdd`), the width recorded and, unless
collective, the bitmap decoded over `syms` and pushed onto it. -/
def addSymbol {σ : Type} (p : Params) (src : Source σ) (h w work : Nat) (ws : Array Nat)
    (syms : Array Bitmap) (s : σ) : Except Error (Array Nat × Array Bitmap × σ) :=
  match checkAdd p work w h (src.offset s) with
  | .error e => .error e
  | .ok () =>
    if p.collective then .ok (ws.push w, syms, s)
    else
      match symbolBitmap p src w h syms s with
      | .error e => .error e
      | .ok (b, s) => .ok (ws.push w, syms.push b, s)

/-- 6.5.5 step 4 c (as `Spec.SymbolDict.classLoop`): the symbols of a height class of height
`h`, `m` symbols still allowed, `symW` = SYMWIDTH, `work` the dictionary's work so far. DW =
OOB ends the class; a further symbol beyond `m` is an error (`b` = 4), a negative SYMWIDTH too
(`b` = 5). -/
def classLoop {σ : Type} (p : Params) (src : Source σ) (h : Nat) :
    Nat → Int → Nat → Array Nat → Array Bitmap → σ →
      Except Error (Array Nat × Array Bitmap × σ)
  | 0, _, _, ws, syms, s =>
    match src.int .iadw s with
    | .ok (none, s) => .ok (ws, syms, s)
    | .ok (some _, s') => .error (Error.malformed .symbolDict (src.offset s') 0 4)
    | .error e => .error e
  | m + 1, symW, work, ws, syms, s =>
    match src.int .iadw s with
    | .error e => .error e
    | .ok (none, s) => .ok (ws, syms, s)
    | .ok (some dw, s) =>
      if symW + dw < 0 then .error (Error.malformed .symbolDict (src.offset s) 0 5) else
      match addSymbol p src h (symW + dw).toNat work ws syms s with
      | .error e => .error e
      | .ok (ws, syms, s) =>
        classLoop p src h m (symW + dw) (work + (symW + dw).toNat * h) ws syms s

/-- 8 pixels of row `y` of `b` starting at pixel `x` (MSB first; 0 outside the bitmap). -/
@[inline] def bitsAt (b : Bitmap) (y x : Nat) : UInt8 :=
  let q := x / 8
  let sh := (x % 8).toUInt16
  let two : UInt16 := ((b.byteAt y q).toUInt16 <<< 8) ||| (b.byteAt y (q + 1)).toUInt16
  ((two <<< sh) >>> 8).toUInt8

/-- Bytes `c … c + n − 1` of row `y` of `out` from `b`'s row `y` at pixel `x`. -/
def columnBytes (b : Bitmap) (x y : Nat) : (c n : Nat) → Bitmap → Bitmap
  | _, 0, out => out
  | c, n + 1, out => columnBytes b x y (c + 1) n (out.setByte y c (bitsAt b y (x + 8 * c)))

/-- Rows `y … y + n − 1` of `out` from `b` at pixel `x`. -/
def columnRows (b : Bitmap) (x : Nat) : (y n : Nat) → Bitmap → Bitmap
  | _, 0, out => out
  | y, n + 1, out => columnRows b x (y + 1) n (columnBytes b x y 0 out.stride out)

-- When every two-byte source window fits, the stride, offset, and shift are
-- constant for the whole symbol. The final cut of a class can include padding
-- or extend beyond the collective bitmap, so retain columnRows for that case.
private abbrev CutBuffer (size : Nat) := { a : ByteArray // a.size = size }

@[inline] private def cutBitmap (out : Bitmap)
    (d : CutBuffer (out.stride * out.height)) : Bitmap :=
  ⟨out.width, out.height, d.val, d.property⟩

@[inline] private def extractByte (a z : UInt8) (sh : UInt16) : UInt8 :=
  ((((a.toUInt16 <<< 8) ||| z.toUInt16) <<< sh) >>> 8).toUInt8

private def copyBytes (src : @& ByteArray) (sh : UInt16) {size : Nat}
    (d : CutBuffer size) (i j n : Nat) (hs : i + n < src.size) (hd : j + n ≤ size) :
    CutBuffer size :=
  match n with
  | 0 => d
  | n + 1 =>
    let v := extractByte (src[i]'(by omega)) (src[i+1]'(by omega)) sh
    let a := d.val.set j v (by rw [d.property]; omega)
    let d' : CutBuffer size := ⟨a, by unfold a; rw [Bitmap.byteArray_size_set, d.property]⟩
    copyBytes src sh d' (i + 1) (j + 1) n (by omega) (by omega)

private def copyRows (src : @& ByteArray) (ss ds q : Nat) (sh : UInt16) (hq : q + ds < ss)
    {size : Nat} (d : CutBuffer size) (y n : Nat)
    (hs : (y + n) * ss ≤ src.size) (hd : (y + n) * ds ≤ size) : CutBuffer size :=
  match n with
  | 0 => d
  | n + 1 =>
    have hrow : y * ss + ss ≤ src.size := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right ss (by omega)) hs
    have hdst : y * ds + ds ≤ size := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right ds (by omega)) hd
    let d' := copyBytes src sh d (y * ss + q) (y * ds) ds (by omega) hdst
    copyRows src ss ds q sh hq d' (y + 1) n
      (by rwa [show y + 1 + n = y + (n + 1) by omega])
      (by rwa [show y + 1 + n = y + (n + 1) by omega])

private theorem completeByte (b : Bitmap) (y c : Nat) (hy : y < b.height)
    (hc : c < b.width / 8) (h : y * b.stride + c < b.data.size) :
    b.byteAt y c = b.data[y * b.stride + c] := by
  have hc' : c < b.stride := by unfold Bitmap.stride Bitmap.strideOf; omega
  rw [Bitmap.byteAt, ite_eq_left (by omega), Bitmap.rowByte, dite_eq_left ⟨hy, hc'⟩]

private theorem copyBytes_eq (b : Bitmap) (x y : Nat) (hy : y < b.height)
    (n c : Nat) (out : Bitmap) (ho : y < out.height) (hc : c + n ≤ out.stride)
    (fit : x / 8 + out.stride < b.width / 8)
    (hs : y * b.stride + (x / 8 + c) + n < b.data.size)
    (hd : y * out.stride + c + n ≤ out.stride * out.height) :
    cutBitmap out (copyBytes b.data (x % 8).toUInt16 ⟨out.data, out.size_eq⟩
      (y * b.stride + (x / 8 + c)) (y * out.stride + c) n hs hd) =
        columnBytes b x y c n out := by
  induction n generalizing c out with
  | zero => rfl
  | succ n ih =>
    let v := bitsAt b y (x + 8 * c)
    have hdst : y * out.stride + c < out.data.size := by
      rw [out.size_eq]; exact Bitmap.index_lt ho (by omega : c < out.stride)
    let a := out.data.set (y * out.stride + c) v hdst
    let out' : Bitmap := ⟨out.width, out.height, a,
      by unfold a; rw [Bitmap.byteArray_size_set]; exact out.size_eq⟩
    have step := ih (c + 1) out' ho (by change c + 1 + n ≤ out.stride; omega)
      fit (by omega) (by change y * out.stride + (c + 1) + n ≤ out.stride * out.height; omega)
    have hbits : v = extractByte (b.data[y * b.stride + (x / 8 + c)]'(by omega))
        (b.data[y * b.stride + (x / 8 + c + 1)]'(by omega)) (x % 8).toUInt16 := by
      unfold v bitsAt
      dsimp only
      rw [show (x + 8 * c) / 8 = x / 8 + c by omega, show (x + 8 * c) % 8 = x % 8 by omega,
        completeByte b y (x / 8 + c) hy (by omega) (by omega),
        completeByte b y (x / 8 + c + 1) hy (by omega) (by omega)]
      rfl
    rw [copyBytes, columnBytes, Bitmap.setByte, dite_eq_left ⟨ho, (by omega : c < out.stride)⟩]
    unfold v at hbits
    simp only [out', a, v, hbits, Nat.add_assoc] at step ⊢
    exact step

private theorem copyRows_eq (b : Bitmap) (x y n : Nat) (out : Bitmap)
    (fit : x / 8 + out.stride < b.width / 8) (hy : y + n ≤ b.height)
    (ho : y + n ≤ out.height)
    (hs : (y + n) * b.stride ≤ b.data.size)
    (hd : (y + n) * out.stride ≤ out.stride * out.height) :
    cutBitmap out (copyRows b.data b.stride out.stride (x / 8) (x % 8).toUInt16
      (by have : b.width / 8 ≤ b.stride := by unfold Bitmap.stride Bitmap.strideOf; omega
          omega)
      ⟨out.data, out.size_eq⟩ y n hs hd) = columnRows b x y n out := by
  induction n generalizing y out with
  | zero => rfl
  | succ n ih =>
    have hsrc : y * b.stride + (x / 8 + 0) + out.stride < b.data.size := by
      have : b.width / 8 ≤ b.stride := by unfold Bitmap.stride Bitmap.strideOf; omega
      rw [b.size_eq, Nat.add_zero, Nat.add_assoc]
      exact Bitmap.index_lt (by omega) (by omega : x / 8 + out.stride < b.stride)
    have hdst : y * out.stride + 0 + out.stride ≤ out.stride * out.height := by
      rw [Nat.add_zero, ← Nat.succ_mul, Nat.mul_comm out.stride]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [copyRows, columnRows, ← copyBytes_eq b x y (by omega) out.stride 0 out (by omega)
      (by omega) fit hsrc hdst]
    simp only [Nat.add_zero]
    generalize copyBytes _ _ _ _ _ _ _ _ = row
    exact ih (y + 1) (cutBitmap out row) fit (by omega)
      (by change y + 1 + n ≤ out.height; omega)
      (by rwa [show y + 1 + n = y + (n + 1) by omega])
      (by rw [show y + 1 + n = y + (n + 1) by omega]; exact hd)

/-- Columns `x … x + w − 1` of `b` (as `Spec.SymbolDict.columns`), a new `w × height` bitmap. -/
def columns (b : Bitmap) (x w : Nat) : Bitmap :=
  let dst := Bitmap.alloc w b.height false
  if h : x / 8 + dst.stride < b.width / 8 then
    have hq : x / 8 + dst.stride < b.stride :=
      Nat.lt_of_lt_of_le h (by unfold Bitmap.stride Bitmap.strideOf; omega)
    cutBitmap dst (copyRows b.data b.stride dst.stride (x / 8) (x % 8).toUInt16 hq
      ⟨dst.data, dst.size_eq⟩ 0 b.height
      (by rw [b.size_eq, Nat.zero_add, Nat.mul_comm]; exact Nat.le_refl _)
      (by rw [Nat.zero_add, Nat.mul_comm]; exact Nat.le_refl _))
  else columnRows b x 0 b.height dst

/-- Direct byte copies and the padded column algorithm agree, including all padding bits. -/
theorem columns_eq (b : Bitmap) (x w : Nat) :
    columns b x w = columnRows b x 0 b.height (Bitmap.alloc w b.height false) := by
  unfold columns
  dsimp only
  split
  · rename_i fit
    exact copyRows_eq b x 0 b.height _ fit (by omega) (by simp) _ _
  · rfl

/-- 6.5.5 step 4 d (as `Spec.SymbolDict.splitColumns`): the collective bitmap cut left to
right by the widths `ws[i …]` (from pixel `x`), pushed onto `syms`. -/
def splitColumns (b : Bitmap) (ws : Array Nat) : (i x n : Nat) → Array Bitmap → Array Bitmap
  | _, _, 0, syms => syms
  | i, x, n + 1, syms =>
    match ws[i]? with
    | none => syms
    | some w => splitColumns b ws (i + 1) (x + w) n (syms.push (columns b x w))

/-- TOTWIDTH: the sum of the widths. -/
def sumWidths (ws : Array Nat) : Nat := ws.foldl (· + ·) 0

/-- 6.5.5 step 4 d (as `Spec.SymbolDict.finishClass`): for a collective class the size is
checked (when limited), the `TOTWIDTH × h` collective bitmap decoded and split onto `syms`;
otherwise `syms` already holds the class's symbols. -/
def finishClass {σ : Type} (p : Params) (src : Source σ) (h : Nat) (ws : Array Nat)
    (syms : Array Bitmap) (s : σ) : Except Error (Array Bitmap × σ) :=
  if p.collective then
    let tot := sumWidths ws
    match checkCollective p tot h (src.offset s) with
    | .error e => .error e
    | .ok () =>
      match src.collective tot h s with
      | .error e => .error e
      | .ok (b, s) => .ok (splitColumns b ws 0 0 ws.size syms, s)
  else .ok (syms, s)

/-- The variables of 6.5.5 between height classes (as `Spec.SymbolDict.Loop`). -/
structure Loop where
  /-- SDINSYMS ++ SDNEWSYMS decoded so far (shared bitmaps). -/
  syms : Array Bitmap
  /-- The decoded (SYMWIDTH, HCHEIGHT) of every new symbol so far. -/
  sizes : Array (Nat × Nat)
  /-- HCHEIGHT. -/
  hcHeight : Nat

/-- The state after a height class of height `h` with widths `ws`, `syms` now holding its
symbols (as `Spec.SymbolDict.Loop.addClass`). -/
def Loop.addClass (st : Loop) (h : Nat) (ws : Array Nat) (syms : Array Bitmap) : Loop :=
  { syms, sizes := st.sizes ++ ws.map (·, h), hcHeight := h }

/-- 6.5.5 step 4 (as `Spec.SymbolDict.heightLoop`): the height classes, `fuel` bounding the
classes, `empties` the classes without symbols still accepted and `work` the dictionary's work
so far (Σ SYMWIDTH · HCHEIGHT, checked against `maxWork` before each symbol when limited). -/
def heightLoop {σ : Type} (p : Params) (src : Source σ) :
    Nat → Nat → Nat → Loop → σ → Except Error (Loop × σ)
  | 0, _, _, st, s =>
    if p.numNewSyms ≤ st.sizes.size then .ok (st, s)
    else
      let bound := heightClassFuel p.numNewSyms
      .error (Error.limitExceeded .work .symbolDict (src.offset s) (bound + 1) bound)
  | fuel + 1, empties, work, st, s =>
    if p.numNewSyms ≤ st.sizes.size then .ok (st, s) else
    match src.value .iadh s with
    | .error e => .error e
    | .ok (dh, s) =>
      match nextHeight st.hcHeight dh with
      | none => .error (Error.malformed .symbolDict (src.offset s) 0 8)
      | some h =>
        match st with
        | ⟨syms, sizes, hc⟩ =>
        match classLoop p src h (p.numNewSyms - sizes.size) 0 work #[] syms s with
        | .error e => .error e
        | .ok (ws, syms, s) =>
          match finishClass p src h ws syms s with
          | .error e => .error e
          | .ok (syms, s) =>
            if ws.size = 0 then
              match empties with
              | 0 =>
                let bound := emptyClassLimit p.numNewSyms
                .error (Error.limitExceeded .work .symbolDict (src.offset s) (bound + 1) bound)
              | e + 1 =>
                heightLoop p src fuel e (work + classWork h ws)
                  (Loop.addClass ⟨#[], sizes, hc⟩ h ws syms) s
            else
              heightLoop p src fuel empties (work + classWork h ws)
                (Loop.addClass ⟨#[], sizes, hc⟩ h ws syms) s

/-! ## Exported symbols (6.5.10) -/

/-- Pushes `i, i + 1, …, i + n − 1`. -/
def pushRange (acc : Array Nat) : (i n : Nat) → Array Nat
  | _, 0 => acc
  | i, n + 1 => pushRange (acc.push i) (i + 1) n

/-- 6.5.10 steps 2–5 (as `Spec.SymbolDict.exportLoop`, recording the indices of the flagged
symbols instead of the flags): a negative run or one past `total` is an error (`b` = 9). -/
def exportLoop {σ : Type} (src : Source σ) (total : Nat) :
    Nat → Nat → Bool → Array Nat → σ → Except Error (Array Nat × σ)
  | 0, _, _, _, s =>
    let bound := exportRunLimit total
    .error (Error.limitExceeded .work .symbolDict (src.offset s) (bound + 1) bound)
  | fuel + 1, index, cur, idx, s =>
    match src.value .iaex s with
    | .error e => .error e
    | .ok (run, s) =>
      if run < 0 ∨ total < index + run.toNat then
        .error (Error.malformed .symbolDict (src.offset s) index 9)
      else
        let idx := if cur then pushRange idx index run.toNat else idx
        if index + run.toNat = total then .ok (idx, s)
        else exportLoop src total fuel (index + run.toNat) (!cur) idx s

/-! ## The procedure (6.5.5) -/

/-- The result of the procedure. All bitmaps are shared with `symbols`. -/
structure Result where
  /-- SDEXSYMS, the exported symbols (references into `symbols`). -/
  exported : Array Bitmap
  /-- The indices of the exported symbols in `symbols` (increasing). -/
  exportIndices : Array Nat
  /-- SDINSYMS ++ SDNEWSYMS. -/
  symbols : Array Bitmap
  /-- SDNUMINSYMS. -/
  numInputs : Nat
  /-- The decoded (SYMWIDTH, HCHEIGHT) of each new symbol. -/
  sizes : Array (Nat × Nat)

/-- SDNEWSYMS: the symbols after the inputs (an array of shared references). -/
def Result.newSymbols (r : Result) : Array Bitmap := r.symbols.extract r.numInputs r.symbols.size

/-- The specification's result: bitmaps through `Bitmap.toSpec`. -/
def Result.toSpec (r : Result) : Spec.SymbolDict.Result where
  exported := r.exported.toList.map Bitmap.toSpec
  newSymbols := r.newSymbols.toList.map Bitmap.toSpec
  sizes := r.sizes.toList

/-- The result from the final loop variables and the export indices (as
`Spec.SymbolDict.finish`); an error when the number of exported symbols is not SDNUMEXSYMS
(`b` = 10). -/
def finish (p : Params) (st : Loop) (idx : Array Nat) (offset : Nat) : Except Error Result :=
  let ex := idx.filterMap (st.syms[·]?)
  if ex.size = p.numExSyms then
    .ok { exported := ex, exportIndices := idx, symbols := st.syms,
          numInputs := p.inputSymbols.size, sizes := st.sizes }
  else .error (Error.malformed .symbolDict offset ex.size 10)

/-- **The symbol dictionary decoding procedure (6.5.5)** over the back end `src` (as
`Spec.SymbolDict.decode`). -/
def decode {σ : Type} (p : Params) (src : Source σ) (s : σ) : Except Error (Result × σ) :=
  match heightLoop p src (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms) 0
      ⟨p.inputSymbols, #[], 0⟩ s with
  | .error e => .error e
  | .ok (st, s) =>
    match exportLoop src p.total (exportRunLimit p.total) 0 false #[] s with
    | .error e => .error e
    | .ok (idx, s) =>
      match finish p st idx (src.offset s) with
      | .error e => .error e
      | .ok r => .ok (r, s)

/-! ## The arithmetic back end -/

/-- Number of refinement contexts `R` (as `Spec.SymbolDict.refineContextCount`): `2 ^ bits`
of SDRTEMPLATE when SDREFAGG = 1, else 0. Also the base of the integer contexts. -/
def refineContextCount (p : Params) : Nat :=
  if p.refAgg then
    match Spec.Refine.Template.ofGrTemplate p.rTemplate with
    | some t => t.contextCount
    | none => 0
  else 0

/-- Number of generic contexts (as `Spec.SymbolDict.genericContextCount`). -/
def genericContextCount (p : Params) : Nat := Generic.contextCount (genericParams p 0 0)

/-- The size of `d.cx` in the layout of the module doc: `R` + the integer contexts. -/
def contextsSize (p : Params) : Nat :=
  refineContextCount p + IntDecode.intContextsSize p.codeLen

/-- Fresh refinement and integer contexts in the layout of the module doc (E.3.7). -/
def freshContexts (p : Params) : ByteArray := MQ.freshContexts (contextsSize p)

/-- Fresh generic contexts (E.3.7). -/
def freshGeneric (p : Params) : ByteArray := MQ.freshContexts (genericContextCount p)

/-- The state of the arithmetic back end (module doc): the MQ decoder with the integer (and,
when SDREFAGG = 1, refinement) contexts, and the generic contexts. -/
structure ArithState where
  /-- The MQ decoder; its contexts in the layout of the module doc. -/
  d : Dec
  /-- The generic contexts GB_stats. -/
  gb : ByteArray

/-- The arithmetic back end (SDHUFF = 0; module doc): integers at base `R`, symbol IDs by
`decodeIAID`, direct symbols by `Generic.decode` with the generic contexts swapped in,
refinements by `Refine.decode` and aggregates by `Text.decodeE` on the same `Dec`. -/
def arithSource (p : Params) : Source ArithState where
  int t st := .ok (match IntDecode.decodeIAx st.d (refineContextCount p + t.offset) with
    | (v, d) => (v, { st with d }))
  symbolId st :=
    match IntDecode.decodeIAID st.d (refineContextCount p + IntDecode.iaidOffset) p.codeLen with
    | (v, d) => .ok (v, { st with d })
  direct w h st :=
    match st with
    | ⟨d, gb⟩ =>
      let ints := d.cx
      match Generic.decode (genericParams p w h) { d with cx := gb } with
      | some (b, d') => .ok (b, ⟨{ d' with cx := ints }, d'.cx⟩)
      | none => .error (Error.malformed .symbolDict d.pos p.template 11)
  refine rp st :=
    match Refine.decode rp st.d with
    | some (b, d) => .ok (b, { st with d })
    | none => .error (Error.malformed .symbolDict st.d.pos rp.grTemplate 12)
  aggregate tp st :=
    match Text.decodeE tp st.d with
    | .ok (b, d) => .ok (b, { st with d })
    | .error e => .error e
  collective _ _ st := .error (Error.malformed .symbolDict st.d.pos 15 13)
  offset st := st.d.pos

/-- **The arithmetic symbol dictionary decoder** (SDHUFF = 0; SDHUFF = 1 is `unsupported`,
`b` = 2): from the decoder `d` (registers and contexts in the layout of the module doc) and
the generic contexts `gb`; the result and the final state (contexts to retain included). As
`Spec.SymbolDict.decodeArith`, failing exactly where it returns `none` (for `limits = none`
and SBSYMCODELEN ≤ 63). -/
def decodeArith (p : Params) (d : Dec) (gb : ByteArray) : Except Error (Result × ArithState) :=
  if p.huff then .error (Error.unsupported .symbolDict d.pos 0 2)
  else decode p (arithSource p) ⟨d, gb⟩

/-! ## The Huffman back end -/

/-- The lookup tables of a dictionary selected by the segment layer (task 5.6). -/
structure HuffTables where
  /-- SDHUFFDH. -/
  dh : Huffman.FastTable
  /-- SDHUFFDW. -/
  dw : Huffman.FastTable
  /-- SDHUFFBMSIZE. -/
  bmSize : Huffman.FastTable
  /-- SDHUFFAGGINST. -/
  aggInst : Huffman.FastTable

/-- The coded tables the lookup tables decode (the specification's tables). -/
def HuffTables.toSpec (tb : HuffTables) : Spec.SymbolDict.HuffTables where
  dh := tb.dh.codes
  dw := tb.dw.codes
  bmSize := tb.bmSize.codes
  aggInst := tb.aggInst.codes

/-- Table B.1 (EXRUNLENGTH, RSIZE). -/
def fastB1 : Huffman.FastTable := Huffman.FastTable.ofCoded Spec.Huffman.codedB1
/-- Table B.6 (aggregate FS). -/
def fastB6 : Huffman.FastTable := Huffman.FastTable.ofCoded Spec.Huffman.codedB6
/-- Table B.8 (aggregate DS). -/
def fastB8 : Huffman.FastTable := Huffman.FastTable.ofCoded Spec.Huffman.codedB8
/-- Table B.11 (aggregate DT). -/
def fastB11 : Huffman.FastTable := Huffman.FastTable.ofCoded Spec.Huffman.codedB11
/-- Table B.15 (RDX, RDY, RDW, RDH). -/
def fastB15 : Huffman.FastTable := Huffman.FastTable.ofCoded Spec.Huffman.codedB15

/-- The text region tables of aggregates and one-instance refinements (as
`Spec.SymbolDict.aggTables`). The uniform SBSYMCODES table has SDNUMINSYMS + SDNUMNEWSYMS
lines, so it is built only when SDREFAGG = 1 (the only case that uses these tables); else it
is empty. -/
def aggTables (p : Params) : Text.HuffTables where
  fs := fastB6
  ds := fastB8
  dt := fastB11
  rdw := fastB15
  rdh := fastB15
  rdx := fastB15
  rdy := fastB15
  rsize := fastB1
  symCodes := Huffman.FastTable.ofCoded
    (if p.refAgg then Spec.SymbolDict.uniformTable p.total (max p.codeLen 1) else [])

/-- 6.5.9 step 3: a `w × h` uncompressed collective bitmap at the byte-aligned reader: the
next `⌈w / 8⌉ · h` bytes are exactly the packed rows (padding bits are don't-care); an error
(`truncated`) when they are not all there. -/
def uncompressed (w h : Nat) (br : BitReader) : Except Error (Bitmap × BitReader) :=
  let pos := br.bpos / 8
  let n := Bitmap.strideOf w * h
  if hn : pos + n ≤ br.stop then
    have hs : (br.data.extract pos (pos + n)).size = n := by
      have := br.stop_le
      simp only [ByteArray.size_extract]
      omega
    .ok (⟨w, h, br.data.extract pos (pos + n), hs⟩,
      { br with bpos := 8 * (pos + n), bpos_le := by omega })
  else .error (Error.truncated .symbolDict pos n (br.stop - pos))

/-- 6.5.9 step 4 (Table 19): a `w × h` MMR collective bitmap in the next `n` bytes
(`Mmr.decodeRows` on a reader ending after them); the reader moves past the `n` bytes. -/
def mmrCollective (w h n : Nat) (br : BitReader) : Except Error (Bitmap × BitReader) :=
  let pos := br.bpos / 8
  if hn : pos + n ≤ br.stop then
    let sub : BitReader :=
      { data := br.data, bpos := 8 * pos, stop := pos + n, stage := .mmr,
        stop_le := by have := br.stop_le; omega, bpos_le := by omega }
    match Mmr.decodeRows w h 0 (Bitmap.alloc w h false) #[] sub with
    | .ok (b, _) => .ok (b, { br with bpos := 8 * (pos + n), bpos_le := by omega })
    | .error e => .error e
  else .error (Error.truncated .symbolDict pos n (br.stop - pos))

/-- 6.5.9 (as `Spec.SymbolDict.huffCollective`): BMSIZE (SDHUFFBMSIZE, ≥ 0: `b` = 16), byte
alignment, then the uncompressed (BMSIZE = 0) or MMR collective bitmap. -/
def huffCollective (tb : HuffTables) (w h : Nat) (st : Text.HuffState) :
    Except Error (Bitmap × Text.HuffState) :=
  match tb.bmSize.decode st.br with
  | .ok (some size, br) =>
    if size < 0 then .error (Error.malformed .symbolDict (br.bpos / 8) 0 16)
    else if size = 0 then
      match uncompressed w h br.alignToByte with
      | .ok (b, br) => .ok (b, { st with br })
      | .error e => .error e
    else
      match mmrCollective w h size.toNat br.alignToByte with
      | .ok (b, br) => .ok (b, { st with br })
      | .error e => .error e
  | .ok (none, br) => .error (Error.malformed .symbolDict (br.bpos / 8) 1 16)
  | .error e => .error e

/-- The Huffman back end (SDHUFF = 1; as `Spec.SymbolDict.huffSource`) with the aggregate
tables `agg`: HCDH, DW, REFAGGNINST by the dictionary's tables, EXRUNLENGTH by B.1, RDX and RDY
by B.15, the refinement ID as max(SBSYMCODELEN, 1) raw bits, refinements by
`Text.huffRefine`, aggregates by `Text.decodeWith` with `Text.huffSource`, collective bitmaps
by `huffCollective`. -/
def huffSource (p : Params) (tb : HuffTables) (agg : Text.HuffTables) : Source Text.HuffState where
  int t st :=
    match t with
    | .iadh => Text.huffInt tb.dh st
    | .iadw => Text.huffInt tb.dw st
    | .iaai => Text.huffInt tb.aggInst st
    | .iaex => Text.huffInt fastB1 st
    | .iardx => Text.huffInt fastB15 st
    | .iardy => Text.huffInt fastB15 st
    | _ => .error (Error.malformed .symbolDict (st.br.bpos / 8) t.index 13)
  symbolId st :=
    match st.br.readBits (max p.codeLen 1) with
    | .ok (v, br) => .ok (v, { st with br })
    | .error e => .error e
  direct _ _ st := .error (Error.malformed .symbolDict (st.br.bpos / 8) 14 13)
  refine rp st := Text.huffRefine agg rp st
  aggregate tp st := Text.decodeWith tp (Text.huffSource tp agg) st
  collective w h st := huffCollective tb w h st
  offset st := st.br.bpos / 8

/-- **The Huffman symbol dictionary decoder** (SDHUFF = 1; SDHUFF = 0 is `unsupported`,
`b` = 2; as `Spec.SymbolDict.decodeHuffman`): from the bit reader at the dictionary data and
the refinement contexts; the result, the reader after the dictionary and the contexts. -/
def decodeHuffman (p : Params) (tb : HuffTables) (br : BitReader) (gr : ByteArray) :
    Except Error (Result × BitReader × ByteArray) :=
  if p.huff then
    match decode p (huffSource p tb (aggTables p)) ⟨br, gr⟩ with
    | .ok (r, st) => .ok (r, st.br, st.gr)
    | .error e => .error e
  else .error (Error.unsupported .symbolDict (br.bpos / 8) 0 2)

/-! ## Dictionaries from segment data -/

/-- The checks before anything is allocated (module doc): SDNUMNEWSYMS and SDNUMEXSYMS
against `maxSymbolsPerDict`, SDNUMINSYMS + SDNUMNEWSYMS (in `Nat`) against `maxSymbolsTotal`,
then SBSYMCODELEN ≤ 63 (`limitExceeded .symbolsTotal`, `a` = SBSYMCODELEN). -/
def checkDict (L : Limits) (hdr : SymbolDictHeader) (numInputs offset : Nat) :
    Except Error Unit := do
  L.check .symbolsPerDict hdr.numNewSyms .symbolDict offset
  L.check .symbolsPerDict hdr.numExSyms .symbolDict offset
  L.check .symbolsTotal (numInputs + hdr.numNewSyms) .symbolDict offset
  let len := ceilLog2 (numInputs + hdr.numNewSyms)
  if len ≤ 63 then pure ()
  else throw (Error.limitExceeded .symbolsTotal .symbolDict offset len 63)

/-- Decodes an arithmetic symbol dictionary (SDHUFF = 0) from a segment's data: `hdr` its
parsed header, `inputs` SDINSYMS (from the referred dictionaries, task 5.6; shared), `r` the
reader at the coded data (the MQ decoder consumes `[r.pos, r.stop)`). Limits are checked
first and before every allocation (module doc); fresh contexts. SDHUFF = 1 is `unsupported`
(`b` = 2): the caller dispatches to `decodeRegionHuffman`. Returns the result and the final
state (the contexts to retain). -/
def decodeRegion (L : Limits) (hdr : SymbolDictHeader) (inputs : Array Bitmap) (r : Reader) :
    Except Error (Result × ArithState) := do
  if hdr.flags.huff then throw (Error.unsupported .symbolDict r.pos 0 2)
  checkDict L hdr inputs.size r.pos
  let p := Params.ofHeader hdr inputs (some L)
  decodeArith p (Dec.ofReader r (freshContexts p)) (freshGeneric p)

/-- Decodes a Huffman symbol dictionary (SDHUFF = 1): `tb` the selected tables (task 5.6), `r`
the reader at the dictionary data. Limits are checked first and before every allocation;
fresh refinement contexts. Returns the result and the bit reader after the dictionary. -/
def decodeRegionHuffman (L : Limits) (hdr : SymbolDictHeader) (inputs : Array Bitmap)
    (tb : HuffTables) (r : Reader) : Except Error (Result × BitReader) := do
  checkDict L hdr inputs.size r.pos
  let p := Params.ofHeader hdr inputs (some L)
  let (res, br, _) ← decodeHuffman p tb (BitReader.ofReader r .symbolDict)
    (MQ.freshContexts (refineContextCount p))
  pure (res, br)

/-! ## Theorems -/

/-- The header's parameters are the specification's (`Spec.SymbolDict.Params.ofHeader`) on the
abstracted symbols. -/
theorem Params.toSpec_ofHeader (hd : SymbolDictHeader) (inputs : Array Bitmap)
    (L : Option Limits) :
    (Params.ofHeader hd inputs L).toSpec =
      Spec.SymbolDict.Params.ofHeader hd (inputs.toList.map Bitmap.toSpec) := rfl

/-- SDNUMINSYMS + SDNUMNEWSYMS is the specification's. -/
theorem Params.total_toSpec (p : Params) : p.toSpec.total = p.total := by
  simp [Params.toSpec, Params.total, Spec.SymbolDict.Params.total]

/-- SBSYMCODELEN is the specification's. -/
theorem Params.codeLen_toSpec (p : Params) : p.toSpec.codeLen = p.codeLen := by
  simp only [Spec.SymbolDict.Params.codeLen, Params.codeLen, Params.total_toSpec]

/-- The refinement context count is the specification's. -/
theorem refineContextCount_toSpec (p : Params) :
    Spec.SymbolDict.refineContextCount p.toSpec = refineContextCount p := rfl

/-- The generic context count is the specification's. -/
theorem genericContextCount_toSpec (p : Params) :
    Spec.SymbolDict.genericContextCount p.toSpec = genericContextCount p := rfl

/-- Without SDREFAGG the integer contexts start at 0: the layout is `IntDecode`'s. -/
theorem refineContextCount_noRefAgg {p : Params} (h : p.refAgg = false) :
    refineContextCount p = 0 := by
  simp [refineContextCount, h]

/-- The aggregate text region's refinement context count is the dictionary's, so the
dictionary's `d.cx` is in the aggregate's `JBIG2.Text` layout (SDREFAGG = 1). -/
theorem aggParams_refineContextCount {p : Params} (h : p.refAgg = true) (w h' n : Nat)
    (syms : Array Bitmap) :
    Text.refineContextCount (aggParams p w h' n syms) = refineContextCount p := by
  simp only [Text.refineContextCount, refineContextCount, aggParams, h, ite_true]
  cases Spec.Refine.Template.ofGrTemplate p.rTemplate <;> rfl

/-- **Exported count**: a successful `finish` exports exactly SDNUMEXSYMS symbols. -/
theorem finish_exported_size {p : Params} {st : Loop} {idx : Array Nat} {o : Nat} {r : Result}
    (h : finish p st idx o = .ok r) : r.exported.size = p.numExSyms := by
  unfold finish at h
  simp only at h
  split at h
  · rename_i hs
    simp only [Except.ok.injEq] at h
    subst h
    exact hs
  · cases h

/-- **Exported count** of the procedure: SDNUMEXSYMS symbols. -/
theorem decode_exported_size {σ : Type} {p : Params} {src : Source σ} {s s' : σ} {r : Result}
    (h : decode p src s = .ok (r, s')) : r.exported.size = p.numExSyms := by
  unfold decode at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i hf
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact finish_exported_size hf

end JBIG2.SymbolDict
