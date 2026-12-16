import JBIG2.IntDecode
import JBIG2.Refine
import JBIG2.Combine
import JBIG2.Huffman
import JBIG2.Region
import JBIG2Spec.Text

/-!
# The fast text region decoder (T.88 6.4)

Plan.md §4 (C9), §5.2 "Symbol dictionaries and text regions", §6 (performance). T.88
(08/2018) 6.4: the decoding procedure (6.4.5), strip delta T (6.4.6), first S (6.4.7),
subsequent S (6.4.8), instance T (6.4.9), symbol ID (6.4.10), the instance bitmap with
refinement (6.4.11, Table 12). **Secondary-source caveat:** no T.88 text has been read in this
project (`docs/standard.md` §1); the procedure is the specification's
(`JBIG2.Spec.Text`, `JBIG2Spec/Text.lean`, after SerenityOS and jbig2dec — see its module
doc, which also lists the strictness choices followed here).

## Shape: the specification, step for step

Every function of the specification's procedure has a namesake here with the same
recursion, the same order of decoding calls and the same strictness (task 5.7 relates them
one to one):

| `JBIG2.Spec.Text` | here |
|---|---|
| `Source σ` (`Option`) | `Source σ` (`Except Error`, plus `offset` for error data) |
| `Source.value` | `Source.value` (OOB → `malformed`, `a` = kind index, `b` = 1) |
| `refineParams`, `instanceBitmap` | same names (packed `Refine.Params`) |
| `preAdvance`, `postAdvance`, `placement` | **reused** from the specification (pure `Int`) |
| `Loop`, `readCurT`, `place`, `instanceStep`, `startStrip` | same names, packed bitmaps |
| `stripLoop`, `initLoop`, `decodeLoop`, `decode` | same names (`decode` = `decodeWith`) |
| `arithSource`, `decodeArith` | `arithSource base len`, `decodeE`/`decode` |
| `huffSource`, `huffRefine`, `decodeHuffman` | same names, `Huffman.FastTable` on a `BitReader` |

The fast components: `IntDecode.decodeIAx`/`decodeIAID` (C3) on **one** `MQ.Dec`,
`Refine.decode` (C8) on the same `Dec`, `Bitmap.combine` (C5) for placement, `Bitmap.alloc`
for SBREG (C6: `toSpec_alloc`), `Huffman.FastTable.decode` (C4). Errors: `.error` exactly
where the specification returns `none` (rule 5) — plus, only when `Params.refineLimits` is
`some L`, `limitExceeded` for a refined instance whose size `checkBitmapSize` refuses
(the specification has no limits; `decode` runs with `refineLimits = none`).

## Context layout of the arithmetic decoder (for 5.7 and 8.2)

One `Dec` holds every context of the region in `d.cx`:

* `[0, R)`: the refinement contexts GR_stats, `R = refineContextCount p` (`2^13` for
  SBRTEMPLATE 0, `2^10` for 1, when SBREFINE = 1; else 0). `Refine.decode` reads context
  `k` at index `k`, so the refinement set is at offset 0.
* `[R, R + intContextsSize len)`: the integer contexts in the standard layout of
  `JBIG2.IntDecode`, shifted by the base `R`: `IAx` kind `t` at `R + t.offset`
  (`t.index · 512`), `IAID` at `R + iaidOffset` (`13 · 512`), `2^len` contexts.

`contextsSize p = R + intContextsSize p.symCodeLen`, `freshContexts p` resets them all. The
specification keeps the same contexts as separate lists (`ArithState.gr`, `IntCxs`): `gr` is
the slice `[0, R)`, `ints.iax t` the slice at `R + t.offset`, `ints.iaid` the slice at
`R + iaidOffset`. **Without refinement `R = 0`** and the layout is exactly
`IntDecode`'s, so 5.7 applies `IntCodeEquiv.LayoutRel`/`call_layout`/`layoutRel_init` as
they are; 8.2 needs them with a base offset (the slices of `SliceRel` at `R + …`, the
refinement slice at 0 related by `run_slice` and kept by the frame lemma `sliceRel_frame`).

## Coordinates

All coordinates (STRIPT, FIRSTS, CURS, TI, SI and the placement) are `Int`: unbounded, so no
computation wraps (FORCEDENTRY class). For scale: every decoded integer has magnitude at most
`4436 + 2³² − 1` (`IntDecode.decodeIAx_bound`), at most `Limits.maxTextInstances + 1` of
each kind are added up, so under the default limits every coordinate stays below `2⁵⁴` in
magnitude; `Bitmap.combine` clips any `Int` offset.

## Entry points

* `decode p d` / `decodeE p d` — arithmetic (SBHUFF = 0) from the decoder `d` (registers
  and contexts in the layout above, continued in and out). SBREG and the refined bitmaps are
  allocated **unchecked**; IAID equals the specification for `symCodeLen ≤ 63`.
* `decodeHuffman p tb br gr` — Huffman (SBHUFF = 1) from the bit reader `br` positioned after
  the symbol-ID table, with the refinement contexts `gr`.
* `decodeRegion L hdr symbols symCodeLen r` / `decodeRegionHuffman L hdr symbols tb r` — from
  a parsed text region header: SBW × SBH checked by `checkBitmapSize` (stage `text`),
  SBNUMINSTANCES ≤ `maxTextInstances`, SBNUMSYMS ≤ `maxSymbolsTotal`, the IAID code length
  (`checkCodeLen`: ≤ 63 and `len = 0 ∨ 2^len < 2 · maxSymbolsTotal`, i.e. exactly the
  `⌈log₂ N⌉` of the admissible counts `N`), refined instance sizes by `checkBitmapSize`;
  fresh contexts.
  Table selection and SBSYMCODES are the segment layer's (task 5.6).

Error details (`malformed`, stage `text`): `b` = 1 OOB where a value is required (`a` = the
`IAx` kind index, 13 for RSIZE), 2 symbol ID ≥ SBNUMSYMS (`a` = ID, offset = position),
3 negative refined size, 4 refinement parameters refused (`a` = SBRTEMPLATE), 5 more instances
than SBNUMINSTANCES, 6 an integer kind without a Huffman table, 7 negative RSIZE, 8 negative
or OOB Huffman symbol ID. Truncated refinement data (Huffman): `truncated`.

Every loop is structurally recursive on the number of instances left (each strip holds at
least one instance), as in the specification.
-/

namespace JBIG2.Text

open JBIG2.MQ (Dec)
open JBIG2.IntDecode (IAxKind)
open JBIG2.Spec.Text (Corner preAdvance postAdvance placement)

/-! ## Parameters -/

/-- The parameters of the text region decoding procedure (6.4.2, Table 9), as
`Spec.Text.Params` with packed symbols in an `Array`, plus the optional limits checked on
refined instance sizes. -/
structure Params where
  /-- SBW, the region width. -/
  width : Nat
  /-- SBH, the region height. -/
  height : Nat
  /-- SBNUMINSTANCES. -/
  numInstances : Nat
  /-- LOGSBSTRIPS: SBSTRIPS = 2 ^ LOGSBSTRIPS. -/
  logStrips : Nat
  /-- REFCORNER. -/
  refCorner : Corner
  /-- TRANSPOSED. -/
  transposed : Bool
  /-- SBCOMBOP. -/
  combOp : CombOp
  /-- SBDEFPIXEL. -/
  defPixel : Bool
  /-- SBDSOFFSET. -/
  dsOffset : Int
  /-- SBREFINE. -/
  refine : Bool
  /-- SBRTEMPLATE. -/
  rTemplate : Nat
  /-- SBRAT. -/
  rAtPixels : List ATPixel
  /-- SBSYMS (SBNUMSYMS = its size). -/
  symbols : Array Bitmap
  /-- SBSYMCODELEN (arithmetic only). -/
  symCodeLen : Nat
  /-- Limits checked (`checkBitmapSize`) on the size of each refined instance before it is
  allocated; `none` = unchecked (as the specification). -/
  refineLimits : Option Limits := none

namespace Params

/-- SBSTRIPS = 2 ^ LOGSBSTRIPS. -/
def strips (p : Params) : Nat := 2 ^ p.logStrips

/-- The specification's parameters: symbols through `Bitmap.toSpec`. -/
def toSpec (p : Params) : Spec.Text.Params where
  width := p.width
  height := p.height
  numInstances := p.numInstances
  logStrips := p.logStrips
  refCorner := p.refCorner
  transposed := p.transposed
  combOp := p.combOp
  defPixel := p.defPixel
  dsOffset := p.dsOffset
  refine := p.refine
  rTemplate := p.rTemplate
  rAtPixels := p.rAtPixels
  symbols := p.symbols.toList.map Bitmap.toSpec
  symCodeLen := p.symCodeLen

/-- The parameters from a parsed text region header (7.4.3.1), the symbols, SBSYMCODELEN and
the limits for refined instances. -/
def ofHeader (hd : TextRegionHeader) (symbols : Array Bitmap) (symCodeLen : Nat)
    (refineLimits : Option Limits := none) : Params where
  width := hd.region.width
  height := hd.region.height
  numInstances := hd.numInstances
  logStrips := hd.flags.logStrips
  refCorner := Corner.ofRefCorner hd.flags.refCorner
  transposed := hd.flags.transposed
  combOp := hd.flags.combOp
  defPixel := hd.flags.defPixel
  dsOffset := hd.flags.dsOffset
  refine := hd.flags.refine
  rTemplate := hd.flags.rTemplate
  rAtPixels := hd.refAtPixels
  symbols := symbols
  symCodeLen := symCodeLen
  refineLimits := refineLimits

end Params

/-- The header's parameters are the specification's (`Spec.Text.Params.ofHeader`) on the
abstracted symbols. -/
theorem Params.toSpec_ofHeader (hd : TextRegionHeader) (symbols : Array Bitmap) (len : Nat)
    (L : Option Limits) :
    (Params.ofHeader hd symbols len L).toSpec =
      Spec.Text.Params.ofHeader hd (symbols.toList.map Bitmap.toSpec) len := rfl

/-! ## The decoding back end -/

/-- A fast decoding back end with state `σ` (as `Spec.Text.Source`, in `Except Error`). -/
structure Source (σ : Type) where
  /-- Decode an integer of the given kind: `.ok (none, _)` = OOB. -/
  int : IAxKind → σ → Except Error (Option Int × σ)
  /-- Decode a symbol ID (6.4.10). -/
  symbolId : σ → Except Error (Nat × σ)
  /-- Decode a refined instance bitmap with these refinement parameters (6.4.11). -/
  refine : Refine.Params → σ → Except Error (Bitmap × σ)
  /-- The byte offset reported in errors. -/
  offset : σ → Nat

/-- An integer that must not be OOB: OOB is an error (`malformed`, `a` = kind index, `b` = 1). -/
@[inline] def Source.value {σ : Type} (src : Source σ) (t : IAxKind) (s : σ) :
    Except Error (Int × σ) :=
  match src.int t s with
  | .ok (some v, s') => .ok (v, s')
  | .ok (none, _) => .error (Error.malformed .text (src.offset s) t.index 1)
  | .error e => .error e

/-! ## Instance bitmaps (6.4.11) -/

/-- Table 12: the refinement parameters of an instance refined from symbol `sym` (as
`Spec.Text.refineParams`). -/
def refineParams (p : Params) (sym : Bitmap) (rdw rdh rdx rdy : Int) : Refine.Params where
  width := ((sym.width : Int) + rdw).toNat
  height := ((sym.height : Int) + rdh).toNat
  grTemplate := p.rTemplate
  reference := sym
  refDX := rdw / 2 + rdx
  refDY := rdh / 2 + rdy
  tpgron := false
  atPixels := p.rAtPixels

/-- The refined size check: `checkBitmapSize` when `refineLimits` is set. -/
@[inline] def checkRefined (p : Params) (w h offset : Nat) : Except Error Unit :=
  match p.refineLimits with
  | none => .ok ()
  | some L => checkBitmapSize L w h .text offset

/-- 6.4.11: the bitmap IBI of an instance with symbol ID `id` (as `Spec.Text.instanceBitmap`;
the refined size is checked against `refineLimits` just before the refinement). -/
def instanceBitmap {σ : Type} (p : Params) (src : Source σ) (id : Nat) (s : σ) :
    Except Error (Bitmap × σ) :=
  match p.symbols[id]? with
  | none => .error (Error.malformed .text (src.offset s) id 2)
  | some sym =>
    let ri : Except Error (Int × σ) := if p.refine then src.value .iari s else .ok (0, s)
    match ri with
    | .error e => .error e
    | .ok (ri, s) =>
      if ri = 0 then .ok (sym, s) else
      match src.value .iardw s with
      | .error e => .error e
      | .ok (rdw, s) =>
      match src.value .iardh s with
      | .error e => .error e
      | .ok (rdh, s) =>
      match src.value .iardx s with
      | .error e => .error e
      | .ok (rdx, s) =>
      match src.value .iardy s with
      | .error e => .error e
      | .ok (rdy, s) =>
        if (sym.width : Int) + rdw < 0 ∨ (sym.height : Int) + rdh < 0 then
          .error (Error.malformed .text (src.offset s) 0 3)
        else
          let rp := refineParams p sym rdw rdh rdx rdy
          match checkRefined p rp.width rp.height (src.offset s) with
          | .error e => .error e
          | .ok () => src.refine rp s

/-! ## The procedure (6.4.5) -/

/-- The variables of 6.4.5 (as `Spec.Text.Loop`, SBREG packed). -/
structure Loop where
  /-- SBREG. -/
  region : Bitmap
  /-- STRIPT. -/
  stripT : Int
  /-- FIRSTS. -/
  firstS : Int
  /-- CURS. -/
  curS : Int
  /-- NINSTANCES. -/
  ninstances : Nat

/-- Step 4 c iii: CURT, 0 when SBSTRIPS = 1 (`2 ^ LOGSBSTRIPS = 1` iff LOGSBSTRIPS = 0),
else decoded (6.4.9). -/
@[inline] def readCurT {σ : Type} (p : Params) (src : Source σ) (s : σ) : Except Error (Int × σ) :=
  if p.logStrips = 0 then .ok (0, s) else src.value .iait s

/-- Steps 4 c vi – xii (as `Spec.Text.place`): CURS before placement, placement, combination
into SBREG with SBCOMBOP (`Bitmap.combine`, in place), CURS after placement, NINSTANCES + 1.
The loop record is taken apart first so that SBREG is uniquely owned when combined. -/
@[inline] def place (p : Params) (st : Loop) (ib : Bitmap) (ti : Int) : Loop :=
  match st with
  | ⟨region, stripT, firstS, curS, n⟩ =>
    let curS := curS + preAdvance p.refCorner p.transposed ib.width ib.height
    let xy := placement p.refCorner p.transposed curS ti ib.width ib.height
    ⟨region.combine ib xy.1 xy.2 p.combOp, stripT, firstS,
      curS + postAdvance p.refCorner p.transposed ib.width ib.height, n + 1⟩

/-- One symbol instance, CURS already set (steps 4 c iii – xii; as `Spec.Text.instanceStep`). -/
def instanceStep {σ : Type} (p : Params) (src : Source σ) (st : Loop) (s : σ) :
    Except Error (Loop × σ) :=
  match readCurT p src s with
  | .error e => .error e
  | .ok (curT, s) =>
    match src.symbolId s with
    | .error e => .error e
    | .ok (id, s) =>
      match instanceBitmap p src id s with
      | .error e => .error e
      | .ok (ib, s) => .ok (place p st ib (st.stripT + curT), s)

/-- The start of a strip and its first instance (as `Spec.Text.startStrip`): STRIPT += DT ·
SBSTRIPS, FIRSTS += DFS, CURS = FIRSTS. -/
def startStrip {σ : Type} (p : Params) (src : Source σ) (st : Loop) (s : σ) :
    Except Error (Loop × σ) :=
  match src.value .iadt s with
  | .error e => .error e
  | .ok (dt, s) =>
    match src.value .iafs s with
    | .error e => .error e
    | .ok (dfs, s) =>
      let firstS := st.firstS + dfs
      instanceStep p src
        { st with stripT := st.stripT + dt * (p.strips : Int), firstS, curS := firstS } s

/-- The loop after an instance, `n` instances still to come (as `Spec.Text.stripLoop`): IDS;
OOB ends the strip (then the region is complete or the next strip starts); otherwise CURS +=
IDS + SBDSOFFSET and the next instance (an error when `n = 0`: `b` = 5). -/
def stripLoop {σ : Type} (p : Params) (src : Source σ) : Nat → Loop → σ → Except Error (Loop × σ)
  | 0, st, s =>
    match src.int .iads s with
    | .ok (none, s) => .ok (st, s)
    | .ok (some _, s') => .error (Error.malformed .text (src.offset s') st.ninstances 5)
    | .error e => .error e
  | n + 1, st, s =>
    match src.int .iads s with
    | .error e => .error e
    | .ok (none, s) =>
      match startStrip p src st s with
      | .error e => .error e
      | .ok (st, s) => stripLoop p src n st s
    | .ok (some ids, s) =>
      match instanceStep p src { st with curS := st.curS + ids + p.dsOffset } s with
      | .error e => .error e
      | .ok (st, s) => stripLoop p src n st s

/-- The initial variables (steps 1, 2): SBREG = SBW × SBH filled with SBDEFPIXEL (allocated
unchecked), STRIPT = −DT · SBSTRIPS. -/
def initLoop (p : Params) (dt : Int) : Loop :=
  { region := Bitmap.alloc p.width p.height p.defPixel, stripT := -(dt * (p.strips : Int)),
    firstS := 0, curS := 0, ninstances := 0 }

/-- **The text region decoding procedure (6.4.5)** over the back end `src` (as
`Spec.Text.decodeLoop`). -/
def decodeLoop {σ : Type} (p : Params) (src : Source σ) (s : σ) : Except Error (Loop × σ) :=
  match src.value .iadt s with
  | .error e => .error e
  | .ok (dt, s) =>
    match p.numInstances with
    | 0 => .ok (initLoop p dt, s)
    | n + 1 =>
      match startStrip p src (initLoop p dt) s with
      | .error e => .error e
      | .ok (st, s) => stripLoop p src n st s

/-- The procedure: SBREG and the back-end state. -/
def decodeWith {σ : Type} (p : Params) (src : Source σ) (s : σ) : Except Error (Bitmap × σ) :=
  match decodeLoop p src s with
  | .ok (st, s) => .ok (st.region, s)
  | .error e => .error e

/-! ## The arithmetic back end -/

/-- Number of refinement contexts, `R` (as `Spec.Text.refineContextCount`): `2 ^ bits` of
SBRTEMPLATE when SBREFINE = 1, else 0. The refinement set is at `[0, R)`. -/
def refineContextCount (p : Params) : Nat :=
  if p.refine then
    match Spec.Refine.Template.ofGrTemplate p.rTemplate with
    | some t => t.contextCount
    | none => 0
  else 0

/-- The number of contexts of a region in the layout of the module doc. -/
def contextsSize (p : Params) : Nat :=
  refineContextCount p + IntDecode.intContextsSize p.symCodeLen

/-- All contexts of a region reset (E.3.7). -/
def freshContexts (p : Params) : ByteArray := MQ.freshContexts (contextsSize p)

/-- The arithmetic back end with the integer contexts at base `base` (the layout of the module
doc) and IAID code length `len`: `IAx` by `decodeIAx` at `base + t.offset`, symbol IDs by
`decodeIAID` at `base + iaidOffset`, refinements by `Refine.decode` (contexts at 0), all on
one `Dec`. -/
def arithSource (base len : Nat) : Source Dec where
  int t d := .ok (IntDecode.decodeIAx d (base + t.offset))
  symbolId d := .ok (IntDecode.decodeIAID d (base + IntDecode.iaidOffset) len)
  refine rp d :=
    match Refine.decode rp d with
    | some r => .ok r
    | none => .error (Error.malformed .text d.pos rp.grTemplate 4)
  offset d := d.pos

/-- **The arithmetic text region decoder** with error data: from the decoder `d` (contexts in
the layout of the module doc), SBREG and the decoder after the region. -/
def decodeE (p : Params) (d : Dec) : Except Error (Bitmap × Dec) :=
  decodeWith p (arithSource (refineContextCount p) p.symCodeLen) d

/-- **The arithmetic text region decoder** (as `Spec.Text.decodeArith`): `none` exactly when
the specification fails (for `symCodeLen ≤ 63` and `refineLimits = none`). -/
def decode (p : Params) (d : Dec) : Option (Bitmap × Dec) :=
  match decodeE p d with
  | .ok r => some r
  | .error _ => none

/-! ## The Huffman back end -/

/-- The lookup tables of a region (selected by the segment layer, task 5.6). -/
structure HuffTables where
  /-- SBHUFFFS. -/
  fs : Huffman.FastTable
  /-- SBHUFFDS. -/
  ds : Huffman.FastTable
  /-- SBHUFFDT. -/
  dt : Huffman.FastTable
  /-- SBHUFFRDW. -/
  rdw : Huffman.FastTable
  /-- SBHUFFRDH. -/
  rdh : Huffman.FastTable
  /-- SBHUFFRDX. -/
  rdx : Huffman.FastTable
  /-- SBHUFFRDY. -/
  rdy : Huffman.FastTable
  /-- SBHUFFRSIZE. -/
  rsize : Huffman.FastTable
  /-- SBSYMCODES (7.4.3.1.7). -/
  symCodes : Huffman.FastTable

/-- The coded tables the lookup tables decode (the specification's tables). -/
def HuffTables.toSpec (tb : HuffTables) : Spec.Text.HuffTables where
  fs := tb.fs.codes
  ds := tb.ds.codes
  dt := tb.dt.codes
  rdw := tb.rdw.codes
  rdh := tb.rdh.codes
  rdx := tb.rdx.codes
  rdy := tb.rdy.codes
  rsize := tb.rsize.codes
  symCodes := tb.symCodes.codes

/-- The state of the Huffman back end: the bit reader and the refinement contexts. -/
structure HuffState where
  /-- The bit reader (its remaining bits are the specification's bit list). -/
  br : BitReader
  /-- The refinement contexts. -/
  gr : ByteArray

/-- A value decoded with a lookup table. -/
@[inline] def huffInt (t : Huffman.FastTable) (st : HuffState) :
    Except Error (Option Int × HuffState) :=
  match t.decode st.br with
  | .ok (v, br) => .ok (v, { st with br })
  | .error e => .error e

/-- A raw `n`-bit value. -/
@[inline] def rawInt (n : Nat) (st : HuffState) : Except Error (Option Int × HuffState) :=
  match st.br.readBits n with
  | .ok (v, br) => .ok (some (v : Int), { st with br })
  | .error e => .error e

/-- 6.4.11 with SBHUFF = 1 after RDY (as `Spec.Text.huffRefine`): BMSIZE (SBHUFFRSIZE, ≥ 0),
byte alignment, the refinement region decoded by `Refine.decode` from a fresh `INITDEC` on the
next BMSIZE bytes with the region's refinement contexts; the reader moves past those bytes. -/
def huffRefine (tb : HuffTables) (rp : Refine.Params) (st : HuffState) :
    Except Error (Bitmap × HuffState) :=
  match tb.rsize.decode st.br with
  | .ok (some size, br) =>
    if size < 0 then .error (Error.malformed .text (br.bpos / 8) 0 7) else
    let br := br.alignToByte
    let pos := br.bpos / 8
    let n := size.toNat
    if h : pos + n ≤ br.stop then
      match Refine.decode rp (Dec.init br.data pos (pos + n) st.gr) with
      | some (b, d) =>
        .ok (b, { br := { br with bpos := 8 * (pos + n), bpos_le := by omega }, gr := d.cx })
      | none => .error (Error.malformed .text pos rp.grTemplate 4)
    else .error (Error.truncated .text pos n (br.stop - pos))
  | .ok (none, br) => .error (Error.malformed .text (br.bpos / 8) 13 1)
  | .error e => .error e

/-- The Huffman back end (as `Spec.Text.huffSource`): DT, DFS, IDS, RDW, RDH, RDX, RDY by
their tables, CURT as LOGSBSTRIPS raw bits, RI one raw bit, symbol IDs by SBSYMCODES; the
symbol dictionary kinds fail (`b` = 6). -/
def huffSource (p : Params) (tb : HuffTables) : Source HuffState where
  int t st :=
    match t with
    | .iadt => huffInt tb.dt st
    | .iafs => huffInt tb.fs st
    | .iads => huffInt tb.ds st
    | .iait => rawInt p.logStrips st
    | .iari => rawInt 1 st
    | .iardw => huffInt tb.rdw st
    | .iardh => huffInt tb.rdh st
    | .iardx => huffInt tb.rdx st
    | .iardy => huffInt tb.rdy st
    | _ => .error (Error.malformed .text (st.br.bpos / 8) t.index 6)
  symbolId st :=
    match tb.symCodes.decode st.br with
    | .ok (some v, br) =>
      if v < 0 then .error (Error.malformed .text (st.br.bpos / 8) 0 8)
      else .ok (v.toNat, { st with br })
    | .ok (none, _) => .error (Error.malformed .text (st.br.bpos / 8) 1 8)
    | .error e => .error e
  refine rp st := huffRefine tb rp st
  offset st := st.br.bpos / 8

/-- **The Huffman text region decoder** (as `Spec.Text.decodeHuffman`): from the bit reader
after the symbol-ID table and the refinement contexts; SBREG, the reader and the contexts. -/
def decodeHuffman (p : Params) (tb : HuffTables) (br : BitReader) (gr : ByteArray) :
    Except Error (Bitmap × BitReader × ByteArray) :=
  match decodeWith p (huffSource p tb) ⟨br, gr⟩ with
  | .ok (b, st) => .ok (b, st.br, st.gr)
  | .error e => .error e

/-! ## Regions from segment data -/

/-- The IAID code length check: `len ≤ 63` (where `decodeIAID` equals the specification) and
`len = 0 ∨ 2 ^ len < 2 · maxSymbolsTotal`, i.e. `len = ⌈log₂ N⌉` for some
`N ≤ maxSymbolsTotal` (`2^(len−1) < N`; at most 20 bits under the default limits).
`2 ^ len` is computed only after `len ≤ 63` holds.
Excess: `limitExceeded .symbolsTotal`, `a` = `2 ^ min len 64`. -/
def checkCodeLen (L : Limits) (len offset : Nat) : Except Error Unit :=
  let bound := 2 * L.maxSymbolsTotal
  if len ≤ 63 then
    if len = 0 ∨ 2 ^ len < bound then .ok ()
    else .error (Error.limitExceeded .symbolsTotal .text offset (2 ^ len) bound)
  else .error (Error.limitExceeded .symbolsTotal .text offset (2 ^ 64) bound)

/-- The checks common to both coders: SBW × SBH (`checkBitmapSize`), SBNUMINSTANCES,
SBNUMSYMS. -/
def checkRegion (L : Limits) (hdr : TextRegionHeader) (numSymbols offset : Nat) :
    Except Error Unit := do
  checkBitmapSize L hdr.region.width hdr.region.height .text offset
  L.check .textInstances hdr.numInstances .text offset
  L.check .symbolsTotal numSymbols .text offset

/-- Decodes an arithmetic text region (SBHUFF = 0) from a segment's data: `hdr` its parsed
header, `symbols` SBSYMS, `symCodeLen` SBSYMCODELEN (both from the referred dictionaries,
task 5.6), `r` the reader at the coded data (the MQ decoder consumes `[r.pos, r.stop)`).
Limits are checked first (module doc); contexts fresh in the layout of the module doc.
SBHUFF = 1 is `unsupported` (`b` = 2) here: the caller dispatches to `decodeRegionHuffman`.
Returns SBREG and the final decoder. -/
def decodeRegion (L : Limits) (hdr : TextRegionHeader) (symbols : Array Bitmap)
    (symCodeLen : Nat) (r : Reader) : Except Error (Bitmap × Dec) := do
  if hdr.flags.huff then throw (Error.unsupported .text r.pos 0 2)
  checkRegion L hdr symbols.size r.pos
  checkCodeLen L symCodeLen r.pos
  let p := Params.ofHeader hdr symbols symCodeLen (some L)
  decodeE p (Dec.ofReader r (freshContexts p))

/-- Decodes a Huffman text region (SBHUFF = 1): `tb` the selected tables (task 5.6), `r` the
reader just after the symbol-ID Huffman table (7.4.3.1.7). Limits are checked first; fresh
refinement contexts. Returns SBREG and the bit reader after the region. -/
def decodeRegionHuffman (L : Limits) (hdr : TextRegionHeader) (symbols : Array Bitmap)
    (tb : HuffTables) (r : Reader) : Except Error (Bitmap × BitReader) := do
  checkRegion L hdr symbols.size r.pos
  let p := Params.ofHeader hdr symbols 0 (some L)
  let (b, br, _) ← decodeHuffman p tb (BitReader.ofReader r .text)
    (MQ.freshContexts (refineContextCount p))
  pure (b, br)

/-! ## Theorems -/

/-- Without refinement the integer contexts start at 0: the layout is `IntDecode`'s. -/
theorem refineContextCount_noRefine {p : Params} (h : p.refine = false) :
    refineContextCount p = 0 := by
  simp [refineContextCount, h]

/-- The parameters' refinement context count is the specification's. -/
theorem refineContextCount_toSpec (p : Params) :
    Spec.Text.refineContextCount p.toSpec = refineContextCount p := rfl

/-- The strip test of `readCurT` is the specification's `SBSTRIPS = 1`. -/
theorem strips_eq_one_iff (p : Params) : p.strips = 1 ↔ p.logStrips = 0 := by
  unfold Params.strips
  constructor
  · intro h
    cases hl : p.logStrips with
    | zero => rfl
    | succ k =>
      rw [hl, Nat.pow_succ] at h
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  · intro h; rw [h]

/-- `checkCodeLen` succeeds exactly for `len ≤ 63` with
`len = 0 ∨ 2 ^ len < 2 · maxSymbolsTotal`. -/
theorem checkCodeLen_ok_iff (L : Limits) (len o : Nat) :
    checkCodeLen L len o = .ok () ↔
      len ≤ 63 ∧ (len = 0 ∨ 2 ^ len < 2 * L.maxSymbolsTotal) := by
  unfold checkCodeLen
  by_cases h1 : len ≤ 63 <;> by_cases h2 : (len = 0 ∨ 2 ^ len < 2 * L.maxSymbolsTotal) <;>
    simp [h1, h2]

/-- An instance bitmap is only ever taken from a symbol with ID < SBNUMSYMS. -/
theorem instanceBitmap_id_lt {σ : Type} {p : Params} {src : Source σ} {id : Nat} {s : σ}
    {r : Bitmap × σ} (h : instanceBitmap p src id s = .ok r) : id < p.symbols.size := by
  unfold instanceBitmap at h
  cases hs : p.symbols[id]? with
  | none => rw [hs] at h; cases h
  | some sym => exact (Array.getElem?_eq_some_iff.mp hs).1

/-- An instance keeps the region size and counts one instance. -/
theorem instanceStep_spec {σ : Type} {p : Params} {src : Source σ} {st st' : Loop} {s s' : σ}
    (h : instanceStep p src st s = .ok (st', s')) :
    st'.region.width = st.region.width ∧ st'.region.height = st.region.height ∧
      st'.ninstances = st.ninstances + 1 := by
  unfold instanceStep at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨region, stripT, firstS, curS, n⟩ := st
  simp [place]

/-- A strip start keeps the region size and counts one instance. -/
theorem startStrip_spec {σ : Type} {p : Params} {src : Source σ} {st st' : Loop} {s s' : σ}
    (h : startStrip p src st s = .ok (st', s')) :
    st'.region.width = st.region.width ∧ st'.region.height = st.region.height ∧
      st'.ninstances = st.ninstances + 1 := by
  unfold startStrip at h
  split at h; · cases h
  split at h; · cases h
  have := instanceStep_spec h
  exact this

/-- The loop after an instance keeps the region size and decodes exactly `n` more
instances. -/
theorem stripLoop_spec {σ : Type} {p : Params} {src : Source σ} :
    ∀ (n : Nat) {st st' : Loop} {s s' : σ}, stripLoop p src n st s = .ok (st', s') →
      st'.region.width = st.region.width ∧ st'.region.height = st.region.height ∧
        st'.ninstances = st.ninstances + n
  | 0, st, st', s, s', h => by
    unfold stripLoop at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    · cases h
    · cases h
  | n + 1, st, st', s, s', h => by
    unfold stripLoop at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1
        obtain ⟨a1, b1, c1⟩ := startStrip_spec h1
        obtain ⟨a2, b2, c2⟩ := stripLoop_spec n h
        exact ⟨a2.trans a1, b2.trans b1, by omega⟩
    · split at h
      · cases h
      · rename_i h1
        obtain ⟨a1, b1, c1⟩ := instanceStep_spec h1
        obtain ⟨a2, b2, c2⟩ := stripLoop_spec n h
        exact ⟨a2.trans a1, b2.trans b1, by simp only at c1; omega⟩

/-- **Output dimensions and instance count**: a successful decode yields an SBW × SBH region
after exactly SBNUMINSTANCES instances. -/
theorem decodeLoop_spec {σ : Type} {p : Params} {src : Source σ} {s s' : σ} {st : Loop}
    (h : decodeLoop p src s = .ok (st, s')) :
    st.region.width = p.width ∧ st.region.height = p.height ∧
      st.ninstances = p.numInstances := by
  unfold decodeLoop at h
  split at h; · cases h
  split at h
  · rename_i hn
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, hn.symm⟩
  · rename_i n hn
    split at h; · cases h
    rename_i h1
    obtain ⟨a1, b1, c1⟩ := startStrip_spec h1
    obtain ⟨a2, b2, c2⟩ := stripLoop_spec n h
    refine ⟨a2.trans a1, b2.trans b1, ?_⟩
    rw [c2, c1, hn]
    simp only [initLoop]
    omega

/-- **Output dimensions** of the arithmetic decoder: SBW × SBH. -/
theorem decode_dims {p : Params} {d d' : Dec} {b : Bitmap} (h : decode p d = some (b, d')) :
    b.width = p.width ∧ b.height = p.height := by
  unfold decode decodeE decodeWith at h
  split at h
  · rename_i r hr
    split at hr
    · rename_i st s hl
      simp only [Except.ok.injEq] at hr
      subst hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(decodeLoop_spec hl).1, (decodeLoop_spec hl).2.1⟩
    · cases hr
  · cases h

end JBIG2.Text
