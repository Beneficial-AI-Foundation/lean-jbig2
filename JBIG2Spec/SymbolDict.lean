import JBIG2Spec.Text
import JBIG2Spec.Generic
import JBIG2Spec.Mmr
import JBIG2Spec.HuffmanTables

/-!
# Spec: the symbol dictionary decoding procedure (T.88 6.5)

Plan.md §4 (C9), §5.2 "Symbol dictionaries and text regions". T.88 (08/2018) 6.5: input
parameters (6.5.2, Table 13), the decoding procedure (6.5.5), height class delta height (6.5.6),
delta width (6.5.7), the symbol bitmap (6.5.8: direct-coded 6.5.8.1 / Table 16; refinement and
aggregate 6.5.8.2, REFAGGNINST 6.5.8.2.1, one instance 6.5.8.2.2 / Table 18, several instances
by a nested text region 6.5.8.2 step 2 / Table 17, SBSYMCODES and SBSYMCODELEN 6.5.8.2.3, SBSYMS
6.5.8.2.4), the height class collective bitmap (6.5.9, Table 19) and the exported symbols
(6.5.10). Header fields: 7.4.2.1 (`JBIG2.SymbolDictHeader`).

## Shape

As `JBIG2.Spec.Text`, the procedure of 6.5.5 is written **once** over an abstract back end
`Source σ`: `int` (`iadh`, `iadw`, `iaai`, `iaex`, and `iardx`/`iardy` of a one-instance
refinement), `symbolId`, `direct` (a direct-coded symbol, 6.5.8.1), `refine` (the refinement of
6.5.8.2.2), `aggregate` (the nested text region of Table 17) and `collective` (6.5.9). `decode`
is the procedure; `arithSource` gives `decodeArith` and `huffSource` gives `decodeHuffman`.

* **Arithmetic** (SDHUFF = 0): every integer through `JBIG2.Spec.IntCodeEquiv.specCall` on one
  `IntCxs` (IADH, IADW, IAAI, IAEX and the text-region kinds IADT … IARDY, and `IAID` with
  SBSYMCODELEN = ⌈log₂(SDNUMINSYMS + SDNUMNEWSYMS)⌉), so C9 (5.8) can use `c3_interleaved`;
  direct symbols by `Spec.Generic.decode` on **one generic context list shared by all symbols**
  (GB_stats; in and out, for "bitmap coding context used / retained", 7.4.2.1.1 bits 8–9);
  refinements and aggregates by `Spec.Refine.decode` / `Spec.Text.decodeArith` on one
  refinement context list (GR_stats, also in and out). The integer contexts of the nested text
  regions (IADT, IAFS, …, IAID) are shared across all aggregate and refinement symbols of the
  dictionary (jbig2dec allocates them once per dictionary; hayro `get_or_insert_with`).
* **Huffman** (SDHUFF = 1): HCDH, DW, BMSIZE, REFAGGNINST by the tables `HuffTables` (selected
  by the segment layer, task 5.6, from 7.4.2.1.1 bits 2–7 and referred table segments); EXRUNLENGTH
  by Table B.1; a one-instance refinement reads its ID as max(SBSYMCODELEN, 1) raw bits, RDX and
  RDY by Table B.15, BMSIZE by Table B.1, byte-aligns and decodes the refinement from the next
  BMSIZE bytes with a fresh `INITDEC` and the dictionary's refinement contexts (as
  `Spec.Text.huffRefine`); an aggregate is a Huffman text region (`Spec.Text.huffSource`) with
  Tables B.6 (FS), B.8 (DS), B.11 (DT), B.15 (RDW, RDH, RDX, RDY), B.1 (RSIZE) and SBSYMCODES =
  a uniform code of max(SBSYMCODELEN, 1) bits. With SDREFAGG = 0 the symbols of a height class
  are cut from its collective bitmap (6.5.9): BMSIZE, byte alignment, then either
  HCHEIGHT · ⌈TOTWIDTH / 8⌉ uncompressed bytes (BMSIZE = 0) or the MMR data of BMSIZE bytes
  (`Spec.Mmr.decode`); the bit position moves past those bytes.

Everything is in `Int`/`Nat`, unbounded (no 32-bit wrap). Termination is structural: the symbols
of a height class are bounded by the symbols still to decode, the height classes by
`heightClassFuel`, the export runs by `exportRunLimit`.
The caller checks SDNUMNEWSYMS against `Limits.maxSymbolsPerDict` before calling.

## Procedure (6.5.5, as quoted by SerenityOS)

1–3. SDNEWSYMS empty, HCHEIGHT = 0, NSYMSDECODED = 0.
4. While NSYMSDECODED < SDNUMNEWSYMS: decode HCDH, HCHEIGHT += HCDH, SYMWIDTH = TOTWIDTH = 0,
   HCFIRSTSYM = NSYMSDECODED; then per symbol decode DW (OOB ends the class), SYMWIDTH += DW,
   TOTWIDTH += SYMWIDTH, and unless SDHUFF = 1 ∧ SDREFAGG = 0 decode the SYMWIDTH × HCHEIGHT
   bitmap (6.5.8); NSYMSDECODED += 1. With SDHUFF = 1 ∧ SDREFAGG = 0 the collective bitmap of the
   class (TOTWIDTH × HCHEIGHT) is decoded and split left to right by the symbol widths.
5. Export (6.5.10): start at EXINDEX = 0, CUREXFLAG = 0. Decode EXRUNLENGTH, set that many
   flags to CUREXFLAG, advance EXINDEX and flip CUREXFLAG. Stop when EXINDEX equals the
   total. Export the flagged symbols of SDINSYMS ++ SDNEWSYMS in order.

6.5.8.2: REFAGGNINST (IAAI / SDHUFFAGGINST); = 1: decode ID, RDX, RDY and refine SBSYMS[ID]
(Table 18: GRW = SYMWIDTH, GRH = HCHEIGHT, GRTEMPLATE = SDRTEMPLATE, GRREFERENCEDX = RDX,
GRREFERENCEDY = RDY, TPGRON = 0, GRAT = SDRAT); > 1: a text region (Table 17: SBW = SYMWIDTH,
SBH = HCHEIGHT, SBNUMINSTANCES = REFAGGNINST, SBSTRIPS = 1, SBSYMS = SDINSYMS ++ the
NSYMSDECODED symbols decoded so far, SBDEFPIXEL = 0, SBCOMBOP = OR, TRANSPOSED = 0,
REFCORNER = TOPLEFT, SBDSOFFSET = 0, SBREFINE = 1, SBRTEMPLATE = SDRTEMPLATE, SBRAT = SDRAT).

## Strictness choices (errors = `none`) and their sources

* OOB for HCDH, REFAGGNINST, EXRUNLENGTH, RDX, RDY: error (all three sources).
* HCHEIGHT < 0 or SYMWIDTH < 0: error (jbig2dec, hayro). Width 0 and height 0 are accepted (no
  source refuses them).
* A non-OOB DW when SDNUMNEWSYMS symbols are already decoded: error (SerenityOS, hayro; jbig2dec
  warns and ends the class).
* Height classes without symbols consume the dictionary's structural work budget
  `emptyClassLimit`. These classes still update HCHEIGHT and consume collective data.
* REFAGGNINST = 1 is decoded by 6.5.8.2.2 (ID, RDX, RDY, one refinement), never as a
  one-instance text region (all three sources; T.88's own Annex H example needs it). The UBC
  streams `042_13`/`042_14` (dated 03/1999, before T.88) code it the other way and are refused:
  `docs/deviations-from-spec.md` §1 (task 6.10).
* REFAGGNINST ≤ 0: error (jbig2dec, hayro). Symbol ID ≥ SDNUMINSYMS + NSYMSDECODED in a
  one-instance refinement: error (all three).
* EXRUNLENGTH < 0 or EXINDEX + EXRUNLENGTH > SDNUMINSYMS + SDNUMNEWSYMS: error (hayro; jbig2dec
  caps the run). Zero-length runs toggle the flag. Redundant runs consume the same
  structural work budget as other runs (see `exportRunLimit`).
* Number of exported symbols ≠ SDNUMEXSYMS: error (SerenityOS, hayro; jbig2dec caps).
* Step 5 of 6.5.10 tests completion after the first run. With no input or new symbols,
  exactly one zero must be decoded. A missing Huffman code truncates. With no arithmetic
  bytes, implicit MQ fill yields a negative IAEX, rejected as a malformed run.
* Uncompressed collective bitmap: the row padding bits are ignored (jbig2dec, hayro;
  SerenityOS refuses non-zero padding). Not enough bytes: error.
* Huffman one-instance refinement: fresh `INITDEC` on the BMSIZE bytes (SerenityOS, hayro;
  jbig2dec decodes from the segment-wide arithmetic state and treats BMSIZE = 0 specially — not
  followed), ID on max(SBSYMCODELEN, 1) bits (SerenityOS, hayro; jbig2dec SBSYMCODELEN bits).

## Sources: secondary only

The T.88 text was not available (`docs/standard.md` §1.1). The procedure is SerenityOS
`JBIG2Loader.cpp` @5ed64982 `symbol_dictionary_decoding_procedure`, which quotes 6.5.5–6.5.10
step by step, cross-checked against jbig2dec `jbig2_symbol_dict.c` @27817ffb
`jbig2_decode_symbol_dict` and hayro-jbig2 `src/decode/symbol.rs` @82b252bc (read only).
Re-check against the text.

## Completeness

`decodeArith` and `decodeHuffman` are complete for the dictionary data given the parameters:
table selection from the flags and referred table segments, the input symbols from referred
dictionaries, and the context reuse rules (which contexts a dictionary inherits and keeps) are
the segment layer's (task 5.6). The bit list of `decodeHuffman` must be the remainder of a
byte-aligned bit list (as `JBIG2.bitsOf` of the segment data).
-/

namespace JBIG2.Spec.SymbolDict

open JBIG2 (ATPixel)
open JBIG2.Spec (Bitmap)
open JBIG2.Spec.IntCodeEquiv (IntCxs specCall)

/-! ## Parameters -/

/-- The parameters of the symbol dictionary decoding procedure (6.5.2, Table 13), without the
Huffman tables (`HuffTables`) and the contexts (arguments of the decoders). -/
structure Params where
  /-- SDHUFF. -/
  huff : Bool
  /-- SDREFAGG. -/
  refAgg : Bool
  /-- SDTEMPLATE. -/
  template : Nat
  /-- SDAT: the generic AT pixels (4 for SDTEMPLATE = 0, else 1; none with SDHUFF = 1). -/
  atPixels : List ATPixel
  /-- SDRTEMPLATE. -/
  rTemplate : Nat
  /-- SDRAT: the refinement AT pixels (2 for SDRTEMPLATE = 0). -/
  rAtPixels : List ATPixel
  /-- SDINSYMS, the input symbols (SDNUMINSYMS = its length). -/
  inputSymbols : List Bitmap
  /-- SDNUMNEWSYMS. -/
  numNewSyms : Nat
  /-- SDNUMEXSYMS. -/
  numExSyms : Nat
  deriving Repr, Inhabited

/-- The parameters from a parsed symbol dictionary header (7.4.2.1) and the input symbols. -/
def Params.ofHeader (hd : SymbolDictHeader) (inputs : List Bitmap) : Params where
  huff := hd.flags.huff
  refAgg := hd.flags.refAgg
  template := hd.flags.template
  atPixels := hd.atPixels
  rTemplate := hd.flags.rTemplate
  rAtPixels := hd.refAtPixels
  inputSymbols := inputs
  numNewSyms := hd.numNewSyms
  numExSyms := hd.numExSyms

/-- SDNUMINSYMS + SDNUMNEWSYMS. -/
def Params.total (p : Params) : Nat := p.inputSymbols.length + p.numNewSyms

/-- ⌈log₂ n⌉ (0 for n ≤ 1): the least `L` with `n ≤ 2 ^ L`. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-- SBSYMCODELEN of 6.5.8.2.3: ⌈log₂(SDNUMINSYMS + SDNUMNEWSYMS)⌉. -/
def Params.codeLen (p : Params) : Nat := ceilLog2 p.total

/-- SDHUFF = 1 and SDREFAGG = 0: symbols come from height class collective bitmaps (6.5.9). -/
def Params.collective (p : Params) : Bool := p.huff && !p.refAgg

/-- Table 16: the generic region parameters of a direct-coded `w × h` symbol (MMR = 0,
GBTEMPLATE = SDTEMPLATE, TPGDON = 0, USESKIP = 0, GBAT = SDAT, no extended template). -/
def genericParams (p : Params) (w h : Nat) : Generic.Params where
  width := w
  height := h
  gbTemplate := p.template
  ext := false
  tpgdon := false
  atPixels := p.atPixels
  skip := none

/-- Table 18: the refinement parameters of a one-instance refinement/aggregate symbol of size
`w × h` refining `ref` with RDX, RDY (TPGRON = 0). -/
def refineParams (p : Params) (w h : Nat) (ref : Bitmap) (rdx rdy : Int) : Refine.Params where
  width := w
  height := h
  grTemplate := p.rTemplate
  reference := ref
  refDX := rdx
  refDY := rdy
  tpgron := false
  atPixels := p.rAtPixels

/-- Table 17: the text region parameters of an aggregate symbol of size `w × h` with `n`
instances over the symbols `syms` (SDINSYMS ++ the new symbols decoded so far). -/
def aggParams (p : Params) (w h n : Nat) (syms : List Bitmap) : Text.Params where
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

/-! ## The decoding back end -/

/-- A decoding back end with state `σ` (module doc). -/
structure Source (σ : Type) where
  /-- Decode an integer of this kind: `none` = failure, `some (none, _)` = OOB. -/
  int : IntDecode.IAxKind → σ → Option (Option Int × σ)
  /-- Decode the symbol ID of a one-instance refinement (6.5.8.2.2). -/
  symbolId : σ → Option (Nat × σ)
  /-- Decode a direct-coded `w × h` symbol bitmap (6.5.8.1). -/
  direct : Nat → Nat → σ → Option (Bitmap × σ)
  /-- Decode a refinement region with these parameters (6.5.8.2.2). -/
  refine : Refine.Params → σ → Option (Bitmap × σ)
  /-- Decode an aggregate symbol as a text region with these parameters (Table 17). -/
  aggregate : Text.Params → σ → Option (Bitmap × σ)
  /-- Decode the `TOTWIDTH × HCHEIGHT` collective bitmap of a height class (6.5.9). -/
  collective : Nat → Nat → σ → Option (Bitmap × σ)

/-- An integer that must not be OOB: OOB is an error. -/
def Source.value {σ : Type} (src : Source σ) (t : IntDecode.IAxKind) (s : σ) :
    Option (Int × σ) :=
  match src.int t s with
  | some (some v, s') => some (v, s')
  | _ => none

/-- A back end whose bitmaps have the requested sizes. -/
structure Source.Sized {σ : Type} (src : Source σ) : Prop where
  /-- A direct-coded symbol is `w × h`. -/
  direct : ∀ {w h : Nat} {s s' : σ} {b : Bitmap}, src.direct w h s = some (b, s') →
    b.width = w ∧ b.height = h
  /-- A refinement region has the size of its parameters. -/
  refine : ∀ {rp : Refine.Params} {s s' : σ} {b : Bitmap}, src.refine rp s = some (b, s') →
    b.width = rp.width ∧ b.height = rp.height
  /-- An aggregate has the size of its text region. -/
  aggregate : ∀ {tp : Text.Params} {s s' : σ} {b : Bitmap},
    src.aggregate tp s = some (b, s') → b.width = tp.width ∧ b.height = tp.height
  /-- A collective bitmap has the height of its class. -/
  collective : ∀ {w h : Nat} {s s' : σ} {b : Bitmap}, src.collective w h s = some (b, s') →
    b.height = h

/-! ## Symbol bitmaps (6.5.8) -/

/-- 6.5.8.2.2: a one-instance refinement of size `w × h` over the symbols `syms`: ID, RDX,
RDY, then the refinement of SBSYMS[ID]; `none` when ID ≥ the number of symbols. -/
def refineOne {σ : Type} (p : Params) (src : Source σ) (w h : Nat) (syms : List Bitmap)
    (s : σ) : Option (Bitmap × σ) :=
  match src.symbolId s with
  | none => none
  | some (id, s) =>
    match src.value .iardx s with
    | none => none
    | some (rdx, s) =>
      match src.value .iardy s with
      | none => none
      | some (rdy, s) =>
        match syms[id]? with
        | none => none
        | some ref => src.refine (refineParams p w h ref rdx rdy) s

/-- 6.5.8: the bitmap of a `w × h` symbol, `syms` = SDINSYMS ++ the new symbols decoded so far.
SDREFAGG = 0: direct-coded; SDREFAGG = 1: REFAGGNINST, then one refinement (= 1) or an
aggregate text region (> 1); REFAGGNINST ≤ 0 is an error. -/
def symbolBitmap {σ : Type} (p : Params) (src : Source σ) (w h : Nat) (syms : List Bitmap)
    (s : σ) : Option (Bitmap × σ) :=
  if p.refAgg then
    match src.value .iaai s with
    | none => none
    | some (n, s) =>
      if n ≤ 0 then none
      else if n = 1 then refineOne p src w h syms s
      else src.aggregate (aggParams p w h n.toNat syms) s
  else src.direct w h s

/-! ## Height classes (6.5.5 step 4) -/

/-- 6.5.5 step 4 c ii–iii for a symbol of width `w`: record the width, and (unless the class
is collective) decode its bitmap over `prior ++ bs` (`prior` = SDINSYMS ++ the symbols of the
earlier classes, `bs` = those of this class). -/
def addSymbol {σ : Type} (p : Params) (src : Source σ) (h : Nat) (prior : List Bitmap)
    (w : Nat) (ws : List Nat) (bs : List Bitmap) (s : σ) :
    Option (List Nat × List Bitmap × σ) :=
  if p.collective then some (ws ++ [w], bs, s)
  else (symbolBitmap p src w h (prior ++ bs) s).map fun r => (ws ++ [w], bs ++ [r.1], r.2)

/-- 6.5.5 step 4 c: the symbols of a height class of height `h`, `m` = symbols still allowed
(SDNUMNEWSYMS − NSYMSDECODED), `symW` = SYMWIDTH. Returns the widths and (unless collective)
the bitmaps of the class. DW = OOB ends the class; a further symbol beyond `m` is an error. -/
def classLoop {σ : Type} (p : Params) (src : Source σ) (h : Nat) (prior : List Bitmap) :
    Nat → Int → List Nat → List Bitmap → σ → Option (List Nat × List Bitmap × σ)
  | 0, _, ws, bs, s =>
    match src.int .iadw s with
    | some (none, s) => some (ws, bs, s)
    | _ => none
  | m + 1, symW, ws, bs, s =>
    match src.int .iadw s with
    | none => none
    | some (none, s) => some (ws, bs, s)
    | some (some dw, s) =>
      if symW + dw < 0 then none else
      match addSymbol p src h prior (symW + dw).toNat ws bs s with
      | none => none
      | some (ws, bs, s) => classLoop p src h prior m (symW + dw) ws bs s

/-- Columns `x … x + w − 1` of `b`. -/
def columns (b : Bitmap) (x w : Nat) : Bitmap :=
  ⟨w, b.height, b.rows.map fun r => (r.drop x).take w⟩

/-- 6.5.5 step 4 d: the collective bitmap cut left to right into symbols of widths `ws`. -/
def splitColumns (b : Bitmap) : Nat → List Nat → List Bitmap
  | _, [] => []
  | x, w :: ws => columns b x w :: splitColumns b (x + w) ws

/-- 6.5.5 step 4 d: the symbols of a finished class — for a collective class the
`TOTWIDTH × h` collective bitmap (6.5.9) split by the widths `ws`, otherwise `bs`. -/
def finishClass {σ : Type} (p : Params) (src : Source σ) (h : Nat) (ws : List Nat)
    (bs : List Bitmap) (s : σ) : Option (List Bitmap × σ) :=
  if p.collective then
    (src.collective ws.sum h s).map fun r => (splitColumns r.1 0 ws, r.2)
  else some (bs, s)

/-- The variables of 6.5.5 between height classes. -/
structure Loop where
  /-- SDNEWSYMS decoded so far. -/
  newSyms : List Bitmap
  /-- The decoded size (SYMWIDTH, HCHEIGHT) of every new symbol so far (its length is
  NSYMSDECODED; its widths generalise SDNEWSYMWIDTHS). -/
  sizes : List (Nat × Nat)
  /-- HCHEIGHT. -/
  hcHeight : Nat
  deriving Repr, Inhabited

/-- HCHEIGHT + HCDH, `none` when negative. -/
def nextHeight (h : Nat) (dh : Int) : Option Nat :=
  if (h : Int) + dh < 0 then none else some ((h : Int) + dh).toNat

/-- The state after a height class of height `h` with widths `ws` and symbols `bms`. -/
def Loop.addClass (st : Loop) (h : Nat) (ws : List Nat) (bms : List Bitmap) : Loop :=
  { newSyms := st.newSyms ++ bms, sizes := st.sizes ++ ws.map (·, h), hcHeight := h }

/-- Structural work limit for empty height classes per dictionary. Step 4 of
6.5.5 permits an immediate OOB. Allow one empty class per new symbol plus
1024 extra classes even when the dictionary has very few new symbols. -/
def emptyClassLimit (numNewSyms : Nat) : Nat := numNewSyms + 1024

/-- Each completed class either adds at least one symbol or consumes one
empty-class credit. One extra step allows the final completion check. -/
def heightClassFuel (numNewSyms : Nat) : Nat := numNewSyms + emptyClassLimit numNewSyms + 1

/-- 6.5.5 step 4: the height classes. `fuel` bounds the classes, `empties` the classes without
symbols still accepted (module doc). Stops when NSYMSDECODED ≥ SDNUMNEWSYMS (step 4 a). -/
def heightLoop {σ : Type} (p : Params) (src : Source σ) :
    Nat → Nat → Loop → σ → Option (Loop × σ)
  | 0, _, st, s => if p.numNewSyms ≤ st.sizes.length then some (st, s) else none
  | fuel + 1, empties, st, s =>
    if p.numNewSyms ≤ st.sizes.length then some (st, s) else
    match src.value .iadh s with
    | none => none
    | some (dh, s) =>
      match nextHeight st.hcHeight dh with
      | none => none
      | some h =>
        match classLoop p src h (p.inputSymbols ++ st.newSyms)
            (p.numNewSyms - st.sizes.length) 0 [] [] s with
        | none => none
        | some (ws, bs, s) =>
          match finishClass p src h ws bs s with
          | none => none
          | some (bms, s) =>
            match ws with
            | [] =>
              match empties with
              | 0 => none
              | e + 1 => heightLoop p src fuel e (st.addClass h ws bms) s
            | _ :: _ => heightLoop p src fuel empties (st.addClass h ws bms) s

/-! ## Exported symbols (6.5.10) -/

/-- Structural work limit on 6.5.10 export runs per dictionary. The baseline
`2 * total + 2` covers every canonical flag sequence. Allow 1024 extra runs
across the dictionary because zero-length runs can toggle the flag repeatedly
without advancing EXINDEX. This is a decoder resource policy. -/
def exportRunLimit (total : Nat) : Nat := 2 * total + 2 + 1024

/-- 6.5.10 steps 2–5: EXINDEX = `index`, CUREXFLAG = `cur`, the flags so far; `fuel` bounds the
runs. A negative run or one past SDNUMINSYMS + SDNUMNEWSYMS (`total`) is an error. -/
def exportLoop {σ : Type} (src : Source σ) (total : Nat) :
    Nat → Nat → Bool → List Bool → σ → Option (List Bool × σ)
  | 0, _, _, _, _ => none
  | fuel + 1, index, cur, flags, s =>
    match src.value .iaex s with
    | none => none
    | some (run, s) =>
      if run < 0 ∨ total < index + run.toNat then none
      else
        let flags := flags ++ List.replicate run.toNat cur
        if index + run.toNat = total then some (flags, s)
        else exportLoop src total fuel (index + run.toNat) (!cur) flags s

/-- 6.5.10 steps 6–8: the symbols whose flag is 1, in order. -/
def selectExported : List Bitmap → List Bool → List Bitmap
  | b :: bs, f :: fs => if f then b :: selectExported bs fs else selectExported bs fs
  | _, _ => []

/-! ## The procedure (6.5.5) -/

/-- The result of the procedure. -/
structure Result where
  /-- SDEXSYMS, the exported symbols. -/
  exported : List Bitmap
  /-- SDNEWSYMS, the new symbols. -/
  newSymbols : List Bitmap
  /-- The decoded (SYMWIDTH, HCHEIGHT) of each new symbol. -/
  sizes : List (Nat × Nat)
  deriving Repr, Inhabited

/-- The result from the final loop variables and the export flags; `none` when the number of
exported symbols is not SDNUMEXSYMS. -/
def finish (p : Params) (st : Loop) (flags : List Bool) : Option Result :=
  if (selectExported (p.inputSymbols ++ st.newSyms) flags).length = p.numExSyms then
    some { exported := selectExported (p.inputSymbols ++ st.newSyms) flags,
           newSymbols := st.newSyms, sizes := st.sizes }
  else none

/-- **The symbol dictionary decoding procedure (6.5.5)** over the back end `src` from state
`s`: the exported and new symbols and the back-end state, or `none` on error. -/
def decode {σ : Type} (p : Params) (src : Source σ) (s : σ) : Option (Result × σ) :=
  match heightLoop p src (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms)
      ⟨[], [], 0⟩ s with
  | none => none
  | some (st, s) =>
    match exportLoop src p.total (exportRunLimit p.total) 0 false [] s with
    | none => none
    | some (flags, s) => (finish p st flags).map (·, s)

/-! ## The arithmetic back end -/

/-- The state of the arithmetic back end: the spec MQ decoder, the integer contexts (every
`IAx` kind and `IAID` with SBSYMCODELEN), the generic contexts (GB_stats) and the refinement
contexts (GR_stats). -/
structure ArithState where
  /-- The MQ decoder registers and data. -/
  mq : MQ.State
  /-- The integer contexts. -/
  ints : IntCxs
  /-- The generic region contexts. -/
  gb : MQ.Contexts
  /-- The refinement contexts. -/
  gr : MQ.Contexts

/-- The arithmetic back end (SDHUFF = 0) for the dictionary `p` (module doc). -/
def arithSource (p : Params) : Source ArithState where
  int t st :=
    let r := specCall p.codeLen st.mq st.ints (.iax t)
    some (r.1, { st with mq := r.2.1, ints := r.2.2 })
  symbolId st :=
    let r := IntCode.decodeIAID p.codeLen st.mq st.ints.iaid
    some (r.1, { st with mq := r.2.1, ints := { st.ints with iaid := r.2.2 } })
  direct w h st :=
    (Generic.decode (genericParams p w h) st.mq st.gb).map fun r =>
      (r.1, { st with mq := r.2.1, gb := r.2.2 })
  refine rp st :=
    (Refine.decode rp st.mq st.gr).map fun r => (r.1, { st with mq := r.2.1, gr := r.2.2 })
  aggregate tp st :=
    (Text.decodeArith tp st.mq st.ints st.gr).map fun r =>
      (r.1, { st with mq := r.2.1, ints := r.2.2.1, gr := r.2.2.2 })
  collective _ _ _ := none

/-- **The arithmetic symbol dictionary decoder** (SDHUFF = 0; `none` when SDHUFF = 1): from MQ
state `s`, integer contexts `ints`, generic contexts `gb` and refinement contexts `gr`; returns
the result and the final state (contexts to retain included). -/
def decodeArith (p : Params) (s : MQ.State) (ints : IntCxs) (gb gr : MQ.Contexts) :
    Option (Result × ArithState) :=
  if p.huff then none else decode p (arithSource p) ⟨s, ints, gb, gr⟩

/-- Number of generic contexts of the dictionary (`2 ^ bits` of SDTEMPLATE; 0 if invalid). -/
def genericContextCount (p : Params) : Nat := Generic.contextCount (genericParams p 0 0)

/-- Number of refinement contexts of the dictionary (of SDRTEMPLATE when SDREFAGG = 1). -/
def refineContextCount (p : Params) : Nat :=
  if p.refAgg then
    match Refine.Template.ofGrTemplate p.rTemplate with
    | some t => t.contextCount
    | none => 0
  else 0

/-- A dictionary alone: `INITDEC` on `data`, all contexts reset. -/
def decodeArithFresh (p : Params) (data : List UInt8) : Option Result :=
  (decodeArith p (MQ.initdec data) (IntCxs.fresh p.codeLen)
    (MQ.freshContexts (genericContextCount p)) (MQ.freshContexts (refineContextCount p))).map
    (·.1)

/-! ## The Huffman back end -/

/-- The Huffman tables of a dictionary selected by the segment layer (task 5.6). -/
structure HuffTables where
  /-- SDHUFFDH. -/
  dh : Huffman.CodedTable
  /-- SDHUFFDW. -/
  dw : Huffman.CodedTable
  /-- SDHUFFBMSIZE. -/
  bmSize : Huffman.CodedTable
  /-- SDHUFFAGGINST. -/
  aggInst : Huffman.CodedTable

/-- The uniform code of `n` values on `len` bits (value `i` coded as `i`). -/
def uniformTable (n len : Nat) : Huffman.CodedTable :=
  (Huffman.assignCodes ((List.range n).map fun (i : Nat) => ⟨len, 0, (i : Int), .normal⟩)).getD []

/-- The text region tables of an aggregate symbol and of a one-instance refinement (Table 17,
6.5.8.2.3): B.6, B.8, B.11, B.15 ×4, B.1, and SBSYMCODES uniform on max(SBSYMCODELEN, 1) bits. -/
def aggTables (p : Params) : Text.HuffTables where
  fs := Huffman.codedB6
  ds := Huffman.codedB8
  dt := Huffman.codedB11
  rdw := Huffman.codedB15
  rdh := Huffman.codedB15
  rdx := Huffman.codedB15
  rdy := Huffman.codedB15
  rsize := Huffman.codedB1
  symCodes := uniformTable p.total (max p.codeLen 1)

/-- The bits after byte alignment (the remainder of a byte-aligned list). -/
def align (bits : List Bool) : List Bool := bits.drop (bits.length % 8)

/-- `h` rows of `w` pixels, each row padded to `stride` bits (padding ignored). -/
def uncompressedRows (w stride : Nat) : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | n + 1, bits => bits.take w :: uncompressedRows w stride n (bits.drop stride)

/-- 6.5.9 step 3: a `w × h` uncompressed collective bitmap, rows padded to bytes. -/
def uncompressed (w h : Nat) (bits : List Bool) : Option (Bitmap × List Bool) :=
  if 8 * ((w + 7) / 8) * h ≤ bits.length then
    some (⟨w, h, uncompressedRows w (8 * ((w + 7) / 8)) h bits⟩,
      bits.drop (8 * ((w + 7) / 8) * h))
  else none

/-- 6.5.9 step 4 (Table 19): a `w × h` MMR collective bitmap in the next `n` bytes; the bits
after those bytes. -/
def mmrCollective (w h n : Nat) (bits : List Bool) : Option (Bitmap × List Bool) :=
  if 8 * n ≤ bits.length then
    match Mmr.decode w h (bits.take (8 * n)) with
    | .ok r => some (r.1, bits.drop (8 * n))
    | .error _ => none
  else none

/-- 6.5.9: BMSIZE (SDHUFFBMSIZE, ≥ 0), byte alignment, then the `w × h` collective bitmap,
uncompressed (BMSIZE = 0) or MMR (BMSIZE bytes). -/
def huffCollective (tb : HuffTables) (w h : Nat) (st : Text.HuffState) :
    Option (Bitmap × Text.HuffState) :=
  match Huffman.decode tb.bmSize st.bits with
  | some (some size, rest) =>
    if size < 0 then none
    else if size = 0 then
      (uncompressed w h (align rest)).map fun r => (r.1, { st with bits := r.2 })
    else (mmrCollective w h size.toNat (align rest)).map fun r => (r.1, { st with bits := r.2 })
  | _ => none

/-- The Huffman back end (SDHUFF = 1) for the dictionary `p` with tables `tb` (module doc). -/
def huffSource (p : Params) (tb : HuffTables) : Source Text.HuffState where
  int t st :=
    match t with
    | .iadh => Text.huffInt tb.dh st
    | .iadw => Text.huffInt tb.dw st
    | .iaai => Text.huffInt tb.aggInst st
    | .iaex => Text.huffInt Huffman.codedB1 st
    | .iardx => Text.huffInt Huffman.codedB15 st
    | .iardy => Text.huffInt Huffman.codedB15 st
    | _ => none
  symbolId st := (Text.readRaw (max p.codeLen 1) st.bits).map fun r => (r.1, { st with bits := r.2 })
  direct _ _ _ := none
  refine rp st := Text.huffRefine (aggTables p) rp st
  aggregate tp st := Text.decode tp (Text.huffSource tp (aggTables p)) st
  collective w h st := huffCollective tb w h st

/-- **The Huffman symbol dictionary decoder** (SDHUFF = 1; `none` when SDHUFF = 0): from the
bits of the dictionary data and the refinement contexts; returns the result, the bits left and
the refinement contexts. -/
def decodeHuffman (p : Params) (tb : HuffTables) (bits : List Bool) (gr : MQ.Contexts) :
    Option (Result × List Bool × MQ.Contexts) :=
  if p.huff then (decode p (huffSource p tb) ⟨bits, gr⟩).map fun r => (r.1, r.2.bits, r.2.gr)
  else none

/-! ## Theorems -/

/-- `ceilLog2 n` bits suffice for `n` values. -/
theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · rename_i h; simp only [Nat.pow_zero]; omega
  · rename_i h
    have := Nat.lt_log2_self (n := n - 1)
    rw [Nat.pow_succ]
    omega

/-- **Exported count**: a successful decode exports exactly SDNUMEXSYMS symbols. -/
theorem decode_exported_length {σ : Type} {p : Params} {src : Source σ} {s s' : σ}
    {r : Result} (h : decode p src s = some (r, s')) : r.exported.length = p.numExSyms := by
  unfold decode at h
  split at h; · cases h
  split at h; · cases h
  rename_i st _ _ _ flags _ _
  cases hf : finish p st flags with
  | none => rw [hf] at h; cases h
  | some q =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    unfold finish at hf
    split at hf
    · rename_i hl; cases hf; exact hl
    · cases hf

/-- The size of a bitmap. -/
def dims (b : Bitmap) : Nat × Nat := (b.width, b.height)

/-- A symbol bitmap has the requested size. -/
theorem symbolBitmap_dims {σ : Type} {p : Params} {src : Source σ} (hs : src.Sized)
    {w h : Nat} {syms : List Bitmap} {s s' : σ} {b : Bitmap}
    (hb : symbolBitmap p src w h syms s = some (b, s')) : dims b = (w, h) := by
  unfold symbolBitmap at hb
  split at hb
  · split at hb; · cases hb
    split at hb; · cases hb
    split at hb
    · unfold refineOne at hb
      split at hb; · cases hb
      split at hb; · cases hb
      split at hb; · cases hb
      split at hb; · cases hb
      have := hs.refine hb
      simp only [dims, this.1, this.2, refineParams]
    · have := hs.aggregate hb
      simp only [dims, this.1, this.2, aggParams]
  · have := hs.direct hb
    simp only [dims, this.1, this.2]

/-- The class loop adds at most `m` widths; outside collective mode it keeps the bitmaps in
step with the widths (all of height `h`). -/
theorem classLoop_spec {σ : Type} {p : Params} {src : Source σ} (hs : src.Sized) {h : Nat}
    {prior : List Bitmap} :
    ∀ (m : Nat) (symW : Int) (ws : List Nat) (bs : List Bitmap) (s : σ)
      {ws' : List Nat} {bs' : List Bitmap} {s' : σ},
      classLoop p src h prior m symW ws bs s = some (ws', bs', s') →
      (∃ added, ws' = ws ++ added ∧ added.length ≤ m) ∧
      (p.collective = true → bs' = bs) ∧
      (p.collective = false → bs.map dims = ws.map (·, h) → bs'.map dims = ws'.map (·, h))
  | 0, symW, ws, bs, s, ws', bs', s', hl => by
    unfold classLoop at hl
    split at hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      exact ⟨⟨[], by simp, by simp⟩, fun _ => rfl, fun _ h => h⟩
    · cases hl
  | m + 1, symW, ws, bs, s, ws', bs', s', hl => by
    unfold classLoop at hl
    split at hl
    · cases hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      exact ⟨⟨[], by simp, by simp⟩, fun _ => rfl, fun _ h => h⟩
    · split at hl; · cases hl
      split at hl; · cases hl
      rename_i dw s0 _ _ _ ws1 bs1 s1 hadd
      obtain ⟨⟨added, hws, hlen⟩, hc, hd⟩ := classLoop_spec hs m _ ws1 bs1 s1 hl
      unfold addSymbol at hadd
      split at hadd
      · rename_i hcol
        simp only [Option.some.injEq, Prod.mk.injEq] at hadd
        obtain ⟨rfl, rfl, rfl⟩ := hadd
        refine ⟨⟨(symW + dw).toNat :: added, by simp [hws], by simp; omega⟩, fun _ => hc hcol, ?_⟩
        intro hf; rw [hcol] at hf; cases hf
      · rename_i hcol
        cases hsb : symbolBitmap p src (symW + dw).toNat h (prior ++ bs) s0 with
        | none => rw [hsb] at hadd; cases hadd
        | some q =>
          rw [hsb] at hadd
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hadd
          obtain ⟨rfl, rfl, rfl⟩ := hadd
          refine ⟨⟨(symW + dw).toNat :: added, by simp [hws], by simp; omega⟩, ?_, ?_⟩
          · intro ht; simp only [Bool.not_eq_true] at hcol; rw [hcol] at ht; cases ht
          · intro _ hbs
            have hq := symbolBitmap_dims hs (b := q.1) (s' := q.2) (by rw [hsb])
            apply hd (by simpa using hcol)
            simp [hbs, hq]

/-- Splitting a bitmap gives one bitmap per width, of that width and the bitmap's height. -/
theorem splitColumns_dims (b : Bitmap) :
    ∀ (x : Nat) (ws : List Nat), (splitColumns b x ws).map dims = ws.map (·, b.height)
  | _, [] => rfl
  | x, w :: ws => by
    simp only [splitColumns, List.map_cons, splitColumns_dims b (x + w) ws]
    rfl

/-- A finished class has one symbol of size `(w, h)` per width `w`. -/
theorem finishClass_dims {σ : Type} {p : Params} {src : Source σ} (hs : src.Sized) {h : Nat}
    {ws : List Nat} {bs bms : List Bitmap} {s s' : σ}
    (hcol : p.collective = false → bs.map dims = ws.map (·, h))
    (hf : finishClass p src h ws bs s = some (bms, s')) : bms.map dims = ws.map (·, h) := by
  unfold finishClass at hf
  split at hf
  · cases hc : src.collective ws.sum h s with
    | none => rw [hc] at hf; cases hf
    | some q =>
      rw [hc] at hf
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, -⟩ := hf
      have := hs.collective (b := q.1) (s' := q.2) (by rw [hc])
      rw [splitColumns_dims, this]
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, -⟩ := hf
    exact hcol (by simpa using hc)

/-- The height loop keeps the new symbols in step with their decoded sizes and ends with
exactly SDNUMNEWSYMS of them. -/
theorem heightLoop_spec {σ : Type} {p : Params} {src : Source σ} (hs : src.Sized) :
    ∀ (fuel empties : Nat) (st : Loop) (s : σ) {st' : Loop} {s' : σ},
      st.newSyms.map dims = st.sizes → st.sizes.length ≤ p.numNewSyms →
      heightLoop p src fuel empties st s = some (st', s') →
      st'.newSyms.map dims = st'.sizes ∧ st'.sizes.length = p.numNewSyms
  | 0, empties, st, s, st', s', hinv, hle, hl => by
    unfold heightLoop at hl
    split at hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨hinv, by omega⟩
    · cases hl
  | fuel + 1, empties, st, s, st', s', hinv, hle, hl => by
    unfold heightLoop at hl
    split at hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨hinv, by omega⟩
    · split at hl; · cases hl
      split at hl; · cases hl
      split at hl; · cases hl
      rename_i hh _ _ ws bs s2 hcl
      split at hl; · cases hl
      rename_i bms s3 hfc
      obtain ⟨⟨added, hws, hlen⟩, hc1, hc2⟩ := classLoop_spec hs _ _ _ _ _ hcl
      have hb : bms.map dims = ws.map (·, hh) := by
        apply finishClass_dims hs _ hfc
        intro hf
        exact hc2 hf rfl
      have hinv' : (st.addClass hh ws bms).newSyms.map dims = (st.addClass hh ws bms).sizes := by
        simp only [Loop.addClass, List.map_append, hinv, hb]
      have hle' : (st.addClass hh ws bms).sizes.length ≤ p.numNewSyms := by
        simp only [Loop.addClass, List.length_append, List.length_map, hws, List.nil_append]
        omega
      split at hl
      · split at hl
        · cases hl
        · exact heightLoop_spec hs fuel _ _ _ hinv' hle' hl
      · exact heightLoop_spec hs fuel empties _ _ hinv' hle' hl

/-- **New symbols**: on success over a sized back end, the new symbols are SDNUMNEWSYMS
bitmaps whose sizes are the decoded (SYMWIDTH, HCHEIGHT). -/
theorem decode_newSymbols {σ : Type} {p : Params} {src : Source σ} (hs : src.Sized)
    {s s' : σ} {r : Result} (h : decode p src s = some (r, s')) :
    r.newSymbols.map dims = r.sizes ∧ r.sizes.length = p.numNewSyms := by
  unfold decode at h
  split at h; · cases h
  rename_i st s1 hh
  split at h; · cases h
  rename_i flags _ _
  have hst := heightLoop_spec hs _ _ _ _ rfl (by simp) hh
  cases hf : finish p st flags with
  | none => rw [hf] at h; cases h
  | some q =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    unfold finish at hf
    split at hf
    · cases hf; exact hst
    · cases hf

/-- The arithmetic back end is sized. -/
theorem arithSource_sized (p : Params) : (arithSource p).Sized where
  direct := by
    intro w h s s' b hb
    simp only [arithSource] at hb
    cases hg : Generic.decode (genericParams p w h) s.mq s.gb with
    | none => rw [hg] at hb; cases hb
    | some q =>
      rw [hg] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact Generic.decode_dims hg
  refine := by
    intro rp s s' b hb
    simp only [arithSource] at hb
    cases hg : Refine.decode rp s.mq s.gr with
    | none => rw [hg] at hb; cases hb
    | some q =>
      rw [hg] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact Refine.decode_dims hg
  aggregate := by
    intro tp s s' b hb
    simp only [arithSource] at hb
    cases hg : Text.decodeArith tp s.mq s.ints s.gr with
    | none => rw [hg] at hb; cases hb
    | some q =>
      rw [hg] at hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact Text.decodeArith_dims hg
  collective := by
    intro w h s s' b hb
    simp only [arithSource] at hb
    cases hb

/-- An MMR decode has the requested height. -/
theorem mmr_decode_height {w h : Nat} {bits rest : List Bool} {b : Bitmap}
    (hm : Mmr.decode w h bits = .ok (b, rest)) : b.height = h := by
  unfold Mmr.decode at hm
  split at hm
  · cases hm
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    rfl

/-- A Huffman collective bitmap has the height of its class. -/
theorem huffCollective_height {tb : HuffTables} {w h : Nat} {st st' : Text.HuffState}
    {b : Bitmap} (hc : huffCollective tb w h st = some (b, st')) : b.height = h := by
  unfold huffCollective at hc
  split at hc
  · split at hc
    · cases hc
    · split at hc
      · cases hu : uncompressed w h (align _) with
        | none => rw [hu] at hc; cases hc
        | some q =>
          rw [hu] at hc
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          unfold uncompressed at hu
          split at hu
          · cases hu; rfl
          · cases hu
      · cases hu : mmrCollective w h _ (align _) with
        | none => rw [hu] at hc; cases hc
        | some q =>
          rw [hu] at hc
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          unfold mmrCollective at hu
          split at hu
          · split at hu
            · rename_i r hm
              simp only [Option.some.injEq] at hu
              subst hu
              exact mmr_decode_height (rest := r.2) (by rw [hm])
            · cases hu
          · cases hu
  · cases hc

/-- The Huffman back end is sized. -/
theorem huffSource_sized (p : Params) (tb : HuffTables) : (huffSource p tb).Sized where
  direct := by
    intro w h s s' b hb
    simp only [huffSource] at hb
    cases hb
  refine := by
    intro rp s s' b hb
    simp only [huffSource] at hb
    unfold Text.huffRefine at hb
    simp only at hb
    split at hb
    · split at hb
      · cases hb
      · split at hb
        · cases hg : Refine.decode rp _ s.gr with
          | none => rw [hg] at hb; cases hb
          | some q =>
            rw [hg] at hb
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, -⟩ := hb
            exact Refine.decode_dims hg
        · cases hb
    · cases hb
  aggregate := by
    intro tp s s' b hb
    simp only [huffSource] at hb
    exact Text.decode_dims hb
  collective := by
    intro w h s s' b hb
    simp only [huffSource] at hb
    exact huffCollective_height hb

/-- **Exported count** of the arithmetic decoder. -/
theorem decodeArith_exported_length {p : Params} {s : MQ.State} {ints : IntCxs}
    {gb gr : MQ.Contexts} {r : Result × ArithState} (h : decodeArith p s ints gb gr = some r) :
    r.1.exported.length = p.numExSyms := by
  unfold decodeArith at h
  split at h; · cases h
  exact decode_exported_length (s' := r.2) h

/-- **New symbols** of the arithmetic decoder: SDNUMNEWSYMS of them, of the decoded sizes. -/
theorem decodeArith_newSymbols {p : Params} {s : MQ.State} {ints : IntCxs}
    {gb gr : MQ.Contexts} {r : Result × ArithState} (h : decodeArith p s ints gb gr = some r) :
    r.1.newSymbols.map dims = r.1.sizes ∧ r.1.sizes.length = p.numNewSyms := by
  unfold decodeArith at h
  split at h; · cases h
  exact decode_newSymbols (arithSource_sized p) (s' := r.2) h

/-- **Exported count** of the Huffman decoder. -/
theorem decodeHuffman_exported_length {p : Params} {tb : HuffTables} {bits : List Bool}
    {gr : MQ.Contexts} {r : Result × List Bool × MQ.Contexts}
    (h : decodeHuffman p tb bits gr = some r) : r.1.exported.length = p.numExSyms := by
  unfold decodeHuffman at h
  split at h
  · cases hd : decode p (huffSource p tb) ⟨bits, gr⟩ with
    | none => rw [hd] at h; cases h
    | some q =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact decode_exported_length (s' := q.2) (by rw [hd])
  · cases h

/-- **New symbols** of the Huffman decoder: SDNUMNEWSYMS of them, of the decoded sizes. -/
theorem decodeHuffman_newSymbols {p : Params} {tb : HuffTables} {bits : List Bool}
    {gr : MQ.Contexts} {r : Result × List Bool × MQ.Contexts}
    (h : decodeHuffman p tb bits gr = some r) :
    r.1.newSymbols.map dims = r.1.sizes ∧ r.1.sizes.length = p.numNewSyms := by
  unfold decodeHuffman at h
  split at h
  · cases hd : decode p (huffSource p tb) ⟨bits, gr⟩ with
    | none => rw [hd] at h; cases h
    | some q =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact decode_newSymbols (huffSource_sized p tb) (s' := q.2) (by rw [hd])
  · cases h

/-! ## Checks -/

section Checks

-- SBSYMCODELEN = ⌈log₂ n⌉.
#guard [0, 1, 2, 3, 4, 5, 8, 9].map ceilLog2 == [0, 0, 1, 2, 2, 3, 3, 4]

-- Uniform SBSYMCODES: value `i` is coded by `i` on `len` bits.
#guard Huffman.decode (uniformTable 3 2) [true, false, true] == some (some 2, [true])

/-- A scripted back end: integers (`none` = OOB) from a list; direct symbols all black;
refinement returns a white bitmap of the requested size; collective bitmaps are columns
`x` black iff `x` is even. -/
private def script : Source (List (Option Int)) where
  int _ s := match s with | v :: rest => some (v, rest) | [] => none
  symbolId s := match s with | some v :: rest => some (v.toNat, rest) | _ => none
  direct w h s := some (Bitmap.new w h true, s)
  refine rp s := some (Bitmap.new rp.width rp.height false, s)
  aggregate tp s := some (Bitmap.new tp.width tp.height false, s)
  collective w h s := some (Bitmap.ofFn w h fun x _ => x % 2 == 0, s)

private def base : Params :=
  { huff := false, refAgg := false, template := 2, atPixels := [⟨2, -1⟩], rTemplate := 0,
    rAtPixels := [⟨-1, -1⟩, ⟨-1, -1⟩], inputSymbols := [], numNewSyms := 3, numExSyms := 3 }

-- Two height classes: HCDH 2, DW 2, DW 1, OOB; HCDH 1, DW −2, OOB; export runs 0, 3.
#guard (decode base script [some 2, some 2, some 1, none, some 1, some 1, none, some 0,
    some 3]).map (fun r => r.1.sizes) == some [(2, 2), (3, 2), (1, 3)]

-- An empty height class in the middle is accepted (HCDH 0, OOB).
#guard (decode base script [some 2, some 2, some 1, none, some 0, none, some 1, some 1, none,
    some 0, some 3]).map (fun r => r.1.sizes) == some [(2, 2), (3, 2), (1, 3)]

-- Errors: negative width; a fourth symbol; negative height; export count mismatch;
-- export run past the end.
#guard (decode base script [some 2, some (-1)]).isNone
#guard (decode base script [some 2, some 2, some 1, some 1, some 1]).isNone
#guard (decode base script [some (-1)]).isNone
#guard (decode { base with numExSyms := 2 } script [some 2, some 2, some 1, none, some 1,
    some 1, none, some 0, some 3]).isNone
#guard (decode base script [some 2, some 2, some 1, none, some 1, some 1, none, some 0,
    some 4]).isNone

-- Export subset with one input symbol: runs 1 (input not exported), 2 (new 0, 1), 1.
#guard (decode { base with inputSymbols := [Bitmap.new 5 5 false], numExSyms := 2 } script
    [some 2, some 2, some 1, none, some 1, some 1, none, some 1, some 2, some 1]).map
    (fun r => r.1.exported) == some [Bitmap.new 2 2 true, Bitmap.new 3 2 true]

-- Collective mode (SDHUFF = 1, SDREFAGG = 0): widths 2, 3 cut from a 5-wide class bitmap.
#guard (decode { base with huff := true, numNewSyms := 2, numExSyms := 2 } script
    [some 1, some 2, some 1, none, some 0, some 2]).map (fun r => r.1.newSymbols) ==
  some [⟨2, 1, [[true, false]]⟩, ⟨3, 1, [[true, false, true]]⟩]

-- Refinement/aggregate (one input symbol): REFAGGNINST 1 (ID 0, RDX 0, RDY 0), then 2 (an
-- aggregate); export runs 1, 2. REFAGGNINST 0 is an error; so is a refinement of ID 1 when
-- only one symbol exists yet.
/-- `base` with SDREFAGG = 1 and one input symbol. -/
private def refAggBase : Params :=
  { base with refAgg := true, inputSymbols := [Bitmap.new 1 1 false], numNewSyms := 2 }

#guard (decode { refAggBase with numExSyms := 2 } script
    [some 2, some 2, some 1, some 0, some 0, some 0, some 1, some 2, none, some 1, some 2]).map
    (fun r => r.1.sizes) == some [(2, 2), (3, 2)]
#guard (decode { base with refAgg := true, numNewSyms := 1, numExSyms := 1 } script
    [some 2, some 2, some 0]).isNone
#guard (decode { refAggBase with numNewSyms := 1, numExSyms := 1 } script
    [some 2, some 2, some 1, some 1, some 0, some 0]).isNone

/-- A toy table: `0` + two bits = 0 … 3, `1` = OOB. -/
private def toyTable : Huffman.CodedTable :=
  (Huffman.assignCodes [⟨1, 2, 0, .normal⟩, ⟨1, 0, 0, .oob⟩]).getD []

-- Huffman, collective, uncompressed: HCDH 2 (`010`), DW 1 (`001`), DW 1 (`001`), OOB (`1`),
-- BMSIZE 0 (`000`) — 13 bits, aligned to 16 — then two rows of 3 pixels each padded to a byte
-- (`110`, `011`), cut into widths 1 and 2; export runs (Table B.1) 0 (`00000`) and 2
-- (`00010`); 6 bits of padding are left.
#guard (decodeHuffman { base with huff := true, numNewSyms := 2, numExSyms := 2 }
    ⟨toyTable, toyTable, toyTable, toyTable⟩
    ([false, true, false, false, false, true, false, false, true, true, false, false,
      false, false, false, false] ++
     [true, true, false, false, false, false, false, false] ++
     [false, true, true, false, false, false, false, false] ++
     [false, false, false, false, false, false, false, false, true, false] ++
     [false, false, false, false, false, false]) []).map
    (fun r => (r.1.exported, r.2.1.length)) ==
  some ([⟨1, 2, [[true], [false]]⟩, ⟨2, 2, [[true, false], [true, true]]⟩], 6)

end Checks

end JBIG2.Spec.SymbolDict
