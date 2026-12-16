import JBIG2Spec.IntCodeEquiv
import JBIG2Spec.Refine
import JBIG2Spec.CombineEquiv
import JBIG2Spec.Huffman

/-!
# Spec: the text region decoding procedure (T.88 6.4)

Plan.md §4 (C9), §5.2 "Symbol dictionaries and text regions". T.88 (08/2018) 6.4: input
parameters (6.4.2, Table 9), the decoding procedure (6.4.5), strip delta T (6.4.6), first S
(6.4.7), subsequent S (6.4.8), instance T (6.4.9), symbol ID (6.4.10), the instance bitmap with
refinement (6.4.11, 6.4.11.1–4, Table 12). Flags and fields: 7.4.3.1
(`JBIG2.TextRegionHeader`). The colour section (6.4.12, Amd 3) is not modelled
(`COLEXTFLAG = 1` is refused by the header parser).

## Shape

The procedure of 6.4.5 is written **once**, over an abstract decoding back end, a
`Source σ` with state `σ`:

* `Source.int t` decodes one integer of kind `t : IntDecode.IAxKind` (`iadt` delta T, `iafs`
  first S, `iads` delta S, `iait` instance T, `iari` refinement flag, `iardw`/`iardh`/`iardx`/
  `iardy` refinement deltas). Outer `none` = failure (data ran out); inner `none` = OOB.
* `Source.symbolId` decodes a symbol ID (6.4.10).
* `Source.refine rp` decodes a refined instance bitmap with refinement parameters `rp`
  (6.4.11 step 5 onwards; for Huffman it also reads `BMSIZE` = SBHUFFRSIZE and the
  byte-aligned refinement data, 6.4.11 step 7 / Table 12).

`decode` is the procedure; `arithSource` (spec MQ decoder, the thirteen `IAx` procedures and
`IAID` on one MQ stream, `JBIG2.Spec.IntCodeEquiv.IntCxs` / `specCall` — so C9 (task 5.7) can
use `c3_interleaved` directly — and the spec refinement decoder `Spec.Refine.decode` sharing
that stream) gives `decodeArith`; `huffSource` (spec Huffman decoder `Spec.Huffman.decode` over
a bit list) gives `decodeHuffman`.

Everything is in `Int`, unbounded (no 32-bit wrap). Termination is structural: the instance
loop recurses on the number of instances still to decode (`SBNUMINSTANCES − NINSTANCES`);
since every strip holds at least one instance, the number of strips needs no fuel of its own.
The caller checks SBNUMINSTANCES against `Limits.maxTextInstances` before calling (the
spec itself has no size limit: it is a function on unbounded data).

## Procedure (6.4.5, as quoted by SerenityOS)

1. SBREG = SBW × SBH filled with SBDEFPIXEL.
2. STRIPT = −(decoded DT) · SBSTRIPS; FIRSTS = 0; NINSTANCES = 0.
3. (colour section, not modelled.)
4. While NINSTANCES < SBNUMINSTANCES: decode DT, STRIPT += DT · SBSTRIPS; then the instances of
   the strip: the first with DFS (FIRSTS += DFS, CURS = FIRSTS), the others with IDS
   (OOB ends the strip; else CURS += IDS + SBDSOFFSET); per instance CURT (0 when
   SBSTRIPS = 1), TI = STRIPT + CURT, IDI, the bitmap IBI (refined when RI ≠ 0), CURS += WI − 1
   or HI − 1 before placement (right corners untransposed, bottom corners transposed), SI =
   CURS, placement of the reference corner of IBI at (SI, TI) (swapped when TRANSPOSED),
   combination with SBCOMBOP (`Spec.Bitmap.combine`, pixels outside SBREG ignored), CURS += WI − 1
   or HI − 1 after (the other corners), NINSTANCES += 1.

REFCORNER numbering (7.4.3.1.1): 0 BOTTOMLEFT, 1 TOPLEFT, 2 BOTTOMRIGHT, 3 TOPRIGHT.

Refinement (6.4.11, Table 12): when SBREFINE = 1 decode RI (`IARI`, or one bit with Huffman);
when RI ≠ 0 decode RDW, RDH, RDX, RDY and refine with GRW = WO + RDW, GRH = HO + RDH (both
must be ≥ 0, else error), GRTEMPLATE = SBRTEMPLATE, GRREFERENCE = SBSYMS[IDI],
GRREFERENCEDX = ⌊RDW / 2⌋ + RDX, GRREFERENCEDY = ⌊RDH / 2⌋ + RDY, TPGRON = 0, GRAT = SBRAT.
jbig2dec writes `(RDW >> 1) + RDX` (arithmetic shift = floor), SerenityOS `floor_div(RDW, 2)`.

## Strictness choices (errors = `none`)

* OOB where the procedure expects a value (DT, DFS, CURT, RI, RDx): error (jbig2dec and
  SerenityOS both refuse).
* Symbol ID ≥ SBNUMSYMS: error (SerenityOS; jbig2dec warns and skips the instance).
* **More instances than SBNUMINSTANCES** (a non-OOB IDS read after the last announced
  instance): error. The literal procedure would keep decoding the strip; SerenityOS does,
  jbig2dec stops the strip after one extra instance. Bounding the instances by the header
  makes the loop structural; re-check with the text and the corpus (task 7.4).
* Huffman refinement: as SerenityOS, the refinement data of each refined instance is the
  `BMSIZE` bytes after byte alignment, decoded by a fresh `INITDEC` on those bytes with the
  region's refinement contexts carried over from instance to instance; afterwards the bit
  position is just past those `BMSIZE` bytes. (jbig2dec decodes Huffman-mode refinements from
  its arithmetic state of the whole segment, then skips `BMSIZE` bytes — not followed.)

## Sources: secondary only

The T.88 text was not available (`docs/standard.md` §1.1). The procedure above is
SerenityOS `JBIG2Loader.cpp` @5ed64982 `text_region_decoding_procedure`, which quotes 6.4.5
step by step (including its two step-number typos), cross-checked against jbig2dec
`jbig2_text.c` @27817ffb `jbig2_decode_text_region` (read only). Re-check against the text.

## Completeness of the Huffman instantiation

`huffSource` is complete for the region data given the coded tables (`HuffTables`): it does
not select the tables from the SBHUFF* selectors (standard tables B.6–B.15 or user tables from
referred table segments) and does not decode the symbol-ID table SBSYMCODES (7.4.3.1.7, run
codes) — both belong to the segment layer (task 5.6). Its bit list must be the remainder of a
byte-aligned bit list (as `JBIG2.bitsOf` of the segment data), since byte alignment is
computed from the remaining length.
-/

namespace JBIG2.Spec.Text

open JBIG2 (ATPixel CombOp)
open JBIG2.Spec (Bitmap)
open JBIG2.Spec.IntCodeEquiv (IntCxs IntCall specCall)

/-! ## Parameters -/

/-- The reference corner REFCORNER (7.4.3.1.1, bits 4–5). -/
inductive Corner where
  /-- 0: BOTTOMLEFT. -/
  | bottomLeft
  /-- 1: TOPLEFT. -/
  | topLeft
  /-- 2: BOTTOMRIGHT. -/
  | bottomRight
  /-- 3: TOPRIGHT. -/
  | topRight
  deriving Repr, DecidableEq, Inhabited

namespace Corner

/-- The corner of the two-bit field value (taken modulo 4). -/
def ofRefCorner (n : Nat) : Corner :=
  match n % 4 with
  | 0 => .bottomLeft
  | 1 => .topLeft
  | 2 => .bottomRight
  | _ => .topRight

/-- TOPRIGHT or BOTTOMRIGHT. -/
def isRight : Corner → Bool
  | .bottomRight | .topRight => true
  | _ => false

/-- BOTTOMLEFT or BOTTOMRIGHT. -/
def isBottom : Corner → Bool
  | .bottomLeft | .bottomRight => true
  | _ => false

end Corner

/-- The parameters of the text region decoding procedure (6.4.2, Table 9), without the
coding back end (SBHUFF and the Huffman tables select the `Source`). -/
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
  /-- SBDSOFFSET (signed, `[-16, 15]` in a stream). -/
  dsOffset : Int
  /-- SBREFINE. -/
  refine : Bool
  /-- SBRTEMPLATE. -/
  rTemplate : Nat
  /-- SBRAT: the refinement AT pixels (two for SBRTEMPLATE = 0, none for 1). -/
  rAtPixels : List ATPixel
  /-- SBSYMS, the symbols (SBNUMSYMS = its length). -/
  symbols : List Bitmap
  /-- SBSYMCODELEN, the symbol-ID code length of `IAID`. -/
  symCodeLen : Nat
  deriving Repr, Inhabited

/-- SBSTRIPS = 2 ^ LOGSBSTRIPS. -/
def Params.strips (p : Params) : Nat := 2 ^ p.logStrips

/-- The parameters from a parsed text region header (7.4.3.1), the symbols and SBSYMCODELEN. -/
def Params.ofHeader (hd : TextRegionHeader) (symbols : List Bitmap) (symCodeLen : Nat) :
    Params where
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

/-! ## The decoding back end -/

/-- A decoding back end with state `σ` (module doc). -/
structure Source (σ : Type) where
  /-- Decode an integer of the given kind: `none` = failure, `some (none, _)` = OOB. -/
  int : IntDecode.IAxKind → σ → Option (Option Int × σ)
  /-- Decode a symbol ID (6.4.10). -/
  symbolId : σ → Option (Nat × σ)
  /-- Decode a refined instance bitmap with these refinement parameters (6.4.11). -/
  refine : Refine.Params → σ → Option (Bitmap × σ)

/-- An integer that must not be OOB: OOB is an error. -/
def Source.value {σ : Type} (src : Source σ) (t : IntDecode.IAxKind) (s : σ) :
    Option (Int × σ) :=
  match src.int t s with
  | some (some v, s') => some (v, s')
  | _ => none

/-! ## Instance bitmaps (6.4.11) -/

/-- Table 12: the refinement parameters of an instance refined from symbol `sym` with
deltas RDW, RDH, RDX, RDY (GRW = WO + RDW and GRH = HO + RDH, checked ≥ 0 by the caller;
GRREFERENCEDX = ⌊RDW / 2⌋ + RDX, GRREFERENCEDY = ⌊RDH / 2⌋ + RDY; TPGRON = 0). -/
def refineParams (p : Params) (sym : Bitmap) (rdw rdh rdx rdy : Int) : Refine.Params where
  width := ((sym.width : Int) + rdw).toNat
  height := ((sym.height : Int) + rdh).toNat
  grTemplate := p.rTemplate
  reference := sym
  refDX := rdw / 2 + rdx
  refDY := rdh / 2 + rdy
  tpgron := false
  atPixels := p.rAtPixels

/-- 6.4.11: the bitmap IBI of an instance with symbol ID `id`. RI is decoded only when
SBREFINE = 1; when RI ≠ 0 the four deltas are decoded and the symbol is refined. `none` when
`id ≥ SBNUMSYMS`, on OOB, on negative refined sizes, or when the back end fails. -/
def instanceBitmap {σ : Type} (p : Params) (src : Source σ) (id : Nat) (s : σ) :
    Option (Bitmap × σ) :=
  match p.symbols[id]? with
  | none => none
  | some sym =>
    let ri : Option (Int × σ) := if p.refine then src.value .iari s else some (0, s)
    match ri with
    | none => none
    | some (ri, s) =>
      if ri = 0 then some (sym, s) else
      match src.value .iardw s with
      | none => none
      | some (rdw, s) =>
      match src.value .iardh s with
      | none => none
      | some (rdh, s) =>
      match src.value .iardx s with
      | none => none
      | some (rdx, s) =>
      match src.value .iardy s with
      | none => none
      | some (rdy, s) =>
        if (sym.width : Int) + rdw < 0 ∨ (sym.height : Int) + rdh < 0 then none
        else src.refine (refineParams p sym rdw rdh rdx rdy) s

/-! ## Placement (6.4.5 steps 4 c vi – xi) -/

/-- Step vi: the increment of CURS before placement — WI − 1 for the right corners when not
transposed, HI − 1 for the bottom corners when transposed, else 0. -/
def preAdvance (c : Corner) (transposed : Bool) (w h : Nat) : Int :=
  if !transposed && c.isRight then (w : Int) - 1
  else if transposed && c.isBottom then (h : Int) - 1
  else 0

/-- Step xi: the increment of CURS after placement — WI − 1 for the left corners when not
transposed, HI − 1 for the top corners when transposed, else 0. -/
def postAdvance (c : Corner) (transposed : Bool) (w h : Nat) : Int :=
  if !transposed && !c.isRight then (w : Int) - 1
  else if transposed && !c.isBottom then (h : Int) - 1
  else 0

/-- Step viii: the top-left position in SBREG of a `w × h` instance bitmap whose reference
corner is placed at SBREG[SI, TI] (at SBREG[TI, SI] when transposed). -/
def placement (c : Corner) (transposed : Bool) (si ti : Int) (w h : Nat) : Int × Int :=
  let x := if transposed then ti else si
  let y := if transposed then si else ti
  (if c.isRight then x - ((w : Int) - 1) else x, if c.isBottom then y - ((h : Int) - 1) else y)

/-! ## The procedure (6.4.5) -/

/-- The variables of 6.4.5. -/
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
  deriving Repr, Inhabited

/-- Step 4 c iii: CURT, 0 when SBSTRIPS = 1, else decoded (6.4.9). -/
def readCurT {σ : Type} (p : Params) (src : Source σ) (s : σ) : Option (Int × σ) :=
  if p.strips = 1 then some (0, s) else src.value .iait s

/-- Steps 4 c vi – xii for an instance bitmap `ib` at TI = `ti`: CURS before placement, SI,
placement, combination into SBREG with SBCOMBOP, CURS after placement, NINSTANCES + 1. -/
def place (p : Params) (st : Loop) (ib : Bitmap) (ti : Int) : Loop :=
  let curS := st.curS + preAdvance p.refCorner p.transposed ib.width ib.height
  let si := curS
  let xy := placement p.refCorner p.transposed si ti ib.width ib.height
  { st with
    region := Bitmap.combine st.region ib xy.1 xy.2 p.combOp
    curS := curS + postAdvance p.refCorner p.transposed ib.width ib.height
    ninstances := st.ninstances + 1 }

/-- One symbol instance, CURS already set (steps 4 c iii – xii): CURT, TI = STRIPT + CURT,
IDI, IBI, then `place`. -/
def instanceStep {σ : Type} (p : Params) (src : Source σ) (st : Loop) (s : σ) :
    Option (Loop × σ) :=
  match readCurT p src s with
  | none => none
  | some (curT, s) =>
    match src.symbolId s with
    | none => none
    | some (id, s) =>
      match instanceBitmap p src id s with
      | none => none
      | some (ib, s) => some (place p st ib (st.stripT + curT), s)

/-- The start of a strip and its first instance (steps 4 b, 4 c i, then `instanceStep`):
STRIPT += DT · SBSTRIPS, FIRSTS += DFS, CURS = FIRSTS. -/
def startStrip {σ : Type} (p : Params) (src : Source σ) (st : Loop) (s : σ) :
    Option (Loop × σ) :=
  match src.value .iadt s with
  | none => none
  | some (dt, s) =>
    match src.value .iafs s with
    | none => none
    | some (dfs, s) =>
      let firstS := st.firstS + dfs
      instanceStep p src
        { st with stripT := st.stripT + dt * (p.strips : Int), firstS, curS := firstS } s

/-- The loop after an instance, `n` = SBNUMINSTANCES − NINSTANCES instances still to come
(step 4 c ii, 4 d, 4 a): decode IDS; OOB ends the strip, and then either the region is
complete (`n = 0`) or the next strip starts; otherwise CURS += IDS + SBDSOFFSET and the next
instance of the strip is decoded (an error when `n = 0`: more instances than announced). -/
def stripLoop {σ : Type} (p : Params) (src : Source σ) : Nat → Loop → σ → Option (Loop × σ)
  | 0, st, s =>
    match src.int .iads s with
    | some (none, s) => some (st, s)
    | _ => none
  | n + 1, st, s =>
    match src.int .iads s with
    | none => none
    | some (none, s) =>
      match startStrip p src st s with
      | none => none
      | some (st, s) => stripLoop p src n st s
    | some (some ids, s) =>
      match instanceStep p src { st with curS := st.curS + ids + p.dsOffset } s with
      | none => none
      | some (st, s) => stripLoop p src n st s

/-- The initial variables (steps 1, 2): SBREG filled with SBDEFPIXEL, STRIPT = −DT · SBSTRIPS. -/
def initLoop (p : Params) (dt : Int) : Loop :=
  { region := Bitmap.new p.width p.height p.defPixel, stripT := -(dt * (p.strips : Int)),
    firstS := 0, curS := 0, ninstances := 0 }

/-- **The text region decoding procedure (6.4.5)** over the back end `src` from state `s`:
the final variables (SBREG is `.region`) and the back-end state, or `none` on error. -/
def decodeLoop {σ : Type} (p : Params) (src : Source σ) (s : σ) : Option (Loop × σ) :=
  match src.value .iadt s with
  | none => none
  | some (dt, s) =>
    match p.numInstances with
    | 0 => some (initLoop p dt, s)
    | n + 1 =>
      match startStrip p src (initLoop p dt) s with
      | none => none
      | some (st, s) => stripLoop p src n st s

/-- The text region decoding procedure: SBREG and the back-end state. -/
def decode {σ : Type} (p : Params) (src : Source σ) (s : σ) : Option (Bitmap × σ) :=
  (decodeLoop p src s).map fun r => (r.1.region, r.2)

/-! ## The arithmetic back end -/

/-- The state of the arithmetic back end: the spec MQ decoder, the integer contexts (one list
per `IAx` procedure and the `IAID` list) and the refinement contexts (GR_stats). -/
structure ArithState where
  /-- The MQ decoder registers and data. -/
  mq : MQ.State
  /-- The integer contexts. -/
  ints : IntCxs
  /-- The refinement contexts. -/
  gr : MQ.Contexts

/-- The arithmetic back end (SBHUFF = 0), `IAID` code length `len`: integers by the `IAx`
procedures (`specCall`), symbol IDs by `IAID`, refinements by `Spec.Refine.decode`, all on one
MQ stream. -/
def arithSource (len : Nat) : Source ArithState where
  int t st :=
    let r := specCall len st.mq st.ints (.iax t)
    some (r.1, { st with mq := r.2.1, ints := r.2.2 })
  symbolId st :=
    let r := IntCode.decodeIAID len st.mq st.ints.iaid
    some (r.1, { st with mq := r.2.1, ints := { st.ints with iaid := r.2.2 } })
  refine rp st :=
    (Refine.decode rp st.mq st.gr).map fun r => (r.1, { st with mq := r.2.1, gr := r.2.2 })

/-- **The arithmetic text region decoder**: from MQ state `s`, integer contexts `ints` and
refinement contexts `gr`; returns SBREG and the new states. -/
def decodeArith (p : Params) (s : MQ.State) (ints : IntCxs) (gr : MQ.Contexts) :
    Option (Bitmap × MQ.State × IntCxs × MQ.Contexts) :=
  (decode p (arithSource p.symCodeLen) ⟨s, ints, gr⟩).map fun r =>
    (r.1, r.2.mq, r.2.ints, r.2.gr)

/-- Number of refinement contexts of a region (`2 ^ bits` of SBRTEMPLATE when SBREFINE = 1). -/
def refineContextCount (p : Params) : Nat :=
  if p.refine then
    match Refine.Template.ofGrTemplate p.rTemplate with
    | some t => t.contextCount
    | none => 0
  else 0

/-- A region alone: `INITDEC` on `data`, all contexts reset; SBREG only. -/
def decodeArithFresh (p : Params) (data : List UInt8) : Option Bitmap :=
  (decodeArith p (MQ.initdec data) (IntCxs.fresh p.symCodeLen)
    (MQ.freshContexts (refineContextCount p))).map (·.1)

/-! ## The Huffman back end -/

/-- The coded Huffman tables of a region (selected by the segment layer, task 5.6). -/
structure HuffTables where
  /-- SBHUFFFS. -/
  fs : Huffman.CodedTable
  /-- SBHUFFDS. -/
  ds : Huffman.CodedTable
  /-- SBHUFFDT. -/
  dt : Huffman.CodedTable
  /-- SBHUFFRDW. -/
  rdw : Huffman.CodedTable
  /-- SBHUFFRDH. -/
  rdh : Huffman.CodedTable
  /-- SBHUFFRDX. -/
  rdx : Huffman.CodedTable
  /-- SBHUFFRDY. -/
  rdy : Huffman.CodedTable
  /-- SBHUFFRSIZE. -/
  rsize : Huffman.CodedTable
  /-- SBSYMCODES (7.4.3.1.7): line `i` codes symbol ID `i`. -/
  symCodes : Huffman.CodedTable

/-- The state of the Huffman back end: the bits left and the refinement contexts. -/
structure HuffState where
  /-- The remaining bits, MSB first (the remainder of a byte-aligned bit list). -/
  bits : List Bool
  /-- The refinement contexts. -/
  gr : MQ.Contexts

/-- Reads `n` raw bits as a number (MSB first). -/
def readRaw (n : Nat) (bits : List Bool) : Option (Nat × List Bool) :=
  if n ≤ bits.length then some (bitsToNat 0 (bits.take n), bits.drop n) else none

/-- Packs `n` bytes from a bit list (MSB first). -/
def bytesOfBits : Nat → List Bool → List UInt8
  | 0, _ => []
  | n + 1, bs => (bitsToNat 0 (bs.take 8)).toUInt8 :: bytesOfBits n (bs.drop 8)

/-- A value decoded with a coded table, on the bits of `st`. -/
def huffInt (t : Huffman.CodedTable) (st : HuffState) : Option (Option Int × HuffState) :=
  (Huffman.decode t st.bits).map fun r => (r.1, { st with bits := r.2 })

/-- A raw `n`-bit value on the bits of `st`. -/
def rawInt (n : Nat) (st : HuffState) : Option (Option Int × HuffState) :=
  (readRaw n st.bits).map fun r => (some (r.1 : Int), { st with bits := r.2 })

/-- 6.4.11 with SBHUFF = 1 after RDY: BMSIZE (SBHUFFRSIZE, ≥ 0), byte alignment, then the
refinement region decoded from the next BMSIZE bytes (fresh `INITDEC`, the region's
refinement contexts); the bit position moves past those bytes. -/
def huffRefine (tb : HuffTables) (rp : Refine.Params) (st : HuffState) :
    Option (Bitmap × HuffState) :=
  match Huffman.decode tb.rsize st.bits with
  | some (some size, rest) =>
    if size < 0 then none else
    let bits := rest.drop (rest.length % 8)
    let n := size.toNat
    if 8 * n ≤ bits.length then
      (Refine.decode rp (MQ.initdec (bytesOfBits n bits)) st.gr).map fun r =>
        (r.1, { bits := bits.drop (8 * n), gr := r.2.2 })
    else none
  | _ => none

/-- The Huffman back end (SBHUFF = 1): DT, DFS, IDS, RDW, RDH, RDX, RDY by their tables, CURT
as LOGSBSTRIPS raw bits (6.4.9), RI as one raw bit, symbol IDs by SBSYMCODES. The symbol
dictionary kinds are not used by a text region and fail. -/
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
    | _ => none
  symbolId st :=
    match Huffman.decode tb.symCodes st.bits with
    | some (some v, rest) => if v < 0 then none else some (v.toNat, { st with bits := rest })
    | _ => none
  refine rp st := huffRefine tb rp st

/-- **The Huffman text region decoder**: from the bits after the symbol-ID table and the
refinement contexts; returns SBREG, the bits left and the contexts. -/
def decodeHuffman (p : Params) (tb : HuffTables) (bits : List Bool) (gr : MQ.Contexts) :
    Option (Bitmap × List Bool × MQ.Contexts) :=
  (decode p (huffSource p tb) ⟨bits, gr⟩).map fun r => (r.1, r.2.bits, r.2.gr)

/-! ## Theorems -/

/-- An instance bitmap is only ever taken from a symbol with ID < SBNUMSYMS. -/
theorem instanceBitmap_id_lt {σ : Type} {p : Params} {src : Source σ} {id : Nat} {s : σ}
    {r : Bitmap × σ} (h : instanceBitmap p src id s = some r) : id < p.symbols.length := by
  unfold instanceBitmap at h
  cases hs : p.symbols[id]? with
  | none => rw [hs] at h; cases h
  | some sym => exact (List.getElem?_eq_some_iff.mp hs).1

/-- Without refinement (SBREFINE = 0) the instance bitmap is the symbol itself. -/
theorem instanceBitmap_noRefine {σ : Type} {p : Params} (src : Source σ) {id : Nat} (s : σ)
    (hr : p.refine = false) : instanceBitmap p src id s = (p.symbols[id]?).map (·, s) := by
  unfold instanceBitmap
  cases p.symbols[id]? <;> simp [hr]

/-- An instance keeps the region size and counts one instance. -/
theorem instanceStep_spec {σ : Type} {p : Params} {src : Source σ} {st st' : Loop} {s s' : σ}
    (h : instanceStep p src st s = some (st', s')) :
    st'.region.width = st.region.width ∧ st'.region.height = st.region.height ∧
      st'.ninstances = st.ninstances + 1 := by
  unfold instanceStep at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- A strip start keeps the region size and counts one instance. -/
theorem startStrip_spec {σ : Type} {p : Params} {src : Source σ} {st st' : Loop} {s s' : σ}
    (h : startStrip p src st s = some (st', s')) :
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
    ∀ (n : Nat) {st st' : Loop} {s s' : σ}, stripLoop p src n st s = some (st', s') →
      st'.region.width = st.region.width ∧ st'.region.height = st.region.height ∧
        st'.ninstances = st.ninstances + n
  | 0, st, st', s, s', h => by
    unfold stripLoop at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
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
    (h : decodeLoop p src s = some (st, s')) :
    st.region.width = p.width ∧ st.region.height = p.height ∧
      st.ninstances = p.numInstances := by
  unfold decodeLoop at h
  split at h; · cases h
  split at h
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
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

/-- **Output dimensions** of the generic procedure: SBW × SBH. -/
theorem decode_dims {σ : Type} {p : Params} {src : Source σ} {s s' : σ} {b : Bitmap}
    (h : decode p src s = some (b, s')) : b.width = p.width ∧ b.height = p.height := by
  unfold decode at h
  cases hl : decodeLoop p src s with
  | none => rw [hl] at h; cases h
  | some r =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have := decodeLoop_spec (st := r.1) (s' := r.2) (by rw [hl])
    exact ⟨this.1, this.2.1⟩

/-- **Output dimensions** of the arithmetic decoder. -/
theorem decodeArith_dims {p : Params} {s : MQ.State} {ints : IntCxs} {gr : MQ.Contexts}
    {r : Bitmap × MQ.State × IntCxs × MQ.Contexts} (h : decodeArith p s ints gr = some r) :
    r.1.width = p.width ∧ r.1.height = p.height := by
  unfold decodeArith at h
  cases hd : decode p (arithSource p.symCodeLen) ⟨s, ints, gr⟩ with
  | none => rw [hd] at h; cases h
  | some q =>
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact decode_dims (s' := q.2) (by rw [hd])

/-- **Output dimensions** of the Huffman decoder. -/
theorem decodeHuffman_dims {p : Params} {tb : HuffTables} {bits : List Bool} {gr : MQ.Contexts}
    {r : Bitmap × List Bool × MQ.Contexts} (h : decodeHuffman p tb bits gr = some r) :
    r.1.width = p.width ∧ r.1.height = p.height := by
  unfold decodeHuffman at h
  cases hd : decode p (huffSource p tb) ⟨bits, gr⟩ with
  | none => rw [hd] at h; cases h
  | some q =>
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact decode_dims (s' := q.2) (by rw [hd])

/-! ## Checks -/

section Checks

-- ⌊RDW / 2⌋: `Int` division by 2 rounds down (as jbig2dec's `>> 1`).
#guard ((-3 : Int) / 2, (-1 : Int) / 2, (3 : Int) / 2) == (-2, -1, 1)

-- REFCORNER numbering of 7.4.3.1.1.
#guard (List.range 4).map Corner.ofRefCorner ==
  [.bottomLeft, .topLeft, .bottomRight, .topRight]

-- Placement of a 3 × 2 bitmap whose reference corner is at (S, T) = (10, 20), per corner,
-- untransposed and transposed (6.4.5 step 4 c viii; = jbig2dec's switch).
#guard [Corner.topLeft, .topRight, .bottomLeft, .bottomRight].map
    (fun c => placement c false 10 20 3 2) == [(10, 20), (8, 20), (10, 19), (8, 19)]
#guard [Corner.topLeft, .topRight, .bottomLeft, .bottomRight].map
    (fun c => placement c true 10 20 3 2) == [(20, 10), (18, 10), (20, 9), (18, 9)]

-- CURS advances by W − 1 (untransposed) or H − 1 (transposed) exactly once per instance,
-- before or after placement depending on the corner.
#guard [Corner.topLeft, .topRight, .bottomLeft, .bottomRight].all fun c =>
  [false, true].all fun tr =>
    preAdvance c tr 3 2 + postAdvance c tr 3 2 == (if tr then 1 else 2) &&
    (preAdvance c tr 3 2 == 0 || postAdvance c tr 3 2 == 0)

/-- A scripted back end for control-flow checks: integers (`none` = OOB) and symbol IDs come
from a list in order; refinement returns the reference unchanged. -/
private def script : Source (List (Option Int)) where
  int _ s := match s with | v :: rest => some (v, rest) | [] => none
  symbolId s := match s with | some v :: rest => some (v.toNat, rest) | _ => none
  refine rp s := some (rp.reference, s)

/-- `#` black, `.` white. -/
private def bm (rows : List String) : Bitmap :=
  ⟨(rows.headD "").length, rows.length, rows.map fun r => r.toList.map (· == '#')⟩

private def symA : Bitmap := bm ["##", "#."]
private def symB : Bitmap := bm ["###"]

private def base : Params :=
  { width := 8, height := 4, numInstances := 3, logStrips := 0, refCorner := .topLeft,
    transposed := false, combOp := .or, defPixel := false, dsOffset := 0, refine := false,
    rTemplate := 0, rAtPixels := [], symbols := [symA, symB], symCodeLen := 1 }

-- Stream: DT₀ = 0; strip DT = 1 (STRIPT = 1); DFS = 0, ID 0 (A at (0,1), CURS → 0 + 1);
-- IDS = 1 (CURS = 2: adjacent), ID 1 (B at (2,1), CURS → 4); IDS = 0 (CURS = 4), ID 0
-- (A at (4,1), overlapping B); IDS = OOB.
#guard (decode base script [some 0, some 1, some 0, some 0, some 1, some 1, some 0, some 0,
    none]).map (·.1) ==
  some (bm ["........", "######..", "#...#...", "........"])

-- SBDSOFFSET = −1 shifts the second and third instances left by 1 and 2 (OR overlaps).
#guard (decode { base with dsOffset := -1 } script [some 0, some 1, some 0, some 0, some 1,
    some 1, some 0, some 0, none]).map (·.1) ==
  some (bm ["........", "####....", "#.#.....", "........"])

-- BOTTOMRIGHT, untransposed: STRIPT = 2, CURS = 1 → 2 before placement, A's bottom-right
-- pixel at (2, 2) (A at (1, 1)); IDS = 1 → CURS = 3 → 5, B's bottom-right at (5, 2).
#guard (decode { base with refCorner := .bottomRight, numInstances := 2 } script
    [some 0, some 2, some 1, some 0, some 1, some 1, none]).map (·.1) ==
  some (bm ["........", ".##.....", ".#.###..", "........"])

-- TOPLEFT, transposed: (x, y) = (T, S). STRIPT = 1; B (3 × 1) at (1, 0), CURS += H − 1 = 0;
-- IDS = 1 → CURS = 1, A at (1, 1).
#guard (decode { base with transposed := true, numInstances := 2 } script
    [some 0, some 1, some 0, some 1, some 1, some 0, none]).map (·.1) ==
  some (bm [".###....", ".##.....", ".#......", "........"])

-- Default pixel 1 with XOR, no instances: only DT₀ is read.
#guard (decode { base with defPixel := true, numInstances := 0, combOp := .xor } script
    [some 5]).map (·.1) == some (Bitmap.new 8 4 true)

-- Errors: symbol ID out of range; an extra instance beyond SBNUMINSTANCES; OOB for DT.
#guard (decode base script [some 0, some 1, some 0, some 2]).isNone
#guard (decode { base with numInstances := 1 } script [some 0, some 1, some 0, some 0,
    some 1, some 1]).isNone
#guard (decode base script [none]).isNone

-- Strips: SBSTRIPS = 2 multiplies DT; CURT is read per instance. Initial STRIPT = −2·1 = −2,
-- strip DT = 2 → STRIPT = 2, DFS = 1, CURT = 1 → T = 3.
#guard (decode { base with logStrips := 1, numInstances := 1 } script
    [some 1, some 2, some 1, some 1, some 1, none]).map (·.1) ==
  some (bm ["........", "........", "........", ".###...."])

-- Refinement with RI = 1, deltas 0 and the identity refiner: same as no refinement.
#guard (decode { base with refine := true, numInstances := 1 } script
    [some 0, some 0, some 0, some 1, some 1, some 0, some 0, some 0, some 0, none]).map (·.1) ==
  some (bm ["###.....", "........", "........", "........"])

-- Refinement with negative refined width is an error.
#guard (decode { base with refine := true, numInstances := 1 } script
    [some 0, some 0, some 0, some 1, some 1, some (-4), some 0, some 0, some 0, none]).isNone

/-- A toy coded table: `0` + two bits = 0 … 3, `1` = OOB. -/
private def toyTable : Huffman.CodedTable :=
  (Huffman.assignCodes [⟨1, 2, 0, .normal⟩, ⟨1, 0, 0, .oob⟩]).getD []

/-- A toy SBSYMCODES: `0` → ID 0, `1` → ID 1. -/
private def toyIds : Huffman.CodedTable :=
  (Huffman.assignCodes [⟨1, 0, 0, .normal⟩, ⟨1, 0, 1, .normal⟩]).getD []

private def toyTables : HuffTables :=
  { fs := toyTable, ds := toyTable, dt := toyTable, rdw := toyTable, rdh := toyTable,
    rdx := toyTable, rdy := toyTable, rsize := toyTable, symCodes := toyIds }

-- The first scripted region again, Huffman coded with the toy tables (DT₀ 0, DT 1, DFS 0,
-- ID 0, IDS 1, ID 1, IDS 0, ID 0, IDS OOB), followed by padding to a byte boundary.
#guard (decodeHuffman base toyTables
    ([false, false, false, false, false, true, false, false, false, false,
      false, false, true, true, false, false, false, false, true] ++ [false, false, false, false, false])
    []).map (fun r => (r.1, r.2.1.length)) ==
  some (bm ["........", "######..", "#...#...", "........"], 5)

end Checks

end JBIG2.Spec.Text
