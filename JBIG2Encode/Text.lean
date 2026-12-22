import JBIG2Spec.Text
import JBIG2Encode.IntCode
import JBIG2Encode.Refine
import JBIG2Encode.Huffman

/-!
# Reference text region encoder (T.88 6.4, encoder side)

Plan.md §4 (C9), §5.2 "Symbol dictionaries and text regions", §5.3 (reference encoders: tests
and proofs only). T.88 (08/2018) 6.4.5 (the decoding procedure this encoder inverts), 6.4.6–
6.4.10 (strip delta T, first S, subsequent S, instance T, symbol ID), 6.4.11 and Table 12
(refined instances), Annex A (integer procedures), 6.3 (refinement), Annex B (Huffman tables).
See `docs/audit/text.md` for the primary-text review and caller requirements.

## Plans

A region is described by a `Plan`: the initial strip delta T (`dt0`, STRIPT = −dt0 · SBSTRIPS)
and its strips; a `Strip` has its delta T and its instances; an `Inst` carries the coded S
value (DFS for the first instance of a strip, IDS for the others), CURT, the symbol ID and an
optional `Refinement` (RDW, RDH, RDX, RDY and the refined bitmap). The plan is exactly what
6.4.5 decodes, so the encoder has no choices left: `items` lists the coded values in decoding
order (`Item`), and `compose` is the region they build (`Spec.Text.place`, the specification's
own placement step, applied instance after instance from `Spec.Text.initLoop`).

`planOf` derives a plan from placed symbols (symbol ID and the top-left pixel of the symbol in
the region) for the parameters' REFCORNER, TRANSPOSED, SBSTRIPS and SBDSOFFSET: the reference
corner gives (S, T) (`refPoint`, the inverse of `Spec.Text.placement`); instances are sorted
(stably) by strip (`T` rounded down to a multiple of SBSTRIPS) then S; CURT = T mod SBSTRIPS;
DFS, IDS and DT are the differences 6.4.5 adds up (`dt0 = 0`).

`valid` is what the decoder needs to rebuild `compose` (the hypothesis of the round trip): every
strip has an instance, SBNUMINSTANCES instances in all, every integer codable by the `IAx`
procedures (`|v| ≤ 4436 + 2³² − 1`), every symbol ID below SBNUMSYMS and below `2^SBSYMCODELEN`
(CURT = 0 when SBSTRIPS = 1 is not needed: the decoder then ignores CURT, and so does
`compose`), refinements only when SBREFINE = 1, with refined sizes ≥ 0, refinement parameters
that `Spec.Refine.validate` accepts and a well-formed refined bitmap of the refined size.
`ordered` is the shape encoders produce (`planOf` does): strips by increasing T (DT ≥ 0 after
the first strip), S nondecreasing within a strip (reference-corner S
coordinates), CURT in `[0, SBSTRIPS)`. The arithmetic coder needs no ordering. Huffman needs
each number to have a table code and each transmitted CURT to fit the raw bits.

For conforming data, observe the field widths in Table 11, including signed 32-bit deltas,
even when a wider number is codable. CURT must be in range for both coders (implicit zero
for SBSTRIPS = 1). `valid` alone permits out-of-strip IAIT values. `ordered` checks CURT
and also imposes the encoder's ordering convention.

## The arithmetic context layout (`JBIG2.Text`'s)

The arithmetic encoder writes one `(context, decision)` list over **one** combined context
index space, the layout of the fast decoder `JBIG2.Text` (its module doc):

* `[0, R)`: refinement contexts, `R = Spec.Text.refineContextCount p` (`2^13`/`2^10` when
  SBREFINE = 1 with SBRTEMPLATE 0/1, else 0); `JBIG2.Encode.Refine.encode` contexts as they are.
* `R + t.offset + k` (`t.offset = t.index · 512`): context `k` of the `IAx` procedure of kind
  `t` (`JBIG2.Encode.IntCode.encodeIAx`).
* `R + iaidOffset + k` (`iaidOffset = 13 · 512`): context `k` of `IAID`
  (`JBIG2.Encode.IntCode.encodeIAID`, `2^SBSYMCODELEN` contexts).

`contextsSize p = R + intContextsSize SBSYMCODELEN` contexts in all, reset at the start
(`encodeArithBytes` = `JBIG2.Encode.MQ.encodeFresh`, T.88 `FLUSH`). Since each context evolves
on its own, the bytes decode with `JBIG2.Text.decode` from `JBIG2.Text.freshContexts p` and with
the specification `Spec.Text.decodeArith` (one list per procedure); the round trip of the latter
is `JBIG2.Spec.TextRoundTrip.text_roundTrip`.

## Huffman

`encodeHuffman p tb plan phase` codes the items with the region's coded tables (DT, DFS, IDS,
RDW, RDH, RDX, RDY by their tables, CURT as LOGSBSTRIPS raw bits, RI as one raw bit, symbol IDs
by SBSYMCODES) and a refined instance as `Spec.Text.huffRefine` reads it: BMSIZE with
SBHUFFRSIZE, zero bits up to the next byte boundary (counted from the start of the enclosing
byte-aligned stream: `phase` bits precede the region data), then the BMSIZE bytes of the
refinement data: the MQ encoder started afresh (`INITENC`) with the region's refinement
contexts as the previous refined instance left them (fresh at the start), T.88 `FLUSH`. `none`
when a value is outside its table or CURT outside `[0, SBSTRIPS)`. The caller pads the
stream to a byte boundary at the end.
-/

namespace JBIG2.Encode.Text


open JBIG2.Spec.Text (Params Corner Loop)
open JBIG2.IntDecode (IAxKind iaidOffset intContextsSize)

/-! ## Plans -/

/-- A refined instance (6.4.11): the deltas and the refined bitmap (of size
`(WO + RDW) × (HO + RDH)`). -/
structure Refinement where
  /-- RDW. -/
  rdw : Int
  /-- RDH. -/
  rdh : Int
  /-- RDX. -/
  rdx : Int
  /-- RDY. -/
  rdy : Int
  /-- The refined bitmap IBI. -/
  bitmap : Spec.Bitmap
  deriving Repr, Inhabited

/-- One symbol instance: its coded S value (DFS for the first of a strip, IDS for the others),
CURT, symbol ID and optional refinement (coded only when SBREFINE = 1). -/
structure Inst where
  /-- DFS (first instance of a strip) or IDS. -/
  s : Int
  /-- CURT (coded only when SBSTRIPS > 1). -/
  t : Int
  /-- The symbol ID. -/
  id : Nat
  /-- The refinement, `none` = RI = 0. -/
  refinement : Option Refinement := none
  deriving Repr, Inhabited

/-- A strip: its delta T and its instances (at least one in a valid plan). -/
structure Strip where
  /-- DT. -/
  dt : Int
  /-- The instances, in decoding order. -/
  insts : List Inst
  deriving Repr, Inhabited

/-- A text region plan: the initial DT and the strips. -/
structure Plan where
  /-- The initial DT (STRIPT = −dt0 · SBSTRIPS). -/
  dt0 : Int
  /-- The strips, in decoding order. -/
  strips : List Strip
  deriving Repr, Inhabited

/-- Number of instances of some strips. -/
def count : List Strip → Nat
  | [] => 0
  | sp :: sps => sp.insts.length + count sps

/-! ## The composed region -/

/-- Symbol `id` (an empty bitmap when out of range). -/
def symbolOf (p : Params) (id : Nat) : Spec.Bitmap := p.symbols.getD id (Spec.Bitmap.new 0 0 false)

/-- The instance bitmap IBI: the symbol, or the refined bitmap. -/
def instBitmap (p : Params) (i : Inst) : Spec.Bitmap :=
  match i.refinement with
  | none => symbolOf p i.id
  | some r => r.bitmap

/-- CURT as the decoder sees it: 0 when SBSTRIPS = 1 (not coded). -/
def curTOf (p : Params) (i : Inst) : Int := if p.strips = 1 then 0 else i.t

/-- Placement of one instance (CURS already set): 6.4.5 steps 4 c vi – xii. -/
def placeInst (p : Params) (st : Loop) (i : Inst) : Loop :=
  Spec.Text.place p st (instBitmap p i) (st.stripT + curTOf p i)

/-- The instances after the first of a strip: CURS += IDS + SBDSOFFSET, then placement. -/
def restInsts (p : Params) : Loop → List Inst → Loop
  | st, [] => st
  | st, i :: is => restInsts p (placeInst p { st with curS := st.curS + i.s + p.dsOffset } i) is

/-- The variables at the start of a strip with delta T `dt` and first S `dfs` (steps 4 b,
4 c i): STRIPT += DT · SBSTRIPS, FIRSTS += DFS, CURS = FIRSTS. -/
def stripStart (p : Params) (st : Loop) (dt dfs : Int) : Loop :=
  { st with
    stripT := st.stripT + dt * (p.strips : Int)
    firstS := st.firstS + dfs
    curS := st.firstS + dfs }

/-- One strip: STRIPT += DT · SBSTRIPS, FIRSTS += DFS, CURS = FIRSTS, the first instance, then
the others. -/
def stripStep (p : Params) (st : Loop) (sp : Strip) : Loop :=
  match sp.insts with
  | [] => st
  | i :: is => restInsts p (placeInst p (stripStart p st sp.dt i.s) i) is

/-- The final variables of 6.4.5 for a plan. -/
def composeLoop (p : Params) (plan : Plan) : Loop :=
  plan.strips.foldl (stripStep p) (Spec.Text.initLoop p plan.dt0)

/-- **The region a plan composes**: SBREG after placing every instance. -/
def compose (p : Params) (plan : Plan) : Spec.Bitmap := (composeLoop p plan).region

/-! ## Coded items -/

/-- One coded value of a text region. -/
inductive Item where
  /-- An integer (`none` = OOB) of an `IAx` kind. -/
  | int (t : IAxKind) (v : Option Int)
  /-- A symbol ID. -/
  | id (v : Nat)
  /-- A refinement region `b` with refinement parameters `rp`. -/
  | ref (rp : Spec.Refine.Params) (b : Spec.Bitmap)

/-- The refinement items of an instance (6.4.11): RI when SBREFINE = 1, and when refined the
four deltas and the refinement region (Table 12 parameters). -/
def refItems (p : Params) (i : Inst) : List Item :=
  if p.refine then
    match i.refinement with
    | none => [.int .iari (some 0)]
    | some r =>
      [.int .iari (some 1), .int .iardw (some r.rdw), .int .iardh (some r.rdh),
        .int .iardx (some r.rdx), .int .iardy (some r.rdy),
        .ref (Spec.Text.refineParams p (symbolOf p i.id) r.rdw r.rdh r.rdx r.rdy) r.bitmap]
  else []

/-- The items of an instance after its S value: CURT (SBSTRIPS > 1), ID, refinement. -/
def tailItems (p : Params) (i : Inst) : List Item :=
  (if p.strips = 1 then [] else [.int .iait (some i.t)]) ++ .id i.id :: refItems p i

/-- The items of an instance whose S value has kind `k` (`iafs` first, `iads` others). -/
def instItems (p : Params) (k : IAxKind) (i : Inst) : List Item :=
  .int k (some i.s) :: tailItems p i

/-- The items of a strip: DT, its instances, the closing OOB. -/
def stripItems (p : Params) (sp : Strip) : List Item :=
  .int .iadt (some sp.dt) ::
    ((match sp.insts with
      | [] => []
      | i :: is => instItems p .iafs i ++ is.flatMap (instItems p .iads)) ++ [.int .iads none])

/-- **The items of a plan**, in decoding order: the initial DT, then the strips. -/
def items (p : Params) (plan : Plan) : List Item :=
  .int .iadt (some plan.dt0) :: plan.strips.flatMap (stripItems p)

/-! ## Validity -/

/-- An integer codable by the `IAx` procedures (`|v| ≤ 4436 + 2³² − 1`). -/
def intOk (v : Int) : Bool := v.natAbs ≤ Spec.IntCode.maxMagnitude

/-- The refinement of an instance is decodable: none without SBREFINE; with it, refined sizes
≥ 0, refinement parameters that `Spec.Refine.validate` accepts (SBRTEMPLATE, SBRAT), codable
deltas and a well-formed refined bitmap of the refined size. -/
def refOk (p : Params) (i : Inst) : Bool :=
  match i.refinement with
  | none => true
  | some r =>
    let sym := symbolOf p i.id
    let rp := Spec.Text.refineParams p sym r.rdw r.rdh r.rdx r.rdy
    decide (0 ≤ (sym.width : Int) + r.rdw ∧ 0 ≤ (sym.height : Int) + r.rdh) &&
      (p.refine && (Spec.Refine.validate rp).isSome &&
      intOk r.rdw && intOk r.rdh && intOk r.rdx && intOk r.rdy &&
      r.bitmap.width == rp.width && r.bitmap.height == rp.height &&
      r.bitmap.rows.length == r.bitmap.height &&
      r.bitmap.rows.all (·.length == r.bitmap.width))

/-- An instance is decodable: codable S and CURT, ID below SBNUMSYMS and `2^SBSYMCODELEN`,
decodable refinement. -/
def instOk (p : Params) (i : Inst) : Bool :=
  intOk i.s && intOk i.t && decide (i.id < p.symbols.length) &&
    decide (i.id < 2 ^ p.symCodeLen) && refOk p i

/-- **A valid plan** (module doc): what the decoder needs to rebuild `compose`. -/
def Plan.valid (p : Params) (plan : Plan) : Bool :=
  intOk plan.dt0 && count plan.strips == p.numInstances &&
    plan.strips.all fun sp => intOk sp.dt && !sp.insts.isEmpty && sp.insts.all (instOk p)

/-- SI of an instance placed from the variables `st` (CURS already set): CURS plus the advance
before placement. -/
def siOf (p : Params) (st : Loop) (i : Inst) : Int :=
  st.curS + Spec.Text.preAdvance p.refCorner p.transposed (instBitmap p i).width
    (instBitmap p i).height

/-- The `(STRIPT, SI)` of the instances after the first of a strip, and the final variables. -/
def traceRest (p : Params) : Loop → List Inst → List (Int × Int) × Loop
  | st, [] => ([], st)
  | st, i :: is =>
    let st := { st with curS := st.curS + i.s + p.dsOffset }
    let r := traceRest p (placeInst p st i) is
    ((st.stripT, siOf p st i) :: r.1, r.2)

/-- The `(STRIPT, SI)` of the instances of some strips. -/
def traceStrips (p : Params) : Loop → List Strip → List (Int × Int)
  | _, [] => []
  | st, sp :: sps =>
    match sp.insts with
    | [] => traceStrips p st sps
    | i :: is =>
      let st := stripStart p st sp.dt i.s
      let r := traceRest p (placeInst p st i) is
      ((st.stripT, siOf p st i) :: r.1) ++ traceStrips p r.2 sps

/-- The `(STRIPT, SI)` of every instance in decoding order (SI = the reference corner's S). -/
def trace (p : Params) (plan : Plan) : List (Int × Int) :=
  traceStrips p (Spec.Text.initLoop p plan.dt0) plan.strips

/-- **An ordered plan** (module doc): DT ≥ 0 after the first strip, S nondecreasing within a
strip, CURT in `[0, SBSTRIPS)`. -/
def Plan.ordered (p : Params) (plan : Plan) : Bool :=
  (plan.strips.drop 1).all (fun sp => decide (0 ≤ sp.dt)) &&
    plan.strips.all (fun sp => sp.insts.all fun i => decide (0 ≤ i.t ∧ i.t < p.strips)) &&
    let tr := trace p plan
    (tr.zip (tr.drop 1)).all fun (a, b) => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

/-! ## Plans from placed symbols -/

/-- The reference corner `(S, T)` of a `w × h` bitmap whose top-left pixel is at `(x, y)`
(the inverse of `Spec.Text.placement`). -/
def refPoint (c : Corner) (transposed : Bool) (x y : Int) (w h : Nat) : Int × Int :=
  let rx := if c.isRight then x + ((w : Int) - 1) else x
  let ry := if c.isBottom then y + ((h : Int) - 1) else y
  if transposed then (ry, rx) else (rx, ry)

/-- A placed instance with its strip, CURT and SI computed. -/
structure Placed where
  /-- Symbol ID. -/
  id : Nat
  /-- STRIPT of its strip (a multiple of SBSTRIPS). -/
  stripT : Int
  /-- CURT = T − STRIPT, in `[0, SBSTRIPS)`. -/
  curT : Int
  /-- SI, the reference corner's S. -/
  si : Int

/-- Groups consecutive placed instances of the same strip. -/
def groupStrips : List Placed → List (Int × List Placed)
  | [] => []
  | a :: rest =>
    match groupStrips rest with
    | (t, g) :: gs => if t = a.stripT then (t, a :: g) :: gs else (a.stripT, [a]) :: (t, g) :: gs
    | [] => [(a.stripT, [a])]

/-- The advances of symbol `id` before and after placement (6.4.5 steps 4 c vi, xi). -/
def advances (p : Params) (id : Nat) : Int × Int :=
  let sym := symbolOf p id
  (Spec.Text.preAdvance p.refCorner p.transposed sym.width sym.height,
    Spec.Text.postAdvance p.refCorner p.transposed sym.width sym.height)

/-- The instances after the first of a strip, from CURS: IDS = SI − pre − CURS − SBDSOFFSET. -/
def restOf (p : Params) : Int → List Placed → List Inst
  | _, [] => []
  | curS, b :: bs =>
    let (pre, post) := advances p b.id
    { s := b.si - pre - curS - p.dsOffset, t := b.curT, id := b.id } :: restOf p (b.si + post) bs

/-- The instances of one strip: DFS from FIRSTS, then IDS from CURS; returns them with the new
FIRSTS. -/
def stripInsts (p : Params) (firstS : Int) : List Placed → List Inst × Int
  | [] => ([], firstS)
  | a :: rest =>
    let (pre, post) := advances p a.id
    let start := a.si - pre
    ({ s := start - firstS, t := a.curT, id := a.id } :: restOf p (a.si + post) rest, start)

/-- The strips of a plan from grouped instances, STRIPT and FIRSTS carried. -/
def planStrips (p : Params) : Int → Int → List (Int × List Placed) → List Strip
  | _, _, [] => []
  | stripT, firstS, (t, g) :: gs =>
    let r := stripInsts p firstS g
    { dt := (t - stripT) / (p.strips : Int), insts := r.1 } :: planStrips p t r.2 gs

/-- **A plan from placed symbols** `(symbol ID, x, y)` (`(x, y)` = the top-left pixel of the
symbol in the region) for the parameters' corner, transposition, SBSTRIPS and SBDSOFFSET
(module doc). Instances are sorted stably by strip then S, so with an order-sensitive operator
equal keys keep their input order; SBNUMINSTANCES must be the number of placed symbols. -/
def planOf (p : Params) (placed : List (Nat × Int × Int)) : Plan :=
  let ps : List Placed := placed.map fun (id, x, y) =>
    let sym := symbolOf p id
    let (si, ti) := refPoint p.refCorner p.transposed x y sym.width sym.height
    let st := ti / (p.strips : Int) * (p.strips : Int)
    { id, stripT := st, curT := ti - st, si }
  let sorted := ps.mergeSort fun a b => a.stripT < b.stripT || (a.stripT == b.stripT && a.si ≤ b.si)
  { dt0 := 0, strips := planStrips p 0 0 (groupStrips sorted) }

/-! ## The arithmetic encoder -/

/-- `R`: the refinement contexts at `[0, R)` (`Spec.Text.refineContextCount`). -/
def refineBase (p : Params) : Nat := Spec.Text.refineContextCount p

/-- The number of contexts of a region in the combined layout (module doc). -/
def contextsSize (p : Params) : Nat := refineBase p + intContextsSize p.symCodeLen

/-- The `(context, decision)` pairs of one item in the combined layout with the integer
contexts at `base` and IAID code length `len`. -/
def itemPairs (base len : Nat) : Item → List (Nat × Bool)
  | .int t v => (IntCode.encodeIAx v).map fun q => (base + t.offset + q.1, q.2)
  | .id v => (IntCode.encodeIAID len v).map fun q => (base + iaidOffset + q.1, q.2)
  | .ref rp b => Refine.encode rp b

/-- The pairs of a list of items. -/
def encodeItems (base len : Nat) (its : List Item) : List (Nat × Bool) :=
  its.flatMap (itemPairs base len)

/-- **The arithmetic text region encoder**: the `(context, decision)` pairs of a plan in the
combined layout of `JBIG2.Text` (module doc). -/
def encodeArith (p : Params) (plan : Plan) : List (Nat × Bool) :=
  encodeItems (refineBase p) p.symCodeLen (items p plan)

/-- **The arithmetic text region data**: the pairs coded by the reference MQ encoder from
`contextsSize p` fresh contexts, terminated with the T.88 `FLUSH`. -/
def encodeArithBytes (p : Params) (plan : Plan) : List UInt8 :=
  MQ.encodeFresh (contextsSize p) (encodeArith p plan)

/-! ## The Huffman encoder -/

/-- `v` as `n` raw bits, MSB first; `none` unless `0 ≤ v < 2^n`. -/
def rawBits (n : Nat) : Option Int → Option (List Bool)
  | some v => if 0 ≤ v ∧ v < (2 : Int) ^ n then some (IntCode.natBits n v.toNat) else none
  | none => none

/-- The bits of one item at bit position `pos` of the enclosing byte-aligned stream, with the
refinement contexts `gr` (module doc); the new contexts. -/
def huffItem (p : Params) (tb : Spec.Text.HuffTables) (pos : Nat) (gr : Spec.MQ.Contexts) :
    Item → Option (List Bool × Spec.MQ.Contexts)
  | .int t v =>
    let bits := match t with
      | .iadt => Huffman.encode tb.dt v
      | .iafs => Huffman.encode tb.fs v
      | .iads => Huffman.encode tb.ds v
      | .iait => rawBits p.logStrips v
      | .iari => rawBits 1 v
      | .iardw => Huffman.encode tb.rdw v
      | .iardh => Huffman.encode tb.rdh v
      | .iardx => Huffman.encode tb.rdx v
      | .iardy => Huffman.encode tb.rdy v
      | _ => none
    bits.map (·, gr)
  | .id v => (Huffman.encode tb.symCodes (some (v : Int))).map (·, gr)
  | .ref rp b =>
    let r := MQ.encodeMany MQ.initenc gr (Refine.encode rp b)
    let bytes := MQ.flushT88 r.1
    match Huffman.encode tb.rsize (some (bytes.length : Int)) with
    | none => none
    | some c =>
      let n := (pos + c.length) % 8
      some (c ++ List.replicate ((8 - n) % 8) false ++ Spec.MQ.bitsOf bytes, r.2)

/-- The bits of a list of items from bit position `pos` and contexts `gr`. -/
def huffItems (p : Params) (tb : Spec.Text.HuffTables) :
    Nat → Spec.MQ.Contexts → List Item → Option (List Bool)
  | _, _, [] => some []
  | pos, gr, it :: rest =>
    match huffItem p tb pos gr it with
    | none => none
    | some (bs, gr) => (huffItems p tb (pos + bs.length) gr rest).map (bs ++ ·)

/-- **The Huffman text region encoder**: the bits of a plan with the coded tables `tb`, the
region data starting `phase` bits into a byte-aligned stream, fresh refinement contexts
(module doc); `none` when a value is not codable. Not padded at the end. -/
def encodeHuffman (p : Params) (tb : Spec.Text.HuffTables) (plan : Plan) (phase : Nat := 0) :
    Option (List Bool) :=
  huffItems p tb phase (Spec.MQ.freshContexts (Spec.Text.refineContextCount p)) (items p plan)

end JBIG2.Encode.Text
