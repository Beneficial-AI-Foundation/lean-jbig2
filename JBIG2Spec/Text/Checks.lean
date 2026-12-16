import JBIG2Spec.Text
import JBIG2Encode.IntCode
import JBIG2Encode.Refine

/-!
# Checks: arithmetic text regions built with the reference encoders (T.88 6.4)

Plan.md §4 (C9), §5.2. End-to-end `#guard`s for `JBIG2.Spec.Text.decodeArithFresh`
(T.88 6.4.5 with the Annex A integer procedures and the 6.3 refinement decoder on one MQ
stream). Kept out of `JBIG2Spec/Text.lean` so that the specification does not import the
reference encoder (as `JBIG2Spec/Refine.lean`, task 4.3). Secondary-source caveat: see the
module doc of `JBIG2Spec/Text.lean`.

A region's data is built from a *plan* (strips of instances): the plan gives the sequence of
coded items (integers per `IAx` kind, symbol IDs, refinement bitmaps); each item is encoded
by the reference encoders (`JBIG2.Encode.IntCode.encodeIAx`/`encodeIAID`,
`JBIG2.Encode.Refine.encode`) in its own context range of one combined context list (`IAx`
kind `t` at `t.index · 512`, `IAID` at `13 · 512`, refinement after the `2^len` `IAID`
contexts) and the whole pair list is coded by `JBIG2.Encode.MQ.encodeFresh`. Since each
context evolves on its own, one combined list with disjoint ranges codes exactly what the
spec decoder reads with one list per procedure.

The arithmetic decode is compared with (a) the same plan run through a scripted back end
(values straight from the plan, no MQ coder) — all four corners, transposed or not,
SBDSOFFSET ≠ 0, two strips per region and SBSTRIPS = 2 — and (b) hand-drawn regions.
-/

namespace JBIG2.Spec.Text.Checks

open JBIG2.Spec (Bitmap)
open JBIG2.IntDecode (IAxKind iaidOffset)

/-- One coded item of a text region. -/
inductive Item where
  /-- An integer (`none` = OOB) with an `IAx` procedure. -/
  | int (t : IAxKind) (v : Option Int)
  /-- A symbol ID. -/
  | id (v : Nat)
  /-- A refinement region `b` with parameters `rp`. -/
  | ref (rp : Refine.Params) (b : Bitmap)

/-- The `(context, decision)` pairs of an item in the combined layout. -/
def pairsOf (len : Nat) : Item → List (Nat × Bool)
  | .int t v => (Encode.IntCode.encodeIAx v).map fun cd => (t.offset + cd.1, cd.2)
  | .id v => (Encode.IntCode.encodeIAID len v).map fun cd => (iaidOffset + cd.1, cd.2)
  | .ref rp b => (Encode.Refine.encode rp b).map fun cd => (iaidOffset + 2 ^ len + cd.1, cd.2)

/-- The bytes of a sequence of items (fresh contexts, T.88 `FLUSH`). -/
def encodeItems (len : Nat) (items : List Item) : List UInt8 :=
  Encode.MQ.encodeFresh (iaidOffset + 2 ^ len + 8192) (items.flatMap (pairsOf len))

/-- The value a scripted back end returns for an item. -/
def scriptValue : Item → Option Int
  | .int _ v => v
  | .id v => some v
  | .ref _ _ => some 0

/-- A scripted back end (no coder): values in order; refinement yields the reference. -/
def script : Source (List (Option Int)) where
  int _ s := match s with | v :: rest => some (v, rest) | [] => none
  symbolId s := match s with | some v :: rest => some (v.toNat, rest) | _ => none
  refine rp s := some (rp.reference, s)

/-- One instance of a plan: S value (DFS for the first of a strip, IDS for the others), CURT
and symbol ID. -/
structure Inst where
  /-- DFS or IDS. -/
  s : Int
  /-- CURT (coded only when SBSTRIPS > 1). -/
  t : Int
  /-- Symbol ID. -/
  id : Nat

/-- The items of one instance (no refinement: RI = 0 coded when SBREFINE = 1). -/
def instItems (p : Params) (first : Bool) (i : Inst) : List Item :=
  [.int (if first then .iafs else .iads) (some i.s)] ++
    (if p.strips = 1 then [] else [.int .iait (some i.t)]) ++ [.id i.id] ++
    (if p.refine then [.int .iari (some 0)] else [])

/-- The items of a plan: initial DT, then per strip DT, its instances and the closing OOB. -/
def planItems (p : Params) (dt0 : Int) (strips : List (Int × List Inst)) : List Item :=
  .int .iadt (some dt0) :: strips.flatMap fun (dt, insts) =>
    .int .iadt (some dt) ::
      (match insts with
        | [] => []
        | i :: is => instItems p true i ++ is.flatMap (instItems p false)) ++
      [.int .iads none]

/-- `#` black, `.` white. -/
def bm (rows : List String) : Bitmap :=
  ⟨(rows.headD "").length, rows.length, rows.map fun r => r.toList.map (· == '#')⟩

/-- Three symbols: 2 × 2, 3 × 1, 1 × 3. -/
def syms : List Bitmap := [bm ["##", "#."], bm ["###"], bm ["#", "#", "#"]]

/-- A 16 × 12 region with 6 instances in 2 strips of SBSTRIPS = 2, SBDSOFFSET = −2. -/
def base : Params :=
  { width := 16, height := 12, numInstances := 6, logStrips := 1, refCorner := .topLeft,
    transposed := false, combOp := .or, defPixel := false, dsOffset := -2, refine := false,
    rTemplate := 0, rAtPixels := [], symbols := syms, symCodeLen := 2 }

/-- The plan: STRIPT = −2·1 → strip DT 2 (STRIPT 2), then DT 2 (STRIPT 6). -/
def plan : List (Int × List Inst) :=
  [(2, [⟨1, 0, 0⟩, ⟨3, 1, 1⟩, ⟨2, 0, 2⟩]), (2, [⟨4, 1, 2⟩, ⟨4, 0, 0⟩, ⟨3, 1, 1⟩])]

/-- Arithmetic decode of the encoded plan, and the scripted decode of the same plan. -/
def both (p : Params) : Option Bitmap × Option Bitmap :=
  let items := planItems p 1 plan
  (decodeArithFresh p (encodeItems p.symCodeLen items),
    (decode p script (items.map scriptValue)).map (·.1))

-- Every corner, transposed or not: arithmetic = scripted, and the region is not empty.
#guard [Corner.topLeft, .topRight, .bottomLeft, .bottomRight].all fun c =>
  [false, true].all fun tr =>
    let r := both { base with refCorner := c, transposed := tr }
    r.1 == r.2 && r.1.isSome && r.1 != some (Bitmap.new 16 12 false)

-- Along S the corner only shifts the bitmap by the CURS advance it also applies, so
-- untransposed TOPLEFT = TOPRIGHT and BOTTOMLEFT = BOTTOMRIGHT, transposed TOPLEFT =
-- BOTTOMLEFT and TOPRIGHT = BOTTOMRIGHT; the four remaining regions are pairwise different.
#guard
  let r := fun c tr => (both { base with refCorner := c, transposed := tr }).1
  r .topLeft false == r .topRight false && r .bottomLeft false == r .bottomRight false &&
  r .topLeft true == r .bottomLeft true && r .topRight true == r .bottomRight true &&
  [r .topLeft false, r .bottomLeft false, r .topLeft true, r .topRight true].eraseDups.length == 4

-- Default pixel 1 with XOR and with SBREFINE = 1 (RI = 0 coded per instance).
#guard
  let r := both { base with defPixel := true, combOp := .xor, refine := true }
  r.1 == r.2 && r.1.isSome

/-- Two instances in one strip (SBSTRIPS = 1, TOPLEFT, SBDSOFFSET = 1). -/
def small : Params :=
  { width := 8, height := 3, numInstances := 2, logStrips := 0, refCorner := .topLeft,
    transposed := false, combOp := .or, defPixel := false, dsOffset := 1, refine := false,
    rTemplate := 0, rAtPixels := [], symbols := syms, symCodeLen := 2 }

-- Hand-drawn: DT₀ = 0, DT = 0 (STRIPT 0); DFS = 1 → A (2 × 2) at (1, 0), CURS → 2;
-- IDS = 1 → CURS = 2 + 1 + 1 = 4 → B (3 × 1) at (4, 0).
#guard decodeArithFresh small (encodeItems 2
    [.int .iadt (some 0), .int .iadt (some 0), .int .iafs (some 1), .id 0,
     .int .iads (some 1), .id 1, .int .iads none]) ==
  some (bm [".##.###.", ".#......", "........"])

/-- `small` with refinement (SBRTEMPLATE 0, nominal AT pixels). -/
def smallR : Params :=
  { small with refine := true, rAtPixels := [⟨-1, -1⟩, ⟨-1, -1⟩] }

/-- The refinement of symbol B (3 × 1) to 4 × 2 with RDW = 1, RDH = 1, RDX = RDY = 0
(GRREFERENCEDX = ⌊1/2⌋ + 0 = 0). -/
def refinedB : Bitmap := bm ["####", ".#.#"]

-- Hand-drawn with a refined instance: A unrefined at (1, 0) (RI = 0); B refined (RI = 1,
-- RDW = 1, RDH = 1, RDX = 0, RDY = 0) to 4 × 2 at (4, 0).
#guard decodeArithFresh smallR (encodeItems 2
    [.int .iadt (some 0), .int .iadt (some 0), .int .iafs (some 1), .id 0, .int .iari (some 0),
     .int .iads (some 1), .id 1, .int .iari (some 1), .int .iardw (some 1),
     .int .iardh (some 1), .int .iardx (some 0), .int .iardy (some 0),
     .ref (refineParams smallR (bm ["###"]) 1 1 0 0) refinedB, .int .iads none]) ==
  some (bm [".##.####", ".#...#.#", "........"])

end JBIG2.Spec.Text.Checks
