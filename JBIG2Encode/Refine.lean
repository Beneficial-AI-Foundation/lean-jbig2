import JBIG2Spec.Refine
import JBIG2Encode.MQ

/-!
# Reference encoder: generic refinement regions (mirror of T.88 6.3.5.6)

Plan.md §4 (C8, "the spec refinement decoder inverts the reference refinement encoder"),
§5.3 (reference encoders, for tests and proofs only). T.88 clauses (08/2018 numbering,
`docs/standard.md`): 6.3.5.3 (templates and AT pixels), 6.3.5.6 (decoding procedure, TPGRON);
Annex E (MQ coder).

The encoder walks the bitmap in the order of the specification decoder
`JBIG2.Spec.Refine.decode` and writes the `(context, decision)` pairs that decoder reads:

* rows `y = 0 … GRH − 1`; with TPGRON, first the decision SLTP in the template's fixed
  context `Template.sltpContext`, where `SLTP = LTP_{y−1} XOR LTP_y` — the decoder toggles
  its `LTP` with SLTP, so it ends with `LTP_y`;
* then every pixel `x = 0 … GRW − 1` that is **not implicit** (`implicitAt … LTP_y x y =
  none`) writes `(contextOf b GRREFERENCE DX DY x y offsets, b(x, y))`; implicit pixels write
  nothing. The context is computed **on the final bitmap `b`**: every region offset is causal
  (`validate_causal`), so it reads only pixels the decoder has already reconstructed — the
  round trip (`JBIG2Spec/RefineRoundTrip.lean`) proves this.

**The encoder's LTP choice** (`rowTypical`). In a typical row an implicit pixel is not coded
and the decoder gives it the value of its uniform 3 × 3 reference window, whatever `b` holds.
The encoder therefore marks row `y` typical (`LTP_y = 1`) **only when TPGRON = 1 and every
pixel of the row that would be implicit already has its implicit value in `b`**; otherwise
`LTP_y = 0` and every pixel is coded. With this choice the round trip needs no precondition
beyond a well-formed `b` of the region's size. (Marking a row typical whenever allowed is
the only choice that saves decisions; it is also the one the spec module's old private
check encoder made.) Without TPGRON, `LTP` stays 0 and every pixel is coded.

`encode p b` returns the pairs (empty when `validate p` fails); `encodeBytes p b` codes them
with the reference MQ encoder from `contextCount p` fresh contexts and terminates with T.88's
`FLUSH` (`JBIG2.Encode.MQ.encodeFresh`), the input `JBIG2.Spec.Refine.decodeFresh` expects.
-/

namespace JBIG2.Encode.Refine

open JBIG2 (ATPixel)
open JBIG2.Spec.Refine

/-- Row `y` of `b` may be coded typical: every pixel `x < w` that is implicit in a typical
row (uniform 3 × 3 reference window around `(x − DX, y − DY)`) has that window's value. -/
def rowTypical (r : Spec.Bitmap) (dx dy : Int) (b : Spec.Bitmap) (w y : Nat) : Bool :=
  (List.range w).all fun x =>
    match implicitAt r dx dy true x y with
    | some v => v == b.get x y
    | none => true

/-- The pairs of pixels `x, x+1, …` (`n` of them) of row `y` with the row's `LTP`: implicit
pixels write nothing, the others their context in `b` and their value (mirror of
`pixelLoop`). -/
def pixelPairs (offs : Offsets) (r : Spec.Bitmap) (dx dy : Int) (ltp : Bool) (b : Spec.Bitmap)
    (y : Nat) : (n x : Nat) → List (Nat × Bool)
  | 0, _ => []
  | n + 1, x =>
    match implicitAt r dx dy ltp x y with
    | some _ => pixelPairs offs r dx dy ltp b y n (x + 1)
    | none =>
      (contextOf b r dx dy x y offs, b.get x y) :: pixelPairs offs r dx dy ltp b y n (x + 1)

/-- The pairs of rows `y, y+1, …` (`n` of them) of a region of width `w`, carrying `LTP`
(mirror of `rowLoop`). Without TPGRON `LTP` is left as it is (it starts at 0). -/
def rowPairs (t : Template) (offs : Offsets) (r : Spec.Bitmap) (dx dy : Int) (tpgron : Bool)
    (w : Nat) (b : Spec.Bitmap) : (n y : Nat) → (ltp : Bool) → List (Nat × Bool)
  | 0, _, _ => []
  | n + 1, y, ltp =>
    let ltp' := if tpgron then rowTypical r dx dy b w y else ltp
    (if tpgron then [(t.sltpContext, Bool.xor ltp ltp')] else []) ++
      (pixelPairs offs r dx dy ltp' b y w 0 ++ rowPairs t offs r dx dy tpgron w b n (y + 1) ltp')

/-- The `(context, decision)` pairs that code `b` as a refinement region with parameters `p`;
empty when `validate p` fails. -/
def encode (p : Params) (b : Spec.Bitmap) : List (Nat × Bool) :=
  match validate p with
  | none => []
  | some (t, offs) =>
    rowPairs t offs p.reference p.refDX p.refDY p.tpgron p.width b p.height 0 false

/-- The bytes of the region: `encode p b` coded from `contextCount p` fresh contexts and
terminated with T.88's `FLUSH` (`0xFF 0xAC`). -/
def encodeBytes (p : Params) (b : Spec.Bitmap) : List UInt8 :=
  JBIG2.Encode.MQ.encodeFresh (contextCount p) (encode p b)

/-! ## Checks: encode, then decode with the specification -/

section Checks

/-- A linear congruential generator step. -/
private def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 0x80000000

/-- A pseudo-random `w × h` bitmap from `seed` with blocks of `k × k` equal pixels (density
`p/256`), so that reference windows are often uniform. -/
private def randomBitmap (w h k p seed : Nat) : Spec.Bitmap :=
  let k := max k 1
  let cw := (w + k - 1) / k
  let ch := (h + k - 1) / k
  let cells := (List.range (cw * ch)).foldl (fun (acc : Array Bool × Nat) _ =>
    let x := lcg acc.2
    (acc.1.push (decide (x / 0x100 % 0x100 < p)), x)) (#[], seed)
  Spec.Bitmap.ofFn w h fun x y => cells.1.getD ((y / k) * cw + x / k) false

/-- `b` shifted by `(sx, sy)` with a sprinkling of flipped pixels (density `q/256`): a
plausible reference for `b` (the refinement of a near-copy). -/
private def perturb (b : Spec.Bitmap) (w h : Nat) (sx sy : Int) (q seed : Nat) : Spec.Bitmap :=
  let noise := randomBitmap w h 1 q seed
  Spec.Bitmap.ofFn w h fun x y =>
    Bool.xor (b.getI ((x : Int) - sx) ((y : Int) - sy)) (noise.get x y)

/-- Encode then spec-decode `b` (width and height from `b`). -/
private def rt (t : Nat) (ats : List ATPixel) (ref : Spec.Bitmap) (dx dy : Int) (tp : Bool)
    (b : Spec.Bitmap) : Bool :=
  let p : Params := { width := b.width, height := b.height, grTemplate := t, reference := ref,
                      refDX := dx, refDY := dy, tpgron := tp, atPixels := ats }
  decodeFresh p (encodeBytes p b) == some b

/-- The template / AT sets tried: nominal and custom. -/
private def atSets : List (Nat × List ATPixel) :=
  [(0, Template.nominalAT .t0), (0, [⟨-3, -2⟩, ⟨2, 3⟩]), (0, [⟨-1, 0⟩, ⟨0, 0⟩]),
   (0, [⟨4, -1⟩, ⟨-5, -4⟩]), (1, [])]

/-- The reference offsets tried. -/
private def shifts : List (Int × Int) := [(0, 0), (1, 0), (-1, 2), (2, -1), (-3, -2)]

-- Random regions × random references (both unrelated and near-copies of the region), every
-- template / AT set, several DX/DY, TPGRON off and on.
#guard atSets.all fun (t, ats) => shifts.all fun (dx, dy) => (List.range 2).all fun seed =>
  let w := 7 + seed * 6 + t
  let h := 5 + seed * 3
  let b := randomBitmap w h (1 + seed * 2) (90 + 60 * seed) (seed * 7919 + t * 31 + 3)
  let near := perturb b (w + 2) (h + 1) (-dx) (-dy) 12 (seed + 17)
  let far := randomBitmap (w + 3) (h + 2) 2 128 (seed * 13 + 5)
  rt t ats near dx dy false b && rt t ats near dx dy true b &&
    rt t ats far dx dy false b && rt t ats far dx dy true b

-- Degenerate sizes: empty, one pixel, one row, one column; empty and uniform references.
#guard [(0, 0), (1, 1), (17, 1), (1, 9), (0, 4), (5, 0)].all fun (w, h) =>
  let b := randomBitmap w h 1 128 (w + 3 * h)
  rt 0 (Template.nominalAT .t0) b 0 0 true b && rt 1 [] b 0 0 true b &&
    rt 0 (Template.nominalAT .t0) (Spec.Bitmap.new 0 0 false) 1 1 true b &&
    rt 1 [] (Spec.Bitmap.new 3 3 true) (-1) 0 true b
#guard rt 0 (Template.nominalAT .t0) (Spec.Bitmap.new 20 6 true) 0 0 true
  (Spec.Bitmap.new 20 6 true)
#guard rt 1 [] (Spec.Bitmap.new 20 6 false) 0 0 true (Spec.Bitmap.new 20 6 true)

/-- With TPGRON, a region equal to its reference codes far fewer decisions (typical
prediction really fires). -/
private def tpSaves (t : Nat) (ats : List ATPixel) : Bool :=
  let b := randomBitmap 24 16 4 128 99
  let p (tp : Bool) : Params := { width := 24, height := 16, grTemplate := t, reference := b,
                                  tpgron := tp, atPixels := ats }
  (encode (p true) b).length * 2 < (encode (p false) b).length

#guard tpSaves 0 (Template.nominalAT .t0) && tpSaves 1 []

/-- Parameters with the given template and AT pixels (3 × 3, reference all 1). -/
private def p3 (t : Nat) (ats : List ATPixel) : Params :=
  { width := 3, height := 3, grTemplate := t, reference := Spec.Bitmap.new 3 3 true,
    atPixels := ats }

-- Invalid parameters write nothing.
#guard encode (p3 0 [⟨0, 0⟩, ⟨0, 0⟩]) (Spec.Bitmap.new 3 3 true) == []
#guard encode (p3 2 []) (Spec.Bitmap.new 3 3 true) == []
#guard encode (p3 1 [⟨-1, -1⟩]) (Spec.Bitmap.new 3 3 true) == []

end Checks

end JBIG2.Encode.Refine
