import JBIG2Spec.Generic
import JBIG2Encode.MQ

/-!
# Reference encoder: generic regions with arithmetic coding (mirror of T.88 6.2.5.7)

Plan.md §4 (C6, "decoding inverts the reference encoder"), §5.3 (reference encoders, for
tests and proofs only). T.88 clauses (08/2018 numbering, `docs/standard.md`): 6.2.5.3–6.2.5.4
(templates and AT pixels), 6.2.5.7 (decoding procedure: TPGDON, USESKIP); Annex E (MQ coder).

The encoder walks the bitmap in the order of the specification decoder
`JBIG2.Spec.Generic.decode` and writes the `(context, decision)` pairs that decoder reads:

* rows `y = 0 … GBH − 1`; with TPGDON, first the decision SLTP in the template's fixed
  context `Template.sltpContext`, where `SLTP = LTP_{y−1} XOR LTP_y` and `LTP_y` says that row
  `y` equals the row above (`typical`; row −1 reads 0) — the decoder toggles its `LTP` with
  SLTP, so it ends with `LTP_y`;
* a typical row (`LTP_y = 1`) writes nothing more (the decoder copies the row above);
* otherwise every pixel `x = 0 … GBW − 1` that SKIP does not mark writes
  `(contextOf b x y offsets, b(x, y))`. The context is computed **on the final bitmap `b`**,
  not on a partially decoded one: every template offset is causal (`offsets_causal`), so it
  reads only pixels the decoder has already reconstructed — the round trip
  (`JBIG2Spec/GenericRoundTrip.lean`) proves this.

Skipped pixels write nothing; the decoder sets them to 0, so the round trip needs every
skipped pixel of `b` to be 0 (outside typical rows, which ignore SKIP).

`encode p b` returns the pairs (empty when `validate p` fails); `encodeBytes p b` codes them
with the reference MQ encoder from `contextCount p` fresh contexts and terminates with T.88's
`FLUSH` (`JBIG2.Encode.MQ.encodeFresh`), the input `JBIG2.Spec.Generic.decodeFresh` expects.
-/

namespace JBIG2.Encode.Generic

open JBIG2 (ATPixel)
open JBIG2.Spec.Generic

/-- Row `y` of `b` is typical over its first `w` pixels: each equals the pixel above (row −1
reads 0), exactly what the decoder's `copyLoop` writes. -/
def typical (b : Spec.Bitmap) (w y : Nat) : Bool :=
  (List.range w).all fun x => b.get x y == b.getI x ((y : Int) - 1)

/-- The pairs of pixels `x, x+1, …` (`n` of them) of row `y`: skipped pixels write nothing,
the others their context in `b` and their value (mirror of `pixelLoop`). -/
def pixelPairs (offs : List (Int × Int)) (skip : Option Spec.Bitmap) (b : Spec.Bitmap)
    (y : Nat) :
    (n x : Nat) → List (Nat × Bool)
  | 0, _ => []
  | n + 1, x =>
    if skipAt skip x y then pixelPairs offs skip b y n (x + 1)
    else (contextOf b x y offs, b.get x y) :: pixelPairs offs skip b y n (x + 1)

/-- The pairs of rows `y, y+1, …` (`n` of them) of a region of width `w`, carrying `LTP`
(mirror of `rowLoop`). Without TPGDON `LTP` is left as it is (it starts at 0). -/
def rowPairs (t : Template) (offs : List (Int × Int)) (tpgdon : Bool) (skip : Option Spec.Bitmap)
    (w : Nat) (b : Spec.Bitmap) : (n y : Nat) → (ltp : Bool) → List (Nat × Bool)
  | 0, _, _ => []
  | n + 1, y, ltp =>
    let ltp' := if tpgdon then typical b w y else ltp
    (if tpgdon then [(t.sltpContext, Bool.xor ltp ltp')] else []) ++
      ((if ltp' then [] else pixelPairs offs skip b y w 0) ++
        rowPairs t offs tpgdon skip w b n (y + 1) ltp')

/-- The `(context, decision)` pairs that code `b` as a generic region with parameters `p`
(MMR = 0); empty when `validate p` fails. -/
def encode (p : Params) (b : Spec.Bitmap) : List (Nat × Bool) :=
  match validate p with
  | none => []
  | some (t, offs) => rowPairs t offs p.tpgdon p.skip p.width b p.height 0 false

/-- The bytes of the region: `encode p b` coded from `contextCount p` fresh contexts and
terminated with T.88's `FLUSH` (`0xFF 0xAC`). -/
def encodeBytes (p : Params) (b : Spec.Bitmap) : List UInt8 :=
  JBIG2.Encode.MQ.encodeFresh (contextCount p) (encode p b)

/-! ## Checks: encode, then decode with the specification -/

section Checks

/-- A linear congruential generator step. -/
private def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 0x80000000

/-- A pseudo-random `w × h` bitmap from `seed`: each row is either a copy of the row above
(about one in three, so typical prediction triggers) or random pixels (density `p/256`). -/
private def randomBitmap (w h p seed : Nat) : Spec.Bitmap :=
  let rows := (List.range h).foldl (fun (acc : List (List Bool) × Nat) _ =>
    let (rs, x) := acc
    let x := lcg x
    if x / 0x10000 % 3 == 0 then
      (rs ++ [rs.getLast?.getD (List.replicate w false)], x)
    else
      let (row, x) := (List.range w).foldl (fun (a : List Bool × Nat) _ =>
        let x := lcg a.2
        (a.1 ++ [decide (x / 0x100 % 0x100 < p)], x)) ([], x)
      (rs ++ [row], x)) ([], seed)
  ⟨w, h, rows.1⟩

/-- Clears the pixels of `b` that `skip` marks (the round trip's precondition). -/
private def clearSkipped (skip : Spec.Bitmap) (b : Spec.Bitmap) : Spec.Bitmap :=
  Spec.Bitmap.ofFn b.width b.height fun x y => b.get x y && !skip.get x y

/-- Encode then spec-decode `b` with the given parameters (width and height from `b`). -/
private def rt (t : Nat) (ext tp : Bool) (ats : List ATPixel) (skip : Option Spec.Bitmap)
    (b : Spec.Bitmap) : Bool :=
  let b := match skip with | none => b | some sk => clearSkipped sk b
  let p : Params := { width := b.width, height := b.height, gbTemplate := t, ext := ext,
                      tpgdon := tp, atPixels := ats, skip := skip }
  decodeFresh p (encodeBytes p b) == some b

/-- The AT pixel sets tried: nominal and custom, per template. -/
private def atSets : List (Nat × Bool × List ATPixel) :=
  [(0, false, Template.nominalAT .t0), (0, false, [⟨-1, -1⟩, ⟨-5, -3⟩, ⟨4, -1⟩, ⟨-7, 0⟩]),
   (1, false, Template.nominalAT .t1), (1, false, [⟨-6, -2⟩]),
   (2, false, Template.nominalAT .t2), (2, false, [⟨5, -3⟩]),
   (3, false, Template.nominalAT .t3), (3, false, [⟨-3, 0⟩]),
   (0, true, Template.nominalAT .ext),
   (0, true, [⟨-5, 0⟩, ⟨0, -3⟩, ⟨-2, -4⟩, ⟨-1, -1⟩, ⟨7, -2⟩, ⟨2, -1⟩, ⟨-3, 0⟩, ⟨-4, -1⟩,
     ⟨2, -3⟩, ⟨3, -2⟩, ⟨-6, -2⟩, ⟨-3, -1⟩])]

-- Every template and AT set, TPGDON off and on, with and without skip, three bitmaps each.
#guard atSets.all fun (t, e, ats) => (List.range 3).all fun seed =>
  let b := randomBitmap (9 + seed * 4) (7 + seed) (60 + 50 * seed) (seed * 7919 + t)
  let sk := randomBitmap (9 + seed * 4) (7 + seed) 70 (seed + 101)
  rt t e false ats none b && rt t e true ats none b &&
    rt t e false ats (some sk) b && rt t e true ats (some sk) b

-- Degenerate sizes: empty, one pixel, one row, one column; all-black and all-white.
#guard [(0, 0), (1, 1), (17, 1), (1, 9), (0, 4), (5, 0)].all fun (w, h) =>
  rt 0 false true (Template.nominalAT .t0) none (randomBitmap w h 128 w) &&
    rt 3 false true (Template.nominalAT .t3) none (randomBitmap w h 128 h)
#guard rt 0 false true (Template.nominalAT .t0) none (Spec.Bitmap.new 20 6 true)
#guard rt 1 false false (Template.nominalAT .t1) none (Spec.Bitmap.new 20 6 true)
#guard rt 2 false true (Template.nominalAT .t2) none (Spec.Bitmap.new 20 6 false)

-- A skip mask larger and smaller than the region (read with `get`, 0 outside).
#guard rt 0 false false (Template.nominalAT .t0) (some (randomBitmap 30 20 128 5))
  (randomBitmap 12 8 128 6)
#guard rt 2 false true (Template.nominalAT .t2) (some (randomBitmap 4 3 200 5))
  (randomBitmap 12 8 128 7)

-- Invalid parameters write nothing.
#guard encode { width := 3, height := 3, gbTemplate := 1, atPixels := [⟨0, 0⟩] }
  (Spec.Bitmap.new 3 3 true) == []

-- The hand-built decision list of `JBIG2Spec/Generic.lean` (4 × 2, template 2) is what the
-- encoder writes.
#guard encode { width := 4, height := 2, gbTemplate := 2, atPixels := [⟨2, -1⟩] }
    (Spec.Bitmap.ofFn 4 2 fun x y =>
      [[true, false, true, true], [false, true, true, false]].getD y []
      |>.getD x false) ==
  [(0, true), (1, false), (2, true), (1, true), (20, false), (44, true), (89, true), (51, false)]

end Checks

end JBIG2.Encode.Generic
