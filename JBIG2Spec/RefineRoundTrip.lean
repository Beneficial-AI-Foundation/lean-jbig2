import JBIG2Encode.Refine
import JBIG2Spec.GenericRoundTrip

/-!
# C8, second half: the refinement region decoder inverts the reference encoder

Plan.md §4 (theorem C8: "the spec refinement decoder inverts the reference refinement
encoder"), §5.3 (reference encoders); T.88 6.3.5.6 (generic refinement region decoding:
templates, AT pixels, GRREFERENCEDX/DY, TPGRON) and Annex E (MQ coder).

The design is that of `JBIG2Spec/GenericRoundTrip.lean` (C6), whose invariant and lemmas are
reused (`AgreeBefore`, `Reached`, `agreeBefore_set`, `agreeBefore_nextRow`,
`decodeMany_split`): the byte-level round trip is C1 (`JBIG2.Spec.MQRoundTrip.roundTripFresh`)
composed with a **decision-level** lemma that does not look inside the MQ coder.

1. **Decision level** (`decode_encode`). Let `ps = JBIG2.Encode.Refine.encode p b`. If the
   spec MQ decoder, started in any state `s` with any contexts `cxs` (text regions and symbol
   dictionaries continue the refinement contexts across regions) and asked for the contexts
   `ps.map (·.1)` in order, returns exactly the decisions `ps.map (·.2)`, then
   `JBIG2.Spec.Refine.decode p s cxs` returns `b`, with the MQ state and contexts that
   `decodeMany` leaves. Row by row and pixel by pixel with the invariant `AgreeBefore d b x y`:
   the region part of a context reads only causal offsets (`validate_causal`), so the
   decoder's context equals the encoder's, computed on the whole of `b` (`contextOf_congr`;
   the reference part does not depend on the region at all); an implicit pixel of a typical
   row takes its window value, which is `b`'s pixel by the encoder's choice of `LTP`
   (`rowTypical_implicit`); the decoder's `LTP` equals the encoder's (SLTP = previous `LTP`
   XOR this row's).
2. **C1** gives that hypothesis for `s = initdec (encodeBytes p b)` and fresh contexts.

Headline: `c8_refine_roundTrip` — `decodeFresh p (encodeBytes p b) = some b` for valid
parameters and a well-formed `b` of size `GRW × GRH`. No other precondition: the encoder
marks a row typical only when its implicit pixels already have their implicit values (module
doc of `JBIG2Encode/Refine.lean`).

The encoder-backed checks of the specification decoder live here (moved from
`JBIG2Spec/Refine.lean`, so that the spec module, which the fast decoder `JBIG2/Refine.lean`
imports, does not depend on `JBIG2Encode`).
-/

namespace JBIG2.Spec.RefineRoundTrip

open JBIG2 (ATPixel)
open JBIG2.Spec.MQ (State Contexts decodeMany)
open JBIG2.Spec.Generic (Causal)
open JBIG2.Spec.Refine
open JBIG2.Spec.GenericRoundTrip (AgreeBefore Reached agreeBefore_set agreeBefore_nextRow
  decodeMany_split)
open JBIG2.Encode.Refine (rowTypical pixelPairs rowPairs encode encodeBytes)

/-! ## Contexts read only the decoded part -/

/-- **Causality.** With causal region offsets, the context of `(x, y)` in a region agreeing
with `b` before `(x, y)` is the context of `(x, y)` in `b` (same reference). -/
theorem contextOf_congr {d b : Bitmap} {x y : Nat} (hA : AgreeBefore d b x y) (r : Bitmap)
    (dx dy : Int) (offs : Offsets) (hc : ∀ o ∈ offs.region, Causal o) :
    contextOf d r dx dy x y offs = contextOf b r dx dy x y offs := by
  unfold contextOf
  rw [GenericRoundTrip.contextOf_congr hA offs.region hc]

/-- The encoder's `LTP` choice: in a row it codes with `LTP = l`, every implicit pixel of `b`
has its implicit value. -/
theorem rowTypical_implicit {r b : Bitmap} {dx dy : Int} {w y : Nat} (l : Bool)
    (hl : l = true → rowTypical r dx dy b w y = true) :
    ∀ x v, x < w → implicitAt r dx dy l x y = some v → b.get x y = v := by
  intro x v hx h
  cases l
  · simp [implicitAt] at h
  · have ht := hl rfl
    unfold rowTypical at ht
    rw [List.all_eq_true] at ht
    have := ht x (List.mem_range.mpr hx)
    rw [h] at this
    simp only [beq_iff_eq] at this
    exact this.symm

/-! ## Pixels and rows -/

/-- **One row of pixels.** If the MQ decoder returns the decisions of `pixelPairs` for their
contexts, and every implicit pixel of the row has its implicit value in `b`, `pixelLoop`
writes `b`'s pixels of row `y` (columns `x … x+n−1`) and leaves the coder where `decodeMany`
does. -/
theorem pixelLoop_rt (offs : Offsets) (hc : ∀ o ∈ offs.region, Causal o) (r : Bitmap)
    (dx dy : Int) (ltp : Bool) (b : Bitmap) (y : Nat)
    (himp : ∀ x v, x < b.width → implicitAt r dx dy ltp x y = some v → b.get x y = v) :
    ∀ (n x : Nat) (d : Bitmap) (s : State) (cxs : Contexts), d.WF → d.width = b.width →
      y < d.height → x + n ≤ d.width → AgreeBefore d b x y →
      (decodeMany s cxs ((pixelPairs offs r dx dy ltp b y n x).map (·.1))).1 =
        (pixelPairs offs r dx dy ltp b y n x).map (·.2) →
      Reached b d (x + n) y (pixelLoop offs r dx dy ltp y n x d s cxs)
        (decodeMany s cxs ((pixelPairs offs r dx dy ltp b y n x).map (·.1))).2
  | 0, x, d, s, cxs, hd, _, _, _, hA, _ =>
    ⟨hd, rfl, rfl, show AgreeBefore d b (x + 0) y by simpa using hA, rfl⟩
  | n + 1, x, d, s, cxs, hd, hw, hy, hn, hA, hdec => by
    have hx : x < d.width := by omega
    have e : x + (n + 1) = x + 1 + n := by omega
    rw [e]
    cases hi : implicitAt r dx dy ltp x y with
    | some v =>
      simp only [pixelLoop, pixelPairs, hi] at hdec ⊢
      have hv : b.get x y = v := himp x v (by omega) hi
      have hA' := agreeBefore_set hd hA hx hy
      rw [hv] at hA'
      have := pixelLoop_rt offs hc r dx dy ltp b y himp n (x + 1) (d.set x y v) s cxs
        (Bitmap.wf_set hd _ _ _) (by simp [hw]) (by simp [hy]) (by simp; omega) hA' hdec
      obtain ⟨h1, h2, h3, h4, h5⟩ := this
      exact ⟨h1, by simp [h2], by simp [h3], h4, h5⟩
    | none =>
      simp only [pixelLoop, pixelPairs, hi, List.map_cons, decodeMany] at hdec ⊢
      rw [contextOf_congr hA r dx dy offs hc]
      generalize MQ.decode s cxs (contextOf b r dx dy x y offs) = q at hdec ⊢
      obtain ⟨dd, s1, c1⟩ := q
      simp only [List.cons.injEq] at hdec
      obtain ⟨rfl, hdec⟩ := hdec
      have := pixelLoop_rt offs hc r dx dy ltp b y himp n (x + 1) (d.set x y (b.get x y)) s1 c1
        (Bitmap.wf_set hd _ _ _) (by simp [hw]) (by simp [hy]) (by simp; omega)
        (agreeBefore_set hd hA hx hy) hdec
      obtain ⟨h1, h2, h3, h4, h5⟩ := this
      exact ⟨h1, by simp [h2], by simp [h3], h4, h5⟩

/-- **The rows.** If the MQ decoder returns the decisions of `rowPairs` for their contexts,
`rowLoop` writes `b`'s rows `y … y+n−1` and leaves the coder where `decodeMany` does. The
encoder's `LTP` equals the decoder's; without TPGRON it stays 0. -/
theorem rowLoop_rt (t : Template) (offs : Offsets) (hc : ∀ o ∈ offs.region, Causal o)
    (r : Bitmap) (dx dy : Int) (tpgron : Bool) (w : Nat) (b : Bitmap) (hbw : b.width = w) :
    ∀ (n y : Nat) (ltp : Bool) (d : Bitmap) (s : State) (cxs : Contexts),
      (tpgron = false → ltp = false) → d.WF → d.width = w → d.height = b.height →
      y + n ≤ b.height → AgreeBefore d b 0 y →
      (decodeMany s cxs ((rowPairs t offs r dx dy tpgron w b n y ltp).map (·.1))).1 =
        (rowPairs t offs r dx dy tpgron w b n y ltp).map (·.2) →
      Reached b d 0 (y + n) (rowLoop t offs r dx dy tpgron w n y ltp d s cxs)
        (decodeMany s cxs ((rowPairs t offs r dx dy tpgron w b n y ltp).map (·.1))).2
  | 0, y, _, d, s, cxs, _, hd, _, _, _, hA, _ =>
    ⟨hd, rfl, rfl, show AgreeBefore d b 0 (y + 0) by simpa using hA, rfl⟩
  | n + 1, y, ltp, d, s, cxs, hltp, hd, hw, hh, hn, hA, hdec => by
    have hy : y < d.height := by omega
    have e : y + (n + 1) = y + 1 + n := by omega
    rw [e]
    -- The row body, once `LTP` for this row (`l`) is known and the coder is at `(s1, c1)`.
    have body : ∀ (l : Bool) (s1 : State) (c1 : Contexts), (tpgron = false → l = false) →
        (l = true → rowTypical r dx dy b w y = true) →
        (decodeMany s1 c1 ((pixelPairs offs r dx dy l b y w 0 ++
            rowPairs t offs r dx dy tpgron w b n (y + 1) l).map (·.1))).1 =
          (pixelPairs offs r dx dy l b y w 0 ++
            rowPairs t offs r dx dy tpgron w b n (y + 1) l).map (·.2) →
        Reached b d 0 (y + 1 + n)
          (match pixelLoop offs r dx dy l y w 0 d s1 c1 with
            | (b, s, cxs) => rowLoop t offs r dx dy tpgron w n (y + 1) l b s cxs)
          (decodeMany s1 c1 ((pixelPairs offs r dx dy l b y w 0 ++
            rowPairs t offs r dx dy tpgron w b n (y + 1) l).map (·.1))).2 := by
      intro l s1 c1 hl ht hd1
      obtain ⟨p1, p2, p3⟩ := decodeMany_split s1 c1 _ _ hd1
      obtain ⟨r1, r2, r3, r4, r5⟩ := pixelLoop_rt offs hc r dx dy l b y
        (fun x v hx hi => rowTypical_implicit l ht x v (by omega) hi) w 0 d s1 c1 hd (by omega)
        hy (by omega) (fun x' y' h => hA x' y' (by omega)) p1
      generalize pixelLoop offs r dx dy l y w 0 d s1 c1 = q at r1 r2 r3 r4 r5
      obtain ⟨d', s', c'⟩ := q
      simp only at r1 r2 r3 r4 r5 ⊢
      have hs' : s' = (decodeMany s1 c1
          ((pixelPairs offs r dx dy l b y w 0).map (·.1))).2.1 := by rw [← r5]
      have hc' : c' = (decodeMany s1 c1
          ((pixelPairs offs r dx dy l b y w 0).map (·.1))).2.2 := by rw [← r5]
      rw [← hs', ← hc'] at p2 p3
      rw [p3]
      obtain ⟨q1, q2, q3, q4, q5⟩ := rowLoop_rt t offs hc r dx dy tpgron w b hbw n (y + 1)
        l d' _ _ hl r1 (by omega) (by omega) (by omega)
        (agreeBefore_nextRow (by simpa using r4) (by omega) hbw) p2
      exact ⟨q1, by omega, by omega, q4, q5⟩
    cases tpgron
    · have hl : ltp = false := hltp rfl
      subst hl
      simp only [rowLoop, rowPairs, ltpStep, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        at hdec ⊢
      exact body false s cxs (fun _ => rfl) (by simp) hdec
    · simp only [rowLoop, rowPairs, ltpStep, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, decodeMany] at hdec ⊢
      generalize MQ.decode s cxs t.sltpContext = q at hdec ⊢
      obtain ⟨sl, s1, c1⟩ := q
      simp only [List.cons.injEq] at hdec
      obtain ⟨rfl, hdec⟩ := hdec
      have hx : Bool.xor ltp (Bool.xor ltp (rowTypical r dx dy b w y)) =
          rowTypical r dx dy b w y := by
        cases ltp <;> cases rowTypical r dx dy b w y <;> rfl
      simp only [hx]
      exact body (rowTypical r dx dy b w y) s1 c1 (by simp) id hdec

/-! ## The round trip -/

/-- **Decision level.** For valid parameters and a well-formed `b` of size `GRW × GRH`: if
the spec MQ decoder, from state `s` and contexts `cxs`, returns the decisions the reference
encoder wrote (`encode p b`) for their contexts, then the spec refinement decoder returns `b`,
leaving the coder where `decodeMany` does. -/
theorem decode_encode {p : Params} (hv : (validate p).isSome) {b : Bitmap} (hb : b.WF)
    (hw : b.width = p.width) (hh : b.height = p.height) (s : State) (cxs : Contexts)
    (hdec : (decodeMany s cxs ((encode p b).map (·.1))).1 = (encode p b).map (·.2)) :
    decode p s cxs = some (b, (decodeMany s cxs ((encode p b).map (·.1))).2) := by
  obtain ⟨⟨t, offs⟩, hto⟩ := Option.isSome_iff_exists.mp hv
  have hc := validate_causal hto
  unfold encode at hdec ⊢
  unfold decode
  rw [hto] at hdec ⊢
  simp only at hdec ⊢
  have hd0 := Bitmap.wf_new p.width p.height false
  obtain ⟨r1, r2, r3, r4, r5⟩ := rowLoop_rt t offs hc p.reference p.refDX p.refDY p.tpgron
    p.width b hw p.height 0 false (Bitmap.new p.width p.height false) s cxs (fun _ => rfl) hd0
    rfl (by simp [Bitmap.new, hh]) (by omega) (fun x' y' h => by omega) hdec
  generalize rowLoop t offs p.reference p.refDX p.refDY p.tpgron p.width p.height 0 false
    (Bitmap.new p.width p.height false) s cxs = q at r1 r2 r3 r4 r5 ⊢
  obtain ⟨d, st⟩ := q
  simp only at r1 r2 r3 r4 r5 ⊢
  subst r5
  have hdims : d.width = b.width ∧ d.height = b.height := by
    simp only [Bitmap.new] at r2 r3; omega
  have : d = b := Bitmap.ext r1 hb hdims.1 hdims.2 fun x y hx hy => r4 x y (by omega)
  subst this
  rfl

/-- **C8, second half (refinement regions invert the reference encoder).** For parameters
that pass `validate` (GRTEMPLATE 0 or 1, a causal region AT pixel and the right AT count, any
reference bitmap and GRREFERENCEDX/DY, TPGRON on or off) and a well-formed bitmap `b` of size
`GRW × GRH`, decoding with the specification (`JBIG2.Spec.Refine.decodeFresh`: `INITDEC`,
`2^bits` fresh contexts) the bytes the reference encoder writes
(`JBIG2.Encode.Refine.encodeBytes`, terminated by T.88's `FLUSH`) returns `b`. Built from the
decision-level `decode_encode` and C1 (`roundTripFresh`). -/
theorem c8_refine_roundTrip {p : Params} (hv : (validate p).isSome) {b : Bitmap} (hb : b.WF)
    (hw : b.width = p.width) (hh : b.height = p.height) :
    decodeFresh p (encodeBytes p b) = some b := by
  have c1 := MQRoundTrip.roundTripFresh (contextCount p) (encode p b)
  unfold MQ.decodeFresh at c1
  unfold decodeFresh encodeBytes
  rw [decode_encode hv hb hw hh _ _ c1]
  rfl

/-! ## Checks

Encoder-backed checks of the specification decoder, moved here from `JBIG2Spec/Refine.lean`
(see the module doc); the round trips now go through the reference encoder, and its private
check encoder `pairsFor` is kept as an independent cross-check of `encode`. -/

section Checks

/-- A test region with an irregular pattern (as in `JBIG2Spec/Refine.lean`). -/
private def testRegion : Bitmap :=
  Bitmap.ofFn 11 6 fun x y => (x * 7 + y * 13 + x * y * 3) % 5 < 2

/-! Decoding hand-built MQ streams.

Template 1, 2 × 2 region, reference all 1 (2 × 2), DX = DY = 0, target

    row 0: 1 0
    row 1: 1 1

Contexts by hand (bit order of the table, F = reference around (x, y)): (0,0): F(1,1),
F(0,1), F(1,0), F(0,0) = 1 → 16 + 32 + 64 + 128 = 240. (1,0): R(−1,0) = 1 → 1; F(0,1) → 32,
F(0,0) → 128, F(−1,0) → 256: 417. (0,1): R(0,−1) → 4; F(1,0) → 64, F(0,0) → 128,
F(0,−1) → 512: 708. (1,1): R(−1,0) → 1, R(−1,−1) → 8; F(0,0) → 128, F(−1,0) → 256,
F(0,−1) → 512: 905.

TPGRON, template 1, 3 × 1 region, reference 4 × 3 with column 3 black, DY = −1 (region row 0
↔ reference row 1): SLTP = 1 (context 0x80) makes row 0 typical; x = 0, 1 have a uniform 0
window (implicit 0), x = 2 does not (column 3) and is decoded in context F(1,1) → 16, F(1,0)
→ 64: 80, value 1. -/

private def rowsOf (w : Nat) (rows : List (List Bool)) : Bitmap :=
  Bitmap.ofFn w rows.length fun x y => (rows.getD y []).getD x false

private def handT1 : Params :=
  { width := 2, height := 2, grTemplate := 1, reference := Bitmap.new 2 2 true, atPixels := [] }

#guard decodeFresh handT1
  (JBIG2.Encode.MQ.encodeFresh 1024 [(240, true), (417, false), (708, true), (905, true)]) ==
  some (rowsOf 2 [[true, false], [true, true]])

private def tpRef : Bitmap :=
  rowsOf 4 [[false, false, false, true], [false, false, false, true], [false, false, false, true]]

private def handTp : Params :=
  { width := 3, height := 1, grTemplate := 1, reference := tpRef, refDY := -1, tpgron := true,
    atPixels := [] }

#guard decodeFresh handTp
  (JBIG2.Encode.MQ.encodeFresh 1024 [(0x80, true), (80, true)]) ==
  some (rowsOf 3 [[false, false, true]])

/-- Decision pairs that make the spec decode `b` (the spec module's former private check
encoder, written independently of `JBIG2.Encode.Refine.encode`; kept as a cross-check):
with TPGRON, a row is coded typical exactly when every implicit pixel already has its
implicit value; SLTP = previous LTP xor this row's; implicit pixels emit nothing. -/
private def pairsFor (t : Template) (offs : Offsets) (p : Params) (b : Bitmap) :
    List (Nat × Bool) :=
  let r := p.reference
  let rowTypical (y : Nat) : Bool :=
    p.tpgron && (List.range b.width).all fun x =>
      match implicitAt r p.refDX p.refDY true x y with
      | some v => v == b.get x y
      | none => true
  let rec go : List Nat → Bool → List (Nat × Bool)
    | [], _ => []
    | y :: ys, ltp =>
      let l := rowTypical y
      let sltp := if p.tpgron then [(t.sltpContext, Bool.xor ltp l)] else []
      let px := (List.range b.width).flatMap fun x =>
        match implicitAt r p.refDX p.refDY l x y with
        | some _ => []
        | none => [(contextOf b r p.refDX p.refDY x y offs, b.get x y)]
      sltp ++ px ++ go ys l
  go (List.range b.height) false

/-- Encode `b` with the reference encoder and decode it back; the encoder's pairs are those of
`pairsFor`. -/
private def roundTrips (p : Params) (b : Bitmap) : Bool :=
  match validate p with
  | none => false
  | some (t, offs) =>
    decodeFresh p (encodeBytes p b) == some b && encode p b == pairsFor t offs p b

/-- `b` refined from a reference = `b` with a few pixels flipped and shifted by (sx, sy). -/
private def perturbed (b : Bitmap) (sx sy : Int) : Bitmap :=
  Bitmap.ofFn (b.width + 2) (b.height + 1) fun x y =>
    Bool.xor (b.getI ((x : Int) - sx) ((y : Int) - sy)) ((x * 3 + y * 5) % 11 == 0)

/-- A region with large uniform areas (so that typical prediction has implicit pixels). -/
private def blocky : Bitmap :=
  Bitmap.ofFn 14 9 fun x y => (x / 4 + y / 3) % 2 == 0 || (x == 6 && y == 4)

private def rp (t : Nat) (ats : List ATPixel) (ref : Bitmap) (dx dy : Int) (tp : Bool)
    (b : Bitmap) : Params :=
  { width := b.width, height := b.height, grTemplate := t, reference := ref, refDX := dx,
    refDY := dy, tpgron := tp, atPixels := ats }

#guard roundTrips (rp 0 (Template.nominalAT .t0) (perturbed testRegion 1 0) 1 0 false testRegion)
  testRegion
#guard roundTrips (rp 0 [⟨-3, -2⟩, ⟨2, 3⟩] (perturbed testRegion (-1) 1) (-1) 1 false testRegion)
  testRegion
#guard roundTrips (rp 1 [] (perturbed testRegion 0 0) 0 0 false testRegion) testRegion
#guard roundTrips (rp 0 (Template.nominalAT .t0) (perturbed blocky 0 0) 0 0 true blocky) blocky
#guard roundTrips (rp 0 [⟨-2, 0⟩, ⟨1, -2⟩] (perturbed blocky 2 1) 2 1 true blocky) blocky
#guard roundTrips (rp 1 [] (perturbed blocky 0 0) 0 0 true blocky) blocky
#guard roundTrips (rp 1 [] blocky 0 0 true blocky) blocky

/-- Typical prediction really skips pixels in these checks (the TPGRON streams are shorter
than the decision count of the plain ones). -/
private def tpSkips (t : Nat) (ats : List ATPixel) : Bool :=
  let p := rp t ats blocky 0 0 true blocky
  match validate p with
  | none => false
  | some (tt, offs) =>
    (pairsFor tt offs p blocky).length < blocky.width * blocky.height

#guard tpSkips 0 (Template.nominalAT .t0) && tpSkips 1 []

end Checks

end JBIG2.Spec.RefineRoundTrip
