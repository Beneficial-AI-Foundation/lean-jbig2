import JBIG2Encode.Generic
import JBIG2Spec.MQRoundTrip
import JBIG2Spec.IntCodeRoundTrip

/-!
# C6, second half: the generic region decoder inverts the reference encoder

Plan.md §4 (theorem C6: "… decoding inverts the reference encoder"), §5.3 (reference
encoders); T.88 6.2.5.7 (generic region decoding with MMR = 0: templates, AT pixels, TPGDON,
USESKIP) and Annex E (MQ coder).

The design follows `JBIG2Spec/IntCodeRoundTrip.lean` (C3): the byte-level round trip is C1
(`JBIG2.Spec.MQRoundTrip.roundTripFresh`) composed with a **decision-level** lemma that does
not look inside the MQ coder.

1. **Decision level** (`decode_encode`). Let `ps = JBIG2.Encode.Generic.encode p b` be the
   `(context, decision)` pairs of the reference encoder. If the spec MQ decoder, started in
   any state `s` with any contexts `cxs` and asked for the contexts `ps.map (·.1)` in order,
   returns exactly the decisions `ps.map (·.2)`, then `JBIG2.Spec.Generic.decode p s cxs`
   returns `b`, with the MQ state and contexts that `decodeMany` leaves. The proof follows
   the decoder row by row and pixel by pixel with the invariant `AgreeBefore d b x y`: the
   bitmap decoded so far equals `b` at every pixel before `(x, y)` in raster order. Since
   every template offset is causal (`validate_causal`), the decoder's context equals the
   context the encoder computed on the whole of `b` (`contextOf_congr`); a typical row is
   copied from the row above, which already agrees; skipped pixels are 0 on both sides.
2. **C1** gives that hypothesis for `s = initdec (encodeBytes p b)` and fresh contexts.

Headline: `c6_generic_roundTrip` — `decodeFresh p (encodeBytes p b) = some b` for valid
parameters, a well-formed `b` of size `GBW × GBH` whose skipped pixels are 0.

The precondition on skipped pixels (`SkipZero`) is necessary: the decoder writes 0 at a
skipped pixel of a non-typical row whatever `b` holds there. It is stated for every pixel of
the region (also in typical rows, where it is not needed) for simplicity.
-/

namespace JBIG2.Spec.GenericRoundTrip

open JBIG2.Spec.MQ (State Contexts decodeMany)
open JBIG2.Spec.Generic
open JBIG2.Encode.Generic (typical pixelPairs rowPairs encode encodeBytes)

/-! ## The invariant -/

/-- `d` equals `b` at every pixel before `(x, y)` in raster order (any column of a row above
`y`, columns `< x` of row `y`). -/
def AgreeBefore (d b : Bitmap) (x y : Nat) : Prop :=
  ∀ x' y', (y' < y ∨ (y' = y ∧ x' < x)) → d.get x' y' = b.get x' y'

/-- Every pixel of the region that SKIP marks is 0 in `b` (the round trip's precondition when
USESKIP = 1; vacuous without a skip mask). -/
def SkipZero (p : Params) (b : Bitmap) : Prop :=
  ∀ x y, x < p.width → y < p.height → skipAt p.skip x y = true → b.get x y = false

/-- The outcome of a decoder loop started on bitmap `d`: the result `r` is a well-formed
bitmap of `d`'s size agreeing with `b` before `(x, y)`, and its coder state is `st`. -/
def Reached (b d : Bitmap) (x y : Nat) (r : Bitmap × State × Contexts)
    (st : State × Contexts) : Prop :=
  r.1.WF ∧ r.1.width = d.width ∧ r.1.height = d.height ∧ AgreeBefore r.1 b x y ∧ r.2 = st

/-! ## Contexts read only the decoded part -/

/-- A causal offset reads the same pixel in two bitmaps that agree before `(x, y)`. -/
theorem pixelAt_congr {d b : Bitmap} {x y : Nat} (hA : AgreeBefore d b x y) {o : Int × Int}
    (ho : Causal o) : pixelAt d x y o = pixelAt b x y o := by
  obtain ⟨ox, oy⟩ := o
  unfold Causal at ho
  simp only at ho
  unfold pixelAt
  simp only
  rw [Bitmap.getI_eq, Bitmap.getI_eq]
  split
  · apply hA
    omega
  · rfl

/-- **Causality.** With causal offsets, the context of `(x, y)` in a bitmap agreeing with
`b` before `(x, y)` is the context of `(x, y)` in `b`. -/
theorem contextOf_congr {d b : Bitmap} {x y : Nat} (hA : AgreeBefore d b x y) :
    ∀ (offs : List (Int × Int)), (∀ o ∈ offs, Causal o) →
      contextOf d x y offs = contextOf b x y offs
  | [], _ => rfl
  | o :: os, hc => by
    simp only [contextOf]
    rw [pixelAt_congr hA (hc o (List.mem_cons_self ..)),
      contextOf_congr hA os (fun o' h => hc o' (List.mem_cons_of_mem _ h))]

/-- Writing `b`'s value at `(x, y)` extends the agreement by one pixel. -/
theorem agreeBefore_set {d b : Bitmap} {x y : Nat} (hd : d.WF) (hA : AgreeBefore d b x y)
    (hx : x < d.width) (hy : y < d.height) :
    AgreeBefore (d.set x y (b.get x y)) b (x + 1) y := by
  intro x' y' h
  rw [Bitmap.get_set hd]
  by_cases e : x' = x ∧ y' = y
  · obtain ⟨rfl, rfl⟩ := e
    rw [ite_eq_left ⟨rfl, rfl, hx, hy⟩]
  · rw [ite_eq_right (fun h' => e ⟨h'.1, h'.2.1⟩)]
    apply hA
    omega

/-- Agreement over a whole row of width `w` is agreement before the next row. -/
theorem agreeBefore_nextRow {d b : Bitmap} {w y : Nat} (hA : AgreeBefore d b w y)
    (hdw : d.width = w) (hbw : b.width = w) : AgreeBefore d b 0 (y + 1) := by
  intro x' y' h
  by_cases hx : x' < w
  · apply hA; omega
  · rw [Bitmap.get_eq_false (by omega), Bitmap.get_eq_false (by omega)]

/-! ## Pixels, typical rows, rows -/

/-- **One row of pixels.** If the MQ decoder returns the decisions of `pixelPairs` for their
contexts, `pixelLoop` writes `b`'s pixels of row `y` (columns `x … x+n−1`) and leaves the coder
where `decodeMany` does. -/
theorem pixelLoop_rt (offs : List (Int × Int)) (hc : ∀ o ∈ offs, Causal o)
    (skip : Option Bitmap) (b : Bitmap) (y : Nat)
    (hskip : ∀ x, x < b.width → skipAt skip x y = true → b.get x y = false) :
    ∀ (n x : Nat) (d : Bitmap) (s : State) (cxs : Contexts), d.WF → d.width = b.width →
      y < d.height → x + n ≤ d.width → AgreeBefore d b x y →
      (decodeMany s cxs ((pixelPairs offs skip b y n x).map (·.1))).1 =
        (pixelPairs offs skip b y n x).map (·.2) →
      Reached b d (x + n) y (pixelLoop offs skip y n x d s cxs)
        (decodeMany s cxs ((pixelPairs offs skip b y n x).map (·.1))).2
  | 0, x, d, s, cxs, hd, _, _, _, hA, _ =>
    ⟨hd, rfl, rfl, show AgreeBefore d b (x + 0) y by simpa using hA, rfl⟩
  | n + 1, x, d, s, cxs, hd, hw, hy, hn, hA, hdec => by
    have hx : x < d.width := by omega
    have e : x + (n + 1) = x + 1 + n := by omega
    rw [e]
    by_cases hs : skipAt skip x y = true
    · simp only [pixelLoop, pixelPairs, hs, ↓reduceIte] at hdec ⊢
      have hv : b.get x y = false := hskip x (by omega) hs
      have hA' := agreeBefore_set hd hA hx hy
      rw [hv] at hA'
      have := pixelLoop_rt offs hc skip b y hskip n (x + 1) (d.set x y false) s cxs
        (Bitmap.wf_set hd _ _ _) (by simp [hw]) (by simp [hy]) (by simp; omega) hA' hdec
      obtain ⟨h1, h2, h3, h4, h5⟩ := this
      exact ⟨h1, by simp [h2], by simp [h3], h4, h5⟩
    · simp only [pixelLoop, pixelPairs, hs, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        decodeMany] at hdec ⊢
      rw [contextOf_congr hA offs hc]
      generalize MQ.decode s cxs (contextOf b x y offs) = q at hdec ⊢
      obtain ⟨dd, s1, c1⟩ := q
      simp only [List.cons.injEq] at hdec
      obtain ⟨rfl, hdec⟩ := hdec
      have := pixelLoop_rt offs hc skip b y hskip n (x + 1) (d.set x y (b.get x y)) s1 c1
        (Bitmap.wf_set hd _ _ _) (by simp [hw]) (by simp [hy]) (by simp; omega)
        (agreeBefore_set hd hA hx hy) hdec
      obtain ⟨h1, h2, h3, h4, h5⟩ := this
      exact ⟨h1, by simp [h2], by simp [h3], h4, h5⟩

/-- A typical row: every pixel equals the one above (row −1 reads 0). -/
theorem typical_get {b : Bitmap} {w y : Nat} (h : typical b w y = true) :
    ∀ x, x < w → b.get x y = b.getI x ((y : Int) - 1) := by
  intro x hx
  unfold typical at h
  rw [List.all_eq_true] at h
  have := h x (List.mem_range.mpr hx)
  simpa using this

/-- **A typical row.** Copying the row above writes `b`'s row `y` when that row of `b` is
typical (columns `x … x+n−1`). -/
theorem copyLoop_rt (b : Bitmap) (y : Nat)
    (htyp : ∀ x, x < b.width → b.get x y = b.getI x ((y : Int) - 1)) :
    ∀ (n x : Nat) (d : Bitmap), d.WF → d.width = b.width → y < d.height → x + n ≤ d.width →
      AgreeBefore d b x y →
      (copyLoop y n x d).WF ∧ (copyLoop y n x d).width = d.width ∧
        (copyLoop y n x d).height = d.height ∧ AgreeBefore (copyLoop y n x d) b (x + n) y
  | 0, x, d, hd, _, _, _, hA => ⟨hd, rfl, rfl, show AgreeBefore d b (x + 0) y by simpa using hA⟩
  | n + 1, x, d, hd, hw, hy, hn, hA => by
    have hx : x < d.width := by omega
    have e : x + (n + 1) = x + 1 + n := by omega
    rw [e]
    simp only [copyLoop]
    have hv : d.getI x ((y : Int) - 1) = b.get x y := by
      rw [htyp x (by omega), Bitmap.getI_eq, Bitmap.getI_eq]
      split
      · apply hA; omega
      · rfl
    rw [hv]
    have := copyLoop_rt b y htyp n (x + 1) (d.set x y (b.get x y)) (Bitmap.wf_set hd _ _ _)
      (by simp [hw]) (by simp [hy]) (by simp; omega) (agreeBefore_set hd hA hx hy)
    obtain ⟨h1, h2, h3, h4⟩ := this
    exact ⟨h1, by simp [h2], by simp [h3], h4⟩

/-- The decisions of a concatenation: when the decoder returns the decisions of `l₁ ++ l₂`,
it returns those of `l₁`, then, from where it stopped, those of `l₂`. -/
theorem decodeMany_split (s : State) (cxs : Contexts) (l₁ l₂ : List (Nat × Bool))
    (h : (decodeMany s cxs ((l₁ ++ l₂).map (·.1))).1 = (l₁ ++ l₂).map (·.2)) :
    (decodeMany s cxs (l₁.map (·.1))).1 = l₁.map (·.2) ∧
      (decodeMany (decodeMany s cxs (l₁.map (·.1))).2.1 (decodeMany s cxs (l₁.map (·.1))).2.2
        (l₂.map (·.1))).1 = l₂.map (·.2) ∧
      (decodeMany s cxs ((l₁ ++ l₂).map (·.1))).2 =
        (decodeMany (decodeMany s cxs (l₁.map (·.1))).2.1 (decodeMany s cxs (l₁.map (·.1))).2.2
          (l₂.map (·.1))).2 := by
  rw [List.map_append, IntCode.decodeMany_append] at h ⊢
  rw [List.map_append] at h
  dsimp only at h ⊢
  have hlen : (decodeMany s cxs (l₁.map (·.1))).1.length = (l₁.map (·.2)).length := by
    rw [IntCodeRoundTrip.decodeMany_length, List.length_map, List.length_map]
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact ⟨h1, h2, rfl⟩

/-- **The rows.** If the MQ decoder returns the decisions of `rowPairs` for their contexts,
`rowLoop` writes `b`'s rows `y … y+n−1` and leaves the coder where `decodeMany` does. The
encoder's `LTP` equals the decoder's; without TPGDON it stays 0. -/
theorem rowLoop_rt (t : Template) (offs : List (Int × Int)) (hc : ∀ o ∈ offs, Causal o)
    (tpgdon : Bool) (skip : Option Bitmap) (w : Nat) (b : Bitmap) (hbw : b.width = w)
    (hskip : ∀ x y, x < w → y < b.height → skipAt skip x y = true → b.get x y = false) :
    ∀ (n y : Nat) (ltp : Bool) (d : Bitmap) (s : State) (cxs : Contexts),
      (tpgdon = false → ltp = false) → d.WF → d.width = w → d.height = b.height →
      y + n ≤ b.height → AgreeBefore d b 0 y →
      (decodeMany s cxs ((rowPairs t offs tpgdon skip w b n y ltp).map (·.1))).1 =
        (rowPairs t offs tpgdon skip w b n y ltp).map (·.2) →
      Reached b d 0 (y + n) (rowLoop t offs tpgdon skip w n y ltp d s cxs)
        (decodeMany s cxs ((rowPairs t offs tpgdon skip w b n y ltp).map (·.1))).2
  | 0, y, _, d, s, cxs, _, hd, _, _, _, hA, _ =>
    ⟨hd, rfl, rfl, show AgreeBefore d b 0 (y + 0) by simpa using hA, rfl⟩
  | n + 1, y, ltp, d, s, cxs, hltp, hd, hw, hh, hn, hA, hdec => by
    have hy : y < d.height := by omega
    have e : y + (n + 1) = y + 1 + n := by omega
    rw [e]
    -- The row body, once `LTP` for this row (`l`) is known and the coder is at `(s1, c1)`.
    have body : ∀ (l : Bool) (s1 : State) (c1 : Contexts), (tpgdon = false → l = false) →
        (l = true → typical b w y = true) →
        (decodeMany s1 c1
          (((if l then [] else pixelPairs offs skip b y w 0) ++
            rowPairs t offs tpgdon skip w b n (y + 1) l).map (·.1))).1 =
          ((if l then [] else pixelPairs offs skip b y w 0) ++
            rowPairs t offs tpgdon skip w b n (y + 1) l).map (·.2) →
        Reached b d 0 (y + 1 + n)
          (if l then rowLoop t offs tpgdon skip w n (y + 1) l (copyLoop y w 0 d) s1 c1
           else match pixelLoop offs skip y w 0 d s1 c1 with
             | (b, s, cxs) => rowLoop t offs tpgdon skip w n (y + 1) l b s cxs)
          (decodeMany s1 c1
            (((if l then [] else pixelPairs offs skip b y w 0) ++
              rowPairs t offs tpgdon skip w b n (y + 1) l).map (·.1))).2 := by
      intro l s1 c1 hl ht hd1
      cases l
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd1 ⊢
        obtain ⟨p1, p2, p3⟩ := decodeMany_split s1 c1 _ _ hd1
        obtain ⟨r1, r2, r3, r4, r5⟩ := pixelLoop_rt offs hc skip b y
          (fun x hx hs => hskip x y (by omega) (by omega) hs) w 0 d s1 c1 hd (by omega) hy
          (by omega) (fun x' y' h => hA x' y' (by omega)) p1
        generalize pixelLoop offs skip y w 0 d s1 c1 = r at r1 r2 r3 r4 r5
        obtain ⟨d', s', c'⟩ := r
        simp only at r1 r2 r3 r4 r5 ⊢
        have hs' : s' = (decodeMany s1 c1 ((pixelPairs offs skip b y w 0).map (·.1))).2.1 := by
          rw [← r5]
        have hc' : c' = (decodeMany s1 c1 ((pixelPairs offs skip b y w 0).map (·.1))).2.2 := by
          rw [← r5]
        rw [← hs', ← hc'] at p2 p3
        rw [p3]
        obtain ⟨q1, q2, q3, q4, q5⟩ := rowLoop_rt t offs hc tpgdon skip w b hbw hskip n (y + 1)
          false d' _ _ (fun _ => rfl) r1 (by omega) (by omega) (by omega)
          (agreeBefore_nextRow (by simpa using r4) (by omega) hbw) p2
        exact ⟨q1, by omega, by omega, q4, q5⟩
      · simp only [↓reduceIte, List.nil_append] at hd1 ⊢
        obtain ⟨r1, r2, r3, r4⟩ := copyLoop_rt b y (fun x hx => typical_get (ht rfl) x (by omega))
          w 0 d hd (by omega) hy (by omega) (fun x' y' h => hA x' y' (by omega))
        obtain ⟨q1, q2, q3, q4, q5⟩ := rowLoop_rt t offs hc tpgdon skip w b hbw hskip n (y + 1)
          true _ s1 c1 hl r1 (by omega) (by omega) (by omega)
          (agreeBefore_nextRow (by simpa using r4) (by omega) hbw) hd1
        exact ⟨q1, by omega, by omega, q4, q5⟩
    cases tpgdon
    · have hl : ltp = false := hltp rfl
      subst hl
      simp only [rowLoop, rowPairs, ltpStep, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        at hdec ⊢
      have := body false s cxs (fun _ => rfl) (by simp) (by simpa using hdec)
      simpa using this
    · simp only [rowLoop, rowPairs, ltpStep, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, decodeMany] at hdec ⊢
      generalize MQ.decode s cxs t.sltpContext = q at hdec ⊢
      obtain ⟨sl, s1, c1⟩ := q
      simp only [List.cons.injEq] at hdec
      obtain ⟨rfl, hdec⟩ := hdec
      have hx : Bool.xor ltp (Bool.xor ltp (typical b w y)) = typical b w y := by
        cases ltp <;> cases typical b w y <;> rfl
      simp only [hx]
      exact body (typical b w y) s1 c1 (by simp) id hdec

/-! ## The round trip -/

/-- **Decision level.** For valid parameters and a well-formed `b` of size `GBW × GBH` whose
skipped pixels are 0: if the spec MQ decoder, from state `s` and contexts `cxs`, returns the
decisions the reference encoder wrote (`encode p b`) for their contexts, then the spec
generic decoder returns `b`, leaving the coder where `decodeMany` does. -/
theorem decode_encode {p : Params} (hv : (validate p).isSome) {b : Bitmap} (hb : b.WF)
    (hw : b.width = p.width) (hh : b.height = p.height) (hskip : SkipZero p b)
    (s : State) (cxs : Contexts)
    (hdec : (decodeMany s cxs ((encode p b).map (·.1))).1 = (encode p b).map (·.2)) :
    decode p s cxs = some (b, (decodeMany s cxs ((encode p b).map (·.1))).2) := by
  obtain ⟨⟨t, offs⟩, hto⟩ := Option.isSome_iff_exists.mp hv
  have hc := validate_causal hto
  unfold encode at hdec ⊢
  unfold decode
  rw [hto] at hdec ⊢
  simp only at hdec ⊢
  have hd0 := Bitmap.wf_new p.width p.height false
  obtain ⟨r1, r2, r3, r4, r5⟩ := rowLoop_rt t offs hc p.tpgdon p.skip p.width b hw
    (fun x y hx hy hs => hskip x y hx (by omega) hs) p.height 0 false
    (Bitmap.new p.width p.height false) s cxs (fun _ => rfl) hd0 rfl (by simp [Bitmap.new, hh])
    (by omega) (fun x' y' h => by omega) hdec
  generalize rowLoop t offs p.tpgdon p.skip p.width p.height 0 false
    (Bitmap.new p.width p.height false) s cxs = r at r1 r2 r3 r4 r5 ⊢
  obtain ⟨d, st⟩ := r
  simp only at r1 r2 r3 r4 r5 ⊢
  subst r5
  have hdims : d.width = b.width ∧ d.height = b.height := by
    simp only [Bitmap.new] at r2 r3; omega
  have : d = b := Bitmap.ext r1 hb hdims.1 hdims.2 fun x y hx hy => r4 x y (by omega)
  subst this
  rfl

/-- **C6, second half (generic regions invert the reference encoder).** For parameters that
pass `validate` (a template 0–3 or the extended template, admissible AT pixels of the right
count, TPGDON on or off, with or without a skip mask) and a well-formed bitmap `b` of size
`GBW × GBH` whose pixels marked by SKIP are 0, decoding with the specification
(`JBIG2.Spec.Generic.decodeFresh`: `INITDEC`, `2^bits` fresh contexts) the bytes the reference
encoder writes (`JBIG2.Encode.Generic.encodeBytes`, terminated by T.88's `FLUSH`) returns
`b`. Built from the decision-level `decode_encode` and C1 (`roundTripFresh`). -/
theorem c6_generic_roundTrip {p : Params} (hv : (validate p).isSome) {b : Bitmap} (hb : b.WF)
    (hw : b.width = p.width) (hh : b.height = p.height) (hskip : SkipZero p b) :
    decodeFresh p (encodeBytes p b) = some b := by
  have c1 := MQRoundTrip.roundTripFresh (contextCount p) (encode p b)
  unfold MQ.decodeFresh at c1
  unfold decodeFresh encodeBytes
  rw [decode_encode hv hb hw hh hskip _ _ c1]
  rfl

/-- Without a skip mask the precondition on skipped pixels is vacuous. -/
theorem skipZero_none {p : Params} (h : p.skip = none) (b : Bitmap) : SkipZero p b := by
  intro x y _ _ hs
  simp [skipAt, h] at hs

/-! ## Checks

Encoder-backed checks of the specification decoder, moved here from `JBIG2Spec/Generic.lean`
so that the decoder library `JBIG2` does not depend on `JBIG2Encode` (ledger Decisions). -/

section Checks

/-- A test bitmap with an irregular pattern (as in `JBIG2Spec/Generic.lean`). -/
private def testBitmap : Bitmap :=
  Bitmap.ofFn 13 5 fun x y => (x * 7 + y * 13 + x * y * 3) % 5 < 2

/-! Decoding hand-built MQ streams. The 4 × 2 region, GBTEMPLATE = 2, nominal A1 = (2, −1):

    row 0: 1 0 1 1
    row 1: 0 1 1 0

Contexts by hand (bit order of the table): row 0 — x0: 0; x1: (−1,0) = 1 → 1; x2: (−2,0) = 1
→ 2; x3: (−1,0) = 1 → 1. Row 1 — x0: A1 (2,0) = 1 → 4, (0,−1) = 1 → 16: 20; x1: A1 (3,0)
→ 4, (1,−1) = (2,0) → 8, (−1,−1) = (0,0) → 32: 44; x2: (−1,0) → 1, (1,−1) = (3,0) → 8,
(0,−1) = (2,0) → 16, (−2,−1) = (0,0) → 64: 89; x3: (−1,0) → 1, (−2,0) → 2, (0,−1) = (3,0)
→ 16, (−1,−1) = (2,0) → 32: 51. -/

private def rowsOf (w : Nat) (rows : List (List Bool)) : Bitmap :=
  Bitmap.ofFn w rows.length fun x y => (rows.getD y []).getD x false

private def target : Bitmap :=
  rowsOf 4 [[true, false, true, true], [false, true, true, false]]

private def t2Params : Params := { width := 4, height := 2, gbTemplate := 2, atPixels := [⟨2, -1⟩] }

private def handPairs : List (Nat × Bool) :=
  [(0, true), (1, false), (2, true), (1, true), (20, false), (44, true), (89, true), (51, false)]

#guard decodeFresh t2Params (JBIG2.Encode.MQ.encodeFresh 1024 handPairs) == some target

-- Skip: SKIP marks (1, 0) and (3, 1); those pixels consume no decision and read 0.
#guard decodeFresh { t2Params with skip := some (rowsOf 4 [[false, true, false, false],
    [false, false, false, true]]) }
  (JBIG2.Encode.MQ.encodeFresh 1024
    [(0, true), (2, true), (1, true), (20, false), (44, true), (89, true)]) == some target

-- TPGDON, 4 × 3: row 0 typical (SLTP = 1: all 0), row 1 decoded (SLTP = 1 toggles LTP
-- back to 0; rows above are 0, so contexts 0, 1, 2, 1), row 2 typical (SLTP = 1: copy).
#guard decodeFresh { t2Params with height := 3, tpgdon := true }
  (JBIG2.Encode.MQ.encodeFresh 1024
    [(0xE5, true), (0xE5, true), (0, true), (1, false), (2, true), (1, true), (0xE5, true)]) ==
  some (rowsOf 4 [[false, false, false, false], [true, false, true, true],
    [true, false, true, true]])

/-- Decision pairs that make the spec decode `b` (pixels in raster order, contexts from the
spec; no TPGDON, no skip). -/
private def pairsFor (offs : List (Int × Int)) (b : Bitmap) : List (Nat × Bool) :=
  (List.range b.height).flatMap fun y => (List.range b.width).map fun x =>
    (contextOf b x y offs, b.get x y)

/-- Encode `b` with the spec's contexts and decode it back. -/
private def roundTrips (t : Nat) (ext : Bool) (ats : List ATPixel) (b : Bitmap) : Bool :=
  let p : Params :=
    { width := b.width, height := b.height, gbTemplate := t, ext := ext, atPixels := ats }
  match validate p with
  | none => false
  | some (tt, offs) =>
    decodeFresh p (JBIG2.Encode.MQ.encodeFresh tt.contextCount (pairsFor offs b)) == some b

#guard roundTrips 0 false (Template.nominalAT .t0) testBitmap
#guard roundTrips 0 false [⟨-1, -1⟩, ⟨-5, -3⟩, ⟨4, -1⟩, ⟨-7, 0⟩] testBitmap
#guard roundTrips 1 false (Template.nominalAT .t1) testBitmap
#guard roundTrips 2 false [⟨5, -3⟩] testBitmap
#guard roundTrips 3 false (Template.nominalAT .t3) testBitmap
#guard roundTrips 0 true [⟨-5, 0⟩, ⟨0, -3⟩, ⟨-2, -4⟩, ⟨-1, -1⟩, ⟨7, -2⟩, ⟨2, -1⟩, ⟨-3, 0⟩,
  ⟨-4, -1⟩, ⟨2, -3⟩, ⟨3, -2⟩, ⟨-6, -2⟩, ⟨-3, -1⟩] testBitmap

end Checks

end JBIG2.Spec.GenericRoundTrip
