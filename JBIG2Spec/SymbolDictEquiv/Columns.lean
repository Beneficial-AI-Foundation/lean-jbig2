import JBIG2Spec.SymbolDictEquiv

/-!
# C9 collective symbol bitmaps (Plan.md §§4, 5.1, T.88 6.5.5 step 4 d, 6.5.9)

The packed decoder shifts two adjacent bytes to cut symbols starting at arbitrary
bit positions. The specification drops and takes lists of pixels. Cuts must fit
the collective width, which is the sum requested from the back end. The size
guard limits the collective area, allowing widths larger than the page side.
-/

namespace JBIG2.Spec.SymbolDictEquiv.Columns

open JBIG2.Bitmap
open JBIG2.SymbolDict (bitsAt columnBytes columnRows)
open JBIG2.Spec.TextEquiv (ERel)

/-- Each bit of an unaligned byte is the corresponding source pixel. -/
theorem bitAt_bitsAt (b : JBIG2.Bitmap) (y x : Nat) {k : Nat} (hk : k < 8) :
    bitAt (bitsAt b y x) k = b.get (x + k) y := by
  have hs : (x % 8).toUInt16.toNat % 16 = x % 8 := by
    simp only [Nat.toUInt16, UInt16.toNat_ofNat']
    omega
  have he : (8 : UInt16).toNat % 16 = 8 := rfl
  unfold bitsAt
  dsimp only
  rw [bitAt_eq _ hk, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, he,
    Nat.testBit_mod_two_pow, decide_eq_true (show 7 - k < 8 by omega), Bool.true_and,
    Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, UInt16.toNat_shiftLeft, hs,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UInt16.toNat_or, Nat.testBit_or,
    UInt16.toNat_shiftLeft, he, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
  simp only [decide_eq_true (by omega : 7 - k + 8 < 16),
    decide_eq_true (by omega : 7 - k + 8 ≥ x % 8),
    decide_eq_true (by omega : 7 - k + 8 - x % 8 < 16), Bool.true_and]
  by_cases h : x % 8 + k < 8
  · have lo : (b.byteAt y (x / 8 + 1)).toNat < 2 ^ (7 - k + 8 - x % 8) :=
      Nat.lt_of_lt_of_le (show _ < 2 ^ 8 from UInt8.toNat_lt _)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow lo, Bool.or_false,
        decide_eq_true (by omega : 7 - k + 8 - x % 8 ≥ 8), Bool.true_and,
        show 7 - k + 8 - x % 8 - 8 = 7 - (x % 8 + k) by omega,
        ← bitAt_eq _ h, bitAt_byteAt _ _ _ h]
    congr 1
    omega
  · have hl : x % 8 + k - 8 < 8 := by omega
    rw [decide_eq_false (by omega : ¬ 7 - k + 8 - x % 8 ≥ 8), Bool.false_and, Bool.false_or,
        show 7 - k + 8 - x % 8 = 7 - (x % 8 + k - 8) by omega,
        ← bitAt_eq _ hl, bitAt_byteAt _ _ _ hl]
    congr 1
    omega

private theorem bytes_spec (b : JBIG2.Bitmap) (x y : Nat) :
    ∀ (n c : Nat) (out : JBIG2.Bitmap),
    let r := columnBytes b x y c n out
    r.width = out.width ∧ r.height = out.height ∧
      ∀ i j, i < out.width → j < out.height →
        r.get i j = if j = y ∧ c ≤ i / 8 ∧ i / 8 < c + n then b.get (x + i) j
                    else out.get i j
  | 0, c, out => by simp [columnBytes]; intros; omega
  | n + 1, c, out => by
    rw [columnBytes]
    obtain ⟨hw, hh, hg⟩ := bytes_spec b x y n (c + 1)
      (out.setByte y c (bitsAt b y (x + 8 * c)))
    simp only [width_setByte, height_setByte] at hw hh hg
    refine ⟨hw, hh, ?_⟩
    intro i j hi hj
    rw [hg i j hi hj, get_setByte, bitAt_bitsAt _ _ _ (Nat.mod_lt _ (by decide))]
    split
    · rw [ite_eq_left (by omega)]
    · split
      · rw [ite_eq_left (by omega)]
        congr 1 <;> omega
      · rw [ite_eq_right (by omega)]

private theorem rows_spec (b : JBIG2.Bitmap) (x : Nat) :
    ∀ (n y : Nat) (out : JBIG2.Bitmap),
    let r := columnRows b x y n out
    r.width = out.width ∧ r.height = out.height ∧
      ∀ i j, i < out.width → j < out.height →
        r.get i j = if y ≤ j ∧ j < y + n then b.get (x + i) j else out.get i j
  | 0, y, out => by simp [columnRows]; intros; omega
  | n + 1, y, out => by
    rw [columnRows]
    obtain ⟨hw, hh, hg⟩ := rows_spec b x n (y + 1) (columnBytes b x y 0 out.stride out)
    obtain ⟨bw, bh, bg⟩ := bytes_spec b x y out.stride 0 out
    rw [bw] at hw
    rw [bh] at hh
    refine ⟨hw, hh, ?_⟩
    intro i j hi hj
    have hc : i / 8 < out.stride := div8_lt_strideOf hi
    rw [hg i j (bw.symm ▸ hi) (bh.symm ▸ hj), bg i j hi hj]
    split
    · rw [ite_eq_left (by omega)]
    · split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]

/-- A cut wholly within the collective bitmap agrees with dropping and taking
columns, even for zero width or a start in the middle of a byte. -/
theorem columns_toSpec (b : JBIG2.Bitmap) (x w : Nat) (fits : x + w ≤ b.width) :
    (JBIG2.SymbolDict.columns b x w).toSpec = Spec.SymbolDict.columns b.toSpec x w := by
  obtain ⟨hw, hh, hg⟩ := rows_spec b x b.height 0 (alloc w b.height false)
  simp only [width_alloc, height_alloc] at hw hh hg
  rw [JBIG2.SymbolDict.columns_eq]
  unfold Spec.SymbolDict.columns toSpec Spec.Bitmap.ofFn
  simp only [hw, hh, List.map_map]
  congr 1
  apply List.map_congr_left
  intro y hy
  have hy' := List.mem_range.mp hy
  apply List.ext_getElem
  · simp; omega
  · intro i hi hi'
    have hiw : i < w := by simpa using hi
    simp only [Function.comp_apply, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop, hg i y hiw hy', Nat.zero_add, Nat.zero_le, hy', and_self, ↓reduceIte]

/-- TOTWIDTH is the sum of the widths in wire order. -/
theorem sumWidths_eq (ws : Array Nat) : JBIG2.SymbolDict.sumWidths ws = ws.toList.sum := by
  rw [List.sum_eq_foldl, Array.foldl_toList]
  rfl

/-- A bounded pass starting at any entry and pixel position appends the same
symbols as the list specification. Exhausting the array stops the pass early. -/
theorem splitColumns_toSpec (b : JBIG2.Bitmap) (ws : Array Nat) :
    ∀ (n i x : Nat) (syms : Array JBIG2.Bitmap),
    x + ((ws.toList.drop i).take n).sum ≤ b.width →
    (JBIG2.SymbolDict.splitColumns b ws i x n syms).toList.map toSpec =
      syms.toList.map toSpec ++ Spec.SymbolDict.splitColumns b.toSpec x
        ((ws.toList.drop i).take n)
  | 0, i, x, syms, _ => by simp [JBIG2.SymbolDict.splitColumns, Spec.SymbolDict.splitColumns]
  | n + 1, i, x, syms, fits => by
    rw [JBIG2.SymbolDict.splitColumns]
    by_cases hi : i < ws.size
    · rw [List.drop_eq_getElem_cons (show i < ws.toList.length by simpa using hi),
          List.take_succ_cons, Array.getElem_toList] at fits ⊢
      rw [List.sum_cons] at fits
      rw [Array.getElem?_eq_getElem hi]
      simp only [Spec.SymbolDict.splitColumns]
      rw [splitColumns_toSpec b ws n _ _ _ (by omega)]
      simp [columns_toSpec b x ws[i] (by omega)]
    · have he : ws.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi)
      simp [he, Array.getElem?_eq_none (Nat.le_of_not_lt hi), Spec.SymbolDict.splitColumns]

/-- Splitting a whole collective bitmap appends exactly the new class. -/
theorem splitColumns_all (b : JBIG2.Bitmap) (ws : Array Nat) (syms : Array JBIG2.Bitmap)
    (hw : ws.toList.sum ≤ b.width) :
    (JBIG2.SymbolDict.splitColumns b ws 0 0 ws.size syms).toList.map toSpec =
      syms.toList.map toSpec ++ Spec.SymbolDict.splitColumns b.toSpec 0 ws.toList := by
  have he : ws.toList.take ws.size = ws.toList := List.take_of_length_le (by simp)
  simpa only [List.drop_zero, he] using
    splitColumns_toSpec b ws ws.size 0 0 syms (by simpa only [List.drop_zero, he, Nat.zero_add])

/-- A collective bitmap is charged by area alone. Individual symbol dimensions
have separate guards in the class loop. -/
def collectiveFits (limits : Option Limits) (w h : Nat) : Bool :=
  match limits with
  | none => true
  | some L => decide (w * h ≤ L.maxPageArea)

/-- The fast guard accepts exactly the spec's collective sizes at any offset. -/
theorem checkCollective_ok_iff (p : JBIG2.SymbolDict.Params) (w h off : Nat) :
    JBIG2.SymbolDict.checkCollective p w h off = .ok () ↔
      collectiveFits p.limits w h = true := by
  unfold JBIG2.SymbolDict.checkCollective collectiveFits
  cases p.limits <;> simp [Limits.check_ok_iff, Limits.get]

variable {σ τ : Type} {fs : JBIG2.SymbolDict.Source σ} {ss : Spec.SymbolDict.Source τ}
  {R : σ → τ → Prop}

/-- Apply the size guard only to classes that read a collective bitmap. -/
def finishClassChecked (limits : Option Limits) (p : Spec.SymbolDict.Params)
    (src : Spec.SymbolDict.Source τ) (h : Nat) (ws : List Nat) (bs : List Spec.Bitmap) (s : τ) :
    Option (List Spec.Bitmap × τ) :=
  if p.collective && !collectiveFits limits ws.sum h then none
  else Spec.SymbolDict.finishClass p src h ws bs s

/-- Required simulation for calls reachable after the area guard. On success
the source must supply enough columns for all the cuts. -/
def CollectiveSim (limits : Option Limits) (fs : JBIG2.SymbolDict.Source σ)
    (ss : Spec.SymbolDict.Source τ) (R : σ → τ → Prop) : Prop :=
  ∀ w h a b, collectiveFits limits w h = true → R a b →
    ERel (fun x y => x.1.toSpec = y.1 ∧ w ≤ x.1.width ∧ R x.2 y.2)
      (fs.collective w h a) (ss.collective w h b)

/-- Finish any class, including a failed size check or failed collective read.
For collective coding the class loop only collected widths, so the incoming
symbol array holds just the prior symbols. For other classes it includes `bs`. -/
theorem finishClass_sim {p : JBIG2.SymbolDict.Params} (hs : p.collective = true →
    CollectiveSim p.limits fs ss R) (h : Nat) (ws : Array Nat)
    (syms : Array JBIG2.Bitmap) (prior bs : List Spec.Bitmap) {a : σ} {b : τ}
    (hsy : syms.toList.map toSpec = prior ++ bs)
    (hbs : p.collective = true → bs = []) (hr : R a b) :
    ERel (fun x y => x.1.toList.map toSpec = prior ++ y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.finishClass p fs h ws syms a)
      (finishClassChecked p.limits p.toSpec ss h ws.toList bs b) := by
  unfold finishClassChecked JBIG2.SymbolDict.finishClass Spec.SymbolDict.finishClass
  have hc : p.toSpec.collective = p.collective := rfl
  cases cp : p.collective with
  | false =>
    simp only [hc, cp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hsy, hr⟩
  | true =>
    rw [hbs cp, List.append_nil] at hsy
    simp only [hc, cp, Bool.true_and, ↓reduceIte, sumWidths_eq]
    cases check : JBIG2.SymbolDict.checkCollective p ws.toList.sum h (fs.offset a) with
    | error e =>
      have hf : collectiveFits p.limits ws.toList.sum h = false := by
        apply Bool.eq_false_iff.mpr
        unfold Ne
        rw [← checkCollective_ok_iff p _ _ (fs.offset a), check]
        exact nofun
      rw [hf]
      exact True.intro
    | ok u =>
      cases u
      have hf := (checkCollective_ok_iff p ws.toList.sum h (fs.offset a)).mp check
      rw [hf]
      have rel := hs cp _ _ a b hf hr
      revert rel
      generalize fs.collective ws.toList.sum h a = A
      generalize ss.collective ws.toList.sum h b = B
      rcases A with e | ⟨bm, a'⟩ <;> rcases B with _ | ⟨sb, b'⟩ <;>
        simp only [ERel, imp_self, Option.map, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
      rintro ⟨rfl, hw, hr'⟩
      rw [splitColumns_all _ _ _ hw, hsy]
      exact ⟨rfl, hr'⟩

/-- With no limits, the simulation applies directly to the original procedure. -/
theorem finishClass_unlimited {p : JBIG2.SymbolDict.Params} (hl : p.limits = none)
    (hs : p.collective = true → CollectiveSim none fs ss R) (h : Nat) (ws : Array Nat)
    (syms : Array JBIG2.Bitmap) (prior bs : List Spec.Bitmap) {a : σ} {b : τ}
    (hsy : syms.toList.map toSpec = prior ++ bs)
    (hbs : p.collective = true → bs = []) (hr : R a b) :
    ERel (fun x y => x.1.toList.map toSpec = prior ++ y.1 ∧ R x.2 y.2)
      (JBIG2.SymbolDict.finishClass p fs h ws syms a)
      (Spec.SymbolDict.finishClass p.toSpec ss h ws.toList bs b) := by
  simpa [hl, finishClassChecked, collectiveFits] using
    finishClass_sim (p := p) (fs := fs) (ss := ss) (by rw [hl]; exact hs)
      h ws syms prior bs hsy hbs hr

end JBIG2.Spec.SymbolDictEquiv.Columns
