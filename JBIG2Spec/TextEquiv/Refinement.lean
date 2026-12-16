import JBIG2Spec.TextEquiv

/-!
# C9 text simulation with optional refinement

Plan.md §§4–5, T.88 (08/2018) 6.4.5 and 6.4.11, Table 12. The state relation
covers all contexts, including GR_stats after each refinement. The same loop proof
compares the fast decoder both to the ordinary specification (allowing a fast size
failure) and to a specification with the same size checks (exact agreement).
-/

namespace JBIG2.Spec.TextEquiv.Refinement

variable {σ τ : Type} {fs : JBIG2.Text.Source σ} {ss : Spec.Text.Source τ}
  {R : σ → τ → Prop} {p : JBIG2.Text.Params}

/-- The integer calls include RI and all four signed deltas. For SBREFINE = 1,
the Table 12 call also returns equal bitmaps and restores the state relation.
Restricting this obligation to the selected template allows a context layout
specific to that template. -/
structure SourceSim (p : JBIG2.Text.Params) (fs : JBIG2.Text.Source σ)
    (ss : Spec.Text.Source τ) (R : σ → τ → Prop) : Prop extends TextEquiv.SourceSim fs ss R where
  /-- The refinement call includes the updated coding state and refinement contexts. -/
  refine : p.refine = true → ∀ sym dw dh dx dy a b, R a b →
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (fs.refine (JBIG2.Text.refineParams p sym dw dh dx dy) a)
      (ss.refine (JBIG2.Text.refineParams p sym dw dh dx dy).toSpec b)

/-- Table 12 commutes with abstraction, including the signed half-delta offsets. -/
theorem refineParams_toSpec (p : JBIG2.Text.Params) (sym : JBIG2.Bitmap) (dw dh dx dy : Int) :
    (JBIG2.Text.refineParams p sym dw dh dx dy).toSpec =
      Spec.Text.refineParams p.toSpec sym.toSpec dw dh dx dy := rfl

/-- The side and area bounds for a refined instance, independent of any error offset. -/
def fits (limits : Option Limits) (w h : Nat) : Bool :=
  match limits with
  | none => true
  | some L => decide (w ≤ L.maxPageSide ∧ h ≤ L.maxPageSide ∧ w * h ≤ L.maxPageArea)

/-- Add the optional size guard to a spec source. -/
def checked (p : JBIG2.Text.Params) (ss : Spec.Text.Source τ) : Spec.Text.Source τ :=
  { ss with refine := fun rp b =>
      if fits p.refineLimits rp.width rp.height then ss.refine rp b else none }

/-- The ordinary specification permits sizes that the fast decoder may reject.
With the checked specification this alternative is impossible. -/
def Result {α β : Type} (p : JBIG2.Text.Params) (guarded : Bool) (S : α → β → Prop)
    (x : Except Error α) (y : Option β) : Prop :=
  ERel S x y ∨ ∃ e, x = .error e ∧ guarded = false ∧
    ∃ w h off, JBIG2.Text.checkRefined p w h off = .error e

/-- Select the specification to compare against. -/
def source (p : JBIG2.Text.Params) (guarded : Bool) (ss : Spec.Text.Source τ) :
    Spec.Text.Source τ :=
  if guarded then checked p ss else ss

private theorem base (hs : SourceSim p fs ss R) (g : Bool) :
    TextEquiv.SourceSim fs (source p g ss) R := by
  cases g <;> exact ⟨hs.int, hs.symbolId⟩

private theorem step {α β : Type} {f : α → β} {x : Except Error (α × σ)}
    {y : Option (β × τ)} (h : ERel (fun u v => f u.1 = v.1 ∧ R u.2 v.2) x y) :
    (∃ e, x = .error e ∧ y = none) ∨
      ∃ v a b, x = .ok (v, a) ∧ y = some (f v, b) ∧ R a b := by
  rcases x with e | ⟨v, a⟩ <;> rcases y with _ | ⟨w, b⟩
  · exact .inl ⟨e, rfl, rfl⟩
  · exact False.elim h
  · exact False.elim h
  · exact .inr ⟨v, a, b, rfl, by rw [h.1], h.2⟩

private theorem integer {α : Type} {x : Except Error (α × σ)} {y : Option (α × τ)}
    (h : ERel (fun u v => u.1 = v.1 ∧ R u.2 v.2) x y) :
    (∃ e, x = .error e ∧ y = none) ∨
      ∃ v a b, x = .ok (v, a) ∧ y = some (v, b) ∧ R a b :=
  step (f := id) h

private theorem call_sim (hs : SourceSim p fs ss R) (hr : p.refine = true)
    (g : Bool) (sym : JBIG2.Bitmap) (dw dh dx dy : Int) {a : σ} {b : τ} (h : R a b) :
    let rp := JBIG2.Text.refineParams p sym dw dh dx dy
    Result p g (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (match JBIG2.Text.checkRefined p rp.width rp.height (fs.offset a) with
       | .error e => .error e
       | .ok () => fs.refine rp a)
      ((source p g ss).refine rp.toSpec b) := by
  intro rp
  have he : JBIG2.Text.checkRefined p rp.width rp.height (fs.offset a) = .ok () ↔
      fits p.refineLimits rp.toSpec.width rp.toSpec.height = true := by
    change _ ↔ fits p.refineLimits rp.width rp.height = true
    unfold JBIG2.Text.checkRefined fits
    cases p.refineLimits <;> simp [checkBitmapSize_ok_iff]
  have hc := hs.refine hr sym dw dh dx dy a b h
  cases eq : JBIG2.Text.checkRefined p rp.width rp.height (fs.offset a) with
  | ok u =>
    cases u
    left
    cases g
    · exact hc
    · simp only [source, checked, ↓reduceIte, he.mp eq]
      exact hc
  | error e =>
    cases g
    · exact .inr ⟨e, rfl, rfl, _, _, _, eq⟩
    · left
      have hn : ¬ fits p.refineLimits rp.toSpec.width rp.toSpec.height = true := by
        simp [← he, eq]
      simp only [source, checked, ↓reduceIte, hn]
      trivial

/-- 6.4.11, including out-of-range IDs, OOB, RI = 0, negative sizes and size limits. -/
theorem instanceBitmap_sim (hs : SourceSim p fs ss R) (g : Bool) (i : Nat)
    {a : σ} {b : τ} (h : R a b) :
    Result p g (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.Text.instanceBitmap p fs i a)
      (Spec.Text.instanceBitmap p.toSpec (source p g ss) i b) := by
  cases hr : p.refine with
  | false => exact .inl (TextEquiv.instanceBitmap_sim hr i h)
  | true =>
    unfold JBIG2.Text.instanceBitmap Spec.Text.instanceBitmap
    rw [symbols_toSpec]
    cases p.symbols[i]? with
    | none => exact .inl trivial
    | some sym =>
      have hr' : p.toSpec.refine = true := hr
      simp only [Option.map_some, hr, hr', ↓reduceIte, JBIG2.Bitmap.toSpec_width,
        JBIG2.Bitmap.toSpec_height]
      have hb := base hs g
      rcases integer (value_sim hb .iari h) with ⟨e, x, y⟩ | ⟨ri, a₁, b₁, x, y, h₁⟩
      · rw [x, y]; exact .inl trivial
      simp only [x, y]
      by_cases hz : ri = 0
      · simp only [hz, ↓reduceIte]
        exact .inl ⟨rfl, h₁⟩
      simp only [hz, ↓reduceIte]
      rcases integer (value_sim hb .iardw h₁) with ⟨e, x, y⟩ | ⟨dw, a₂, b₂, x, y, h₂⟩
      · rw [x, y]; exact .inl trivial
      simp only [x, y]
      rcases integer (value_sim hb .iardh h₂) with ⟨e, x, y⟩ | ⟨dh, a₃, b₃, x, y, h₃⟩
      · rw [x, y]; exact .inl trivial
      simp only [x, y]
      rcases integer (value_sim hb .iardx h₃) with ⟨e, x, y⟩ | ⟨dx, a₄, b₄, x, y, h₄⟩
      · rw [x, y]; exact .inl trivial
      simp only [x, y]
      rcases integer (value_sim hb .iardy h₄) with ⟨e, x, y⟩ | ⟨dy, a₅, b₅, x, y, h₅⟩
      · rw [x, y]; exact .inl trivial
      simp only [x, y]
      by_cases hn : (sym.width : Int) + dw < 0 ∨ (sym.height : Int) + dh < 0
      · simp only [hn, ↓reduceIte]
        exact .inl trivial
      simp only [hn, ↓reduceIte]
      exact call_sim hs hr g sym dw dh dx dy h₅

/-- One instance, with placement by C5 and all updated contexts preserved by R. -/
theorem instanceStep_sim (hs : SourceSim p fs ss R) (g : Bool) (st : JBIG2.Text.Loop)
    {a : σ} {b : τ} (h : R a b) :
    Result p g (fun x y => Loop.toSpec x.1 = y.1 ∧ R x.2 y.2)
      (JBIG2.Text.instanceStep p fs st a)
      (Spec.Text.instanceStep p.toSpec (source p g ss) (Loop.toSpec st) b) := by
  unfold JBIG2.Text.instanceStep Spec.Text.instanceStep
  have hb := base hs g
  rcases integer (readCurT_sim hb p h) with ⟨e, x, y⟩ | ⟨t, a₁, b₁, x, y, h₁⟩
  · rw [x, y]; exact .inl trivial
  simp only [x, y]
  rcases integer (hb.symbolId a₁ b₁ h₁) with ⟨e, x, y⟩ | ⟨i, a₂, b₂, x, y, h₂⟩
  · rw [x, y]; exact .inl trivial
  simp only [x, y]
  rcases instanceBitmap_sim hs g i h₂ with h₃ | ⟨e, x, he⟩
  · rcases step (f := JBIG2.Bitmap.toSpec) h₃ with ⟨e, x, y⟩ | ⟨ib, a₃, b₃, x, y, h₄⟩
    · rw [x, y]; exact .inl trivial
    rw [x, y]
    exact .inl ⟨place_toSpec p st ib _, h₄⟩
  · rw [x]; exact .inr ⟨e, rfl, he⟩

/-- The first instance following DT and DFS. -/
theorem startStrip_sim (hs : SourceSim p fs ss R) (g : Bool) (st : JBIG2.Text.Loop)
    {a : σ} {b : τ} (h : R a b) :
    Result p g (fun x y => Loop.toSpec x.1 = y.1 ∧ R x.2 y.2)
      (JBIG2.Text.startStrip p fs st a)
      (Spec.Text.startStrip p.toSpec (source p g ss) (Loop.toSpec st) b) := by
  unfold JBIG2.Text.startStrip Spec.Text.startStrip
  have hb := base hs g
  rcases integer (value_sim hb .iadt h) with ⟨e, x, y⟩ | ⟨dt, a₁, b₁, x, y, h₁⟩
  · rw [x, y]; exact .inl trivial
  simp only [x, y]
  rcases integer (value_sim hb .iafs h₁) with ⟨e, x, y⟩ | ⟨dfs, a₂, b₂, x, y, h₂⟩
  · rw [x, y]; exact .inl trivial
  simp only [x, y]
  exact instanceStep_sim hs g _ h₂

/-- The remaining instances, both within a strip and across strip boundaries. -/
theorem stripLoop_sim (hs : SourceSim p fs ss R) (g : Bool) (n : Nat) (st : JBIG2.Text.Loop)
    {a : σ} {b : τ} (h : R a b) :
    Result p g (fun x y => Loop.toSpec x.1 = y.1 ∧ R x.2 y.2)
      (JBIG2.Text.stripLoop p fs n st a)
      (Spec.Text.stripLoop p.toSpec (source p g ss) n (Loop.toSpec st) b) := by
  induction n generalizing st a b with
  | zero =>
    rw [JBIG2.Text.stripLoop, Spec.Text.stripLoop]
    rcases integer ((base hs g).int .iads a b h) with ⟨e, x, y⟩ | ⟨v, a₁, b₁, x, y, h₁⟩
    · rw [x, y]; exact .inl trivial
    rw [x, y]
    cases v
    · exact .inl ⟨rfl, h₁⟩
    · exact .inl trivial
  | succ n ih =>
    rw [JBIG2.Text.stripLoop, Spec.Text.stripLoop]
    rcases integer ((base hs g).int .iads a b h) with ⟨e, x, y⟩ | ⟨v, a₁, b₁, x, y, h₁⟩
    · rw [x, y]; exact .inl trivial
    cases v with
    | none =>
      simp only [x, y]
      rcases startStrip_sim hs g st h₁ with h₂ | ⟨e, x, he⟩
      · rcases step (f := Loop.toSpec) h₂ with ⟨e, x, y⟩ | ⟨s, a₂, b₂, x, y, h₃⟩
        · rw [x, y]; exact .inl trivial
        rw [x, y]
        exact ih s h₃
      · rw [x]; exact .inr ⟨e, rfl, he⟩
    | some ids =>
      simp only [x, y]
      have hstep := instanceStep_sim hs g { st with curS := st.curS + ids + p.dsOffset } h₁
      have heq : Loop.toSpec { st with curS := st.curS + ids + p.dsOffset } =
          { Loop.toSpec st with curS := (Loop.toSpec st).curS + ids + p.toSpec.dsOffset } := rfl
      rw [heq] at hstep
      rcases hstep with h₂ | ⟨e, x, he⟩
      · rcases step (f := Loop.toSpec) h₂ with ⟨e, x, y⟩ | ⟨s, a₂, b₂, x, y, h₃⟩
        · rw [x, y]; exact .inl trivial
        rw [x, y]
        exact ih s h₃
      · rw [x]; exact .inr ⟨e, rfl, he⟩

/-- The 6.4.5 loop from its initial DT to the final strip terminator. -/
theorem decodeLoop_sim (hs : SourceSim p fs ss R) (g : Bool) {a : σ} {b : τ} (h : R a b) :
    Result p g (fun x y => Loop.toSpec x.1 = y.1 ∧ R x.2 y.2)
      (JBIG2.Text.decodeLoop p fs a) (Spec.Text.decodeLoop p.toSpec (source p g ss) b) := by
  unfold JBIG2.Text.decodeLoop Spec.Text.decodeLoop
  rcases integer (value_sim (base hs g) .iadt h) with ⟨e, x, y⟩ | ⟨dt, a₁, b₁, x, y, h₁⟩
  · rw [x, y]; exact .inl trivial
  have hn : p.toSpec.numInstances = p.numInstances := rfl
  simp only [x, y, hn, ← initLoop_toSpec]
  cases p.numInstances with
  | zero => exact .inl ⟨rfl, h₁⟩
  | succ n =>
    simp only
    rcases startStrip_sim hs g (JBIG2.Text.initLoop p dt) h₁ with h₂ | ⟨e, x, he⟩
    · rcases step (f := Loop.toSpec) h₂ with ⟨e, x, y⟩ | ⟨s, a₂, b₂, x, y, h₃⟩
      · rw [x, y]; exact .inl trivial
      rw [x, y]
      exact stripLoop_sim hs g n s h₃
    · rw [x]; exact .inr ⟨e, rfl, he⟩

/-- SBREG and the final state for either choice of specification. -/
theorem decodeWith_sim (hs : SourceSim p fs ss R) (g : Bool) {a : σ} {b : τ} (h : R a b) :
    Result p g (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.Text.decodeWith p fs a) (Spec.Text.decode p.toSpec (source p g ss) b) := by
  unfold JBIG2.Text.decodeWith Spec.Text.decode
  rcases decodeLoop_sim hs g h with h₁ | ⟨e, x, he⟩
  · rcases step (f := Loop.toSpec) h₁ with ⟨e, x, y⟩ | ⟨s, a₁, b₁, x, y, h₂⟩
    · rw [x, y]; exact .inl trivial
    rw [x, y]
    exact .inl ⟨rfl, h₂⟩
  · rw [x]; exact .inr ⟨e, rfl, he⟩

/-- Exact agreement including errors under the same side and area limits. -/
theorem decodeWith_checked (hs : SourceSim p fs ss R) {a : σ} {b : τ} (h : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.Text.decodeWith p fs a) (Spec.Text.decode p.toSpec (checked p ss) b) := by
  rcases decodeWith_sim hs true h with he | ⟨_, _, hf, _⟩
  · exact he
  · contradiction

/-- The original, unguarded spec agrees exactly when limits are disabled. -/
theorem decodeWith_noLimits (hs : SourceSim p fs ss R) (hl : p.refineLimits = none)
    {a : σ} {b : τ} (h : R a b) :
    ERel (fun x y => x.1.toSpec = y.1 ∧ R x.2 y.2)
      (JBIG2.Text.decodeWith p fs a) (Spec.Text.decode p.toSpec ss b) := by
  rcases decodeWith_sim hs false h with he | ⟨_, _, _, _, _, _, hf⟩
  · exact he
  · simp [JBIG2.Text.checkRefined, hl] at hf

/-- With arbitrary limits a successful fast run still agrees with the unguarded spec. -/
theorem decodeWith_ok (hs : SourceSim p fs ss R) {a a' : σ} {b : τ} (h : R a b)
    {bm : JBIG2.Bitmap} (hok : JBIG2.Text.decodeWith p fs a = .ok (bm, a')) :
    ∃ b', Spec.Text.decode p.toSpec ss b = some (bm.toSpec, b') ∧ R a' b' := by
  have hr := decodeWith_sim hs false h
  rw [hok] at hr
  rcases hr with he | ⟨_, hf, _⟩
  · obtain ⟨⟨sbm, b'⟩, hy, hbm, h'⟩ := he.of_ok
    exact ⟨b', by rw [show bm.toSpec = sbm from hbm]; exact hy, h'⟩
  · contradiction

end JBIG2.Spec.TextEquiv.Refinement
