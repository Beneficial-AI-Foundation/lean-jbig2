import JBIG2.Text
import JBIG2Spec.Resources.Bitmap

/-!
# Resource accounting for a text instance (6.4.5, 6.4.11)

Each attempted source call incurs its charge at the incoming state, including
errors and OOB. The source invariant can track the sizes of shared contexts.
Bitmap allocation counts the packed request passed to refinement even if the
source then rejects it. Existing symbols and SBREG are borrowed. Placement work
counts a dispatch plus the actual clipped rows and inner byte iterations.
-/

namespace JBIG2.Resources

open IntDecode (IAxKind)
open Spec.Text (preAdvance placement)

variable {σ : Type}

/-- Source work at the point of invocation. -/
structure TextCharges (σ : Type) where
  int : IAxKind → σ → Nat
  symbolId : σ → Nat
  refine : Refine.Params → σ → Nat

/-- Uniform work budgets per attempted call. -/
structure TextCap where
  int : Nat
  symbolId : Nat
  refine : Nat

/-- Source obligations for both text regions and nested aggregate symbols.
Only refinement is conditional on the output size guard. -/
structure TextContract (L : Limits) (src : Text.Source σ) (inv : σ → Prop)
    (c : TextCharges σ) (cap : TextCap) : Prop where
  int : ∀ t s, inv s → c.int t s ≤ cap.int ∧
    ∀ v s', src.int t s = .ok (v, s') → inv s'
  symbolId : ∀ s, inv s → c.symbolId s ≤ cap.symbolId ∧
    ∀ id s', src.symbolId s = .ok (id, s') → inv s'
  refine : ∀ (rp : Refine.Params) s, inv s → Dims L rp.width rp.height →
    c.refine rp s ≤ cap.refine ∧ ∀ b s', src.refine rp s = .ok (b, s') →
      b.width = rp.width ∧ b.height = rp.height ∧ inv s'

variable {L : Limits} {src : Text.Source σ} {inv : σ → Prop}
  {c : TextCharges σ} {cap : TextCap} {p : Text.Params} {s : σ}

theorem TextContract.value (h : TextContract L src inv c cap) (t : IAxKind) (hs : inv s) :
    c.int t s ≤ cap.int ∧ ∀ v s', src.value t s = .ok (v, s') → inv s' := by
  obtain ⟨cost, post⟩ := h.int t s hs
  refine ⟨cost, fun v s' ok => ?_⟩
  unfold Text.Source.value at ok
  split at ok <;> cases ok
  exact post _ _ (by assumption)

/-- Parameter invariants shared by text regions and dictionary aggregates. -/
structure TextInputs (L : Limits) (p : Text.Params) : Prop where
  limits : p.refineLimits = some L
  symbols : ∀ b ∈ p.symbols, Fits L b

/-- Costs of obtaining one instance bitmap. -/
structure InstanceMeter (σ : Type) where
  out : Except Error (Bitmap × σ)
  ints : Nat
  refinements : Nat
  bytes : Nat
  work : Nat

/-- Follow the exact short-circuit path of 6.4.11. -/
def meterInstanceBitmap (p : Text.Params) (src : Text.Source σ) (c : TextCharges σ)
    (id : Nat) (s : σ) : InstanceMeter σ :=
  match p.symbols[id]? with
  | none => ⟨.error (Error.malformed .text (src.offset s) id 2), 0, 0, 0, 0⟩
  | some sym =>
    let n := if p.refine then 1 else 0
    let w := if p.refine then c.int .iari s else 0
    match (if p.refine then src.value .iari s else .ok (0, s)) with
    | .error e => ⟨.error e, n, 0, 0, w⟩
    | .ok (ri, s) =>
      if ri = 0 then ⟨.ok (sym, s), n, 0, 0, w⟩ else
      let w := w + c.int .iardw s
      match src.value .iardw s with
      | .error e => ⟨.error e, n+1, 0, 0, w⟩
      | .ok (rdw, s) =>
      let w := w + c.int .iardh s
      match src.value .iardh s with
      | .error e => ⟨.error e, n+2, 0, 0, w⟩
      | .ok (rdh, s) =>
      let w := w + c.int .iardx s
      match src.value .iardx s with
      | .error e => ⟨.error e, n+3, 0, 0, w⟩
      | .ok (rdx, s) =>
      let w := w + c.int .iardy s
      match src.value .iardy s with
      | .error e => ⟨.error e, n+4, 0, 0, w⟩
      | .ok (rdy, s) =>
        if (sym.width : Int) + rdw < 0 ∨ (sym.height : Int) + rdh < 0 then
          ⟨.error (Error.malformed .text (src.offset s) 0 3), n+4, 0, 0, w⟩
        else
          let rp := Text.refineParams p sym rdw rdh rdx rdy
          match Text.checkRefined p rp.width rp.height (src.offset s) with
          | .error e => ⟨.error e, n+4, 0, 0, w⟩
          | .ok () =>
            ⟨src.refine rp s, n+4, 1, packed rp.width rp.height, w + c.refine rp s⟩

theorem meterInstanceBitmap_eq (p : Text.Params) (src : Text.Source σ) (c : TextCharges σ)
    (id : Nat) (s : σ) :
    (meterInstanceBitmap p src c id s).out = Text.instanceBitmap p src id s := by
  simp only [meterInstanceBitmap, Text.instanceBitmap]
  cases p.symbols[id]? with
  | none => rfl
  | some sym =>
    dsimp only
    cases (if p.refine then src.value .iari s else .ok (0, s)) with
    | error => rfl
    | ok pair =>
      obtain ⟨ri, s₁⟩ := pair
      dsimp only
      split
      · rfl
      cases src.value .iardw s₁ with
      | error => rfl
      | ok pair =>
        obtain ⟨_, s₂⟩ := pair
        dsimp only
        cases src.value .iardh s₂ with
        | error => rfl
        | ok pair =>
          obtain ⟨_, s₃⟩ := pair
          dsimp only
          cases src.value .iardx s₃ with
          | error => rfl
          | ok pair =>
            obtain ⟨_, s₄⟩ := pair
            dsimp only
            cases src.value .iardy s₄ with
            | error => rfl
            | ok pair =>
              obtain ⟨_, _⟩ := pair
              dsimp only
              split
              · rfl
              split <;> rename_i eqn <;> rw [eqn] <;> rfl

/-- Counts and requested bytes apply even when the result is an error. -/
theorem TextContract.instanceBitmap (h : TextContract L src inv c cap)
    (hp : TextInputs L p) (hs : inv s) (id : Nat) :
    let m := meterInstanceBitmap p src c id s
    m.ints ≤ 5 ∧ m.refinements ≤ 1 ∧ m.bytes ≤ maxPacked L ∧
    m.work ≤ 5 * cap.int + cap.refine ∧
    ∀ b s', m.out = .ok (b, s') → Fits L b ∧ inv s' := by
  simp only [meterInstanceBitmap]
  cases look : p.symbols[id]? with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ _ eq => by cases eq⟩
  | some sym =>
    have ri : (if p.refine then 1 else 0) ≤ 1 ∧
        (if p.refine then c.int .iari s else 0) ≤ cap.int ∧
        ∀ v s', (if p.refine then src.value .iari s else .ok (0, s)) = .ok (v, s') →
          inv s' := by
      split
      · exact ⟨Nat.le_refl _, h.value .iari hs⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ _ eq => by cases eq; exact hs⟩
    obtain ⟨count, cost, post⟩ := ri
    dsimp only
    split
    · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ eq => by cases eq⟩
    rename_i v s₁ eq₁
    have i₁ := post v s₁ eq₁
    split
    · refine ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega, ?_⟩
      intro _ _ eq
      cases eq
      exact ⟨hp.symbols sym (Array.mem_of_getElem? look), i₁⟩
    obtain ⟨w₁, post₁⟩ := h.value .iardw i₁
    split
    · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ eq => by cases eq⟩
    rename_i dw s₂ eq₂
    obtain ⟨w₂, post₂⟩ := h.value .iardh (post₁ dw s₂ eq₂)
    split
    · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ eq => by cases eq⟩
    rename_i dh s₃ eq₃
    obtain ⟨w₃, post₃⟩ := h.value .iardx (post₂ dh s₃ eq₃)
    split
    · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ eq => by cases eq⟩
    rename_i dx s₄ eq₄
    obtain ⟨w₄, post₄⟩ := h.value .iardy (post₃ dx s₄ eq₄)
    split
    · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ eq => by cases eq⟩
    rename_i dy s₅ eq₅
    split
    · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ eq => by cases eq⟩
    split
    · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ eq => by cases eq⟩
    rename_i guardOk
    simp only [Text.checkRefined, hp.limits] at guardOk
    have dims := check_ok.mp guardOk
    obtain ⟨w₅, post₅⟩ := h.refine _ _ (post₄ dy s₅ eq₅) dims
    refine ⟨by dsimp only; omega, Nat.le_refl _, dims.bytes, by dsimp only; omega, ?_⟩
    intro b s' ok
    obtain ⟨hw, hh, hi⟩ := post₅ b s' ok
    exact ⟨by unfold Fits; rw [hw, hh]; exact dims, hi⟩

/-- The exact combination offset after pre-advance. -/
def textXY (p : Text.Params) (st : Text.Loop) (ib : Bitmap) (ti : Int) : Int × Int :=
  let curS := st.curS + preAdvance p.refCorner p.transposed ib.width ib.height
  placement p.refCorner p.transposed curS ti ib.width ib.height

/-- One dispatch and the iterations of the two clipped loops in
`combine_eq_loop`, even at negative or completely off-canvas positions. -/
def textPlaceWork (p : Text.Params) (st : Text.Loop) (ib : Bitmap) (ti : Int) : Nat :=
  let xy := textXY p st ib ti
  let n := combineCounts st.region ib xy.1 xy.2
  1 + n.2 + n.1 * n.2

/-- Shape and counter changes needed by the strip loop. -/
structure TextPlaced (st st' : Text.Loop) : Prop where
  width : st'.region.width = st.region.width
  height : st'.region.height = st.region.height
  bytes : st'.region.data.size = st.region.data.size
  instances : st'.ninstances = st.ninstances + 1

theorem text_place (p : Text.Params) (st : Text.Loop) (ib : Bitmap) (ti : Int)
    (f : Fits L st.region) :
    let xy := textXY p st ib ti
    (Text.place p st ib ti).region = st.region.combine ib xy.1 xy.2 p.combOp ∧
    textPlaceWork p st ib ti ≤ 1 + L.maxPageSide + maxPacked L ∧
    TextPlaced st (Text.place p st ib ti) ∧ Fits L (Text.place p st ib ti).region := by
  let xy := textXY p st ib ti
  obtain ⟨size, rows, inner⟩ := f.combine_work ib xy.1 xy.2 p.combOp
  exact ⟨rfl, Nat.add_le_add (Nat.add_le_add_left rows 1) inner,
    ⟨Bitmap.width_combine .., Bitmap.height_combine .., size, rfl⟩, f.combine ..⟩

/-- Instance counters include failed reads. Placement is charged only
after all source operations succeed. -/
structure TextStepMeter (σ : Type) where
  out : Except Error (Text.Loop × σ)
  ints : Nat
  ids : Nat
  refinements : Nat
  bytes : Nat
  work : Nat

def meterInstanceStep (p : Text.Params) (src : Text.Source σ) (c : TextCharges σ)
    (st : Text.Loop) (s : σ) : TextStepMeter σ :=
  let n := if p.logStrips = 0 then 0 else 1
  let w := if p.logStrips = 0 then 0 else c.int .iait s
  match Text.readCurT p src s with
  | .error e => ⟨.error e, n, 0, 0, 0, w⟩
  | .ok (curT, s) =>
    let w := w + c.symbolId s
    match src.symbolId s with
    | .error e => ⟨.error e, n, 1, 0, 0, w⟩
    | .ok (id, s) =>
      let m := meterInstanceBitmap p src c id s
      match m.out with
      | .error e => ⟨.error e, n + m.ints, 1, m.refinements, m.bytes, w + m.work⟩
      | .ok (ib, s) =>
        let ti := st.stripT + curT
        ⟨.ok (Text.place p st ib ti, s), n + m.ints, 1, m.refinements, m.bytes,
          w + m.work + textPlaceWork p st ib ti⟩

theorem meterInstanceStep_eq (p : Text.Params) (src : Text.Source σ) (c : TextCharges σ)
    (st : Text.Loop) (s : σ) :
    (meterInstanceStep p src c st s).out = Text.instanceStep p src st s := by
  simp only [meterInstanceStep, Text.instanceStep, meterInstanceBitmap_eq]
  cases Text.readCurT p src s with
  | error => rfl
  | ok pair =>
    obtain ⟨_, s₁⟩ := pair
    dsimp only
    cases src.symbolId s₁ with
    | error => rfl
    | ok pair =>
      obtain ⟨id, s₂⟩ := pair
      dsimp only
      cases Text.instanceBitmap p src id s₂ with
      | error => rfl
      | ok pair => cases pair; rfl

/-- Budget for one instance, excluding the strip loop's own dispatch. -/
def textStepWork (L : Limits) (cap : TextCap) : Nat :=
  6 * cap.int + cap.symbolId + cap.refine + (1 + L.maxPageSide + maxPacked L)

theorem TextContract.instanceStep (h : TextContract L src inv c cap)
    (hp : TextInputs L p) (hs : inv s) {st : Text.Loop} (f : Fits L st.region) :
    let m := meterInstanceStep p src c st s
    m.ints ≤ 6 ∧ m.ids ≤ 1 ∧ m.refinements ≤ 1 ∧ m.bytes ≤ maxPacked L ∧
    m.work ≤ textStepWork L cap ∧
    ∀ st' s', m.out = .ok (st', s') → TextPlaced st st' ∧ Fits L st'.region ∧ inv s' := by
  have cur : (if p.logStrips = 0 then 0 else 1) ≤ 1 ∧
      (if p.logStrips = 0 then 0 else c.int .iait s) ≤ cap.int ∧
      ∀ v s', Text.readCurT p src s = .ok (v, s') → inv s' := by
    unfold Text.readCurT
    split
    · exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ _ eq => by cases eq; exact hs⟩
    · exact ⟨Nat.le_refl _, h.value .iait hs⟩
  obtain ⟨count, cost, post⟩ := cur
  simp only [meterInstanceStep, textStepWork]
  split
  · exact ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      by dsimp only; omega, fun _ _ eq => by cases eq⟩
  rename_i curT s₁ eq₁
  obtain ⟨w₁, post₁⟩ := h.symbolId s₁ (post curT s₁ eq₁)
  split
  · exact ⟨by dsimp only; omega, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _,
      by dsimp only; omega, fun _ _ eq => by cases eq⟩
  rename_i id s₂ eq₂
  obtain ⟨n, r, bytes, w₂, post₂⟩ := h.instanceBitmap hp (post₁ id s₂ eq₂) id
  split
  · exact ⟨by dsimp only; omega, Nat.le_refl _, r, bytes, by dsimp only; omega,
      fun _ _ eq => by cases eq⟩
  rename_i ib s₃ eq₃
  obtain ⟨_, work, placed, fits⟩ := text_place p st ib (st.stripT + curT) f
  refine ⟨by dsimp only; omega, Nat.le_refl _, r, bytes, by dsimp only; omega, ?_⟩
  intro _ _ eq
  cases eq
  exact ⟨placed, fits, (post₂ ib s₃ eq₃).2⟩

end JBIG2.Resources
