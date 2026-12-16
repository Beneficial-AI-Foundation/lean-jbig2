import JBIG2Spec.Resources.Step
import JBIG2Spec.Resources.Emit
import JBIG2Spec.Resources.SegmentData

/-!
# Page, structural and metadata control branches (T.88 7.4.8–12, 7.4.14)

Charge each attempted fixed-width scalar read or fixed guard as one
dispatch. Profiles use the full list and reversal meter. Extension data
is skipped by advancing the reader. Page allocation, growth, emission
and retained-result release use the corresponding operation meters.
-/

namespace JBIG2.Resources

open Control

variable {α : Type} {L : Limits} {i : Nat} {st : State}

private def fixedField (r : Except Error α) : StepMeter α := ⟨r,1,0⟩

private theorem fixedField_bound (r : Except Error α) :
    StageBound (fixedField r) r 1 (fun _ => True) :=
  ⟨rfl,Nat.le_refl _,fun _ _ => trivial⟩

/-- The six scalar reads in a 19-byte page header and the four checks,
short-circuiting on the first missing field, flag error or invalid size. -/
def mParsePageInfo (L : Limits) (r : Reader) : StepMeter (PageInfo × Reader) :=
  let start := r.pos
  (fixedField r.u32).bind fun (width,r) =>
  (fixedField r.u32).bind fun (height,r) =>
  (fixedField r.u32).bind fun (xRes,r) =>
  (fixedField r.u32).bind fun (yRes,r) =>
  (fixedField r.u8).bind fun (f,r1) =>
  (fixedField (decodePageFlags r.stage r.pos f)).bind fun flags =>
  (fixedField r1.u16).bind fun (s,r2) =>
  if height = unknownPageHeight ∧ s < 32768 then
    .reject (Error.malformed r1.stage r1.pos s 1) else
  StepMeter.charge ((fixedField (expectEnd r2)).bind fun _ =>
  (fixedField (checkPageSize L width height r2.stage start)).bind fun _ =>
    .done ({width,height,xRes,yRes,flags,striped := 32768 ≤ s,maxStripe := s % 32768},r2)) 1 0

theorem mParsePageInfo_bound (L : Limits) (r : Reader) :
    StageBound (mParsePageInfo L r) (parsePageInfo L r) 10 (fun _ => True) := by
  unfold parsePageInfo mParsePageInfo
  change StageBound _ _ (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) _
  apply (fixedField_bound _).bind
  rintro ⟨width,r₁⟩ _
  apply (fixedField_bound _).bind
  rintro ⟨height,r₂⟩ _
  apply (fixedField_bound _).bind
  rintro ⟨xRes,r₃⟩ _
  apply (fixedField_bound _).bind
  rintro ⟨yRes,r₄⟩ _
  apply (fixedField_bound _).bind
  rintro ⟨f,r₅⟩ _
  apply (fixedField_bound _).bind
  intro flags _
  apply (fixedField_bound _).bind
  rintro ⟨s,r₆⟩ _
  dsimp only
  split
  · exact (StageBound.reject _ _).weaken (by decide)
  refine StageBound.charge ?_ (Nat.le_refl 1)
  apply (fixedField_bound _).bind
  intro _ _
  apply (fixedField_bound _).bind
  intro _ _
  exact StageBound.done trivial

/-- A successful map insertion gets one logical slot. Neither the
decoded-byte guard nor a failed page allocation inserts anything. -/
def mNewPage (L : Limits) (st : State) (i : Nat) (n : Node) (pi : PageInfo) :
    StepMeter Next :=
  let m := meterOpenBuffer L st (pageOf n) i pi n.seg.dataStart
  let slots := match m.out with | .ok _ => 1 | .error _ => 0
  StepMeter.map ⟨m.out,m.work,m.bytes + slots⟩ Next.cont

def newPageCap (L : Limits) := 3 + maxPacked L + (maxPacked L + 1)

theorem StateInv.mNewPage (h : StateInv L i st) (n : Node) (pi : PageInfo) :
    BranchBound L i (Resources.mNewPage L st i n pi)
      (do let t ← Resources.openBuffer L st (pageOf n) i pi n.seg.dataStart
          pure (.cont t)) (newPageCap L) := by
  obtain ⟨eq,w,b,_,post⟩ := h.openBuffer (pageOf n) i pi n.seg.dataStart
  unfold Resources.mNewPage
  refine StageBound.cont ⟨eq,Nat.add_le_add w (Nat.add_le_add b ?_),?_⟩
  · split <;> decide
  · rw [← eq]
    exact fun t ok => (post t ok).1

def pageInfoBranch (L : Limits) (st : State) (i : Nat) (n : Node) (r : Reader) :
    Except Error Next := do
  let (pi,_) ← fast.parsePageInfo L (r.withStage .page)
  if pi.height ≠ unknownPageHeight then
    L.check .decodedBytes (st.decoded + st.buffered + packedBytes pi.width pi.height)
      .page n.seg.dataStart
  let ps ← fast.newPage L pi n.seg.dataStart
  pure (.cont (st.openNew (pageOf n) i ps))

def mPageInfoBranch (L : Limits) (st : State) (i : Nat) (n : Node) (r : Reader) :
    StepMeter Next :=
  (mParsePageInfo L (r.withStage .page)).bind fun (pi,_) => mNewPage L st i n pi

def pageInfoCap : BranchBudget := fun L _ _ => 10 + newPageCap L

theorem StateInv.mPageInfoBranch (h : StateInv L i st) (n : Node) (r : Reader) :
    BranchBound L i (Resources.mPageInfoBranch L st i n r) (pageInfoBranch L st i n r)
      (pageInfoCap L i r.remaining) := by
  unfold pageInfoBranch Resources.mPageInfoBranch
  apply (mParsePageInfo_bound L (r.withStage .page)).bind
  rintro ⟨pi,_⟩ _
  have b := h.mNewPage n pi
  by_cases known : pi.height = unknownPageHeight <;>
    simp only [Resources.openBuffer,ne_eq,known,not_false_eq_true,not_true_eq_false,↓reduceIte,
      bind_assoc,pure_bind] at b ⊢ <;> exact b

def mParseStripe (r : Reader) : StepMeter (EndOfStripe × Reader) :=
  (fixedField r.u32).bind fun (row,u) =>
    (fixedField (expectEnd u)).bind fun _ => .done (⟨row⟩,u)

theorem mParseStripe_bound (r : Reader) :
    StageBound (mParseStripe r) (parseEndOfStripe r) 2 (fun _ => True) := by
  unfold mParseStripe parseEndOfStripe
  refine (fixedField_bound _).bind (budget := 1 + 0) ?_
  rintro ⟨row,u⟩ _
  apply (fixedField_bound _).bind
  exact fun _ _ => StageBound.done trivial

def stripeBranch (L : Limits) (st : State) (n : Node) (r : Reader) : Except Error Next := do
  let ps ← openPage st n
  let (e,_) ← fast.parseEndOfStripe (r.withStage .page)
  let ps ← fast.endOfStripe ps e.endRow n.seg.dataStart
  pure (.cont (← updatePage L st n ps n.seg.dataStart))

def mStripeBranch (L : Limits) (st : State) (n : Node) (r : Reader) : StepMeter Next :=
  (mOpen st n).bind fun ps =>
    (mParseStripe (r.withStage .page)).bind fun (e,_) => mStripe L st n ps e.endRow

def stripeCap : BranchBudget := fun L _ _ => 1 + (2 + (pageCap L + 3))

theorem StateInv.mStripeBranch (h : StateInv L i st) (n : Node) (r : Reader) :
    BranchBound L i (Resources.mStripeBranch L st n r) (stripeBranch L st n r)
      (stripeCap L i r.remaining) := by
  apply (h.mOpen n).bind
  intro ps valid
  apply (mParseStripe_bound _).bind
  rintro ⟨e,_⟩ _
  exact h.mStripe n valid e.endRow

/-- Explicit emission includes the close lookup, possible erase, crop,
output push and release of retained results associated with this page. -/
def mEnd (L : Limits) (st : State) (n : Node) : StepMeter Next :=
  let m := meterEndPage L st (pageOf n) n.seg.dataStart
  StepMeter.map ⟨m.out,m.work,m.slots + m.bytes⟩ Next.cont

theorem StateInv.mEnd (h : StateInv L i st) (n : Node) :
    BranchBound L i (Resources.mEnd L st n)
      (do pure (.cont (← Control.endPage L st (pageOf n) n.seg.dataStart fast)))
      (endPageWork L i + (i + maxPacked L)) := by
  obtain ⟨work,slots,bytes,post⟩ := h.endPage (pageOf n) n.seg.dataStart
  unfold Resources.mEnd
  refine StageBound.cont ⟨meterEndPage_eq .., Nat.add_le_add work (Nat.add_le_add slots bytes),?_⟩
  intro t ok
  exact (post t ((meterEndPage_eq ..).trans ok)).inv.weaken (Nat.le_succ _)

def endPageBranch (L : Limits) (st : State) (n : Node) (r : Reader) : Except Error Next := do
  let _ ← openPage st n
  let _ ← fast.parseEndOfPage (r.withStage .page)
  pure (.cont (← endPage L st (pageOf n) n.seg.dataStart fast))

def mEndPageBranch (L : Limits) (st : State) (n : Node) (r : Reader) : StepMeter Next :=
  (mOpen st n).bind fun _ =>
    (fixedField (parseEndOfPage (r.withStage .page))).bind fun _ => mEnd L st n

def endPageCap : BranchBudget := fun L i _ => 1 + (1 + (endPageWork L i + (i + maxPacked L)))

theorem StateInv.mEndPageBranch (h : StateInv L i st) (n : Node) (r : Reader) :
    BranchBound L i (Resources.mEndPageBranch L st n r) (endPageBranch L st n r)
      (endPageCap L i r.remaining) := by
  apply (h.mOpen n).bind
  intro _ _
  apply (fixedField_bound _).bind
  exact fun _ _ => h.mEnd n

def endFileBranch (st : State) (r : Reader) : Except Error Next := do
  let _ ← fast.parseEndOfFile r
  pure (.stop st)

def mEndFileBranch (st : State) (r : Reader) : StepMeter Next :=
  (fixedField (parseEndOfFile r)).map fun _ => .stop st

def endFileCap : BranchBudget := fun _ _ _ => 1

theorem StateInv.mEndFileBranch (h : StateInv L i st) (r : Reader) :
    BranchBound L i (Resources.mEndFileBranch st r) (endFileBranch st r)
      (endFileCap L i r.remaining) := by
  apply (fixedField_bound _).map
  exact fun _ _ => h.weaken (Nat.le_succ _)

/-- A metadata parser either propagates its first error or continues with
the input state. Only the parser's logical work and cells are charged. -/
private def metadata (st : State) (m : HeaderMeter α) : StepMeter Next :=
  StepMeter.map ⟨m.out,m.steps,m.cells⟩ (fun _ => Next.cont st)

private theorem metadata_bound (h : StateInv L i st) {m : HeaderMeter α}
    {r : Except Error α} {cap : Nat} (eq : m.out = r) (cost : m.steps + m.cells ≤ cap) :
    BranchBound L i (metadata st m) (do let _ ← r; pure (.cont st)) cap := by
  have z : StageBound (⟨m.out,m.steps,m.cells⟩ : StepMeter α) r cap (fun _ => True) :=
    ⟨eq,cost,fun _ _ => trivial⟩
  exact z.map (f := fun _ => Next.cont st) (fun _ _ => h.weaken (Nat.le_succ _))

def profilesBranch (st : State) (r : Reader) : Except Error Next := do
  let _ ← fast.parseProfiles r
  pure (.cont st)

def mProfilesBranch (st : State) (r : Reader) := metadata st (meteredProfiles r)

def profilesCap : BranchBudget := fun _ _ bytes => 2 * (bytes/4) + 1 + 2 * (bytes/4)

theorem StateInv.mProfilesBranch (h : StateInv L i st) (r : Reader) :
    BranchBound L i (Resources.mProfilesBranch st r) (profilesBranch st r)
      (profilesCap L i r.remaining) := by
  obtain ⟨work,cells,_⟩ := parseProfiles_bound r
  exact metadata_bound h (meteredProfiles_eq r) (Nat.add_le_add work cells)

def extensionBranch (st : State) (r : Reader) : Except Error Next := do
  let _ ← fast.parseExtension r
  pure (.cont st)

def mExtensionBranch (st : State) (r : Reader) := metadata st (meteredExtension r)

def extensionCap : BranchBudget := fun _ _ _ => 2

theorem StateInv.mExtensionBranch (h : StateInv L i st) (r : Reader) :
    BranchBound L i (Resources.mExtensionBranch st r) (extensionBranch st r)
      (extensionCap L i r.remaining) := by
  obtain ⟨eq,work,cells,_⟩ := parseExtension_bound r
  exact metadata_bound h eq (by rw [cells]; exact work)

def unsupportedBranch (n : Node) (t : SegmentType) : Except Error Next :=
  throw (Error.unsupported .segment n.seg.headerStart t.toCode n.number)

def mUnsupportedBranch (n : Node) (t : SegmentType) : StepMeter Next :=
  .reject (Error.unsupported .segment n.seg.headerStart t.toCode n.number)

def unsupportedCap : BranchBudget := fun _ _ _ => 1

theorem mUnsupportedBranch_bound (L : Limits) (i : Nat) (n : Node) (t : SegmentType) (r : Reader) :
    BranchBound L i (mUnsupportedBranch n t) (unsupportedBranch n t)
      (unsupportedCap L i r.remaining) :=
  StageBound.reject _ _

end JBIG2.Resources
