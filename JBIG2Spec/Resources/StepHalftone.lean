import JBIG2Spec.Resources.Step
import JBIG2Spec.Resources.Halftone

/-!
# Pattern dictionary and halftone control branches (Plan §4 S3)

The reader is the segment slice and the limits already include its work cap.
Pattern decoding uses the remaining slice length. The gray-plane MMR bound
uses the enclosing end offset, conserved across successive plane readers.
Each bind stops at the first failed operation, including either map lookup.
-/

namespace JBIG2.Resources

open Control

variable {L : Limits} {i : Nat} {st : State}

/-- Collective raster, fresh contexts, pattern slots and individual packed cuts. -/
private def mPatternData (L : Limits) (r : Reader) : StepMeter PatternDictionary :=
  let m := meteredPatterns L r
  ⟨m.out, m.work, m.image + m.contexts + m.slots + m.cuts⟩

private def patternDataCap (L : Limits) (bytes : Nat) :=
  patternBudget L bytes + (maxPacked L + 65536 + L.maxPatterns + L.maxPageArea)

private theorem patternData_bound (L : Limits) (r : Reader) :
    StageBound (mPatternData L r) (decodePatternDictSegment L r)
      (patternDataCap L r.remaining) (PatternBound L) := by
  obtain ⟨eq,work,image,contexts,slots,cuts,_⟩ := meteredPatterns_eq L r
  exact ⟨eq, Nat.add_le_add work (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add image contexts) slots) cuts), fun _ ok => pattern_bound ok⟩

/-- Pattern dictionary branch after the data reader has been opened. -/
def patternBranch (L : Limits) (i : Nat) (st : State) (opt : DecodeOptions)
    (n : Node) (r : Reader) : Except Error Next := do
  let d ← decodePatternDictSegment L r
  pure (.cont (← st.put L i (pageOf n) (.patterns d) (keeps opt n) n.seg.dataStart))

def mPatternBranch (L : Limits) (i : Nat) (st : State) (opt : DecodeOptions)
    (n : Node) (r : Reader) : StepMeter Next :=
  (mPatternData L r).bind fun d => mPut L opt st i n (.patterns d)

def patternBranchBudget : BranchBudget :=
  fun L _ bytes => patternDataCap L bytes + putCap L

/-- Only successfully decoded patterns reach retention and its combined budget check. -/
theorem StateInv.mPatternBranch (h : StateInv L i st) (opt : DecodeOptions)
    (n : Node) (r : Reader) :
    BranchBound L i (Resources.mPatternBranch L i st opt n r)
      (patternBranch L i st opt n r) (patternBranchBudget L i r.remaining) := by
  apply (patternData_bound L r).bind
  exact fun d valid => h.mPut opt n (s := .patterns d) valid

/-- The checked segment meter also accounts for slots on failure partway
through the list of coded planes. Header rejection has no such slots. -/
private theorem htSlots (L : Limits) (r : Reader) {d : PatternDictionary}
    (dict : PatternBound L d) :
    (meteredHTSegment L r d).1.slots ≤ 2 * Spec.GrayScale.ceilLog2 L.maxPatterns := by
  unfold meteredHTSegment
  split
  · exact Nat.zero_le _
  rename_i hd s ok
  split
  · exact Nat.zero_le _
  · exact (meteredHTRegion_eq L hd dict.uniform s s.stop (Nat.le_refl _)).slots

/-- Packed mask, planes and rendered bitmap plus plane-list slots. Charge
plane work again as a conservative allowance for setup and scan temporaries
within the gray decoder, including fresh arithmetic contexts. -/
private def mHalftoneData (L : Limits) (r : Reader) (d : PatternDictionary) :
    StepMeter (RegionInfo × Bitmap) :=
  let m := meteredHTSegment L r d
  ⟨m.2, m.1.total, m.1.packed + m.1.slots + m.1.planes⟩

private def halftoneDataCap (L : Limits) (bytes : Nat) :=
  let slots := 2 * Spec.GrayScale.ceilLog2 L.maxPatterns
  halftoneBudget L bytes + ((2 + slots) * maxPacked L + slots + halftoneBudget L bytes)

private theorem halftoneData_bound (L : Limits) (r : Reader) {d : PatternDictionary}
    (dict : PatternBound L d) :
    StageBound (mHalftoneData L r d) (decodeHalftoneSegment L r d)
      (halftoneDataCap L r.stop) (RegionOK L) := by
  obtain ⟨eq,work,packed,_,post⟩ := halftone_bound L r dict
  have planes : (meteredHTSegment L r d).1.planes ≤ halftoneBudget L r.stop := by
    unfold HalftoneMeter.total at work
    omega
  refine ⟨eq, Nat.add_le_add work (Nat.add_le_add
    (Nat.add_le_add packed (htSlots L r dict)) planes), ?_⟩
  rintro ⟨ri,b⟩ ok
  obtain ⟨w,h,fit,_⟩ := post ri b ok
  exact ⟨w,h,fit⟩

/-- Shared branch for intermediate, immediate and immediate lossless halftones. -/
def halftoneBranch (L : Limits) (i : Nat) (st : State) (opt : DecodeOptions)
    (n : Node) (r : Reader) : Except Error Next := do
  let ps ← openPage st n
  let pd ← referredPatterns st n
  let (ri,b) ← decodeHalftoneSegment L r pd
  if n.type == .intermediateHalftone then
    pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) n.seg.dataStart))
  else
    let ps ← ps.placeRegion ri b n.seg.dataStart opt.lenientOp
    pure (.cont (← updatePage L st n ps n.seg.dataStart))

def mHalftoneBranch (L : Limits) (i : Nat) (st : State) (opt : DecodeOptions)
    (n : Node) (r : Reader) : StepMeter Next :=
  (mOpen st n).bind fun ps =>
    (mPatterns st n).bind fun pd =>
      (mHalftoneData L r pd).bind
        (mRegion L opt st i n ps (n.type == .intermediateHalftone) opt.lenientOp)

def halftoneBranchBudget : BranchBudget :=
  fun L _ bytes => 1 + (3 + (halftoneDataCap L bytes + regionCap L))

/-- The page and pattern dictionary are looked up before decoding. On
success exactly one of retention and immediate composition is metered. -/
theorem StateInv.mHalftoneBranch (h : StateInv L i st) (opt : DecodeOptions)
    (n : Node) (r : Reader) :
    BranchBound L i (Resources.mHalftoneBranch L i st opt n r)
      (halftoneBranch L i st opt n r) (halftoneBranchBudget L i r.stop) := by
  apply (h.mOpen n).bind
  intro ps page
  apply (h.mPatterns n).bind
  intro pd dict
  apply (halftoneData_bound L r dict).bind
  exact fun _ valid => h.mRegion opt n page _ _ valid

end JBIG2.Resources
