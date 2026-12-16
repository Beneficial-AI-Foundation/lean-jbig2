import JBIG2Spec.Resources.Step
import JBIG2Spec.Resources.Unique

/-!
# Ordering the emitted pages (Plan §4 S3, T.88 7.4.8 and 8.2)

The decoder inserts every emitted page by number. A later insertion with
the same key replaces its predecessor. Each distinct requested number
then retrieves at most one page. Prove the output weight bound by debiting
a proof-only copy of the map on every hit. The actual lookup is read-only.

Meter the array conversions, index projection, map fold and filterMap.
Allow one full scan of the input page count per map operation. Page
references share their existing packed payloads.
-/

namespace JBIG2.Resources

open Control

variable {L : Limits} {g : Structure} {st : State} {i : Nat}
  {nums : List Nat} {ps : Array Page}

private abbrev Pages := Std.HashMap Nat Page

private def indexPage (m : Pages) (p : Page) := m.insert p.number p

private theorem index_weight (f : Page → Nat) (xs : List Page) (m : Pages) :
    mapSum f (xs.foldl indexPage m) ≤ mapSum f m + (xs.map f).sum := by
  induction xs generalizing m with
  | nil => simp
  | cons p xs ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons,← Nat.add_assoc]
    exact Nat.le_trans (ih _) (Nat.add_le_add_right (mapSum_insert_le ..) _)

private theorem index_source (xs : List Page) (m : Pages) {k : Nat} {p : Page}
    (hit : (xs.foldl indexPage m)[k]? = some p) :
    m[k]? = some p ∨ p.number = k ∧ p ∈ xs := by
  induction xs generalizing m with
  | nil => exact Or.inl hit
  | cons x xs ih =>
    rcases ih (indexPage m x) hit with old | ⟨num,mem⟩
    · rw [indexPage,Std.HashMap.getElem?_insert] at old
      split at old
      · rename_i eq
        cases old
        exact Or.inr ⟨eq_of_beq eq,List.mem_cons_self⟩
      · exact Or.inl old
    · exact Or.inr ⟨num,List.mem_cons_of_mem _ mem⟩

private theorem page_source {k : Nat} {p : Page}
    (hit : (ps.foldl indexPage ∅).get? k = some p) :
    p.number = k ∧ p ∈ ps := by
  rw [← Array.foldl_toList,Std.HashMap.get?_eq_getElem?] at hit
  simpa using index_source ps.toList ∅ hit

private theorem lookup_weight (f : Page → Nat) (keys : nums.Nodup) (m b : Pages)
    (same : ∀ k ∈ nums, b[k]? = m[k]?) :
    ((nums.filterMap m.get?).map f).sum ≤ mapSum f b := by
  induction nums generalizing b with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp keys
    have rest : ∀ j ∈ ks, b[j]? = m[j]? := fun j mem => same j (List.mem_cons_of_mem _ mem)
    rw [List.filterMap_cons,Std.HashMap.get?_eq_getElem?]
    cases hit : m[k]? with
    | none => exact ih nodup b rest
    | some p =>
      have debit := mapSum_erase f ((same k List.mem_cons_self).trans hit)
      rw [debit]
      apply Nat.add_le_add_left
      apply ih nodup
      intro j mem
      have ne : k ≠ j := by intro eq; exact fresh (eq ▸ mem)
      simp [Std.HashMap.getElem?_erase,ne,rest j mem]

/-- Distinct requests cannot increase any nonnegative page weight, even
if the input has duplicate emissions or some keys have no match. -/
theorem orderPages_weight (keys : nums.Nodup) (ps : Array Page) (f : Page → Nat) :
    ((orderPages nums ps).toList.map f).sum ≤ (ps.toList.map f).sum := by
  have total := index_weight f ps.toList ∅
  rw [mapSum_empty,Nat.zero_add,Array.foldl_toList] at total
  simp only [orderPages,List.toList_toArray]
  exact Nat.le_trans (lookup_weight f keys _ _ (fun _ _ => rfl)) total

/-- Exact consequence for packed bytes, with no recomputation from dimensions. -/
theorem orderPages_bytes (keys : nums.Nodup) (ps : Array Page) :
    pageBytes (orderPages nums ps) ≤ pageBytes ps :=
  orderPages_weight keys ps (fun p => p.bitmap.data.size)

/-- The final page numbers form a sublist of the requested order. -/
theorem orderPages_numbers (nums : List Nat) (ps : Array Page) :
    ((orderPages nums ps).toList.map Page.number).Sublist nums := by
  change ((((nums.filterMap (ps.foldl indexPage ∅).get?).toArray).toList).map _).Sublist _
  rw [List.toList_toArray]
  induction nums with
  | nil => exact .slnil
  | cons k ks ih =>
    rw [List.filterMap_cons]
    cases hit : (ps.foldl indexPage ∅).get? k with
    | none => exact ih.cons _
    | some p =>
      simp only [List.map_cons,(page_source hit).1]
      exact ih.cons_cons _

/-- Every output page came from the emitted array. -/
theorem orderPages_mem {p : Page} (mem : p ∈ orderPages nums ps) : p ∈ ps := by
  change p ∈ (nums.filterMap (ps.foldl indexPage ∅).get?).toArray at mem
  rw [List.mem_toArray] at mem
  obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp mem
  exact (page_source hit).2

/-- Final array bounds in the public decoder's page-number order. -/
structure OutputOK (L : Limits) (arr : Array Page) : Prop where
  count : arr.size ≤ L.maxPages
  bytes : pageBytes arr ≤ L.maxDecodedBytes
  pages : ∀ p ∈ arr, EmittedOK L p
  unique : (arr.toList.map Page.number).Nodup

/-- Ordering can drop emitted pages but cannot exceed either limit. -/
theorem output_order (size : nums.length ≤ L.maxPages) (keys : nums.Nodup)
    (bytes : pageBytes ps ≤ L.maxDecodedBytes) (pages : ∀ p ∈ ps, EmittedOK L p) :
    OutputOK L (orderPages nums ps) := by
  have sub := orderPages_numbers nums ps
  refine ⟨?_,Nat.le_trans (orderPages_bytes keys ps) bytes,
    fun p mem => pages p (orderPages_mem mem),sub.nodup keys⟩
  simpa using Nat.le_trans sub.length_le size

private def project (ns : Array Node) : List Nat → Nat × List Nat
  | [] => (0,[])
  | i :: is =>
    let q := project ns is
    (q.1 + 1,(ns[i]?.map pageOf).getD 0 :: q.2)

private theorem project_eq (ns : Array Node) (xs : List Nat) :
    project ns xs = (xs.length,xs.map (fun i => (ns[i]?.map pageOf).getD 0)) := by
  induction xs with
  | nil => rfl
  | cons i is ih => rw [project,ih]; rfl

/-- Convert indices to a list, then charge one array lookup and two
list visits per index, allowing an accumulator and its reversal. -/
def meterPageNumbers (g : Structure) : StepMeter (List Nat) :=
  let l := orderList g.pages
  let p := project g.nodes l.2
  ⟨.ok p.2,l.1 + 3*p.1,l.1 + 2*p.1⟩

/-- Exact projection even on an arbitrary unvalidated structure. -/
theorem meterPageNumbers_eq (g : Structure) :
    meterPageNumbers g = ⟨.ok (pageNumbers g),g.pages.size + 3*g.pages.size,
      g.pages.size + 2*g.pages.size⟩ := by
  simp only [meterPageNumbers,orderList_eq,project_eq,Array.length_toList,pageNumbers]

/-- Combined work and cell bound for the page-number projection. -/
def pageNumbersCap (L : Limits) := 7 * L.maxPages

/-- Reusable projection bound for selection checks and final ordering. -/
theorem meterPageNumbers_bound (graph : GraphFits L g) :
    StageBound (meterPageNumbers g) (.ok (pageNumbers g)) (pageNumbersCap L)
      (fun xs => xs.length ≤ L.maxPages) := by
  rw [meterPageNumbers_eq]
  have := graph.pages
  exact ⟨rfl,by dsimp only [pageNumbersCap]; omega,
    fun xs ok => by cases ok; simpa [pageNumbers]⟩

private def inserts (m : Nat × Pages) (p : Page) : Nat × Pages :=
  (m.1+1,indexPage m.2 p)

private theorem insert_count (xs : List Page) (m : Nat × Pages) :
    xs.foldl inserts m = (m.1 + xs.length,xs.foldl indexPage m.2) := by
  induction xs generalizing m with
  | nil => rfl
  | cons p xs ih =>
    rw [List.foldl_cons,ih,List.length_cons,List.foldl_cons]
    simp only [inserts,Nat.add_right_comm m.1 1,Nat.add_assoc]

private def gatherPages (m : Pages) : List Nat → Nat × List Page
  | [] => (0,[])
  | k :: ks =>
    let rest := gatherPages m ks
    match m.get? k with
    | none => (1+rest.1,rest.2)
    | some p => (1+rest.1,p::rest.2)

private theorem gatherPages_eq (m : Pages) (ks : List Nat) :
    gatherPages m ks = (ks.length,ks.filterMap m.get?) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [gatherPages,ih,List.length_cons,List.filterMap_cons,Nat.add_comm ks.length]
    cases m.get? k <;> rfl

/-- One logical slot per insert. For each hit reserve the result list,
its reversal and the destination array. The work count includes the
length scan before reserving that array. -/
def meterOrderPages (nums : List Nat) (ps : Array Page) : StepMeter (Array Page) :=
  let byNum := ps.foldl inserts (0,∅)
  let hits := gatherPages byNum.2 nums
  let out := orderPush hits.2 (Array.mkEmpty hits.2.length)
  let work := (byNum.1 + hits.1) * (1 + ps.size) + 2*hits.2.length + out.1
  ⟨.ok out.2,work,byNum.1 + 2*hits.2.length + out.1⟩

/-- The fold and lookup counts are input lengths. The array contains
only successful lookups, in the exact production order. -/
theorem meterOrderPages_eq (nums : List Nat) (ps : Array Page) :
    let out := orderPages nums ps
    meterOrderPages nums ps = ⟨.ok out,
      (ps.size + nums.length) * (1 + ps.size) + 2*out.size + out.size,
      ps.size + 2*out.size + out.size⟩ := by
  simp only [meterOrderPages,← Array.foldl_toList,insert_count,gatherPages_eq,orderArray_eq,
    Array.length_toList,Nat.zero_add,orderPages,List.size_toArray]
  rfl

/-- A scan allowance of one entry per emitted page also covers every
intermediate table, including insertions that replace earlier pages. -/
theorem output_index_size (xs : List Page) (m : Std.HashMap Nat Page) :
    (xs.foldl (fun a p => a.insert p.number p) m).size ≤ m.size + xs.length := by
  induction xs generalizing m with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    rw [List.foldl_cons,List.length_cons]
    have le := ih (m.insert p.number p)
    have cap : (m.insert p.number p).size ≤ m.size + 1 := Std.HashMap.size_insert_le
    omega

/-- Unordered emissions are bounded by the node count. The requested
number list and all arrays of successful lookups fit the page count. -/
def orderPagesCap (L : Limits) :=
  (L.maxSegments + L.maxPages) * (1 + L.maxSegments) + L.maxSegments + 6*L.maxPages

/-- The traversal cost is bounded even with duplicate requests. -/
theorem meterOrderPages_cost (count : ps.size ≤ L.maxSegments) (size : nums.length ≤ L.maxPages) :
    (meterOrderPages nums ps).work + (meterOrderPages nums ps).alloc ≤ orderPagesCap L := by
  have length : (orderPages nums ps).size ≤ L.maxPages := by
    simpa using Nat.le_trans (orderPages_numbers nums ps).length_le size
  have scans := Nat.mul_le_mul (Nat.add_le_add count size) (Nat.add_le_add_left count 1)
  rw [meterOrderPages_eq]
  dsimp only [orderPagesCap]
  omega

/-- Distinct requests additionally ensure the output byte and page bounds. -/
theorem meterOrderPages_bound (count : ps.size ≤ L.maxSegments)
    (size : nums.length ≤ L.maxPages) (keys : nums.Nodup)
    (bytes : pageBytes ps ≤ L.maxDecodedBytes) (pages : ∀ p ∈ ps, EmittedOK L p) :
    StageBound (meterOrderPages nums ps) (.ok (orderPages nums ps)) (orderPagesCap L)
      (OutputOK L) := by
  exact ⟨by rw [meterOrderPages_eq],meterOrderPages_cost count size,
    fun _ eq => by cases eq; exact output_order size keys bytes pages⟩

/-- Both operations of the last line of decodeStructure. -/
def mOrder (g : Structure) (ps : Array Page) : StepMeter (Array Page) :=
  (meterPageNumbers g).bind fun nums => meterOrderPages nums ps

/-- Joint work and allocation budget for the final ordering pass. -/
def orderCap (L : Limits) := pageNumbersCap L + orderPagesCap L

/-- The final decoder state supplies all output assumptions apart from the
validated graph's cardinality and uniqueness facts. -/
theorem StateInv.mOrder (h : StateInv L i st) (graph : GraphFits L g)
    (idx : i ≤ L.maxSegments) (unique : (pageNumbers g).Nodup) :
    StageBound (Resources.mOrder g st.pages) (.ok (orderPages (pageNumbers g) st.pages))
      (orderCap L) (OutputOK L) := by
  have count := Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) h.buffers.size) idx
  have bytes := Nat.le_trans (Nat.le_add_right ..) h.actual.2.1
  have numbers := meterPageNumbers_bound graph
  have order := meterOrderPages_bound count (numbers.post _ rfl) unique bytes h.pages
  have first := numbers.cost
  have second := order.cost
  simp only [Resources.mOrder,StepMeter.bind,numbers.eq]
  exact ⟨order.eq,by dsimp only [orderCap]; omega,order.post⟩

end JBIG2.Resources
