import JBIG2.Decode
import JBIG2Spec.Resources.Graph

/-!
# Unique page numbers after validation (Plan §4 S3, T.88 7.4.8 and 8.2)

The final ordering pass fetches an emitted page once per requested number.
Show that validation never requests the same number twice. Track actual
indices through the growing node array so that neither the out-of-range
fallback nor the global association fallback of pageNumbers can occur.
-/

namespace JBIG2.Resources

variable {L : Limits} {o : Options} {fo : Bool} {a : Aux} {s : Segment}
  {ns : Array Node} {pf : ParsedFile} {g : Structure}

private def numberAt (ns : Array Node) (i : Nat) :=
  (ns[i]?.map Control.pageOf).getD 0

private structure PageIndex (ns : Array Node) (a : Aux) : Prop where
  unique : (a.pages.toList.map (numberAt ns)).Nodup
  valid : ∀ i ∈ a.pages.toList, ∃ (n : Node) (p : Nat),
    ns[i]? = some n ∧ n.type = .pageInfo ∧ n.assoc = .page p ∧
    p ≠ 0 ∧ a.pageInfos.contains p = true

private theorem PageIndex.old (h : PageIndex ns a) (x : Node) :
    a.pages.toList.map (numberAt (ns.push x)) = a.pages.toList.map (numberAt ns) := by
  apply List.map_congr_left
  intro i mem
  obtain ⟨n,_,hit,_⟩ := h.valid i mem
  have lt := (Array.getElem?_eq_some_iff.mp hit).choose
  simp [numberAt,Array.getElem?_push, Nat.ne_of_lt lt]

private theorem PageIndex.used (h : PageIndex ns a) {p : Nat}
    (hp : p ∈ a.pages.toList.map (numberAt ns)) :
    p ≠ 0 ∧ a.pageInfos.contains p = true := by
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hp
  obtain ⟨n,q,hit,_,assoc,pos,used⟩ := h.valid i mem
  simpa [numberAt,hit,Control.pageOf,assoc] using And.intro pos used

private theorem PageIndex.update (h : PageIndex ns a) (x : Node) (u d : Std.HashSet Nat)
    (fresh : (x.type == .pageInfo) = true →
      x.type = .pageInfo ∧ ∃ p, x.assoc = .page p ∧ p ≠ 0 ∧ a.pageInfos.contains p = false) :
    PageIndex (ns.push x) (a.update ns.size x u d) := by
  by_cases t : (x.type == .pageInfo) = true
  · obtain ⟨ty,p,assoc,pos,unused⟩ := fresh t
    constructor
    · simp only [Aux.update,t,↓reduceIte,Array.toList_push,List.map_append,h.old,List.map_cons,
        List.map_nil]
      refine List.nodup_append.mpr ⟨h.unique,by simp,?_⟩
      intro q mem r hr
      have used := (h.used mem).2
      simp [numberAt,Control.pageOf,assoc] at hr
      subst r
      intro eq
      rw [eq,unused] at used
      contradiction
    · simp only [Aux.update,t,↓reduceIte,Array.toList_push,List.mem_append,List.mem_singleton,
        assoc]
      intro i mem
      rcases mem with mem | rfl
      · obtain ⟨n,q,hit,info,page,nz,used⟩ := h.valid i mem
        have lt := (Array.getElem?_eq_some_iff.mp hit).choose
        exact ⟨n,q,by rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt),hit],
          info,page,nz,by simp [used]⟩
      · exact ⟨x,p,Array.getElem?_push_size,ty,assoc,pos,by simp⟩
  · constructor
    · simpa only [Aux.update,t,Bool.false_eq_true,↓reduceIte,h.old] using h.unique
    · simp only [Aux.update,t,Bool.false_eq_true,↓reduceIte]
      intro i mem
      obtain ⟨n,q,hit,info,page,nz,used⟩ := h.valid i mem
      have lt := (Array.getElem?_eq_some_iff.mp hit).choose
      exact ⟨n,q,by rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt),hit],
        info,page,nz,by cases x.assoc <;> exact used⟩

private theorem fresh_page (header : checkHeader o fo a s = .ok ())
    (page : checkPage L a s (resolveAssoc s.header) = .ok ())
    (info : (s.header.type == .pageInfo) = true) :
    s.header.type = .pageInfo ∧ ∃ p, resolveAssoc s.header = .page p ∧ p ≠ 0 ∧
      a.pageInfos.contains p = false := by
  have ty : s.header.type = .pageInfo := by
    cases h : s.header.type <;> rw [h] at info <;> first | rfl | contradiction
  have pos : s.header.page ≠ 0 := by
    intro zero
    simp only [checkHeader,SegmentType.needsPage,info,Bool.or_true,Bool.true_or,zero,
      beq_self_eq_true,Bool.not_true,bne_self_eq_false,Bool.false_or,need,
      Bool.false_eq_true,↓reduceIte,bind,Except.bind] at header
    repeat' first | contradiction | split at header
  have assoc : resolveAssoc s.header = .page s.header.page := by
    simp [resolveAssoc,ty,pos,show (SegmentType.pageInfo == .endOfFile) = false from rfl]
  refine ⟨ty,_,assoc,pos,?_⟩
  cases used : a.pageInfos.contains s.header.page
  · rfl
  simp only [checkPage,assoc,info,↓reduceIte,used,Bool.not_true,need,Bool.false_eq_true,
    bind,Except.bind] at page
  split at page <;> contradiction

private theorem PageIndex.step (h : PageIndex ns a)
    {x : {n : Node // n.seg = s ∧ NodeOk ns n}} {b : Aux}
    (ok : JBIG2.step L o fo ns a s = .ok (x,b)) : PageIndex (ns.push x.1) b := by
  unfold JBIG2.step at ok
  split at ok
  · cases ok
  rename_i header
  split at ok
  · cases ok
  dsimp only at ok
  split at ok
  · cases ok
  rename_i u d checks
  cases ok
  apply h.update
  apply fresh_page (L := L) header
  simp only [bind,Except.bind,pure,Except.pure] at checks
  repeat' first | contradiction | split at checks
  all_goals assumption

private theorem PageIndex.loop (ss : List Segment) (h : PageIndex ns a) (valid : Valid ns)
    {out : {arr : Array Node // Valid arr}} {b : Aux}
    (ok : JBIG2.loop L o fo ss ns a valid = .ok (out,b)) : PageIndex out.val b := by
  induction ss generalizing ns a with
  | nil =>
    rw [JBIG2.loop] at ok
    cases ok
    exact h
  | cons s ss ih =>
    rw [JBIG2.loop] at ok
    split at ok
    · cases ok
    · rename_i x a' step
      exact ih (h.step step) _ ok

private theorem validated_index (ok : validate L pf o = .ok g) :
    ∃ a : Aux, g.pages = a.pages ∧ PageIndex g.nodes a := by
  have success := validate_ok_iff.mp ok
  simp only [validateV] at success
  split at success
  · cases success
  rename_i nodes hv a walk
  split at success
  · cases success
  cases success
  have empty : PageIndex #[] {} := by constructor <;> simp
  exact ⟨a,rfl,PageIndex.loop _ empty valid_empty walk⟩

/-- Every stored page index is in range, designates a page information node,
and resolves to a nonzero page number. -/
theorem validate_page_index (ok : validate L pf o = .ok g) {i : Nat}
    (mem : i ∈ g.pages.toList) :
    ∃ (n : Node) (p : Nat), g.nodes[i]? = some n ∧ n.type = .pageInfo ∧
      n.assoc = .page p ∧ p ≠ 0 := by
  obtain ⟨a,eq,h⟩ := validated_index ok
  rw [eq] at mem
  obtain ⟨n,p,hit,info,assoc,pos,_⟩ := h.valid i mem
  exact ⟨n,p,hit,info,assoc,pos⟩

/-- Each number contributes at most one lookup to the final ordering pass,
for arbitrary parsed input, options and file organization. -/
theorem validate_pageNumbers_nodup (ok : validate L pf o = .ok g) :
    (pageNumbers g).Nodup := by
  obtain ⟨a,eq,h⟩ := validated_index ok
  unfold pageNumbers
  rw [eq]
  exact h.unique

/-- Neither fallback to page zero in pageNumbers is reachable. -/
theorem validate_pageNumbers_ne_zero (ok : validate L pf o = .ok g) {p : Nat}
    (mem : p ∈ pageNumbers g) : p ≠ 0 := by
  obtain ⟨a,eq,h⟩ := validated_index ok
  rw [pageNumbers,eq] at mem
  exact (h.used mem).1

/-- Standalone front end, in the form used by parseFile_graph. -/
theorem parseFile_pageNumbers_nodup {data : ByteArray}
    (ok : (parseFile L data >>= fun file => validate L file o) = .ok g) :
    (pageNumbers g).Nodup := by
  simp only [bind,Except.bind] at ok
  split at ok
  · contradiction
  · exact validate_pageNumbers_nodup ok

/-- Embedded front end after ordering the globals and main segments together. -/
theorem parseEmbedded_pageNumbers_nodup {inp : Input}
    (ok : (parseEmbedded L inp >>= fun file => validate L file.orderEmbedded o) = .ok g) :
    (pageNumbers g).Nodup := by
  simp only [bind,Except.bind] at ok
  split at ok
  · contradiction
  · exact validate_pageNumbers_nodup ok

end JBIG2.Resources
