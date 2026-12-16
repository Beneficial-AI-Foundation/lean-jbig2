import JBIG2.Structure

/-!
# Validator steps for reference pages (Plan §§4 C12, 5.3, T.88 7.2–3)

The writer numbers segments from zero in stream order. A resolved reference
therefore keeps its number, and the page information index is zero except
on the global EOF node. The step lemmas keep the proof required by `loop`
so successive steps compose without reasoning about equality of proofs.
-/

namespace JBIG2.Encode.RoundTrip

/-- The expected node for a parsed segment of either one-page reference stream. -/
def writerNode (s : Segment) : Node :=
  { seg := s
    assoc := resolveAssoc s.header
    refs := s.header.referred
    pageInfo := if s.header.type == .endOfFile then none else some 0 }

variable {L : Limits} {opt : Options} {fileOrg : Bool} {nodes : Array Node}
  {aux : Aux} {s : Segment}

/-- Assemble a successful validator step when segment numbers resolve to the
same indices. The two sets describe the effects of the references before the
writer's own retention bit is applied by `Aux.update`. -/
theorem step_writer {used dead : Std.HashSet Nat}
    (header : checkHeader opt fileOrg aux s = .ok ())
    (refs : ∃ proof, resolveRefs nodes aux.byNumber s s.header.referred =
      .ok ⟨s.header.referred, proof⟩)
    (count : refCountOk s.header.type (s.header.referred.map (typeAt nodes)) = true)
    (pages : checkRefPages nodes s (resolveAssoc s.header) s.header.referred = .ok ())
    (inter : (if s.header.type == .extension then .ok aux.usedInter
      else checkInter nodes s aux.usedInter s.header.referred) = .ok used)
    (retain : checkDead nodes s opt.deadRefs aux.dead
      (s.header.referred.zipIdx.map fun (j, k) => (j, s.header.retainsReferred k)) = .ok dead)
    (page : checkPage L aux s (resolveAssoc s.header) = .ok ())
    (index : (pageInfoOf nodes aux.pageInfos s.header.type (resolveAssoc s.header)).1 =
      (writerNode s).pageInfo) :
    ∃ hn : NodeOk nodes (writerNode s),
      step L opt fileOrg nodes aux s = .ok (⟨writerNode s, rfl, hn⟩,
        aux.update nodes.size (writerNode s) used dead) := by
  obtain ⟨proof, resolved⟩ := refs
  have ok : NodeOk nodes (writerNode s) := by
    refine ⟨proof, ?_⟩
    rw [← index]
    exact (pageInfoOf nodes aux.pageInfos s.header.type (resolveAssoc s.header)).2
  refine ⟨ok, ?_⟩
  by_cases ext : (s.header.type == .extension) = true <;>
    simp only [ext, Bool.false_eq_true, ↓reduceIte] at inter <;>
    simp only [step, header, resolved, bind, Except.bind, pure, Except.pure,
      count, need, Bool.false_eq_true, ↓reduceIte, pages, ext, inter, retain, page, Except.ok.injEq,
      Prod.mk.injEq, Subtype.mk.injEq] <;>
    rw [index] <;> exact ⟨rfl, rfl⟩

/-- No references means the intermediate-use and dead sets pass unchanged
to `Aux.update`. This covers page information, generic regions, dictionaries
and all three trailer types in the reference encodings. -/
theorem step_noRefs
    (header : checkHeader opt fileOrg aux s = .ok ())
    (page : checkPage L aux s (resolveAssoc s.header) = .ok ())
    (index : (pageInfoOf nodes aux.pageInfos s.header.type (resolveAssoc s.header)).1 =
      (writerNode s).pageInfo)
    (count : refCountOk s.header.type [] = true)
    (empty : s.header.referred = []) :
    ∃ hn : NodeOk nodes (writerNode s),
      step L opt fileOrg nodes aux s = .ok (⟨writerNode s, rfl, hn⟩,
        aux.update nodes.size (writerNode s) aux.usedInter aux.dead) := by
  refine step_writer header ?_ ?_ ?_ ?_ ?_ page index
  · rw [empty]
    exact ⟨by simp, rfl⟩
  · rw [empty, List.map_nil]
    exact count
  · rw [empty]
    rfl
  · rw [empty]
    split <;> rfl
  · rw [empty]
    rfl

/-- Consume one successful validator step. The tail receives precisely the
pushed node, the new auxiliary state and the validity proof from that step. -/
theorem loop_cons {n : { n : Node // n.seg = s ∧ NodeOk nodes n }} {aux' : Aux}
    (one : step L opt fileOrg nodes aux s = .ok (n, aux'))
    (rest : List Segment) (valid : Valid nodes) :
    loop L opt fileOrg (s :: rest) nodes aux valid =
      loop L opt fileOrg rest (nodes.push n.1) aux' (valid_push valid n.2.2) := by
  rw [loop, one]

end JBIG2.Encode.RoundTrip
