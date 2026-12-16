import JBIG2Spec.RoundTrip.Shape
import JBIG2Spec.RoundTrip.Step

/-!
# Validating page trailers (Plan §§4 C12, 5.3, T.88 7.2–3 and 7.4.9–11)

The page information node at index zero is still open after either body. A stripe
terminator preserves that invariant. Sequential files then close the page and
end the file while embedded streams omit both markers.
-/

namespace JBIG2.Encode.RoundTrip

/-- The prefix facts used to append the trailer starting at segment number `n`. -/
structure TrailerPrefix (p : Page) (n : Nat) (nodes : Array Node) (aux : Aux) : Prop where
  /-- The unique page information node starts the stream. -/
  first : ∃ x : Node, nodes[0]? = some x ∧ x.type = .pageInfo ∧ x.assoc = .page p.number
  /-- References to the page find its first node. -/
  info : aux.pageInfos.get? p.number = some 0
  /-- Exactly one page has been announced. -/
  pages : aux.pages = #[0]
  /-- The page can receive further segments. -/
  pending : aux.ended.contains p.number = false
  /-- No end-of-file segment has occurred yet. -/
  eof : aux.sawEof = false
  /-- All numbers at and beyond the next number are unused. -/
  fresh : ∀ j, n ≤ j → aux.byNumber.contains j = false
  /-- Strict ordering is preserved by writing the next segment. -/
  order : ∀ j, aux.last = some j → j < n

variable {L : Limits} {p : Page} {n : Nat} {nodes : Array Node} {aux : Aux}
  {s : Segment} {ss : List Segment} {inp : Input} {fmt : Format}

private theorem marker_header (opt : Options) (org : Bool)
    (eof : aux.sawEof = false) (fresh : aux.byNumber.contains s.header.number = false)
    (order : ∀ j, aux.last = some j → j < s.header.number)
    (source : s.source = .main) (defined : s.header.type.isDefined = true)
    (page : (!s.header.type.needsPage || s.header.page != 0) = true)
    (global : (s.header.type != .endOfFile || s.header.page == 0) = true) :
    checkHeader opt org aux s = .ok () := by
  have main : (s.source == .main) = true := by rw [source]; rfl
  simp only [checkHeader, defined, eof, fresh, main, page, global, Bool.true_or,
    Bool.not_false, need, ↓reduceIte, bind, Except.bind]
  cases org
  · rfl
  cases h : aux.last with
  | none => rfl
  | some j => simp [order j h]

private theorem marker_assoc (hp : pageFits L p = true) (page : s.header.page = p.number)
    (kind : s.header.type = .endOfStripe ∨ s.header.type = .endOfPage) :
    (writerNode s).assoc = .page p.number := by
  simp only [pageFits, decide_eq_true_eq] at hp
  have nz : (p.number == 0) = false := by simp [Nat.ne_of_gt hp.1]
  change resolveAssoc s.header = _
  rcases kind with k | k <;> rw [resolveAssoc, k, page, nz] <;> rfl

private theorem page_marker_step (L : Limits) (opt : Options) (org : Bool)
    (hp : pageFits L p = true) (h : TrailerPrefix p n nodes aux)
    (source : s.source = .main) (num : s.header.number = n)
    (page : s.header.page = p.number) (empty : s.header.referred = [])
    (kind : s.header.type = .endOfStripe ∨ s.header.type = .endOfPage) :
    ∃ hn : NodeOk nodes (writerNode s),
      step L opt org nodes aux s = .ok (⟨writerNode s, rfl, hn⟩,
        aux.update nodes.size (writerNode s) aux.usedInter aux.dead) := by
  have assoc : resolveAssoc s.header = .page p.number := marker_assoc hp page kind
  simp only [pageFits, decide_eq_true_eq] at hp
  have nz : (p.number == 0) = false := by simp [Nat.ne_of_gt hp.1]
  have found : aux.pageInfos.contains p.number = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?]
    exact congrArg Option.isSome h.info
  refine step_noRefs ?_ ?_ ?_ ?_ empty
  · refine marker_header opt org h.eof (by rw [num]; exact h.fresh n (Nat.le_refl n))
      (by rw [num]; exact h.order) source ?_ ?_ ?_
    · rcases kind with k | k <;> rw [k] <;> rfl
    · rw [page, bne, nz]; simp
    · rcases kind with k | k <;> rw [k] <;> rfl
  · rw [assoc, checkPage]
    rcases kind with k | k <;> rw [h.pending, k, found] <;> rfl
  · obtain ⟨x, get, ty, _⟩ := h.first
    obtain ⟨lt, hx⟩ := Array.getElem?_eq_some_iff.mp get
    have info : aux.pageInfos[p.number]? = some 0 := h.info
    rw [assoc]
    rcases kind with k | k <;>
      simp [pageInfoOf, writerNode, k, info, lt, hx, ty]
  · rcases kind with k | k <;> rw [k] <;> rfl

private theorem marker_first (h : TrailerPrefix p n nodes aux) (y : Node) :
    ∃ x : Node, (nodes.push y)[0]? = some x ∧ x.type = .pageInfo ∧ x.assoc = .page p.number := by
  obtain ⟨x, hx, rest⟩ := h.first
  refine ⟨x, ?_, rest⟩
  obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp hx
  rw [Array.getElem?_push_lt lt, eq]

private theorem marker_fresh (h : TrailerPrefix p n nodes aux)
    (num : s.header.number = n) (j : Nat) (hj : n + 1 ≤ j) :
    (aux.update nodes.size (writerNode s) aux.usedInter aux.dead).byNumber.contains j =
      false := by
  change (aux.byNumber.insert s.header.number nodes.size).contains j = false
  have ne : n ≠ j := by omega
  simp [num, Std.HashMap.contains_insert, ne, h.fresh j (by omega)]

private theorem stripe_prefix (hp : pageFits L p = true) (h : TrailerPrefix p n nodes aux)
    (d : Describes inp s (endOfStripeSeg p n)) :
    TrailerPrefix p (n + 1) (nodes.push (writerNode s))
      (aux.update nodes.size (writerNode s) aux.usedInter aux.dead) := by
  have num : s.header.number = n := by rw [d.header]; rfl
  have kind : s.header.type = .endOfStripe := by rw [d.header]; rfl
  have page : s.header.page = p.number := by rw [d.header]; rfl
  have assoc := marker_assoc hp page (.inl kind)
  have ty : (writerNode s).type = .endOfStripe := kind
  refine ⟨marker_first h _, ?_, ?_, ?_, ?_, marker_fresh h num, ?_⟩
  · rw [Aux.update, assoc, ty]; exact h.info
  · rw [Aux.update, ty]; exact h.pages
  · rw [Aux.update, assoc, ty]; exact h.pending
  · rw [Aux.update, ty, h.eof]; rfl
  · intro j hj
    change some s.header.number = some j at hj
    rw [← Option.some.inj hj, num]
    exact Nat.lt_succ_self _

private def nextAux (nodes : Array Node) (aux : Aux) (s : Segment) : Aux :=
  aux.update nodes.size (writerNode s) aux.usedInter aux.dead

private theorem eof_step (opt : Options) (h : TrailerPrefix p n nodes aux)
    (d : Describes inp s (endOfPageSeg p n)) {t : Segment}
    (e : Describes inp t (endOfFileSeg (n + 1))) (L : Limits) :
    ∃ hn : NodeOk (nodes.push (writerNode s)) (writerNode t),
      step L opt true (nodes.push (writerNode s)) (nextAux nodes aux s) t =
        .ok (⟨writerNode t, rfl, hn⟩,
          nextAux (nodes.push (writerNode s)) (nextAux nodes aux s) t) := by
  have num : s.header.number = n := by rw [d.header]; rfl
  have ty : (writerNode s).type = .endOfPage := by
    change s.header.type = _; rw [d.header]; rfl
  have kind : t.header.type = .endOfFile := by rw [e.header]; rfl
  have num' : t.header.number = n + 1 := by rw [e.header]; rfl
  have page : t.header.page = 0 := by rw [e.header]; rfl
  refine step_noRefs ?_ ?_ ?_ ?_ (by rw [e.header]; rfl)
  · refine marker_header opt true ?_ ?_ ?_ e.source ?_ ?_ ?_
    · rw [nextAux, Aux.update, ty, h.eof]; rfl
    · rw [num']; exact marker_fresh h num _ (Nat.le_refl _)
    · intro j hj
      change some s.header.number = some j at hj
      rw [← Option.some.inj hj, num, num']
      exact Nat.lt_succ_self _
    · rw [kind]; rfl
    · rw [kind]; rfl
    · rw [page]; simp
  · rw [resolveAssoc, kind]; rfl
  · rw [kind, show resolveAssoc t.header = .global by rw [resolveAssoc, kind]; rfl]
    rw [show (writerNode t).pageInfo = none by rw [writerNode, e.header]; rfl]
    rfl
  · rw [kind]; rfl

private theorem closed_page (hp : pageFits L p = true)
    (h : TrailerPrefix p n nodes aux) (d : Describes inp s (endOfPageSeg p n))
    {t : Segment} (e : Describes inp t (endOfFileSeg (n + 1))) :
    let a := nodes.push (writerNode s)
    let fin := nextAux a (nextAux nodes aux s) t
    fin.pages = #[0] ∧ checkEnded (a.push (writerNode t)) fin.ended fin.pages.toList = .ok () := by
  intro a fin
  have ty : (writerNode s).type = .endOfPage := by
    change s.header.type = _; rw [d.header]; rfl
  have page : s.header.page = p.number := by rw [d.header]; rfl
  have assoc := marker_assoc hp page (.inr (show s.header.type = .endOfPage from ty))
  have eof : (writerNode t).type = .endOfFile := by
    change t.header.type = _; rw [e.header]; rfl
  have global : (writerNode t).assoc = .global := by
    rw [writerNode, e.header]; rfl
  have pages : fin.pages = #[0] := by
    unfold fin nextAux
    rw [Aux.update, eof, Aux.update, ty]
    exact h.pages
  have ended : fin.ended.contains p.number = true := by
    unfold fin nextAux
    rw [Aux.update, global, Aux.update, assoc, ty]
    change (aux.ended.insert p.number).contains p.number = true
    simp
  obtain ⟨x, hx, _, ha⟩ := marker_first h (writerNode s)
  have first : (a.push (writerNode t))[0]? = some x := by
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp hx
    rw [Array.getElem?_push_lt lt, eq]
  refine ⟨pages, ?_⟩
  rw [pages, show (#[0] : Array Nat).toList = [0] from rfl, checkEnded, first]
  simp only [ha, ended, ↓reduceIte, checkEnded]

private theorem loop_endSegs (opt : Options) (hp : pageFits L p = true)
    (desc : DescribesAll inp ss (endSegs fmt p n)) (h : TrailerPrefix p n nodes aux)
    (valid : Valid nodes) :
    ∃ result fin, loop L opt (fmt == .sequential) ss nodes aux valid = .ok (result, fin) ∧
      result.val.toList = nodes.toList ++ ss.map writerNode ∧ fin.pages = #[0] ∧
      (fmt = .sequential → checkEnded result.val fin.ended fin.pages.toList = .ok ()) := by
  cases fmt with
  | embedded =>
    have nil : ss = [] := desc.eq_nil
    subst ss
    exact ⟨⟨nodes, valid⟩, aux, rfl, by simp, h.pages, by simp⟩
  | sequential =>
    unfold endSegs at desc
    obtain ⟨s, rest, rfl, d, desc⟩ := desc.uncons
    obtain ⟨t, tail, rfl, e, desc⟩ := desc.uncons
    have nil := desc.eq_nil
    subst tail
    obtain ⟨ok, one⟩ := page_marker_step L opt true hp h d.source
      (by rw [d.header]; rfl) (by rw [d.header]; rfl) (by rw [d.header]; rfl)
      (.inr (by rw [d.header]; rfl))
    obtain ⟨ok', two⟩ := eof_step opt h d e L
    have fin := closed_page hp h d e
    refine ⟨⟨_, valid_push (valid_push valid ok) ok'⟩, _, ?_, ?_, fin.1, fun _ => fin.2⟩
    · rw [show (Format.sequential == .sequential) = true from rfl, loop_cons one]
      exact loop_cons two [] (valid_push valid ok)
    · simp

/-- Validate the optional stripe and the format-specific end markers.
The returned graph contains exactly the expected nodes in stream order.
There is one page and in sequential format its explicit end is verified. -/
theorem loop_trailers (opt : Options) (hp : pageFits L p = true)
    (desc : DescribesAll inp ss (trailers fmt p n)) (h : TrailerPrefix p n nodes aux)
    (valid : Valid nodes) :
    ∃ result fin, loop L opt (fmt == .sequential) ss nodes aux valid = .ok (result, fin) ∧
      result.val.toList = nodes.toList ++ ss.map writerNode ∧ fin.pages = #[0] ∧
      (fmt = .sequential → checkEnded result.val fin.ended fin.pages.toList = .ok ()) := by
  unfold trailers at desc
  split at desc
  · obtain ⟨s, rest, rfl, d, desc⟩ := desc.uncons
    obtain ⟨ok, one⟩ := page_marker_step L opt (fmt == .sequential) hp h d.source
      (by rw [d.header]; rfl) (by rw [d.header]; rfl) (by rw [d.header]; rfl)
      (.inl (by rw [d.header]; rfl))
    obtain ⟨result, fin, run, order, pages, ended⟩ := loop_endSegs opt hp desc
      (stripe_prefix hp h d) (valid_push valid ok)
    refine ⟨result, fin, ?_, ?_, pages, ended⟩
    · exact (loop_cons one rest valid).trans run
    · simpa using order
  · exact loop_endSegs opt hp desc h valid

end JBIG2.Encode.RoundTrip
