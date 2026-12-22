import JBIG2.Recovery

/-!
# Conservativity of local recovery (Plan.md §4 S5, §7, T.88 7.1, 7.2.4 and Annex D)

Induction on the validated segment list shows that every successful strict
walk preserves the complete state and adds no diagnostics. The two public
results therefore keep the original page metadata and packed bytes.
-/

namespace JBIG2

open Control

/-- Resource refusals and unsupported features cannot be skipped. -/
theorem Recovery.localFailure_fatal (inp : Input) (n : Node) (e : Error)
    (h : e.kind = .unsupported ∨ ∃ k, e.kind = .limitExceeded k) :
    Recovery.localFailure inp n e = false := by
  rcases h with h | ⟨k, h⟩ <;> simp [Recovery.localFailure, h]

private theorem walk_ok (L : Limits) (opt : DecodeOptions) (inp : Input)
    (ns : List Node) (i : Nat) (st out : State)
    (h : walkWith fast L opt inp ns i st = .ok out) :
    Recovery.walk L opt inp ns i st #[] (Nat.zero_le _) = .ok ⟨out, #[], Nat.zero_le _⟩ := by
  induction ns generalizing i st with
  | nil => simp only [walkWith, Except.ok.injEq] at h; subst out; rfl
  | cons n rest ih =>
    simp only [walkWith, Recovery.walk] at h ⊢
    split at h
    · rename_i selected
      rw [ite_eq_left selected]
      cases ht : Control.step L opt inp st i n fast with
      | error e => rw [ht] at h; contradiction
      | ok next =>
        rw [ht] at h
        cases next with
        | stop done => simp only [Except.ok.injEq] at h; subst out; rfl
        | cont st' =>
          let next := releaseReferred opt st' n
          dsimp only at h ⊢
          cases hc : L.check .retainedBytes (next.retained + next.buffered) .page n.seg.dataStart with
          | error e => rw [hc] at h; contradiction
          | ok u => rw [hc] at h; exact ih _ _ h
    · rename_i skipped
      rw [ite_eq_right skipped]
      exact ih _ _ h

private theorem structure_ok (L : Limits) (opt : DecodeOptions) (inp : Input)
    (s : Structure) (out : Array Page)
    (h : decodeStructure L opt inp s = .ok out) :
    Recovery.decodeStructure L opt inp s = .ok ⟨out, #[], Nat.zero_le _⟩ := by
  simp only [decodeStructure, Recovery.decodeStructure, bind, Except.bind,
    pure, Except.pure] at h ⊢
  split at h
  · contradiction
  · rename_i st hw
    rw [walk_ok _ _ _ _ _ _ _ hw]
    dsimp only
    split at h
    · contradiction
    · cases h
      rfl

/-- Every successful strict file decode yields exactly the same pages and
an empty issue list under recovery, including selected-page decodes. -/
theorem decodeFileRecovering_of_ok {L : Limits} {bytes : ByteArray} {pages : PageSelection}
    {ps : Array Page} (h : decodeFile L bytes { DecodeOptions.strict with pages } = .ok ps) :
    decodeFileRecovering L bytes pages = .ok ⟨ps, #[], Nat.zero_le _⟩ := by
  simp only [decodeFile, decodeFileWith, decodeFileRecovering, bind, Except.bind] at h ⊢
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact structure_ok _ _ _ _ _ h

/-- Every successful strict embedded decode yields the same page and no
diagnostics under recovery for arbitrary globals and selection. -/
theorem decodeEmbeddedRecovering_of_ok {L : Limits} {globals : Option ByteArray}
    {data : ByteArray} {pages : PageSelection} {p : Page}
    (h : decodeEmbedded L globals data { DecodeOptions.strict with pages } = .ok p) :
    decodeEmbeddedRecovering L globals data pages = .ok ⟨p, #[], Nat.zero_le _⟩ := by
  simp only [decodeEmbedded, decodeEmbeddedWith, decodeEmbeddedRecovering,
    bind, Except.bind, pure, Except.pure] at h ⊢
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hd
  rw [structure_ok _ _ _ _ _ hd]
  dsimp only
  split at h
  · rename_i hl
    rw [hl]
    cases h
    rfl
  · contradiction

end JBIG2
