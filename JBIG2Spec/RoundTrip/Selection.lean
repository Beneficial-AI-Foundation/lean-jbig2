import JBIG2Spec.Decode

/-!
# C12: selecting the sole page

Plan.md §§4–5, T.88 (08/2018) 7.1, 7.2.6 and Annex D.3. The embedded
entry point selects the image's page before walking the validated nodes.
If each node belongs to that page or is global, this visits exactly the
same nodes as the strict walk over all pages.
-/

namespace JBIG2.Encode.RoundTrip

open Spec.Control (State Payloads walk)
open Control (pageOf)

/-- A continued strict step can transfer its last reference's budget to an
open page. The bound is on the state after applying the retention bits. -/
theorem walk_cont {d : Payloads} {L : Limits} {inp : Input} {st next post : State}
    {i : Nat} {n : Node} (rest : List Node)
    (step : Spec.Control.step d L .strict inp st i n = .ok (.cont next))
    (release : Spec.Control.releaseReferred .strict next n = post)
    (bound : post.retained + post.buffered ≤ L.maxRetainedBytes) :
    walk d L .strict inp (n :: rest) i st = walk d L .strict inp rest (i + 1) post := by
  have check : L.check .retainedBytes (post.retained + post.buffered) .page n.seg.dataStart =
      .ok () := (Limits.check_ok_iff ..).mpr bound
  simp only [walk, step, release, check]
  rfl

variable {p : Nat}

/-- The page selection affects whether a node is visited. Once it is visited,
the same strict segment procedure and retention flags apply. -/
private theorem step_only (d : Payloads) (L : Limits) (inp : Input)
    (st : State) (i : Nat) (n : Node) :
    Spec.Control.step d L { DecodeOptions.strict with pages := .only p } inp st i n =
      Spec.Control.step d L .strict inp st i n := rfl

/-- Selecting the only page preserves the entire strict walk, including early
termination or failure, from any state and node index. -/
theorem walk_only (d : Payloads) (L : Limits) (inp : Input) {nodes : List Node}
    (h : ∀ n ∈ nodes, pageOf n = p ∨ pageOf n = 0) (i : Nat) (st : State) :
    walk d L { DecodeOptions.strict with pages := .only p } inp nodes i st =
      walk d L .strict inp nodes i st := by
  induction nodes generalizing i st with
  | nil => rfl
  | cons n rest ih =>
    have hn : (PageSelection.only p).decodes (pageOf n) = true := by
      rcases h n (List.mem_cons_self ..) with he | he <;> simp [PageSelection.decodes, he]
    have hr : ∀ m ∈ rest, pageOf m = p ∨ pageOf m = 0 :=
      fun m hm => h m (List.mem_cons_of_mem _ hm)
    rw [walk, walk, step_only]
    simp only [hn, show DecodeOptions.strict.pages.decodes (pageOf n) = true from rfl,
      ↓reduceIte]
    cases Spec.Control.step d L .strict inp st i n with
    | error => rfl
    | ok a =>
      cases a with
      | stop => rfl
      | cont s =>
        simp only [ih hr]
        rfl

/-- The embedded selection and the strict file walk decode the same structure
when every node is global or associated with the sole page. -/
theorem decodeStructure_only (L : Limits) (inp : Input) {s : Structure}
    (h : ∀ n ∈ s.nodes.toList, pageOf n = p ∨ pageOf n = 0) :
    Spec.decodeStructure L { DecodeOptions.strict with pages := .only p } inp s =
      Spec.decodeStructure L .strict inp s := by
  unfold Spec.decodeStructure Spec.decodeStructureWith
  rw [walk_only _ _ _ h]

/-- A structure with exactly one listed page selects that page in strict
embedded decoding, with no fallback for ambiguous page lists. -/
theorem embeddedPage_singleton {s : Structure} (h : pageNumbers s = [p]) :
    embeddedPage .strict s = .ok p := by
  rw [embeddedPage, h]
  rfl

/-- The specification's ordering pass preserves the only page. -/
theorem orderPages_singleton (pg : Spec.Page) :
    Spec.orderPages [pg.number] #[pg] = #[pg] := by
  simp [Spec.orderPages]

/-- The production ordering pass also preserves the only page. -/
theorem orderPages_packed_singleton (pg : Page) :
    orderPages [pg.number] #[pg] = #[pg] := by
  simp [orderPages]

end JBIG2.Encode.RoundTrip
