import JBIG2Spec.RoundTrip.Page
import JBIG2Spec.Decode.Emit
import JBIG2Spec.RoundTrip.Singleton

/-!
# C12: emitting the reference encoder's single page

Plan.md §§4–5, T.88 (08/2018) 7.4.9, clause 8 and Annex D.
The embedded stream leaves the page open until the end of the input. A
sequential file closes it explicitly. Both paths emit exactly the original
page, regardless of which segment results remain stored.
-/

namespace JBIG2.Encode.RoundTrip

open Spec.Control (State OpenPage emitPage emitAll endPage)

section Maps

variable {α : Type} {m : Std.HashMap Nat α} {k : Nat} {v : α}

/-- The first insertion into an empty map gives one entry in iteration order. -/
theorem toList_insert_empty (k : Nat) (v : α) :
    ((∅ : Std.HashMap Nat α).insert k v).toList = [(k, v)] := by
  simpa using Std.HashMap.toList_insert_perm (m := (∅ : Std.HashMap Nat α)) (k := k) (v := v)

/-- Updating the sole entry keeps the singleton iteration list. -/
theorem toList_insert_singleton (h : m.toList = [(k, v)]) (w : α) :
    (m.insert k w).toList = [(k, w)] := by
  simpa [h] using Std.HashMap.toList_insert_perm (m := m) (k := k) (v := w)

/-- The singleton iteration list suffices to recover the page by key. -/
theorem get_singleton (h : m.toList = [(k, v)]) : m.get? k = some v :=
  Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (by rw [h]; exact List.mem_singleton_self _)

/-- Closing the only entry leaves no pages for end-of-input emission. -/
theorem toList_erase_singleton (h : m.toList = [(k, v)]) :
    (m.erase k).toList = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨j, w⟩ hw
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, Std.HashMap.getElem?_erase] at hw
  split at hw
  · contradiction
  · rename_i hn
    rw [← Std.HashMap.mem_toList_iff_getElem?_eq_some, h, List.mem_singleton] at hw
    cases hw
    simp at hn

end Maps

variable {st : State} {p : Page} {L pageLimits : Limits} {i : Nat}

/-- Starting the walk with page information puts just this page in the map. -/
theorem openNew_singleton (n i : Nat) (ps : Spec.PageState) :
    (({} : State).openNew n i ps).opened.toList = [(n, ⟨n, i, ps⟩)] :=
  toList_insert_empty n _

/-- A singleton map identifies the exact state of the open page. -/
theorem page_singleton {n : Nat} {ps : Spec.PageState}
    (ho : st.opened.toList = [(n, ⟨n, i, ps⟩)]) : st.page? n = some ps := by
  rw [State.page?, get_singleton ho]
  rfl

/-- A page update preserves both the page number and its information index. -/
theorem setPage_singleton {n : Nat} {ps : Spec.PageState}
    (ho : st.opened.toList = [(n, ⟨n, i, ps⟩)]) (next : Spec.PageState) :
    (st.setPage n next).opened.toList = [(n, ⟨n, i, next⟩)] := by
  rw [State.setPage, get_singleton ho]
  exact toList_insert_singleton ho _

private theorem singleton_fold (L : Limits) (st : State) (op : OpenPage) (n off : Nat)
    (ho : st.opened.toList = [(n, op)]) :
    emitAll L st off = emitPage L { st with opened := ∅, buffered := 0 } op off := by
  unfold emitAll
  rw [← Std.HashMap.toArray_toList, ho]
  rw [show ([(n, op)].toArray.map (·.2)) = #[op] by simp]
  dsimp only
  rw [qsort_singleton, ← Array.foldlM_toList]
  simp

/-- An empty open set emits nothing. The output pages and decoded-byte
total are preserved, and the buffered-byte charge resets to zero. -/
theorem emitAll_empty (L : Limits) (off : Nat) (ho : st.opened.toList = []) :
    emitAll L st off = .ok { st with opened := ∅, buffered := 0 } := by
  unfold emitAll
  rw [← Std.HashMap.toArray_toList, ho]
  simp [Array.qsort]
  rfl

private theorem emit_final (hp : pageFits L p = true)
    (pages : st.pages = #[]) (decoded : st.decoded = 0) (off : Nat) :
    emitPage L st ⟨p.number, i, finalPage pageLimits p⟩ off =
      .ok ({ st with pages := #[p.toSpec], decoded :=
        Control.packedBytes p.bitmap.width p.bitmap.height }.releasePage p.number) := by
  have hf : (finalPage pageLimits p).finish off = .ok p.bitmap.toSpec :=
    finalPage_finish hp off
  have hd : (finalPage pageLimits p).defaultPixel = p.defaultPixel :=
    finalPage_defaultPixel (L := L) hp
  have he : L.check .decodedBytes p.bitmap.toSpec.bytes .page off = .ok () := by
    simp only [pageFits, decide_eq_true_eq] at hp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb⟩ := hp
    exact (Limits.check_ok_iff ..).mpr hb
  simp only [emitPage, hf, bind, Except.bind, pure, Except.pure, pages, decoded, Nat.zero_add,
    he, hd]
  rfl

/-- The completed control state after all open pages have been emitted. The
original store is arbitrary. Only the emitted page's results are released. -/
def emitted (st : State) (p : Page) : State :=
  { st with
    opened := ∅, buffered := 0, pages := #[p.toSpec],
    decoded := Control.packedBytes p.bitmap.width p.bitmap.height }.releasePage p.number

/-- Embedded input ends with the single page still open. Its charge uses the
original limits, regardless of the limits stored by the page information step. -/
theorem emitAll_final (hp : pageFits L p = true)
    (ho : st.opened.toList = [(p.number, ⟨p.number, i, finalPage pageLimits p⟩)])
    (pages : st.pages = #[]) (decoded : st.decoded = 0) (off : Nat) :
    emitAll L st off = .ok (emitted st p) := by
  rw [singleton_fold L st _ _ off ho]
  exact emit_final (st := { st with opened := ∅, buffered := 0 }) hp pages decoded off

/-- Explicit end of page closes the only page, accounts for its actual height
and releases its local results. No bound on the original store is needed. -/
theorem endPage_final (hp : pageFits L p = true)
    (ho : st.opened.toList = [(p.number, ⟨p.number, i, finalPage pageLimits p⟩)])
    (pages : st.pages = #[]) (decoded : st.decoded = 0) (off : Nat) :
    ∃ next, endPage (L.forSegment 0) st p.number off = .ok next ∧
      next.opened.toList = [] ∧ next.pages = #[p.toSpec] ∧
      next.decoded = Control.packedBytes p.bitmap.width p.bitmap.height ∧
      { next with opened := ∅, buffered := 0 } = emitted st p := by
  simp only [endPage, State.close, get_singleton ho, Option.map_some]
  let closed := { st with
    opened := st.opened.erase p.number,
    buffered := st.buffered - (finalPage pageLimits p).bitmap.bytes }
  rw [emit_final (st := closed) (pageFits_forSegment hp 0) pages decoded]
  exact ⟨_, rfl, toList_erase_singleton ho, rfl, rfl, rfl⟩

/-- Sequential input emits the same singleton as embedded input. The final
end-of-input pass clears the open set without emitting a duplicate. -/
theorem endPage_emitAll (hp : pageFits L p = true)
    (ho : st.opened.toList = [(p.number, ⟨p.number, i, finalPage pageLimits p⟩)])
    (pages : st.pages = #[]) (decoded : st.decoded = 0) (off last : Nat) :
    (do
      let next ← endPage (L.forSegment 0) st p.number off
      emitAll L next last) = .ok (emitted st p) := by
  obtain ⟨next, he, hn, _, _, hout⟩ := endPage_final hp ho pages decoded off
  simp only [he, bind, Except.bind, emitAll_empty L last hn, hout]

/-- The final output consists of the input page with every visible pixel
and all metadata represented in specification form. -/
theorem emitted_pages (st : State) (p : Page) : (emitted st p).pages = #[p.toSpec] := rfl

end JBIG2.Encode.RoundTrip
