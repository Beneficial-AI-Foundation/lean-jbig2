import JBIG2Spec.Decode.Stored
import JBIG2Spec.Decode.OrderedMap

/-!
# Control state and retained results

Plan.md §§4–5 (C11), T.88 (08/2018) 7.2.4 and clause 8. The specification
holds pages and retained results in pixel form. Each transition commutes
with abstraction, including the exact order of the open page array and the
retained-byte check before replacement.
-/

namespace JBIG2.Spec.Control

/-- State between two segment visits. -/
structure State where
  /-- Pages still under construction, keyed by page association. -/
  opened : Std.HashMap Nat OpenPage := ∅
  /-- Packed bytes of all open page buffers. -/
  buffered : Nat := 0
  /-- Completed pages in emission order. -/
  pages : Array Page := #[]
  /-- Packed bytes of all completed pages. -/
  decoded : Nat := 0
  /-- Retained segment results keyed by node index, with their page association. -/
  store : Std.HashMap Nat (Nat × Stored) := ∅
  /-- Bytes charged for the retained results. -/
  retained : Nat := 0

namespace State

/-- Lookup a retained segment result. -/
def stored? (st : State) (j : Nat) : Option Stored :=
  (st.store.get? j).map (·.2)

/-- Lookup a table together with its assigned codes. -/
def table? (st : State) (j : Nat) : Option (Huffman.Table × Huffman.CodedTable) :=
  match st.stored? j with
  | some (.table t codes) => some (t, codes)
  | _ => none

/-- Lookup a page under construction. -/
def page? (st : State) (p : Nat) : Option PageState :=
  (st.opened.get? p).map (·.state)

/-- Begin making up a page at its page information node. -/
def openNew (st : State) (p i : Nat) (ps : PageState) : State :=
  { st with opened := st.opened.insert p ⟨p, i, ps⟩,
            buffered := st.buffered + ps.bitmap.bytes }

/-- Replace a page buffer, retaining its original index. -/
def setPage (st : State) (p : Nat) (ps : PageState) : State :=
  match st.opened.get? p with
  | none => st
  | some op =>
    { st with opened := st.opened.insert p { op with state := ps },
              buffered := st.buffered - op.state.bitmap.bytes + ps.bitmap.bytes }

/-- Remove a page from the open set and return it for emission. -/
def close (st : State) (p : Nat) : Option (OpenPage × State) :=
  (st.opened.get? p).map fun op =>
    (op, { st with opened := st.opened.erase p, buffered := st.buffered - op.state.bitmap.bytes })

/-- End retention of a particular result if present. -/
def release (st : State) (j : Nat) : State :=
  match st.store.get? j with
  | none => st
  | some (_, s) => { st with store := st.store.erase j, retained := st.retained - s.bytes }

/-- Remove all retained segments belonging to the page being emitted. -/
def releasePage (st : State) (p : Nat) : State :=
  let gone := st.store.fold (fun acc _ (q, s) => if q == p then acc + s.bytes else acc) 0
  { st with store := st.store.filter (fun _ (q, _) => q != p), retained := st.retained - gone }

/-- A retained result must fit together with existing entries and open buffers
before any earlier result for this node is removed. -/
def put (L : Limits) (st : State) (i p : Nat) (s : Stored) (keep : Bool) (offset : Nat) :
    Except Error State := do
  if !keep then return st
  L.check .retainedBytes (st.retained + s.bytes + st.buffered) .page offset
  let st := st.release i
  pure { st with store := st.store.insert i (p, s), retained := st.retained + s.bytes }

end State
end JBIG2.Spec.Control

namespace JBIG2.Control.State

/-- Abstract all retained results and pages, keeping the accounting and iteration order. -/
def toSpec (st : State) : Spec.Control.State where
  opened := OrderedMap.map OpenPage.toSpec st.opened
  buffered := st.buffered
  pages := st.pages.map Page.toSpec
  decoded := st.decoded
  store := OrderedMap.map (fun x => (x.1, x.2.toSpec)) st.store
  retained := st.retained

/-- The empty state is related at the start of the walk. -/
theorem toSpec_empty : ({} : State).toSpec = {} := by
  simp [toSpec, OrderedMap.map_empty]

/-- The complete open-page sequence supplied to the end-of-input sort is preserved. -/
theorem toSpec_opened (st : State) :
    st.toSpec.opened.toArray.map (·.2) = (st.opened.toArray.map (·.2)).map OpenPage.toSpec := by
  simp only [toSpec, OrderedMap.map_toArray, Array.map_map, Function.comp_def]

/-- A stored result can be looked up before or after abstraction. -/
theorem toSpec_stored? (st : State) (j : Nat) :
    st.toSpec.stored? j = (st.stored? j).map Stored.toSpec := by
  simp only [Spec.Control.State.stored?, toSpec, OrderedMap.map_get?, stored?, Option.map_map,
    Function.comp_def]

/-- The table lookup preserves both the header lines and the code words. -/
theorem toSpec_table? (st : State) (j : Nat) :
    st.toSpec.table? j = (st.table? j).map (fun x => (x.1, x.2.codes)) := by
  rw [Spec.Control.State.table?, table?, toSpec_stored?]
  cases st.stored? j with
  | none => rfl
  | some s => cases s <;> rfl

/-- Page lookup commutes with abstraction. -/
theorem toSpec_page? (st : State) (p : Nat) :
    st.toSpec.page? p = (st.page? p).map PageState.toSpec := by
  simp only [Spec.Control.State.page?, toSpec, OrderedMap.map_get?, page?, Option.map_map,
    Function.comp_def, OpenPage.toSpec]

/-- Opening a page preserves its metadata and the buffer charge. -/
theorem toSpec_openNew (st : State) (p i : Nat) (ps : PageState) :
    (st.openNew p i ps).toSpec = st.toSpec.openNew p i ps.toSpec := by
  simp only [openNew, toSpec, Spec.Control.State.openNew, OrderedMap.map_insert,
    PageState.toSpec, Bitmap.toSpec_bytes, OpenPage.toSpec]

/-- Updating a page preserves its node index and the revised buffer charge. -/
theorem toSpec_setPage (st : State) (p : Nat) (ps : PageState) :
    (st.setPage p ps).toSpec = st.toSpec.setPage p ps.toSpec := by
  simp only [setPage, Spec.Control.State.setPage, toSpec, OrderedMap.map_get?]
  cases st.opened.get? p with
  | none => rfl
  | some op =>
    simp only [Option.map_some, OrderedMap.map_insert, OpenPage.toSpec, PageState.toSpec,
      Bitmap.toSpec_bytes]

/-- Both the removed page and the remaining state commute with abstraction. -/
theorem toSpec_close (st : State) (p : Nat) :
    (st.close p).map (fun x => (x.1.toSpec, x.2.toSpec)) = st.toSpec.close p := by
  simp only [close, Spec.Control.State.close, toSpec, OrderedMap.map_get?]
  cases st.opened.get? p with
  | none => rfl
  | some op =>
    simp only [Option.map_some, OrderedMap.map_erase, OpenPage.toSpec, PageState.toSpec,
      Bitmap.toSpec_bytes]

/-- Releasing a single result removes the same entry and charge. -/
theorem toSpec_release (st : State) (j : Nat) :
    (st.release j).toSpec = st.toSpec.release j := by
  simp only [release, Spec.Control.State.release, toSpec, OrderedMap.map_get?]
  cases st.store.get? j with
  | none => rfl
  | some v =>
    simp only [Option.map_some, OrderedMap.map_erase, Stored.toSpec_bytes]

/-- Page release removes exactly the same entries and byte total. -/
theorem toSpec_releasePage (st : State) (p : Nat) :
    (st.releasePage p).toSpec = st.toSpec.releasePage p := by
  have hf := OrderedMap.map_filter (fun x : Nat × Stored => (x.1, x.2.toSpec))
    st.store (fun _ x => x.1 != p)
  simp only [releasePage, Spec.Control.State.releasePage, toSpec, hf,
    Std.HashMap.fold_eq_foldl_toList, OrderedMap.map_toList, List.foldl_map,
    Stored.toSpec_bytes]

/-- Storing or discarding a result preserves the state or the full retention error. -/
theorem toSpec_put (L : Limits) (st : State) (i p : Nat) (s : Stored) (keep : Bool) (offset : Nat) :
    (st.put L i p s keep offset).map toSpec = st.toSpec.put L i p s.toSpec keep offset := by
  cases keep with
  | false => rfl
  | true =>
    simp only [put, Spec.Control.State.put, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, Stored.toSpec_bytes, ← toSpec_release]
    rw [show st.toSpec.retained = st.retained from rfl, show st.toSpec.buffered = st.buffered from rfl]
    cases L.check .retainedBytes (st.retained + s.bytes + st.buffered) .page offset with
    | error => rfl
    | ok =>
      simp only [Except.map, toSpec, OrderedMap.map_insert]

end JBIG2.Control.State
