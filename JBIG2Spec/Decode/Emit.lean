import JBIG2Spec.Decode.State
import JBIG2Spec.Decode.Sort

/-!
# Page emission and resolution of segment references

Plan.md §§4–5 (C11), T.88 (08/2018) 7.2.4, 7.4.5, 7.4.7, 7.4.9 and clause 8.
Resolve references against retained specification values and finish pages in
page-information order. Each operation agrees on the resulting state or value
and on the full first error, including its offset and segment numbers.
-/

namespace JBIG2.Spec.Control

open JBIG2.Control (pageOf)

/-- Crop the finished page, charge its decoded size, append it to the output
and discard its retained results. -/
def emitPage (L : Limits) (st : State) (op : OpenPage) (offset : Nat) : Except Error State := do
  let b ← op.state.finish offset
  let total := st.decoded + b.bytes
  L.check .decodedBytes total .page offset
  let page : Page := ⟨op.number, op.state.info, b, op.state.defaultPixel⟩
  pure ({ st with decoded := total, pages := st.pages.push page }.releasePage op.number)

/-- An explicit end of page emits the named page if still open. -/
def endPage (L : Limits) (st : State) (p offset : Nat) : Except Error State :=
  match st.close p with
  | some (op, rest) => emitPage L rest op offset
  | none => .ok st

/-- Finish the remaining pages in page-information order at end of input. -/
def emitAll (L : Limits) (st : State) (offset : Nat) : Except Error State :=
  let ops := st.opened.toArray.map (·.2) |>.qsort (fun a b => a.index < b.index)
  ops.foldlM (fun s op => emitPage L s op offset) { st with opened := ∅, buffered := 0 }

/-- Retrieve the page associated with a node, reporting a missing page at its header. -/
def openPage (st : State) (n : Node) : Except Error PageState :=
  match st.page? (pageOf n) with
  | some ps => .ok ps
  | none => .error (Error.malformed .page n.seg.headerStart (pageOf n) 7)

/-- Check the new combined byte count of open and completed pages. -/
def updatePage (L : Limits) (st : State) (n : Node) (ps : PageState) (offset : Nat) :
    Except Error State := do
  let next := st.setPage (pageOf n) ps
  L.check .decodedBytes (next.decoded + next.buffered) .page offset
  pure next

/-- Use the first referred region, or the page buffer for a refinement without references. -/
def refineReference (st : State) (n : Node) (page : Bitmap) (fillBelow : Bool := false) :
    Except Error RefineReference :=
  match n.refs with
  | [] => .ok (.page page fillBelow)
  | j :: _ =>
    match st.stored? j with
    | some (.region ri b) => .ok (.region ri b)
    | _ => .error (Error.malformed .segment n.seg.headerStart n.number
        (n.seg.header.referred.headD 0))

/-- Gather dictionaries and tables in the order specified by the header. -/
def referredInputs (st : State) (n : Node) : Except Error (List Referred) :=
  collectInputs st.stored? n

/-- Require a retained pattern dictionary as the first reference of a halftone region. -/
def referredPatterns (st : State) (n : Node) : Except Error PatternDictionary :=
  match n.refs with
  | [] => .error (Error.malformed .segment n.seg.headerStart n.number 0)
  | j :: _ =>
    match st.stored? j with
    | some (.patterns d) => .ok d
    | _ => .error (Error.malformed .segment n.seg.headerStart n.number
        (n.seg.header.referred.headD 0))

/-- Apply the referred segments' retention bits unless dead references are allowed. -/
def releaseReferred (opt : DecodeOptions) (st : State) (n : Node) : State :=
  if opt.graph.deadRefs then st
  else
    n.refs.zipIdx.foldl
      (fun s (j, k) => if n.seg.header.retainsReferred k then s else s.release j) st

end JBIG2.Spec.Control

namespace JBIG2.Control

/-- Emission preserves the finished pixels, output order, byte totals and page release. -/
theorem toSpec_emitPage (L : Limits) (st : State) (op : OpenPage) (offset : Nat) :
    (emitPage L st op offset fast).map State.toSpec =
      Spec.Control.emitPage L st.toSpec op.toSpec offset := by
  simp only [emitPage, Spec.Control.emitPage, OpenPage.toSpec, ← PageState.toSpec_finish,
    bind, Except.bind, pure, Except.pure]
  rw [show fast.finish op.state offset = op.state.finish offset from rfl]
  cases op.state.finish offset with
  | error => rfl
  | ok b =>
    simp only [Except.map]
    rw [show st.toSpec.decoded + b.toSpec.bytes =
      st.decoded + packedBytes b.width b.height from rfl]
    cases L.check .decodedBytes (st.decoded + packedBytes b.width b.height) .page offset with
    | error => rfl
    | ok =>
      simp only [State.toSpec_releasePage]
      simp only [State.toSpec, Array.map_push]
      rfl

/-- Closing one page and emitting it agrees even when the page is already closed. -/
theorem toSpec_endPage (L : Limits) (st : State) (p offset : Nat) :
    (endPage L st p offset fast).map State.toSpec =
      Spec.Control.endPage L st.toSpec p offset := by
  rw [endPage, Spec.Control.endPage, ← State.toSpec_close]
  cases st.close p with
  | none => rfl
  | some v => exact toSpec_emitPage L v.2 v.1 offset

/-- Looking up a node's open page agrees on its contents or the missing-page error. -/
theorem toSpec_openPage (st : State) (n : Node) :
    (openPage st n).map PageState.toSpec = Spec.Control.openPage st.toSpec n := by
  rw [openPage, Spec.Control.openPage, State.toSpec_page?]
  cases st.page? (pageOf n) <;> rfl

/-- Page updates test the same total, including any growth of a striped page. -/
theorem toSpec_updatePage (L : Limits) (st : State) (n : Node) (ps : PageState) (offset : Nat) :
    (updatePage L st n ps offset).map State.toSpec =
      Spec.Control.updatePage L st.toSpec n ps.toSpec offset := by
  simp only [updatePage, Spec.Control.updatePage, ← State.toSpec_setPage,
    bind, Except.bind, pure, Except.pure]
  generalize st.setPage (pageOf n) ps = next
  rw [show next.toSpec.decoded + next.toSpec.buffered = next.decoded + next.buffered from rfl]
  cases L.check .decodedBytes (next.decoded + next.buffered) .page offset <;> rfl

/-- Refinement selects the same page or region, or fails on the same reference. -/
theorem toSpec_refineReference (st : State) (n : Node) (page : Bitmap)
    (fillBelow : Bool := false) :
    (refineReference st n page fillBelow).map RefineReference.toSpec =
      Spec.Control.refineReference st.toSpec n page.toSpec fillBelow := by
  unfold refineReference Spec.Control.refineReference
  cases n.refs with
  | nil => rfl
  | cons j _ =>
    simp only [State.toSpec_stored?]
    cases st.stored? j with
    | none => rfl
    | some s => cases s <;> rfl

/-- Resolved dictionaries and code tables agree in reference order. -/
theorem toSpec_referredInputs (st : State) (n : Node) :
    (referredInputs st n).map (List.map Referred.toSpec) =
      Spec.Control.referredInputs st.toSpec n :=
  Spec.Control.collectInputs_eq st st.toSpec.stored? st.toSpec_stored? n

/-- Pattern lookup preserves the entire dictionary or the segment error. -/
theorem toSpec_referredPatterns (st : State) (n : Node) :
    (referredPatterns st n).map PatternDictionary.toSpec =
      Spec.Control.referredPatterns st.toSpec n := by
  unfold referredPatterns Spec.Control.referredPatterns
  cases n.refs with
  | nil => rfl
  | cons j _ =>
    simp only [State.toSpec_stored?]
    cases st.stored? j with
    | none => rfl
    | some s => cases s <;> rfl

/-- Processing the retention bits preserves the complete state, including byte charges. -/
theorem toSpec_releaseReferred (opt : DecodeOptions) (st : State) (n : Node) :
    (releaseReferred opt st n).toSpec = Spec.Control.releaseReferred opt st.toSpec n := by
  unfold releaseReferred Spec.Control.releaseReferred
  split
  · rfl
  generalize n.refs.zipIdx = refs
  induction refs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · exact ih st
    · rw [← State.toSpec_release]
      exact ih _

private theorem emitList (L : Limits) (offset : Nat) (st : State) (ops : List OpenPage) :
    (ops.foldlM (fun s op => emitPage L s op offset fast) st).map State.toSpec =
      (ops.map OpenPage.toSpec).foldlM
        (fun s op => Spec.Control.emitPage L s op offset) st.toSpec := by
  induction ops generalizing st with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldlM_cons, List.map_cons, ← toSpec_emitPage, bind, Except.bind]
    cases emitPage L st op offset fast with
    | error => rfl
    | ok s => exact ih s

/-- Final emission produces the same sequence of pages or the same first error,
including when several pages are open at once. -/
theorem toSpec_emitAll (L : Limits) (st : State) (offset : Nat) :
    (emitAll L st offset fast).map State.toSpec =
      Spec.Control.emitAll L st.toSpec offset := by
  have clear : ({ st with opened := ∅, buffered := 0 } : State).toSpec =
      { st.toSpec with opened := ∅, buffered := 0 } := by
    simp only [State.toSpec, OrderedMap.map_empty]
  unfold emitAll Spec.Control.emitAll
  dsimp only
  rw [State.toSpec_opened]
  simp only [qsort_map OpenPage.toSpec, ← Array.foldlM_toList, Array.toList_map, ← clear]
  exact emitList L offset _ _

end JBIG2.Control
