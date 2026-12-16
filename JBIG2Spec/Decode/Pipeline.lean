import JBIG2Spec.Decode.Control

/-!
# End-to-end decoding with abstract segment payloads

Plan.md §§4–5 (C11), T.88 (08/2018) 7.1, clause 8 and Annex D.
The three organisations share structural parsing, validation and page selection
with the implementation. The specification walks the graph with pixel pages,
finishes any open pages and looks up the results in page-information order.
The only stage premises concern the two payloads that consume symbol dictionaries.
-/

namespace JBIG2.Spec

/-- For each requested page number, take its last emission if present.
Validated page numbers are unique. Last occurrence also describes the
implementation's behaviour for arbitrary arrays with repeated numbers. -/
def orderPages (nums : List Nat) (ps : Array Page) : Array Page :=
  let emitted := ps.toList.reverse
  (nums.filterMap fun n => emitted.find? (fun p => p.number == n)).toArray

/-- Decode one validated structure, including implicit ends of pages. -/
def decodeStructureWith (d : Control.Payloads) (L : Limits) (opt : DecodeOptions)
    (inp : Input) (s : Structure) : Except Error (Array Page) := do
  let st ← Control.walk d L opt inp s.nodes.toList 0 {}
  let st ← Control.emitAll L st 0
  pure (orderPages (pageNumbers s) st.pages)

/-- Sequential and random-access files (D.1–2). Validate the selected page
before decoding the segments of the file. -/
def decodeFileWith (d : Control.Payloads) (L : Limits) (bytes : ByteArray)
    (opt : DecodeOptions := {}) : Except Error (Array Page) := do
  let pf ← parseFile L bytes
  let s ← validate L pf opt.graph
  checkSelection s opt.pages
  decodeStructureWith d L opt { main := bytes } s

/-- Embedded organisation (D.3). Parse globals first, then validate both buffers
together in segment-number order (7.1). Preserve each segment's original offsets. -/
def decodeEmbeddedWith (d : Control.Payloads) (L : Limits) (globals : Option ByteArray)
    (data : ByteArray) (opt : DecodeOptions := {}) : Except Error Page := do
  let inp : Input := { main := data, globals := globals.getD ByteArray.empty }
  let pf ← parseEmbedded L inp
  let s ← validate L pf.orderEmbedded opt.graph
  let n ← embeddedPage opt s
  let pages ← decodeStructureWith d L { opt with pages := .only n } inp s
  match pages.toList with
  | p :: _ => pure p
  | [] => throw (Error.malformed .decode 0 0 1)

end JBIG2.Spec

namespace JBIG2

private theorem lookup_emitted (ps : List Page) (n : Nat) (m : Std.HashMap Nat Page) :
    (ps.foldl (fun acc p => acc.insert p.number p) m).get? n =
      (ps.reverse.find? (fun p => p.number == n)).or (m.get? n) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih, Std.HashMap.get?_insert, List.reverse_cons, List.find?_append,
      Option.or_assoc]
    cases he : p.number == n <;> simp [he]

/-- Page ordering agrees for every number list and every emission sequence,
including missing and repeated numbers. -/
theorem toSpec_orderPages (nums : List Nat) (ps : Array Page) :
    (orderPages nums ps).map Page.toSpec = Spec.orderPages nums (ps.map Page.toSpec) := by
  apply Array.toList_inj.mp
  simp only [orderPages, Spec.orderPages, ← Array.foldl_toList, Array.toList_map,
    List.toList_toArray, List.map_filterMap, lookup_emitted, ← List.map_reverse, List.find?_map]
  have empty (n : Nat) : (∅ : Std.HashMap Nat Page).get? n = none := by simp
  simp only [empty, Option.or_none, Function.comp_def, Page.toSpec]

variable {d : Spec.Control.Payloads}

/-- Conditional C11 for a structure, including the page metadata, every
visible pixel and the full error from the first failure. -/
theorem c11_structure_of_payloads (hd : Control.PayloadsSim d) (L : Limits)
    (opt : DecodeOptions) (inp : Input) (s : Structure) :
    (decodeStructure L opt inp s Control.fast).map (Array.map Page.toSpec) =
      Spec.decodeStructureWith d L opt inp s := by
  simp only [decodeStructure, Spec.decodeStructureWith, bind, Except.bind, pure, Except.pure,
    ← Control.walk_sim hd, Control.walk]
  cases Control.walkWith Control.fast L opt inp s.nodes.toList 0 {} with
  | error => rfl
  | ok st =>
    simp only [Except.map, ← Control.toSpec_emitAll]
    cases Control.emitAll L st 0 Control.fast with
    | error => rfl
    | ok st => exact congrArg Except.ok (toSpec_orderPages (pageNumbers s) st.pages)

/-- Conditional C11 on all file inputs, limits and options. Parsing, graph
validation and selection errors are preserved before any segment is decoded. -/
theorem c11_file_of_payloads (hd : Control.PayloadsSim d) (L : Limits) (bytes : ByteArray)
    (opt : DecodeOptions) :
    (decodeFile L bytes opt).map (Array.map Page.toSpec) = Spec.decodeFileWith d L bytes opt := by
  simp only [decodeFile, decodeFileWith, Spec.decodeFileWith,
    show Control.fast.validate = @validate from rfl, bind, Except.bind]
  cases parseFile L bytes with
  | error => rfl
  | ok pf =>
    dsimp only
    cases validate L pf opt.graph with
    | error => rfl
    | ok s =>
      dsimp only
      cases checkSelection s opt.pages with
      | error => rfl
      | ok => exact c11_structure_of_payloads hd L opt { main := bytes } s

/-- Conditional C11 on every embedded image, with any optional globals and
page selection. This includes the case of no emitted page. -/
theorem c11_embedded_of_payloads (hd : Control.PayloadsSim d) (L : Limits)
    (globals : Option ByteArray) (data : ByteArray) (opt : DecodeOptions) :
    (decodeEmbedded L globals data opt).map Page.toSpec =
      Spec.decodeEmbeddedWith d L globals data opt := by
  simp only [decodeEmbedded, decodeEmbeddedWith, Spec.decodeEmbeddedWith,
    show Control.fast.validate = @validate from rfl,
    bind, Except.bind]
  generalize ({ main := data, globals := globals.getD ByteArray.empty } : Input) = inp
  cases parseEmbedded L inp with
  | error => rfl
  | ok pf =>
    dsimp only
    cases validate L pf.orderEmbedded opt.graph with
    | error => rfl
    | ok s =>
      dsimp only
      cases embeddedPage opt s with
      | error => rfl
      | ok n =>
        dsimp only
        have hs := c11_structure_of_payloads hd L { opt with pages := .only n } inp s
        rw [← hs]
        generalize decodeStructure _ _ _ _ _ = pages
        cases pages with
        | error => rfl
        | ok ps =>
          simp only [Except.map, Array.toList_map]
          cases ps.toList <;> rfl

end JBIG2
