import JBIG2Spec.Decode.Emit

/-!
# Simulation of the control walk

Plan.md §§4–5 (C11), T.88 (08/2018) 7.1–7.4, clause 8 and Annex B.
The two remaining payload decoders are parameters on specification references.
The walk establishes their Huffman table precondition from the empty store and
the table assignment procedure, including across skipped nodes and releases.
-/

namespace JBIG2.Spec.Control

/-- The two payloads that consume symbol dictionaries and user tables. -/
structure Payloads where
  /-- Decode symbols and any retained contexts. -/
  symbolDict : Limits → Reader → List Referred → Except Error SymbolDictionary
  /-- Decode a text region. -/
  text : Limits → Reader → List Referred → Except Error (RegionInfo × Bitmap)

/-- Parse user table lines and assign codes, retaining the codes themselves. -/
def parseTable (L : Limits) (r : Reader) : Except Error (Huffman.Table × Huffman.CodedTable) := do
  let (hd, r1) ← parseCodeTableHeader r
  let (t, _) ← JBIG2.Huffman.parseUserLines L hd (BitReader.ofReader r1 .huffman)
  match Huffman.assignCodes t with
  | none => .error (Error.malformed .huffman r1.pos 53 7)
  | some cs => .ok (t, cs)

end JBIG2.Spec.Control

namespace JBIG2.Control

open Spec.HuffmanEquiv (WellCoded)

/-- Exactly the two payload agreements required by the walk, on lists whose
user tables have well-formed codes. -/
structure PayloadsSim (d : Spec.Control.Payloads) : Prop where
  /-- Dictionary agreement includes its retained contexts. -/
  symbolDict : ∀ L r rs, (∀ t ∈ Referred.tables rs, WellCoded t.codes) →
    (decodeSymbolSegment L r rs).map SymbolDictionary.toSpec =
      d.symbolDict L r (rs.map Referred.toSpec)
  /-- Text agreement includes the region placement header. -/
  text : ∀ L r rs, (∀ t ∈ Referred.tables rs, WellCoded t.codes) →
    (decodeTextSegment L r rs).map (fun x => (x.1, x.2.toSpec)) =
      d.text L r (rs.map Referred.toSpec)

/-- The production parser retains the assigned codes, with identical parser errors. -/
theorem parseTable_eq (L : Limits) (r : Reader) :
    (Huffman.parseCodeTable L r).map (fun x => (x.1, x.2.1.codes)) =
      Spec.Control.parseTable L r := by
  unfold Huffman.parseCodeTable Spec.Control.parseTable
  simp only [bind, Except.bind]
  cases parseCodeTableHeader r with
  | error => rfl
  | ok v =>
    dsimp only
    cases Huffman.parseUserLines L v.1 (BitReader.ofReader v.2 .huffman) with
    | error => rfl
    | ok u => dsimp only; cases Spec.Huffman.assignCodes u.1 <;> rfl

private theorem parseTable_valid {L : Limits} {r : Reader} {v}
    (h : Huffman.parseCodeTable L r = .ok v) : WellCoded v.2.1.codes := by
  unfold Huffman.parseCodeTable at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ha
  cases h
  exact Spec.HuffmanEquiv.assignCodes_wellCoded ha

/-- A retained value has a coding obligation only for a user table. -/
def Stored.ValidCodes : Stored → Prop
  | .table _ ft => WellCoded ft.codes
  | _ => True

/-- Every table still in the store has well-formed assigned codes. -/
def State.ValidCodes (st : State) : Prop :=
  ∀ (j p : Nat) (s : Stored), st.store[j]? = some (p, s) → s.ValidCodes

namespace State.ValidCodes

variable {st : State}

/-- No tables are available before the first node. -/
theorem initial : ({} : State).ValidCodes := by
  simp [State.ValidCodes]

private theorem release (h : st.ValidCodes) (j : Nat) : (st.release j).ValidCodes := by
  unfold State.release
  split
  · intro k p s hs
    rw [Std.HashMap.getElem?_erase] at hs
    split at hs
    · contradiction
    · exact h k p s hs
  · exact h

private theorem releasePage (h : st.ValidCodes) (q : Nat) : (st.releasePage q).ValidCodes := by
  intro k p s hs
  simp only [State.releasePage, Std.HashMap.getElem?_filter', Option.filter_eq_some_iff] at hs
  exact h k p s hs.1

private theorem releaseReferred (h : st.ValidCodes) (opt : DecodeOptions) (n : Node) :
    (Control.releaseReferred opt st n).ValidCodes := by
  unfold Control.releaseReferred
  split
  · exact h
  generalize n.refs.zipIdx = refs
  induction refs generalizing st with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · exact ih h
    · exact ih (h.release _)

private theorem put (h : st.ValidCodes) {L : Limits} {i p : Nat} {s : Stored}
    {keep : Bool} {off : Nat} {next : State} (hv : s.ValidCodes)
    (e : st.put L i p s keep off = .ok next) : next.ValidCodes := by
  cases keep with
  | false =>
    change Except.ok st = Except.ok next at e
    cases e
    exact h
  | true =>
    simp only [State.put, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure] at e
    split at e <;> try contradiction
    cases e
    intro j q t ht
    rw [Std.HashMap.getElem?_insert] at ht
    split at ht
    · cases ht
      exact hv
    · exact h.release i j q t ht

private theorem updatePage (h : st.ValidCodes) {L : Limits} {n : Node} {ps : PageState}
    {off : Nat} {next : State} (e : Control.updatePage L st n ps off = .ok next) :
    next.ValidCodes := by
  simp only [Control.updatePage, bind, Except.bind, pure, Except.pure] at e
  split at e <;> try contradiction
  cases e
  unfold State.setPage
  split <;> exact h

private theorem endPage (h : st.ValidCodes) {L : Limits} {p off : Nat} {next : State}
    (e : Control.endPage L st p off fast = .ok next) : next.ValidCodes := by
  simp only [Control.endPage, State.close, Control.emitPage, bind, Except.bind, pure,
    Except.pure] at e
  cases he : st.opened.get? p
  all_goals
    simp only [he, Option.map] at e
    repeat first | contradiction | split at e
    cases e
    first | exact h | apply releasePage; exact h

private theorem lookup (h : st.ValidCodes) {j : Nat} {s : Stored}
    (e : st.stored? j = some s) : s.ValidCodes := by
  unfold State.stored? at e
  cases he : st.store.get? j with
  | none => rw [he] at e; contradiction
  | some v =>
    rw [he] at e
    cases e
    exact h j v.1 v.2 he

/-- The invariant supplies the table precondition of either payload at the point
where its reference list has been assembled. -/
theorem inputs (h : st.ValidCodes) {n : Node} {rs : List Referred}
    (e : referredInputs st n = .ok rs) : ∀ t ∈ Referred.tables rs, WellCoded t.codes := by
  unfold referredInputs at e
  generalize n.refs.zip n.seg.header.referred = refs at e
  induction refs generalizing rs with
  | nil =>
    cases e
    simp [Referred.tables]
  | cons x xs ih =>
    obtain ⟨j, num⟩ := x
    rw [List.mapM_cons] at e
    simp only [bind, Except.bind, pure, Except.pure] at e
    cases hj : st.stored? j with
    | none => rw [hj] at e; contradiction
    | some s =>
      rw [hj] at e
      have hv := h.lookup hj
      cases s with
      | region | patterns => contradiction
      | dict | table =>
        dsimp only at e
        split at e <;> try contradiction
        rename_i he
        cases e
        have ht := ih he
        simp only [Referred.tables, List.filterMap_cons] at ht ⊢
        first
        | exact ht
        | simp only [List.mem_cons]
          rintro t (rfl | hm)
          · exact hv
          · exact ht t hm

end State.ValidCodes
end JBIG2.Control

namespace JBIG2.Spec.Control

open JBIG2.Control (pageOf keeps packedBytes)

/-- The result of one step: go on with the new state, or stop (end of file). -/
inductive Next where
  /-- Continue with this state. -/
  | cont (st : State)
  /-- Stop after an end-of-file segment, with this state. -/
  | stop (st : State)

/-- One step of the control procedure: applies node `n`, at index `i`, to the
state. -/
def step (d : Payloads) (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State)
    (i : Nat) (n : Node) : Except Error Next := do
  let r ← Input.dataReader inp n.seg
  let off := n.seg.dataStart
  let L := L.forSegment n.seg.dataLen
  match n.type with
  | .pageInfo =>
    let (pi, _) ← parsePageInfo L (r.withStage .page)
    if pi.height ≠ unknownPageHeight then
      L.check .decodedBytes (st.decoded + st.buffered + packedBytes pi.width pi.height)
        .page off
    let ps ← PageState.new L pi off
    pure (.cont (st.openNew (pageOf n) i ps))
  | .immediateGeneric | .immediateLosslessGeneric =>
    let ps ← openPage st n
    let (ri, b) ← decodeGenericSegment L r n.seg.header.dataLength.isNone
    let ps ← PageState.placeRegion ps ri b off opt.lenientOp
    pure (.cont (← updatePage L st n ps off))
  | .intermediateGeneric =>
    let _ ← openPage st n
    let (ri, b) ← decodeGenericSegment L r n.seg.header.dataLength.isNone
    pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
  | .intermediateRefine | .immediateRefine | .immediateLosslessRefine =>
    let ps ← openPage st n
    let ref ← refineReference st n ps.bitmap (ps.unknownHeight && ps.defaultPixel)
    let (ri, b) ← decodeRefineSegment L r ref opt.lenientRefine
    -- the referred intermediate region is consumed (7.3.1: referred to only once)
    let st := match n.refs with
      | j :: _ => st.release j
      | [] => st
    if n.type == .intermediateRefine then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← PageState.placeRegion ps ri b off (opt.lenientOp || n.refs.isEmpty)
      pure (.cont (← updatePage L st n ps off))
  | .symbolDict =>
    let refs ← referredInputs st n
    let d ← d.symbolDict L r refs
    pure (.cont (← st.put L i (pageOf n) (.dict d) (keeps opt n) off))
  | .intermediateText | .immediateText | .immediateLosslessText =>
    let ps ← openPage st n
    let refs ← referredInputs st n
    let (ri, b) ← d.text L r refs
    if n.type == .intermediateText then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← PageState.placeRegion ps ri b off opt.lenientOp
      pure (.cont (← updatePage L st n ps off))
  | .patternDict =>
    let d ← decodePatternDictSegment L r
    pure (.cont (← st.put L i (pageOf n) (.patterns d) (keeps opt n) off))
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone =>
    let ps ← openPage st n
    let pd ← referredPatterns st n
    let (ri, b) ← decodeHalftoneSegment L r pd
    if n.type == .intermediateHalftone then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← PageState.placeRegion ps ri b off opt.lenientOp
      pure (.cont (← updatePage L st n ps off))
  | .tables =>
    let (t, ft) ← parseTable L r
    pure (.cont (← st.put L i (pageOf n) (.table t ft) (keeps opt n) off))
  | .endOfStripe =>
    let ps ← openPage st n
    let (e, _) ← parseEndOfStripe (r.withStage .page)
    let ps ← PageState.endOfStripe ps e.endRow off
    pure (.cont (← updatePage L st n ps off))
  | .endOfPage =>
    let _ ← openPage st n
    let _ ← parseEndOfPage (r.withStage .page)
    pure (.cont (← endPage L st (pageOf n) off))
  | .endOfFile =>
    let _ ← parseEndOfFile r
    pure (.stop st)
  | .profiles =>
    let _ ← parseProfiles r
    pure (.cont st)
  | .extension =>
    let _ ← parseExtension r
    pure (.cont st)
  | t => throw (Error.unsupported .segment n.seg.headerStart t.toCode n.number)

/-- Traverse nodes in stream order. A skipped node still releases references,
while the first end-of-file segment stops traversal. Check the retained
results and open buffers together after a continued step releases references. -/
def walk (d : Payloads) (L : Limits) (opt : DecodeOptions) (inp : Input) : List Node → Nat → State →
    Except Error State
  | [], _, st => .ok st
  | n :: rest, i, st =>
    if opt.pages.decodes (pageOf n) then
      match step d L opt inp st i n with
      | .error e => .error e
      | .ok (.stop st') => .ok st'
      | .ok (.cont st') =>
        let next := releaseReferred opt st' n
        match L.check .retainedBytes (next.retained + next.buffered) .page n.seg.dataStart with
        | .error e => .error e
        | .ok _ => walk d L opt inp rest (i + 1) next
    else walk d L opt inp rest (i + 1) (releaseReferred opt st n)

end JBIG2.Spec.Control

namespace JBIG2.Control

/-- Abstract either outcome without changing the stop decision. -/
def Next.toSpec : Next → Spec.Control.Next
  | .cont st => .cont st.toSpec
  | .stop st => .stop st.toSpec

/-- Both outcomes carry a store with valid assigned codes. -/
def Next.ValidCodes : Next → Prop
  | .cont st | .stop st => st.ValidCodes

/-- A step preserves the complete result, including the first error, and
re-establishes the coding invariant on success. -/
def StepSim (x : Except Error Next) (y : Except Error Spec.Control.Next) : Prop :=
  x.map Next.toSpec = y ∧ ∀ a, x = .ok a → a.ValidCodes

private theorem bind_map {α β : Type} {x : Except Error α} {y : Except Error β}
    {f : α → β} {k : α → Except Error Next} {l : β → Except Error Spec.Control.Next}
    (eq : x.map f = y) (h : ∀ a, x = .ok a → StepSim (k a) (l (f a))) :
    StepSim (x >>= k) (y >>= l) := by
  subst y
  cases x with
  | error => exact ⟨rfl, fun _ e => nomatch e⟩
  | ok a => exact h a rfl

private theorem bind_same {α : Type} {x : Except Error α}
    {k : α → Except Error Next} {l : α → Except Error Spec.Control.Next}
    (h : ∀ a, StepSim (k a) (l a)) : StepSim (x >>= k) (x >>= l) := by
  cases x with
  | error => exact ⟨rfl, fun _ e => nomatch e⟩
  | ok a => exact h a

private theorem cont {st : State} (h : st.ValidCodes) :
    StepSim (.ok (.cont st)) (.ok (.cont st.toSpec)) :=
  ⟨rfl, by intro a e; cases e; exact h⟩

private theorem put_cont {st : State} (h : st.ValidCodes)
    {L : Limits} {i p : Nat} {s : Stored} {keep : Bool} {off : Nat}
    (hv : s.ValidCodes) :
    StepSim (do pure (.cont (← st.put L i p s keep off)))
      (do pure (.cont (← st.toSpec.put L i p s.toSpec keep off))) := by
  apply bind_map (State.toSpec_put L st i p s keep off)
  intro _ e
  exact cont (h.put hv e)

private theorem update_cont {st : State} (h : st.ValidCodes)
    {L : Limits} {n : Node} {ps : PageState} {off : Nat} :
    StepSim (do pure (.cont (← updatePage L st n ps off)))
      (do pure (.cont (← Spec.Control.updatePage L st.toSpec n ps.toSpec off))) := by
  apply bind_map (toSpec_updatePage L st n ps off)
  intro _ e
  exact cont (h.updatePage e)

private theorem place_cont {st : State} (h : st.ValidCodes)
    {L : Limits} {n : Node} {ps : PageState} {off : Nat} {ri : RegionInfo} {b : Bitmap}
    {lenient : Bool} :
    StepSim (do
        let ps ← ps.placeRegion ri b off lenient
        pure (.cont (← updatePage L st n ps off)))
      (do
        let ps ← ps.toSpec.placeRegion ri b.toSpec off lenient
        pure (.cont (← Spec.Control.updatePage L st.toSpec n ps off))) := by
  apply bind_map (PageState.toSpec_placeRegion ps ri b off lenient)
  intro _ _
  exact update_cont h

/-- One segment visit agrees under the two remaining payload hypotheses. -/
theorem step_sim {d : Spec.Control.Payloads} (hd : PayloadsSim d) (L : Limits)
    (opt : DecodeOptions) (inp : Input) (st : State) (i : Nat) (n : Node)
    (h : st.ValidCodes) :
    StepSim (step L opt inp st i n fast) (Spec.Control.step d L opt inp st.toSpec i n) := by
  unfold step Spec.Control.step
  apply bind_same
  intro r
  dsimp only [fast]
  cases n.type with
  | pageInfo =>
    apply bind_same
    rintro ⟨pi, _⟩
    split
    · apply bind_same
      intro _
      apply bind_map (PageState.toSpec_new _ _ _)
      intro ps _
      rw [← State.toSpec_openNew]
      exact cont (st := st.openNew (pageOf n) i ps) h
    · apply bind_map (PageState.toSpec_new _ _ _)
      intro ps _
      rw [← State.toSpec_openNew]
      exact cont (st := st.openNew (pageOf n) i ps) h
  | immediateGeneric | immediateLosslessGeneric | intermediateGeneric =>
    apply bind_map (toSpec_openPage st n)
    intro ps _
    apply bind_map (Spec.decodeGenericSegment_eq _ _ _)
    rintro ⟨ri, b⟩ _
    first | exact place_cont h | exact put_cont h trivial
  | symbolDict =>
    apply bind_map (toSpec_referredInputs st n)
    intro rs he
    apply bind_map (hd.symbolDict _ _ rs (h.inputs he))
    intro _ _
    exact put_cont h trivial
  | intermediateText | immediateText | immediateLosslessText =>
    apply bind_map (toSpec_openPage st n)
    intro ps _
    apply bind_map (toSpec_referredInputs st n)
    intro rs he
    apply bind_map (hd.text _ _ rs (h.inputs he))
    rintro ⟨ri, b⟩ _
    first | exact place_cont h | exact put_cont h trivial
  | patternDict =>
    apply bind_map (Spec.decodePatternDictSegment_eq _ _)
    intro _ _
    exact put_cont h trivial
  | intermediateHalftone | immediateHalftone | immediateLosslessHalftone =>
    apply bind_map (toSpec_openPage st n)
    intro ps _
    apply bind_map (toSpec_referredPatterns st n)
    intro pd _
    apply bind_map (Spec.decodeHalftoneSegment_eq _ _ pd)
    rintro ⟨ri, b⟩ _
    first | exact place_cont h | exact put_cont h trivial
  | intermediateRefine | immediateRefine | immediateLosslessRefine =>
    apply bind_map (toSpec_openPage st n)
    intro ps _
    apply bind_map (toSpec_refineReference st n ps.bitmap (ps.unknownHeight && ps.defaultPixel))
    intro ref _
    apply bind_map (Spec.decodeRefineSegment_eq _ _ ref _)
    rintro ⟨ri, b⟩ _
    cases n.refs with
    | nil => first | exact place_cont h | exact put_cont h trivial
    | cons j _ =>
      simp only [← State.toSpec_release]
      first | exact place_cont (h.release j) | exact put_cont (h.release j) trivial
  | tables =>
    apply bind_map (parseTable_eq _ _)
    intro v hv
    exact put_cont h (parseTable_valid hv)
  | endOfStripe =>
    apply bind_map (toSpec_openPage st n)
    intro ps _
    apply bind_same
    rintro ⟨e, _⟩
    apply bind_map (PageState.toSpec_endOfStripe _ _ _)
    intro _ _
    exact update_cont h
  | endOfPage =>
    apply bind_map (toSpec_openPage st n)
    intro _ _
    apply bind_same
    intro _
    apply bind_map (toSpec_endPage _ _ _ _)
    intro _ he
    exact cont (h.endPage he)
  | endOfFile =>
    apply bind_same
    intro _
    exact ⟨rfl, by intro a e; cases e; exact h⟩
  | profiles | extension =>
    apply bind_same
    intro _
    exact cont h
  | colourPalette | reserved => exact ⟨rfl, fun _ e => nomatch e⟩

/-- The walk starting with any certified store agrees on the final state or
the full first error. This includes skipped pages and early end of file. -/
theorem walkWith_sim {d : Spec.Control.Payloads} (hd : PayloadsSim d) (L : Limits)
    (opt : DecodeOptions) (inp : Input) (nodes : List Node) (i : Nat) (st : State)
    (h : st.ValidCodes) :
    (walkWith fast L opt inp nodes i st).map State.toSpec =
      Spec.Control.walk d L opt inp nodes i st.toSpec := by
  induction nodes generalizing i st with
  | nil => rfl
  | cons n rest ih =>
    rw [walkWith, Spec.Control.walk]
    split
    · obtain ⟨he, hv⟩ := step_sim hd L opt inp st i n h
      rw [← he]
      cases e : step L opt inp st i n fast with
      | error => rfl
      | ok a =>
        have ha := hv a e
        cases a with
        | stop => rfl
        | cont s =>
          have hs : s.ValidCodes := ha
          simp only [Except.map, Next.toSpec, ← toSpec_releaseReferred]
          let next := releaseReferred opt s n
          rw [show next.toSpec.retained = next.retained from rfl,
            show next.toSpec.buffered = next.buffered from rfl]
          cases hc : L.check .retainedBytes (next.retained + next.buffered) .page n.seg.dataStart with
          | error => rfl
          | ok => exact ih _ _ (hs.releaseReferred opt n)
    · rw [← toSpec_releaseReferred]
      exact ih _ _ (h.releaseReferred opt n)

/-- The production walk from the empty state requires no assumptions on the
stream, reference graph, table contents or page selection. -/
theorem walk_sim {d : Spec.Control.Payloads} (hd : PayloadsSim d) (L : Limits)
    (opt : DecodeOptions) (inp : Input) (nodes : List Node) :
    (walk L opt inp nodes 0 {}).map State.toSpec = Spec.Control.walk d L opt inp nodes 0 {} := by
  simpa only [walk, State.toSpec_empty] using
    walkWith_sim hd L opt inp nodes 0 {} State.ValidCodes.initial

end JBIG2.Control
