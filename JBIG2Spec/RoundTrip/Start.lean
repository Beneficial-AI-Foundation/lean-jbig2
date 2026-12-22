import JBIG2Spec.RoundTrip.Step
import JBIG2Spec.RoundTrip.Shape

/-!
# Opening a graph for either reference encoding (Plan §§4 C12, 5.3, T.88 7.2–3)

The page information occupies node zero. Segment one is either the generic
region, which is released immediately, or the dictionary, retained for the
text region. Each theorem gives the validator's complete state after the step.
-/

namespace JBIG2.Encode.RoundTrip

/-- The single page is open. The page-information segment is already dead
for reference purposes, but the page index remains available. -/
def infoAux (p : Page) : Aux :=
  { byNumber := (∅ : Std.HashMap Nat Nat).insert 0 0
    pageInfos := (∅ : Std.HashMap Nat Nat).insert p.number 0
    pages := #[0]
    dead := (∅ : Std.HashSet Nat).insert 0
    last := some 0 }

/-- Dictionary segment 1 is retained for the text region. -/
def dictionaryAux (p : Page) : Aux :=
  { infoAux p with byNumber := (infoAux p).byNumber.insert 1 1, last := some 1 }

/-- Generic segment 1 has no subsequent users. -/
def genericAux (p : Page) : Aux :=
  { dictionaryAux p with dead := (infoAux p).dead.insert 1 }

variable {L : Limits} {p : Page} {inp : Input} {s info : Segment}

/-- A page segment of either format has a nonzero page association. -/
theorem local_assoc (hp : pageFits L p = true)
    (page : s.header.page = p.number) (nonEOF : s.header.type ≠ .endOfFile) :
    resolveAssoc s.header = .page p.number := by
  simp only [pageFits, decide_eq_true_eq] at hp
  simp [resolveAssoc, page, nonEOF, Nat.ne_of_gt hp.1]

/-- Fields needed for the page-information witness at node zero. -/
theorem infoNode_fields (hp : pageFits L p = true) (hi : Describes inp info (pageInfoSeg p)) :
    (writerNode info).type = .pageInfo ∧ (writerNode info).assoc = .page p.number := by
  constructor
  · change info.header.type = _
    rw [hi.header]
    rfl
  · exact local_assoc (s := info) hp (by rw [hi.header]; rfl) (by rw [hi.header]; nofun)

/-- Discharge the non-reference header checks of a page-local segment.
The same ordering hypothesis works for files and embedded streams. -/
theorem checkHeader_local (opt : Options) (fileOrg : Bool) {aux : Aux}
    (hp : pageFits L p = true) (source : s.source = .main)
    (page : s.header.page = p.number) (typed : s.header.type.isDefined = true)
    (nonEOF : s.header.type ≠ .endOfFile) (openFile : aux.sawEof = false)
    (fresh : aux.byNumber.contains s.header.number = false)
    (order : ∀ j, aux.last = some j → j < s.header.number) :
    checkHeader opt fileOrg aux s = .ok () := by
  simp only [pageFits, decide_eq_true_eq] at hp
  cases fileOrg <;> cases last : aux.last with
  | none =>
    simp [checkHeader, need, bind, Except.bind, typed, openFile,
      fresh, source, page, nonEOF, Nat.ne_of_gt hp.1, last]
  | some j =>
    simp [checkHeader, need, bind, Except.bind, typed, openFile,
      fresh, source, page, nonEOF, Nat.ne_of_gt hp.1, last, order j last]

/-- The page-information segment validates as node zero, under either
organization and any graph options. -/
theorem step_info (opt : Options) (fileOrg : Bool)
    (hp : pageFits L p = true) (hi : Describes inp info (pageInfoSeg p)) :
    ∃ hn : NodeOk #[] (writerNode info),
      step L opt fileOrg #[] {} info = .ok (⟨writerNode info, rfl, hn⟩, infoAux p) := by
  have type : info.header.type = .pageInfo := (infoNode_fields hp hi).1
  have assoc : resolveAssoc info.header = .page p.number := (infoNode_fields hp hi).2
  have header : checkHeader opt fileOrg {} info = .ok () := by
    apply checkHeader_local opt fileOrg hp hi.source
    · rw [hi.header]; rfl
    · rw [type]; rfl
    · rw [type]; nofun
    · rfl
    · simp
    · simp
  have page : checkPage L {} info (resolveAssoc info.header) = .ok () := by
    simp only [pageFits, decide_eq_true_eq] at hp
    simp [assoc, checkPage, type, need, bind, Except.bind, Nat.not_lt.mpr hp.2.2.1]
    rfl
  have index : (pageInfoOf #[] ({} : Aux).pageInfos info.header.type
      (resolveAssoc info.header)).1 = (writerNode info).pageInfo := by
    unfold pageInfoOf
    simp [type, writerNode]
  obtain ⟨ok, hs⟩ := step_noRefs header page index (by rw [type]; rfl)
    (by rw [hi.header]; rfl)
  refine ⟨ok, ?_⟩
  rw [hs]
  have number : info.header.number = 0 := by rw [hi.header]; rfl
  have keep : info.header.retainSelf = false := by rw [hi.header]; rfl
  simp only [Aux.update, writerNode, Node.type, Node.number, type, assoc, number, keep]
  rfl

/-- The validator reuses the open page's index for a later local segment.
The node at index zero supplies the dependent type witness. -/
theorem pageInfoOf_zero {nodes : Array Node} {aux : Aux} {i : Node}
    (assoc : resolveAssoc s.header = .page p.number)
    (notInfo : s.header.type ≠ .pageInfo) (nonEOF : s.header.type ≠ .endOfFile)
    (lookup : aux.pageInfos.get? p.number = some 0)
    (first : nodes[0]? = some i) (ty : i.type = .pageInfo) :
    (pageInfoOf nodes aux.pageInfos s.header.type (resolveAssoc s.header)).1 =
      (writerNode s).pageInfo := by
  obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp first
  unfold pageInfoOf
  simp only [assoc, notInfo, ↓reduceDIte, lookup, lt, eq, ty]
  simp [writerNode, nonEOF]

/-- An open page with an index in the map passes the page-level checks
for any later segment other than another page information segment. -/
theorem checkPage_open {aux : Aux}
    (assoc : resolveAssoc s.header = .page p.number)
    (notInfo : s.header.type ≠ .pageInfo)
    (pending : aux.ended.contains p.number = false)
    (known : aux.pageInfos.contains p.number = true) :
    checkPage L aux s (resolveAssoc s.header) = .ok () := by
  simp [checkPage, assoc, pending, known, notInfo, need, bind, Except.bind]
  exact fun _ => rfl

private theorem step_second (opt : Options) (fileOrg : Bool)
    (hp : pageFits L p = true) (hi : Describes inp info (pageInfoSeg p))
    (source : s.source = .main) (page : s.header.page = p.number)
    (number : s.header.number = 1) (empty : s.header.referred = [])
    (type : s.header.type = .symbolDict ∨ s.header.type = .immediateLosslessGeneric) :
    ∃ hn : NodeOk #[writerNode info] (writerNode s),
      step L opt fileOrg #[writerNode info] (infoAux p) s =
        .ok (⟨writerNode s, rfl, hn⟩, if s.header.retainSelf then dictionaryAux p else genericAux p) := by
  have nonEOF : s.header.type ≠ .endOfFile := by rcases type with h | h <;> rw [h] <;> nofun
  have notInfo : s.header.type ≠ .pageInfo := by rcases type with h | h <;> rw [h] <;> nofun
  have assoc := local_assoc hp page nonEOF
  have header : checkHeader opt fileOrg (infoAux p) s = .ok () := by
    refine checkHeader_local opt fileOrg hp source page ?_ nonEOF rfl ?_ ?_
    · rcases type with h | h <;> rw [h] <;> rfl
    · simp [number, infoAux]
    · simp [number, infoAux]
  have checked : checkPage L (infoAux p) s (resolveAssoc s.header) = .ok () :=
    checkPage_open assoc notInfo (by simp [infoAux]) (by simp [infoAux])
  have index := pageInfoOf_zero (nodes := #[writerNode info]) (aux := infoAux p)
    assoc notInfo nonEOF (by simp [infoAux]) rfl (infoNode_fields hp hi).1
  obtain ⟨ok, hs⟩ := step_noRefs header checked index
    (by rcases type with h | h <;> rw [h] <;> rfl) empty
  refine ⟨ok, ?_⟩
  rw [hs]
  rcases type with ht | ht <;> cases keep : s.header.retainSelf <;>
    simp only [Aux.update, writerNode, Node.type, Node.number, ht, assoc, number, keep] <;> rfl

/-- The immediate generic region is accepted as node 1 and released. -/
theorem step_generic (opt : Options) (fileOrg : Bool)
    (hp : pageFits L p = true) (hi : Describes inp info (pageInfoSeg p))
    (hs : Describes inp s (genericSeg p)) :
    ∃ hn : NodeOk #[writerNode info] (writerNode s),
      step L opt fileOrg #[writerNode info] (infoAux p) s =
        .ok (⟨writerNode s, rfl, hn⟩, genericAux p) := by
  have step := step_second opt fileOrg hp hi hs.source (by rw [hs.header]; rfl)
    (by rw [hs.header]; rfl) (by rw [hs.header]; rfl) (.inr (by rw [hs.header]; rfl))
  have keep : s.header.retainSelf = false := by rw [hs.header]; rfl
  rw [keep] at step
  exact step

/-- The dictionary is accepted as node 1 and kept alive for the text region. -/
theorem step_dictionary (opt : Options) (fileOrg : Bool)
    (hp : pageFits L p = true) (hi : Describes inp info (pageInfoSeg p))
    (hs : Describes inp s (dictionarySeg p)) :
    ∃ hn : NodeOk #[writerNode info] (writerNode s),
      step L opt fileOrg #[writerNode info] (infoAux p) s =
        .ok (⟨writerNode s, rfl, hn⟩, dictionaryAux p) := by
  have step := step_second opt fileOrg hp hi hs.source (by rw [hs.header]; rfl)
    (by rw [hs.header]; rfl) (by rw [hs.header]; rfl) (.inl (by rw [hs.header]; rfl))
  have keep : s.header.retainSelf = true := by rw [hs.header]; rfl
  rw [keep] at step
  exact step

/-- Consume page information and the generic region together, exposing
the two-element node array to the rest of the validator. -/
theorem loop_generic_start (opt : Options) (fileOrg : Bool)
    (hp : pageFits L p = true) (hi : Describes inp info (pageInfoSeg p))
    (hs : Describes inp s (genericSeg p)) (rest : List Segment) :
    ∃ valid, loop L opt fileOrg (info :: s :: rest) #[] {} valid_empty =
      loop L opt fileOrg rest #[writerNode info, writerNode s] (genericAux p) valid := by
  obtain ⟨_, first⟩ := step_info opt fileOrg hp hi
  obtain ⟨_, second⟩ := step_generic opt fileOrg hp hi hs
  erw [loop_cons first, loop_cons second]
  exact ⟨_, rfl⟩

/-- Consume page information and the dictionary together, exposing
the two-element node array to the rest of the validator. -/
theorem loop_dictionary_start (opt : Options) (fileOrg : Bool)
    (hp : pageFits L p = true) (hi : Describes inp info (pageInfoSeg p))
    (hs : Describes inp s (dictionarySeg p)) (rest : List Segment) :
    ∃ valid, loop L opt fileOrg (info :: s :: rest) #[] {} valid_empty =
      loop L opt fileOrg rest #[writerNode info, writerNode s] (dictionaryAux p) valid := by
  obtain ⟨_, first⟩ := step_info opt fileOrg hp hi
  obtain ⟨_, second⟩ := step_dictionary opt fileOrg hp hi hs
  erw [loop_cons first, loop_cons second]
  exact ⟨_, rfl⟩

end JBIG2.Encode.RoundTrip
