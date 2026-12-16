import JBIG2Spec.RoundTrip.Start
import JBIG2Spec.RoundTrip.ValidateTrailer

/-!
# The text segment's dictionary reference (Plan §§4 C12, 5.3, T.88 7.2.4–5 and 7.3)

The text segment numbered 2 uses the retained dictionary numbered 1 on its own
page. Resolving that reference gives index 1. The text segment releases the
dictionary and is itself unretained, leaving the page open for the trailer.
-/

namespace JBIG2.Encode.RoundTrip

/-- After the text step both dictionary 1 and region 2 have become dead.
Page information is still indexed by the page number. -/
def textAux (p : Page) : Aux :=
  { dictionaryAux p with
    byNumber := (dictionaryAux p).byNumber.insert 2 2
    dead := ((dictionaryAux p).dead.insert 1).insert 2
    last := some 2 }

variable {L : Limits} {p : Page} {inp : Input} {info dict text : Segment}

private theorem resolve_dict (i d : Node) (type : text.header.type = .immediateLosslessText)
    (number : text.header.number = 2) (refs : text.header.referred = [1])
    (kind : d.type = .symbolDict) (p : Page) :
    ∃ proof, resolveRefs #[i, d] (dictionaryAux p).byNumber text text.header.referred =
      .ok ⟨text.header.referred, proof⟩ := by
  have lookup : (dictionaryAux p).byNumber.get? 1 = some 1 := by simp [dictionaryAux]
  have smaller : 1 < text.header.number := by rw [number]; decide
  have allowed : mayRefer text.header.type d.type = true := by rw [type, kind]; rfl
  rw [refs, resolveRefs, ite_eq_left smaller, lookup]
  have lt : 1 < #[i, d].size := Nat.lt_succ_self 1
  have noColour : (d.type == .colourPalette) = false := by rw [kind]; rfl
  simp only [lt, ↓reduceDIte, show #[i, d][1] = d from rfl, noColour, Bool.false_eq_true,
    ↓reduceIte, allowed, resolveRefs]
  refine ⟨?_, trivial⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  exact ⟨lt, allowed⟩

/-- Segment 2 refers to exactly the live dictionary at index 1. Both segments
are local to the same page, so the step succeeds even with strict retention. -/
theorem step_text (opt : Options) (fileOrg : Bool) (hp : pageFits L p = true)
    (hi : Describes inp info (pageInfoSeg p)) (hd : Describes inp dict (dictionarySeg p))
    (ht : Describes inp text (textSeg p)) :
    ∃ hn : NodeOk #[writerNode info, writerNode dict] (writerNode text),
      step L opt fileOrg #[writerNode info, writerNode dict] (dictionaryAux p) text =
        .ok (⟨writerNode text, rfl, hn⟩, textAux p) := by
  let nodes := #[writerNode info, writerNode dict]
  have type : text.header.type = .immediateLosslessText := by rw [ht.header]; rfl
  have page : text.header.page = p.number := by rw [ht.header]; rfl
  have number : text.header.number = 2 := by rw [ht.header]; rfl
  have refs : text.header.referred = [1] := by rw [ht.header]; rfl
  have nonEOF : text.header.type ≠ .endOfFile := by rw [type]; nofun
  have notInfo : text.header.type ≠ .pageInfo := by rw [type]; nofun
  have assoc := local_assoc hp page nonEOF
  have hdr : checkHeader opt fileOrg (dictionaryAux p) text = .ok () := by
    refine checkHeader_local opt fileOrg hp ht.source page (by rw [type]; rfl) nonEOF rfl ?_ ?_
    · simp [number, dictionaryAux, infoAux]
    · simp [number, dictionaryAux]
  have kind : (writerNode dict).type = .symbolDict := by
    change dict.header.type = _
    rw [hd.header]
    rfl
  have dictType : typeAt nodes 1 = .symbolDict := kind
  have dictAssoc : assocAt nodes 1 = .page p.number :=
    local_assoc (s := dict) hp (by rw [hd.header]; rfl) (by rw [hd.header]; nofun)
  have pages : checkRefPages nodes text (resolveAssoc text.header) text.header.referred = .ok () := by
    rw [refs, assoc, checkRefPages, dictAssoc]
    simp [assocCompatible, need, checkRefPages, bind, Except.bind]
  have inter : (if text.header.type == .extension then .ok (dictionaryAux p).usedInter
      else checkInter nodes text (dictionaryAux p).usedInter text.header.referred) =
      .ok (dictionaryAux p).usedInter := by
    rw [refs, type]
    simp only [checkInter, dictType]
    rfl
  have live : (dictionaryAux p).dead.contains 1 = false := by simp [dictionaryAux, infoAux]
  have retain : checkDead nodes text opt.deadRefs (dictionaryAux p).dead
      (text.header.referred.zipIdx.map fun (j, k) => (j, text.header.retainsReferred k)) =
      .ok ((dictionaryAux p).dead.insert 1) := by
    rw [refs]
    change checkDead _ _ _ _ [(1, text.header.retainsReferred 0)] = _
    have release : text.header.retainsReferred 0 = false := by rw [ht.header]; rfl
    simp [release, checkDead, live, releaseIndex]
  have checked : checkPage L (dictionaryAux p) text (resolveAssoc text.header) = .ok () :=
    checkPage_open assoc notInfo (by simp [dictionaryAux, infoAux]) (by simp [dictionaryAux, infoAux])
  have index := pageInfoOf_zero (nodes := nodes) (aux := dictionaryAux p)
    assoc notInfo nonEOF (by simp [dictionaryAux, infoAux]) rfl (infoNode_fields hp hi).1
  obtain ⟨ok, step⟩ := step_writer hdr (resolve_dict (writerNode info) _ type number refs kind p)
    (by rw [type, refs, List.map_cons, dictType]; rfl) pages inter retain checked index
  refine ⟨ok, ?_⟩
  rw [step]
  have keep : text.header.retainSelf = false := by rw [ht.header]; rfl
  simp only [Aux.update, writerNode, Node.type, Node.number, type, assoc, number, keep]
  rfl

/-- Consume the whole symbol body and expose the node array and state for the
optional stripe and end markers. -/
theorem loop_symbols_start (opt : Options) (fileOrg : Bool) (hp : pageFits L p = true)
    (hi : Describes inp info (pageInfoSeg p)) (hd : Describes inp dict (dictionarySeg p))
    (ht : Describes inp text (textSeg p)) (rest : List Segment) :
    ∃ valid, loop L opt fileOrg (info :: dict :: text :: rest) #[] {} valid_empty =
      loop L opt fileOrg rest #[writerNode info, writerNode dict, writerNode text]
        (textAux p) valid := by
  obtain ⟨_, start⟩ := loop_dictionary_start opt fileOrg hp hi hd (text :: rest)
  obtain ⟨_, finish⟩ := step_text opt fileOrg hp hi hd ht
  rw [start, loop_cons finish]
  exact ⟨_, rfl⟩

/-- The generic body leaves the page open and segment numbers from 2 unused. -/
theorem generic_trailerPrefix (hp : pageFits L p = true)
    (hi : Describes inp info (pageInfoSeg p)) (region : Segment) :
    TrailerPrefix p 2 #[writerNode info, writerNode region] (genericAux p) := by
  refine ⟨⟨writerNode info, rfl, infoNode_fields hp hi⟩, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · simp [genericAux, dictionaryAux, infoAux]
  · simp [genericAux, dictionaryAux, infoAux]
  · intro j hj
    simp [genericAux, dictionaryAux, infoAux, show 1 ≠ j by omega, show 0 ≠ j by omega]
  · simp [genericAux, dictionaryAux]

/-- The symbol body leaves the page open and segment numbers from 3 unused.
The trailer checks need only the first node and the updated maps. -/
theorem symbols_trailerPrefix (hp : pageFits L p = true)
    (hi : Describes inp info (pageInfoSeg p)) (dictionary region : Segment) :
    TrailerPrefix p 3 #[writerNode info, writerNode dictionary, writerNode region] (textAux p) := by
  refine ⟨⟨writerNode info, rfl, infoNode_fields hp hi⟩, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · simp [textAux, dictionaryAux, infoAux]
  · simp [textAux, dictionaryAux, infoAux]
  · intro j hj
    simp [textAux, dictionaryAux, infoAux, show 2 ≠ j by omega, show 1 ≠ j by omega,
      show 0 ≠ j by omega]
  · simp [textAux]

end JBIG2.Encode.RoundTrip
