import JBIG2Spec.RoundTrip.Framing

/-!
# Headers built by the reference writer (Plan.md §§4 C12, 5.3, T.88 7.2–7.3)

The writer normalises retention lists to the reference count before padding the
flags to the short field or to whole bytes. This gives the required field size
for any retention choices. The two page writers need only zero references or a
single reference to dictionary segment 1.
-/

namespace JBIG2.Encode.RoundTrip

variable {L : Limits} {number page : Nat} {t : SegmentType} {data : List UInt8}
  {self : Bool} {refs : List Nat} {retainRefs : List Bool}

/-- A defined segment type, representable fields and the reference-count guard
suffice to parse a writer segment with its exact known payload length. -/
theorem goodSegment_mkHeader (hn : number < 2^32) (ht : t.isDefined = true)
    (hp : page < 2^32) (hc : refs.length < 2^29)
    (hr : ∀ v ∈ refs, v < 256 ^ refWidth number)
    (hl : data.length < 0xFFFFFFFF) (hm : refs.length ≤ L.maxReferredSegments) :
    GoodSegment L
      ⟨File.mkHeader number t page refs self retainRefs (some data.length), data⟩ := by
  have hrr : ((retainRefs ++ List.replicate refs.length false).take refs.length).length =
      refs.length := by
    simp only [List.length_take, List.length_append, List.length_replicate]
    omega
  refine ⟨⟨hn, ?_, SegmentType.ofCode_toCode ht, hr, ?_, ?_, ?_, hp, ?_, ?_⟩, hm, rfl⟩
  · change t.toCode < 64
    cases t <;> first | decide | cases ht
  · simp only [File.mkHeader, decide_eq_false_iff_not]
    intro short
    refine ⟨by omega, ?_⟩
    simp only [File.retentionBits, short, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_cons, List.length_replicate, hrr]
    omega
  · simp only [File.mkHeader, decide_eq_true_eq]
    intro long
    refine ⟨hc, ?_⟩
    simp only [File.retentionBits, long, decide_true, ↓reduceIte, List.length_append,
      List.length_cons, List.length_replicate, hrr]
    omega
  · simp only [File.mkHeader, decide_eq_false_iff_not]
    omega
  · intro n h
    cases h
    exact hl
  · intro h
    cases h

/-- Page information, generic regions, dictionaries and end markers have
no references, so the reference limit can even be zero. -/
theorem goodSegment_nil (hn : number < 256) (ht : t.isDefined = true)
    (hp : page < 2^32) (hl : data.length < 0xFFFFFFFF) :
    GoodSegment L ⟨File.mkHeader number t page [] self [] (some data.length), data⟩ :=
  goodSegment_mkHeader (by omega) ht hp (by decide) (by simp) hl (Nat.zero_le _)

/-- The text region points to dictionary segment 1 and requests no further
retention of that dictionary. -/
theorem goodSegment_one (hn : number < 256) (ht : t.isDefined = true)
    (hp : page < 2^32) (hl : data.length < 0xFFFFFFFF) (hm : 1 ≤ L.maxReferredSegments) :
    GoodSegment L ⟨File.mkHeader number t page [1] self [] (some data.length), data⟩ := by
  refine goodSegment_mkHeader (by omega) ht hp (by decide) ?_ hl hm
  have h : number ≤ 256 := by omega
  simp [refWidth, h]

end JBIG2.Encode.RoundTrip
