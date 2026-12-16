import JBIG2Encode.File
import JBIG2Spec.SegmentRoundTrip

/-!
# Reading one sequential segment (Plan §§4 C12, 5.3, T.88 7.2, D.1 and D.3)

A known-length segment can occur anywhere in the main buffer. Parsing advances
past its data, while reopening the segment gives a reader restricted to just
that data. The suffix can contain further segments or be empty.
-/

namespace JBIG2.Encode.RoundTrip

/-- The parsed segment `s` describes the writer's `seg` in the main input.
Recovering a reader against the original input keeps absolute byte offsets. -/
structure Describes (inp : Input) (s : Segment) (seg : File.Seg) : Prop where
  /-- Every header field is preserved. -/
  header : s.header = seg.header
  /-- Both reference encoders write to the main stream. -/
  source : s.source = .main
  /-- The data range has the exact emitted length, including for empty data. -/
  dataLen : s.dataLen = seg.data.length
  /-- The decoder can reopen exactly the emitted data in this input. -/
  dataReader : ∃ r, inp.dataReader s = .ok r ∧ Rd r seg.data

/-- Restrict a reader at the start of a data range to the segment's payload. -/
private theorem dataReader_rd {inp : Input} {s : Segment} {r : Reader}
    {data suffix : List UInt8} (buf : r.data = inp.buffer s.source)
    (pos : s.dataStart = r.pos) (len : s.dataLen = data.length)
    (h : Rd r (data ++ suffix)) :
    ∃ sub, inp.dataReader s = .ok sub ∧ Rd sub data := by
  have fits : Segment.Fits inp s := by
    rw [Segment.Fits, pos, len, ← buf]
    apply Nat.le_trans _ r.stop_le
    rw [h.1, List.length_append, ← Nat.add_assoc]
    exact Nat.le_add_right _ _
  obtain ⟨sub, hs, start, stop, bytes⟩ := dataReader_ok fits
  refine ⟨sub, hs, ⟨by rw [stop, start, len], ?_⟩⟩
  intro i hi
  rw [bytes, ← buf, start, pos]
  have hi' : i < (data ++ suffix).length := by rw [List.length_append]; omega
  rw [h.2 i hi', List.getElem_append_left hi]

/-- Read an emitted segment with its known data length, preserving the remaining
bytes and the main buffer for the next step of the sequential loop. -/
theorem readSegment_rd {L : Limits} {inp : Input} {seg : File.Seg} {r : Reader}
    {suffix : List UInt8} (hw : SegmentHeader.WF seg.header)
    (hL : SegmentHeader.WithinLimits L seg.header)
    (hlen : seg.header.dataLength = some seg.data.length)
    (buf : r.data = inp.main) (h : Rd r (seg.bytes ++ suffix)) :
    ∃ s r', readSegment L .main r = .ok (s, r') ∧ Describes inp s seg ∧
      Rd r' suffix ∧ r'.data = inp.main := by
  rw [File.Seg.bytes, List.append_assoc] at h
  obtain ⟨r₁, e₁, h₁⟩ := Spec.SegmentRoundTrip.parseHeader_rd hw hL h
  obtain ⟨r₂, e₂, h₂⟩ := rd_skip h₁
  have buf₁ : r₁.data = inp.main := (parseHeader_spec e₁).1.2.2.1.trans buf
  have buf₂ : r₂.data = inp.main := (Reader.skip_spec e₂).2.2.1.trans buf₁
  let s : Segment := ⟨seg.header, .main, r.pos, r₁.pos, seg.data.length⟩
  refine ⟨s, r₂, ?_, ⟨rfl, rfl, rfl, ?_⟩, h₂, buf₂⟩
  · simp only [readSegment, e₁, bind, Except.bind, readData, dataLengthAt, hlen,
      e₂, pure, Except.pure, s]
  · exact dataReader_rd (s := s) buf₁ rfl rfl h₁

end JBIG2.Encode.RoundTrip
