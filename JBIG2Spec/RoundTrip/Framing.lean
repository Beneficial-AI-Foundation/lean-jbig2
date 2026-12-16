import JBIG2Spec.RoundTrip.ReadSegment

/-!
# Framing a sequence of reference segments (Plan §§4 C12, 5.3, T.88 7.2, D.1, D.3–4)

The sequential and embedded encoders place the same segment sequence after a
file header or at the start of the main buffer. The parser keeps a range in that
buffer for each segment. `DescribesAll` gives the matching writer segment for
every range and makes the original payload available through `Input.dataReader`.
-/

namespace JBIG2.Encode.RoundTrip

/-- Header and payload assumptions needed to read one known-length segment. -/
def GoodSegment (L : Limits) (seg : File.Seg) : Prop :=
  SegmentHeader.WF seg.header ∧ SegmentHeader.WithinLimits L seg.header ∧
    seg.header.dataLength = some seg.data.length

/-- The loop stops on an EOF segment, so no further segment may follow it. -/
def EOFLast : List File.Seg → Prop
  | [] => True
  | seg :: rest => (seg.header.type = .endOfFile → rest = []) ∧ EOFLast rest

/-- Pointwise correspondence between the parsed segments and their writer records. -/
inductive DescribesAll (inp : Input) : List Segment → List File.Seg → Prop where
  /-- The parser has exhausted the sequence. -/
  | nil : DescribesAll inp [] []
  /-- One recovered header and payload followed by the remaining sequence. -/
  | cons {s seg ss segs} : Describes inp s seg → DescribesAll inp ss segs →
      DescribesAll inp (s :: ss) (seg :: segs)

/-- Recover the parsed head and the remaining correspondence from the writer list. -/
theorem DescribesAll.uncons {inp : Input} {ss : List Segment} {seg : File.Seg}
    {rest : List File.Seg} (h : DescribesAll inp ss (seg :: rest)) :
    ∃ s tail, ss = s :: tail ∧ Describes inp s seg ∧ DescribesAll inp tail rest := by
  cases h with
  | cons hd tl => exact ⟨_, _, rfl, hd, tl⟩

/-- Once the writer list is exhausted, no extra segment was parsed. -/
theorem DescribesAll.eq_nil {inp : Input} {ss : List Segment} (h : DescribesAll inp ss []) :
    ss = [] := by cases h; rfl

/-- The sequential loop appends exactly the emitted segments to any initial
accumulator. Each successful segment consumes at least 11 bytes, so the parser's
fuel of one more than the remaining byte count suffices. -/
theorem seqLoop_rd {L : Limits} {inp : Input} {segs : List File.Seg}
    {r : Reader} {fuel : Nat} {acc : Array Segment}
    (good : ∀ seg ∈ segs, GoodSegment L seg) (eof : EOFLast segs)
    (bound : acc.size + segs.length ≤ L.maxSegments)
    (buf : r.data = inp.main) (h : Rd r (segs.map File.Seg.bytes).flatten)
    (hf : r.remaining < fuel) :
    ∃ ss r', seqLoop L .main fuel r acc = .ok ((acc.toList ++ ss).toArray, r') ∧
      DescribesAll inp ss segs ∧ Rd r' [] := by
  induction segs generalizing r fuel acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      change Rd r [] at h
      exact ⟨[], r, by simp [seqLoop, rd_atEnd h], .nil, h⟩
  | cons seg rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨hw, hL, hlen⟩ := good seg (by simp)
      rw [List.map_cons, List.flatten_cons] at h
      obtain ⟨s, r', read, desc, hr, buf'⟩ := readSegment_rd hw hL hlen buf h
      obtain ⟨_, _, progress, stop, _⟩ := readSegment_spec read
      have pos := r'.pos_le
      have more : r.atEnd = false := by simp only [Reader.atEnd, decide_eq_false_iff_not]; omega
      simp only [List.length_cons] at bound
      have limit : L.check .segments (acc.size + 1) .file r.pos = .ok () := by
        simp [Limits.check, Limits.get, show acc.size + 1 ≤ L.maxSegments by omega]
      rw [seqLoop]
      simp only [more, Bool.false_eq_true, ite_false, limit, read, desc.header]
      by_cases last : seg.header.type = .endOfFile
      · have := eof.1 last
        subst rest
        exact ⟨[s], r', by simp [last, ← Array.toList_push], .cons desc .nil, hr⟩
      · have hf' : r'.remaining < fuel := by
          unfold Reader.remaining at hf ⊢
          omega
        obtain ⟨ss, endR, run, ds, done⟩ := ih (acc := acc.push s)
          (fun z hz => good z (List.mem_cons_of_mem _ hz)) eof.2
          (by rw [Array.size_push]; omega) buf' hr hf'
        refine ⟨s :: ss, endR, ?_, .cons desc ds, done⟩
        simpa [last, Array.toList_push] using run

/-- D.1 and D.4. A sequential file recovers its header, all segment headers and
their payload readers, with no trailing bytes. -/
theorem parseFile_sequential {L : Limits} {fh : JBIG2.FileHeader} {segs : List File.Seg}
    (hw : FileHeader.WF fh) (hL : FileHeader.WithinLimits L fh)
    (org : fh.organisation = .sequential)
    (good : ∀ seg ∈ segs, GoodSegment L seg) (eof : EOFLast segs)
    (bound : segs.length ≤ L.maxSegments) :
    ∃ ss, parseFile L (pack (File.sequentialFile fh segs)) = .ok ⟨some fh, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := pack (File.sequentialFile fh segs) } ss segs := by
  have h := rd_ofByteArray (File.sequentialFile fh segs) .file
  unfold File.sequentialFile at h
  obtain ⟨r, hdr, hr⟩ := Spec.SegmentRoundTrip.parseFileHeader_rd hw hL h
  have buf := (parseFileHeader_spec hdr).1.2.2.1
  obtain ⟨ss, r', run, ds, done⟩ := seqLoop_rd
    (inp := { main := pack (File.sequentialFile fh segs) }) (acc := #[])
    good eof (by simpa using bound) buf hr (Nat.lt_succ_self _)
  refine ⟨ss, ?_, ds⟩
  unfold File.sequentialFile
  rw [Nat.succ_eq_add_one] at run
  simp only [parseFile, hdr, org, readOrganised, run, rd_remaining done]
  rfl

/-- The builder's default file format has the advertised page count and a
sequential header with the extended template flag clear. -/
theorem parseFile_builder {L : Limits} {b : File.Builder} {pages : Nat}
    (fit : pages < 2^32) (lim : pages ≤ L.maxPages)
    (good : ∀ seg ∈ b.segs.toList, GoodSegment L seg) (eof : EOFLast b.segs.toList)
    (bound : b.segs.size ≤ L.maxSegments) :
    ∃ ss, parseFile L (b.file pages) =
        .ok ⟨some ⟨.sequential, false, some pages, false⟩, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := b.file pages } ss b.segs.toList := by
  apply parseFile_sequential (fh := ⟨.sequential, false, some pages, false⟩) _ _ rfl good eof
  · simpa using bound
  · intro n hn
    cases hn
    exact fit
  · intro n hn
    cases hn
    exact lim

/-- D.3. The embedded encoder writes no globals. The main stream recovers every
segment and exhausts both input buffers without a file header. -/
theorem parseEmbedded_main {L : Limits} {segs : List File.Seg}
    (good : ∀ seg ∈ segs, GoodSegment L seg) (eof : EOFLast segs)
    (bound : segs.length ≤ L.maxSegments) :
    ∃ ss, parseEmbedded L { main := pack (segs.map File.Seg.bytes).flatten } =
        .ok ⟨none, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := pack (segs.map File.Seg.bytes).flatten } ss segs := by
  obtain ⟨ss, r', run, ds, done⟩ := seqLoop_rd
    (inp := { main := pack (segs.map File.Seg.bytes).flatten }) (acc := #[])
    good eof (by simpa using bound) rfl
    (rd_ofByteArray (segs.map File.Seg.bytes).flatten .file) (Nat.lt_succ_self _)
  refine ⟨ss, ?_, ds⟩
  let rg := Reader.ofByteArray ByteArray.empty .file
  have empty : seqLoop L .globals (rg.remaining + 1) rg #[] = .ok (#[], rg) := rfl
  unfold rg at empty
  rw [Nat.succ_eq_add_one] at run
  simp only [parseEmbedded, empty, run, rd_remaining done]
  rfl

end JBIG2.Encode.RoundTrip
