import JBIG2Spec.RoundTrip.Shape
import JBIG2Spec.RoundTrip.Header

/-!
# Parsing the two reference encodings (Plan §§4 C12, 5.3, T.88 7.2 and Annex D)

Successful encoding supplies the sizes and reference limits of each segment.
The fixed numbering of the two bodies and the optional trailers supplies the
remaining header bounds. The resulting list of ranges describes the exact
writer records, using the emitted byte array as the main buffer.
-/

namespace JBIG2.Encode.RoundTrip

variable {L : Limits} {fmt : Format} {p : Page} {out : ByteArray} {segs : List File.Seg}

/-- Conditions for the sequential segment loop to consume the entire list. -/
structure Framed (L : Limits) (segs : List File.Seg) : Prop where
  /-- All headers and payload lengths can be parsed. -/
  good : ∀ s ∈ segs, GoodSegment L s
  /-- Any explicit EOF occurs last. -/
  eof : EOFLast segs
  /-- The count includes page information and the entire trailer. -/
  count : segs.length ≤ L.maxSegments

private theorem pageNumber_lt (hp : pageFits L p = true) : p.number < 2^32 := by
  simp only [pageFits, decide_eq_true_eq] at hp
  exact hp.2.1

private theorem good_endSegs {n : Nat} (hp : p.number < 2^32) (hn : n ≤ 4) :
    ∀ s ∈ endSegs fmt p n, GoodSegment L s := by
  cases fmt with
  | embedded => simp [endSegs]
  | sequential =>
    simp only [endSegs, List.forall_mem_cons]
    refine ⟨?_, ?_, by simp⟩
    · exact goodSegment_nil (number := n) (t := .endOfPage) (data := [])
        (self := false) (by omega) rfl hp (by decide)
    · exact goodSegment_nil (number := n + 1) (t := .endOfFile) (data := [])
        (page := 0) (self := false) (by omega) rfl (by decide) (by decide)

private theorem good_trailers {n : Nat} (hp : p.number < 2^32) (hn : n ≤ 3) :
    ∀ s ∈ trailers fmt p n, GoodSegment L s := by
  unfold trailers
  split
  · rw [List.forall_mem_cons]
    refine ⟨?_, good_endSegs hp (by omega)⟩
    unfold endOfStripeSeg
    apply goodSegment_nil (by omega) rfl hp
    change 4 < 0xFFFFFFFF
    decide
  · exact good_endSegs hp (by omega)

private theorem eof_trailers (fmt : Format) (p : Page) (n : Nat) :
    EOFLast (trailers fmt p n) := by
  cases fmt <;> unfold trailers <;> split <;>
    simp [endSegs, EOFLast, endOfPageSeg, endOfFileSeg, endOfStripeSeg, File.mkHeader]

/-- Every successful generic page supplies the framing obligations for its
page information, generic region and optional terminators. -/
theorem generic_framed (h : Encoded L fmt p (genericSegs fmt p) out) :
    Framed L (genericSegs fmt p) := by
  have hp := pageNumber_lt h.fits
  have hb := h.bounds
  simp only [genericSegs, List.forall_mem_cons] at hb
  refine ⟨?_, ?_, h.count⟩
  · simp only [genericSegs, List.forall_mem_cons]
    refine ⟨?_, ?_, good_trailers hp (by decide)⟩
    · unfold pageInfoSeg
      apply goodSegment_nil (by decide) rfl hp
      exact hb.1.1
    · unfold genericSeg
      apply goodSegment_nil (by decide) rfl hp
      exact hb.2.1.1
  · exact ⟨nofun, nofun, eof_trailers fmt p 2⟩

/-- The text region's one reference to dictionary 1 uses the reference bound
checked by the writer. Every other segment is independent. -/
theorem symbol_framed (h : Encoded L fmt p (symbolSegs fmt p) out) :
    Framed L (symbolSegs fmt p) := by
  have hp := pageNumber_lt h.fits
  have hb := h.bounds
  simp only [symbolSegs, List.forall_mem_cons] at hb
  refine ⟨?_, ?_, h.count⟩
  · simp only [symbolSegs, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, good_trailers hp (by decide)⟩
    · unfold pageInfoSeg
      apply goodSegment_nil (by decide) rfl hp
      exact hb.1.1
    · unfold dictionarySeg
      apply goodSegment_nil (by decide) rfl hp
      exact hb.2.1.1
    · unfold textSeg
      apply goodSegment_one (by decide) rfl hp
      · exact hb.2.2.1.1
      · exact hb.2.2.1.2
  · exact ⟨nofun, nofun, nofun, eof_trailers fmt p 3⟩

private theorem parse_file (h : Encoded L .sequential p segs out) (fr : Framed L segs) :
    ∃ ss, parseFile L out = .ok ⟨some ⟨.sequential, false, some 1, false⟩, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := out } ss segs := by
  have hp := h.fits
  simp only [pageFits, decide_eq_true_eq] at hp
  rw [h.bytes]
  apply parseFile_sequential (fh := ⟨.sequential, false, some 1, false⟩) _ _ rfl fr.good fr.eof fr.count
  · intro n hn
    cases hn
    decide
  · intro n hn
    cases hn
    exact hp.2.2.1

private theorem parse_embedded (h : Encoded L .embedded p segs out) (fr : Framed L segs) :
    ∃ ss, parseEmbedded L { main := out } = .ok ⟨none, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := out } ss segs := by
  rw [h.bytes]
  exact parseEmbedded_main fr.good fr.eof fr.count

/-- D.1. Read the emitted generic file with one declared page and no trailing data. -/
theorem parseFile_encodeGeneric (h : encodeGeneric L .sequential p = some out) :
    ∃ ss, parseFile L out = .ok ⟨some ⟨.sequential, false, some 1, false⟩, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := out } ss (genericSegs .sequential p) :=
  let enc := encodeGeneric_shape h
  parse_file enc (generic_framed enc)

/-- D.1. Read the emitted dictionary and text file with one declared page. -/
theorem parseFile_encodeSymbols (h : encodeSymbols L .sequential p = some out) :
    ∃ ss, parseFile L out = .ok ⟨some ⟨.sequential, false, some 1, false⟩, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := out } ss (symbolSegs .sequential p) :=
  let enc := (encodeSymbols_shape h).1
  parse_file enc (symbol_framed enc)

/-- D.3. Read the emitted generic PDF stream with empty globals. -/
theorem parseEmbedded_encodeGeneric (h : encodeGeneric L .embedded p = some out) :
    ∃ ss, parseEmbedded L { main := out } = .ok ⟨none, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := out } ss (genericSegs .embedded p) :=
  let enc := encodeGeneric_shape h
  parse_embedded enc (generic_framed enc)

/-- D.3. Read the emitted dictionary and text PDF stream with empty globals. -/
theorem parseEmbedded_encodeSymbols (h : encodeSymbols L .embedded p = some out) :
    ∃ ss, parseEmbedded L { main := out } = .ok ⟨none, ss.toArray, 0, 0⟩ ∧
      DescribesAll { main := out } ss (symbolSegs .embedded p) :=
  let enc := (encodeSymbols_shape h).1
  parse_embedded enc (symbol_framed enc)

end JBIG2.Encode.RoundTrip
