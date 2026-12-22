import JBIG2.TextSegment
import JBIG2Spec.HuffmanEquiv

/-!
# Symbol-ID code tables (Plan.md §§4–5 C4, C9 and C11, T.88 7.4.3.1.7, Table 32)

The specification searches a list of assigned codes and expands runs into a
list of prefix lengths. It shares the checked bit reader with segment parsing.
To distinguish a truncated match from a missing code, search against zero-padded
bits, then consume only real bits. This refines C4's failure result to equality
of the full error record and keeps the exact reader on success.
-/

namespace JBIG2.Spec

open JBIG2.Spec.Huffman (Line CodedTable maxPrefLen)
open JBIG2.Huffman (FastTable)
open HuffmanEquiv

namespace Huffman

private def window (bits : List Bool) (n : Nat) : List Bool :=
  (bits ++ List.replicate n false).take n

private def search (cs : CodedTable) (bits : List Bool) : Option (Line × List Bool) :=
  cs.find? fun x => window bits x.2.length == x.2

private def consume (l : Line) (n : Nat) (b : BitReader) :
    Except Error (Option Int × BitReader) :=
  match b.skipBits n with
  | .error e => .error e
  | .ok rest =>
    if l.kind = .oob then .ok (none, rest)
    else
      match rest.readBits l.rangeLen with
      | .error e => .error e
      | .ok (v, next) =>
        let value := if l.kind = .lower then l.rangeLow - (v : Int) else l.rangeLow + (v : Int)
        .ok (some value, next)

/-- List-based B.4 including the distinction between missing and truncated codes. -/
def decodeReader (cs : CodedTable) (b : BitReader) : Except Error (Option Int × BitReader) :=
  match search cs b.remBits with
  | some (l, code) => consume l code.length b
  | none => .error (Error.malformed .huffman (b.bpos / 8))

/-- A required integer rejects OOB at the starting offset. -/
def decodeNoOOB (cs : CodedTable) (b : BitReader) : Except Error (Int × BitReader) :=
  match decodeReader cs b with
  | .ok (some v, next) => .ok (v, next)
  | .ok (none, _) => .error (Error.malformed .huffman (b.bpos / 8) 1)
  | .error e => .error e

private theorem search_hit {cs : CodedTable} {bits : List Bool} {l : Line} {n : Nat}
    (hw : WellCoded cs) (hit : HitOK cs bits l n) :
    search cs bits = some (l, window bits n) := by
  change (l, window bits n) ∈ cs at hit
  have len : (window bits n).length = n := length_window _ _
  cases h : search cs bits with
  | none =>
    exact (List.find?_eq_none.mp h _ hit (by simp [len])).elim
  | some x =>
    have hx := List.mem_of_find?_eq_some h
    have hx' := List.find?_some h
    change (window bits x.2.length == x.2) = true at hx'
    replace hx' := eq_of_beq hx'
    have pref (k : Nat) (hk : k ≤ maxPrefLen) : window bits k <+: window bits maxPrefLen := by
      unfold window
      rw [← take_window bits hk]
      exact List.take_prefix _ _
    have px := pref _ (hw.2 _ hx).2
    rw [hx'] at px
    have pn := pref n (by simpa only [len] using (hw.2 _ hit).2)
    apply congrArg some
    rcases List.prefix_or_prefix_of_prefix px pn with hp | hp
    · exact prefix_mem_eq hw.1 hx hit hp
    · exact (prefix_mem_eq hw.1 hit hx hp).symm

private theorem search_miss {ft : FastTable} (hw : WellCoded ft.codes) {b : BitReader}
    (hm : JBIG2.Huffman.slowFind ft.nums (b.peekBitsPad ft.window) = none) :
    search ft.codes b.remBits = none := by
  unfold search
  apply List.find?_eq_none.mpr
  intro x hx he
  have hl := (hw.2 x hx).2
  unfold JBIG2.Huffman.slowFind at hm
  apply List.find?_eq_none.mp hm (JBIG2.Huffman.numOfAt ft.window x)
    (by rw [ft.nums_eq]; exact List.mem_map_of_mem hx)
  simp only [JBIG2.Huffman.numOfAt, JBIG2.Huffman.scale_eq, Bool.and_eq_true, beq_iff_eq]
  refine ⟨decide_eq_true hl, ?_⟩
  replace hl := ft.fits_window hx hl
  rw [BitReader.peekBitsPad_eq]
  have div := bitsToNat_take_div (window b.remBits ft.window) x.2.length
    (by rw [window, length_window]; exact hl)
  unfold window at div
  rw [length_window, take_window _ hl] at div
  rw [div]
  exact congrArg (bitsToNat 0) (eq_of_beq he)

private theorem finish_eq {ft : FastTable} {b : BitReader} {l : Line} {n : Nat}
    (hw : WellCoded ft.codes) (hit : HitOK ft.codes b.remBits l n) :
    JBIG2.Huffman.finishHit l n b = decodeReader ft.codes b := by
  unfold decodeReader
  rw [search_hit hw hit]
  simp only [window, length_window]
  unfold JBIG2.Huffman.finishHit consume
  cases b.skipBits n with
  | error => rfl
  | ok rest =>
    unfold JBIG2.Huffman.readValueR
    simp only
    split
    · rfl
    · cases rest.readBits l.rangeLen <;> rfl

/-- C4 with exact errors and reader, for the list-based reader specification. -/
theorem decodeReader_eq (ft : FastTable) (hw : WellCoded ft.codes) (b : BitReader) :
    ft.decode b = decodeReader ft.codes b := by
  unfold JBIG2.Huffman.FastTable.decode
  simp only [JBIG2.Huffman.peek_eq]
  split
  · rename_i l n he
    exact finish_eq hw (entry_hit _ he)
  · split
    · rename_i x hx
      exact finish_eq hw (slow_hit hx)
    · rename_i hm
      unfold decodeReader
      rw [search_miss hw hm]

/-- The required-value variant also agrees on OOB. -/
theorem decodeNoOOB_eq (ft : FastTable) (hw : WellCoded ft.codes) (b : BitReader) :
    ft.decodeNoOOB b = decodeNoOOB ft.codes b := by
  unfold JBIG2.Huffman.FastTable.decodeNoOOB decodeNoOOB
  rw [decodeReader_eq ft hw]
  cases decodeReader ft.codes b with
  | error => rfl
  | ok r => rcases r with ⟨_ | v, br⟩ <;> rfl

end Huffman

namespace TextSegment

/-- B.3 on the index lines of steps 2 and 7. The index lines themselves
are shared data, with no lookup table construction in the specification. -/
def indexTable (lens : List Nat) (which off : Nat) : Except Error CodedTable :=
  match Huffman.assignCodes (JBIG2.TextSegment.indexLines lens) with
  | some cs => .ok cs
  | none => .error (Error.malformed .text off which 21)

/-- Step 1 reads four-bit run-code lengths using the checked bit source. -/
def readRunLengths : Nat → List Nat → BitReader → Except Error (List Nat × BitReader)
  | 0, acc, br => .ok (acc.reverse, br)
  | k + 1, acc, br => do
    let (v, next) ← br.readBits 4
    readRunLengths k (v :: acc) next

/-- Steps 3–5. Expand literals, repeats of the previous length and zero runs.
The extra bits precede the check for a missing previous length. -/
def readSymLengths (rt : CodedTable) (n : Nat) :
    Nat → List Nat → BitReader → Except Error (List Nat × BitReader)
  | 0, acc, br =>
    if acc.length < n then .error (Error.malformed .text (br.bpos / 8) acc.length 24)
    else .ok (acc, br)
  | fuel + 1, acc, br => do
    if n ≤ acc.length then return (acc, br)
    let off := br.bpos / 8
    let (v, next) ← Huffman.decodeNoOOB rt br
    let c := v.toNat
    if c < 32 then return ← readSymLengths rt n fuel (acc ++ [c]) next
    let (bits, base) := if c == 32 then (2, 3) else if c == 33 then (3, 3) else (7, 11)
    let (extra, next) ← next.readBits bits
    let len ← if c == 32 then
        match acc.getLast? with
        | some l => pure l
        | none => throw (Error.malformed .text off 0 22)
      else pure 0
    let count := extra + base
    if acc.length + count > n then
      throw (Error.malformed .text off (acc.length + count - n) 23)
    readSymLengths rt n fuel (acc ++ List.replicate count len) next

/-- The complete symbol-ID table and the byte reader after alignment (7.4.3.1.7). -/
def readSymbolCodes (n : Nat) (r : Reader) : Except Error (CodedTable × Reader) := do
  let (runLens, br) ← readRunLengths 35 [] (BitReader.ofReader r .text)
  let rt ← indexTable runLens 0 r.pos
  let (lens, br) ← readSymLengths rt n n [] br
  let aligned := br.alignToByte
  let codes ← indexTable lens 1 (aligned.bpos / 8)
  return (codes, aligned.toReader .text)

/-- Both the run table and final symbol-ID table satisfy C4 when accepted. -/
theorem indexTable_ok {lens : List Nat} {which off : Nat} {cs : CodedTable}
    (h : indexTable lens which off = .ok cs) : WellCoded cs := by
  unfold indexTable at h
  split at h
  · rename_i _ he
    cases h
    exact assignCodes_wellCoded he
  · cases h

private theorem indexTable_eq (lens : List Nat) (which off : Nat) :
    Except.map FastTable.codes (JBIG2.TextSegment.indexTable lens which off) =
      indexTable lens which off := by
  unfold JBIG2.TextSegment.indexTable indexTable
  rw [JBIG2.Huffman.assignIndexCodes_eq]
  cases Huffman.assignCodes _ <;> rfl

private theorem runLengths_eq :
    ∀ k acc br, JBIG2.TextSegment.readRunLengths k acc br = readRunLengths k acc br
  | 0, _, _ => rfl
  | k + 1, acc, br => by
    rw [JBIG2.TextSegment.readRunLengths, readRunLengths]
    cases br.readBits 4 with
    | error => rfl
    | ok r => exact runLengths_eq k (r.1 :: acc) r.2

/-- The length loop preserves exact errors, emitted lengths and final bit position. -/
theorem readSymLengths_eq (rt : FastTable) (hw : WellCoded rt.codes) (n : Nat) :
    ∀ fuel acc br,
    Except.map (fun x => (x.1.toList, x.2))
      (JBIG2.TextSegment.readSymLengths rt n fuel acc br) =
      readSymLengths rt.codes n fuel acc.toList br
  | 0, acc, br => by
    rw [JBIG2.TextSegment.readSymLengths, readSymLengths, Array.length_toList]
    split <;> rfl
  | fuel + 1, acc, br => by
    rw [JBIG2.TextSegment.readSymLengths, readSymLengths, Array.length_toList,
      ← Huffman.decodeNoOOB_eq rt hw]
    split
    · rfl
    cases rt.decodeNoOOB br with
    | error => rfl
    | ok r =>
      obtain ⟨v, b⟩ := r
      simp only [bind, Except.bind, pure, Except.pure]
      split
      · rw [← Array.toList_push, ← readSymLengths_eq rt hw n fuel]
      · cases b.readBits _ with
        | error => rfl
        | ok r =>
          obtain ⟨extra, next⟩ := r
          simp only [Array.getLast?_toList]
          have aux (len count : Nat) :
              Except.map (fun x => (x.1.toList, x.2))
                (match JBIG2.TextSegment.pushRun n acc len count (br.bpos / 8) with
                | .ok a => JBIG2.TextSegment.readSymLengths rt n fuel a next
                | .error e => .error e) =
              (if acc.size + count > n then .error (Error.malformed .text (br.bpos / 8)
                (acc.size + count - n) 23)
              else readSymLengths rt.codes n fuel
                (acc.toList ++ List.replicate count len) next) := by
            unfold JBIG2.TextSegment.pushRun
            by_cases fit : acc.size + count ≤ n
            · rw [ite_eq_left fit, ite_eq_right (by omega)]
              simp only [readSymLengths_eq rt hw n fuel, Array.toList_append,
                Array.toList_replicate]
            · rw [ite_eq_right fit, ite_eq_left (by omega)]
              rfl
          by_cases eq : (v.toNat == 32) = true
          · simp only [eq, ↓reduceIte]
            cases acc.back? with
            | none => rfl
            | some l => exact aux l _
          · simp only [eq]
            exact aux 0 _

/-- The symbol-ID table parser preserves the codes, next byte reader and every
error, including truncation while reading a run or its extra bits. -/
theorem readSymbolCodes_eq (n : Nat) (r : Reader) :
    Except.map (fun x => (x.1.codes, x.2)) (JBIG2.TextSegment.readSymbolCodes n r) =
      readSymbolCodes n r := by
  unfold JBIG2.TextSegment.readSymbolCodes readSymbolCodes
  simp only [runLengths_eq]
  cases readRunLengths 35 [] (BitReader.ofReader r .text) with
  | error => rfl
  | ok a =>
    obtain ⟨runLens, br⟩ := a
    simp only [bind, Except.bind, pure, Except.pure]
    have tr := indexTable_eq runLens 0 r.pos
    rw [← tr]
    cases he : JBIG2.TextSegment.indexTable runLens 0 r.pos with
    | error => rfl
    | ok rt =>
      rw [he] at tr
      have hw := indexTable_ok (cs := rt.codes) tr.symm
      have hs := readSymLengths_eq rt hw n n #[] br
      simp only at hs
      simp only [Except.map, ← hs]
      cases JBIG2.TextSegment.readSymLengths rt n n #[] br with
      | error => rfl
      | ok pair =>
        obtain ⟨lens, last⟩ := pair
        simp only
        rw [← indexTable_eq]
        cases JBIG2.TextSegment.indexTable lens.toList 1 (last.alignToByte.bpos / 8) <;> rfl

/-- A successful specification result can be used as the C4 symbol-ID table. -/
theorem readSymbolCodes_ok {n : Nat} {r next : Reader} {cs : CodedTable}
    (h : readSymbolCodes n r = .ok (cs, next)) : WellCoded cs := by
  simp only [readSymbolCodes, bind, Except.bind, pure, Except.pure] at h
  repeat first | split at h | cases h
  exact indexTable_ok (by assumption)

/-- The actual symbol-ID table satisfies the hypothesis for text table selection. -/
theorem readSymbolCodes_fast_ok {n : Nat} {r next : Reader} {ft : FastTable}
    (h : JBIG2.TextSegment.readSymbolCodes n r = .ok (ft, next)) : WellCoded ft.codes := by
  apply readSymbolCodes_ok (n := n) (r := r) (next := next)
  rw [← readSymbolCodes_eq, h]
  rfl

end TextSegment
end JBIG2.Spec
