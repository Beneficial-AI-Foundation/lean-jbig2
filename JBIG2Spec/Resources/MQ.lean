import JBIG2.SymbolSegment
import JBIG2.TextSegment
import JBIG2Spec.IntCodeEquiv
import JBIG2Spec.Resources.Bitmap

/-!
# MQ and arithmetic integer resources (Plan §4 S3, T.88 Annexes A and E)

Work counts MQ decisions and renormalization shifts, including the paths
which return OOB or read virtual fill. Context sizes count logical bytes,
one per packed probability state. The input buffers and runtime overhead
are outside these counts. The layout bounds below use the actual guards
in 7.4.2 and 7.4.3 before the decoder allocates the integer contexts.
-/

namespace JBIG2.Resources

open MQ IntDecode

/-- Initialization, including BYTEIN, preserves the supplied context array. -/
theorem init_cx (data : ByteArray) (start stop : Nat) (cx : ByteArray) :
    (Dec.init data start stop cx).cx = cx := by
  simp only [Dec.init, Dec.bytein]
  split
  · split <;> rfl
  · rfl

/-- Fresh contexts occupy one byte per requested context, even for an empty slice. -/
theorem ofReader_fresh_size (r : Reader) (n : Nat) :
    (Dec.ofReader r (MQ.freshContexts n)).cx.size = n := by
  rw [Dec.ofReader, init_cx, MQ.freshContexts_size]

/-- An MQ decision updates one context without changing the array size. -/
theorem decode_size (d : Dec) (i : Nat) : (d.decode i).2.cx.size = d.cx.size := by
  obtain ⟨ns, h⟩ := Spec.IntCodeEquiv.decode_cx d i
  rw [h, Spec.MQEquiv.ctxSet_size]

/-- Size preservation for callers reading the bit directly from the new state. -/
theorem step_size (d : Dec) (i : Nat) : (d.step i).cx.size = d.cx.size :=
  decode_size d i

/-- The number of shifts performed by the scalar RENORMD loop. Its stopping
test depends only on A and the remaining fuel, independently of BYTEIN. -/
def shifts : Nat → UInt32 → Nat
  | 0, _ => 0
  | n + 1, a =>
    let next := (a <<< 1) &&& 0xFFFF
    if next &&& 0x8000 != 0 then 1 else shifts n next + 1

/-- Work and context size for the actual scalar loop. The returned byte
position advances by at most one per shift, including on marker paths. -/
theorem renormS_work (d : Dec) (i : Nat) (ns : UInt8) (bit : Bool)
    (fuel : Nat) (a c ct : UInt32) (pos : Nat) :
    let out := d.renormS i ns bit fuel a c ct pos
    shifts fuel a ≤ fuel ∧ out.cx.size = d.cx.size ∧ out.pos ≤ pos + shifts fuel a := by
  induction fuel generalizing a c ct pos with
  | zero => simp [Dec.renormS, shifts, Spec.MQEquiv.ctxSet_size]
  | succ fuel ih =>
    have next (c' ct' : UInt32) (pos' : Nat) (hp : pos' ≤ pos + 1) :
        let a' := (a <<< 1) &&& 0xFFFF
        let out := d.renormS i ns bit fuel a' c' ct' pos'
        shifts fuel a' + 1 ≤ fuel + 1 ∧ out.cx.size = d.cx.size ∧
          out.pos ≤ pos + (shifts fuel a' + 1) := by
      obtain ⟨h₁, h₂, h₃⟩ := ih ((a <<< 1) &&& 0xFFFF) c' ct' pos'
      exact ⟨Nat.succ_le_succ h₁, h₂, Nat.le_trans h₃ (by omega)⟩
    simp only [Dec.renormS, shifts]
    split
    · split <;> refine ⟨by omega, Spec.MQEquiv.ctxSet_size .., ?_⟩
      · dsimp only
        split <;> omega
      · exact Nat.le.step (Nat.le_refl _)
    · split <;> apply next
      · split <;> omega
      · omega

/-- Count only the shifts requested by `Dec.step`. The fast MPS path uses zero fuel. -/
def stepShifts (d : Dec) (i : Nat) : Nat :=
  let qe := entry (ctxGet d.cx i) >>> 16
  let a := d.a - qe
  let lps := d.c >>> 16 < qe
  let fast := !lps && a &&& 0x8000 != 0
  shifts (if fast then 0 else 16) (if lps then qe else a)

/-- Every decision requests at most sixteen shifts and advances by at most that
many bytes, without assuming a valid starting register or available input. -/
theorem step_work (d : Dec) (i : Nat) :
    stepShifts d i ≤ 16 ∧ (d.step i).pos ≤ d.pos + stepShifts d i := by
  have bound (fast : Bool) (a : UInt32) : shifts (if fast then 0 else 16) a ≤ 16 :=
    Nat.le_trans (renormS_work d i 0 false (if fast then 0 else 16) a 0 0 0).1
      (by split <;> decide)
  unfold Dec.step stepShifts
  refine ⟨bound .., ?_⟩
  dsimp only
  split
  · simp [shifts, Dec.fastMps]
  · exact (renormS_work ..).2.2

/-- A trace of actual MQ calls. The indices, intermediate states and shift
counts are fixed by each decoder transition. -/
inductive Decisions : Dec → Nat → Nat → Dec → Prop where
  /-- An empty trace leaves the state unchanged. -/
  | done (d : Dec) : Decisions d 0 0 d
  /-- Consume one context and continue from the returned decoder. -/
  | more (i : Nat) {d final : Dec} {n k : Nat} :
      Decisions (d.decode i).2 n k final →
      Decisions d (n + 1) (stepShifts d i + k) final

/-- A trace preserves context size and bounds the number of renormalization
shifts and bytes advanced, with no appeal to the input's contents. -/
theorem Decisions.bounds {d final : Dec} {n k : Nat} (tr : Decisions d n k final) :
    final.cx.size = d.cx.size ∧ k ≤ 16 * n ∧ final.pos ≤ d.pos + k := by
  induction tr with
  | done => simp
  | @more i d final n k _ ih =>
    have step := step_work d i
    change stepShifts d i ≤ 16 ∧ (d.decode i).2.pos ≤ _ at step
    exact ⟨ih.1.trans (decode_size d i), by omega, by omega⟩

/-- The value-bit suffix of an arithmetic integer takes exactly its requested width. -/
theorem readBits_trace (off : Nat) (sign : Bool) (base : UInt64) (n : Nat)
    (d : Dec) (prev : UInt32) (acc : UInt64) :
    ∃ k, Decisions d n k (readBits off sign base n d prev acc).2 := by
  induction n generalizing d prev acc with
  | zero => exact ⟨0, .done d⟩
  | succ n ih =>
    let i := off + (prev % 512).toNat
    let b := (d.decode i).1
    obtain ⟨_, h⟩ := ih (d.decode i).2 (nextPrev prev b) (acc * 2 + if b then 1 else 0)
    exact ⟨_, .more i h⟩

/-- Maximum decisions in the selector and the selected value-bit suffix. -/
def rangeBudget : List (Nat × UInt64) → Nat
  | [] => 0
  | [(n, _)] => n
  | (n, _) :: r :: rs => max n (rangeBudget (r :: rs)) + 1

/-- The selector chooses one suffix. Only a nonterminal selector reads an extra bit. -/
theorem selectRange_trace (off : Nat) (sign : Bool) (rs : List (Nat × UInt64))
    (d : Dec) (prev : UInt32) :
    ∃ n k, Decisions d n k (selectRange off sign rs d prev).2 ∧ n ≤ rangeBudget rs := by
  induction rs generalizing d prev with
  | nil => exact ⟨0, 0, .done d, Nat.le_refl _⟩
  | cons r rs ih =>
    obtain ⟨n, base⟩ := r
    cases rs with
    | nil =>
      obtain ⟨k, tr⟩ := readBits_trace off sign base n d prev 0
      exact ⟨n, k, tr, Nat.le_refl _⟩
    | cons r rs =>
      let i := off + (prev % 512).toNat
      let next := nextPrev prev (d.decode i).1
      simp only [selectRange, rangeBudget]
      split
      · obtain ⟨_, _, tr, hl⟩ := ih (d.decode i).2 next
        exact ⟨_, _, .more i tr, Nat.succ_le_succ (Nat.le_trans hl (Nat.le_max_right ..))⟩
      · obtain ⟨_, tr⟩ := readBits_trace off sign base n (d.decode i).2 next 0
        exact ⟨_, _, .more i tr, Nat.succ_le_succ (Nat.le_max_left ..)⟩

/-- A.2 takes one sign bit, at most five selector bits and up to 32 value bits.
This bound covers both integer results and OOB. -/
theorem decodeIAx_trace (d : Dec) (off : Nat) :
    ∃ n k, Decisions d n k (decodeIAx d off).2 ∧ n ≤ 38 := by
  obtain ⟨_, _, tr, hn⟩ := selectRange_trace off (d.decode (off + 1)).1 ranges
    (d.decode (off + 1)).2 (nextPrev 1 (d.decode (off + 1)).1)
  exact ⟨_, _, .more (off + 1) tr, Nat.succ_le_succ hn⟩

/-- A.3 consumes one MQ decision for each symbol-ID bit, including the zero-bit case. -/
theorem iaidLoop_trace (off n : Nat) (d : Dec) (prev : UInt64) :
    ∃ k, Decisions d n k (iaidLoop off n d prev).2 := by
  induction n generalizing d prev with
  | zero => exact ⟨0, .done d⟩
  | succ n ih =>
    let i := off + prev.toNat
    obtain ⟨_, tr⟩ := ih (d.decode i).2 (prev * 2 + if (d.decode i).1 then 1 else 0)
    exact ⟨_, .more i tr⟩

/-- The final mask adds no MQ decisions. -/
theorem decodeIAID_trace (d : Dec) (off len : Nat) :
    ∃ k, Decisions d len k (decodeIAID d off len).2 :=
  iaidLoop_trace off len d 1

/-- An integer read preserves the context allocation even when it returns OOB. -/
theorem decodeIAx_size (d : Dec) (off : Nat) : (decodeIAx d off).2.cx.size = d.cx.size := by
  obtain ⟨_, _, tr, _⟩ := decodeIAx_trace d off
  exact tr.bounds.1

/-- A symbol-ID read preserves the context allocation for every length. -/
theorem decodeIAID_size (d : Dec) (off len : Nat) :
    (decodeIAID d off len).2.cx.size = d.cx.size := by
  obtain ⟨_, tr⟩ := decodeIAID_trace d off len
  exact tr.bounds.1

/-- The two conditions checked before allocating a symbol-ID context tree. -/
def CodeFits (L : Limits) (len : Nat) : Prop :=
  len ≤ 63 ∧ (len = 0 ∨ 2 ^ len < 2 * L.maxSymbolsTotal)

/-- Characterization of the independent code-length guard on arithmetic text. -/
theorem checkCodeLen_iff (L : Limits) (len o : Nat) :
    Text.checkCodeLen L len o = .ok () ↔ CodeFits L len := by
  unfold Text.checkCodeLen CodeFits
  dsimp only
  split
  · split <;> simp_all
  · simp_all; omega

/-- Rounding up to the next binary tree uses fewer than twice the symbol
count. Zero and one symbols use a single context. -/
theorem ceilLog2_slots (n : Nat) :
    Spec.SymbolDict.ceilLog2 n = 0 ∨ 2 ^ Spec.SymbolDict.ceilLog2 n < 2 * n := by
  unfold Spec.SymbolDict.ceilLog2
  split
  · exact .inl rfl
  · right
    rw [Nat.pow_succ]
    have := Nat.log2_self_le (n := n - 1) (by omega)
    omega

/-- Exact conditions imposed by the dictionary allocation guard. -/
theorem checkDict_iff (L : Limits) (hd : SymbolDictHeader) (n o : Nat) :
    SymbolDict.checkDict L hd n o = .ok () ↔
      hd.numNewSyms ≤ L.maxSymbolsPerDict ∧ hd.numExSyms ≤ L.maxSymbolsPerDict ∧
      n + hd.numNewSyms ≤ L.maxSymbolsTotal ∧
      Spec.SymbolDict.ceilLog2 (n + hd.numNewSyms) ≤ 63 := by
  by_cases hn : hd.numNewSyms ≤ L.maxSymbolsPerDict
  · by_cases he : hd.numExSyms ≤ L.maxSymbolsPerDict
    · by_cases ht : n + hd.numNewSyms ≤ L.maxSymbolsTotal
      · simp [SymbolDict.checkDict, Limits.check, Limits.get, hn, he, ht, bind, Except.bind,
          pure, Except.pure, throw]
      · simp [SymbolDict.checkDict, Limits.check, Limits.get, hn, he, ht, bind, Except.bind]
    · simp [SymbolDict.checkDict, Limits.check, Limits.get, hn, he, bind, Except.bind]
  · simp [SymbolDict.checkDict, Limits.check, Limits.get, hn, bind, Except.bind]

/-- The code length actually used by a checked dictionary meets both limits. -/
theorem checkDict_codeFits {L : Limits} {hd : SymbolDictHeader} {inputs : Array Bitmap} {o : Nat}
    (h : SymbolDict.checkDict L hd inputs.size o = .ok ()) :
    CodeFits L (SymbolDict.Params.ofHeader hd inputs (some L)).codeLen := by
  obtain ⟨_, _, ht, hl⟩ := (checkDict_iff ..).mp h
  exact ⟨hl, (ceilLog2_slots (inputs.size + hd.numNewSyms)).imp_right
    (fun hlt => Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 ht))⟩

/-- Bound for the 13 fixed integer trees and the variable IAID tree together. -/
def maxIntContexts (L : Limits) : Nat :=
  iaidOffset + max 1 (2 * L.maxSymbolsTotal - 1)

/-- The IAID tree is bounded even when the limit is zero. -/
theorem CodeFits.intSize {L : Limits} {len : Nat} (h : CodeFits L len) :
    intContextsSize len ≤ maxIntContexts L := by
  apply Nat.add_le_add_left
  rcases h.2 with rfl | hlt
  · exact Nat.le_max_left _ _
  · omega

/-- Bound on the concrete fresh array used for the integer block. -/
theorem CodeFits.freshSize {L : Limits} {len : Nat} (h : CodeFits L len) :
    (freshIntContexts len).size ≤ maxIntContexts L := by
  rw [freshIntContexts, MQ.freshContexts_size]
  exact h.intSize

/-- Each guarded symbol ID takes at most 63 decisions and 1008 shifts. -/
theorem CodeFits.work {L : Limits} {len : Nat} (h : CodeFits L len) (d : Dec) (off : Nat) :
    ∃ k, Decisions d len k (decodeIAID d off len).2 ∧ len ≤ 63 ∧ k ≤ 1008 := by
  obtain ⟨k, tr⟩ := decodeIAID_trace d off len
  exact ⟨k, tr, h.1, Nat.le_trans tr.bounds.2.1 (Nat.mul_le_mul_left 16 h.1)⟩

/-- Refinement uses at most 13 context bits in text regions. -/
theorem text_refine_count (p : Text.Params) : Text.refineContextCount p ≤ 8192 := by
  unfold Text.refineContextCount
  split
  · split
    · rename_i t _
      cases t <;> decide
    · decide
  · decide

/-- The combined array for refinement and integer contexts. -/
def maxTextContexts (L : Limits) : Nat := 8192 + maxIntContexts L

/-- The text guard bounds the actual arithmetic decoder's initial array. -/
theorem text_context_bound {L : Limits} (hd : TextRegionHeader) (symbols : Array Bitmap)
    {len : Nat} (r : Reader) (h : Text.checkCodeLen L len r.pos = .ok ()) :
    let p := Text.Params.ofHeader hd symbols len (some L)
    (Dec.ofReader r (Text.freshContexts p)).cx.size ≤ maxTextContexts L := by
  dsimp only
  rw [Text.freshContexts, ofReader_fresh_size]
  exact Nat.add_le_add (text_refine_count _) ((checkCodeLen_iff ..).mp h).intSize

/-- The refinement prefix is bounded for both arithmetic and Huffman dictionaries. -/
theorem dict_refine_count (p : SymbolDict.Params) : SymbolDict.refineContextCount p ≤ 8192 := by
  unfold SymbolDict.refineContextCount
  split
  · split
    · rename_i t _
      cases t <;> decide
    · decide
  · decide

/-- The generic array swapped in around direct symbols uses at most 16 context bits. -/
theorem dict_generic_count (p : SymbolDict.Params) : SymbolDict.genericContextCount p ≤ 65536 := by
  unfold SymbolDict.genericContextCount Generic.contextCount
  split
  · decide
  · rename_i t _ _
    cases t <;> decide

/-- The checked dictionary's two fresh arrays, including the separate generic block. -/
theorem dict_context_bound {L : Limits} {hd : SymbolDictHeader} {inputs : Array Bitmap}
    (r : Reader) (h : SymbolDict.checkDict L hd inputs.size r.pos = .ok ()) :
    let p := SymbolDict.Params.ofHeader hd inputs (some L)
    (SymbolDict.freshGeneric p).size ≤ 65536 ∧
      (Dec.ofReader r (SymbolDict.freshContexts p)).cx.size ≤ maxTextContexts L := by
  dsimp only
  rw [SymbolDict.freshGeneric, MQ.freshContexts_size, SymbolDict.freshContexts, ofReader_fresh_size]
  exact ⟨dict_generic_count _, Nat.add_le_add (dict_refine_count _) (checkDict_codeFits h).intSize⟩

/-- In the segment path, count even the temporary blocks used by append, with either
fresh or size-checked retained generic and refinement contexts. -/
theorem dict_append_bound {L : Limits} {hd : SymbolDictHeader} {inputs : Array Bitmap}
    (r : Reader) (h : SymbolDict.checkDict L hd inputs.size r.pos = .ok ()) (gb gr : ByteArray)
    (hg : gb.size = SymbolDict.genericContextCount (SymbolDict.Params.ofHeader hd inputs (some L)))
    (hr : gr.size = SymbolDict.refineContextCount (SymbolDict.Params.ofHeader hd inputs (some L))) :
    let p := SymbolDict.Params.ofHeader hd inputs (some L)
    let ints := MQ.freshContexts (intContextsSize p.codeLen)
    let d := Dec.ofReader r (gr ++ ints)
    d.cx.size = SymbolDict.contextsSize p ∧
      gb.size + gr.size + ints.size + d.cx.size ≤ 65536 + 2 * maxTextContexts L := by
  dsimp only
  rw [Dec.ofReader, init_cx, ByteArray.size_append, MQ.freshContexts_size, hg, hr]
  let p := SymbolDict.Params.ofHeader hd inputs (some L)
  have hg' := dict_generic_count p
  have hr' := dict_refine_count p
  have hi := (checkDict_codeFits h).intSize
  dsimp only [p] at hg' hr'
  unfold maxTextContexts
  exact ⟨rfl, by omega⟩

/-- On legal RENORMD inputs the 16 units supplied to the scalar loop suffice
to reach the normalized interval. -/
theorem renormS_fuel (d : Dec) (i : Nat) (ns : UInt8) (bit : Bool)
    (a c ct : UInt32) (pos : Nat) (h0 : 0 < a.toNat) (h1 : a.toNat < 0x8000) :
    let out := d.renormS i ns bit 16 a c ct pos
    0x8000 ≤ out.a.toNat ∧ out.a.toNat < 0x10000 := by
  dsimp only
  rw [Spec.MQEquiv.renormS_eq]
  have h := Spec.MQEquiv.renormd_fuel_suffices_fast
    { d with a, c, ct, pos, cx := ctxSet d.cx i ns, bit } h0 h1
  exact ⟨h.1, h.2.1⟩

/-- Every prefix of the trace reaches a decoder with exactly the initial number
of contexts. The two traces witness a split of the work at the requested index. -/
theorem Decisions.prefix {d final : Dec} {n k : Nat} (tr : Decisions d n k final)
    (m : Nat) (hm : m ≤ n) :
    ∃ s j, Decisions d m j s ∧ Decisions s (n - m) (k - j) final ∧
      j ≤ k ∧ s.cx.size = d.cx.size := by
  induction tr generalizing m with
  | done d =>
    have : m = 0 := by omega
    subst m
    exact ⟨d, 0, .done d, .done d, by omega, rfl⟩
  | @more i d final n k tail ih =>
    cases m with
    | zero => exact ⟨d, 0, .done d, .more i tail, by omega, rfl⟩
    | succ m =>
      obtain ⟨s, j, t, u, hj, hs⟩ := ih m (by omega)
      refine ⟨s, _, .more i t, ?_, by omega, hs.trans (decode_size d i)⟩
      rw [Nat.add_sub_add_left, Nat.add_sub_add_right]
      exact u

/-- Size of the integer block at the length supplied by the text segment
decoder, directly from its symbol-count check, even before the 63-bit check. -/
theorem text_segment_intSize {L : Limits} {o : Nat} (refs : List Referred)
    (h : L.check .symbolsTotal (Referred.numSymbols refs) .text o = .ok ()) :
    intContextsSize (Spec.SymbolDict.ceilLog2 (Referred.numSymbols refs)) ≤ maxIntContexts L := by
  have ht : Referred.numSymbols refs ≤ L.maxSymbolsTotal := (Limits.check_ok_iff ..).mp h
  apply Nat.add_le_add_left
  rcases ceilLog2_slots (Referred.numSymbols refs) with hz | hlt
  · rw [hz]
    exact Nat.le_max_left _ _
  · omega

end JBIG2.Resources
