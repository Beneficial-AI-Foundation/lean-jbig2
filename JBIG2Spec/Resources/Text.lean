import JBIG2Spec.Resources.TextLoop
import JBIG2Spec.Resources.TextSources

/-!
# Standalone text region resource bounds

Each attempted outer check costs one dispatch (coder, common region checks,
or IAID code length). Loop work includes a setup dispatch and the actual
number of initialized context bytes. The loop meter counts packed bitmap
requests separately from contexts, including any work before an error.
Huffman tables and the symbol array are borrowed from the segment layer.
-/

namespace JBIG2.Resources

open MQ (Dec)

variable {σ : Type} {L : Limits} {hd : TextRegionHeader} {symbols : Array Bitmap}
  {len : Nat} {r : Reader} {tb : Text.HuffTables}

/-- An early rejection needs no contexts, bitmap requests or entropy reads. -/
structure TextRegionMeter (σ : Type) where
  out : Except Error (Bitmap × σ)
  contexts : Nat
  ints : Nat
  ids : Nat
  refinements : Nat
  bytes : Nat
  work : Nat

def TextRegionMeter.reject (steps : Nat) (e : Error) : TextRegionMeter σ :=
  ⟨.error e, 0, 0, 0, 0, 0, steps⟩

def TextRegionMeter.run (checks contexts : Nat) (loop : TextStepMeter σ) : TextRegionMeter σ :=
  ⟨loop.region, contexts, loop.ints, loop.ids, loop.refinements, loop.bytes,
    checks + 1 + contexts + loop.work⟩

/-- All costs are bounded on success and failure. Success also gives
the exact region shape and the invariant of the returned source state. -/
structure TextRegionBound (L : Limits) (hd : TextRegionHeader) (cap : TextCap)
    (checks cx : Nat) (inv : Nat → σ → Prop) (m : TextRegionMeter σ) : Prop where
  contexts : m.contexts ≤ cx
  ints : m.ints ≤ 1 + 9 * L.maxTextInstances
  ids : m.ids ≤ L.maxTextInstances
  refinements : m.refinements ≤ L.maxTextInstances
  bytes : m.bytes ≤ (L.maxTextInstances + 1) * maxPacked L
  work : m.work ≤ checks + 1 + cx + textRegionWork L cap
  post : ∀ b s, m.out = .ok (b,s) →
    b.width = hd.region.width ∧ b.height = hd.region.height ∧
    b.data.size = packed hd.region.width hd.region.height ∧ Fits L b ∧ inv m.contexts s

theorem TextRegionBound.reject {cap : TextCap} {checks cx n : Nat} {inv : Nat → σ → Prop}
    {e : Error} (h : n ≤ checks) :
    TextRegionBound L hd cap checks cx inv (.reject n e) :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    by simp only [TextRegionMeter.reject]; omega, fun _ _ ok => by cases ok⟩

theorem TextRegionBound.run {cap : TextCap} {checks cx n : Nat} {inv : Nat → σ → Prop}
    {src : Text.Source σ} {c : TextCharges σ} {s : σ}
    (contract : TextContract L src (inv n) c cap)
    (fit : ∀ b ∈ symbols, Fits L b) (size : n ≤ cx) (start : inv n s)
    (guarded : Text.checkRegion L hd symbols.size r.pos = .ok ()) :
    TextRegionBound L hd cap checks cx inv
      (.run checks n (meterTextLoop (Text.Params.ofHeader hd symbols len (some L)) src c s)) := by
  obtain ⟨dims, count, _⟩ := (text_checkRegion_ok ..).mp guarded
  let p := Text.Params.ofHeader hd symbols len (some L)
  have inputs : TextInputs L p := ⟨rfl, fit⟩
  obtain ⟨eq, i, j, ref, bytes, work, post⟩ := contract.decodeWith inputs start dims count
  refine ⟨size, i, j, ref, bytes, Nat.add_le_add (Nat.add_le_add_left size _) work, ?_⟩
  intro b u ok
  exact post b u (eq.symm.trans ok)

/-- Exact rejection of every excessive IAID code length. The diagnostic
never needs an exponent above 64, including for arbitrary input lengths. -/
theorem text_code_error (L : Limits) (len off : Nat) (bad : ¬ CodeFits L len) :
    Text.checkCodeLen L len off =
      .error (.limitExceeded .symbolsTotal .text off (2 ^ min len 64) (2 * L.maxSymbolsTotal)) := by
  unfold Text.checkCodeLen
  dsimp only
  split
  · rename_i small
    rw [Nat.min_eq_left (by omega)]
    split
    · exact False.elim (bad ⟨small, by assumption⟩)
    · rfl
  · rw [Nat.min_eq_right (by omega)]

/-- Coder mismatch short-circuits even if the common guard would fail. -/
def meterTextRegion (L : Limits) (hd : TextRegionHeader) (symbols : Array Bitmap)
    (len : Nat) (r : Reader) : TextRegionMeter Dec :=
  if hd.flags.huff then .reject 1 (.unsupported .text r.pos 0 2) else
  match Text.checkRegion L hd symbols.size r.pos with
  | .error e => .reject 2 e
  | .ok () =>
    match Text.checkCodeLen L len r.pos with
    | .error e => .reject 3 e
    | .ok () =>
      let p := Text.Params.ofHeader hd symbols len (some L)
      let base := Text.refineContextCount p
      let d := Dec.ofReader r (Text.freshContexts p)
      .run 3 d.cx.size (meterTextLoop p (Text.arithSource base len) (arithTextCharges base len) d)

theorem meterTextRegion_eq (L : Limits) (hd : TextRegionHeader) (symbols : Array Bitmap)
    (len : Nat) (r : Reader) :
    (meterTextRegion L hd symbols len r).out = Text.decodeRegion L hd symbols len r := by
  simp only [meterTextRegion, Text.decodeRegion, bind, Except.bind]
  split
  · rfl
  cases Text.checkRegion L hd symbols.size r.pos with
  | error => rfl
  | ok =>
    cases Text.checkCodeLen L len r.pos with
    | error => rfl
    | ok => exact meterDecodeWith_eq ..

/-- Arithmetic decoding is bounded even for an empty or truncated reader.
No code length hypothesis is required. -/
theorem meterTextRegion_bounds (L : Limits) (hd : TextRegionHeader)
    (fit : ∀ b ∈ symbols, Fits L b) (len : Nat) (r : Reader) :
    TextRegionBound L hd (arithTextCap L) 3 (maxTextContexts L)
      (fun n d => d.cx.size = n) (meterTextRegion L hd symbols len r) := by
  unfold meterTextRegion
  split
  · exact .reject (by decide)
  split
  · exact .reject (by decide)
  rename_i guarded
  split
  · exact .reject (by decide)
  rename_i code
  have width := ((checkCodeLen_iff ..).mp code).1
  exact .run (arithText_contract L _ len _ width) fit
    (text_context_bound hd symbols r code) rfl guarded

/-- Huffman decoding retains refinement contexts internally and returns
the bit reader. Keep the contexts in the meter to prove the final size. -/
def meterTextHuffman (L : Limits) (hd : TextRegionHeader) (symbols : Array Bitmap)
    (tb : Text.HuffTables) (r : Reader) : TextRegionMeter Text.HuffState :=
  match Text.checkRegion L hd symbols.size r.pos with
  | .error e => .reject 1 e
  | .ok () =>
    let p := Text.Params.ofHeader hd symbols 0 (some L)
    let gr := MQ.freshContexts (Text.refineContextCount p)
    .run 1 gr.size (meterTextLoop p (Text.huffSource p tb) (huffTextCharges p tb)
      ⟨BitReader.ofReader r .text, gr⟩)

def TextRegionMeter.huffResult (m : TextRegionMeter Text.HuffState) :
    Except Error (Bitmap × BitReader) :=
  match m.out with
  | .error e => .error e
  | .ok (b, st) => .ok (b, st.br)

theorem meterTextHuffman_eq (L : Limits) (hd : TextRegionHeader) (symbols : Array Bitmap)
    (tb : Text.HuffTables) (r : Reader) :
    (meterTextHuffman L hd symbols tb r).huffResult =
      Text.decodeRegionHuffman L hd symbols tb r := by
  simp only [meterTextHuffman, Text.decodeRegionHuffman, bind, Except.bind]
  cases Text.checkRegion L hd symbols.size r.pos with
  | error => rfl
  | ok =>
    simp only [TextRegionMeter.huffResult, TextRegionMeter.run,
      meterDecodeWith_eq, Text.decodeHuffman]
    split <;> rename_i eq <;> rw [eq] <;> rfl

theorem meterTextHuffman_bounds (hd : TextRegionHeader) (fit : ∀ b ∈ symbols, Fits L b)
    (tables : TextTables L tb) (strips : hd.flags.logStrips ≤ 3) (r : Reader) :
    TextRegionBound L hd (huffTextCap L) 1 8192 (HuffRetained r.data r.stop)
      (meterTextHuffman L hd symbols tb r) := by
  unfold meterTextHuffman
  split
  · exact .reject (by decide)
  rename_i guarded
  let p := Text.Params.ofHeader hd symbols 0 (some L)
  have size : (MQ.freshContexts (Text.refineContextCount p)).size ≤ 8192 := by
    rw [MQ.freshContexts_size]
    exact text_refine_count p
  exact .run (huffText_contract (p := p) tables strips r.data r.stop _)
    fit size ⟨rfl,rfl,rfl⟩ guarded

/-- The strip count used by both sources and the raw CURT width are bounded
by the parsed flags, independently of payload length. -/
theorem text_strips {start payload : Reader} (parsed : parseTextRegionHeader start = .ok (hd,payload))
    (symbols : Array Bitmap) (len : Nat) (L : Limits) :
    hd.flags.logStrips ≤ 3 ∧
    (Text.Params.ofHeader hd symbols len (some L)).strips ≤ 8 := by
  have h : hd.flags.logStrips ≤ 3 := Nat.le_of_lt_succ (parseTextRegionHeader_spec parsed).2.1.1
  exact ⟨h, Nat.pow_le_pow_right (n := 2) (by decide) h⟩

/-- A failed common guard precludes all allocation, without any assumptions
about the supplied symbols, tables, flags or code length. -/
theorem text_guard_reject {e : Error} (bad : Text.checkRegion L hd symbols.size r.pos = .error e)
    (len : Nat) (tb : Text.HuffTables) :
    meterTextRegion L hd symbols len r =
      (if hd.flags.huff then .reject 1 (.unsupported .text r.pos 0 2) else .reject 2 e) ∧
    meterTextHuffman L hd symbols tb r = .reject 1 e := by
  simp only [meterTextRegion, meterTextHuffman, bad, and_self]

theorem text_code_reject (ordinary : hd.flags.huff = false)
    (guarded : Text.checkRegion L hd symbols.size r.pos = .ok ()) (bad : ¬ CodeFits L len) :
    meterTextRegion L hd symbols len r =
      .reject 3 (.limitExceeded .symbolsTotal .text r.pos (2 ^ min len 64)
        (2 * L.maxSymbolsTotal)) := by
  simp [meterTextRegion, ordinary, guarded, text_code_error L len r.pos bad]

/-- Shape and retained context size in the production arithmetic result. -/
theorem text_region_ok {b : Bitmap} {d : Dec} (fit : ∀ b ∈ symbols, Fits L b)
    (ok : Text.decodeRegion L hd symbols len r = .ok (b,d)) :
    b.width = hd.region.width ∧ b.height = hd.region.height ∧
    b.data.size = packed hd.region.width hd.region.height ∧ Fits L b ∧
    d.cx.size ≤ maxTextContexts L := by
  have bound := meterTextRegion_bounds L hd fit len r
  rw [← meterTextRegion_eq] at ok
  obtain ⟨w, h, bytes, f, cx⟩ := bound.post b d ok
  exact ⟨w, h, bytes, f, Nat.le_trans (Nat.le_of_eq cx) bound.contexts⟩

/-- Shape and borrowed input slice in the production Huffman result. -/
theorem text_huffman_ok {b : Bitmap} {br : BitReader} (fit : ∀ b ∈ symbols, Fits L b)
    (tables : TextTables L tb) (strips : hd.flags.logStrips ≤ 3)
    (ok : Text.decodeRegionHuffman L hd symbols tb r = .ok (b,br)) :
    b.width = hd.region.width ∧ b.height = hd.region.height ∧
    b.data.size = packed hd.region.width hd.region.height ∧ Fits L b ∧
    br.data = r.data ∧ br.stop = r.stop := by
  have bound := meterTextHuffman_bounds hd fit tables strips r
  rw [← meterTextHuffman_eq, TextRegionMeter.huffResult] at ok
  split at ok
  · cases ok
  · rename_i bb state eq
    cases ok
    obtain ⟨w, h, bytes, f, data, stop, _⟩ := bound.post _ state eq
    exact ⟨w, h, bytes, f, data, stop⟩

end JBIG2.Resources
