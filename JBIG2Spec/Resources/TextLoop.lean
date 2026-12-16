import JBIG2Spec.Resources.TextStep

/-!
# Text strip and region resources (Plan §4 S3, T.88 6.4.5 and 6.5.8.2)

Each instance has a possible strip start (DT, DFS), the instance procedure
and a trailing IDS test. Even a zero-instance region attempts its initial
DT. Charge one dispatch per initial or trailing test, plus the actual source
charges, placement work and initial fill. Bytes count packed requests for
SBREG and refinements. The caller supplies the entropy source contract,
input symbol bounds and the applicable size and instance guards.
-/

namespace JBIG2.Resources
open Text (Params Source Loop)
variable {σ : Type} {L : Limits} {src : Source σ} {inv : σ → Prop}
  {c : TextCharges σ} {cap : TextCap} {p : Params} {s : σ} {st : Loop}

private def addReads (n work : Nat) (m : TextStepMeter σ) : TextStepMeter σ :=
  { m with ints := n + m.ints, work := work + m.work }

/-- Start a strip at OOB, or continue from IDS. Every attempted read
including either failed start read is charged at its incoming state. -/
def meterTextNext (p : Params) (src : Source σ) (c : TextCharges σ)
    (st : Loop) (s : σ) : Option Int → TextStepMeter σ
  | some ids => meterInstanceStep p src c { st with curS := st.curS + ids + p.dsOffset } s
  | none =>
    let w := c.int .iadt s
    match src.value .iadt s with
    | .error e => ⟨.error e, 1, 0, 0, 0, w⟩
    | .ok (dt, u) =>
      let w := w + c.int .iafs u
      match src.value .iafs u with
      | .error e => ⟨.error e, 2, 0, 0, 0, w⟩
      | .ok (dfs, v) =>
        let firstS := st.firstS + dfs
        addReads 2 w (meterInstanceStep p src c
          { st with stripT := st.stripT + dt * (p.strips : Int), firstS, curS := firstS } v)

/-- Erasing the costs of the OOB path recovers the actual strip start. -/
theorem meterStartStrip_eq (p : Params) (src : Source σ) (c : TextCharges σ)
    (st : Loop) (s : σ) :
    (meterTextNext p src c st s none).out = Text.startStrip p src st s := by
  simp only [meterTextNext, Text.startStrip]
  cases src.value .iadt s with
  | error => rfl
  | ok pair =>
    obtain ⟨dt,u⟩ := pair
    dsimp only
    cases src.value .iafs u with
    | error => rfl
    | ok pair =>
      cases pair
      exact meterInstanceStep_eq ..

/-- Uniform start or continuation budget, excluding the IDS test. -/
def textNextWork (L : Limits) (cap : TextCap) := 2 * cap.int + textStepWork L cap

/-- One attempted instance, with or without a new strip. -/
theorem TextContract.next (h : TextContract L src inv c cap) (hp : TextInputs L p)
    (hs : inv s) (f : Fits L st.region) (ids : Option Int) :
    let m := meterTextNext p src c st s ids
    m.ints ≤ 8 ∧ m.ids ≤ 1 ∧ m.refinements ≤ 1 ∧ m.bytes ≤ maxPacked L ∧
    m.work ≤ textNextWork L cap ∧
    ∀ st' u, m.out = .ok (st',u) → Fits L st'.region ∧ inv u := by
  cases ids with
  | some ids =>
    obtain ⟨i,j,r,b,w,post⟩ := h.instanceStep hp hs
      (st := { st with curS := st.curS + ids + p.dsOffset }) f
    exact ⟨Nat.le_trans i (by decide), j,r,b, Nat.le_trans w (Nat.le_add_left ..),
      fun _ _ ok => (post _ _ ok).2⟩
  | none =>
    obtain ⟨w₁, post₁⟩ := h.value .iadt hs
    simp only [meterTextNext, textNextWork]
    split
    · exact ⟨by dsimp only; decide, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ ok => by cases ok⟩
    rename_i dt u hu
    obtain ⟨w₂, post₂⟩ := h.value .iafs (post₁ dt u hu)
    split
    · exact ⟨by dsimp only; decide, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega,
        fun _ _ ok => by cases ok⟩
    rename_i dfs v hv
    obtain ⟨i,j,r,b,w,post⟩ := h.instanceStep hp (post₂ dfs v hv)
      (st := { st with
        stripT := st.stripT + dt * (p.strips : Int)
        firstS := st.firstS + dfs
        curS := st.firstS + dfs }) f
    exact ⟨by dsimp only [addReads]; omega, j,r,b, by dsimp only [addReads]; omega,
      fun _ _ ok => (post _ _ ok).2⟩

private def series (m : TextStepMeter σ) (tail : Loop → σ → TextStepMeter σ) :
    TextStepMeter σ :=
  match m.out with
  | .error _ => m
  | .ok (st,u) =>
    let t := tail st u
    ⟨t.out, m.ints + t.ints, m.ids + t.ids, m.refinements + t.refinements,
      m.bytes + t.bytes, m.work + t.work⟩

/-- Meter the trailing IDS read even when no further instances are allowed. -/
def meterStripLoop (p : Params) (src : Source σ) (c : TextCharges σ) :
    Nat → Loop → σ → TextStepMeter σ
  | 0, st, s =>
    let out := match src.int .iads s with
      | .ok (none,u) => .ok (st,u)
      | .ok (some _,u) => .error (Error.malformed .text (src.offset u) st.ninstances 5)
      | .error e => .error e
    ⟨out, 1, 0, 0, 0, 1 + c.int .iads s⟩
  | n+1, st, s =>
    match src.int .iads s with
    | .error e => ⟨.error e, 1, 0, 0, 0, 1 + c.int .iads s⟩
    | .ok (ids,u) =>
      addReads 1 (1 + c.int .iads s)
        (series (meterTextNext p src c st u ids) (meterStripLoop p src c n))

private theorem series_out (m : TextStepMeter σ) (tail : Loop → σ → TextStepMeter σ) :
    (series m tail).out =
      match m.out with
      | .error e => .error e
      | .ok (st,u) => (tail st u).out := by
  unfold series
  cases h : m.out with
  | error => exact h
  | ok pair => cases pair; rfl

/-- All errors and the final backend state are unchanged by metering. -/
theorem meterStripLoop_eq (p : Params) (src : Source σ) (c : TextCharges σ)
    (n : Nat) (st : Loop) (s : σ) :
    (meterStripLoop p src c n st s).out = Text.stripLoop p src n st s := by
  induction n generalizing st s with
  | zero => rfl
  | succ n ih =>
    rw [meterStripLoop, Text.stripLoop]
    cases src.int .iads s with
    | error => rfl
    | ok pair =>
      obtain ⟨ids,u⟩ := pair
      cases ids with
      | none =>
        simp only [addReads, series_out, meterStartStrip_eq, ih]
        rfl
      | some ids =>
        simp only [addReads, series_out, meterTextNext, meterInstanceStep_eq, ih]
        rfl

/-- Work of one instance including the preceding or trailing IDS test. -/
def textLoopWork (L : Limits) (cap : TextCap) := textNextWork L cap + (1 + cap.int)

/-- At most nine integers per instance (DT, FS, IT, RI, four refinement
deltas, DS). A pending IDS read is accounted separately by the caller. -/
structure TextSeriesBound (L : Limits) (inv : σ → Prop) (cap : TextCap) (n : Nat)
    (m : TextStepMeter σ) : Prop where
  ints : m.ints ≤ 9 * n
  ids : m.ids ≤ n
  refinements : m.refinements ≤ n
  bytes : m.bytes ≤ n * maxPacked L
  work : m.work ≤ n * textLoopWork L cap
  post : ∀ st u, m.out = .ok (st,u) → Fits L st.region ∧ inv u

/-- Budget starting with the IDS test after a successful instance. -/
structure StripBound (L : Limits) (inv : σ → Prop) (cap : TextCap) (n : Nat)
    (m : TextStepMeter σ) : Prop where
  ints : m.ints ≤ 1 + 9 * n
  ids : m.ids ≤ n
  refinements : m.refinements ≤ n
  bytes : m.bytes ≤ n * maxPacked L
  work : m.work ≤ 1 + cap.int + n * textLoopWork L cap
  post : ∀ st u, m.out = .ok (st,u) → Fits L st.region ∧ inv u

private theorem nextSeries (h : TextContract L src inv c cap) (hp : TextInputs L p)
    (hs : inv s) (f : Fits L st.region) (ids : Option Int) (n : Nat)
    (tail : Loop → σ → TextStepMeter σ)
    (bound : ∀ st u, inv u → Fits L st.region → StripBound L inv cap n (tail st u)) :
    TextSeriesBound L inv cap (n+1) (series (meterTextNext p src c st s ids) tail) := by
  obtain ⟨i,j,r,b,w,post⟩ := h.next hp hs f ids
  unfold series
  split
  · rename_i he
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul, textLoopWork]; omega
    · intro a v ha
      rw [he] at ha
      contradiction
  · rename_i a v ha
    obtain ⟨fa,hv⟩ := post a _ ha
    obtain ⟨ti,tj,tr,tb,tw,tp⟩ := bound a v hv fa
    refine ⟨?_, ?_, ?_, ?_, ?_, tp⟩ <;> dsimp only
    · omega
    · omega
    · omega
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; unfold textLoopWork at *; omega

/-- The strip loop needs one final IDS even when the remaining count is zero. -/
theorem TextContract.stripLoop (h : TextContract L src inv c cap) (hp : TextInputs L p)
    (hs : inv s) (f : Fits L st.region) (n : Nat) :
    StripBound L inv cap n (meterStripLoop p src c n st s) := by
  induction n generalizing st s with
  | zero =>
    obtain ⟨w,post⟩ := h.int .iads s hs
    rw [meterStripLoop]
    refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, ?_, ?_⟩
    · dsimp only; omega
    · intro a v ha
      dsimp only at ha
      split at ha <;> cases ha
      exact ⟨f, post _ _ (by assumption)⟩
  | succ n ih =>
    obtain ⟨w,post⟩ := h.int .iads s hs
    rw [meterStripLoop]
    split
    · exact ⟨Nat.le_add_right .., Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        by dsimp only; omega, fun _ _ ok => by cases ok⟩
    · rename_i ids u hu
      obtain ⟨i,j,r,b,z,tp⟩ := nextSeries h hp (post ids u hu) f ids n
        (meterStripLoop p src c n) (fun a v hv fa => ih hv fa)
      exact ⟨Nat.add_le_add_left i 1, j,r,b, Nat.add_le_add (Nat.add_le_add_left w 1) z, tp⟩

private def textBody (p : Params) (src : Source σ) (c : TextCharges σ)
    (st : Loop) (s : σ) : Nat → TextStepMeter σ
  | 0 => ⟨.ok (st,s), 0, 0, 0, 0, 0⟩
  | n+1 => series (meterTextNext p src c st s none) (meterStripLoop p src c n)

private theorem textBody_bound (h : TextContract L src inv c cap) (hp : TextInputs L p)
    (hs : inv s) (f : Fits L st.region) (n : Nat) :
    TextSeriesBound L inv cap n (textBody p src c st s n) := by
  cases n with
  | zero =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      fun _ _ ok => by cases ok; exact ⟨f,hs⟩⟩
  | succ n =>
    exact nextSeries h hp hs f none n (meterStripLoop p src c n)
      (fun _ _ hv fa => h.stripLoop hp hv fa n)

/-- Include the initial DT read and allocate SBREG only on its success. -/
def meterTextLoop (p : Params) (src : Source σ) (c : TextCharges σ) (s : σ) :
    TextStepMeter σ :=
  let w := 1 + c.int .iadt s
  match src.value .iadt s with
  | .error e => ⟨.error e, 1, 0, 0, 0, w⟩
  | .ok (dt,u) =>
    let st := Text.initLoop p dt
    let t := textBody p src c st u p.numInstances
    let alloc := st.region.data.size
    ⟨t.out, 1 + t.ints, t.ids, t.refinements, alloc + t.bytes, w + alloc + t.work⟩

/-- Erasure at the loop boundary exposes the final instance counter. -/
theorem meterTextLoop_eq (p : Params) (src : Source σ) (c : TextCharges σ) (s : σ) :
    (meterTextLoop p src c s).out = Text.decodeLoop p src s := by
  simp only [meterTextLoop, Text.decodeLoop]
  cases src.value .iadt s with
  | error => rfl
  | ok pair =>
    obtain ⟨dt,u⟩ := pair
    cases p.numInstances with
    | zero => rfl
    | succ n =>
      simp only [textBody, series_out, meterStartStrip_eq, meterStripLoop_eq]
      rfl

/-- Recover the region and source state exactly as in the production API. -/
def TextStepMeter.region (m : TextStepMeter σ) : Except Error (Bitmap × σ) :=
  match m.out with
  | .error e => .error e
  | .ok (st,u) => .ok (st.region,u)

/-- The same result, including errors and the exact final source state. -/
theorem meterDecodeWith_eq (p : Params) (src : Source σ) (c : TextCharges σ) (s : σ) :
    (meterTextLoop p src c s).region = Text.decodeWith p src s := by
  rw [TextStepMeter.region, meterTextLoop_eq, Text.decodeWith]
  cases Text.decodeLoop p src s <;> rfl

/-- Exact input-dependent resource bounds before applying the instance guard.
The initial DT, if successful, is followed by a fill of precisely the requested
size. Subsequent allocation is confined to refinement requests. -/
theorem TextContract.decodeLoop (h : TextContract L src inv c cap) (hp : TextInputs L p)
    (hs : inv s) (d : Dims L p.width p.height) :
    let m := meterTextLoop p src c s
    m.ints ≤ 1 + 9 * p.numInstances ∧ m.ids ≤ p.numInstances ∧
    m.refinements ≤ p.numInstances ∧
    m.bytes ≤ packed p.width p.height + p.numInstances * maxPacked L ∧
    m.work ≤ 1 + cap.int + packed p.width p.height + p.numInstances * textLoopWork L cap ∧
    ∀ a u, m.out = .ok (a,u) → Fits L a.region ∧ inv u := by
  obtain ⟨w,post⟩ := h.value .iadt hs
  simp only [meterTextLoop]
  split
  · exact ⟨Nat.le_add_right .., Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      by dsimp only; omega, fun _ _ ok => by cases ok⟩
  · rename_i dt u hu
    have fit : Fits L (Text.initLoop p dt).region := d
    have size : (Text.initLoop p dt).region.data.size = packed p.width p.height :=
      (d.alloc p.defPixel).2.2.1
    obtain ⟨i,j,r,b,z,tp⟩ := textBody_bound h hp (post _ _ hu) fit p.numInstances
    rw [size]
    exact ⟨Nat.add_le_add_left i 1, j,r,Nat.add_le_add_left b _,
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left w 1) _) z, tp⟩

/-- Guarded budget for a standalone or aggregate text region. -/
def textRegionWork (L : Limits) (cap : TextCap) : Nat :=
  1 + cap.int + maxPacked L + L.maxTextInstances * textLoopWork L cap

/-- The guard bounds the loop on success and error. Every successful bitmap
has the requested dimensions and packed size and preserves the source invariant. -/
theorem TextContract.decodeWith (h : TextContract L src inv c cap) (hp : TextInputs L p)
    (hs : inv s) (d : Dims L p.width p.height) (n : p.numInstances ≤ L.maxTextInstances) :
    let m := meterTextLoop p src c s
    m.region = Text.decodeWith p src s ∧
    m.ints ≤ 1 + 9 * L.maxTextInstances ∧ m.ids ≤ L.maxTextInstances ∧
    m.refinements ≤ L.maxTextInstances ∧
    m.bytes ≤ (L.maxTextInstances + 1) * maxPacked L ∧
    m.work ≤ textRegionWork L cap ∧
    ∀ b u, Text.decodeWith p src s = .ok (b,u) →
      b.width = p.width ∧ b.height = p.height ∧ b.data.size = packed p.width p.height ∧
      Fits L b ∧ inv u := by
  obtain ⟨i,j,r,bytes,w,post⟩ := h.decodeLoop hp hs d
  refine ⟨meterDecodeWith_eq .., by omega, Nat.le_trans j n, Nat.le_trans r n, ?_, ?_, ?_⟩
  · rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans bytes (Nat.add_le_add d.bytes (Nat.mul_le_mul_right _ n))
  · exact Nat.le_trans w (Nat.add_le_add (Nat.add_le_add_left d.bytes _) (Nat.mul_le_mul_right _ n))
  · intro b u ok
    unfold Text.decodeWith at ok
    split at ok
    · rename_i a v ha
      cases ok
      obtain ⟨hw,hh,_⟩ := Text.decodeLoop_spec ha
      rw [meterTextLoop_eq] at post
      refine ⟨hw,hh,?_,post a _ ha⟩
      rw [a.region.size_eq, hw, hh]
      rfl
    · contradiction

/-- The successful guard used by both standalone region decoders supplies
the dimension, instance and symbol limits in one step. -/
theorem text_checkRegion_ok (L : Limits) (hd : TextRegionHeader) (symbols off : Nat) :
    Text.checkRegion L hd symbols off = .ok () ↔
      Dims L hd.region.width hd.region.height ∧ hd.numInstances ≤ L.maxTextInstances ∧
        symbols ≤ L.maxSymbolsTotal := by
  rw [← check_ok (s := .text) (o := off)]
  change _ ↔ _ ∧ hd.numInstances ≤ L.get .textInstances ∧ symbols ≤ L.get .symbolsTotal
  rw [← L.check_ok_iff .textInstances hd.numInstances .text off,
    ← L.check_ok_iff .symbolsTotal symbols .text off]
  cases h₁ : checkBitmapSize L hd.region.width hd.region.height .text off <;>
    cases h₂ : L.check .textInstances hd.numInstances .text off <;>
    simp [Text.checkRegion, bind, Except.bind, h₁, h₂]

/-- Exact failure when the instance count exceeds its cap after the size
guard, regardless of symbol count or remaining payload. -/
theorem text_count_error (L : Limits) (hd : TextRegionHeader) (symbols off : Nat)
    (d : Dims L hd.region.width hd.region.height) (n : L.maxTextInstances < hd.numInstances) :
    Text.checkRegion L hd symbols off =
      .error (.limitExceeded .textInstances .text off hd.numInstances L.maxTextInstances) := by
  have hs := (check_ok (s := .text) (o := off)).mpr d
  have hn := (L.check_eq_error_iff .textInstances hd.numInstances .text off).mpr n
  simp only [Text.checkRegion, hs, bind, Except.bind, hn]
  rfl

/-- Both region entry points short-circuit before fresh contexts, the
initial DT and SBREG on any failed common guard. -/
theorem text_guard_error (L : Limits) (hd : TextRegionHeader) (symbols : Array Bitmap)
    (r : Reader) (len : Nat) (tb : Text.HuffTables) (e : Error)
    (h : Text.checkRegion L hd symbols.size r.pos = .error e) :
    (hd.flags.huff = false → Text.decodeRegion L hd symbols len r = .error e) ∧
    Text.decodeRegionHuffman L hd symbols tb r = .error e := by
  constructor
  · intro ordinary
    simp [Text.decodeRegion, ordinary, h, bind, Except.bind]
  · simp [Text.decodeRegionHuffman, h, bind, Except.bind]

end JBIG2.Resources
