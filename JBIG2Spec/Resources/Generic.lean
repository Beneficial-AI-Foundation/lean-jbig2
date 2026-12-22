import JBIG2Spec.Resources.MQ
import JBIG2Spec.GenericEquiv

/-!
# Generic region resources (Plan §4 S3, T.88 6.2.5 and 7.4.6)

The work unit here is one row dispatch, one copied byte or one pixel visit.
Each permits at most one MQ step. A general pixel also scans at most sixteen
offsets. The proofs follow the packed recursions, including zero-sized images,
skipped pixels, the final register byte and typical prediction.
The MQ index lists witness the executed state changes in proofs only.
-/

namespace JBIG2.Resources

open MQ (Dec)
open Spec.Generic (Template)

/-- A packed computation with at most `ticks` MQ steps. The output buffer retains
its dimensions. The actual final registers and contexts arise by stepping the
input decoder through the indicated sequence of indices. -/
def PackedRun (b : Bitmap) (d : Dec) (ticks : Nat) (out : Bitmap × Dec) : Prop :=
  out.1.width = b.width ∧ out.1.height = b.height ∧
    ∃ indices : List Nat, indices.length ≤ ticks ∧ out.2 = indices.foldl Dec.step d

variable {b a : Bitmap} {d t : Dec} {n m : Nat} {out : Bitmap × Dec}

/-- A computation with no decisions and no dimension change. -/
theorem PackedRun.idle (d : Dec) (n : Nat) (hw : a.width = b.width)
    (hh : a.height = b.height) : PackedRun b d n (a, d) :=
  ⟨hw, hh, [], Nat.zero_le _, rfl⟩

/-- A single optional decision, with a dimension-preserving update. -/
theorem PackedRun.tick (d : Dec) (takeStep : Bool) (i : Nat) (hw : a.width = b.width)
    (hh : a.height = b.height) :
    PackedRun b d 1 (a, if takeStep then d.step i else d) := by
  cases takeStep
  · exact idle d 1 hw hh
  · exact ⟨hw, hh, [i], Nat.le_refl _, rfl⟩

/-- Sequence two bounded computations, adding their step budgets. -/
theorem PackedRun.seq (r : PackedRun b d n (a, t)) (q : PackedRun a t m out) :
    PackedRun b d (n + m) out := by
  obtain ⟨w, h, is, hi, ht⟩ := r
  obtain ⟨w', h', js, hj, ho⟩ := q
  change t = _ at ht
  exact ⟨w'.trans w, h'.trans h, is ++ js, by rw [List.length_append]; omega,
    by rw [List.foldl_append, ← ht, ho]⟩

/-- A shorter computation also satisfies any larger budget. -/
theorem PackedRun.weaken (r : PackedRun b d n out) (h : n ≤ m) : PackedRun b d m out := by
  obtain ⟨w, ht, is, hi, e⟩ := r
  exact ⟨w, ht, is, Nat.le_trans hi h, e⟩

/-- Neither buffer nor context count changes under the computation. -/
theorem PackedRun.storage (r : PackedRun b d n out) :
    out.1.data.size = b.data.size ∧ out.2.cx.size = d.cx.size := by
  obtain ⟨w, h, is, hlen, e⟩ := r
  refine ⟨by rw [out.1.size_eq, b.size_eq, w, h], ?_⟩
  rw [e]
  clear e hlen
  induction is generalizing d with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons, ih, step_size]

/-- Reify the step witness as a trace in the MQ resource model. -/
theorem PackedRun.decisions (r : PackedRun b d n out) :
    ∃ count shifts, count ≤ n ∧ Decisions d count shifts out.2 ∧
      shifts ≤ 16 * n ∧ out.2.pos ≤ d.pos + shifts := by
  have trace (indices : List Nat) (d : Dec) :
      ∃ k, Decisions d indices.length k (indices.foldl Dec.step d) := by
    induction indices generalizing d with
    | nil => exact ⟨0, .done d⟩
    | cons i is ih =>
      obtain ⟨k, tr⟩ := ih (d.step i)
      exact ⟨stepShifts d i + k, .more i tr⟩
  obtain ⟨_, _, is, h, e⟩ := r
  obtain ⟨k, tr⟩ := trace is d
  rw [e]
  exact ⟨is.length, k, h, tr, Nat.le_trans tr.bounds.2.1 (Nat.mul_le_mul_left 16 h),
    tr.bounds.2.2⟩

/-- Every validation outcome has a bounded context request, including the
extended template (16 bits) and failed validation (zero contexts). -/
theorem generic_context_count (p : Generic.Params) : Generic.contextCount p ≤ 65536 := by
  unfold Generic.contextCount
  split
  · exact Nat.zero_le _
  · rename_i t _ _
    cases t <;> decide

/-- A successful validation bounds every context scan and its input AT list. -/
theorem generic_offsets {p : Generic.Params} {t : Template} {offs : List (Int × Int)}
    (v : Generic.validate p = some (t, offs)) :
    p.atPixels.length = t.atCount ∧ t.atCount ≤ 12 ∧ offs.length = t.bits ∧ t.bits ≤ 16 := by
  unfold Generic.validate Spec.Generic.validate at v
  split at v
  · cases v
  · split at v
    · rcases ho : Template.offsets _ p.specCore.atPixels with _ | os
      · rw [ho] at v; cases v
      · rw [ho] at v
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at v
        obtain ⟨rfl, rfl⟩ := v
        refine ⟨?_, by cases ‹Template› <;> decide, Spec.Generic.offsets_length ho,
          by cases ‹Template› <;> decide⟩
        change p.specCore.atPixels.length = _
        unfold Template.offsets at ho
        split at ho <;> first | contradiction | (rename_i he _; rw [he]; rfl)
    · cases v

/-- Even before validation, a parsed generic header supplies at most twelve ATs. -/
theorem generic_at_bound {r s : Reader} {hdr : GenericRegionHeader}
    (ok : parseGenericRegionHeader r = .ok (hdr, s)) : hdr.atPixels.length ≤ 12 := by
  rw [(parseGenericRegionHeader_spec ok).2.2.1]
  unfold GenericFlags.atCount
  repeat' first | decide | split

/-- A typical row runs the byte-copy loop, with no entropy decisions. -/
theorem generic_copy (y n c : Nat) (b : Bitmap) (d : Dec) :
    PackedRun b d n (Generic.copyRow y n c b, d) := by
  induction n generalizing c b with
  | zero => exact .idle _ _ rfl rfl
  | succ n ih =>
    rw [Generic.copyRow, Nat.add_comm]
    apply PackedRun.seq _ (ih _ _)
    exact .idle _ _ (Bitmap.width_setByte ..) (Bitmap.height_setByte ..)

/-- Every general pixel visits at most one context, with no step for a skip. -/
theorem generic_general (offs : List (Int × Int)) (skip : Option Bitmap)
    (y n x : Nat) (b : Bitmap) (d : Dec) :
    PackedRun b d n (Generic.generalRow offs skip y n x b d) := by
  induction n generalizing b d x with
  | zero => exact .idle _ _ rfl rfl
  | succ n ih =>
    rw [Generic.generalRow, Nat.add_comm]
    split
    · apply PackedRun.seq _ (ih _ _ _)
      exact .idle _ _ (Bitmap.width_set ..) (Bitmap.height_set ..)
    · apply PackedRun.seq _ (ih _ _ _)
      exact .tick _ true _ (Bitmap.width_set ..) (Bitmap.height_set ..)

/-- The register loop consumes one pixel per iteration, including the final
iteration which flushes a byte without recursing. -/
theorem generic_fast (sh : Generic.Shape) (skip : Option Bitmap) (y n x : Nat)
    (b : Bitmap) (d : Dec) (pd ppd ob : UInt32) :
    PackedRun b d n (Generic.fastRow sh skip y n x b d pd ppd ob) := by
  induction n generalizing x b d pd ppd ob with
  | zero => exact .idle _ _ rfl rfl
  | succ n ih =>
    have pixel (a : Bitmap) (hw : a.width = b.width) (hh : a.height = b.height) :
        PackedRun b d 1 (a, if Generic.skipAt skip x y then d else d.step (sh.context pd ppd ob).toNat) := by
      split
      · exact .idle _ _ hw hh
      · exact .tick _ true _ hw hh
    rw [Generic.fastRow]
    dsimp only
    split
    · subst n
      exact pixel _ (Bitmap.width_setByte ..) (Bitmap.height_setByte ..)
    · rw [Nat.add_comm]
      split
      · apply PackedRun.seq _ (ih _ _ _ _ _ _)
        exact pixel _ (Bitmap.width_setByte ..) (Bitmap.height_setByte ..)
      · apply PackedRun.seq _ (ih _ _ _ _ _ _)
        exact pixel _ rfl rfl

/-- The actual row loop executes at most one SLTP decision and at most
`w` pixel decisions per row. The typical branch copies at most `w` bytes. -/
theorem generic_rows (sltp : Nat) (offs : List (Int × Int)) (sh : Option Generic.Shape)
    (tp : Bool) (skip : Option Bitmap) (w n y : Nat) (ltp : Bool) (b : Bitmap) (d : Dec) :
    PackedRun b d ((w + 1) * n) (Generic.rowLoop sltp offs sh tp skip w n y ltp b d) := by
  induction n generalizing y ltp b d with
  | zero => exact .idle _ _ rfl rfl
  | succ n ih =>
    let t := if tp then d.step sltp else d
    let flag := if tp then Bool.xor ltp t.bit else ltp
    have start : PackedRun b d 1 (b,t) := .tick d tp sltp rfl rfl
    have next (a : Bitmap) (d' : Dec) (row : PackedRun b t w (a,d')) :
        PackedRun b d ((w + 1) * (n + 1))
          (Generic.rowLoop sltp offs sh tp skip w n (y+1) flag a d') := by
      rw [Nat.mul_succ]
      exact ((start.seq row).seq (ih _ _ _ _)).weaken (by omega)
    rw [Generic.rowLoop.eq_def]
    dsimp only
    by_cases hf : flag = true
    · rw [ite_eq_left hf]
      apply next
      exact (generic_copy y (Bitmap.strideOf w) 0 b t).weaken (by unfold Bitmap.strideOf; omega)
    · rw [ite_eq_right hf]
      cases sh with
      | none =>
        exact next _ _ (generic_general offs skip y w 0 b t)
      | some shape =>
        simp only [Spec.GenericEquiv.nominalRow_eq]
        exact next _ _ (generic_fast shape skip y w 0 b t (Generic.rowStart b y 1)
          (Generic.rowStart b y 2) 0)

/-- Single-pass budget of row and inner-loop iterations for arithmetic bitmaps. -/
def bitmapTicks (w h : Nat) : Nat := (w + 1) * h

/-- Explicit bounds for row work and general-context offset visits. -/
theorem Dims.ticks {L : Limits} {w h : Nat} (d : Dims L w h) :
    bitmapTicks w h ≤ L.maxPageArea + L.maxPageSide ∧
    w * h * 16 ≤ L.maxPageArea * 16 := by
  unfold bitmapTicks
  rw [Nat.add_mul, Nat.one_mul]
  exact ⟨Nat.add_le_add d.2.2 d.2.1, Nat.mul_le_mul_right 16 d.2.2⟩

/-- One scan of the general context has exactly one lookup per offset.
The head contributes the low bit. -/
theorem generic_context_scan (b : Bitmap) (x y : Nat) (offs : List (Int × Int)) :
    Generic.contextOf b x y offs =
      offs.foldr (fun o v => (b.getI ((x : Int) + o.1) ((y : Int) + o.2)).toNat + 2*v) 0 := by
  induction offs with
  | nil => rfl
  | cons a os ih => rw [Generic.contextOf, ih, List.foldr_cons]

/-- The validated inner decoder starts with exactly one fresh packed image
and continues the caller's decoder, including any previously used contexts. -/
theorem generic_run {p : Generic.Params} (ok : Generic.decode p d = some out) :
    PackedRun (Bitmap.alloc p.width p.height false) d (bitmapTicks p.width p.height) out ∧
    ∃ t offs, Generic.validate p = some (t, offs) ∧
      p.atPixels.length ≤ 12 ∧ offs.length ≤ 16 ∧
      p.width * p.height * offs.length ≤ p.width * p.height * 16 := by
  unfold Generic.decode at ok
  cases h : Generic.validate p with
  | none => rw [h] at ok; cases ok
  | some q =>
    obtain ⟨t, offs⟩ := q
    rw [h] at ok
    cases ok
    obtain ⟨ha, hb, ho, ht⟩ := generic_offsets h
    refine ⟨generic_rows .., t, offs, rfl, ha ▸ hb, ho ▸ ht, ?_⟩
    exact Nat.mul_le_mul_left _ (ho ▸ ht)

/-- Invalid parameters fail before allocating the image or entering the loop. -/
theorem generic_invalid (p : Generic.Params) (d : Dec) :
    Generic.decode p d = none ↔ Generic.validate p = none := by
  unfold Generic.decode
  cases Generic.validate p <;> simp

/-- Successful nested generic decoding satisfies the caller's dimension
budget even if the input MQ contexts are shared with other stages. -/
theorem generic_fits {p : Generic.Params} {L : Limits} (dims : Dims L p.width p.height)
    (ok : Generic.decode p d = some out) :
    out.1.width = p.width ∧ out.1.height = p.height ∧ Fits L out.1 ∧
    out.1.data.size = packed p.width p.height ∧ out.1.data.size ≤ maxPacked L ∧
    out.2.cx.size = d.cx.size ∧
    PackedRun (Bitmap.alloc p.width p.height false) d (L.maxPageArea + L.maxPageSide) out := by
  have run := (generic_run ok).1
  have hw : out.1.width = p.width := run.1
  have hh : out.1.height = p.height := run.2.1
  have f : Fits L out.1 := by rw [Fits, hw, hh]; exact dims
  exact ⟨hw, hh, f, run.storage.1.trans (Bitmap.alloc _ _ false).size_eq, f.bytes,
    run.storage.2, run.weaken dims.ticks.1⟩

/-- The context storage used by a fresh region, including zero on validation failure. -/
def genericStart (p : Generic.Params) (r : Reader) : Dec :=
  Dec.ofReader r (MQ.freshContexts (Generic.contextCount p))

/-- Initial context count and the allocation bound for all parameters. -/
theorem generic_start_size (p : Generic.Params) (r : Reader) :
    (genericStart p r).cx.size = Generic.contextCount p ∧
    (genericStart p r).cx.size ≤ 65536 := by
  rw [genericStart, ofReader_fresh_size]
  exact ⟨rfl, generic_context_count p⟩

/-- Entry-point rejection in dispatch order. An MMR header belongs to the
separate MMR decoder. The size check precedes validation and fresh contexts. -/
theorem generic_error_iff (L : Limits) (hdr : GenericRegionHeader) (r : Reader) (e : Error) :
    let p := Generic.Params.ofHeader hdr
    Generic.decodeRegion L hdr r = .error e ↔
      (hdr.flags.mmr = true ∧ e = { kind := .unsupported, stage := .generic, offset := r.pos, b := 2 }) ∨
      (hdr.flags.mmr = false ∧
        (SizeFailure L p.width p.height .generic r.pos e ∨
         (Dims L p.width p.height ∧ Generic.validate p = none ∧ Generic.contextCount p = 0 ∧
          e = { kind := .malformed, stage := .generic, offset := r.pos, a := p.gbTemplate, b := 1 }))) := by
  dsimp only
  let p := Generic.Params.ofHeader hdr
  cases hm : hdr.flags.mmr with
  | true =>
    simp [Generic.decodeRegion, hm]
    exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  | false =>
    rw [← check_size_error_iff, ← check_ok (s := .generic) (o := r.pos)]
    cases hc : checkBitmapSize L p.width p.height .generic r.pos with
    | error err =>
      unfold p at hc
      simp [Generic.decodeRegion, hm, hc, bind, Except.bind, eq_comm]
    | ok u =>
      unfold p at hc
      cases hv : Generic.validate p <;> unfold p at hv <;>
        simp [Generic.decodeRegion, hm, hc, bind, Except.bind, Generic.decode, hv,
          Generic.contextCount, pure, Except.pure, eq_comm]
      exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- The successful segment path exposes the exact guarded nested decoder call
for reuse with any of the loop, context and bitmap bounds. -/
theorem generic_region_ok {L : Limits} {hdr : GenericRegionHeader} {r : Reader}
    (ok : Generic.decodeRegion L hdr r = .ok out) :
    let p := Generic.Params.ofHeader hdr
    hdr.flags.mmr = false ∧ Dims L p.width p.height ∧
    Generic.decode p (genericStart p r) = some out ∧ Fits L out.1 ∧
    out.1.data.size ≤ maxPacked L ∧ out.2.cx.size = Generic.contextCount p ∧
    out.2.cx.size ≤ 65536 := by
  let p := Generic.Params.ofHeader hdr
  have result : hdr.flags.mmr = false ∧ Dims L p.width p.height ∧
      Generic.decode p (genericStart p r) = some out := by
    unfold Generic.decodeRegion at ok
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe] at ok
    split at ok
    · cases ok
    · rename_i hm
      split at ok
      · cases ok
      · rename_i hc
        split at ok
        · cases ok
        · rename_i hd
          cases ok
          exact ⟨Bool.eq_false_iff.mpr hm, check_ok.mp hc, hd⟩
  obtain ⟨hm, dims, hd⟩ := result
  obtain ⟨_, _, f, _, bytes, size, _⟩ := generic_fits dims hd
  obtain ⟨exactSize, bound⟩ := generic_start_size p r
  exact ⟨hm, dims, hd, f, bytes, size.trans exactSize, Nat.le_trans (Nat.le_of_eq size) bound⟩

/-- Count the row dispatches plus the exact inner loop lengths selected by
the decoder. The copied-byte branch uses the stride. Both pixel loops visit
the full width, including skips. This instrumented version is proof-only. -/
def meteredGeneric (sltp : Nat) (offs : List (Int × Int)) (sh : Option Generic.Shape)
    (tp : Bool) (skip : Option Bitmap) (w : Nat) :
    Nat → Nat → Bool → Bitmap → Dec → Nat × (Bitmap × Dec)
  | 0, _, _, b, d => (0, b, d)
  | n + 1, y, flag, b, d =>
    let d := if tp then d.step sltp else d
    let flag := if tp then Bool.xor flag d.bit else flag
    let jobs := if flag then Bitmap.strideOf w else w
    let row := if flag then (Generic.copyRow y jobs 0 b, d)
      else match sh with
        | some shape => Generic.nominalRow shape skip y jobs 0 b d (Generic.rowStart b y 1)
            (Generic.rowStart b y 2) 0
        | none => Generic.generalRow offs skip y jobs 0 b d
    let tail := meteredGeneric sltp offs sh tp skip w n (y+1) flag row.1 row.2
    (1 + jobs + tail.1, tail.2)

/-- Erasing the count gives the concrete packed row loop, and all the
selected iteration counts fit the single-pass budget. -/
theorem meteredGeneric_eq (sltp : Nat) (offs : List (Int × Int)) (sh : Option Generic.Shape)
    (tp : Bool) (skip : Option Bitmap) (w n y : Nat) (ltp : Bool) (b : Bitmap) (d : Dec) :
    let m := meteredGeneric sltp offs sh tp skip w n y ltp b d
    m.2 = Generic.rowLoop sltp offs sh tp skip w n y ltp b d ∧ m.1 ≤ bitmapTicks w n := by
  induction n generalizing b d y ltp with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ n ih =>
    dsimp only
    rw [meteredGeneric.eq_def, Generic.rowLoop.eq_def]
    dsimp only
    constructor
    · rw [(ih _ _ _ _).1]
      by_cases hf : (if tp then Bool.xor ltp (if tp then d.step sltp else d).bit else ltp) = true
      · simp only [hf, ↓reduceIte]
      · simp only [hf]
        cases sh <;> rfl
    · have hb : ∀ a t flag, (meteredGeneric sltp offs sh tp skip w n (y+1) flag a t).1 ≤
          (w+1)*n := fun a t flag => (ih (y+1) flag a t).2
      rw [bitmapTicks, Nat.mul_succ]
      apply Nat.le_trans (Nat.add_le_add_left (hb _ _ _) _)
      have : Bitmap.strideOf w ≤ w := by unfold Bitmap.strideOf; omega
      split <;> split <;> omega

/-- For every successful nested decode, the instrumented loop produces its
actual output with a bounded count of row, pixel and byte iterations. -/
theorem generic_metered {p : Generic.Params} {L : Limits} (dims : Dims L p.width p.height)
    (ok : Generic.decode p d = some out) :
    ∃ t offs ticks, Generic.validate p = some (t, offs) ∧
      meteredGeneric t.sltpContext offs (Generic.shapeOf offs) p.tpgdon p.skip p.width p.height
        0 false (Bitmap.alloc p.width p.height false) d = (ticks, out) ∧
      ticks ≤ L.maxPageArea + L.maxPageSide ∧
      p.width * p.height * offs.length ≤ L.maxPageArea * 16 := by
  obtain ⟨_, t, offs, hv, _, _, hlen⟩ := generic_run ok
  unfold Generic.decode at ok
  rw [hv] at ok
  cases ok
  have hm := meteredGeneric_eq t.sltpContext offs (Generic.shapeOf offs) p.tpgdon p.skip p.width
    p.height 0 false (Bitmap.alloc p.width p.height false) d
  exact ⟨t, offs, _, hv, Prod.ext rfl hm.1, Nat.le_trans hm.2 dims.ticks.1,
    Nat.le_trans hlen dims.ticks.2⟩

end JBIG2.Resources
