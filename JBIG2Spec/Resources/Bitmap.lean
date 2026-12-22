import JBIG2.Page
import JBIG2Spec.CombineEquiv

/-!
# Guarded bitmap storage and work (Plan §4 S3, T.88 7.4.1, 7.4.8 and 8.2)

Sizes count logical bytes including per-row padding. Work counts calls to the
packed row and byte loops, pushes for allocation or growth and bytes extracted
by cropping. Runtime object headers, capacity rounding and sharing are outside
these counts. A failing guard returns before the guarded operation.
-/

namespace JBIG2.Resources

/-- Complete failure condition of a scalar guard, with its exact diagnostic. -/
theorem check_error_iff (L : Limits) (k : LimitKind) (n : Nat) (s : Stage) (o : Nat) (e : Error) :
    L.check k n s o = .error e ↔
      e = Error.limitExceeded k s o n (L.get k) ∧ L.get k < n := by
  refine ⟨Limits.check_error, ?_⟩
  rintro ⟨rfl, h⟩
  exact (L.check_eq_error_iff k n s o).2 h

/-- The actual work guard uses both the absolute and input-dependent budgets. -/
theorem segment_work (L : Limits) (bytes n : Nat) (s : Stage) (o : Nat) :
    (L.forSegment bytes).check .work n s o =
      if n ≤ L.maxWork ∧ n ≤ L.workBase + bytes * L.workPerByte then .ok ()
      else .error (Error.limitExceeded .work s o n
        (min L.maxWork (L.workBase + bytes * L.workPerByte))) := by
  simp only [Limits.check, Limits.get, Limits.work_fits]
  rfl

/-- Checked dimensions. Zero sides still require the opposite side check. -/
def Dims (L : Limits) (w h : Nat) : Prop :=
  w ≤ L.maxPageSide ∧ h ≤ L.maxPageSide ∧ w * h ≤ L.maxPageArea

/-- Resource invariant for a materialized packed bitmap. -/
def Fits (L : Limits) (b : Bitmap) : Prop := Dims L b.width b.height

/-- Packed allocation request, in bytes. -/
def packed (w h : Nat) : Nat := Bitmap.strideOf w * h

/-- Upper bound allowing seven padding bits per row and at most one byte per pixel. -/
def maxPacked (L : Limits) : Nat :=
  min L.maxPageArea ((L.maxPageArea + 7 * L.maxPageSide) / 8)

variable {L : Limits} {w h : Nat} {s : Stage} {o : Nat} {e : Error} {b : Bitmap}

/-- Restrict either dimension without invalidating the checks. -/
theorem Dims.shrink (d : Dims L w h) {u v : Nat} (hu : u ≤ w) (hv : v ≤ h) :
    Dims L u v :=
  ⟨Nat.le_trans hu d.1, Nat.le_trans hv d.2.1, Nat.le_trans (Nat.mul_le_mul hu hv) d.2.2⟩

/-- Segment-specific work budgets do not change the bitmap invariant. -/
@[simp] theorem dims_forSegment (L : Limits) (n w h : Nat) :
    Dims (L.forSegment n) w h ↔ Dims L w h := Iff.rfl

/-- Relate the size guard directly to the reusable invariant. -/
theorem check_ok : checkBitmapSize L w h s o = .ok () ↔ Dims L w h :=
  checkBitmapSize_ok_iff L w h s o

/-- Left-to-right guard failure. Height is tested only after width, area only
after both sides. The offset, stage, request and bound are all preserved. -/
def SizeFailure (L : Limits) (w h : Nat) (s : Stage) (o : Nat) (e : Error) : Prop :=
  (L.maxPageSide < w ∧ e = Error.limitExceeded .pageSide s o w L.maxPageSide) ∨
  (w ≤ L.maxPageSide ∧ L.maxPageSide < h ∧ e = Error.limitExceeded .pageSide s o h L.maxPageSide) ∨
  (w ≤ L.maxPageSide ∧ h ≤ L.maxPageSide ∧ L.maxPageArea < w * h ∧
    e = Error.limitExceeded .pageArea s o (w * h) L.maxPageArea)

/-- All failing paths of the real size check, in both directions. -/
theorem check_size_error_iff :
    checkBitmapSize L w h s o = .error e ↔ SizeFailure L w h s o e := by
  by_cases hw : w ≤ L.maxPageSide <;> by_cases hh : h ≤ L.maxPageSide <;>
    by_cases ha : w * h ≤ L.maxPageArea <;>
    simp [checkBitmapSize, Limits.check, Limits.get, bind, Except.bind, SizeFailure,
      ← Nat.not_le, hw, hh, ha, eq_comm (a := e)]

/-- Size failure always names an exceeded bound and excludes successful dimensions. -/
theorem SizeFailure.exceeded (f : SizeFailure L w h s o e) :
    ¬ Dims L w h ∧ e.stage = s ∧ e.offset = o ∧ e.b < e.a ∧
      (e.kind = .limitExceeded .pageSide ∨ e.kind = .limitExceeded .pageArea) := by
  rcases f with ⟨hw, rfl⟩ | ⟨_, hh, rfl⟩ | ⟨_, _, ha, rfl⟩ <;>
    simp [Dims, Error.limitExceeded] <;> omega

/-- A failed bitmap constructor has exactly the guard's first failure. -/
theorem new_error_iff (fill : Bool) :
    Bitmap.new L w h fill s o = .error e ↔ SizeFailure L w h s o e := by
  rw [Bitmap.new_eq, ← check_size_error_iff]
  cases checkBitmapSize L w h s o <;> simp [bind, Except.bind, pure, Except.pure]

/-- The actual byte count is bounded even for many narrow rows. -/
theorem Dims.bytes (d : Dims L w h) : packed w h ≤ maxPacked L := by
  have h₁ : Bitmap.strideOf w ≤ w := by unfold Bitmap.strideOf; omega
  have h₂ : Bitmap.strideOf w * 8 ≤ w + 7 := by unfold Bitmap.strideOf; omega
  have ha := Nat.le_trans (Nat.mul_le_mul_right h h₁) d.2.2
  have hp := Nat.mul_le_mul_right h h₂
  rw [Nat.add_mul, Nat.mul_right_comm] at hp
  have hc := Nat.le_trans hp (Nat.add_le_add d.2.2 (Nat.mul_le_mul_left 7 d.2.1))
  unfold packed maxPacked
  omega

/-- Bound an arbitrary packed buffer by its checked shape. -/
theorem Fits.bytes (f : Fits L b) : b.data.size ≤ maxPacked L := by
  rw [b.size_eq]
  exact Dims.bytes f

/-- The allocated buffer contains exactly the requested number of packed bytes. -/
theorem Dims.alloc (d : Dims L w h) (fill : Bool) :
    Fits L (Bitmap.alloc w h fill) ∧
    (Bitmap.alloc w h fill).data = Bitmap.pushN (ByteArray.emptyWithCapacity (packed w h))
      (if fill then 0xFF else 0) (packed w h) ∧
    (Bitmap.alloc w h fill).data.size = packed w h ∧ packed w h ≤ maxPacked L :=
  ⟨d, rfl, (Bitmap.alloc w h fill).size_eq, d.bytes⟩

/-- A successful guarded allocation has the requested dimensions and exact byte count. -/
theorem new_ok {fill : Bool} (ok : Bitmap.new L w h fill s o = .ok b) :
    b.width = w ∧ b.height = h ∧ Fits L b ∧ b.data.size = packed w h ∧
    b.data.size ≤ maxPacked L := by
  obtain ⟨rfl, d⟩ := Bitmap.eq_alloc_of_new ok
  exact ⟨rfl, rfl, d, (Bitmap.alloc w h fill).size_eq, Fits.bytes d⟩

/-- Exact growth including the no-op case. -/
theorem grow_size (b : Bitmap) (h : Nat) (fill : Bool) :
    (b.growTo h fill).width = b.width ∧ (b.growTo h fill).height = max b.height h ∧
    (b.growTo h fill).data.size = b.data.size + packed b.width (h - b.height) := by
  unfold Bitmap.growTo
  split
  · simp [Bitmap.size_pushN, packed, Nat.max_eq_right (by assumption : b.height ≤ h)]
  · have : h ≤ b.height := by omega
    simp [Nat.max_eq_left this, Nat.sub_eq_zero_of_le this, packed]

/-- Checked growth bounds both the resulting buffer and the number of pushes. -/
theorem Fits.grow (f : Fits L b) (d : Dims L b.width h) (fill : Bool) :
    Fits L (b.growTo h fill) ∧ b.data.size + packed b.width (h - b.height) ≤ maxPacked L := by
  obtain ⟨hw, hh, hs⟩ := grow_size b h fill
  have g : Fits L (b.growTo h fill) := by
    rw [Fits, hw, hh]
    cases Nat.le_total b.height h with
    | inl a => rw [Nat.max_eq_right a]; exact d
    | inr a => rw [Nat.max_eq_left a]; exact f
  exact ⟨g, hs ▸ g.bytes⟩

/-- Crop dimensions and the extraction length, including large no-op requests. -/
theorem crop_size (b : Bitmap) (h : Nat) :
    (b.cropTo h).width = b.width ∧ (b.cropTo h).height = min h b.height ∧
    (b.cropTo h).data.size = packed b.width (min h b.height) ∧
    (b.cropTo h).data.size ≤ b.data.size := by
  have hw : (b.cropTo h).width = b.width := by unfold Bitmap.cropTo; split <;> rfl
  have hh : (b.cropTo h).height = min h b.height := by
    unfold Bitmap.cropTo; split
    · change h = _; omega
    · omega
  refine ⟨hw, hh, ?_, ?_⟩ <;> rw [(b.cropTo h).size_eq, hw, hh]
  · rfl
  · rw [b.size_eq]; exact Nat.mul_le_mul_left _ (Nat.min_le_right ..)

/-- Cropping never needs a second dimension guard. -/
theorem Fits.crop (f : Fits L b) (h : Nat) : Fits L (b.cropTo h) := by
  obtain ⟨hw, hh, _⟩ := crop_size b h
  rw [Fits, hw, hh]
  exact Dims.shrink f (Nat.le_refl _) (Nat.min_le_right ..)

/-- Mutation by a single decision preserves the checked shape. -/
theorem Fits.set (f : Fits L b) (x y : Nat) (v : Bool) : Fits L (b.set x y v) := by
  simpa only [Fits, Bitmap.width_set, Bitmap.height_set] using f

/-- The inner loop of composition retains the buffer shape at every byte count. -/
theorem Fits.row (f : Fits L b) (op : CombOp) (src : Bitmap) (sy lo hi r yy c p n : Nat) :
    Fits L (Bitmap.combineRow op src sy lo hi r yy b c p n) := by
  rw [Fits, Bitmap.width_combineRow, Bitmap.height_combineRow]
  exact f

/-- The outer loop retains the checked shape at every row count. -/
theorem Fits.rows (f : Fits L b) (op : CombOp) (src : Bitmap) (lo hi r c p nc yy sy n : Nat) :
    Fits L (Bitmap.combineRows op src lo hi r c p nc b yy sy n) := by
  rw [Fits, Bitmap.width_combineRows, Bitmap.height_combineRows]
  exact f

/-- The clipped byte count per row and row count, both zero for an empty overlap. -/
def combineCounts (dst src : Bitmap) (x y : Int) : Nat × Nat :=
  let x₀ := max x 0
  let x₁ := min (x + src.width) dst.width
  let y₀ := max y 0
  let y₁ := min (y + src.height) dst.height
  if x₀ < x₁ ∧ y₀ < y₁ then
    ((x₁.toNat - 1) / 8 + 1 - x₀.toNat / 8, (y₁ - y₀).toNat)
  else (0, 0)

/-- The two components of `combineCounts` are precisely the inner and outer
loop arguments. Zero rows reduce to the unchanged destination. -/
theorem combine_eq_loop (dst src : Bitmap) (x y : Int) (op : CombOp) :
    dst.combine src x y op =
      let lo := (max x 0).toNat
      let hi := (min (x + src.width) dst.width).toNat
      let r := ((-x) % 8).toNat
      let c := lo / 8
      let p := ((c : Int) - (x + r) / 8 + 1).toNat
      let counts := combineCounts dst src x y
      Bitmap.combineRows op src lo hi r c p counts.1 dst (max y 0).toNat
        (max y 0 - y).toNat counts.2 := by
  rw [Bitmap.combine_eq]
  unfold combineCounts
  dsimp only
  split <;> rfl

/-- Each row visits at most one stride, the row loop at most the destination
height, and the total number of byte updates at most the buffer size. -/
theorem combine_bounds (dst src : Bitmap) (x y : Int) :
    let n := combineCounts dst src x y
    n.1 ≤ Bitmap.strideOf dst.width ∧ n.2 ≤ dst.height ∧ n.1 * n.2 ≤ dst.data.size := by
  suffices a : (combineCounts dst src x y).1 ≤ Bitmap.strideOf dst.width ∧
      (combineCounts dst src x y).2 ≤ dst.height from
    ⟨a.1, a.2, dst.size_eq.symm ▸ Nat.mul_le_mul a.1 a.2⟩
  unfold combineCounts Bitmap.strideOf
  dsimp only
  split
  · constructor <;> dsimp only <;> omega
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Composition needs only a checked destination, for any signed placement. -/
theorem Fits.combine (f : Fits L b) (src : Bitmap) (x y : Int) (op : CombOp) :
    Fits L (b.combine src x y op) := by
  rw [Fits, Bitmap.width_combine, Bitmap.height_combine]
  exact f

/-- Limits on storage and loop iterations independent of the source size. -/
theorem Fits.combine_work (f : Fits L b) (src : Bitmap) (x y : Int) (op : CombOp) :
    let n := combineCounts b src x y
    (b.combine src x y op).data.size = b.data.size ∧
    n.2 ≤ L.maxPageSide ∧ n.1 * n.2 ≤ maxPacked L := by
  obtain ⟨_, hr, hw⟩ := combine_bounds b src x y
  refine ⟨?_, Nat.le_trans hr f.2.1, Nat.le_trans hw f.bytes⟩
  rw [(b.combine src x y op).size_eq, Bitmap.width_combine, Bitmap.height_combine, b.size_eq]

private theorem pad_size (d : ByteArray) (s : Nat) (k v : UInt8) (h : Nat) :
    (Bitmap.padRows d s k v h).size = d.size := by
  induction h generalizing d with
  | zero => rfl
  | succ h ih =>
    rw [Bitmap.padRows]
    rw [ih]
    split
    · exact Bitmap.byteArray_size_set ..
    · rfl

/-- Raster export changes padding bits only and needs no additional image rows. -/
theorem pbm_size (b : Bitmap) (pad : Bool) : (b.pbm pad).size = b.data.size := by
  unfold Bitmap.pbm
  dsimp only
  split
  · rfl
  · exact pad_size ..

/-- Initial page allocation, including the zero-row buffer for unknown height. -/
theorem page_new (L : Limits) (pi : PageInfo) (o : Nat) :
    let h := if pi.height = unknownPageHeight then 0 else pi.height
    match PageState.new L pi o with
    | .error e => SizeFailure L pi.width h .page o e
    | .ok st => st.limits = L ∧ st.bitmap.width = pi.width ∧ st.bitmap.height = h ∧
        Fits L st.bitmap ∧ st.bitmap.data.size = packed pi.width h ∧
        st.bitmap.data.size ≤ maxPacked L := by
  unfold PageState.new
  dsimp only
  cases hb : checkBitmapSize L pi.width (if pi.height = unknownPageHeight then 0 else pi.height)
      .page o with
  | error e => exact check_size_error_iff.mp hb
  | ok a =>
    have d := check_ok.mp hb
    exact ⟨rfl, rfl, rfl, d, (Bitmap.alloc _ _ _).size_eq, Fits.bytes d⟩

/-- A growth request can fail only for an unknown height and a strict increase.
In that case every oversize request fails at the same guard as initial allocation. -/
theorem ensure_error_iff (st : PageState) (h o : Nat) (e : Error) :
    st.ensureRows h o = .error e ↔ st.unknownHeight = true ∧ st.bitmap.height < h ∧
      SizeFailure st.limits st.bitmap.width h .page o e := by
  rw [← check_size_error_iff]
  unfold PageState.ensureRows
  cases st.unknownHeight <;> by_cases hh : h ≤ st.bitmap.height <;>
    simp [hh, ← Nat.not_le, bind, Except.bind, pure, Except.pure]
  cases checkBitmapSize st.limits st.bitmap.width h .page o <;> simp

/-- A successful growth request preserves limits and width. The exact new height
distinguishes a known page from an unknown one. The increase counts pushes. -/
theorem ensure_ok {st st' : PageState} (f : Fits st.limits st.bitmap)
    (ok : st.ensureRows h o = .ok st') :
    st'.limits = st.limits ∧ st'.bitmap.width = st.bitmap.width ∧
    st'.bitmap.height = (if st.unknownHeight then max st.bitmap.height h else st.bitmap.height) ∧
    Fits st.limits st'.bitmap ∧ st'.bitmap.data.size =
      st.bitmap.data.size + packed st.bitmap.width (st'.bitmap.height - st.bitmap.height) ∧
    st'.bitmap.data.size ≤ maxPacked st.limits := by
  unfold PageState.ensureRows at ok
  split at ok
  · rename_i same
    cases ok
    refine ⟨rfl, rfl, ?_, f, ?_, f.bytes⟩
    · split
      · rename_i hu
        simp [hu] at same
        exact (Nat.max_eq_left same).symm
      · rfl
    · simp [packed]
  · rename_i grow
    simp at grow
    cases hc : checkBitmapSize st.limits st.bitmap.width h .page o with
    | error e => rw [hc] at ok; cases ok
    | ok u =>
      rw [hc] at ok
      cases ok
      have d := check_ok.mp hc
      have g := (f.grow d st.defaultPixel).1
      obtain ⟨hw, hh, hs⟩ := grow_size st.bitmap h st.defaultPixel
      refine ⟨rfl, hw, ?_, g, ?_, g.bytes⟩
      · simpa [grow.1] using hh
      · simpa only [hh, Nat.max_eq_right (Nat.le_of_lt grow.2)] using hs

/-- Finish never grows the buffer. A missing final height takes the malformed path
without any extraction. -/
theorem finish_bounds (st : PageState) (o : Nat) (f : Fits L st.bitmap) :
    match st.finish o with
    | .error e => st.finalHeight = none ∧ e = Error.malformed .page o 0 6
    | .ok a => Fits L a ∧ a.data.size ≤ st.bitmap.data.size ∧ a.data.size ≤ maxPacked L := by
  unfold PageState.finish
  cases st.finalHeight with
  | none => exact ⟨rfl, rfl⟩
  | some n => exact ⟨f.crop n, (crop_size st.bitmap n).2.2.2, (f.crop n).bytes⟩

end JBIG2.Resources
