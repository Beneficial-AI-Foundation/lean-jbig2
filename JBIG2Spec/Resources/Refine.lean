import JBIG2.RefineSegment
import JBIG2Spec.Resources.Generic

/-!
# Refinement resources (Plan §4 S3, T.88 6.3.5 and 7.4.7)

A row dispatch and each pixel visit cost one tick each. An implicit pixel
needs no MQ decision. Offset and typical-value scans have fixed small bounds.
The page-reference path accounts separately for packed allocation requests
and byte updates in composition. Its costs depend on the region dimensions
even at large page offsets and with unallocated default-one rows.
-/

namespace JBIG2.Resources

open MQ (Dec)
open Spec.Refine (Template Offsets)

variable {d : Dec} {out : Bitmap × Dec}

/-- The two refinement templates need at most 8192 contexts. -/
theorem refine_context_count (p : Refine.Params) : Refine.contextCount p ≤ 8192 := by
  unfold Refine.contextCount
  split
  · exact Nat.zero_le _
  · rename_i t _ _
    cases t <;> decide

/-- The general path scans at most thirteen offsets. -/
theorem refine_offsets {p : Refine.Params} {t : Template} {offs : Offsets}
    (v : Refine.validate p = some (t, offs)) :
    p.atPixels.length = t.atCount ∧ t.atCount ≤ 2 ∧
    offs.region.length + offs.reference.length = t.bits ∧ t.bits ≤ 13 := by
  unfold Refine.validate Spec.Refine.validate at v
  split at v
  · cases v
  · split at v
    · rcases ho : Template.offsets _ p.specCore.atPixels with _ | os
      · rw [ho] at v; cases v
      · rw [ho] at v
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at v
        obtain ⟨rfl, rfl⟩ := v
        refine ⟨?_, by cases ‹Template› <;> decide, Spec.Refine.offsets_length ho,
          by cases ‹Template› <;> decide⟩
        change p.specCore.atPixels.length = _
        unfold Template.offsets at ho
        split at ho <;> first | contradiction | (rename_i he _; rw [he]; rfl)
    · cases v

/-- Parsing limits the AT list even when the resulting parameters fail validation. -/
theorem refine_at_bound {r s : Reader} {hdr : RefineRegionHeader}
    (ok : parseRefineRegionHeader r = .ok (hdr, s)) : hdr.atPixels.length ≤ 2 := by
  rw [(parseRefineRegionHeader_spec ok).2.2.1]
  unfold RefineFlags.atCount
  split <;> decide

/-- The context computation folds once over each list. The extra TPGRON
neighbourhood test uses a nine-element list and a separate centre lookup. -/
theorem refine_context_scan (b r : Bitmap) (x y rx ry : Int) (os rs : List (Int × Int)) :
    Spec.Refine.window3.length = 9 ∧
    Refine.contextList b r x y rx ry os rs =
      os.foldr (fun o v => (b.getI (x + o.1) (y + o.2)).toNat + 2 * v)
        (rs.foldr (fun o v => (r.getI (rx + o.1) (ry + o.2)).toNat + 2 * v) 0) := by
  refine ⟨rfl, ?_⟩
  induction os with
  | nil =>
    rw [List.foldr_nil]
    induction rs with
    | nil => rw [Refine.contextList, List.foldr_nil]
    | cons a rs ih => rw [Refine.contextList, ih, List.foldr_cons]
  | cons a os ih => rw [Refine.contextList, ih, List.foldr_cons]

/-- General pixel recursion. Each explicit pixel steps the decoder, each
implicit pixel preserves it. Both branches decrement the same counter. -/
theorem refine_general (offs : Offsets) (ref : Bitmap) (dx dy : Int) (ltp : Bool)
    (y n x : Nat) (b : Bitmap) (d : Dec) :
    PackedRun b d n (Refine.generalRow offs ref dx dy ltp y n x b d) := by
  induction n generalizing b d x with
  | zero => exact .idle _ _ rfl rfl
  | succ n ih =>
    rw [Refine.generalRow, Nat.add_comm]
    split
    · apply PackedRun.seq _ (ih _ _ _)
      exact .idle _ _ (Bitmap.width_set ..) (Bitmap.height_set ..)
    · apply PackedRun.seq _ (ih _ _ _)
      exact .tick _ true _ (Bitmap.width_set ..) (Bitmap.height_set ..)

/-- Register path. Neither a reference byte rollover nor the final output
flush repeats a pixel or asks for a second entropy decision. -/
theorem refine_fast (sh : Refine.Shape) (ref : Bitmap) (ltp : Bool) (y : Nat) (ry : Int)
    (n x jr : Nat) (c : Int) (b : Bitmap) (d : Dec) (pd ob rm r0 rp : UInt32) :
    PackedRun b d n (Refine.fastRow sh ref ltp y ry n x jr c b d pd ob rm r0 rp) := by
  induction n generalizing x jr c b d pd ob rm r0 rp with
  | zero => exact .idle _ _ rfl rfl
  | succ n ih =>
    let w := Refine.window rm r0 rp
    have pixel (a : Bitmap) (hw : a.width = b.width) (hh : a.height = b.height) :
        PackedRun b d 1 (a, if ltp && (w == 0 || w == 0x1FF) then d
          else d.step (sh.context pd ob rm r0 rp).toNat) := by
      split
      · exact .idle _ _ hw hh
      · exact .tick _ true _ hw hh
    rw [Refine.fastRow]
    dsimp only
    by_cases hn : n = 0
    · rw [ite_eq_left hn]
      subst n
      exact pixel _ (Bitmap.width_setByte ..) (Bitmap.height_setByte ..)
    · rw [ite_eq_right hn, Nat.add_comm]
      by_cases hj : jr = 7
      · rw [ite_eq_left hj]
        apply PackedRun.seq _ (ih _ _ _ _ _ _ _ _ _ _)
        apply pixel <;> split <;> simp
      · rw [ite_eq_right hj]
        apply PackedRun.seq _ (ih _ _ _ _ _ _ _ _ _ _)
        apply pixel <;> split <;> simp

/-- Instrument the refinement row loop by summing its dispatches and actual
pixel-loop arguments. Both paths visit exactly the requested width. -/
def meteredRefine (sltp : Nat) (offs : Offsets) (sh : Option Refine.Shape)
    (ref : Bitmap) (dx dy : Int) (tp : Bool) (w : Nat) :
    Nat → Nat → Bool → Bitmap → Dec → Nat × (Bitmap × Dec)
  | 0, _, _, b, d => (0, b, d)
  | n + 1, y, flag, b, d =>
    let d := if tp then d.step sltp else d
    let flag := if tp then Bool.xor flag d.bit else flag
    let row := match sh with
      | some shape =>
        let ry := (y : Int) - dy
        let c := -dx / 8
        let jr := (-dx % 8).toNat
        Refine.fastRow shape ref flag y ry w 0 jr c b d (Generic.rowStart b y 1) 0
          (Refine.refStart ref (ry - 1) c jr) (Refine.refStart ref ry c jr)
          (Refine.refStart ref (ry + 1) c jr)
      | none => Refine.generalRow offs ref dx dy flag y w 0 b d
    let tail := meteredRefine sltp offs sh ref dx dy tp w n (y+1) flag row.1 row.2
    (1 + w + tail.1, tail.2)

/-- Erasure, exact loop count and the MQ trace for every intermediate state. -/
theorem meteredRefine_eq (sltp : Nat) (offs : Offsets) (sh : Option Refine.Shape)
    (ref : Bitmap) (dx dy : Int) (tp : Bool) (w n y : Nat) (ltp : Bool) (b : Bitmap) (d : Dec) :
    let m := meteredRefine sltp offs sh ref dx dy tp w n y ltp b d
    m.2 = Refine.rowLoop sltp offs sh ref dx dy tp w n y ltp b d ∧
    m.1 = bitmapTicks w n ∧ PackedRun b d m.1 m.2 := by
  induction n generalizing b d y ltp with
  | zero => exact ⟨rfl, rfl, .idle _ _ rfl rfl⟩
  | succ n ih =>
    let t := if tp then d.step sltp else d
    let flag := if tp then Bool.xor ltp t.bit else ltp
    have start : PackedRun b d 1 (b,t) := .tick d tp sltp rfl rfl
    dsimp only
    rw [meteredRefine.eq_def, Refine.rowLoop.eq_def]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [(ih _ _ _ _).1]
      cases sh <;> rfl
    · rw [(ih _ _ _ _).2.1, bitmapTicks, bitmapTicks, Nat.mul_succ]
      omega
    · apply PackedRun.seq _ (ih _ _ _ _).2.2
      apply start.seq
      cases sh with
      | none => exact refine_general offs ref dx dy flag y w 0 b t
      | some shape => exact refine_fast shape ref flag y _ w 0 _ _ b t _ _ _ _ _

/-- A nested call (including dictionary and text refinements) starts from
a fresh packed image and uses the supplied contexts. -/
theorem refine_metered {p : Refine.Params} (ok : Refine.decode p d = some out) :
    ∃ t offs, Refine.validate p = some (t, offs) ∧
      meteredRefine t.sltpContext offs (Refine.shapeOf offs) p.reference p.refDX p.refDY
        p.tpgron p.width p.height 0 false (Bitmap.alloc p.width p.height false) d =
        (bitmapTicks p.width p.height, out) ∧
      PackedRun (Bitmap.alloc p.width p.height false) d (bitmapTicks p.width p.height) out ∧
      offs.region.length + offs.reference.length ≤ 13 := by
  unfold Refine.decode at ok
  cases h : Refine.validate p with
  | none => rw [h] at ok; cases ok
  | some q =>
    obtain ⟨t, offs⟩ := q
    rw [h] at ok
    cases ok
    obtain ⟨_, _, ho, ht⟩ := refine_offsets h
    obtain ⟨he, hc, hr⟩ := meteredRefine_eq t.sltpContext offs (Refine.shapeOf offs)
      p.reference p.refDX p.refDY p.tpgron p.width p.height 0 false
      (Bitmap.alloc p.width p.height false) d
    rw [he, hc] at hr
    exact ⟨t, offs, rfl, Prod.ext hc he, hr, ho ▸ ht⟩

/-- Invalid template or AT data return before the bitmap allocation. -/
theorem refine_invalid (p : Refine.Params) (d : Dec) :
    Refine.decode p d = none ↔ Refine.validate p = none := by
  unfold Refine.decode
  cases Refine.validate p <;> simp

/-- Bounds for every checked invocation with an arbitrary input context array. -/
theorem refine_fits {p : Refine.Params} {L : Limits} (dims : Dims L p.width p.height)
    (ok : Refine.decode p d = some out) :
    out.1.width = p.width ∧ out.1.height = p.height ∧ Fits L out.1 ∧
    out.1.data.size = packed p.width p.height ∧ out.1.data.size ≤ maxPacked L ∧
    out.2.cx.size = d.cx.size ∧
    PackedRun (Bitmap.alloc p.width p.height false) d (L.maxPageArea + L.maxPageSide) out := by
  obtain ⟨_, _, _, _, run, _⟩ := refine_metered ok
  have hw : out.1.width = p.width := run.1
  have hh : out.1.height = p.height := run.2.1
  have f : Fits L out.1 := by rw [Fits, hw, hh]; exact dims
  exact ⟨hw, hh, f, run.storage.1.trans (Bitmap.alloc _ _ false).size_eq, f.bytes,
    run.storage.2, run.weaken dims.ticks.1⟩

/-- The actual fresh decoder for a standalone refinement. -/
def refineStart (p : Refine.Params) (r : Reader) : Dec :=
  Dec.ofReader r (MQ.freshContexts (Refine.contextCount p))

/-- The header check comes before validation or any output allocation.
On validation failure the context count is zero. -/
theorem refine_error_iff (L : Limits) (hdr : RefineRegionHeader) (ref : Bitmap)
    (dx dy : Int) (r : Reader) (e : Error) :
    let p := Refine.Params.ofHeader hdr ref dx dy
    Refine.decodeRegion L hdr ref dx dy r = .error e ↔
      SizeFailure L p.width p.height .refine r.pos e ∨
      (Dims L p.width p.height ∧ Refine.validate p = none ∧ Refine.contextCount p = 0 ∧
        e = { kind := .malformed, stage := .refine, offset := r.pos, a := p.grTemplate, b := 1 }) := by
  dsimp only
  rw [← check_size_error_iff, ← check_ok (s := .refine) (o := r.pos)]
  cases hc : checkBitmapSize L (Refine.Params.ofHeader hdr ref dx dy).width
      (Refine.Params.ofHeader hdr ref dx dy).height .refine r.pos with
  | error err => simp [Refine.decodeRegion, hc, bind, Except.bind, eq_comm]
  | ok u =>
    cases hv : Refine.validate (Refine.Params.ofHeader hdr ref dx dy) <;>
      simp [Refine.decodeRegion, hc, bind, Except.bind, Refine.decode, hv,
        Refine.contextCount, pure, Except.pure, eq_comm]
    exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- A successful guarded call exposes both the dimensions and the nested
decoder equation for `refine_metered` and `refine_fits`. -/
theorem refine_region_ok {L : Limits} {hdr : RefineRegionHeader} {ref : Bitmap}
    {dx dy : Int} {r : Reader} (ok : Refine.decodeRegion L hdr ref dx dy r = .ok out) :
    let p := Refine.Params.ofHeader hdr ref dx dy
    Dims L p.width p.height ∧ Refine.decode p (refineStart p r) = some out ∧
    Fits L out.1 ∧ out.1.data.size ≤ maxPacked L ∧ out.2.cx.size = Refine.contextCount p ∧
    out.2.cx.size ≤ 8192 := by
  let p := Refine.Params.ofHeader hdr ref dx dy
  have result : Dims L p.width p.height ∧ Refine.decode p (refineStart p r) = some out := by
    unfold Refine.decodeRegion at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok
    · rename_i hc
      split at ok
      · cases ok
      · rename_i hd
        cases ok
        exact ⟨check_ok.mp hc, hd⟩
  obtain ⟨dims, hd⟩ := result
  obtain ⟨_, _, f, _, bytes, size, _⟩ := refine_fits dims hd
  rw [refineStart, ofReader_fresh_size] at size
  exact ⟨dims, hd, f, bytes, size, Nat.le_trans (Nat.le_of_eq size) (refine_context_count p)⟩

/-- Logical packed allocation requests and loop iterations for copying a
reference area. The existing page buffer is borrowed. -/
structure AreaMeter where
  /-- Result so far. -/
  bitmap : Bitmap
  /-- Total bytes pushed by fresh bitmap allocations. -/
  allocated : Nat
  /-- Outer row iterations in clipped combinations. -/
  rows : Nat
  /-- Inner byte updates in clipped combinations. -/
  updates : Nat

/-- Add the actual composition arguments to the count. -/
def AreaMeter.overlay (m : AreaMeter) (src : Bitmap) (x y : Int) : AreaMeter :=
  let counts := combineCounts m.bitmap src x y
  ⟨m.bitmap.combine src x y .replace, m.allocated, m.rows + counts.2,
    m.updates + counts.1 * counts.2⟩

/-- The optional clipped fill has height equal to that of the requested
region and width truncated to the part inside the page. -/
def areaBase (p : Bitmap) (ri : RegionInfo) (fillBelow : Bool) : AreaMeter :=
  if fillBelow && p.width < ri.x + ri.width then
    let b := Bitmap.alloc ri.width ri.height false
    let src := Bitmap.alloc (min ri.width (p.width - ri.x)) ri.height true
    AreaMeter.overlay ⟨b, b.data.size + src.data.size, 0, 0⟩ src 0 0
  else
    let b := Bitmap.alloc ri.width ri.height fillBelow
    ⟨b, b.data.size, 0, 0⟩

/-- Instrumented reference crop, including the final page overlay. -/
def meteredArea (p : Bitmap) (ri : RegionInfo) (fillBelow : Bool) : AreaMeter :=
  (areaBase p ri fillBelow).overlay p (-(ri.x : Int)) (-(ri.y : Int))

/-- Erasure recovers the actual crop for every page, offset and fill choice. -/
theorem meteredArea_eq (p : Bitmap) (ri : RegionInfo) (fillBelow : Bool) :
    (meteredArea p ri fillBelow).bitmap = pageArea p ri fillBelow := by
  unfold meteredArea areaBase pageArea
  split <;> rfl

private theorem areaBase_bounds {L : Limits} {ri : RegionInfo} (dims : Dims L ri.width ri.height)
    (p : Bitmap) (fill : Bool) :
    let m := areaBase p ri fill
    m.bitmap.width = ri.width ∧ m.bitmap.height = ri.height ∧
    m.allocated ≤ 2 * maxPacked L ∧ m.rows ≤ ri.height ∧ m.updates ≤ maxPacked L := by
  unfold areaBase
  split
  · let b := Bitmap.alloc ri.width ri.height false
    let src := Bitmap.alloc (min ri.width (p.width - ri.x)) ri.height true
    have hb : Fits L b := dims
    have hs : Fits L src := dims.shrink (Nat.min_le_left ..) (Nat.le_refl _)
    obtain ⟨_, nr, nb⟩ := combine_bounds b src 0 0
    change _ ∧ _ ∧ b.data.size + src.data.size ≤ _ ∧
      0 + (combineCounts b src 0 0).2 ≤ _ ∧ 0 + _ ≤ _
    refine ⟨Bitmap.width_combine .., Bitmap.height_combine .., ?_, ?_, ?_⟩
    · rw [Nat.two_mul]; exact Nat.add_le_add hb.bytes hs.bytes
    · rw [Nat.zero_add]; exact nr
    · rw [Nat.zero_add]; exact Nat.le_trans nb hb.bytes
  · exact ⟨rfl, rfl, Nat.le_trans (dims.alloc fill).1.bytes (by omega), Nat.zero_le _, Nat.zero_le _⟩

/-- At most two region buffers are allocated and two destination scans
performed before refinement. No assumption about the source size is needed. -/
theorem pageArea_bounds {L : Limits} {ri : RegionInfo} (dims : Dims L ri.width ri.height)
    (p : Bitmap) (fill : Bool) :
    let m := meteredArea p ri fill
    Fits L (pageArea p ri fill) ∧ (pageArea p ri fill).data.size = packed ri.width ri.height ∧
    m.allocated ≤ 2 * maxPacked L ∧ m.rows ≤ 2 * L.maxPageSide ∧
    m.updates ≤ 2 * maxPacked L := by
  obtain ⟨hw, hh, alloc, rows, updates⟩ := areaBase_bounds dims p fill
  let base := areaBase p ri fill
  have f : Fits L base.bitmap := by rw [Fits, hw, hh]; exact dims
  obtain ⟨_, nr, nb⟩ := combine_bounds base.bitmap p (-(ri.x : Int)) (-(ri.y : Int))
  rw [← meteredArea_eq]
  refine ⟨f.combine .., ?_, alloc, ?_, ?_⟩
  · rw [(meteredArea p ri fill).bitmap.size_eq]
    simp only [meteredArea, AreaMeter.overlay, Bitmap.width_combine, Bitmap.height_combine,
      hw, hh, packed]
  · have n := Nat.le_trans nr f.2.1
    have r := Nat.le_trans rows dims.2.1
    rw [Nat.two_mul]
    exact Nat.add_le_add r n
  · rw [Nat.two_mul]
    exact Nat.add_le_add updates (Nat.le_trans nb f.bytes)

/-- The reference-selection part of `decodeRefineSegment`. The page crop
uses the segment start for its size diagnostic, whereas a borrowed reference
leaves the size guard to `decodeRegion` at the coded-data offset. -/
def refinePrepare (L : Limits) (o : Nat) (ri : RegionInfo) (ref : RefineReference)
    (lenient : Bool) : Except Error (Bitmap × Int × Int) :=
  match ref with
  | .region rri b =>
    match regionMismatch ri rri with
    | some k =>
      if lenient then pure (b, (rri.x : Int) - ri.x, (rri.y : Int) - ri.y)
      else throw (Error.malformed .refine o k 3)
    | none => pure (b, (0 : Int), (0 : Int))
  | .page p fillBelow => do
    if ri.op ≠ .replace && !lenient then
      throw (Error.malformed .refine o ri.op.toNat 2)
    checkBitmapSize L ri.width ri.height .refine o
    pure (pageArea p ri fillBelow, (0 : Int), (0 : Int))

/-- Connection of the reference guard and the output guard
to the segment decoder. -/
theorem refine_segment_eq (L : Limits) (data : Reader) (ref : RefineReference) (lenient : Bool) :
    decodeRefineSegment L data ref lenient = (do
      let (hdr, r) ← parseRefineRegionHeader data
      let (b, dx, dy) ← refinePrepare L data.pos hdr.region ref lenient
      let (a, _) ← Refine.decodeRegion L hdr b dx dy r
      pure (hdr.region, a)) := by
  unfold decodeRefineSegment
  cases hp : parseRefineRegionHeader data with
  | error => rfl
  | ok pair =>
    obtain ⟨hdr, r⟩ := pair
    cases ref with
    | region ri b =>
      cases hm : regionMismatch hdr.region ri <;> cases lenient <;>
        simp only [refinePrepare, hm, bind, Except.bind] <;> rfl
    | page p fill =>
      simp only [refinePrepare, bind, Except.bind]
      split <;> first | rfl | (split <;> rfl)

/-- The first failing guard before any page crop or output allocation. -/
theorem refine_prepare_error_iff (L : Limits) (o : Nat) (ri : RegionInfo) (ref : RefineReference)
    (lenient : Bool) (e : Error) :
    refinePrepare L o ri ref lenient = .error e ↔
      match ref with
      | .region rri _ => ∃ k, regionMismatch ri rri = some k ∧ lenient = false ∧
          e = Error.malformed .refine o k 3
      | .page _ _ =>
          (ri.op ≠ .replace ∧ lenient = false ∧ e = Error.malformed .refine o ri.op.toNat 2) ∨
          ((ri.op = .replace ∨ lenient = true) ∧ SizeFailure L ri.width ri.height .refine o e) := by
  cases ref with
  | region rri b =>
    cases lenient <;> cases hm : regionMismatch ri rri <;>
      simp [refinePrepare, hm, pure, Except.pure]
    exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  | page p fill =>
    dsimp only
    rw [← check_size_error_iff]
    cases lenient <;> by_cases hop : ri.op = .replace <;>
      simp [refinePrepare, hop, bind, Except.bind, pure, Except.pure]
    all_goals first
      | exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
      | cases checkBitmapSize L ri.width ri.height .refine o <;> simp

/-- Allocation and composition work already incurred when a reference has
been selected. These bounds apply even if validation fails afterwards. -/
theorem refine_prepare_ok {L : Limits} {o : Nat} {ri : RegionInfo} {ref : RefineReference}
    {lenient : Bool} {b : Bitmap} {dx dy : Int}
    (ok : refinePrepare L o ri ref lenient = .ok (b, dx, dy)) :
    match ref with
    | .region _ stored => b = stored
    | .page p fill =>
      let m := meteredArea p ri fill
      Dims L ri.width ri.height ∧ b = m.bitmap ∧ Fits L b ∧
      m.allocated ≤ 2 * maxPacked L ∧ m.rows ≤ 2 * L.maxPageSide ∧ m.updates ≤ 2 * maxPacked L := by
  cases ref with
  | region rri stored =>
    unfold refinePrepare at ok
    cases hm : regionMismatch ri rri <;> cases lenient <;>
      simp [hm, pure, Except.pure] at ok <;> first | cases ok | exact ok.1.symm
    all_goals simp_all
  | page p fill =>
    simp only [refinePrepare, bind, Except.bind, pure, Except.pure, throw, throwThe] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · rename_i hc
        cases ok
        have dims := check_ok.mp hc
        obtain ⟨f, _, bounds⟩ := pageArea_bounds dims p fill
        exact ⟨dims, (meteredArea_eq ..).symm, f, bounds⟩

/-- Additional reference storage requested on successful selection. A
referred intermediate result is reused directly. -/
def refineTemporary (ref : RefineReference) (ri : RegionInfo) : Nat :=
  match ref with
  | .region _ _ => 0
  | .page p fill => (meteredArea p ri fill).allocated

/-- Every segment outcome. Preparation failures are classified by
`refine_prepare_error_iff`. Later failures are classified by `refine_error_iff`
and include the cost of any already constructed reference. -/
theorem refine_segment_resources (L : Limits) (data : Reader) (ref : RefineReference)
    (lenient : Bool) :
    let result := decodeRefineSegment L data ref lenient
    match parseRefineRegionHeader data with
    | .error e => result = .error e
    | .ok (hdr, r) =>
      match refinePrepare L data.pos hdr.region ref lenient with
      | .error e => result = .error e
      | .ok (b, dx, dy) =>
        let temp := refineTemporary ref hdr.region
        temp ≤ 2 * maxPacked L ∧
        match Refine.decodeRegion L hdr b dx dy r with
        | .error e => result = .error e
        | .ok (a, t) => result = .ok (hdr.region, a) ∧ Fits L a ∧
            temp + a.data.size ≤ 3 * maxPacked L ∧ t.cx.size ≤ 8192 := by
  dsimp only
  rw [refine_segment_eq]
  cases parseRefineRegionHeader data with
  | error => rfl
  | ok pair =>
    obtain ⟨hdr, r⟩ := pair
    simp only [bind, Except.bind]
    cases hp : refinePrepare L data.pos hdr.region ref lenient with
    | error => rfl
    | ok triple =>
      obtain ⟨b, dx, dy⟩ := triple
      have temp : refineTemporary ref hdr.region ≤ 2 * maxPacked L := by
        have h := refine_prepare_ok hp
        cases ref with
        | region => exact Nat.zero_le _
        | page => exact h.2.2.2.1
      refine ⟨temp, ?_⟩
      dsimp only
      cases hd : Refine.decodeRegion L hdr b dx dy r with
      | error => rfl
      | ok pair =>
        obtain ⟨a, t⟩ := pair
        obtain ⟨_, _, f, bytes, _, size⟩ := refine_region_ok hd
        exact ⟨rfl, f, Nat.le_trans (Nat.add_le_add temp bytes) (by omega), size⟩

/-- The returned region matches the packed image and all three possible
allocation requests fit the combined budget. -/
theorem refine_segment_ok {L : Limits} {data : Reader} {ref : RefineReference}
    {lenient : Bool} {ri : RegionInfo} {a : Bitmap}
    (ok : decodeRefineSegment L data ref lenient = .ok (ri, a)) :
    a.width = ri.width ∧ a.height = ri.height ∧ Fits L a ∧
    refineTemporary ref ri + a.data.size ≤ 3 * maxPacked L := by
  have h := refine_segment_resources L data ref lenient
  rw [ok] at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨_, h⟩ := h
      split at h
      · cases h
      · rename_i hd
        obtain ⟨e, f, bytes, _⟩ := h
        cases e
        obtain ⟨dims, inner, _⟩ := refine_region_ok hd
        obtain ⟨hw, hh, _⟩ := refine_fits dims inner
        exact ⟨hw, hh, f, bytes⟩

end JBIG2.Resources
