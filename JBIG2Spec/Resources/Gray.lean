import JBIG2.Halftone
import JBIG2Spec.Resources.Mmr
import JBIG2Spec.Resources.Generic

/-!
# Gray-scale resources (Plan §4 S3, T.88 Annex C and 6.6.5)

Count plane dispatches, generic row and pixel visits, packed initialization,
MMR primitive work, fresh contexts, XOR rows and byte updates. A generic
visit has at most 16 context offsets and one MQ decision (at most 16 shifts).
Charge a logical packed slot per attempted plane, including a failed MMR
plane, and per output plane. Each slot also covers one plane-list cell.
The shared MQ contexts and the MMR change scan are separate from these
slots. Runtime capacity, sharing and the caller's skip mask are excluded.
-/

namespace JBIG2.Resources
open GrayScale

/-- Pattern count control gives the BPP bound even for a single pattern. -/
theorem gray_bpp {L : Limits} (p : Spec.Halftone.Params) {n : Nat} (hn : n ≤ L.maxPatterns) :
    (Halftone.grayParams p n).bpp ≤ Spec.GrayScale.ceilLog2 L.maxPatterns := by
  change Spec.GrayScale.ceilLog2 n ≤ _
  unfold Spec.GrayScale.ceilLog2 at *
  split
  · exact Nat.zero_le _
  rename_i h
  have le := Spec.GrayScale.le_two_pow_ceilLog2 L.maxPatterns
  apply (Nat.log2_lt (show n-1 ≠ 0 by omega)).mpr
  exact Nat.lt_of_lt_of_le (by omega : n-1 < L.maxPatterns) le

/-- Number and dimensions of the returned packed planes. -/
def Planes (w h n : Nat) (xs : List Bitmap) : Prop :=
  xs.length = n ∧ ∀ b ∈ xs, b.width = w ∧ b.height = h

private theorem prepend {w h n : Nat} {b : Bitmap} {xs : List Bitmap}
    (hw : b.width = w) (hh : b.height = h) (hs : Planes w h n xs) :
    Planes w h (n+1) (b :: xs) := by
  refine ⟨by simp [hs.1], ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with eq | tail
  · subst a; exact ⟨hw,hh⟩
  · exact hs.2 _ tail

/-- The sum includes any padding at the right of each plane. -/
theorem Planes.bytes {w h n : Nat} {xs : List Bitmap} (p : Planes w h n xs) :
    (xs.map fun b => b.data.size).sum = n * packed w h := by
  induction xs generalizing n with
  | nil => simp [← p.1]
  | cons b xs ih =>
    obtain ⟨hw,hh⟩ := p.2 b (by simp)
    have tail := ih (n := xs.length) ⟨rfl, fun x hx => p.2 _ (List.mem_cons_of_mem _ hx)⟩
    rw [← p.1, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, tail]
    simp only [b.size_eq, hw, hh, packed, Nat.add_comm]

private def xorRow (hi : Bitmap) (y : Nat) : Nat → Nat → Bitmap → Bitmap × Nat
  | _, 0, b => (b, 0)
  | c, n+1, b =>
    let t := xorRow hi y (c+1) n (b.setByte y c (b.rowByte y c ^^^ hi.rowByte y c))
    (t.1, 1+t.2)

private theorem xor_row (hi : Bitmap) (y c n : Nat) (b : Bitmap) :
    xorRow hi y c n b = (xorPlane.row hi y c n b, n) ∧
    (xorPlane.row hi y c n b).width = b.width ∧ (xorPlane.row hi y c n b).height = b.height := by
  induction n generalizing c b with
  | zero => simp [xorRow, xorPlane.row]
  | succ n ih =>
    rw [xorRow, xorPlane.row]
    simp only [(ih _ _).1, (ih _ _).2.1, (ih _ _).2.2, Bitmap.width_setByte,
      Bitmap.height_setByte, Nat.add_comm, and_self]

private def xorRows (hi : Bitmap) (s : Nat) : Nat → Nat → Bitmap → Bitmap × Nat
  | _, 0, b => (b, 0)
  | y, n+1, b =>
    let r := xorRow hi y 0 s b
    let t := xorRows hi s (y+1) n r.1
    (t.1, 1+r.2+t.2)

private theorem xor_rows (hi : Bitmap) (s y n : Nat) (b : Bitmap) :
    xorRows hi s y n b = (xorPlane.rows hi s y n b, n*(1+s)) ∧
    (xorPlane.rows hi s y n b).width = b.width ∧
    (xorPlane.rows hi s y n b).height = b.height := by
  induction n generalizing y b with
  | zero => simp [xorRows, xorPlane.rows]
  | succ n ih =>
    rw [xorRows, xorPlane.rows]
    simp only [(xor_row _ _ _ _ _).1, (ih _ _).1, (ih _ _).2.1, (ih _ _).2.2,
      (xor_row _ _ _ _ _).2.1, (xor_row _ _ _ _ _).2.2, Nat.succ_mul]
    simp [Nat.add_comm]

/-- Meter the XOR over all packed bytes including padding. -/
def meteredXor (hi lo : Bitmap) := xorRows hi lo.stride 0 lo.height lo

/-- Exact XOR row and byte count and dimensions, even for a zero-width image. -/
theorem xorPlane_bound (hi lo : Bitmap) :
    meteredXor hi lo = (xorPlane hi lo, lo.height + lo.data.size) ∧
    (xorPlane hi lo).width = lo.width ∧ (xorPlane hi lo).height = lo.height := by
  rw [xorPlane_eq]
  have h := xor_rows hi lo.stride 0 lo.height lo
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm lo.height, Bitmap.stride, ← lo.size_eq] at h
  exact h

/-- Work and plane slots, retained across failed reads. -/
structure GrayMeter (α : Type) where
  /-- Original result. -/
  out : α
  /-- Primitive steps. -/
  work : Nat
  /-- Attempted coded planes or output planes. -/
  slots : Nat

/-- XOR only after the most significant plane, feeding the true preceding
plane to the next iteration. -/
def meteredUngray : Option Bitmap → List Bitmap → GrayMeter (List Bitmap)
  | _, [] => ⟨[],1,0⟩
  | prev, b :: bs =>
    let p := match prev with
      | none => (b,0)
      | some hi => meteredXor hi b
    let t := meteredUngray (some p.1) bs
    ⟨p.1 :: t.out, 1 + p.2 + t.work, 1 + t.slots⟩

/-- One new list and at most one XOR pass per plane. -/
theorem ungray_bound {w h n : Nat} {xs : List Bitmap} (shape : Planes w h n xs)
    (prev : Option Bitmap) :
    let t := meteredUngray prev xs
    t.out = ungray prev xs ∧ t.work ≤ n * (1 + h + packed w h) + 1 ∧
    t.slots = n ∧ Planes w h n t.out := by
  induction xs generalizing n prev with
  | nil =>
    have : n = 0 := shape.1.symm
    subst n
    simp [meteredUngray, ungray, Planes]
  | cons b bs ih =>
    obtain ⟨hw,hh⟩ := shape.2 b (by simp)
    have tail : Planes w h bs.length bs := ⟨rfl, fun x hx => shape.2 _ (List.mem_cons_of_mem _ hx)⟩
    rw [← shape.1, List.length_cons, Nat.succ_mul]
    cases prev with
    | none =>
      obtain ⟨eq,cost,num,ok⟩ := ih tail (some b)
      simp only [meteredUngray, ungray]
      exact ⟨by rw [eq], by omega, by omega, prepend hw hh ok⟩
    | some hi =>
      obtain ⟨eq,cost,num,ok⟩ := ih tail (some (xorPlane hi b))
      obtain ⟨out,xw,xh⟩ := xorPlane_bound hi b
      have size : b.data.size = packed w h := by rw [b.size_eq, hw, hh]; rfl
      simp only [meteredUngray, ungray, out, size, hh]
      exact ⟨by rw [eq], by omega, by omega, prepend (xw.trans hw) (xh.trans hh) ok⟩

private def planeLoop {σ : Type} (step : σ → Except Error (Bitmap × σ) × Nat) :
    Nat → σ → GrayMeter (Except Error (List Bitmap × σ))
  | 0, s => ⟨.ok ([],s),1,0⟩
  | n+1, s =>
    let p := step s
    match p.1 with
    | .error e => ⟨.error e, 1+p.2, 1⟩
    | .ok (b,z) =>
      let t := planeLoop step n z
      ⟨t.out.map (fun (bs,u) => (b :: bs,u)), 1+p.2+t.work, 1+t.slots⟩

/-- Uniform plane-loop resource and state invariant. The final state is
only needed on success. Work and allocation include the failed plane. -/
def PlanePass {σ : Type} (w h n cost : Nat) (inv : σ → Prop)
    (m : GrayMeter (Except Error (List Bitmap × σ))) : Prop :=
  m.work ≤ n * (1+cost) + 1 ∧ m.slots ≤ n ∧
    ∀ bs z, m.out = .ok (bs,z) → Planes w h n bs ∧ inv z

private theorem plane_bound {σ : Type} {w h cost : Nat} {inv : σ → Prop}
    (step : σ → Except Error (Bitmap × σ) × Nat)
    (bound : ∀ s, inv s → (step s).2 ≤ cost ∧
      ∀ b z, (step s).1 = .ok (b,z) → b.width = w ∧ b.height = h ∧ inv z)
    (n : Nat) (s : σ) (hs : inv s) :
    PlanePass w h n cost inv (planeLoop step n s) := by
  induction n generalizing s with
  | zero => simp [PlanePass, planeLoop, Planes, hs]
  | succ n ih =>
    obtain ⟨limit, ok⟩ := bound s hs
    rw [PlanePass, planeLoop, Nat.succ_mul]
    simp only
    cases he : (step s).1 with
    | error e =>
      simp only
      exact ⟨by omega, by omega, by simp⟩
    | ok pair =>
      obtain ⟨b,z⟩ := pair
      obtain ⟨hw,hh,hz⟩ := ok b z he
      obtain ⟨work,slots,good⟩ := ih z hz
      simp only
      refine ⟨by omega, by omega, ?_⟩
      intro bs u hu
      cases ht : (planeLoop step n z).out with
      | error e => rw [ht] at hu; contradiction
      | ok p =>
        obtain ⟨xs,t⟩ := p
        obtain ⟨shape,inv'⟩ := good xs t ht
        rw [ht] at hu
        cases hu
        exact ⟨prepend hw hh shape, inv'⟩

/-- Table C.4 keeps validation constant-size even if the template is invalid. -/
theorem gray_at_bound (p : Params) : (genericParams p).atPixels.length ≤ 4 := by
  change (Spec.GrayScale.atPixels p.template).length ≤ _
  unfold Spec.GrayScale.atPixels
  split <;> decide

/-- Validation, packed initialization, row and inner-loop work for one plane. -/
def arithPlaneWork (L : Limits) : Nat := 1 + maxPacked L + (L.maxPageArea + L.maxPageSide)

private def arithStep (gp : Generic.Params) (o : Nat) (d : MQ.Dec) :
    Except Error (Bitmap × MQ.Dec) × Nat :=
  match Generic.validate gp with
  | none => (.error (Error.malformed .halftone o gp.gbTemplate 1),1)
  | some (t,offs) =>
    let m := meteredGeneric t.sltpContext offs (Generic.shapeOf offs) gp.tpgdon gp.skip
      gp.width gp.height 0 false (Bitmap.alloc gp.width gp.height false) d
    (.ok m.2, 1 + packed gp.width gp.height + m.1)

private theorem arith_eq (gp : Generic.Params) (o : Nat) (d : MQ.Dec) :
    (arithStep gp o d).1 =
      match Generic.decode gp d with
      | none => .error (Error.malformed .halftone o gp.gbTemplate 1)
      | some x => .ok x := by
  unfold arithStep Generic.decode
  cases Generic.validate gp with
  | none => rfl
  | some p =>
    obtain ⟨t,offs⟩ := p
    simp only [(meteredGeneric_eq ..).1]

/-- Arithmetic planes with a shared MQ decoder, starting at arbitrary state. -/
def meteredArithPlanes (gp : Generic.Params) (o n : Nat) (d : MQ.Dec) :=
  planeLoop (arithStep gp o) n d

/-- Exact arithmetic plane outcome including invalid templates. -/
theorem meteredArithPlanes_eq (gp : Generic.Params) (o n : Nat) (d : MQ.Dec) :
    (meteredArithPlanes gp o n d).out = arithPlanes gp o n d := by
  unfold meteredArithPlanes
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [planeLoop, arithPlanes]
    simp only [arith_eq]
    cases Generic.decode gp d with
    | none => rfl
    | some p =>
      obtain ⟨b,z⟩ := p
      simp only [ih]
      cases arithPlanes gp o n z <;> rfl

/-- Every validated generic plane keeps the original context count.
Invalid parameters fail before any bitmap allocation. -/
theorem arithPlanes_bound {L : Limits} {gp : Generic.Params}
    (dims : Dims L gp.width gp.height) (o n : Nat) (d : MQ.Dec) :
    PlanePass gp.width gp.height n (arithPlaneWork L) (fun z => z.cx.size = d.cx.size)
      (meteredArithPlanes gp o n d) := by
  refine plane_bound (arithStep gp o) ?_ n d rfl
  intro s hs
  constructor
  · unfold arithStep arithPlaneWork
    cases Generic.validate gp with
    | none => simp; omega
    | some p =>
      obtain ⟨t,offs⟩ := p
      have bound := (meteredGeneric_eq t.sltpContext offs (Generic.shapeOf offs) gp.tpgdon
        gp.skip gp.width gp.height 0 false (Bitmap.alloc gp.width gp.height false) s).2
      simp only
      exact Nat.add_le_add (Nat.add_le_add_left dims.bytes _) (Nat.le_trans bound dims.ticks.1)
  · intro b z he
    rw [arith_eq] at he
    split at he
    · contradiction
    rename_i ok
    cases he
    obtain ⟨hw,hh,_,_,_,size,_⟩ := generic_fits dims ok
    exact ⟨hw,hh,size.trans hs⟩

private theorem plane_stop {L : Limits} {w h : Nat} {r z : Reader} {b : Bitmap}
    (dims : Dims L w h) (ok : Mmr.decodeTerminated L w h r = .ok (b,z)) : z.stop = r.stop := by
  have rel := Spec.MmrEquiv.c7_mmr_fast_eq_terminated L w h r (check_ok.mpr dims)
  rw [ok] at rel
  generalize Spec.Mmr.decodeTerminated w h (BitReader.ofReader r .mmr).remBits = res at rel
  cases res with
  | error e => exact False.elim rel
  | ok p => exact rel.2.2.2

/-- MMR planes using the required-EOFB decoder for every plane. -/
def meteredMmrPlanes (L : Limits) (w h n : Nat) (r : Reader) :=
  planeLoop (meteredMmr true L w h) n r

/-- Exact mandatory marker policy including short and wrong markers. -/
theorem meteredMmrPlanes_eq (L : Limits) (w h n : Nat) (r : Reader) :
    (meteredMmrPlanes L w h n r).out = mmrPlanes L w h n r := by
  unfold meteredMmrPlanes
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [planeLoop, mmrPlanes]
    simp only [meteredMmr_eq, ↓reduceIte]
    cases Mmr.decodeTerminated L w h r with
    | error e => rfl
    | ok p =>
      obtain ⟨b,z⟩ := p
      simp only [ih]
      cases mmrPlanes L w h n z <;> rfl

/-- The end bound is conserved between planes by C7. Each plane can
therefore be charged to the same enclosing input length. -/
theorem mmrPlanes_bound {L : Limits} {w h : Nat} (dims : Dims L w h)
    (n : Nat) (r : Reader) {bytes : Nat} (endLe : r.stop ≤ bytes) :
    PlanePass w h n (mmrWork L bytes) (fun z => z.stop ≤ bytes) (meteredMmrPlanes L w h n r) := by
  refine plane_bound (meteredMmr true L w h) ?_ n r endLe
  intro s hs
  obtain ⟨work,good⟩ := mmr_bound true L w h s
  constructor
  · have le : s.remaining ≤ bytes := Nat.le_trans (Nat.sub_le _ _) hs
    have := Nat.mul_le_mul_left (500 + 2 * L.maxPageSide) (Nat.mul_le_mul_left 8 le)
    unfold mmrWork at work ⊢
    omega
  · intro b z he
    rw [meteredMmr_eq] at he
    obtain ⟨hw,hh,_⟩ := good b z he
    exact ⟨hw,hh,Nat.le_trans (Nat.le_of_eq (plane_stop dims he)) hs⟩

private def discardState {σ : Type} (setup : Nat)
    (m : GrayMeter (Except Error (List Bitmap × σ))) : GrayMeter (Except Error (List Bitmap)) :=
  ⟨m.out.map Prod.fst, setup + m.work, m.slots⟩

/-- Coded planes before Gray-code conversion. Initialization of the
arithmetic context array is charged once, even with zero planes. -/
def meteredCoded (L : Limits) (p : Params) (r : Reader) : GrayMeter (Except Error (List Bitmap)) :=
  if p.mmr then discardState 1 (meteredMmrPlanes L p.width p.height p.bpp r)
  else
    let gp := genericParams p
    discardState (1 + Generic.contextCount gp)
      (meteredArithPlanes gp r.pos p.bpp (genericStart gp r))

/-- State erasure returns the concrete coded-plane decoder result. -/
theorem meteredCoded_eq (L : Limits) (p : Params) (r : Reader) :
    (meteredCoded L p r).out = codedPlanes L p r := by
  simp only [meteredCoded, codedPlanes]
  split
  · simp only [discardState, meteredMmrPlanes_eq]
    cases mmrPlanes L p.width p.height p.bpp r <;> rfl
  · simp only [discardState, meteredArithPlanes_eq, genericStart]
    cases arithPlanes (genericParams p) r.pos p.bpp
      (MQ.Dec.ofReader r (MQ.freshContexts (Generic.contextCount (genericParams p)))) <;> rfl

/-- Account for either compression method, one setup and one final dispatch. -/
def codedWork (L : Limits) (bytes n : Nat) : Nat :=
  65537 + (n * (1 + max (arithPlaneWork L) (mmrWork L bytes)) + 1)

private theorem drop_bound {σ : Type} {w h n cost setup : Nat} {inv : σ → Prop}
    {m : GrayMeter (Except Error (List Bitmap × σ))} (pass : PlanePass w h n cost inv m)
    (init : setup ≤ 65537) {L : Limits} {bytes : Nat}
    (cap : cost ≤ max (arithPlaneWork L) (mmrWork L bytes)) :
    let c := discardState setup m
    c.work ≤ codedWork L bytes n ∧ c.slots ≤ n ∧
    ∀ bs, c.out = .ok bs → Planes w h n bs := by
  obtain ⟨work,slots,success⟩ := pass
  simp only [discardState, codedWork]
  have le := Nat.mul_le_mul_left n (Nat.add_le_add_left cap 1)
  refine ⟨by omega, slots, ?_⟩
  intro bs hb
  cases he : m.out with
  | error e => rw [he] at hb; contradiction
  | ok p =>
    obtain ⟨xs,t⟩ := p
    rw [he] at hb
    cases hb
    exact (success xs t he).1

/-- Both paths obey the same plane and work bounds, including all failures. -/
theorem codedPlanes_bound (L : Limits) (p : Params) (r : Reader)
    (dims : Dims L p.width p.height) {bytes : Nat} (le : r.stop ≤ bytes) :
    let c := meteredCoded L p r
    c.work ≤ codedWork L bytes p.bpp ∧ c.slots ≤ p.bpp ∧
    ∀ bs, c.out = .ok bs → Planes p.width p.height p.bpp bs := by
  simp only [meteredCoded]
  split
  · exact drop_bound (mmrPlanes_bound dims p.bpp r le) (by decide) (Nat.le_max_right ..)
  · let gp := genericParams p
    have bound := arithPlanes_bound (gp := gp) dims r.pos p.bpp (genericStart gp r)
    exact drop_bound bound (Nat.add_le_add_left (generic_context_count gp) 1) (Nat.le_max_left ..)

/-- Full plane decoding. Failure does not enter the XOR loop. -/
def meteredGray (L : Limits) (p : Params) (r : Reader) : GrayMeter (Except Error (List Bitmap)) :=
  let c := meteredCoded L p r
  match c.out with
  | .error e => ⟨.error e,c.work,c.slots⟩
  | .ok bs =>
    let t := meteredUngray none bs
    ⟨.ok t.out, c.work + t.work, c.slots + t.slots⟩

/-- Plane dispatch, initialization, decoding and conversion work for a checked grid. -/
def grayWork (L : Limits) (bytes : Nat) : Nat :=
  let k := Spec.GrayScale.ceilLog2 L.maxPatterns
  codedWork L bytes k + (k * (1 + L.maxPageSide + maxPacked L) + 1)

/-- Exact decoder result, all-path resources and retained plane shape and storage. -/
structure GrayBound (L : Limits) (p : Params) (r : Reader) (bytes : Nat) : Prop where
  /-- Exact success or failure. -/
  eq : (meteredGray L p r).out = GrayScale.decode L p r
  /-- Includes work before any failed plane. -/
  work : (meteredGray L p r).work ≤ grayWork L bytes
  /-- Coded and true plane-list slots, including attempted planes. -/
  slots : (meteredGray L p r).slots ≤ 2 * Spec.GrayScale.ceilLog2 L.maxPatterns
  /-- Logical bitmap storage excluding shared contexts and scan temporaries. -/
  allocation : (meteredGray L p r).slots * packed p.width p.height ≤
    2 * Spec.GrayScale.ceilLog2 L.maxPatterns * maxPacked L
  /-- The caller receives exactly BPP planes of the grid dimensions. -/
  success : ∀ bs, GrayScale.decode L p r = .ok bs →
    Planes p.width p.height p.bpp bs ∧
    (bs.map fun b => b.data.size).sum ≤ Spec.GrayScale.ceilLog2 L.maxPatterns * maxPacked L

/-- Annex C resource bound. The enclosing input length can be the size of
the original buffer by r.stop_le. No lower bound on BPP or either dimension. -/
theorem gray_bound (L : Limits) (p : Params) (r : Reader) (dims : Dims L p.width p.height)
    (bpp : p.bpp ≤ Spec.GrayScale.ceilLog2 L.maxPatterns) (bytes : Nat) (le : r.stop ≤ bytes) :
    GrayBound L p r bytes := by
  obtain ⟨work,slots,ok⟩ := codedPlanes_bound L p r dims le
  have cap : codedWork L bytes p.bpp ≤ codedWork L bytes (Spec.GrayScale.ceilLog2 L.maxPatterns) :=
    Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ bpp) _) _
  have ink := Nat.mul_le_mul bpp (Nat.add_le_add (Nat.add_le_add_left dims.2.1 1) dims.bytes)
  have spec : (meteredGray L p r).out = GrayScale.decode L p r ∧
      (meteredGray L p r).work ≤ grayWork L bytes ∧
      (meteredGray L p r).slots ≤ 2 * Spec.GrayScale.ceilLog2 L.maxPatterns ∧
      ∀ bs, GrayScale.decode L p r = .ok bs → Planes p.width p.height p.bpp bs := by
    simp only [meteredGray, GrayScale.decode, ← meteredCoded_eq, grayWork]
    cases he : (meteredCoded L p r).out with
    | error e =>
      simp only
      exact ⟨trivial, by omega, by omega, by simp⟩
    | ok bs =>
      obtain ⟨eq,cost,num,shape⟩ := ungray_bound (ok bs he) none
      simp only
      refine ⟨by rw [eq], by omega, by omega, ?_⟩
      intro xs h
      cases h
      rw [eq] at shape
      exact shape
  obtain ⟨eq,cost,num,shape⟩ := spec
  refine ⟨eq,cost,num,Nat.mul_le_mul num dims.bytes,?_⟩
  intro bs h
  have planes := shape bs h
  exact ⟨planes, by rw [planes.bytes]; exact Nat.mul_le_mul bpp dims.bytes⟩

/-- Count one visit per packed plane in the Horner fold for a cell (C.5 step 4). -/
def meteredValue (x y : Nat) : List Bitmap → Nat → Nat × Nat
  | [], a => (a,0)
  | b :: bs, a =>
    let z := meteredValue x y bs (2*a + (b.get x y).toNat)
    (z.1, 1+z.2)

private theorem fold_bound (x y : Nat) (bs : List Bitmap) (a : Nat) :
    let v := meteredValue x y bs a
    v.1 = bs.foldl (fun n b => 2*n + (b.get x y).toNat) a ∧
    v.2 = bs.length ∧ v.1 < (a+1) * 2^bs.length := by
  induction bs generalizing a with
  | nil => simp [meteredValue]
  | cons b bs ih =>
    obtain ⟨eq,len,bound⟩ := ih (2*a + (b.get x y).toNat)
    have bit : (b.get x y).toNat ≤ 1 := by cases b.get x y <;> decide
    have le := Nat.mul_le_mul_right (2^bs.length)
      (show 2*a + (b.get x y).toNat + 1 ≤ (a+1)*2 by omega)
    simp only [meteredValue, List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (2^bs.length), ← Nat.mul_assoc]
    exact ⟨eq, by omega, Nat.lt_of_lt_of_le bound le⟩

/-- A successful decode gives exactly BPP visits per rendered cell. The
value bound also covers invalid pattern indices for non-power-of-two counts. -/
theorem GrayBound.value {L : Limits} {p : Params} {r : Reader} {bytes : Nat}
    (bound : GrayBound L p r bytes) {bs : List Bitmap}
    (ok : GrayScale.decode L p r = .ok bs) (x y : Nat) :
    meteredValue x y bs 0 = (GrayScale.value bs x y,p.bpp) ∧
    GrayScale.value bs x y < 2^p.bpp := by
  obtain ⟨eq,n,lt⟩ := fold_bound x y bs 0
  change (meteredValue x y bs 0).1 = GrayScale.value bs x y at eq
  rw [(bound.success bs ok).1.1] at n lt
  rw [eq, Nat.one_mul] at lt
  exact ⟨Prod.ext eq n,lt⟩

end JBIG2.Resources
