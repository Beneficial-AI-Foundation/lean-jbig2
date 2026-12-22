import JBIG2Spec.Resources.Gray
import JBIG2Spec.Resources.Patterns

/-!
# Halftone grid resources (Plan §4 S3, T.88 6.6.5 and 7.4.5)

The checked grid work bounds one lookup per visited cell, its plane reads
and all clipped destination byte updates. The per-row metadata checks
(plane dimensions and list length) read no pixels. Count grid row dispatch separately
so even a zero-width grid is covered. Skip construction, plane decoding and
packed initialization also have separate costs, including on malformed data.
-/

namespace JBIG2.Resources

open Halftone
open Spec.Halftone (Params outside cellX cellY)

/-- Count one outside test per cell, including cells that need no write. -/
def meteredSkipRow (p : Params) (y : Nat) : Nat → Nat → Bitmap → Nat × Bitmap
  | _,0,b => (0,b)
  | x,n+1,b =>
    let z := if outside p (cellX p y x) (cellY p y x) then b.set x y true else b
    let m := meteredSkipRow p y (x+1) n z
    (m.1+1,m.2)

private theorem skipRow_eq (p : Params) (y x n : Nat) (b : Bitmap) :
    let m := meteredSkipRow p y x n b
    m.2 = skipMask.row p y x n b ∧ m.1 = n ∧ m.2.width = b.width ∧ m.2.height = b.height := by
  dsimp only
  induction n generalizing x b with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [meteredSkipRow,skipMask_row_succ]
    split
    · obtain ⟨e,w,h,k⟩ := ih (x+1) (b.set x y true)
      exact ⟨e,congrArg Nat.succ w,h.trans (Bitmap.width_set ..), k.trans (Bitmap.height_set ..)⟩
    · obtain ⟨e,w,h,k⟩ := ih (x+1) b
      exact ⟨e,congrArg Nat.succ w,h,k⟩

/-- A row dispatch plus the cell visits. -/
def meteredSkipRows (p : Params) : Nat → Nat → Bitmap → Nat × Bitmap
  | _,0,b => (0,b)
  | y,n+1,b =>
    let r := meteredSkipRow p y 0 p.gridWidth b
    let m := meteredSkipRows p (y+1) n r.2
    (1+r.1+m.1,m.2)

/-- The skip loop preserves its buffer dimensions, including empty rows. -/
theorem meteredSkipRows_eq (p : Params) (y n : Nat) (b : Bitmap) :
    let m := meteredSkipRows p y n b
    m.2 = skipMask.rows p y n b ∧ m.1 = (p.gridWidth+1)*n ∧
    m.2.width = b.width ∧ m.2.height = b.height := by
  dsimp only
  induction n generalizing y b with
  | zero => exact ⟨rfl,(Nat.mul_zero _).symm,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨e,w,h,k⟩ := skipRow_eq p y 0 p.gridWidth b
    obtain ⟨eq,c,x,z⟩ := ih (y+1) (meteredSkipRow p y 0 p.gridWidth b).2
    rw [meteredSkipRows,skipMask.rows, Nat.mul_succ]
    exact ⟨by dsimp only; rw [eq,e], by dsimp only; omega,x.trans h,z.trans k⟩

/-- Actual skip work, packed bytes and optional mask for grayParams. -/
def meteredSkip (p : Params) : Nat × Nat × Option Bitmap :=
  if p.enableSkip then
    let m := meteredSkipRows p 0 p.gridHeight (Bitmap.alloc p.gridWidth p.gridHeight false)
    (m.1, m.2.data.size, some m.2)
  else (0,0,none)

/-- Skip allocation and all row and cell visits, or zero when disabled. -/
theorem meteredSkip_eq {L : Limits} (p : Params) (n : Nat)
    (dims : Dims L p.gridWidth p.gridHeight)
    (cells : p.gridWidth*p.gridHeight ≤ L.maxGridCells) :
    (meteredSkip p).2.2 = (grayParams p n).skip ∧
    (meteredSkip p).1 ≤ L.maxGridCells + L.maxPageSide ∧
    (meteredSkip p).2.1 ≤ maxPacked L := by
  unfold meteredSkip grayParams
  dsimp only
  split
  · obtain ⟨e,w,h,k⟩ := meteredSkipRows_eq p 0 p.gridHeight
      (Bitmap.alloc p.gridWidth p.gridHeight false)
    rw [Nat.add_mul,Nat.one_mul] at w
    refine ⟨congrArg some e,Nat.le_trans (Nat.le_of_eq w) (Nat.add_le_add cells dims.2.1),?_⟩
    dsimp only
    rw [Bitmap.size_eq,h,k]
    exact dims.bytes
  · exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

/-- A clipped byte interval covers at most one destination byte per
visible source column even for negative and unaligned placements.
When the row loop runs each row visits at least one byte. -/
theorem placement_bound (dst src : Bitmap) (x y : Int) :
    let n := combineCounts dst src x y
    n.1 ≤ src.width ∧ n.2 ≤ src.height ∧ n.2 ≤ n.1*n.2 ∧
    n.1*n.2 ≤ src.width*src.height := by
  unfold combineCounts
  dsimp only
  split
  · dsimp only
    refine ⟨by omega,by omega,?_,Nat.mul_le_mul (by omega) (by omega)⟩
    exact Nat.le_mul_of_pos_left _ (by omega)
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- Inputs needed to bound all placement attempts, including out-of-range
values. A dictionary with a non-power-of-two size may have unused indices. -/
structure RenderInputs (p : Params) (pats : Array Bitmap) (ps : List Bitmap) : Prop where
  /-- Uniform pattern dimensions, established by the dictionary decoder. -/
  shape : ∀ b ∈ pats, b.width = p.patWidth ∧ b.height = p.patHeight
  /-- The actual gray-value fold with its iteration count. -/
  value : ∀ x y, meteredValue x y ps 0 =
    (GrayScale.value ps x y,Spec.GrayScale.ceilLog2 pats.size)

/-- One lookup, the gray value fold and a full pattern area allowance. -/
def cellBudget (p : Params) (n : Nat) :=
  1 + Spec.GrayScale.ceilLog2 n + p.patWidth*p.patHeight

/-- Count the plane fold and lookup even at the first missing pattern.
Each combine uses the clipped loop sizes of combine_eq_loop. -/
def meteredRenderRow (p : Params) (pats : Array Bitmap) (ps : List Bitmap)
    (off y : Nat) : Nat → Nat → Bitmap → Nat × Except Error Bitmap
  | _,0,b => (0,.ok b)
  | x,n+1,b =>
    let v := meteredValue x y ps 0
    match pats[v.1]? with
    | none => (1+v.2,.error (Error.malformed .halftone off v.1 3))
    | some src =>
      let u := cellX p y x
      let z := cellY p y x
      let c := combineCounts b src u z
      let m := meteredRenderRow p pats ps off y (x+1) n (b.combine src u z p.combOp)
      (1+v.2+c.1*c.2+m.1,m.2)

/-- Every successful prefix keeps the destination shape, so each
placement writes to an array of the original packed size. -/
def RenderBound (b : Bitmap) (budget : Nat) (m : Nat × Except Error Bitmap)
    (out : Except Error Bitmap) : Prop :=
  m.2 = out ∧ m.1 ≤ budget ∧ ∀ t, out = .ok t → t.width = b.width ∧ t.height = b.height

/-- A partial row never costs more than a complete one. -/
theorem meteredRenderRow_eq {p : Params} {pats : Array Bitmap} {ps : List Bitmap}
    (inp : RenderInputs p pats ps) (off y x n : Nat) (b : Bitmap) :
    RenderBound b (n * cellBudget p pats.size) (meteredRenderRow p pats ps off y x n b)
      (renderRow p pats ps off y x n b) := by
  unfold RenderBound
  induction n generalizing x b with
  | zero => exact ⟨rfl,Nat.zero_le _,by intro t h; cases h; exact ⟨rfl,rfl⟩⟩
  | succ n ih =>
    rw [meteredRenderRow, renderRow_succ, Nat.succ_mul]
    simp only [inp.value]
    cases h : pats[GrayScale.value ps x y]? with
    | none => exact ⟨rfl,by dsimp only [cellBudget]; omega,by intro _ h; cases h⟩
    | some src =>
      obtain ⟨w,z⟩ := inp.shape _ (Array.mem_of_getElem? h)
      have c := (placement_bound b src (cellX p y x) (cellY p y x)).2.2.2
      rw [w,z] at c
      obtain ⟨eq,cost,shape⟩ := ih (x+1)
        (b.combine src (cellX p y x) (cellY p y x) p.combOp)
      refine ⟨eq,?_,?_⟩
      · unfold cellBudget at cost
        dsimp only [cellBudget]
        omega
      · intro t ok
        simpa only [Bitmap.width_combine,Bitmap.height_combine] using shape t ok

/-- Count the visited rows separately from the grid work checked by Limits. -/
structure RenderMeter where
  /-- Exact result, including failure inside a row. -/
  out : Except Error Bitmap
  /-- Grid lookups, plane visits and clipped byte updates. -/
  cells : Nat
  /-- Rows entered before returning. -/
  rows : Nat

/-- Row loop stopping at the first malformed gray value. -/
def meteredRender (p : Params) (pats : Array Bitmap) (ps : List Bitmap)
    (off : Nat) : Nat → Nat → Bitmap → RenderMeter
  | _,0,b => ⟨.ok b,0,0⟩
  | y,n+1,b =>
    let r := meteredRenderRow p pats ps off y 0 p.gridWidth b
    match r.2 with
    | .error e => ⟨.error e,r.1,1⟩
    | .ok z =>
      let m := meteredRender p pats ps off (y+1) n z
      ⟨m.out,r.1+m.cells,m.rows+1⟩

/-- Cumulative costs including all rows before the first failure. -/
theorem meteredRender_eq {p : Params} {pats : Array Bitmap} {ps : List Bitmap}
    (inp : RenderInputs p pats ps) (off y n : Nat) (b : Bitmap) :
    let m := meteredRender p pats ps off y n b
    m.out = renderRows p pats ps off y n b ∧ m.cells ≤ p.gridWidth*n*cellBudget p pats.size ∧
    m.rows ≤ n ∧ ∀ t, m.out = .ok t → t.width = b.width ∧ t.height = b.height := by
  dsimp only
  induction n generalizing y b with
  | zero => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _,by intro t h; cases h; exact ⟨rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨er,cr,sr⟩ := meteredRenderRow_eq inp off y 0 p.gridWidth b
    rw [meteredRender,renderRows, Nat.mul_succ, Nat.add_mul]
    simp only [er]
    cases h : renderRow p pats ps off y 0 p.gridWidth b with
    | error e => exact ⟨rfl,by dsimp only; omega, Nat.succ_le_succ (Nat.zero_le _),
        by intro _ ok; cases ok⟩
    | ok z =>
      obtain ⟨w,k⟩ := sr z h
      obtain ⟨eq,cost,rows,shape⟩ := ih (y+1) z
      refine ⟨eq,by dsimp only; omega,Nat.succ_le_succ rows,?_⟩
      intro t ok
      obtain ⟨x,u⟩ := shape t ok
      exact ⟨x.trans w,u.trans k⟩

/-- Pattern shape is needed only after a successful first-pattern lookup.
An empty array satisfies this premise and fails at that lookup. -/
def UniformPats (a : Array Bitmap) : Prop :=
  ∀ b, a[0]? = some b → ∀ t ∈ a, t.width = b.width ∧ t.height = b.height

/-- The stored dictionary can have been checked under different
segment-specific limits from those used for the region. -/
theorem PatternBound.uniform {D : Limits} {d : PatternDictionary} (h : PatternBound D d) :
    UniformPats d.patterns := by
  intro b hb t ht
  obtain ⟨w,k,_⟩ := h.shape b (Array.mem_of_getElem? hb)
  obtain ⟨x,y,_⟩ := h.shape t ht
  exact ⟨x.trans w.symm,y.trans k.symm⟩

/-- Component costs. Fixed header and guard dispatch are separate from
all variable-size loops and allocations. -/
structure HalftoneMeter where
  /-- Exact region result. -/
  out : Except Error Bitmap
  /-- One skip row dispatch and one outside test per visited cell. -/
  skipWork : Nat := 0
  /-- Packed HSKIP allocation. -/
  skipBytes : Nat := 0
  /-- Plane decoding and XOR. -/
  planes : Nat := 0
  /-- Logical plane slots including failed attempts. -/
  slots : Nat := 0
  /-- Packed plane byte allowance. -/
  planeBytes : Nat := 0
  /-- HTREG allocation, also paid when rendering fails. -/
  image : Nat := 0
  /-- Grid row dispatch. -/
  rows : Nat := 0
  /-- Actual rendering charge bounded by the work guard. -/
  grid : Nat := 0

/-- After the guards, use the actual mask and gray decoder followed by
rendering only on success. -/
def meteredHalftone (L : Limits) (p : Params) (a : Array Bitmap) (r : Reader) :
    HalftoneMeter :=
  if a.size = 0 then {out := .error (Error.malformed .halftone r.pos 0 2)}
  else
    let s := meteredSkip p
    let g := meteredGray L {grayParams p a.size with skip := s.2.2} r
    let base : HalftoneMeter :=
      {out := .error (Error.malformed .halftone r.pos 0 2), skipWork := s.1, skipBytes := s.2.1,
       planes := g.work, slots := g.slots, planeBytes := g.slots * packed p.gridWidth p.gridHeight}
    match g.out with
    | .error e => {base with out := .error e}
    | .ok ps =>
      let b := Bitmap.alloc p.width p.height p.defPixel
      let m := meteredRender p a ps r.pos 0 p.gridHeight b
      {base with out := m.out, image := b.data.size, rows := m.rows, grid := m.cells}

/-- All variable costs and allocation requests bounded on any return.
Every success preserves the region dimensions and exact packed size. -/
structure HalftoneRun (L : Limits) (w h bytes : Nat) (m : HalftoneMeter)
    (out : Except Error Bitmap) : Prop where
  /-- Full diagnostic agreement. -/
  eq : m.out = out
  /-- Mask work. -/
  skipWork : m.skipWork ≤ L.maxGridCells + L.maxPageSide
  /-- Skip buffer. -/
  skipBytes : m.skipBytes ≤ maxPacked L
  /-- Gray trace cost. -/
  planes : m.planes ≤ grayWork L bytes
  /-- Plane slots. -/
  slots : m.slots ≤ 2 * Spec.GrayScale.ceilLog2 L.maxPatterns
  /-- Plane packed storage. -/
  planeBytes : m.planeBytes ≤ 2 * Spec.GrayScale.ceilLog2 L.maxPatterns * maxPacked L
  /-- Output buffer. -/
  image : m.image ≤ maxPacked L
  /-- Grid rows. -/
  rows : m.rows ≤ L.maxPageSide
  /-- Placement charge. -/
  grid : m.grid ≤ L.maxWork
  /-- Successful region. -/
  success : ∀ t, out = .ok t → t.width = w ∧ t.height = h ∧ Fits L t ∧
    t.data.size = packed w h ∧ t.data.size = m.image

private theorem htRejected (L : Limits) (w h bytes : Nat) (e : Error) :
    HalftoneRun L w h bytes {out := .error e} (.error e) :=
  ⟨rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
    Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,by intro _ he; cases he⟩

/-- Composition of the mask, plane and rendering traces. No assumption
that the plane decoder or pattern lookup succeeds. -/
theorem meteredHalftone_eq {L : Limits} {p : Params} {a : Array Bitmap} {r : Reader}
    (shape : ∀ b ∈ a, b.width = p.patWidth ∧ b.height = p.patHeight)
    (count : a.size ≤ L.maxPatterns) (cells : p.gridWidth*p.gridHeight ≤ L.maxGridCells)
    (grid : Dims L p.gridWidth p.gridHeight) (image : Dims L p.width p.height)
    (cap : work p a.size ≤ L.maxWork) (bytes : Nat) (le : r.stop ≤ bytes) :
    HalftoneRun L p.width p.height bytes (meteredHalftone L p a r) (decode L p a r) := by
  unfold meteredHalftone decode
  split
  · exact htRejected ..
  obtain ⟨es,ws,bs⟩ := meteredSkip_eq p a.size grid cells
  have g := gray_bound L (grayParams p a.size) r grid (gray_bpp p count) bytes le
  have eg : {grayParams p a.size with skip := (meteredSkip p).2.2} = grayParams p a.size := by
    rw [es]
  simp only [eg,g.eq]
  cases hg : GrayScale.decode L (grayParams p a.size) r with
  | error e =>
    exact ⟨rfl,ws,bs,g.work,g.slots,g.allocation,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
      by intro _ h; cases h⟩
  | ok ps =>
    have inp : RenderInputs p a ps := ⟨shape,fun x y => (g.value hg x y).1⟩
    obtain ⟨eq,w,rows,ok⟩ := meteredRender_eq inp r.pos 0 p.gridHeight
      (Bitmap.alloc p.width p.height p.defPixel)
    have alloc : (Bitmap.alloc p.width p.height p.defPixel).data.size = packed p.width p.height :=
      Bitmap.size_eq _
    refine ⟨eq,ws,bs,g.work,g.slots,g.allocation,Nat.le_trans (Nat.le_of_eq alloc) image.bytes,
      Nat.le_trans rows grid.2.1,Nat.le_trans w cap,?_⟩
    intro t ht
    obtain ⟨x,y⟩ := ok t (eq.trans ht)
    have sz : t.data.size = packed p.width p.height := by rw [t.size_eq,x,y]; rfl
    exact ⟨x,y,by rw [Fits,x,y]; exact image,sz,sz.trans alloc.symm⟩

/-- Reproduce the order of all five size and work checks and the
first-pattern lookup. No loop runs after a rejected check. -/
def meteredHTRegion (L : Limits) (hd : HalftoneHeader) (a : Array Bitmap) (r : Reader) :
    HalftoneMeter :=
  match L.check .gridCells (hd.gridWidth*hd.gridHeight) .halftone r.pos with
  | .error e => {out := .error e}
  | .ok () =>
    match a[0]? with
    | none => {out := .error (Error.malformed .halftone r.pos 0 2)}
    | some b =>
      let p := paramsOf hd b.width b.height
      match L.check .patterns a.size .halftone r.pos with
      | .error e => {out := .error e}
      | .ok () =>
        match checkBitmapSize L p.gridWidth p.gridHeight .halftone r.pos with
        | .error e => {out := .error e}
        | .ok () =>
          match checkBitmapSize L p.width p.height .halftone r.pos with
          | .error e => {out := .error e}
          | .ok () =>
            match L.check .work (work p a.size) .halftone r.pos with
            | .error e => {out := .error e}
            | .ok () => meteredHalftone L p a r

/-- No checked-count, size or work premise. Empty dictionaries are included. -/
theorem meteredHTRegion_eq (L : Limits) (hd : HalftoneHeader) {a : Array Bitmap}
    (uniform : UniformPats a) (r : Reader) (bytes : Nat) (le : r.stop ≤ bytes) :
    HalftoneRun L hd.region.width hd.region.height bytes (meteredHTRegion L hd a r)
      (decodeRegion L hd a r) := by
  simp only [meteredHTRegion,decodeRegion,bind,Except.bind,throw]
  cases hc : L.check .gridCells (hd.gridWidth*hd.gridHeight) .halftone r.pos with
  | error e => exact htRejected ..
  | ok u =>
    cases u
    dsimp only
    cases hb : a[0]? with
    | none => exact htRejected ..
    | some b =>
      let p := paramsOf hd b.width b.height
      dsimp only
      cases hn : L.check .patterns a.size .halftone r.pos with
      | error e => exact htRejected ..
      | ok u =>
        cases u
        dsimp only
        cases hg : checkBitmapSize L (paramsOf hd b.width b.height).gridWidth
            (paramsOf hd b.width b.height).gridHeight .halftone r.pos with
        | error e => exact htRejected ..
        | ok u =>
          cases u
          dsimp only
          cases hi : checkBitmapSize L (paramsOf hd b.width b.height).width
              (paramsOf hd b.width b.height).height .halftone r.pos with
          | error e => exact htRejected ..
          | ok u =>
            cases u
            dsimp only
            cases hw : L.check .work (work (paramsOf hd b.width b.height) a.size) .halftone r.pos with
            | error e => exact htRejected ..
            | ok u =>
              cases u
              exact meteredHalftone_eq (p := p) (r := r) (a := a) (L := L) (uniform b hb)
                ((L.check_ok_iff ..).mp hn) ((L.check_ok_iff ..).mp hc)
                (check_ok.mp hg) (check_ok.mp hi) ((L.check_ok_iff ..).mp hw) bytes le

/-- The actual grid charge satisfies both caps used by the segment walker,
including when the work check fails or rendering stops mid-row. -/
theorem halftone_grid (L : Limits) (len : Nat) (hd : HalftoneHeader) {a : Array Bitmap}
    (uniform : UniformPats a) (r : Reader) :
    let m := meteredHTRegion (L.forSegment len) hd a r
    m.grid ≤ L.maxWork ∧ m.grid ≤ L.workBase + len * L.workPerByte :=
  (L.work_fits len _).mp (meteredHTRegion_eq (L.forSegment len) hd uniform r r.stop
    (Nat.le_refl _)).grid

/-- Fixed allowance for header, five checks and two emptiness tests.
The extra grid term covers inner combine row visits by placement_bound.
Gray work already includes plane initialization. -/
def HalftoneMeter.total (m : HalftoneMeter) :=
  8 + m.skipWork + m.skipBytes + m.planes + m.image + m.rows + 2*m.grid

/-- Work envelope for the enclosing byte buffer, with separate charges
for plane decoding and the grid work covered by the work check. -/
def halftoneBudget (L : Limits) (bytes : Nat) :=
  8 + (L.maxGridCells + L.maxPageSide) + maxPacked L + grayWork L bytes +
    maxPacked L + L.maxPageSide + 2*L.maxWork

/-- Packed allocations for the mask, planes and destination. The fresh MQ
contexts and MMR scan temporaries are accounted for in the plane decoder. -/
def HalftoneMeter.packed (m : HalftoneMeter) := m.skipBytes + m.planeBytes + m.image

/-- Total work and logical packed bytes through any exit. -/
theorem HalftoneRun.total {L : Limits} {w h bytes : Nat} {m : HalftoneMeter}
    {out : Except Error Bitmap} (run : HalftoneRun L w h bytes m out) :
    m.total ≤ halftoneBudget L bytes ∧
    m.packed ≤ (2 + 2*Spec.GrayScale.ceilLog2 L.maxPatterns) * maxPacked L := by
  obtain ⟨_,skip,mask,planes,_,alloc,image,rows,grid,_⟩ := run
  unfold HalftoneMeter.total halftoneBudget HalftoneMeter.packed
  rw [Nat.add_mul]
  omega

/-- The checked 38-byte fixed header and region procedure with the dictionary
provided by the control layer. -/
def meteredHTSegment (L : Limits) (r : Reader) (d : PatternDictionary) :
    HalftoneMeter × Except Error (RegionInfo × Bitmap) :=
  match parseHalftoneHeader r with
  | .error e => ({out := .error e},.error e)
  | .ok (hd,s) =>
    match hd.flags.checkMMR r with
    | .error e => ({out := .error e},.error e)
    | .ok () =>
      let m := meteredHTRegion L hd d.patterns s
      (m,match m.out with
        | .error e => .error e
        | .ok b => .ok (hd.region,b))

/-- Complete segment with exact errors, total resources, grid cap and
output size. No assumptions on input bytes or on successful decoding. -/
theorem halftone_bound (L : Limits) (r : Reader) {D : Limits} {d : PatternDictionary}
    (dict : PatternBound D d) :
    let m := meteredHTSegment L r d
    m.2 = decodeHalftoneSegment L r d ∧
    m.1.total ≤ halftoneBudget L r.stop ∧
    m.1.packed ≤ (2 + 2*Spec.GrayScale.ceilLog2 L.maxPatterns) * maxPacked L ∧
    m.1.grid ≤ L.maxWork ∧
    ∀ ri b, decodeHalftoneSegment L r d = .ok (ri,b) →
      b.width = ri.width ∧ b.height = ri.height ∧ Fits L b ∧
      b.data.size = packed ri.width ri.height ∧ b.data.size = m.1.image := by
  simp only [meteredHTSegment,decodeHalftoneSegment,bind,Except.bind,pure,Except.pure]
  cases hh : parseHalftoneHeader r with
  | error e =>
    have run := htRejected L 0 0 r.stop e
    exact ⟨rfl,run.total.1,run.total.2,run.grid,by intro _ _ ok; cases ok⟩
  | ok pair =>
    obtain ⟨hd,s⟩ := pair
    dsimp only
    cases hd.flags.checkMMR r
    · rename_i e
      have run := htRejected L 0 0 r.stop e
      exact ⟨rfl,run.total.1,run.total.2,run.grid,by intro _ _ ok; cases ok⟩
    have stop := (parseHalftoneHeader_spec hh).1.2.1
    have run := meteredHTRegion_eq L hd dict.uniform s r.stop (Nat.le_of_eq stop)
    refine ⟨?_,run.total.1,run.total.2,run.grid,?_⟩
    · dsimp only
      rw [run.eq]
      cases decodeRegion L hd d.patterns s <;> rfl
    · intro ri b ok
      dsimp only at ok
      cases h : decodeRegion L hd d.patterns s with
      | error e => simp [h] at ok
      | ok t =>
        rw [h] at ok
        cases ok
        exact run.success _ h

end JBIG2.Resources
