import JBIG2.HalftoneSegment
import JBIG2Spec.Resources.Generic
import JBIG2Spec.Resources.Mmr

/-!
# Pattern dictionary work and storage (Plan §4 S3, T.88 6.7.5 and 7.4.4)

The collective bitmap and the cut patterns have different row padding.
Meter their packed storage separately, with context bytes and the pattern
array reservation also explicit. Work counts header and guard dispatch,
the generic or MMR trace, pattern initialization, clipped row/byte visits
and array pushes. Retention uses the production fold over actual buffer sizes.
-/

namespace JBIG2.Resources

open PatternDict
open Spec.PatternDict (Params)

/-- Uniform decoded shapes, packed retention and limits available to halftoning. -/
structure PatternBound (L : Limits) (d : PatternDictionary) : Prop where
  /-- Parsed header including positive, byte-sized sides. -/
  wf : d.header.WF
  /-- The output covers all gray levels. -/
  size : d.patterns.size = d.header.grayMax + 1
  /-- Size of the reserved pattern array. -/
  count : d.patterns.size ≤ L.maxPatterns
  /-- Whole collective bitmap. -/
  dims : Dims L (d.header.width * d.patterns.size) d.header.height
  /-- Every pattern is the advertised size. -/
  shape : ∀ b ∈ d.patterns, b.width = d.header.width ∧ b.height = d.header.height ∧ Fits L b
  /-- Exact retention charge, with byte rounding per pattern row. -/
  bytes : d.bytes = d.patterns.size * packed d.header.width d.header.height
  /-- Packed bytes never exceed the collective pixel count. -/
  retained : d.bytes ≤ L.maxPageArea

/-- Each output row uses at most one byte per pixel, including padding. -/
theorem pattern_packed (w h n : Nat) : n * packed w h ≤ (w * n) * h := by
  unfold packed
  rw [← Nat.mul_assoc, Nat.mul_comm n]
  exact Nat.mul_le_mul_right h (Nat.mul_le_mul_right n (by unfold Bitmap.strideOf; omega))

/-- A slice retains the destination dimensions and allocation exactly. -/
theorem pattern_cut_shape (p : Params) (coll : Bitmap) (g : Nat) :
    let b := cut p coll g
    b.width = p.width ∧ b.height = p.height ∧ b.data.size = packed p.width p.height := by
  dsimp only
  rw [(cut p coll g).size_eq]
  simp only [cut, Bitmap.width_combine, Bitmap.height_combine, Bitmap.width_alloc,
    Bitmap.height_alloc, packed, and_self]

/-- Per slice, one push, initialization and the two loops of Bitmap.combine. -/
def cutCost (p : Params) (coll : Bitmap) (g : Nat) : Nat :=
  let dst := Bitmap.alloc p.width p.height false
  let c := combineCounts dst coll (-((p.width*g : Nat) : Int)) 0
  1 + dst.data.size + c.2 + c.1*c.2

/-- combine_eq_loop gives the actual loops counted by combineCounts.
The row term is bounded independently even for a zero-width destination. -/
theorem cutCost_bound (p : Params) (coll : Bitmap) (g : Nat) :
    cutCost p coll g ≤ 1 + 2 * packed p.width p.height + p.height := by
  let dst := Bitmap.alloc p.width p.height false
  obtain ⟨_,rows,cells⟩ := combine_bounds dst coll (-((p.width*g : Nat) : Int)) 0
  have bytes : dst.data.size = packed p.width p.height := dst.size_eq
  have height : dst.height = p.height := rfl
  unfold cutCost
  dsimp only
  unfold dst at *
  omega

/-- Accumulate the actual per-slice costs, returning the same array. -/
def meteredCuts (p : Params) (coll : Bitmap) :
    Nat → Nat → Array Bitmap → Nat × Array Bitmap
  | 0,_,a => (0,a)
  | n+1,g,a =>
    let m := meteredCuts p coll n (g+1) (a.push (cut p coll g))
    (cutCost p coll g + m.1,m.2)

/-- The pattern count bounds all output pushes and per-slice byte work. -/
theorem meteredCuts_eq (p : Params) (coll : Bitmap) (n g : Nat) (a : Array Bitmap) :
    (meteredCuts p coll n g a).2 = cutAll p coll n g a ∧
    (meteredCuts p coll n g a).1 ≤ n * (1 + 2 * packed p.width p.height + p.height) := by
  induction n generalizing g a with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨e,c⟩ := ih (g+1) (a.push (cut p coll g))
    rw [meteredCuts,cutAll,Nat.succ_mul]
    exact ⟨e,by dsimp only; have := cutCost_bound p coll g; omega⟩

/-- The existing bytes remain, and each push adds one independently
padded pattern. The pre-existing elements need only have the right shape. -/
theorem cutAll_storage (p : Params) (coll : Bitmap) (n g : Nat) (a : Array Bitmap)
    (uniform : ∀ b ∈ a, b.width = p.width ∧ b.height = p.height) :
    let out := cutAll p coll n g a
    (∀ b ∈ out, b.width = p.width ∧ b.height = p.height) ∧
    out.foldl (fun k b => k + b.data.size) 0 =
      a.foldl (fun k b => k + b.data.size) 0 + n * packed p.width p.height := by
  dsimp only
  induction n generalizing g a with
  | zero => simpa [cutAll] using uniform
  | succ n ih =>
    obtain ⟨w,h,sz⟩ := pattern_cut_shape p coll g
    have next : ∀ b ∈ a.push (cut p coll g), b.width = p.width ∧ b.height = p.height := by
      intro b hb
      rcases Array.mem_push.mp hb with ha | rfl
      · exact uniform b ha
      · exact ⟨w,h⟩
    obtain ⟨shape,eq⟩ := ih (g+1) _ next
    rw [cutAll]
    refine ⟨shape,?_⟩
    rw [eq, Array.foldl_push, sz, Nat.succ_mul]
    omega

/-- Logical work and separate storage requests. The MMR work term includes
its changing-element operations, bounded internally by mmr_rows_bound. -/
structure PatternMeter (α : Type) where
  /-- Value or full error record. -/
  out : Except Error α
  /-- Total work through the first error or completion. -/
  work : Nat
  /-- Collective bitmap allocation. -/
  image : Nat
  /-- Fresh arithmetic context bytes. -/
  contexts : Nat
  /-- Reserved output slots. -/
  slots : Nat
  /-- Sum of initialized cut buffers. -/
  cuts : Nat

/-- A rejected guard or header requires no bitmap, contexts or array. -/
def patternReject {α : Type} (e : Error) (work : Nat) : PatternMeter α :=
  ⟨.error e,work,0,0,0,0⟩

/-- Cover either branch, including explicit context initialization and
an allowance for one offset scan per arithmetic pixel. -/
def collectiveBudget (L : Limits) (bytes : Nat) : Nat :=
  max (mmrWork L bytes)
    (1 + 65536 + maxPacked L + (L.maxPageArea + L.maxPageSide) + L.maxPageArea * 16)

/-- Mirror collective, using optional EOFB in the MMR branch. The input
dimensions have already passed the outer guard at the call site. -/
def meteredCollective (L : Limits) (p : Params) (r : Reader) : PatternMeter Bitmap :=
  if p.mmr then
    let m := meteredMmr false L p.collectiveWidth p.height r
    let result := match m.1 with
      | .ok (b,_) => Except.ok b
      | .error e => Except.error e
    ⟨result,m.2,packed p.collectiveWidth p.height,0,0,0⟩
  else
    let gp := genericParams p
    let d := genericStart gp r
    match Generic.validate gp with
    | none => ⟨.error (Error.malformed .patternDict r.pos p.template 1),
        1+d.cx.size,0,d.cx.size,0,0⟩
    | some (t,offs) =>
      let m := meteredGeneric t.sltpContext offs (Generic.shapeOf offs) gp.tpgdon gp.skip
        gp.width gp.height 0 false (Bitmap.alloc gp.width gp.height false) d
      let bytes := packed gp.width gp.height
      ⟨.ok m.2.1,1+d.cx.size+bytes+m.1+gp.width*gp.height*offs.length,bytes,d.cx.size,0,0⟩

/-- Exact erasure and resource bounds for the collective decode, including
an invalid arithmetic template or any MMR failure. -/
theorem meteredCollective_eq {L : Limits} {p : Params}
    (dims : Dims L p.collectiveWidth p.height) (r : Reader) :
    let m := meteredCollective L p r
    m.out = collective L p r ∧ m.work ≤ collectiveBudget L r.remaining ∧
    m.image ≤ maxPacked L ∧ m.contexts ≤ 65536 ∧ m.slots = 0 ∧ m.cuts = 0 := by
  unfold meteredCollective collective collectiveBudget
  dsimp only
  split
  · have eq : (meteredMmr false L p.collectiveWidth p.height r).1 =
        Mmr.decode L p.collectiveWidth p.height r := meteredMmr_eq false ..
    exact ⟨by rw [eq]; rfl, Nat.le_trans (mmr_bound false L p.collectiveWidth p.height r).1
      (Nat.le_max_left ..), dims.bytes, Nat.zero_le _, rfl, rfl⟩
  · let gp := genericParams p
    have d : Dims L gp.width gp.height := dims
    have cx := (generic_start_size gp r).2
    unfold Generic.decode
    cases hv : Generic.validate (genericParams p) with
    | none =>
      refine ⟨rfl,Nat.le_trans ?_ (Nat.le_max_right ..),Nat.zero_le _,cx,rfl,rfl⟩
      dsimp only
      unfold gp at cx
      omega
    | some pair =>
      obtain ⟨t,offs⟩ := pair
      obtain ⟨_,_,len,bits⟩ := generic_offsets hv
      obtain ⟨e,w⟩ := meteredGeneric_eq t.sltpContext offs (Generic.shapeOf offs)
        gp.tpgdon gp.skip gp.width gp.height 0 false (Bitmap.alloc gp.width gp.height false)
        (genericStart gp r)
      have scan := Nat.le_trans (Nat.mul_le_mul_left (gp.width * gp.height)
        (show offs.length ≤ 16 by omega)) d.ticks.2
      have loops := Nat.le_trans w d.ticks.1
      refine ⟨?_,Nat.le_trans ?_ (Nat.le_max_right ..),d.bytes,cx,rfl,rfl⟩
      · dsimp only
        unfold gp genericStart at e
        unfold genericStart
        rw [e]
      · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add_left cx 1) d.bytes) loops) scan

/-- Dimensions, size and exact retained bytes for a successful cut array. -/
theorem pattern_result {L : Limits} {hd : PatternDictHeader} (wf : hd.WF)
    (count : hd.grayMax + 1 ≤ L.maxPatterns)
    (dims : Dims L (hd.width * (hd.grayMax+1)) hd.height) (coll : Bitmap) :
    let p := Params.ofHeader hd
    PatternBound L ⟨hd, cutAll p coll p.count 0 (Array.mkEmpty p.count)⟩ := by
  let p := Params.ofHeader hd
  let a := Array.mkEmpty p.count (α := Bitmap)
  let out := cutAll p coll p.count 0 a
  have sz : out.size = hd.grayMax + 1 := by
    rw [show out = cutAll p coll p.count 0 a from rfl,size_cutAll]
    simp [a, p, Params.ofHeader, Params.count]
  obtain ⟨shape,bytes⟩ := cutAll_storage p coll p.count 0 a (by simp [a])
  have eq : out.foldl (fun k b => k + b.data.size) 0 =
      (hd.grayMax+1) * packed hd.width hd.height := by
    rw [show out = cutAll p coll p.count 0 a from rfl,bytes]
    simp [a,p,Params.ofHeader,Params.count]
  have side : hd.width ≤ hd.width * (hd.grayMax+1) := by rw [Nat.mul_succ]; omega
  have small := dims.shrink side (Nat.le_refl _)
  change PatternBound L ⟨hd,out⟩
  refine ⟨wf,sz,sz ▸ count,?_,?_,?_,?_⟩
  · dsimp only
    rw [sz]
    exact dims
  · intro b hb
    obtain ⟨w,h⟩ := shape b hb
    exact ⟨w,h,by rw [Fits,w,h]; exact small⟩
  · dsimp only [PatternDictionary.bytes]
    rw [eq,sz]
  · dsimp only [PatternDictionary.bytes]
    rw [eq]
    exact Nat.le_trans (pattern_packed ..) dims.2.2

/-- Reserve slots only after a successful collective decode. Failure
of a header or either limit check returns immediately. -/
def meteredPatterns (L : Limits) (r : Reader) : PatternMeter PatternDictionary :=
  match parsePatternDictHeader r with
  | .error e => patternReject e 1
  | .ok (hd,s) =>
    match hd.checkMMR r with
    | .error e => patternReject e 1
    | .ok () =>
      let p := Params.ofHeader hd
      match L.check .patterns p.count .patternDict s.pos with
      | .error e => patternReject e 2
      | .ok () =>
        match checkBitmapSize L p.collectiveWidth p.height .patternDict s.pos with
        | .error e => patternReject e 3
        | .ok () =>
          let c := meteredCollective L p s
          match c.out with
          | .error e => ⟨.error e,3+c.work,c.image,c.contexts,0,0⟩
          | .ok coll =>
            let m := meteredCuts p coll p.count 0 (Array.mkEmpty p.count)
            ⟨.ok ⟨hd,m.2⟩,3+c.work+p.count+m.1,c.image,c.contexts,p.count,
              p.count * packed p.width p.height⟩

/-- Input size only enters through the MMR credit term. Two count terms
for reservation and pushes, two area terms for allocation and byte work,
one area term for row visits (the header guarantees positive width). -/
def patternBudget (L : Limits) (bytes : Nat) :=
  3 + collectiveBudget L bytes + 2*L.maxPatterns + 3*L.maxPageArea

private theorem collective_mono (L : Limits) {n m : Nat} (le : n ≤ m) :
    collectiveBudget L n ≤ collectiveBudget L m := by
  have h := Nat.mul_le_mul_left (500 + 2 * L.maxPageSide) (Nat.mul_le_mul_left 8 le)
  unfold collectiveBudget mmrWork
  omega

private theorem pattern_cut_work {L : Limits} {p : Params} (pos : 0 < p.width)
    (count : p.count ≤ L.maxPatterns) (dims : Dims L p.collectiveWidth p.height) :
    p.count * (1 + 2 * packed p.width p.height + p.height) ≤
      L.maxPatterns + 3 * L.maxPageArea := by
  have bytes := Nat.le_trans (pattern_packed p.width p.height p.count) dims.2.2
  have w : p.count ≤ p.collectiveWidth := by
    unfold Params.collectiveWidth
    simpa using Nat.mul_le_mul_right p.count pos
  have h := Nat.le_trans (Nat.mul_le_mul_right p.height w) dims.2.2
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p.count 2]
  omega

/-- Bounded through every exit. On error, there is no pattern array.
On success the metered cut bytes coincide with the retention fold. -/
def PatternRun (L : Limits) (bytes : Nat) (m : PatternMeter PatternDictionary)
    (out : Except Error PatternDictionary) : Prop :=
  m.out = out ∧ m.work ≤ patternBudget L bytes ∧ m.image ≤ maxPacked L ∧
  m.contexts ≤ 65536 ∧ m.slots ≤ L.maxPatterns ∧ m.cuts ≤ L.maxPageArea ∧
  match out with
  | .error _ => m.slots = 0 ∧ m.cuts = 0
  | .ok d => PatternBound L d ∧ d.patterns.size = m.slots ∧ d.bytes = m.cuts

private theorem rejected_pattern (L : Limits) (bytes : Nat) (e : Error) {work : Nat}
    (w : work ≤ 3) : PatternRun L bytes (patternReject e work) (.error e) :=
  ⟨rfl,by change work ≤ _; unfold patternBudget; omega,
    Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,rfl,rfl⟩

/-- Composition with both real decoders and both outer guards. The fixed
seven-byte header parse and flag check together cost one operation. -/
theorem meteredPatterns_eq (L : Limits) (r : Reader) :
    PatternRun L r.remaining (meteredPatterns L r) (decodePatternDictSegment L r) := by
  simp only [meteredPatterns, decodePatternDictSegment, PatternDict.decodeRegion,
    bind, Except.bind, pure, Except.pure]
  cases hh : parsePatternDictHeader r with
  | error e => exact rejected_pattern _ _ _ (by decide)
  | ok pair =>
    obtain ⟨hd,s⟩ := pair
    dsimp only
    cases hd.checkMMR r
    · exact rejected_pattern _ _ _ (by decide)
    obtain ⟨adv,wf⟩ := parsePatternDictHeader_spec hh
    let p := Params.ofHeader hd
    have rem : s.remaining ≤ r.remaining := by
      unfold Reader.remaining
      rw [adv.1, adv.2.1]
      omega
    dsimp only
    cases hc : L.check .patterns (Params.ofHeader hd).count .patternDict s.pos with
    | error e => exact rejected_pattern _ _ _ (by decide)
    | ok u =>
      cases u
      have count : p.count ≤ L.maxPatterns := (L.check_ok_iff ..).mp hc
      dsimp only
      cases hdims : checkBitmapSize L (Params.ofHeader hd).collectiveWidth
          (Params.ofHeader hd).height .patternDict s.pos with
      | error e => exact rejected_pattern _ _ _ (by decide)
      | ok u =>
        cases u
        have dims := check_ok.mp hdims
        obtain ⟨er,cost,image,cx,_,_⟩ := meteredCollective_eq dims s
        have cap := Nat.le_trans cost (collective_mono L rem)
        simp only [er, PatternDict.decode]
        cases co : collective L (Params.ofHeader hd) s with
        | error e =>
          exact ⟨rfl,by dsimp only [patternBudget]; omega,image,cx,
            Nat.zero_le _,Nat.zero_le _,rfl,rfl⟩
        | ok coll =>
          obtain ⟨eq,w⟩ := meteredCuts_eq p coll p.count 0 (Array.mkEmpty p.count)
          have work := Nat.le_trans w (pattern_cut_work (p := p) wf.2.1 count dims)
          have d := pattern_result wf count dims coll
          have bytes := Nat.le_trans (pattern_packed p.width p.height p.count) dims.2.2
          refine ⟨?_,?_,image,cx,count,bytes,d,d.size,?_⟩
          · exact congrArg (fun a => Except.ok (PatternDictionary.mk hd a)) eq
          · dsimp only [patternBudget]
            unfold p at count work
            omega
          · exact d.bytes.trans (congrArg (fun n => n * packed hd.width hd.height) d.size)

/-- Invariant for the pattern dictionary supplied to a halftone segment. -/
theorem pattern_bound {L : Limits} {r : Reader} {d : PatternDictionary}
    (ok : decodePatternDictSegment L r = .ok d) : PatternBound L d := by
  have run := meteredPatterns_eq L r
  rw [ok] at run
  exact run.2.2.2.2.2.2.1


/-- The actual collective buffer has the dimensions and packed size
used in the work bound, under either compression mode. -/
theorem pattern_collective_size {L : Limits} {p : Params} {r : Reader} {b : Bitmap}
    (dims : Dims L p.collectiveWidth p.height) (ok : collective L p r = .ok b) :
    b.width = p.collectiveWidth ∧ b.height = p.height ∧ Fits L b ∧
    b.data.size = packed p.collectiveWidth p.height ∧ b.data.size ≤ maxPacked L := by
  unfold collective at ok
  split at ok
  · split at ok
    · rename_i bm z he
      cases ok
      obtain ⟨w,h,f,size⟩ := (mmr_bound false L p.collectiveWidth p.height r).2 _ _ he
      exact ⟨w,h,f,by rw [b.size_eq,w,h]; rfl,size⟩
    · cases ok
  · dsimp only at ok
    split at ok
    · rename_i bm d he
      cases ok
      obtain ⟨w,h,f,bytes,size,_⟩ := generic_fits (p := genericParams p) dims he
      exact ⟨w,h,f,bytes,size⟩
    · cases ok

/-- The retained buffers occupy no more than the collective pixel count.
The production fold charges each independently allocated row. -/
theorem PatternBound.area {L : Limits} {d : PatternDictionary} (h : PatternBound L d) :
    d.bytes ≤ (d.header.width * d.patterns.size) * d.header.height ∧
    (d.header.width * d.patterns.size) * d.header.height ≤ L.maxPageArea := by
  rw [h.bytes]
  exact ⟨pattern_packed ..,h.dims.2.2⟩

end JBIG2.Resources
