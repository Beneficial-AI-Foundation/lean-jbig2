import JBIG2Spec.Resources.Collective
import JBIG2Spec.Resources.TextLoop

/-!
# Dictionary symbol steps (Plan §4 S3, T.88 6.5.5 and 6.5.8)

Count each integer and ID call at its actual incoming state. A source
bitmap call supplies its work and packed byte requests, including work
before an error. Aggregates include nested text costs. The counters for
integer and ID calls refer to the outer dictionary only. The dictionary's
separate work guard counts pixel area, including a collective symbol whose
actual allocation is deferred until the end of the height class.
-/

namespace JBIG2.Resources
open SymbolDict
open IntDecode (IAxKind)

variable {σ : Type}

/-- Source charges per attempted operation. Bitmap charges are pairs
of work and packed bytes, including requests made during failed calls. -/
structure DictCharges (σ : Type) where
  int : IAxKind → σ → Nat
  symbolId : σ → Nat
  direct : Nat → Nat → σ → Nat × Nat
  refine : Refine.Params → σ → Nat × Nat
  aggregate : Text.Params → σ → Nat × Nat

/-- Per-call work budgets. Packed bitmap budgets use the checked dimensions
and the instance cap for nested text. -/
structure DictCap where
  int : Nat
  symbolId : Nat
  direct : Nat
  refine : Nat
  aggregate : Nat

/-- Postcondition of all three bitmap source operations. -/
def DictBitmapPost (inv : σ → Prop) (w h : Nat) (out : Except Error (Bitmap × σ)) : Prop :=
  ∀ b u, out = .ok (b,u) → b.width = w ∧ b.height = h ∧ inv u

/-- The source must preserve its invariant upon success. The work and
storage bounds also apply to source errors. Only the aggregate parameters
actually constructed by the dictionary decoder are required. -/
structure DictContract (L : Limits) (p : Params) (src : Source σ) (inv : σ → Prop)
    (c : DictCharges σ) (cap : DictCap) : Prop where
  int : ∀ t s, inv s → c.int t s ≤ cap.int ∧
    ∀ v u, src.int t s = .ok (v,u) → inv u
  symbolId : ∀ s, inv s → c.symbolId s ≤ cap.symbolId ∧
    ∀ id u, src.symbolId s = .ok (id,u) → inv u
  direct : ∀ w h s, inv s → Dims L w h →
    (c.direct w h s).1 ≤ cap.direct ∧ (c.direct w h s).2 ≤ packed w h ∧
    DictBitmapPost inv w h (src.direct w h s)
  refine : ∀ (rp : Refine.Params) s, inv s → Dims L rp.width rp.height →
    (c.refine rp s).1 ≤ cap.refine ∧ (c.refine rp s).2 ≤ packed rp.width rp.height ∧
    DictBitmapPost inv rp.width rp.height (src.refine rp s)
  aggregate : ∀ (w h n : Nat) (syms : Array Bitmap) s, inv s → Dims L w h →
    n ≤ L.maxTextInstances → (∀ a ∈ syms, Fits L a) →
    let tp := aggParams p w h n syms
    (c.aggregate tp s).1 ≤ cap.aggregate ∧
    (c.aggregate tp s).2 ≤ (L.maxTextInstances + 1) * maxPacked L ∧
    DictBitmapPost inv w h (src.aggregate tp s)

variable {L : Limits} {p : Params} {src : Source σ} {inv : σ → Prop}
  {c : DictCharges σ} {cap : DictCap} {s : σ} {w h : Nat}

/-- Value reads have the same cost as the underlying attempted integer,
including a rejected OOB. -/
theorem DictContract.value (hc : DictContract L p src inv c cap) (t : IAxKind)
    (hs : inv s) :
    c.int t s ≤ cap.int ∧ ∀ v u, src.value t s = .ok (v,u) → inv u := by
  obtain ⟨cost,post⟩ := hc.int t s hs
  refine ⟨cost, fun _ _ ok => ?_⟩
  unfold Source.value at ok
  split at ok <;> cases ok
  exact post _ _ (by assumption)

/-- Shared count record for the source reads and the height-class step.
Slots are the widths and bitmap references actually appended. -/
structure DictMeter (α : Type) where
  out : Except Error α
  ints : Nat
  ids : Nat
  work : Nat
  bytes : Nat
  slots : Nat

/-- The decoder reads both offsets before the ID lookup. Only a valid
reference reaches the refinement source. -/
def meterRefineOne (p : Params) (src : Source σ) (c : DictCharges σ)
    (w h : Nat) (syms : Array Bitmap) (s : σ) : DictMeter (Bitmap × σ) :=
  let cost := c.symbolId s
  match src.symbolId s with
  | .error e => ⟨.error e,0,1,cost,0,0⟩
  | .ok (id,u) =>
    let cost := cost + c.int .iardx u
    match src.value .iardx u with
    | .error e => ⟨.error e,1,1,cost,0,0⟩
    | .ok (x,v) =>
      let cost := cost + c.int .iardy v
      match src.value .iardy v with
      | .error e => ⟨.error e,2,1,cost,0,0⟩
      | .ok (y,t) =>
        match syms[id]? with
        | none => ⟨.error (.malformed .symbolDict (src.offset t) id 2),2,1,cost+1,0,0⟩
        | some ref =>
          let rp := refineParams p w h ref x y
          let r := c.refine rp t
          ⟨src.refine rp t,2,1,cost+1+r.1,r.2,0⟩

/-- Exact single-refinement outcome including bad ID and source diagnostics. -/
theorem meterRefineOne_eq (p : Params) (src : Source σ) (c : DictCharges σ)
    (w h : Nat) (syms : Array Bitmap) (s : σ) :
    (meterRefineOne p src c w h syms s).out = refineOne p src w h syms s := by
  simp only [meterRefineOne,refineOne]
  cases src.symbolId s with
  | error => rfl
  | ok pair =>
    obtain ⟨id,u⟩ := pair
    dsimp only
    cases src.value .iardx u with
    | error => rfl
    | ok pair =>
      obtain ⟨x,v⟩ := pair
      dsimp only
      cases src.value .iardy v with
      | error => rfl
      | ok pair =>
        cases pair
        dsimp only
        cases syms[id]? <;> rfl

/-- A refinement costs one ID, two offsets, one lookup and one bitmap. -/
def dictRefineWork (cap : DictCap) := cap.symbolId + 2 * cap.int + 1 + cap.refine

/-- Resource bounds before and after the ID check. -/
theorem DictContract.refineOne (hc : DictContract L p src inv c cap)
    (d : Dims L w h) (hs : inv s) (syms : Array Bitmap) :
    let t := meterRefineOne p src c w h syms s
    t.ints ≤ 2 ∧ t.ids = 1 ∧ t.work ≤ dictRefineWork cap ∧ t.bytes ≤ packed w h ∧
    t.slots = 0 ∧ DictBitmapPost inv w h t.out := by
  obtain ⟨idCost,idPost⟩ := hc.symbolId s hs
  simp only [meterRefineOne,dictRefineWork]
  split
  · exact ⟨Nat.zero_le _,rfl,by dsimp only; omega,Nat.zero_le _,rfl,fun _ _ ok => by cases ok⟩
  rename_i id u hu
  obtain ⟨xCost,xPost⟩ := hc.value .iardx (idPost _ _ hu)
  split
  · exact ⟨by dsimp only; decide,rfl,by dsimp only; omega,Nat.zero_le _,rfl,
      fun _ _ ok => by cases ok⟩
  rename_i x v hv
  obtain ⟨yCost,yPost⟩ := hc.value .iardy (xPost _ _ hv)
  split
  · exact ⟨Nat.le_refl _,rfl,by dsimp only; omega,Nat.zero_le _,rfl,fun _ _ ok => by cases ok⟩
  rename_i y t ht
  split
  · exact ⟨Nat.le_refl _,rfl,by dsimp only; omega,Nat.zero_le _,rfl,fun _ _ ok => by cases ok⟩
  rename_i ref _
  obtain ⟨work,bytes,post⟩ :=
    hc.refine (refineParams p w h ref x y) t (yPost _ _ ht) d
  exact ⟨Nat.le_refl _,rfl,by dsimp only; omega,bytes,rfl,post⟩

/-- Read REFAGGNINST only in the refinement/aggregation mode. A
single refinement bypasses the text-instance guard. -/
def meterSymbolBitmap (p : Params) (src : Source σ) (c : DictCharges σ)
    (w h : Nat) (syms : Array Bitmap) (s : σ) : DictMeter (Bitmap × σ) :=
  if p.refAgg then
    let cost := 1 + c.int .iaai s
    match src.value .iaai s with
    | .error e => ⟨.error e,1,0,cost,0,0⟩
    | .ok (n,u) =>
      if n ≤ 0 then ⟨.error (.malformed .symbolDict (src.offset u) 0 3),1,0,cost,0,0⟩
      else if n = 1 then
        let m := meterRefineOne p src c w h syms u
        { m with ints := 1 + m.ints, work := cost + m.work }
      else
        match checkInstances p n.toNat (src.offset u) with
        | .error e => ⟨.error e,1,0,cost+1,0,0⟩
        | .ok () =>
          let tp := aggParams p w h n.toNat syms
          let a := c.aggregate tp u
          ⟨src.aggregate tp u,1,0,cost+1+a.1,a.2,0⟩
  else
    let d := c.direct w h s
    ⟨src.direct w h s,0,0,1+d.1,d.2,0⟩

/-- Erase all charges, preserving aggregate and direct errors. -/
theorem meterSymbolBitmap_eq (p : Params) (src : Source σ) (c : DictCharges σ)
    (w h : Nat) (syms : Array Bitmap) (s : σ) :
    (meterSymbolBitmap p src c w h syms s).out = symbolBitmap p src w h syms s := by
  simp only [meterSymbolBitmap,symbolBitmap]
  split
  · cases src.value .iaai s with
    | error => rfl
    | ok pair =>
      obtain ⟨n,u⟩ := pair
      dsimp only
      split
      · rfl
      split
      · exact meterRefineOne_eq ..
      cases checkInstances p n.toNat (src.offset u) <;> rfl
  · rfl

/-- Maximum over the direct, single refinement and aggregate branches,
including dispatch, the possible REFAGGNINST and its guard. -/
def dictBitmapWork (cap : DictCap) : Nat :=
  1 + max cap.direct (cap.int + max (dictRefineWork cap) (1 + cap.aggregate))

/-- An aggregate bounds all of its refinement requests plus its own bitmap. -/
def dictBitmapBytes (L : Limits) := (L.maxTextInstances + 1) * maxPacked L

/-- Work, bytes and state for all symbol bitmap paths. -/
theorem DictContract.symbolBitmap (hc : DictContract L p src inv c cap)
    (hl : p.limits = some L) (d : Dims L w h) (hs : inv s)
    {syms : Array Bitmap} (fits : ∀ a ∈ syms, Fits L a) :
    let m := meterSymbolBitmap p src c w h syms s
    m.ints ≤ 3 ∧ m.ids ≤ 1 ∧ m.work ≤ dictBitmapWork cap ∧ m.bytes ≤ dictBitmapBytes L ∧
    m.slots = 0 ∧ DictBitmapPost inv w h m.out := by
  have le : packed w h ≤ dictBitmapBytes L := by
    unfold dictBitmapBytes
    rw [Nat.succ_mul]
    exact Nat.le_trans d.bytes (Nat.le_add_left ..)
  simp only [meterSymbolBitmap,dictBitmapWork]
  split
  · obtain ⟨cost,post⟩ := hc.value .iaai hs
    split
    · exact ⟨by dsimp only; decide,Nat.zero_le _,by dsimp only; omega,Nat.zero_le _,rfl,
        fun _ _ ok => by cases ok⟩
    rename_i n u hu
    have hi := post _ _ hu
    split
    · exact ⟨by dsimp only; decide,Nat.zero_le _,by dsimp only; omega,Nat.zero_le _,rfl,
        fun _ _ ok => by cases ok⟩
    split
    · obtain ⟨i,j,z,b,k,ok⟩ := hc.refineOne d hi syms
      exact ⟨by dsimp only; omega, Nat.le_of_eq j, by dsimp only; omega, Nat.le_trans b le, k, ok⟩
    split
    · exact ⟨by dsimp only; decide,Nat.zero_le _,by dsimp only; omega,Nat.zero_le _,rfl,
        fun _ _ ok => by cases ok⟩
    rename_i guardOk
    simp only [checkInstances,hl,Limits.check_ok_iff,Limits.get] at guardOk
    obtain ⟨z,b,ok⟩ := hc.aggregate w h n.toNat syms u hi d guardOk fits
    exact ⟨by dsimp only; decide,Nat.zero_le _,by dsimp only; omega,b,rfl,ok⟩
  · obtain ⟨z,b,ok⟩ := hc.direct w h s hs d
    exact ⟨Nat.zero_le _,Nat.zero_le _,by dsimp only; omega,Nat.le_trans b le,rfl,ok⟩

/-- Exact conjunction produced by the successful symbol and accumulated
work guards. No symbol is accepted based on an unchecked opposite side. -/
theorem dict_checkAdd (hl : p.limits = some L) (work w h off : Nat) :
    checkAdd p work w h off = .ok () ↔
      w ≤ L.maxSymbolSide ∧ h ≤ L.maxSymbolSide ∧ Dims L w h ∧ work + w*h ≤ L.maxWork := by
  rw [← check_ok (s := .symbolDict) (o := off)]
  change _ ↔ w ≤ L.get .symbolSide ∧ h ≤ L.get .symbolSide ∧ _ ∧ work + w*h ≤ L.get .work
  rw [← L.check_ok_iff .symbolSide w .symbolDict off,
    ← L.check_ok_iff .symbolSide h .symbolDict off,
    ← L.check_ok_iff .work (work + w*h) .symbolDict off]
  simp only [checkAdd, checkSymbol, checkWork, hl, bind, Except.bind]
  cases L.check .symbolSide w .symbolDict off <;>
    cases L.check .symbolSide h .symbolDict off <;>
    cases checkBitmapSize L w h .symbolDict off <;> simp

/-- The accumulator used when a class completes changes by the very
quantity checked by checkAdd. -/
theorem dict_classWork_push (ws : Array Nat) (w h : Nat) :
    classWork h (ws.push w) = classWork h ws + w*h := by
  simp [classWork, ← Array.foldl_toList]

/-- Measure the size and work guard as one fixed dispatch, then charge
one per push. A failed source call does not commit either push. -/
def meterAddSymbol (p : Params) (src : Source σ) (c : DictCharges σ)
    (h w work : Nat) (ws : Array Nat) (syms : Array Bitmap) (s : σ) :
    DictMeter (Array Nat × Array Bitmap × σ) :=
  match checkAdd p work w h (src.offset s) with
  | .error e => ⟨.error e,0,0,1,0,0⟩
  | .ok () =>
    if p.collective then ⟨.ok (ws.push w,syms,s),0,0,2,0,1⟩ else
      let m := meterSymbolBitmap p src c w h syms s
      match m.out with
      | .error e => ⟨.error e,m.ints,m.ids,1+m.work,m.bytes,0⟩
      | .ok (b,u) => ⟨.ok (ws.push w,syms.push b,u),m.ints,m.ids,3+m.work,m.bytes,2⟩

/-- Matching the uninstrumented step on every path. -/
theorem meterAddSymbol_eq (p : Params) (src : Source σ) (c : DictCharges σ)
    (h w work : Nat) (ws : Array Nat) (syms : Array Bitmap) (s : σ) :
    (meterAddSymbol p src c h w work ws syms s).out = addSymbol p src h w work ws syms s := by
  simp only [meterAddSymbol,addSymbol,meterSymbolBitmap_eq]
  cases checkAdd p work w h (src.offset s) with
  | error => rfl
  | ok =>
    dsimp only
    split
    · rfl
    cases symbolBitmap p src w h syms s with
    | error => rfl
    | ok pair => cases pair; rfl

/-- A failed guard propagates unchanged before any entropy operation. -/
theorem dict_guard_error (c : DictCharges σ) (ws : Array Nat) (syms : Array Bitmap)
    {work : Nat} {e : Error} (err : checkAdd p work w h (src.offset s) = .error e) :
    meterAddSymbol p src c h w work ws syms s = ⟨.error e,0,0,1,0,0⟩ ∧
    addSymbol p src h w work ws syms s = .error e := by
  simp [meterAddSymbol,addSymbol,err]

/-- Invariants handed to the recursive call of classLoop. -/
structure DictAdded (L : Limits) (p : Params) (inv : σ → Prop)
    (h w work : Nat) (ws : Array Nat) (syms : Array Bitmap)
    (ws' : Array Nat) (syms' : Array Bitmap) (u : σ) : Prop where
  widths : ws' = ws.push w
  count : ws'.size = ws.size + 1
  symbols : syms'.size = syms.size + (if p.collective then 0 else 1)
  cuts : CutSizes L h ws'
  fits : ∀ a ∈ syms', Fits L a
  state : inv u
  width : w ≤ L.maxSymbolSide
  height : h ≤ L.maxSymbolSide
  guarded : work + w*h ≤ L.maxWork
  accumulated : classWork h ws' = classWork h ws + w*h

/-- Work bound including the fixed guard and both possible pushes. -/
def dictAddWork (cap : DictCap) : Nat := 3 + dictBitmapWork cap

/-- The conserved width, symbol, work and source invariants distinguish
collective classes from classes materialized one symbol at a time.
All resource bounds apply even to a failed final attempt. -/
theorem DictContract.addSymbol (hc : DictContract L p src inv c cap)
    (hl : p.limits = some L) (hs : inv s) {ws : Array Nat} (cuts : CutSizes L h ws)
    {syms : Array Bitmap} (fits : ∀ a ∈ syms, Fits L a) (w work : Nat) :
    let m := meterAddSymbol p src c h w work ws syms s
    m.ints ≤ 3 ∧ m.ids ≤ 1 ∧ m.work ≤ dictAddWork cap ∧ m.bytes ≤ dictBitmapBytes L ∧
    m.slots ≤ 2 ∧ (∀ e, m.out = .error e → m.slots = 0) ∧
    ∀ ws' syms' u, m.out = .ok (ws',syms',u) →
      m.slots = (if p.collective then 1 else 2) ∧
      DictAdded L p inv h w work ws syms ws' syms' u := by
  simp only [meterAddSymbol,dictAddWork]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _,by dsimp only; omega,Nat.zero_le _,Nat.zero_le _,
      fun _ _ => rfl,fun _ _ _ ok => by cases ok⟩
  rename_i guardOk
  obtain ⟨hw,hh,d,area⟩ := (dict_checkAdd hl work w h _).mp guardOk
  have next : CutSizes L h (ws.push w) := by
    intro v hv
    rcases Array.mem_push.mp hv with hv | rfl
    · exact cuts _ hv
    · exact d
  split
  · rename_i coll
    refine ⟨Nat.zero_le _,Nat.zero_le _,by dsimp only; omega,Nat.zero_le _,
      by dsimp only; decide,(fun _ ok => by cases ok),?_⟩
    intro a b u ok
    cases ok
    exact ⟨rfl, rfl, Array.size_push _, by simp [coll], next, fits, hs, hw, hh, area,
      dict_classWork_push ..⟩
  · rename_i coll
    obtain ⟨i,j,z,b,_,post⟩ := hc.symbolBitmap hl d hs fits
    split
    · exact ⟨i,j,by dsimp only; omega,b,Nat.zero_le _,fun _ _ => rfl,
        fun _ _ _ ok => by cases ok⟩
    rename_i bm v hv
    obtain ⟨bw,bh,hi⟩ := post bm v hv
    have more : ∀ a ∈ syms.push bm, Fits L a := by
      intro a ha
      rcases Array.mem_push.mp ha with ha | rfl
      · exact fits _ ha
      · unfold Fits; rw [bw,bh]; exact d
    refine ⟨i,j,Nat.add_le_add_left z 3,b,Nat.le_refl _,(fun _ ok => by cases ok),?_⟩
    intro a t u ok
    cases ok
    exact ⟨rfl, rfl, Array.size_push _, by simp [coll], next, more, hi, hw, hh, area,
      dict_classWork_push ..⟩

/-- An excess area sum is diagnosed exactly after the symbol-size guard,
including the case of a width recorded for a collective bitmap. -/
theorem dict_work_error (hl : p.limits = some L) {work off : Nat}
    (size : checkSymbol p w h off = .ok ()) (excess : L.maxWork < work + w*h) :
    checkAdd p work w h off =
      .error (.limitExceeded .work .symbolDict off (work + w*h) L.maxWork) := by
  simp only [checkAdd,size,bind,Except.bind,checkWork,hl]
  exact (L.check_eq_error_iff .work (work + w*h) .symbolDict off).mpr excess

/-- Reuse the text meter on Table 17 parameters. In arithmetic mode this
applies to the nested MQ state before restoring the dictionary's GB contexts.
In Huffman mode it applies directly to the dictionary state. -/
theorem TextContract.dictAggregate {ts : Text.Source σ} {tc : TextCharges σ} {top : TextCap}
    (contract : TextContract L ts inv tc top) (hl : p.limits = some L)
    (hs : inv s) (d : Dims L w h) {n : Nat} (count : n ≤ L.maxTextInstances)
    {syms : Array Bitmap} (fits : ∀ a ∈ syms, Fits L a) :
    let tp := aggParams p w h n syms
    let m := meterTextLoop tp ts tc s
    m.work ≤ textRegionWork L top ∧ m.bytes ≤ dictBitmapBytes L ∧
    DictBitmapPost inv w h (Text.decodeWith tp ts s) := by
  have inputs : TextInputs L (aggParams p w h n syms) := ⟨hl,fits⟩
  obtain ⟨_,_,_,_,bytes,work,post⟩ := contract.decodeWith inputs hs d count
  refine ⟨work,bytes,?_⟩
  intro b u ok
  obtain ⟨bw,bh,_,_,hi⟩ := post b u ok
  exact ⟨bw,bh,hi⟩

end JBIG2.Resources
