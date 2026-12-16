import JBIG2Spec.Resources.DictClass
import JBIG2Spec.Resources.DictArith
import JBIG2Spec.Resources.DictHuff

/-!
# Height loop resources (Plan §4 S3, T.88 6.5.5 step 4)

Charge each attempted class for DH, DW and its possible collective body.
Additional costs scale with symbol attempts across the dictionary. Even
the class that exhausts the empty-class allowance pays for its collective
data first. Charged work includes the final completion test and the loops
over widths for the area fold, size pairs and append. Slots count logical
array additions, including the temporary size pairs. Bitmap bytes exclude
borrowed inputs and retained entropy state.
-/

namespace JBIG2.Resources
open SymbolDict
open Spec.SymbolDict (heightClassFuel emptyClassLimit nextHeight)

variable {σ : Type} {L : Limits} {p : Params} {src : Source σ} {inv : σ → Prop}
  {c : DictCharges σ} {cap : DictCap} {s : σ} {extent : Nat}

/-- Work and packed bytes for finishing a class. -/
abbrev FinishCharges (σ : Type) := Nat → Array Nat → Array Bitmap → σ → Nat × Nat

/-- An invoked finish operation, including empty classes and errors. -/
def FinishContract (L : Limits) (p : Params) (src : Source σ) (inv : σ → Prop)
    (finish : FinishCharges σ) (extent : Nat) : Prop :=
  ∀ h ws syms s, inv s → CutSizes L h ws → (∀ a ∈ syms, Fits L a) →
    (finish h ws syms s).1 ≤ collectiveClassWork L extent (textLines L) 255 ws.size ∧
    (finish h ws syms s).2 ≤ collectiveClassBytes L ws.size ∧
    ∀ out u, finishClass p src h ws syms s = .ok (out,u) →
      out.size = syms.size + (if p.collective then ws.size else 0) ∧
      (∀ a ∈ out, Fits L a) ∧ inv u

/-- Arithmetic dictionaries finish without decoding or splitting a collective. -/
def arithFinishCharges : FinishCharges ArithState := fun _ _ _ _ => (1,0)

/-- No collective bitmap allocation is reachable in arithmetic mode. -/
theorem arithFinish_contract (L : Limits) (p : Params) (ar : p.huff = false)
    (size gb : Nat) :
    FinishContract L p (arithSource p) (ArithDictRetained size gb) arithFinishCharges 0 := by
  intro h ws syms s hs _ fits
  have nc : p.collective = false := by simp [Params.collective,ar]
  refine ⟨?_,Nat.zero_le _,?_⟩
  · unfold collectiveClassWork arithFinishCharges
    dsimp only
    omega
  · intro a u ok
    simp only [finishClass,nc,Bool.false_eq_true,↓reduceIte] at ok
    cases ok
    exact ⟨by simp [nc],fits,hs⟩

/-- The actual collective meter supplies both quantities for Huffman. -/
def huffFinishCharges (p : Params) (tb : HuffTables) : FinishCharges Text.HuffState :=
  fun h ws syms s =>
    let t := meterCollectiveClass p tb h ws syms s
    (t.work,t.bytes)

/-- The Huffman contract covers the direct and refinement modes. -/
theorem huffFinish_contract {tb : HuffTables} (hl : p.limits = some L)
    (tables : DictTables L tb) (agg : Text.HuffTables) (data : ByteArray)
    (stop size extent : Nat) :
    FinishContract L p (huffSource p tb agg) (DictHuffInv data stop size extent)
      (huffFinishCharges p tb) extent := by
  intro h ws syms s hs cuts fits
  obtain ⟨eq,b,w,post⟩ := dictHuff_collective hl tables agg h ws syms hs cuts fits
  rw [eq] at post
  exact ⟨w,b,post⟩

/-- Boundary after a class, before the next DH test. -/
structure HeightState (L : Limits) (p : Params) (inv : σ → Prop)
    (work : Nat) (st : Loop) (s : σ) : Prop where
  size : st.sizes.size ≤ p.numNewSyms
  balance : st.syms.size = p.inputSymbols.size + st.sizes.size
  fits : ∀ b ∈ st.syms, Fits L b
  state : inv s
  guarded : work ≤ L.maxWork

/-- Result after one class, carrying the remaining empty allowance and
the checked area so far. -/
structure HeightPass (σ : Type) extends DictMeter (Loop × σ × Nat × Nat) where
  attempts : Nat

private def dhError (cost : Nat) (e : Error) : HeightPass σ :=
  ⟨⟨.error e,1,0,1+cost,0,0⟩,0⟩

private def classError (cost : Nat) (t : ClassTrace σ) (e : Error) : HeightPass σ :=
  ⟨⟨.error e,1+t.ints,t.ids,1+cost+t.work,t.bytes,t.slots⟩,t.attempts⟩

private def finishError (cost : Nat) (t : ClassTrace σ) (f : Nat × Nat)
    (e : Error) : HeightPass σ :=
  ⟨⟨.error e,1+t.ints,t.ids,1+cost+t.work+f.1,t.bytes+f.2,t.slots⟩,t.attempts⟩

private def finished (cost : Nat) (t : ClassTrace σ) (f : Nat × Nat)
    (p : Params) (h : Nat) (ws : Array Nat) (syms : Array Bitmap)
    (st : Loop) (s : σ) (work empties : Nat) : HeightPass σ :=
  let next := st.addClass h ws syms
  let slots := t.slots + (if p.collective then ws.size else 0) + 2*ws.size
  ⟨⟨.ok (next,s,work + classWork h ws,empties),1+t.ints,t.ids,
    1+cost+t.work+f.1+3*ws.size,t.bytes+f.2,slots⟩,t.attempts⟩

/-- An attempted class after the completion check, up to and including
the empty allowance test. -/
def meterHeightPass (p : Params) (src : Source σ) (c : DictCharges σ)
    (finish : FinishCharges σ) (empties work : Nat) (st : Loop) (s : σ) : HeightPass σ :=
  let cost := c.int .iadh s
  match src.value .iadh s with
  | .error e => dhError cost e
  | .ok (dh,u) =>
    match nextHeight st.hcHeight dh with
    | none => dhError cost (.malformed .symbolDict (src.offset u) 0 8)
    | some h =>
      let t := meterClassLoop p src c h (p.numNewSyms-st.sizes.size) 0 work #[] st.syms u
      match t.out with
      | .error e => classError cost t e
      | .ok (ws,syms,v) =>
        let f := finish h ws syms v
        match finishClass p src h ws syms v with
        | .error e => finishError cost t f e
        | .ok (arr,z) =>
          if ws.size = 0 then
            match empties with
            | 0 =>
              let limit := emptyClassLimit p.numNewSyms
              finishError cost t f (.limitExceeded .work .symbolDict (src.offset z) (limit+1) limit)
            | e+1 => finished cost t f p h ws arr st z work e
          else finished cost t f p h ws arr st z work empties

/-- Fixed cost per class, including the worst allowed collective at width
zero as well as the two integer tests DH and terminating DW. -/
def heightFixed (L : Limits) (cap : DictCap) (extent : Nat) :=
  1 + cap.int + dictDwWork cap + 1 + collectiveWork L.maxPageArea extent (textLines L) 255

/-- Marginal cost per attempted symbol includes the width fold and cut. -/
def heightMarginal (L : Limits) (cap : DictCap) :=
  dictClassStepWork cap + 1 + cutWork L + 3

/-- Per-symbol packed storage allowance for nested work and a possible cut. -/
def heightSymbolBytes (L : Limits) := dictBitmapBytes L + maxPacked L

/-- The class budget preserves attempted counts even when its last
symbol or its collective fails. -/
structure HeightPassBound (L : Limits) (p : Params) (inv : σ → Prop)
    (cap : DictCap) (extent empties : Nat) (st : Loop) (t : HeightPass σ) : Prop where
  count : t.attempts ≤ p.numNewSyms - st.sizes.size
  ints : t.ints ≤ 2 + 4*t.attempts
  ids : t.ids ≤ t.attempts
  work : t.work ≤ heightFixed L cap extent + t.attempts * heightMarginal L cap
  bytes : t.bytes ≤ L.maxPageArea + t.attempts * heightSymbolBytes L
  slots : t.slots ≤ 4*t.attempts
  post : ∀ a u w e, t.out = .ok (a,u,w,e) →
    HeightState L p inv w a u ∧ a.sizes.size = st.sizes.size + t.attempts ∧
      (if t.attempts = 0 then e+1 = empties else e = empties)

variable {st : Loop} {base empties h : Nat} {finish : FinishCharges σ}

private theorem dh_bound {cost : Nat} (le : cost ≤ cap.int) (e : Error) :
    HeightPassBound L p inv cap extent empties st (dhError cost e) := by
  constructor <;> simp [dhError,heightFixed] <;> omega

private theorem pass_bound {cost : Nat} (le : cost ≤ cap.int)
    {t : ClassTrace σ}
    (hc : ClassBound L p inv cap h base (p.numNewSyms-st.sizes.size) #[] st.syms t)
    {f : Nat × Nat}
    (fw : f.1 ≤ collectiveClassWork L extent (textLines L) 255 t.attempts)
    (fb : f.2 ≤ collectiveClassBytes L t.attempts)
    (m : HeightPass σ) (attempts : m.attempts = t.attempts)
    (ints : m.ints = 1+t.ints) (ids : m.ids = t.ids)
    (work : m.work ≤ 1+cost+t.work+f.1+3*t.attempts)
    (bytes : m.bytes ≤ t.bytes+f.2) (slots : m.slots ≤ 4*t.attempts)
    (post : ∀ a u w e, m.out = .ok (a,u,w,e) →
      HeightState L p inv w a u ∧ a.sizes.size = st.sizes.size + t.attempts ∧
        (if t.attempts = 0 then e+1 = empties else e = empties)) :
    HeightPassBound L p inv cap extent empties st m := by
  have z := hc.work
  have b := hc.bytes
  have j := hc.ints
  have r := hc.reads
  have k := hc.committed
  constructor <;> rw [attempts]
  · exact hc.attempts
  · omega
  · rw [ids]; exact hc.ids
  · unfold dictClassWork at z
    unfold collectiveClassWork at fw
    simp only [heightFixed,heightMarginal,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ 3]
    omega
  · unfold collectiveClassBytes at fb
    rw [heightSymbolBytes,Nat.mul_add]
    omega
  · exact slots
  · exact post

private theorem pass_slots {t : ClassTrace σ}
    (hc : ClassBound L p inv cap h base (p.numNewSyms-st.sizes.size) #[] st.syms t) :
    t.slots ≤ 4*t.attempts := by
  have := hc.committed
  rw [hc.slots]
  split <;> omega

/-- One pass from arbitrary checked accumulated work. Only successful
classes contribute new sizes to the next height state. -/
theorem DictContract.heightPass (hc : DictContract L p src inv c cap)
    (hl : p.limits = some L) (hf : FinishContract L p src inv finish extent)
    (hs : HeightState L p inv base st s) (empties : Nat) :
    HeightPassBound L p inv cap extent empties st
      (meterHeightPass p src c finish empties base st s) := by
  obtain ⟨cost,post⟩ := hc.value .iadh hs.state
  simp only [meterHeightPass]
  split
  · exact dh_bound cost _
  rename_i dh u hu
  split
  · exact dh_bound cost _
  rename_i h _
  obtain ⟨_,bound⟩ := hc.heightClass hl (post _ _ hu) hs.fits h
    (p.numNewSyms-st.sizes.size) hs.guarded
  split
  · exact pass_bound cost bound (f := (0,0)) (Nat.zero_le _) (Nat.zero_le _) _ rfl rfl rfl
      (Nat.le_add_right ..) (Nat.le_refl _) (pass_slots bound) (fun _ _ _ _ ok => by cases ok)
  rename_i ws syms v hv
  obtain ⟨eq,inner⟩ := bound.post ws syms v hv
  have count := inner.widths
  rw [Array.size_empty,Nat.zero_add,eq] at count
  obtain ⟨fw,fb,after⟩ := hf h ws syms v inner.state inner.cuts inner.fits
  rw [count] at fw fb
  have failed (e : Error) : HeightPassBound L p inv cap extent empties st
      (finishError (c.int .iadh s)
        (meterClassLoop p src c h (p.numNewSyms-st.sizes.size) 0 base #[] st.syms u)
        (finish h ws syms v) e) :=
    pass_bound cost bound (f := finish h ws syms v) fw fb _ rfl rfl rfl
      (Nat.le_add_right ..) (Nat.le_refl _) (pass_slots bound) (fun _ _ _ _ ok => by cases ok)
  split
  · exact failed _
  rename_i arr z hz
  obtain ⟨size,fits,state⟩ := after arr z hz
  have remaining := bound.attempts
  rw [← eq] at remaining
  obtain ⟨next,limit,balance,_⟩ :=
    inner.addClass (prev := st.hcHeight) hs.balance size remaining hs.size
  have completed (e : Nat) (he : if ws.size = 0 then e+1 = empties else e = empties) :
      HeightPassBound L p inv cap extent empties st
        (finished (c.int .iadh s)
          (meterClassLoop p src c h (p.numNewSyms-st.sizes.size) 0 base #[] st.syms u)
          (finish h ws syms v) p h ws arr st z base e) := by
    refine pass_bound cost bound (f := finish h ws syms v) fw fb _ rfl rfl rfl
      ?_ (Nat.le_refl _) ?_ ?_
    · dsimp only [finished]; rw [count]; exact Nat.le_refl _
    · dsimp only [finished]
      rw [bound.slots,eq,count]
      split <;> omega
    · intro a y work n ok
      cases ok
      rw [eq] at next
      rw [count] at he
      exact ⟨⟨limit,balance,fits,state,inner.guarded⟩,next,he⟩
  split
  · rename_i empty
    cases empties with
    | zero => exact failed _
    | succ e => exact completed e (by simp [empty])
  · rename_i nonempty
    exact completed empties (by simp [nonempty])

/-- One pass is charged for every attempted DH, including an initial
source error. The final area records the last committed class. -/
structure HeightTrace (σ : Type) extends DictMeter (Loop × σ) where
  classes : Nat
  attempts : Nat
  area : Nat

private def halt (out : Except Error (Loop × σ)) (base : Nat) : HeightTrace σ :=
  ⟨⟨out,0,0,1,0,0⟩,0,0,base⟩

private def advanceHeight (t : HeightPass σ) (r : HeightTrace σ) : HeightTrace σ :=
  ⟨⟨r.out,t.ints+r.ints,t.ids+r.ids,t.work+r.work,t.bytes+r.bytes,t.slots+r.slots⟩,
    r.classes+1,t.attempts+r.attempts,r.area⟩

/-- Meter all reached class operations, stopping at the first failure. -/
def meterHeightLoop (p : Params) (src : Source σ) (c : DictCharges σ)
    (finish : FinishCharges σ) :
    Nat → Nat → Nat → Loop → σ → HeightTrace σ
  | 0, _, work, st, s =>
    if p.numNewSyms ≤ st.sizes.size then halt (.ok (st,s)) work
    else
      let bound := heightClassFuel p.numNewSyms
      halt (.error (.limitExceeded .work .symbolDict (src.offset s) (bound+1) bound)) work
  | fuel+1, empties, work, st, s =>
    if p.numNewSyms ≤ st.sizes.size then halt (.ok (st,s)) work
    else
      let m := meterHeightPass p src c finish empties work st s
      advanceHeight m (match m.out with
        | .error e => halt (.error e) work
        | .ok (a,v,w,n) => meterHeightLoop p src c finish fuel n w a v)

/-- Metering preserves the exact production answer on arbitrary input
including truncated reads and exhaustion of either structural budget. -/
theorem meterHeightLoop_eq (p : Params) (src : Source σ) (c : DictCharges σ)
    (finish : FinishCharges σ) (fuel empties work : Nat) (st : Loop) (s : σ) :
    (meterHeightLoop p src c finish fuel empties work st s).out =
      heightLoop p src fuel empties work st s := by
  induction fuel generalizing empties work st s with
  | zero =>
    rw [meterHeightLoop,heightLoop]
    split <;> rfl
  | succ fuel ih =>
    obtain ⟨syms,sizes,prev⟩ := st
    rw [meterHeightLoop,heightLoop]
    split
    · rfl
    simp only [advanceHeight,meterHeightPass,meterClassLoop_eq]
    cases src.value .iadh s with
    | error => rfl
    | ok pair =>
      obtain ⟨dh,u⟩ := pair
      dsimp only
      cases nextHeight prev dh with
      | none => rfl
      | some h =>
        dsimp only
        cases classLoop p src h (p.numNewSyms-sizes.size) 0 work #[] syms u with
        | error => rfl
        | ok triple =>
          obtain ⟨ws,arr,v⟩ := triple
          dsimp only
          cases finishClass p src h ws arr v with
          | error => rfl
          | ok pair =>
            obtain ⟨out,z⟩ := pair
            dsimp only
            by_cases he : ws.size = 0 <;> simp only [he,↓reduceIte]
            · cases empties with
              | zero => rfl
              | succ e => exact ih e _ _ z
            · exact ih empties _ _ z

/-- Work separates class dispatch and collective processing from the
linear per-symbol component. -/
def heightWork (L : Limits) (cap : DictCap) (extent classes attempts : Nat) :=
  1 + classes * heightFixed L cap extent + attempts * heightMarginal L cap

/-- Packed request bound across all classes. -/
def heightBytes (L : Limits) (classes attempts : Nat) :=
  classes * L.maxPageArea + attempts * heightSymbolBytes L

/-- Full output invariant needed by the export loop. -/
structure HeightDone (L : Limits) (p : Params) (inv : σ → Prop)
    (area : Nat) (a : Loop) (u : σ) : Prop where
  size : a.sizes.size = p.numNewSyms
  total : a.syms.size = p.total
  fits : ∀ b ∈ a.syms, Fits L b
  state : inv u
  guarded : area ≤ L.maxWork

/-- Every attempted symbol consumes one of the remaining positions, even
if the final attempted symbol fails. A successful loop fills them all. -/
structure HeightBound (L : Limits) (p : Params) (inv : σ → Prop) (cap : DictCap)
    (extent fuel remaining : Nat) (t : HeightTrace σ) : Prop where
  classes : t.classes ≤ fuel
  attempts : t.attempts ≤ remaining
  ints : t.ints ≤ 2*t.classes + 4*t.attempts
  ids : t.ids ≤ t.attempts
  work : t.work ≤ heightWork L cap extent t.classes t.attempts
  bytes : t.bytes ≤ heightBytes L t.classes t.attempts
  slots : t.slots ≤ 4*t.attempts
  area : t.area ≤ L.maxWork
  post : ∀ a u, t.out = .ok (a,u) → t.attempts = remaining ∧ HeightDone L p inv t.area a u

variable {fuel remaining : Nat}

private theorem halt_error (e : Error) (le : base ≤ L.maxWork) :
    HeightBound L p inv cap extent fuel remaining (halt (.error e) base) := by
  constructor <;> simp [halt,le,heightWork]

private theorem halt_ok (hs : HeightState L p inv base st s) (done : p.numNewSyms ≤ st.sizes.size) :
    HeightBound L p inv cap extent fuel (p.numNewSyms-st.sizes.size) (halt (.ok (st,s)) base) := by
  have eq := Nat.le_antisymm hs.size done
  refine ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,?_,Nat.zero_le _,Nat.zero_le _,
    hs.guarded,?_⟩
  · simp [halt,heightWork]
  · intro a u ok
    cases ok
    exact ⟨by simp [halt,eq],eq,by rw [hs.balance,eq]; rfl, hs.fits,hs.state,hs.guarded⟩

private theorem advance_bound {m : HeightPass σ} {r : HeightTrace σ}
    (first : HeightPassBound L p inv cap extent empties st m)
    (rest : HeightBound L p inv cap extent fuel
      (p.numNewSyms-st.sizes.size-m.attempts) r) :
    HeightBound L p inv cap extent (fuel+1) (p.numNewSyms-st.sizes.size) (advanceHeight m r) := by
  obtain ⟨cnt,i,j,w,b,k,_⟩ := first
  obtain ⟨classes,attempts,ints,ids,work,bytes,slots,area,post⟩ := rest
  refine ⟨Nat.succ_le_succ classes, ?_, ?_, Nat.add_le_add j ids, ?_, ?_, ?_, area, ?_⟩
  · dsimp only [advanceHeight]; omega
  · dsimp only [advanceHeight]; omega
  · dsimp only [advanceHeight]
    unfold heightWork at *
    rw [Nat.succ_mul,Nat.add_mul m.attempts]
    omega
  · dsimp only [advanceHeight]
    unfold heightBytes at *
    rw [Nat.succ_mul,Nat.add_mul m.attempts]
    omega
  · dsimp only [advanceHeight]; omega
  · intro a u ok
    obtain ⟨eq,done⟩ := post a u ok
    exact ⟨by dsimp only [advanceHeight]; omega,done⟩

/-- Bounds for arbitrary remaining structural fuel and empty allowance.
In particular, a failed final class need not have any accepted symbols. -/
theorem DictContract.heightLoop (hc : DictContract L p src inv c cap)
    (hl : p.limits = some L) (hf : FinishContract L p src inv finish extent)
    (hs : HeightState L p inv base st s) (fuel empties : Nat) :
    HeightBound L p inv cap extent fuel (p.numNewSyms-st.sizes.size)
      (meterHeightLoop p src c finish fuel empties base st s) := by
  induction fuel generalizing empties st s base with
  | zero =>
    rw [meterHeightLoop]
    split
    · exact halt_ok hs (by assumption)
    · exact halt_error _ hs.guarded
  | succ fuel ih =>
    rw [meterHeightLoop]
    split
    · exact halt_ok hs (by assumption)
    have pass := hc.heightPass hl hf hs empties
    apply advance_bound pass
    split
    · exact halt_error _ hs.guarded
    · rename_i a u w e ok
      obtain ⟨state,inc,_⟩ := pass.post a u w e ok
      have rest := ih state e
      rw [inc,← Nat.sub_sub] at rest
      exact rest

/-- The production initial state, including both structural budgets. -/
def meterHeights (p : Params) (src : Source σ) (c : DictCharges σ) (finish : FinishCharges σ)
    (s : σ) : HeightTrace σ :=
  meterHeightLoop p src c finish (heightClassFuel p.numNewSyms)
    (emptyClassLimit p.numNewSyms) 0 ⟨p.inputSymbols,#[],0⟩ s

/-- Immediate handoff to the export stage. The success branch provides
both the full symbol count and the backend state invariant. -/
theorem DictContract.heights (hc : DictContract L p src inv c cap)
    (hl : p.limits = some L) (hf : FinishContract L p src inv finish extent)
    (hs : inv s) (fits : ∀ a ∈ p.inputSymbols, Fits L a) :
    let m := meterHeights p src c finish s
    m.out = SymbolDict.heightLoop p src (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms)
      0 ⟨p.inputSymbols,#[],0⟩ s ∧
    HeightBound L p inv cap extent (heightClassFuel p.numNewSyms) p.numNewSyms m := by
  have init : HeightState L p inv 0 ⟨p.inputSymbols,#[],0⟩ s :=
    ⟨Nat.zero_le _,rfl,fits,hs,Nat.zero_le _⟩
  exact ⟨meterHeightLoop_eq ..,hc.heightLoop hl hf init _ _⟩

/-- Convert the measured counts to configured budgets after checkDict. -/
theorem HeightBound.limits {t : HeightTrace σ}
    (bound : HeightBound L p inv cap extent (heightClassFuel p.numNewSyms) p.numNewSyms t)
    (checked : p.numNewSyms ≤ L.maxSymbolsPerDict) :
    let maxClasses := heightClassFuel L.maxSymbolsPerDict
    t.classes ≤ maxClasses ∧ t.attempts ≤ L.maxSymbolsPerDict ∧
    t.ints ≤ 2 * maxClasses + 4 * L.maxSymbolsPerDict ∧ t.ids ≤ L.maxSymbolsPerDict ∧
    t.work ≤ heightWork L cap extent maxClasses L.maxSymbolsPerDict ∧
    t.bytes ≤ heightBytes L maxClasses L.maxSymbolsPerDict ∧
    t.slots ≤ 4 * L.maxSymbolsPerDict ∧ t.area ≤ L.maxWork := by
  have cl : t.classes ≤ heightClassFuel L.maxSymbolsPerDict := by
    exact Nat.le_trans bound.classes (Nat.add_le_add_right
      (Nat.add_le_add checked (Nat.add_le_add_right checked 1024)) 1)
  have sy := Nat.le_trans bound.attempts checked
  have times4 := Nat.mul_le_mul_left 4 sy
  refine ⟨cl,sy,Nat.le_trans bound.ints (Nat.add_le_add (Nat.mul_le_mul_left 2 cl) times4),
    Nat.le_trans bound.ids sy, ?_, ?_, Nat.le_trans bound.slots times4, bound.area⟩
  · exact Nat.le_trans bound.work (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ cl) _) (Nat.mul_le_mul_right _ sy))
  · exact Nat.le_trans bound.bytes
      (Nat.add_le_add (Nat.mul_le_mul_right _ cl) (Nat.mul_le_mul_right _ sy))

end JBIG2.Resources
