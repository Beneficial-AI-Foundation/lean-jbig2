import JBIG2Spec.Resources.DictStep

/-!
# Height class loop resources (Plan §4 S3, T.88 6.5.5 step 4c)

Count each DW test at its incoming source state, including the final test
for OOB at zero fuel. A nonnegative width with remaining fuel attempts one
guarded addition. On a failed addition, preserve the source work and byte
requests but commit no slots. A successful class is charged for its actual
widths, so the height loop can sum over symbols rather than repeatedly
charging for all the remaining symbol capacity.
-/

namespace JBIG2.Resources
open SymbolDict

variable {σ : Type} {L : Limits} {p : Params} {src : Source σ} {inv : σ → Prop}
  {c : DictCharges σ} {cap : DictCap} {s : σ}

/-- Width reads and guarded attempts are tracked separately from the total
number of outer integer calls. Accepted symbols count committed widths. -/
structure ClassTrace (σ : Type) extends DictMeter (Array Nat × Array Bitmap × σ) where
  reads : Nat
  attempts : Nat
  accepted : Nat

private def terminal (cost : Nat) (out : Except Error (Array Nat × Array Bitmap × σ)) :
    ClassTrace σ :=
  ⟨⟨out,1,0,1+cost,0,0⟩,1,0,0⟩

private def failedAdd (cost : Nat) (a : DictMeter (Array Nat × Array Bitmap × σ))
    (e : Error) : ClassTrace σ :=
  ⟨⟨.error e,1+a.ints,a.ids,1+cost+a.work,a.bytes,a.slots⟩,1,1,0⟩

private def acceptedAdd (cost : Nat) (a : DictMeter (Array Nat × Array Bitmap × σ))
    (t : ClassTrace σ) : ClassTrace σ :=
  ⟨⟨t.out,1+a.ints+t.ints,a.ids+t.ids,1+cost+a.work+t.work,a.bytes+t.bytes,a.slots+t.slots⟩,
    t.reads+1,t.attempts+1,t.accepted+1⟩

/-- Follow the production DW loop, including the distinct extra-symbol
and negative-width diagnostics. -/
def meterClassLoop (p : Params) (src : Source σ) (c : DictCharges σ) (h : Nat) :
    Nat → Int → Nat → Array Nat → Array Bitmap → σ → ClassTrace σ
  | 0, _, _, ws, syms, s =>
    terminal (c.int .iadw s) <|
      match src.int .iadw s with
      | .ok (none,u) => .ok (ws,syms,u)
      | .ok (some _,u) => .error (.malformed .symbolDict (src.offset u) 0 4)
      | .error e => .error e
  | n+1, symW, work, ws, syms, s =>
    let cost := c.int .iadw s
    match src.int .iadw s with
    | .error e => terminal cost (.error e)
    | .ok (none,u) => terminal cost (.ok (ws,syms,u))
    | .ok (some dw,u) =>
      if symW+dw < 0 then terminal cost (.error (.malformed .symbolDict (src.offset u) 0 5))
      else
        let w := (symW+dw).toNat
        let a := meterAddSymbol p src c h w work ws syms u
        match a.out with
        | .error e => failedAdd cost a e
        | .ok (ws',syms',v) =>
          acceptedAdd cost a (meterClassLoop p src c h n (symW+dw) (work+w*h) ws' syms' v)

/-- Exact result including the first error, with arbitrary initial loop state. -/
theorem meterClassLoop_eq (p : Params) (src : Source σ) (c : DictCharges σ) (h n : Nat)
    (symW : Int) (work : Nat) (ws : Array Nat) (syms : Array Bitmap) (s : σ) :
    (meterClassLoop p src c h n symW work ws syms s).out =
      classLoop p src h n symW work ws syms s := by
  induction n generalizing symW work ws syms s with
  | zero => rfl
  | succ n ih =>
    rw [meterClassLoop,classLoop]
    cases src.int .iadw s with
    | error => rfl
    | ok pair =>
      obtain ⟨dw,u⟩ := pair
      cases dw with
      | none => rfl
      | some dw =>
        dsimp only
        split
        · rfl
        rw [meterAddSymbol_eq]
        cases addSymbol p src h (symW+dw).toNat work ws syms u with
        | error => rfl
        | ok result =>
          obtain ⟨ws',syms',v⟩ := result
          exact ih _ _ _ _ _

/-- One DW dispatch plus one attempted source read. -/
def dictDwWork (cap : DictCap) := 1 + cap.int

/-- One guarded symbol step and a further DW dispatch. -/
def dictClassStepWork (cap : DictCap) := dictDwWork cap + dictAddWork cap

/-- Work for a class of at most n symbols, including a last DW read. -/
def dictClassWork (cap : DictCap) (n : Nat) := dictDwWork cap + n * dictClassStepWork cap

/-- Invariants needed after a successful loop exit. The starting arrays
may already have entries, including widths from this same class. -/
structure ClassPost (L : Limits) (p : Params) (inv : σ → Prop)
    (h base count : Nat) (ws : Array Nat) (syms : Array Bitmap)
    (ws' : Array Nat) (syms' : Array Bitmap) (u : σ) : Prop where
  widths : ws'.size = ws.size + count
  symbols : syms'.size = syms.size + (if p.collective then 0 else count)
  cuts : CutSizes L h ws'
  fits : ∀ a ∈ syms', Fits L a
  state : inv u
  guarded : base + classWork h ws' ≤ L.maxWork

/-- Counts and storage limits hold even on source errors, guard rejection
or failure after partially filling the class. -/
structure ClassBound (L : Limits) (p : Params) (inv : σ → Prop) (cap : DictCap)
    (h base n : Nat) (ws : Array Nat) (syms : Array Bitmap) (t : ClassTrace σ) : Prop where
  attempts : t.attempts ≤ n
  committed : t.accepted ≤ t.attempts
  pending : t.attempts ≤ t.accepted + 1
  reads : t.reads = t.accepted + 1
  ints : t.ints ≤ t.reads + 3 * t.attempts
  ids : t.ids ≤ t.attempts
  work : t.work ≤ dictClassWork cap t.attempts
  bytes : t.bytes ≤ t.attempts * dictBitmapBytes L
  slots : t.slots = (if p.collective then t.accepted else 2*t.accepted)
  post : ∀ ws' syms' u, t.out = .ok (ws',syms',u) → t.accepted = t.attempts ∧
    ClassPost L p inv h base t.accepted ws syms ws' syms' u

variable {h base n : Nat} {ws : Array Nat} {syms : Array Bitmap} {t : ClassTrace σ}

private theorem terminal_bound {cost : Nat} (hc : cost ≤ cap.int)
    {out : Except Error (Array Nat × Array Bitmap × σ)}
    (post : ∀ a b v, out = .ok (a,b,v) → ClassPost L p inv h base 0 ws syms a b v) :
    ClassBound L p inv cap h base n ws syms (terminal cost out) := by
  refine ⟨Nat.zero_le _,Nat.le_refl _,Nat.zero_le _,rfl,Nat.le_refl _,Nat.le_refl _,
    ?_,Nat.zero_le _,?_,fun _ _ _ ok => ⟨rfl,post _ _ _ ok⟩⟩
  · simp only [terminal,dictClassWork,dictDwWork,Nat.zero_mul,Nat.add_zero]
    exact Nat.add_le_add_left hc _
  · simp [terminal]

private theorem failed_bound {cost : Nat} (hc : cost ≤ cap.int)
    {a : DictMeter (Array Nat × Array Bitmap × σ)} (e : Error)
    (i : a.ints ≤ 3) (j : a.ids ≤ 1) (w : a.work ≤ dictAddWork cap)
    (b : a.bytes ≤ dictBitmapBytes L) (slots : a.slots = 0) :
    ClassBound L p inv cap h base (n+1) ws syms (failedAdd cost a e) := by
  constructor <;> simp [failedAdd,dictClassWork,dictClassStepWork,dictDwWork,slots] <;> omega

private theorem accepted_bound {cost : Nat} (hc : cost ≤ cap.int)
    {a : DictMeter (Array Nat × Array Bitmap × σ)}
    (i : a.ints ≤ 3) (j : a.ids ≤ 1) (w : a.work ≤ dictAddWork cap)
    (b : a.bytes ≤ dictBitmapBytes L)
    (slots : a.slots = if p.collective then 1 else 2)
    {ws' : Array Nat} {syms' : Array Bitmap}
    (len : ws'.size = ws.size + 1)
    (size : syms'.size = syms.size + (if p.collective then 0 else 1))
    (tail : ClassBound L p inv cap h base n ws' syms' t) :
    ClassBound L p inv cap h base (n+1) ws syms (acceptedAdd cost a t) := by
  obtain ⟨attempts,committed,pending,reads,ints,ids,work,bytes,slotCount,post⟩ := tail
  refine ⟨Nat.succ_le_succ attempts, Nat.succ_le_succ committed,
    Nat.succ_le_succ pending, congrArg Nat.succ reads, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [acceptedAdd]; omega
  · dsimp only [acceptedAdd]; omega
  · dsimp only [acceptedAdd]
    unfold dictClassWork at *
    rw [Nat.succ_mul]
    unfold dictClassStepWork dictDwWork at *
    omega
  · dsimp only [acceptedAdd]
    rw [Nat.succ_mul,Nat.add_comm (t.attempts * dictBitmapBytes L)]
    exact Nat.add_le_add b bytes
  · dsimp only [acceptedAdd]
    rw [slots,slotCount]
    split <;> omega
  · intro out arr u ok
    obtain ⟨same,full⟩ := post _ _ _ ok
    refine ⟨congrArg Nat.succ same, ?_, ?_,full.cuts,full.fits,full.state,full.guarded⟩
    · dsimp only [acceptedAdd]
      rw [full.widths,len]; omega
    · dsimp only [acceptedAdd]
      rw [full.symbols,size]
      split <;> omega

/-- The meter covers an arbitrary suffix of a class, with base work
from previous classes and the existing widths already paid for. -/
theorem DictContract.classLoop (hc : DictContract L p src inv c cap)
    (hl : p.limits = some L) (hs : inv s) (cuts : CutSizes L h ws)
    (fits : ∀ a ∈ syms, Fits L a) (n : Nat) (symW : Int)
    (guarded : base + classWork h ws ≤ L.maxWork) :
    ClassBound L p inv cap h base n ws syms
      (meterClassLoop p src c h n symW (base + classWork h ws) ws syms s) := by
  induction n generalizing symW ws syms s with
  | zero =>
    obtain ⟨cost,post⟩ := hc.int .iadw s hs
    rw [meterClassLoop]
    apply terminal_bound cost
    intro a b u ok
    split at ok <;> cases ok
    exact ⟨rfl,by simp,cuts,fits,post _ _ (by assumption),guarded⟩
  | succ n ih =>
    obtain ⟨cost,post⟩ := hc.int .iadw s hs
    rw [meterClassLoop]
    dsimp only
    split
    · exact terminal_bound cost (fun _ _ _ ok => by cases ok)
    · rename_i u hu
      apply terminal_bound cost
      intro a b v ok
      cases ok
      exact ⟨rfl,by simp,cuts,fits,post _ _ hu,guarded⟩
    · rename_i dw u hu
      split
      · exact terminal_bound cost (fun _ _ _ ok => by cases ok)
      let w := (symW+dw).toNat
      obtain ⟨i,j,z,b,_,err,added⟩ :=
        hc.addSymbol hl (post _ _ hu) cuts fits w (base + classWork h ws)
      split
      · rename_i e he
        exact failed_bound cost e i j z b (err e he)
      · rename_i ws' syms' v hv
        obtain ⟨slots,next⟩ := added ws' syms' v hv
        have eq : base + classWork h ws + w*h = base + classWork h ws' := by
          rw [next.accumulated,Nat.add_assoc]
        have guard' : base + classWork h ws' ≤ L.maxWork := eq ▸ next.guarded
        rw [eq]
        exact accepted_bound cost i j z b slots next.count next.symbols
          (ih next.state next.cuts next.fits _ guard')

/-- The bounds for a partially decoded or rejected class use only remaining
fuel. This includes errors after all widths have already been accepted. -/
theorem ClassBound.limits (hc : ClassBound L p inv cap h base n ws syms t) :
    t.reads ≤ n+1 ∧ t.ints ≤ 1+4*n ∧ t.ids ≤ n ∧
    t.work ≤ dictClassWork cap n ∧ t.bytes ≤ n * dictBitmapBytes L ∧ t.slots ≤ 2*n := by
  obtain ⟨attempts,committed,_,reads,ints,ids,work,bytes,slots,_⟩ := hc
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · exact Nat.le_trans work (Nat.add_le_add_left (Nat.mul_le_mul_right _ attempts) _)
  · exact Nat.le_trans bytes (Nat.mul_le_mul_right _ attempts)
  · rw [slots]
    split <;> omega

/-- At the call site inside heightLoop, there are no earlier widths.
A class with immediate OOB is valid even when h itself is unchecked. -/
theorem DictContract.heightClass (hc : DictContract L p src inv c cap)
    (hl : p.limits = some L) (hs : inv s) (fits : ∀ a ∈ syms, Fits L a)
    (h n : Nat) (guarded : base ≤ L.maxWork) :
    let t := meterClassLoop p src c h n 0 base #[] syms s
    t.out = SymbolDict.classLoop p src h n 0 base #[] syms s ∧
    ClassBound L p inv cap h base n #[] syms t := by
  have cuts : CutSizes L h #[] := by simp [CutSizes]
  have init : base + classWork h #[] ≤ L.maxWork := by simpa [classWork] using guarded
  refine ⟨meterClassLoop_eq .., ?_⟩
  simpa [classWork] using hc.classLoop hl hs cuts fits n 0 init

/-- Budget of a completed class in terms of its actual width count.
Use this bound for successful iterations and ClassBound.limits on error. -/
theorem ClassBound.complete (hc : ClassBound L p inv cap h base n #[] syms t)
    {out : Array Nat} {arr : Array Bitmap} {u : σ} (ok : t.out = .ok (out,arr,u)) :
    out.size ≤ n ∧ t.reads = out.size+1 ∧ t.ints ≤ 1+4*out.size ∧ t.ids ≤ out.size ∧
    t.work ≤ dictClassWork cap out.size ∧ t.bytes ≤ out.size * dictBitmapBytes L ∧
    t.slots = (if p.collective then out.size else 2*out.size) ∧
    arr.size = syms.size + (if p.collective then 0 else out.size) ∧
    CutSizes L h out ∧ (∀ a ∈ arr, Fits L a) ∧ inv u ∧
    base + classWork h out ≤ L.maxWork := by
  obtain ⟨eq,post⟩ := hc.post out arr u ok
  have count : out.size = t.accepted := by simpa using post.widths
  rw [count]
  have len := hc.attempts
  have ints := hc.ints
  have reads := hc.reads
  refine ⟨by omega,reads,by omega,?_,?_,?_,hc.slots,post.symbols,
    post.cuts,post.fits,post.state,post.guarded⟩
  · rw [eq]; exact hc.ids
  · rw [eq]; exact hc.work
  · rw [eq]; exact hc.bytes

/-- Finishing a collective class contributes its missing slots once.
In either mode the next height state represents precisely the original
input count and the enlarged sizes array. -/
theorem ClassPost.addClass {out : Array Nat} {arr final : Array Bitmap} {u : σ}
    {sizes : Array (Nat × Nat)} {prev : Nat}
    (post : ClassPost L p inv h base n #[] syms out arr u)
    (balance : syms.size = p.inputSymbols.size + sizes.size)
    (finished : final.size = arr.size + (if p.collective then out.size else 0))
    (remaining : n ≤ p.numNewSyms - sizes.size) (size : sizes.size ≤ p.numNewSyms) :
    let next := Loop.addClass ⟨#[],sizes,prev⟩ h out final
    next.sizes.size = sizes.size + n ∧ next.sizes.size ≤ p.numNewSyms ∧
    next.syms.size = p.inputSymbols.size + next.sizes.size ∧ next.syms.size ≤ p.total := by
  have count : out.size = n := by simpa using post.widths
  have change := post.symbols
  simp only [Loop.addClass,Array.size_append,Array.size_map,Params.total]
  cases hc : p.collective <;> simp [hc] at change finished <;> omega

end JBIG2.Resources
