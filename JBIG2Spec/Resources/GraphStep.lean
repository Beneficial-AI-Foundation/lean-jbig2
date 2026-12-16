import JBIG2.Structure
import JBIG2Spec.Resources.Header

/-!
# Graph validation step (Plan §4 S3, T.88 7.2.4–6 and 7.3.1–2)

Measure recursive visits up to the first error. Each reached phase reserves
its fixed checks and an upper charge for lookups and insertions per visit.
List charges include intermediate types, filtered tables, indices and pairs.
Retention lookup restarts at the head for each reference, so this component
can be quadratic. Hash costs here count calls and logical entries. Runtime
bucket representation, resizing and sharing are outside these counts.
-/

namespace JBIG2.Resources

/-- Logical map, set and array bounds after accepting i segments. -/
structure AuxFits (L : Limits) (i : Nat) (a : Aux) : Prop where
  /-- One number insertion per segment. -/
  numbers : a.byNumber.size ≤ i
  /-- One page-information insertion per page. -/
  infos : a.pageInfos.size ≤ a.pages.size
  /-- At most one page end per step. -/
  ended : a.ended.size ≤ i
  /-- At most one insertion per reference. -/
  used : a.usedInter.size ≤ i * L.maxReferredSegments
  /-- Retention also considers the current node. -/
  dead : a.dead.size ≤ i * (L.maxReferredSegments + 1)
  /-- Page-information array is limited independently. -/
  pages : a.pages.size ≤ L.maxPages
  /-- At most one page-information append per segment. -/
  count : a.pages.size ≤ i

/-- Start of validation. -/
theorem aux_empty (L : Limits) : AuxFits L 0 {} := by
  constructor <;> simp

/-- Retention lookup together with the number of list positions inspected. -/
def retentionAt : List Bool → Nat → Bool × Nat
  | [], _ => (false,0)
  | b :: _, 0 => (b,1)
  | _ :: bs, n+1 =>
    let t := retentionAt bs n
    (t.1, 1+t.2)

private theorem at_bound (bs : List Bool) (n : Nat) :
    (retentionAt bs n).1 = bs.getD n false ∧ (retentionAt bs n).2 ≤ bs.length := by
  induction bs generalizing n with
  | nil => simp [retentionAt]
  | cons b bs ih =>
    cases n with
    | zero => simp [retentionAt]
    | succ n =>
      obtain ⟨eq,le⟩ := ih n
      simp only [retentionAt,List.getD_cons_succ,List.length_cons,eq]
      exact ⟨trivial,by omega⟩

/-- Meter the lookups in the map over zipIdx, including duplicate references. -/
def retentionPairs (h : SegmentHeader) : List Nat → Nat → List (Nat × Bool) × Nat
  | [], _ => ([],0)
  | j :: js, k =>
    let p := retentionAt h.retention (k+1)
    let q := retentionPairs h js (k+1)
    ((j,p.1)::q.1,p.2+q.2)

/-- Work on the retention list is bounded by the product of the two lengths. -/
theorem retentionPairs_bound (h : SegmentHeader) (js : List Nat) (k : Nat) :
    let t := retentionPairs h js k
    t.1 = (js.zipIdx k).map (fun (j,i) => (j,h.retainsReferred i)) ∧
    t.2 ≤ js.length * h.retention.length ∧ t.1.length = js.length := by
  induction js generalizing k with
  | nil => simp [retentionPairs]
  | cons j js ih =>
    obtain ⟨eq,le,len⟩ := ih (k+1)
    obtain ⟨bit,cost⟩ := at_bound h.retention (k+1)
    simp only [retentionPairs, List.zipIdx_cons, List.map_cons, SegmentHeader.retainsReferred,
      List.length_cons, Nat.succ_mul]
    exact ⟨by rw [bit, eq]; rfl, by omega, by rw [len]⟩

-- An index lookup stops at the requested bit even with spare retention
-- bits. This sharper estimate pays for the separate release traversal.
private theorem retentionAt_steps (bs : List Bool) (n : Nat) :
    (retentionAt bs n).2 ≤ n + 1 := by
  induction bs generalizing n with
  | nil => simp [retentionAt]
  | cons b bs ih =>
    cases n with
    | zero => simp [retentionAt]
    | succ n =>
      simp only [retentionAt]
      have := ih n
      omega

private theorem retentionPairs_steps (h : SegmentHeader) (js : List Nat) (k cap : Nat)
    (hk : k + js.length ≤ cap) : (retentionPairs h js k).2 ≤ js.length * (cap + 1) := by
  induction js generalizing k with
  | nil => simp [retentionPairs]
  | cons j js ih =>
    rw [List.length_cons] at hk
    have bit := retentionAt_steps h.retention (k+1)
    have rest := ih (k+1) (by omega)
    simp only [retentionPairs, List.length_cons, Nat.succ_mul]
    omega

private abbrev Resolved (nodes : Array Node) (s : Segment) :=
  { l : List Nat // ∀ r ∈ l, ∃ hr : r < nodes.size, mayRefer s.header.type nodes[r].type = true }

/-- Dispatches visiting a reference, excluding the empty list base. -/
def meteredResolve (nodes : Array Node) (m : Std.HashMap Nat Nat) (s : Segment) :
    List Nat → Except Violation (Resolved nodes s) × Nat
  | [] => (.ok ⟨[], by simp⟩,0)
  | x :: xs =>
    if x < s.header.number then
      match m.get? x with
      | none => (.error (viol s .refMissing x),1)
      | some j =>
        if hj : j < nodes.size then
          if nodes[j].type == .colourPalette then (.error (viol s .refColour x),1)
          else if ht : mayRefer s.header.type nodes[j].type = true then
            let t := meteredResolve nodes m s xs
            match t.1 with
            | .error e => (.error e,1+t.2)
            | .ok ⟨l,hl⟩ =>
              (.ok ⟨j::l, by
                intro r hr
                rcases List.mem_cons.mp hr with rfl | hr
                · exact ⟨hj,ht⟩
                · exact hl r hr⟩,1+t.2)
          else (.error (viol s .refType x),1)
        else (.error (viol s .refMissing x),1)
    else (.error (viol s .refNotSmaller x),1)

/-- Each visited number needs at most one hash lookup and one node lookup.
Successful resolution also fixes the retained reference list length. -/
theorem resolveRefs_bound (nodes : Array Node) (m : Std.HashMap Nat Nat) (s : Segment)
    (xs : List Nat) :
    let t := meteredResolve nodes m s xs
    t.1 = resolveRefs nodes m s xs ∧ t.2 ≤ xs.length ∧
    ∀ v, t.1 = .ok v → v.val.length = xs.length := by
  induction xs with
  | nil => simp [meteredResolve,resolveRefs]
  | cons x xs ih =>
    obtain ⟨eq,le,ok⟩ := ih
    simp only [meteredResolve, resolveRefs, List.length_cons]
    split
    · cases m.get? x with
      | none => simp
      | some j =>
        simp only
        split
        · split
          · simp
          split
          · rw [← eq]
            cases he : (meteredResolve nodes m s xs).1 with
            | error e => simp; omega
            | ok v =>
              have len := ok _ he
              obtain ⟨l,hl⟩ := v
              simp only at len
              simp [len]; omega
          · simp
        · simp
    · simp

private def walkChecks {σ α : Type} (f : σ → α → Except Violation σ) :
    σ → List α → Except Violation σ × Nat
  | u, [] => (.ok u,0)
  | u, x :: xs =>
    match f u x with
    | .error e => (.error e,1)
    | .ok v =>
      let r := walkChecks f v xs
      (r.1,1+r.2)

private theorem walk_bound {σ α : Type} (f : σ → α → Except Violation σ) (size : σ → Nat)
    (grow : ∀ u x v, f u x = .ok v → size v ≤ size u + 1)
    (u : σ) (xs : List α) :
    let m := walkChecks f u xs
    m.2 ≤ xs.length ∧ ∀ v, m.1 = .ok v → size v ≤ size u + m.2 := by
  induction xs generalizing u with
  | nil => simp [walkChecks]
  | cons x xs ih =>
    simp only [walkChecks,List.length_cons]
    cases he : f u x with
    | error e => simp
    | ok v =>
      have le := grow u x v he
      obtain ⟨n,ok⟩ := ih v
      simp only
      refine ⟨by omega, ?_⟩
      intro w h
      have := ok w h
      omega

private def pageTest (nodes : Array Node) (s : Segment) (own : PageAssoc)
    (_ : Unit) (j : Nat) : Except Violation Unit :=
  need (assocCompatible own (assocAt nodes j))
    (viol s .refPage ((nodes[j]?).map Node.number |>.getD 0))

/-- Counts visits before a failed page test or the end. -/
def meteredRefPages (nodes : Array Node) (s : Segment) (own : PageAssoc) (xs : List Nat) :=
  walkChecks (pageTest nodes s own) () xs

/-- Each reference visits at most two array entries (association and diagnostic). -/
theorem checkRefPages_bound (nodes : Array Node) (s : Segment) (own : PageAssoc) (xs : List Nat) :
    let t := meteredRefPages nodes s own xs
    t.1 = checkRefPages nodes s own xs ∧ t.2 ≤ xs.length := by
  refine ⟨?_,(walk_bound (pageTest nodes s own) (fun _ => 0) (by simp) () xs).1⟩
  unfold meteredRefPages
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [walkChecks, checkRefPages]
    simp only [pageTest, bind, Except.bind]
    generalize need _ _ = v
    cases v with
    | error e => rfl
    | ok u => cases u; exact ih

private def interTest (nodes : Array Node) (s : Segment) (u : Std.HashSet Nat) (j : Nat) :
    Except Violation (Std.HashSet Nat) :=
  if (typeAt nodes j).isIntermediateRegion then
    if u.contains j then .error (viol s .intermediateReused ((nodes[j]?).map Node.number |>.getD 0))
    else .ok (u.insert j)
  else .ok u

/-- Counts visits in the intermediate-region consumer check. -/
def meteredInter (nodes : Array Node) (s : Segment) (u : Std.HashSet Nat) (xs : List Nat) :=
  walkChecks (interTest nodes s) u xs

/-- Each intermediate check performs at most one membership test and insertion.
All intermediate sets fit the initial size plus the number of references. -/
theorem checkInter_bound (nodes : Array Node) (s : Segment) (u : Std.HashSet Nat) (xs : List Nat) :
    let t := meteredInter nodes s u xs
    t.1 = checkInter nodes s u xs ∧ t.2 ≤ xs.length ∧
    ∀ v, t.1 = .ok v → v.size ≤ u.size + t.2 := by
  refine ⟨?_,walk_bound (interTest nodes s) Std.HashSet.size ?_ u xs⟩
  · unfold meteredInter
    induction xs generalizing u with
    | nil => rfl
    | cons x xs ih =>
      rw [walkChecks,checkInter]
      simp only [interTest]
      cases ht : (typeAt nodes x).isIntermediateRegion <;> cases hu : u.contains x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
  · intro a j v h
    unfold interTest at h
    split at h
    · split at h
      · contradiction
      · cases h; exact Std.HashSet.size_insert_le
    · cases h; omega

private def firstDead (d : Std.HashSet Nat) (tol : Bool) :
    List (Nat × Bool) → Option (Nat × Bool) × Nat
  | [] => (none, 0)
  | x :: xs =>
    if d.contains x.1 && !tol then (some x, 1)
    else
      let t := firstDead d tol xs
      (t.1, 1 + t.2)

private theorem firstDead_bound (d : Std.HashSet Nat) (tol : Bool) (xs : List (Nat × Bool)) :
    let t := firstDead d tol xs
    t.1 = xs.find? (fun p => d.contains p.1 && !tol) ∧ t.2 ≤ xs.length ∧
    (t.1 = none → t.2 = xs.length) := by
  induction xs with
  | nil => simp [firstDead]
  | cons x xs ih =>
    obtain ⟨eq,le,full⟩ := ih
    cases h : (d.contains x.1 && !tol) <;>
      simp only [firstDead,List.find?_cons,h,Bool.false_eq_true,↓reduceIte,List.length_cons]
    · exact ⟨eq, by omega, fun ok => by have := full ok; omega⟩
    · exact ⟨trivial,by omega,by intro nope; cases nope⟩

private theorem release_size (xs : List (Nat × Bool)) (d : Std.HashSet Nat) :
    (xs.foldl releaseIndex d).size ≤ d.size + xs.length := by
  induction xs generalizing d with
  | nil => simp
  | cons x xs ih =>
    have le : (releaseIndex d x).size ≤ d.size + 1 := by
      unfold releaseIndex
      split
      · omega
      · exact Std.HashSet.size_insert_le
    simp only [List.foldl_cons, List.length_cons]
    exact Nat.le_trans (ih _) (by omega)

/-- Count membership checks against the incoming set. Only a successful
search traverses the same number of pairs again for the release fold. -/
def meteredDead (nodes : Array Node) (s : Segment) (tol : Bool) (d : Std.HashSet Nat)
    (xs : List (Nat × Bool)) : Except Violation (Std.HashSet Nat) × Nat :=
  let t := firstDead d tol xs
  match t.1 with
  | some (j, _) => (.error (viol s .deadReference ((nodes[j]?).map Node.number |>.getD 0)), t.2)
  | none => (.ok (xs.foldl releaseIndex d), t.2)

/-- A successful scan visits every reference and the following fold inserts
at most one index per pair, including with duplicates or tolerance. -/
theorem checkDead_bound (nodes : Array Node) (s : Segment) (tol : Bool)
    (d : Std.HashSet Nat) (xs : List (Nat × Bool)) :
    let t := meteredDead nodes s tol d xs
    t.1 = checkDead nodes s tol d xs ∧ t.2 ≤ xs.length ∧
    ∀ v, t.1 = .ok v → v.size ≤ d.size + t.2 := by
  obtain ⟨eq,le,full⟩ := firstDead_bound d tol xs
  simp only [meteredDead,checkDead,← eq]
  cases h : (firstDead d tol xs).1 with
  | none =>
    simp only [full h]
    exact ⟨trivial, Nat.le_refl _, fun v hv => by cases hv; exact release_size xs d⟩
  | some j => exact ⟨rfl, le, fun _ hv => by cases hv⟩

/-! ## Fixed checks and the state transition -/

private theorem page_nonzero {o : Options} {fo : Bool} {a : Aux} {s : Segment}
    (ok : checkHeader o fo a s = .ok ()) (t : s.header.type == .pageInfo) : s.header.page ≠ 0 := by
  intro zero
  simp only [checkHeader, SegmentType.needsPage, t, Bool.or_true, Bool.true_or, zero,
    beq_self_eq_true, Bool.not_true, bne_self_eq_false, Bool.false_or, need,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ok
  repeat' first | contradiction | split at ok

/-- A successful page information header has passed the page-count guard. -/
theorem step_page_room {L : Limits} {o : Options} {fo : Bool} {a : Aux} {s : Segment}
    (ok : checkHeader o fo a s = .ok ())
    (pass : checkPage L a s (resolveAssoc s.header) = .ok ())
    (t : s.header.type == .pageInfo) : a.pages.size + 1 ≤ L.maxPages := by
  have nz := page_nonzero ok t
  have ty : s.header.type = .pageInfo := by
    cases h : s.header.type <;> rw [h] at t <;> first | rfl | contradiction
  simp only [checkPage, resolveAssoc, ty, show (SegmentType.pageInfo == .endOfFile) = false from rfl,
    show (s.header.page == 0) = false by simp [nz], Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, beq_self_eq_true, bind, Except.bind] at pass
  split at pass
  · contradiction
  split at pass
  · contradiction
  split at pass
  · contradiction
  omega

private theorem update_bound {L : Limits} {a : Aux} {i : Nat} {n : Node}
    {u d : Std.HashSet Nat} (ha : AuxFits L i a)
    (hu : u.size ≤ a.usedInter.size + L.maxReferredSegments)
    (hd : d.size ≤ a.dead.size + L.maxReferredSegments)
    (page : (n.type == .pageInfo) → a.pages.size + 1 ≤ L.maxPages) :
    AuxFits L (i+1) (a.update i n u d) := by
  obtain ⟨num,infos,ended,used,dead,pages,count⟩ := ha
  constructor
  · exact Nat.le_trans Std.HashMap.size_insert_le (Nat.succ_le_succ num)
  · simp only [Aux.update]
    cases n.assoc with
    | global => simp only; split <;> (try rw [Array.size_push]) <;> omega
    | page p =>
      simp only
      split
      · rw [Array.size_push]
        exact Nat.le_trans Std.HashMap.size_insert_le (Nat.succ_le_succ infos)
      · exact infos
  · simp only [Aux.update]
    cases n.assoc with
    | global => exact Nat.le.step ended
    | page p =>
      simp only
      split
      · exact Nat.le_trans Std.HashSet.size_insert_le (Nat.succ_le_succ ended)
      · exact Nat.le.step ended
  · simp only [Aux.update,Nat.succ_mul]
    omega
  · simp only [Aux.update,Nat.succ_mul]
    have := Std.HashSet.size_insert_le (m := d) (k := i)
    split <;> omega
  · simp only [Aux.update]
    split
    · rw [Array.size_push]; exact page ‹_›
    · exact pages
  · simp only [Aux.update]
    split <;> (try rw [Array.size_push]) <;> omega

/-- Upper charges for the phases reached before returning the recorded result.
A visit includes constant work (at most two array reads). Hash table calls
are charged separately so callers can allow for collisions. -/
structure GraphMeter (α : Type) where
  /-- Exact success or first violation. -/
  out : Except Violation α
  /-- Fixed checks and list visits. -/
  work : Nat
  /-- Hash get and contains calls. -/
  lookups : Nat
  /-- Hash insert calls. -/
  inserts : Nat
  /-- List slots for resolved references and intermediate lists. -/
  cells : Nat
  /-- Node constructions. -/
  nodes : Nat

private abbrev Sets := Std.HashSet Nat × Std.HashSet Nat

private def checks (L : Limits) (opt : Options) (nodes : Array Node) (a : Aux) (s : Segment)
    (refs : List Nat) : Except Violation Sets := do
  let t := s.header.type
  let assoc := resolveAssoc s.header
  need (refCountOk t (refs.map (typeAt nodes))) (viol s .refCount refs.length)
  checkRefPages nodes s assoc refs
  let used ← (if t == .extension then pure a.usedInter else checkInter nodes s a.usedInter refs)
  let bits := refs.zipIdx.map fun (j,k) => (j,s.header.retainsReferred k)
  let dead ← checkDead nodes s opt.deadRefs a.dead bits
  checkPage L a s assoc
  pure (used,dead)

private def inter (nodes : Array Node) (a : Aux) (s : Segment) (refs : List Nat) :=
  if s.header.type == .extension then (Except.ok a.usedInter,0)
  else meteredInter nodes s a.usedInter refs

-- The type map creates one list. The table filter creates at most one more.
-- Charge map, filter, both length traversals and the diagnostic length.
-- zipIdx and its map contribute two more lists and the explicit getD walk.
private def meterChecks (L : Limits) (opt : Options) (nodes : Array Node) (a : Aux)
    (s : Segment) (refs : List Nat) : GraphMeter Sets :=
  let n := refs.length
  let t := s.header.type
  let assoc := resolveAssoc s.header
  let u := 2 + 5*n
  match need (refCountOk t (refs.map (typeAt nodes))) (viol s .refCount refs.length) with
  | .error e => ⟨.error e,u,0,0,2*n,0⟩
  | .ok () =>
    let p := meteredRefPages nodes s assoc refs
    let v := u + 1 + p.2
    match p.1 with
    | .error e => ⟨.error e,v,0,0,2*n,0⟩
    | .ok () =>
      let i := inter nodes a s refs
      let w := v + 1 + i.2
      match i.1 with
      | .error e => ⟨.error e,w,i.2,i.2,2*n,0⟩
      | .ok used =>
        let bits := retentionPairs s.header refs 0
        let d := meteredDead nodes s opt.deadRefs a.dead bits.1
        let b := w + 2*n + bits.2 + 1 + d.2
        let k := i.2 + d.2
        match d.1 with
        | .error e => ⟨.error e,b,k,k,4*n,0⟩
        | .ok dead =>
          let out := (checkPage L a s assoc).map fun _ => (used,dead)
          -- On success firstDead_bound gives d.2 = n, charging the release fold.
          ⟨out,b+d.2+3,k+2,k,4*n,0⟩

private theorem inter_bound (nodes : Array Node) (a : Aux) (s : Segment) (refs : List Nat) :
    let i := inter nodes a s refs
    i.1 = (if s.header.type == .extension then pure a.usedInter else checkInter nodes s a.usedInter refs) ∧
    i.2 ≤ refs.length ∧ ∀ u, i.1 = .ok u → u.size ≤ a.usedInter.size + i.2 := by
  simp only [inter]
  split
  · simp [pure, Except.pure]
  · exact checkInter_bound ..

private theorem meterChecks_eq (L : Limits) (opt : Options) (nodes : Array Node)
    (a : Aux) (s : Segment) (refs : List Nat) :
    (meterChecks L opt nodes a s refs).out = checks L opt nodes a s refs := by
  simp only [meterChecks, checks, (checkRefPages_bound ..).1, (inter_bound ..).1,
    (checkDead_bound ..).1, (retentionPairs_bound ..).1, bind, Except.bind]
  generalize need _ _ = h
  cases h with
  | error e => rfl
  | ok u =>
    cases u
    cases checkRefPages nodes s (resolveAssoc s.header) refs with
    | error e => rfl
    | ok v =>
      cases v
      generalize (if s.header.type == .extension then pure a.usedInter
          else checkInter nodes s a.usedInter refs) = i
      cases i with
      | error e => rfl
      | ok used =>
        generalize checkDead _ _ _ _ _ = d
        cases d with
        | error e => rfl
        | ok dead =>
          cases checkPage L a s (resolveAssoc s.header) <;> rfl

private theorem checks_bound (L : Limits) (opt : Options) (nodes : Array Node)
    (a : Aux) (s : Segment) (refs : List Nat) :
    let t := meterChecks L opt nodes a s refs
    let n := refs.length
    t.work ≤ 8 + 11*n + n*(n+1) ∧
    t.lookups ≤ 2*n + 2 ∧ t.inserts ≤ 2*n ∧ t.cells ≤ 4*n ∧
    ∀ u d, t.out = .ok (u,d) →
      u.size ≤ a.usedInter.size + n ∧ d.size ≤ a.dead.size + n ∧
      checkPage L a s (resolveAssoc s.header) = .ok () := by
  have p := (checkRefPages_bound nodes s (resolveAssoc s.header) refs).2
  obtain ⟨_,i,used⟩ := inter_bound nodes a s refs
  have len := (retentionPairs_bound s.header refs 0).2.2
  have bits := retentionPairs_steps s.header refs 0 refs.length (by simp)
  obtain ⟨_,j,dead⟩ := checkDead_bound nodes s opt.deadRefs a.dead
    (retentionPairs s.header refs 0).1
  rw [len] at j
  simp only [meterChecks]
  split
  · simp only; exact ⟨by omega,by omega,by omega,by omega,by simp⟩
  split
  · simp only; exact ⟨by omega,by omega,by omega,by omega,by simp⟩
  split
  · simp only; exact ⟨by omega,by omega,by omega,by omega,by simp⟩
  rename_i u hu
  split
  · simp only; exact ⟨by omega,by omega,by omega,by omega,by simp⟩
  rename_i d hd
  have um := used u hu
  have dm := dead d hd
  simp only
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro v e he
  cases hp : checkPage L a s (resolveAssoc s.header) with
  | error err => rw [hp] at he; contradiction
  | ok x =>
    cases x
    rw [hp] at he
    cases he
    exact ⟨by omega,by omega,rfl⟩

/-- One validation step. The header reserves seven checks and a duplicate
lookup. Each visited reference permits one number lookup. Only success
constructs a node, queries its page index and updates the four tables. -/
def meteredStep (L : Limits) (opt : Options) (fo : Bool) (nodes : Array Node) (a : Aux)
    (s : Segment) : GraphMeter ({n : Node // n.seg = s ∧ NodeOk nodes n} × Aux) :=
  match checkHeader opt fo a s with
  | .error e => ⟨.error e,7,1,0,0,0⟩
  | .ok () =>
    let t := meteredResolve nodes a.byNumber s s.header.referred
    match t.1 with
    | .error e => ⟨.error e,8+t.2,1+t.2,0,0,0⟩
    | .ok ⟨refs,hrefs⟩ =>
      let c := meterChecks L opt nodes a s refs
      let steps := 8+t.2+c.work
      let look := 1+t.2+c.lookups
      let cells := t.2+c.cells
      match c.out with
      | .error e => ⟨.error e,steps,look,c.inserts,cells,0⟩
      | .ok (used,dead) =>
        let assoc := resolveAssoc s.header
        let pi := pageInfoOf nodes a.pageInfos s.header.type assoc
        let n : Node := { seg := s, assoc, refs, pageInfo := pi.1 }
        ⟨.ok (⟨n,rfl,hrefs,pi.2⟩,a.update nodes.size n used dead),steps+8,look+1,
          c.inserts+4,cells,1⟩

-- Lean lifts the conditional in the do-block of step over the continuation.
private def originalChecks (L : Limits) (opt : Options) (nodes : Array Node) (a : Aux)
    (s : Segment) (refs : List Nat) : Except Violation Sets := do
  let t := s.header.type
  let assoc := resolveAssoc s.header
  need (refCountOk t (refs.map (typeAt nodes))) (viol s .refCount refs.length)
  checkRefPages nodes s assoc refs
  let used ← if t == .extension then pure a.usedInter else checkInter nodes s a.usedInter refs
  let bits := refs.zipIdx.map fun (j,k) => (j,s.header.retainsReferred k)
  let dead ← checkDead nodes s opt.deadRefs a.dead bits
  checkPage L a s assoc
  pure (used,dead)

private theorem checks_eq (L : Limits) (opt : Options) (nodes : Array Node)
    (a : Aux) (s : Segment) (refs : List Nat) :
    checks L opt nodes a s refs = originalChecks L opt nodes a s refs := by
  cases h : (s.header.type == .extension) <;> simp only [checks, originalChecks, h,
    Bool.false_eq_true, ↓reduceIte]

/-- Exact agreement with step, including the first violation and the dependent proof. -/
theorem meteredStep_eq (L : Limits) (opt : Options) (fo : Bool) (nodes : Array Node)
    (a : Aux) (s : Segment) : (meteredStep L opt fo nodes a s).out = step L opt fo nodes a s := by
  simp only [meteredStep, step, (resolveRefs_bound ..).1, meterChecks_eq, checks_eq]
  cases checkHeader opt fo a s with
  | error e => rfl
  | ok u =>
    cases u
    cases resolveRefs nodes a.byNumber s s.header.referred with
    | error e => rfl
    | ok v =>
      obtain ⟨refs,h⟩ := v
      simp only
      unfold originalChecks
      split <;> rename_i hm <;> rw [hm] <;> rfl

/-- Fixed checks, traversals and retention-list access per segment. -/
def graphStepWork (L : Limits) : Nat :=
  24 + 11 * L.maxReferredSegments + L.maxReferredSegments * (L.maxReferredSegments + 8)

/-- Bounds per segment, valid with arbitrary preceding nodes and even when
the current segment fails. A successful step propagates AuxFits. -/
structure StepBound (L : Limits) (opt : Options) (fo : Bool) (nodes : Array Node)
    (a : Aux) (s : Segment) : Prop where
  /-- List and constant-block operations. -/
  work : (meteredStep L opt fo nodes a s).work ≤ graphStepWork L
  /-- Number, page and retention hash queries. -/
  lookups : (meteredStep L opt fo nodes a s).lookups ≤ 4 + 3 * L.maxReferredSegments
  /-- Hash insertions including those before a subsequent error. -/
  inserts : (meteredStep L opt fo nodes a s).inserts ≤ 4 + 2 * L.maxReferredSegments
  /-- Cumulative list-cell requests. -/
  cells : (meteredStep L opt fo nodes a s).cells ≤ 5 * L.maxReferredSegments
  /-- At most one node per step. -/
  node : (meteredStep L opt fo nodes a s).nodes ≤ 1
  /-- No failed step appends a node. -/
  failure : ∀ e, step L opt fo nodes a s = .error e → (meteredStep L opt fo nodes a s).nodes = 0
  /-- Retained lengths and the auxiliary invariant after acceptance. -/
  success : ∀ n b, step L opt fo nodes a s = .ok (n,b) →
    (meteredStep L opt fo nodes a s).nodes = 1 ∧ n.val.refs.length = s.header.referred.length ∧
    AuxFits L (nodes.size+1) b

/-- Single-step budget on the headers supplied by the parser. -/
theorem step_bound (L : Limits) (opt : Options) (fo : Bool) (nodes : Array Node)
    (a : Aux) (s : Segment) (ha : AuxFits L nodes.size a) (hs : HeaderFits L s.header) :
    StepBound L opt fo nodes a s := by
  have refs := hs.1
  have product := Nat.mul_le_mul refs (Nat.add_le_add_right refs 1)
  simp only [Nat.mul_add, Nat.mul_one] at product
  suffices ∀ m, m = meteredStep L opt fo nodes a s →
      m.work ≤ graphStepWork L ∧ m.lookups ≤ 4 + 3 * L.maxReferredSegments ∧
      m.inserts ≤ 4 + 2 * L.maxReferredSegments ∧ m.cells ≤ 5 * L.maxReferredSegments ∧
      m.nodes ≤ 1 ∧ (∀ e, m.out = .error e → m.nodes = 0) ∧
      ∀ n b, m.out = .ok (n,b) → m.nodes = 1 ∧ n.val.refs.length = s.header.referred.length ∧
        AuxFits L (nodes.size+1) b by
    obtain ⟨w,l,i,c,n,f,g⟩ := this _ rfl
    rw [meteredStep_eq] at f g
    exact ⟨w,l,i,c,n,f,g⟩
  rintro m rfl
  unfold meteredStep
  cases hc : checkHeader opt fo a s with
  | error e => simp [graphStepWork,Nat.mul_add] <;> omega
  | ok u =>
    cases u
    obtain ⟨_,le,ok⟩ := resolveRefs_bound nodes a.byNumber s s.header.referred
    simp only
    cases hr : (meteredResolve nodes a.byNumber s s.header.referred).1 with
    | error e => simp [graphStepWork,Nat.mul_add] <;> omega
    | ok v =>
      obtain ⟨l,hl⟩ := v
      have len : l.length = s.header.referred.length := ok _ hr
      obtain ⟨cost,look,ins,cells,good⟩ := checks_bound L opt nodes a s l
      rw [len] at cost look ins cells good
      rw [Nat.mul_add, Nat.mul_one] at cost
      simp only
      cases he : (meterChecks L opt nodes a s l).out with
      | error e => simp [graphStepWork,Nat.mul_add] <;> omega
      | ok v =>
        obtain ⟨u,d⟩ := v
        simp only [graphStepWork,Nat.mul_add]
        refine ⟨by omega,by omega,by omega,by omega,by omega,by simp,?_⟩
        intro n b h
        cases h
        obtain ⟨hu,hd,page⟩ := good u d he
        exact ⟨trivial,len,update_bound ha (by omega) (by omega) (step_page_room hc page)⟩

/-- Once the two freshness checks pass, the first excess page gives the
exact page-limit violation at the current segment header. -/
theorem page_limit_error (L : Limits) (a : Aux) (s : Segment) (p : Nat)
    (info : s.header.type = .pageInfo) (openPage : a.ended.contains p = false)
    (fresh : a.pageInfos.contains p = false) (over : L.maxPages < a.pages.size + 1) :
    checkPage L a s (.page p) = .error ⟨.pageLimit,s.headerStart,a.pages.size+1,L.maxPages⟩ := by
  simp only [checkPage, openPage, info, fresh, Bool.not_false, need, beq_self_eq_true,
    ↓reduceIte, bind, Except.bind, show a.pages.size+1 > L.maxPages from over]

/-- Bounds on the actual mapped and filtered type lists at the count check.
Retain the unfiltered list for the type-dependent length tests. -/
theorem graph_types (nodes : Array Node) (h : SegmentHeader) (refs : List Nat) :
    let ts := refs.map (typeAt nodes)
    ts.length = refs.length ∧ (ts.filter (· == .tables)).length ≤ refs.length ∧
      (refs.zipIdx.map (fun (j,k) => (j,h.retainsReferred k))).length = refs.length := by
  simp only [List.length_map, List.length_zipIdx]
  exact ⟨trivial, by simpa using List.length_filter_le (· == .tables) (refs.map (typeAt nodes)),
    trivial⟩

/-- Uniform cardinality bound for pricing a conservative scan of any one
auxiliary table before the next step, allowing its full insertion charge. -/
theorem AuxFits.table_space {L : Limits} {i : Nat} {a : Aux} (h : AuxFits L i a)
    (le : i ≤ L.maxSegments) {k : Nat} (hk : k ≤ 4 + 2 * L.maxReferredSegments) :
    let cap := L.maxSegments * (L.maxReferredSegments + 1) + (4 + 2 * L.maxReferredSegments)
    a.byNumber.size + k ≤ cap ∧ a.pageInfos.size + k ≤ cap ∧ a.ended.size + k ≤ cap ∧
    a.usedInter.size + k ≤ cap ∧ a.dead.size + k ≤ cap := by
  have := Nat.mul_le_mul_right (L.maxReferredSegments+1) le
  obtain ⟨num,infos,ended,used,dead,_,count⟩ := h
  simp only [Nat.mul_add, Nat.mul_one] at this dead ⊢
  omega

end JBIG2.Resources
