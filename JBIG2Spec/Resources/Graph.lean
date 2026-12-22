import JBIG2Spec.Resources.GraphStep
import JBIG2Spec.Resources.Sort

/-!
# Graph validation resources (Plan §4 S3, T.88 7.2–3 and Annex D)

Compose meteredStep in actual validation order, including all errors.
Each recursive call consumes one input descriptor or page index. Charge
the two array-to-list conversions when reached and count logical list
cells, node pushes, hash lookups and insertions. Peak table space uses
the largest incoming table plus all insertions at each step. A separate
price allows a full scan of that many entries per hash operation. It
does not model Std bucket layout, resizing or allocator overhead.
-/

namespace JBIG2.Resources

/-- The parser's header bound also bounds every retained resolved index list. -/
def NodeFits (L : Limits) (n : Node) : Prop :=
  HeaderFits L n.seg.header ∧ n.refs.length = n.seg.header.referred.length

/-- Retained structure after validation. -/
structure GraphFits (L : Limits) (g : Structure) : Prop where
  /-- At most one node per input segment. -/
  nodes : g.nodes.size ≤ L.maxSegments
  /-- At most the checked number of pages. -/
  pages : g.pages.size ≤ L.maxPages
  /-- Every retained node has bounded references. -/
  headers : ∀ n ∈ g.nodes, NodeFits L n

/-- Cumulative retained slots, including the resolved indices, the original
numbers and retention bits. -/
theorem GraphFits.retained {L : Limits} {g : Structure} (fit : GraphFits L g) :
    (g.nodes.toList.map fun n => n.refs.length + n.seg.header.referred.length +
      n.seg.header.retention.length).sum ≤ L.maxSegments * (3 * L.maxReferredSegments + 8) := by
  have aux : ∀ xs : List Node, (∀ n ∈ xs, NodeFits L n) →
      (xs.map fun n => n.refs.length + n.seg.header.referred.length +
        n.seg.header.retention.length).sum ≤ xs.length * (3 * L.maxReferredSegments + 8) := by
    intro xs
    induction xs with
    | nil => simp
    | cons n ns ih =>
      intro all
      obtain ⟨⟨cap,_,bits⟩,eq⟩ := all n (by simp)
      have := ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul ns.length]
      omega
  have h := aux g.nodes.toList (by simpa using fit.headers)
  rw [Array.length_toList] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ fit.nodes)

/-- A metered result and a bound on any table seen along its path. -/
structure GraphRun (α : Type) extends GraphMeter α where
  /-- Largest per-step reservation, including a possibly failing final step. -/
  peak : Nat

/-- Charge the largest preexisting table plus the current insertion allowance. -/
def reserveTable (a : Aux) (k : Nat) : Nat :=
  max (max (a.byNumber.size + k) (a.pageInfos.size + k))
    (max (a.ended.size + k) (max (a.usedInter.size + k) (a.dead.size + k)))

/-- One logical hash table, including insertion headroom during a step. -/
def graphTableSpace (L : Limits) : Nat :=
  L.maxSegments * (L.maxReferredSegments + 1) + (4 + 2 * L.maxReferredSegments)

private theorem table_le {L : Limits} {i : Nat} {a : Aux} {k : Nat}
    (fit : AuxFits L i a) (count : i ≤ L.maxSegments) (le : k ≤ 4 + 2 * L.maxReferredSegments) :
    reserveTable a k ≤ graphTableSpace L := by
  obtain ⟨n,p,e,u,d⟩ := fit.table_space count le
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨n,p⟩, Nat.max_le.mpr ⟨e,Nat.max_le.mpr ⟨u,d⟩⟩⟩

/-- Dependent loop result used by the validator. -/
abbrev GraphState := {a : Array Node // Valid a} × Aux

/-- Traverse the segments up to the first violation. The proof supplied to
valid_push is the one carried by the metered validator step. -/
def meteredGraphLoop (L : Limits) (o : Options) (fo : Bool) :
    List Segment → (nodes : Array Node) → Aux → Valid nodes → GraphRun GraphState
  | [], nodes, a, h => ⟨⟨.ok (⟨nodes,h⟩,a),1,0,0,0,0⟩,reserveTable a 0⟩
  | s::ss, nodes, a, h =>
    let m := meteredStep L o fo nodes a s
    let cap := reserveTable a m.inserts
    match m.out with
    | .error e => ⟨⟨.error e,1+m.work,m.lookups,m.inserts,m.cells,m.nodes⟩,cap⟩
    | .ok (n,b) =>
      let t := meteredGraphLoop L o fo ss (nodes.push n.1) b (valid_push h n.2.2)
      ⟨⟨t.out,1+m.work+t.work,m.lookups+t.lookups,m.inserts+t.inserts,
        m.cells+t.cells,m.nodes+t.nodes⟩,max cap t.peak⟩

/-- Erasing charges gives the original loop, including dependent witnesses. -/
theorem meteredGraphLoop_eq (L : Limits) (o : Options) (fo : Bool) (ss : List Segment)
    (nodes : Array Node) (a : Aux) (h : Valid nodes) :
    (meteredGraphLoop L o fo ss nodes a h).out = JBIG2.loop L o fo ss nodes a h := by
  induction ss generalizing nodes a with
  | nil => rfl
  | cons s ss ih =>
    rw [meteredGraphLoop, JBIG2.loop]
    simp only [meteredStep_eq]
    cases step L o fo nodes a s with
    | error e => rfl
    | ok p => cases p; exact ih ..

/-- Bounds for n input descriptors. All costs include the failing step. -/
structure WalkBound (L : Limits) (n : Nat) (m : GraphRun GraphState) : Prop where
  /-- One dispatch per step plus a terminal dispatch. -/
  work : m.work ≤ n * (1 + graphStepWork L) + 1
  /-- Logical hash queries. -/
  lookups : m.lookups ≤ n * (4 + 3 * L.maxReferredSegments)
  /-- Logical hash insertions. -/
  inserts : m.inserts ≤ n * (4 + 2 * L.maxReferredSegments)
  /-- Temporary and resolved lists. -/
  cells : m.cells ≤ n * (5 * L.maxReferredSegments)
  /-- Total nodes constructed. -/
  nodes : m.nodes ≤ n
  /-- Intermediate table headroom, maximum over all visited steps. -/
  peak : m.peak ≤ graphTableSpace L

/-- Propagate retained sizes on a successful suffix and all charge bounds
on both success and failure. -/
theorem graph_loop_bound (L : Limits) (o : Options) (fo : Bool) (ss : List Segment)
    (nodes : Array Node) (a : Aux) (h : Valid nodes)
    (fit : AuxFits L nodes.size a) (old : ∀ n ∈ nodes, NodeFits L n)
    (cap : nodes.size + ss.length ≤ L.maxSegments)
    (headers : ∀ s ∈ ss, HeaderFits L s.header) :
    let m := meteredGraphLoop L o fo ss nodes a h
    WalkBound L ss.length m ∧ ∀ ns b, m.out = .ok (ns,b) →
      ns.val.size = nodes.size + ss.length ∧ (∀ x ∈ ns.val, NodeFits L x) ∧
      AuxFits L ns.val.size b := by
  induction ss generalizing nodes a with
  | nil =>
    simp only [meteredGraphLoop,List.length_nil,Nat.add_zero]
    constructor
    · constructor <;> simp only [Nat.zero_mul] <;> first | omega | exact table_le fit cap (Nat.zero_le _)
    · intro ns b he
      cases he
      exact ⟨rfl,old,fit⟩
  | cons s ss ih =>
    have hs := headers s (by simp)
    obtain ⟨work,look,ins,cells,node,fail,ok⟩ := step_bound L o fo nodes a s fit hs
    rw [← meteredStep_eq] at fail ok
    rw [List.length_cons] at cap
    have peak := table_le fit (by omega) ins
    simp only [meteredGraphLoop,List.length_cons]
    cases he : (meteredStep L o fo nodes a s).out with
    | error e =>
      refine ⟨?_,by simp⟩
      constructor <;> simp only [Nat.succ_mul] <;> first | omega | exact peak
    | ok p =>
      obtain ⟨n,b⟩ := p
      obtain ⟨_,len,fit'⟩ := ok _ _ he
      have all : ∀ x ∈ nodes.push n.1, NodeFits L x := by
        intro x hx
        rcases Array.mem_push.mp hx with hx | hx
        · exact old _ hx
        · rw [hx,NodeFits,n.2.1]
          exact ⟨hs,len⟩
      obtain ⟨⟨w,l,i,c,n',p⟩,success⟩ := ih _ b (valid_push h n.2.2)
        (by rw [Array.size_push]; exact fit') all (by rw [Array.size_push]; omega)
        (fun x hx => headers _ (List.mem_cons_of_mem _ hx))
      simp only
      constructor
      · constructor <;> simp only [Nat.succ_mul ss.length] <;> omega
      · intro ns b' ho
        obtain ⟨size,good,done⟩ := success _ _ ho
        rw [Array.size_push] at size
        exact ⟨by omega,good,done⟩

/-- Count the page indices visited by checkEnded, stopping on the first
missing end. Each visit takes at most one node read and one hash lookup. -/
def meteredEnded (nodes : Array Node) (ended : Std.HashSet Nat) :
    List Nat → Except Violation Unit × Nat
  | [] => (.ok (),0)
  | i::is =>
    let next := fun _ : Unit =>
      let t := meteredEnded nodes ended is
      (t.1,1+t.2)
    match nodes[i]? with
    | some n =>
      match n.assoc with
      | .page p =>
        if ended.contains p then next ()
        else (.error (viol n.seg .missingEndOfPage p),1)
      | .global => next ()
    | none => next ()

/-- The final page walk handles even a bad index within the same bound. -/
theorem checkEnded_bound (nodes : Array Node) (ended : Std.HashSet Nat) (xs : List Nat) :
    let m := meteredEnded nodes ended xs
    m.1 = checkEnded nodes ended xs ∧ m.2 ≤ xs.length := by
  induction xs with
  | nil => simp [meteredEnded,checkEnded]
  | cons i is ih =>
    obtain ⟨eq,le⟩ := ih
    simp only [meteredEnded,checkEnded,List.length_cons]
    cases nodes[i]? with
    | none => exact ⟨eq,by simp only; omega⟩
    | some n =>
      simp only
      cases n.assoc with
      | global => exact ⟨eq,by simp only; omega⟩
      | page p =>
        simp only
        split
        · exact ⟨eq,by simp only; omega⟩
        · exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩

private def finishChecks (pf : ParsedFile) (nodes : Array Node) (a : Aux) :
    Except Violation Unit := do
  if pf.header.isSome then checkEnded nodes a.ended a.pages.toList
  match pf.header with
  | some { pageCount := some n, .. } =>
    need (n == a.pages.size) { rule := .pageCount, offset := 0, a := n, b := a.pages.size }
  | _ => pure ()
  need (pf.trailing == 0 && pf.globalsTrailing == 0)
    { rule := .trailingBytes, offset := 0, a := pf.trailing, b := pf.globalsTrailing }

/-- The last two constant checks are reserved together. Only files walk
the page array. Embedded input requires no page-list conversion. -/
def meteredGraphFinish (pf : ParsedFile) (nodes : Array Node) (a : Aux) : GraphMeter Unit :=
  let last := fun _ : Unit => do
    match pf.header with
    | some { pageCount := some n, .. } =>
      need (n == a.pages.size) { rule := .pageCount, offset := 0, a := n, b := a.pages.size }
    | _ => pure ()
    need (pf.trailing == 0 && pf.globalsTrailing == 0)
      { rule := .trailingBytes, offset := 0, a := pf.trailing, b := pf.globalsTrailing }
  if pf.header.isSome then
    let xs := orderList a.pages
    let m := meteredEnded nodes a.ended xs.2
    match m.1 with
    | .error e => ⟨.error e,1+xs.1+m.2,m.2,0,xs.1,0⟩
    | .ok () => ⟨last (),3+xs.1+m.2,m.2,0,xs.1,0⟩
  else ⟨last (),3,0,0,0,0⟩

private theorem finish_bound (pf : ParsedFile) (nodes : Array Node) (a : Aux) :
    let t := meteredGraphFinish pf nodes a
    t.out = finishChecks pf nodes a ∧ t.work ≤ 3 + 2*a.pages.size ∧
    t.lookups ≤ a.pages.size ∧ t.cells ≤ a.pages.size := by
  obtain ⟨eq,le⟩ := checkEnded_bound nodes a.ended a.pages.toList
  rw [Array.length_toList] at le
  simp only [meteredGraphFinish,orderList_eq,finishChecks,eq]
  split
  · cases checkEnded nodes a.ended a.pages.toList with
    | error e => exact ⟨rfl, by simp only; omega, le, Nat.le_refl _⟩
    | ok u =>
      cases u
      exact ⟨rfl,by simp only; omega,le,Nat.le_refl _⟩
  · exact ⟨rfl,Nat.le_add_right ..,Nat.zero_le _,Nat.zero_le _⟩

/-- The full graph validator, with logical costs. The caller chooses the
segment order. The public wrapper maps a violation to its original error. -/
def meteredValidate (L : Limits) (pf : ParsedFile) (o : Options) : GraphRun Structure :=
  let xs := orderList pf.segments
  let m := meteredGraphLoop L o pf.header.isSome xs.2 #[] {} valid_empty
  match m.out with
  | .error e =>
    ⟨⟨.error e,1+xs.1+m.work,m.lookups,m.inserts,xs.1+m.cells,m.nodes⟩,m.peak⟩
  | .ok (⟨nodes,h⟩,a) =>
    let f := meteredGraphFinish pf nodes a
    let out := f.out.map fun _ => {header := pf.header,nodes,pages := a.pages,valid := h : Structure}
    ⟨⟨out,1+xs.1+m.work+f.work,m.lookups+f.lookups,m.inserts,xs.1+m.cells+f.cells,m.nodes⟩,m.peak⟩

/-- Exact first violation or validated graph. -/
theorem meteredValidate_eq (L : Limits) (pf : ParsedFile) (o : Options) :
    (meteredValidate L pf o).out = validateV L pf o := by
  simp only [meteredValidate,orderList_eq,meteredGraphLoop_eq,validateV]
  cases JBIG2.loop L o pf.header.isSome pf.segments.toList #[] {} valid_empty with
  | error e => rfl
  | ok p =>
    obtain ⟨⟨nodes,h⟩,a⟩ := p
    simp only [(finish_bound ..).1]
    change ((finishChecks pf nodes a).map _) =
      (match finishChecks pf nodes a with
       | .error e => Except.error e
       | .ok () => .ok {header := pf.header,nodes,pages := a.pages,valid := h : Structure})
    cases finishChecks pf nodes a with
    | error e => rfl
    | ok x => cases x; rfl

/-- Map the exact violation as validate does, including page-limit errors. -/
theorem validate_metered (L : Limits) (pf : ParsedFile) (o : Options) :
    (meteredValidate L pf o).out.mapError Violation.toError = validate L pf o := by
  rw [meteredValidate_eq,validate]
  cases validateV L pf o <;> rfl

/-- Validation work excluding the price of the hash calls themselves. -/
def graphWork (L : Limits) : Nat :=
  5 + L.maxSegments + L.maxSegments * (1 + graphStepWork L) + 2 * L.maxPages

/-- Header, reference, and final page lookups. -/
def graphLookups (L : Limits) : Nat :=
  L.maxSegments * (4 + 3 * L.maxReferredSegments) + L.maxPages

/-- Auxiliary insertions over the entire walk. -/
def graphInserts (L : Limits) : Nat := L.maxSegments * (4 + 2 * L.maxReferredSegments)

/-- Temporary and retained list cells including the array conversions. -/
def graphCells (L : Limits) : Nat :=
  L.maxSegments + L.maxSegments * (5 * L.maxReferredSegments) + L.maxPages

/-- All charges are bounded even if there is no returned structure. -/
structure GraphCosts (L : Limits) (m : GraphRun Structure) : Prop where
  /-- Validation, excluding the additional hash cost. -/
  work : m.work ≤ graphWork L
  /-- Membership and retrieval calls. -/
  lookups : m.lookups ≤ graphLookups L
  /-- Table updates. -/
  inserts : m.inserts ≤ graphInserts L
  /-- List allocations. -/
  cells : m.cells ≤ graphCells L
  /-- Nodes pushed, including those before a failure. -/
  nodes : m.nodes ≤ L.maxSegments
  /-- Logical entries in any auxiliary table, including during a failing step. -/
  peak : m.peak ≤ graphTableSpace L

/-- Price each call as a full scan plus one dispatch. -/
def GraphRun.scanWork (m : GraphRun Structure) : Nat :=
  m.work + (m.lookups + m.inserts) * (m.peak + 1)

/-- Validation budget with the full-scan price. -/
def graphScanWork (L : Limits) : Nat :=
  graphWork L + (graphLookups L + graphInserts L) * (graphTableSpace L + 1)

/-- The full-scan model is independent of key distribution. -/
theorem GraphCosts.scan {L : Limits} {m : GraphRun Structure} (c : GraphCosts L m) :
    m.scanWork ≤ graphScanWork L :=
  Nat.add_le_add c.work (Nat.mul_le_mul (Nat.add_le_add c.lookups c.inserts)
    (Nat.succ_le_succ c.peak))

/-- Exact outcome, all-path validation charges and the retained graph invariant. -/
structure GraphBound (L : Limits) (pf : ParsedFile) (o : Options) : Prop where
  /-- Exact error or output after mapping violations. -/
  eq : (meteredValidate L pf o).out.mapError Violation.toError = validate L pf o
  /-- Includes successful prefixes followed by a violation. -/
  costs : GraphCosts L (meteredValidate L pf o)
  /-- Cardinalities and retained lists for the next stage. -/
  success : ∀ g, validate L pf o = .ok g → GraphFits L g

/-- Validation in the supplied order. The only premise is the parser's
cardinality and header invariant. Neither validity nor uniqueness is assumed. -/
theorem validate_bound (L : Limits) (pf : ParsedFile) (o : Options)
    (fit : SegmentsFit L pf.segments) : GraphBound L pf o := by
  obtain ⟨cap,headers⟩ := fit
  obtain ⟨⟨w,l,i,c,n,p⟩,ok⟩ := graph_loop_bound L o pf.header.isSome pf.segments.toList
    #[] {} valid_empty (aux_empty L) (by simp) (by simpa using cap) (by simpa using headers)
  simp only [Array.length_toList, Array.size_empty, Nat.zero_add] at w l i c n ok
  have work := Nat.mul_le_mul_right (1 + graphStepWork L) cap
  have look := Nat.mul_le_mul_right (4 + 3 * L.maxReferredSegments) cap
  have ins := Nat.mul_le_mul_right (4 + 2 * L.maxReferredSegments) cap
  have cells := Nat.mul_le_mul_right (5 * L.maxReferredSegments) cap
  refine ⟨validate_metered .., ?_, ?_⟩
  · simp only [meteredValidate,orderList_eq]
    cases he : (meteredGraphLoop L o pf.header.isSome pf.segments.toList #[] {} valid_empty).out with
    | error e =>
      constructor <;> simp only [graphWork,graphLookups,graphInserts,graphCells] <;> omega
    | ok pair =>
      obtain ⟨⟨ns,h⟩,a⟩ := pair
      have pages := (ok _ _ he).2.2.pages
      obtain ⟨_,fw,fl,fc⟩ := finish_bound pf ns a
      simp only
      constructor <;> simp only [graphWork,graphLookups,graphInserts,graphCells] <;> omega
  · intro g hg
    rw [validate_ok_iff, ← meteredValidate_eq] at hg
    simp only [meteredValidate,orderList_eq] at hg
    split at hg
    · contradiction
    rename_i ns h a he
    obtain ⟨sz,all,aux⟩ := ok _ _ he
    simp only at sz all aux
    cases hf : (meteredGraphFinish pf ns a).out with
    | error e => rw [hf] at hg; contradiction
    | ok u =>
      rw [hf] at hg
      cases hg
      exact ⟨Nat.le_trans (Nat.le_of_eq sz) cap,aux.pages,all⟩

/-! ## Public pipeline prefixes -/

/-- Charges through validation, before page selection. -/
structure GraphPrefixMeter where
  /-- Parsed and validated structure or the earliest error. -/
  out : Except Error Structure
  /-- Parsing, ordering and validation with full-scan pricing. -/
  work : Nat
  /-- Cumulative logical list slots. -/
  cells : Nat
  /-- Parser, ordering, node and page-index array slots, and hash insertion requests. -/
  slots : Nat

/-- Meter a parse result with embedded ordering only in the embedded pipeline. -/
def meteredGraphPrefix (L : Limits) (o : Options) (embedded : Bool)
    (m : ParseMeter ParsedFile) : GraphPrefixMeter :=
  match m.out with
  | .error e => ⟨.error e,m.steps,m.cells,m.pushes⟩
  | .ok pf =>
    let t := if embedded then meteredOrder pf else ⟨pf,0,0,0,0⟩
    let v := meteredValidate L t.out o
    ⟨v.out.mapError Violation.toError,m.steps + t.work + v.scanWork,m.cells + t.lists + v.cells,
      m.pushes + t.slots + 2*v.nodes + v.inserts⟩

/-- Bounds through the first two stages of either public decoder. -/
structure GraphPrefixBound (L : Limits) (inp : Input) (bytes : Nat) (m : GraphPrefixMeter)
    (result : Except Error Structure) : Prop where
  /-- Exact agreement including all parse or graph failures. -/
  eq : m.out = result
  /-- Uniform charge even if ordering or validation was never entered. -/
  work : m.work ≤ parseWork L bytes + orderWork L.maxSegments + graphScanWork L
  /-- Temporary and retained lists. -/
  cells : m.cells ≤ parseCells L + orderCells L.maxSegments + graphCells L
  /-- Each accepted node permits at most one page-index push. -/
  slots : m.slots ≤ 5 * L.maxSegments + graphInserts L
  /-- The next stage receives bounded graph storage and valid source slices. -/
  success : ∀ g, result = .ok g → GraphFits L g ∧ ∀ n ∈ g.nodes, n.seg.Fits inp

private theorem prefix_bound {L : Limits} {inp : Input} {bytes : Nat} {m : ParseMeter ParsedFile}
    {p : Except Error ParsedFile} (o : Options) (emb : Bool) (parsed : ParseBound L bytes m p)
    (ranges : ∀ pf, p = .ok pf → ∀ s ∈ (if emb then pf.orderEmbedded else pf).segments,
      s.Fits inp) :
    GraphPrefixBound L inp bytes (meteredGraphPrefix L o emb m)
      (p >>= fun pf => validate L (if emb then pf.orderEmbedded else pf) o) := by
  obtain ⟨eq,work,cells,slots,ok⟩ := parsed
  simp only [meteredGraphPrefix,eq,bind,Except.bind]
  cases hp : p with
  | error e =>
    constructor <;> simp only <;> first | omega | simp
  | ok pf =>
    have fit := ok pf hp
    let q := if emb then pf.orderEmbedded else pf
    let t := if emb then meteredOrder pf else (⟨pf,0,0,0,0⟩ : OrderMeter)
    have order : t.out = q ∧ t.work ≤ orderWork L.maxSegments ∧ t.lists ≤ orderCells L.maxSegments ∧
        t.slots ≤ L.maxSegments ∧ SegmentsFit L q.segments := by
      simp only [q,t]
      split
      · obtain ⟨e,_,w,c,s,_⟩ := meteredOrder_eq pf
        have le := fit.1
        have vol := sortVolume_mono le
        refine ⟨e,?_,?_,Nat.le_trans s le,(SegmentsFit.order (pf := pf) fit).1⟩
        · unfold orderWork at w ⊢; omega
        · unfold orderCells at c ⊢; omega
      · exact ⟨rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,fit⟩
    obtain ⟨te,tw,tc,ts,tf⟩ := order
    obtain ⟨e,cost,good⟩ := validate_bound L q o tf
    have nodes := cost.nodes
    have inserts := cost.inserts
    have scans := cost.scan
    have lists := cost.cells
    simp only
    change GraphPrefixBound L inp bytes
      ⟨(meteredValidate L t.out o).out.mapError Violation.toError,
      m.steps + t.work + (meteredValidate L t.out o).scanWork,
      m.cells + t.lists + (meteredValidate L t.out o).cells,
      m.pushes + t.slots + 2*(meteredValidate L t.out o).nodes + (meteredValidate L t.out o).inserts⟩
      (validate L q o)
    rw [te]
    refine ⟨e,by simp only; omega,by simp only; omega,by simp only; omega,?_⟩
    intro g hg
    refine ⟨good _ hg,?_⟩
    intro n hn
    apply ranges pf hp n.seg
    have mem : n.seg ∈ g.nodes.toList.map Node.seg := List.mem_map_of_mem (by simpa using hn)
    rw [validate_segs hg] at mem
    simpa [q] using mem

/-- Unconditional standalone front end of decodeFile, preserving both file organisations. -/
theorem parseFile_graph (L : Limits) (data : ByteArray) (o : Options) :
    GraphPrefixBound L {main := data} data.size (meteredGraphPrefix L o false (meteredFile L data))
      (parseFile L data >>= fun pf => validate L pf o) :=
  prefix_bound o false (parseFile_bound L data) (fun _ h => parseFile_fits h)

/-- Unconditional embedded front end of decodeEmbedded, including ordering
across both buffers and duplicate numbers. -/
theorem parseEmbedded_graph (L : Limits) (inp : Input) (o : Options) :
    GraphPrefixBound L inp (inp.globals.size + inp.main.size)
      (meteredGraphPrefix L o true (meteredEmbedded L inp))
      (parseEmbedded L inp >>= fun pf => validate L pf.orderEmbedded o) :=
  prefix_bound o true (parseEmbedded_bound L inp) (fun _ h => (order_bound h).ranges)

end JBIG2.Resources
