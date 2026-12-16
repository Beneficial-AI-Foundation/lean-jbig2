import JBIG2Spec.Resources.Read

/-!
# Parser loop resources (Plan §4 S3, T.88 7.2 and Annex D)

Charge each loop dispatch (including its constant-time guards), the measured
header and payload steps, one fixed block for the file header and one step
per header converted from the temporary random-access array to a list.
Count cumulative list-cell requests and array pushes separately, including
those preceding any error. These are logical slots, excluding allocator
overhead, copying due to sharing and capacity growth. The two embedded inputs
share the segment limit. Payload scans share one allowance per input byte.
-/

namespace JBIG2.Resources

/-- The actual outcome plus three counters retained even on failure. -/
structure ParseMeter (α : Type) where
  /-- Parser result. -/
  out : Except Error α
  /-- Work in dispatches and primitive steps. -/
  steps : Nat
  /-- Cumulative list-cell requests, including temporary lists. -/
  cells : Nat
  /-- Cumulative array pushes, including the temporary header array. -/
  pushes : Nat

private def charge {α : Type} (steps cells pushes : Nat) (t : ParseMeter α) : ParseMeter α :=
  ⟨t.out, steps + t.steps, cells + t.cells, pushes + t.pushes⟩

/-- Work per admitted segment beyond the input scan, including loop dispatch. -/
def parseUnit (L : Limits) : Nat := segmentSteps L + 1

/-- Work remaining for the count-checked loop after `n` initial entries. -/
def loopWork (L : Limits) (n : Nat) (r : Reader) : Nat :=
  r.remaining + (L.maxSegments - n) * parseUnit L + 1

/-- Count-checked loop bounds for either sequential segments or random-access
headers. A push consumes a segment slot even on a later error. -/
structure LoopBound {α : Type} (L : Limits) (ok : α → Prop) (r : Reader) (acc : Array α)
    (m : ParseMeter (Array α × Reader)) : Prop where
  /-- Work includes the last dispatch even on exhaustion. -/
  work : m.steps ≤ loopWork L acc.size r
  /-- Header lists, including the last attempted header. -/
  lists : m.cells ≤ (L.maxSegments - acc.size) * headerCells L
  /-- Bound applies to every intermediate array as pushes are cumulative. -/
  slots : acc.size + m.pushes ≤ L.maxSegments
  /-- On success the output accounts for every push and satisfies the invariant. -/
  success : ∀ a z, m.out = .ok (a,z) →
    a.size = acc.size + m.pushes ∧ (∀ x ∈ a, ok x) ∧
    m.steps + z.remaining + (L.maxSegments - a.size) * parseUnit L ≤ loopWork L acc.size r ∧
    m.cells + (L.maxSegments - a.size) * headerCells L ≤ (L.maxSegments - acc.size) * headerCells L

private def loop {α : Type} (L : Limits) (read : Reader → HeaderMeter (α × Reader))
    (eof : α → Bool) : Nat → Reader → Array α → ParseMeter (Array α × Reader)
  | 0, r, _ => ⟨.error (Error.malformed .file r.pos), 1, 0, 0⟩
  | fuel+1, r, acc =>
    if r.atEnd then ⟨.ok (acc, r), 1, 0, 0⟩ else
    match L.check .segments (acc.size + 1) .file r.pos with
    | .error e => ⟨.error e, 1, 0, 0⟩
    | .ok () =>
      let m := read r
      match m.out with
      | .error e => ⟨.error e, 1 + m.steps, m.cells, 0⟩
      | .ok (x,z) =>
        let tail := if eof x then ⟨.ok (acc.push x,z), 0, 0, 0⟩
          else loop L read eof fuel z (acc.push x)
        charge (1 + m.steps) m.cells 1 tail

private theorem stopped {α : Type} {L : Limits} {ok : α → Prop} {r : Reader} {a : Array α}
    (cap : a.size ≤ L.maxSegments) (all : ∀ x ∈ a, ok x) (k : Nat) (le : k ≤ 1) :
    LoopBound L ok r a ⟨.ok (a,r), k, 0, 0⟩ := by
  refine ⟨by simp only [loopWork]; omega, Nat.zero_le _, cap, ?_⟩
  intro b t h
  cases h
  exact ⟨rfl, all, by simp only [loopWork]; omega, by simp⟩

private theorem rejected {α : Type} {L : Limits} {ok : α → Prop} {r : Reader} {a : Array α}
    (cap : a.size ≤ L.maxSegments) (e : Error) :
    LoopBound L ok r a ⟨.error e, 1, 0, 0⟩ :=
  ⟨by simp only [loopWork]; omega, Nat.zero_le _, cap, by simp⟩

private theorem push_all {α : Type} {ok : α → Prop} {a : Array α} {x : α}
    (all : ∀ y ∈ a, ok y) (hx : ok x) : ∀ y ∈ a.push x, ok y := by
  intro y hy
  rcases Array.mem_push.mp hy with h | h
  · exact all y h
  · exact h.symm ▸ hx

private theorem loop_bound {α : Type} (L : Limits) (ok : α → Prop)
    (read : Reader → HeaderMeter (α × Reader)) (eof : α → Bool)
    (bound : ∀ r, (read r).steps ≤ r.remaining + segmentSteps L ∧
      (read r).cells ≤ headerCells L ∧ ∀ x z, (read r).out = .ok (x,z) →
        ok x ∧ (read r).steps + z.remaining ≤ r.remaining + segmentSteps L)
    (fuel : Nat) (r : Reader) (a : Array α) (cap : a.size ≤ L.maxSegments) (all : ∀ x ∈ a, ok x) :
    LoopBound L ok r a (loop L read eof fuel r a) := by
  induction fuel generalizing r a with
  | zero => rw [loop]; exact rejected cap _
  | succ fuel ih =>
    rw [loop]
    split
    · exact stopped cap all 1 (by decide)
    cases hg : L.check .segments (a.size+1) .file r.pos with
    | error e => exact rejected cap _
    | ok u =>
      cases u
      have room : a.size + 1 ≤ L.maxSegments := (L.check_ok_iff ..).mp hg
      have sub : L.maxSegments - a.size = (L.maxSegments - (a.size+1)) + 1 := by omega
      obtain ⟨cost, cells, good⟩ := bound r
      simp only
      cases he : (read r).out with
      | error e =>
        refine ⟨?_, ?_, cap, by simp⟩
        · simp only [loopWork, sub, Nat.succ_mul, parseUnit]
          omega
        · simp only [sub, Nat.succ_mul]
          omega
      | ok p =>
        obtain ⟨x,z⟩ := p
        obtain ⟨hx, pay⟩ := good x z he
        have size : (a.push x).size ≤ L.maxSegments := by simpa using room
        have tail : LoopBound L ok z (a.push x)
            (if eof x then ⟨.ok (a.push x,z), 0, 0, 0⟩
             else loop L read eof fuel z (a.push x)) := by
          split
          · exact stopped size (push_all all hx) 0 (by decide)
          · exact ih _ _ size (push_all all hx)
        obtain ⟨work, lists, slots, success⟩ := tail
        simp only [Array.size_push, loopWork, parseUnit] at work lists slots success
        simp only [charge]
        constructor
        · simp only [loopWork, sub, Nat.succ_mul, parseUnit]; omega
        · simp only [sub, Nat.succ_mul]; omega
        · simp only; omega
        intro b t hb
        obtain ⟨sz, inv, credit, creditCells⟩ := success _ _ hb
        simp only [loopWork, sub, Nat.succ_mul, parseUnit]
        exact ⟨by omega, inv, by omega, by omega⟩

/-- Meter the actual sequential or embedded loop from an arbitrary accumulator. -/
def meteredSeq (L : Limits) (src : Source) :=
  loop L (meteredSegment L src) (fun s => decide (s.header.type = .endOfFile))

/-- Sequential loop result, including exhausted fuel and the first count error. -/
theorem meteredSeq_eq (L : Limits) (src : Source) (fuel : Nat) (r : Reader) (a : Array Segment) :
    (meteredSeq L src fuel r a).out = seqLoop L src fuel r a := by
  unfold meteredSeq
  induction fuel generalizing r a with
  | zero => rfl
  | succ fuel ih =>
    rw [loop, seqLoop]
    split
    · rfl
    cases L.check .segments (a.size+1) .file r.pos with
    | error e => rfl
    | ok u =>
      cases u
      simp only [meteredSegment_eq]
      cases readSegment L src r with
      | error e => rfl
      | ok p =>
        obtain ⟨s,z⟩ := p
        simp only [charge, decide_eq_true_eq]
        split
        · rfl
        · exact ih _ _

/-- Accumulated globals consume slots before the main stream begins. -/
theorem seqLoop_bound (L : Limits) (src : Source) (fuel : Nat) (r : Reader) (a : Array Segment)
    (cap : a.size ≤ L.maxSegments) (all : ∀ s ∈ a, HeaderFits L s.header) :
    LoopBound L (fun s => HeaderFits L s.header) r a (meteredSeq L src fuel r a) := by
  apply loop_bound _ _ _ _ _ _ _ _ cap all
  intro t
  obtain ⟨steps,cells,_,ok⟩ := readSegment_bound L src t
  refine ⟨steps, cells, ?_⟩
  rw [meteredSegment_eq]
  intro s z h
  exact ⟨(ok s z h).1.header, (ok s z h).2⟩

private def positioned (L : Limits) (r : Reader) : HeaderMeter ((Nat × SegmentHeader) × Reader) :=
  let m := meteredHeader L r
  ⟨m.out.map (fun (hd,z) => ((r.pos,hd),z)), m.steps, m.cells⟩

/-- Random-access first pass. Each entry holds a header and its starting offset. -/
def meteredHeaders (L : Limits) :=
  loop L (positioned L) (fun p => decide (p.2.type = .endOfFile))

/-- Exact first-pass outcome. -/
theorem meteredHeaders_eq (L : Limits) (fuel : Nat) (r : Reader) (a : Array (Nat × SegmentHeader)) :
    (meteredHeaders L fuel r a).out = headerLoop L fuel r a := by
  unfold meteredHeaders
  induction fuel generalizing r a with
  | zero => rfl
  | succ fuel ih =>
    rw [loop, headerLoop]
    split
    · rfl
    cases L.check .segments (a.size+1) .file r.pos with
    | error e => rfl
    | ok u =>
      cases u
      have eq : (positioned L r).out = (parseHeader L r).map
          (fun (hd,z) => ((r.pos,hd),z)) := by simp only [positioned, meteredHeader_eq]
      simp only [eq]
      cases parseHeader L r with
      | error e => rfl
      | ok p =>
        obtain ⟨s,z⟩ := p
        simp only [Except.map, charge, decide_eq_true_eq]
        split
        · rfl
        · exact ih _ _

/-- The header array and its lists stay within budget, including on failure. -/
theorem headerLoop_bound (L : Limits) (fuel : Nat) (r : Reader) (a : Array (Nat × SegmentHeader))
    (cap : a.size ≤ L.maxSegments) (all : ∀ x ∈ a, HeaderFits L x.2) :
    LoopBound L (fun x => HeaderFits L x.2) r a (meteredHeaders L fuel r a) := by
  apply loop_bound _ _ _ _ _ _ _ _ cap all
  intro t
  obtain ⟨steps,cells,ok⟩ := parseHeader_bound L t
  simp only [positioned, meteredHeader_eq, segmentSteps]
  refine ⟨by omega, cells, ?_⟩
  intro x z h
  cases he : parseHeader L t with
  | error e => rw [he] at h; contradiction
  | ok p =>
    obtain ⟨hd,s⟩ := p
    rw [he] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨a,b,_⟩ := (parseHeader_spec he).1
    exact ⟨ok _ _ he, by unfold Reader.remaining; omega⟩

/-- Random-access second pass. Header conversion is charged by the caller. -/
def meteredPayloads (src : Source) : List (Nat × SegmentHeader) → Reader → Array Segment →
    ParseMeter (Array Segment × Reader)
  | [], r, a => ⟨.ok (a,r), 1, 0, 0⟩
  | (start,hd) :: rest, r, a =>
    let d := meteredData hd r
    match d.out with
    | .error e => ⟨.error e, 1 + d.steps, d.cells, 0⟩
    | .ok (n,z) =>
      let s : Segment := ⟨hd,src,start,r.pos,n⟩
      charge (1 + d.steps) d.cells 1 (meteredPayloads src rest z (a.push s))

/-- The payload pass preserves data offsets and errors exactly. -/
theorem meteredPayloads_eq (src : Source) (hs : List (Nat × SegmentHeader)) (r : Reader)
    (a : Array Segment) : (meteredPayloads src hs r a).out = dataLoop src hs r a := by
  induction hs generalizing r a with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨start,hd⟩ := p
    rw [meteredPayloads, dataLoop]
    simp only [meteredData_eq]
    cases readData hd r with
    | error e => rfl
    | ok p => cases p; exact ih _ _

/-- A payload pass adds at most one slot per header, reuses the lists, and
pays for all unknown-length searches from one input allowance. -/
theorem dataLoop_bound (L : Limits) (src : Source) (hs : List (Nat × SegmentHeader)) (r : Reader)
    (a : Array Segment) (headers : ∀ x ∈ hs, HeaderFits L x.2)
    (all : ∀ s ∈ a, HeaderFits L s.header) :
    let m := meteredPayloads src hs r a
    m.steps ≤ r.remaining + 3 * hs.length + 1 ∧ m.cells = 0 ∧ m.pushes ≤ hs.length ∧
    ∀ b t, m.out = .ok (b,t) → b.size = a.size + hs.length ∧
      (∀ s ∈ b, HeaderFits L s.header) ∧ m.steps + t.remaining ≤ r.remaining + 3 * hs.length + 1 := by
  induction hs generalizing r a with
  | nil => simp [meteredPayloads]; exact ⟨all, by omega⟩
  | cons p rest ih =>
    obtain ⟨start,hd⟩ := p
    obtain ⟨cost, cells, _, ok⟩ := readData_bound hd r
    simp only [meteredPayloads, meteredData_eq, cells, List.length_cons]
    cases he : readData hd r with
    | error e => simp; omega
    | ok p =>
      obtain ⟨n,z⟩ := p
      have pay := (ok n z he).2.2
      let s : Segment := ⟨hd,src,start,r.pos,n⟩
      have h : HeaderFits L s.header := headers (start,hd) (by simp)
      obtain ⟨work,zero,slots,success⟩ := ih z (a.push s)
        (fun x hx => headers x (List.mem_cons_of_mem _ hx)) (push_all all h)
      simp only [charge, s, Array.size_push] at work zero slots success ⊢
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro b t hb
      obtain ⟨sz, fit, paid⟩ := success _ _ hb
      exact ⟨by omega, fit, by omega⟩

/-- Meter both file organisations from the empty accumulator used in parseFile.
Random access pays for conversion of the intermediate array even if a payload fails. -/
def meteredOrganised (L : Limits) (org : Organisation) (r : Reader) :
    ParseMeter (Array Segment × Reader) :=
  match org with
  | .sequential => meteredSeq L .main (r.remaining + 1) r #[]
  | .randomAccess =>
    let h := meteredHeaders L (r.remaining + 1) r #[]
    match h.out with
    | .error e => ⟨.error e, h.steps, h.cells, h.pushes⟩
    | .ok (hs,z) =>
      charge (h.steps + hs.size) (h.cells + hs.size) h.pushes
        (meteredPayloads .main hs.toList z #[])

/-- Exact organisation dispatch on the accumulator used for file parsing. -/
theorem meteredOrganised_eq (L : Limits) (org : Organisation) (r : Reader) :
    (meteredOrganised L org r).out = readOrganised L org r #[] := by
  cases org with
  | sequential => exact meteredSeq_eq ..
  | randomAccess =>
    simp only [meteredOrganised, readOrganised, meteredHeaders_eq]
    cases headerLoop L (r.remaining+1) r #[] with
    | error e => rfl
    | ok p => cases p; exact meteredPayloads_eq ..

/-- Uniform parser work for either file organisation or both embedded inputs. -/
def parseWork (L : Limits) (bytes : Nat) : Nat :=
  bytes + L.maxSegments * parseUnit L + 4 * L.maxSegments + 3

/-- All header lists and the temporary random-access list. -/
def parseCells (L : Limits) : Nat := L.maxSegments * headerCells L + L.maxSegments

/-- Output segment and retained-header limits. -/
def SegmentsFit (L : Limits) (a : Array Segment) : Prop :=
  a.size ≤ L.maxSegments ∧ ∀ s ∈ a, HeaderFits L s.header

/-- Sequential or two-pass work, excluding the fixed file header. -/
theorem organised_bound (L : Limits) (org : Organisation) (r : Reader) :
    let m := meteredOrganised L org r
    1 + m.steps ≤ parseWork L r.remaining ∧ m.cells ≤ parseCells L ∧
      m.pushes ≤ 2 * L.maxSegments ∧ ∀ a t, m.out = .ok (a,t) → SegmentsFit L a := by
  unfold parseWork parseCells
  cases org with
  | sequential =>
    obtain ⟨work,cells,slots,ok⟩ := seqLoop_bound L .main (r.remaining+1) r #[]
      (Nat.zero_le _) (by simp)
    simp only [meteredOrganised, loopWork, Array.size_empty, Nat.sub_zero, Nat.zero_add]
      at work cells slots ok ⊢
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro a t h
    obtain ⟨size,good,_⟩ := ok a t h
    exact ⟨by omega, good⟩
  | randomAccess =>
    obtain ⟨work,cells,slots,ok⟩ := headerLoop_bound L (r.remaining+1) r #[]
      (Nat.zero_le _) (by simp)
    simp only [meteredOrganised, loopWork, Array.size_empty, Nat.sub_zero, Nat.zero_add]
      at work cells slots ok ⊢
    cases he : (meteredHeaders L (r.remaining+1) r #[]).out with
    | error e =>
      simp only
      exact ⟨by omega, by omega, by omega, by simp⟩
    | ok p =>
      obtain ⟨hs,z⟩ := p
      obtain ⟨sz,inv,pay,_⟩ := ok hs z he
      obtain ⟨cost,zero,pushes,success⟩ := dataLoop_bound L .main hs.toList z #[]
        (by simpa using inv) (by simp)
      simp only [charge, Array.length_toList, Array.size_empty, Nat.zero_add] at cost pushes success ⊢
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro a t h
      obtain ⟨size,good,_⟩ := success a t h
      exact ⟨by omega, good⟩

/-- Uniform bound for both public parsers. Every error still has all three
bounds. Every returned segment also has the checked list lengths. -/
structure ParseBound (L : Limits) (bytes : Nat) (m : ParseMeter ParsedFile)
    (result : Except Error ParsedFile) : Prop where
  /-- Exact outcome, including diagnostics. -/
  eq : m.out = result
  /-- Dispatch and primitive work. -/
  work : m.steps ≤ parseWork L bytes
  /-- All temporary and retained list cells. -/
  lists : m.cells ≤ parseCells L
  /-- Total logical slots in intermediate and final arrays. -/
  slots : m.pushes ≤ 2 * L.maxSegments
  /-- Final array size and every retained header. -/
  success : ∀ pf, result = .ok pf → SegmentsFit L pf.segments

/-- Meter parseFile, including the fixed-size file header before its organisation is known. -/
def meteredFile (L : Limits) (data : ByteArray) : ParseMeter ParsedFile :=
  match parseFileHeader L (Reader.ofByteArray data .file) with
  | .error e => ⟨.error e, 1, 0, 0⟩
  | .ok (fh,r) =>
    let m := meteredOrganised L fh.organisation r
    let out := m.out.map fun (a,z) =>
      { header := some fh, segments := a, trailing := z.remaining : ParsedFile }
    ⟨out, 1 + m.steps, m.cells, m.pushes⟩

/-- Full parser resources for sequential and random-access files, including
a failed header, oversized page or segment count, and a failed second pass. -/
theorem parseFile_bound (L : Limits) (data : ByteArray) :
    ParseBound L data.size (meteredFile L data) (parseFile L data) := by
  unfold meteredFile parseFile
  cases he : parseFileHeader L (Reader.ofByteArray data .file) with
  | error e => exact ⟨rfl, by simp only [parseWork]; omega, Nat.zero_le _, Nat.zero_le _, by simp⟩
  | ok p =>
    obtain ⟨fh,r⟩ := p
    have endEq := (parseFileHeader_spec he).1.2.1
    change r.stop = data.size at endEq
    have rem : r.remaining ≤ data.size := by unfold Reader.remaining; omega
    obtain ⟨work,lists,slots,success⟩ := organised_bound L fh.organisation r
    simp only
    rw [← meteredOrganised_eq]
    refine ⟨?_, ?_, lists, slots, ?_⟩
    · cases (meteredOrganised L fh.organisation r).out with
      | error e => rfl
      | ok p => cases p; rfl
    · simp only [parseWork] at work ⊢
      omega
    · intro pf h
      split at h
      · contradiction
      rename_i hm
      cases h
      exact success _ _ hm

/-- Meter both embedded buffers in parser order. A globals failure returns
immediately, and a main-stream failure retains all prior work and allocations. -/
def meteredEmbedded (L : Limits) (inp : Input) : ParseMeter ParsedFile :=
  let rg := Reader.ofByteArray inp.globals .file
  let g := meteredSeq L .globals (rg.remaining+1) rg #[]
  match g.out with
  | .error e => ⟨.error e, g.steps, g.cells, g.pushes⟩
  | .ok (gs,z) =>
    let rm := Reader.ofByteArray inp.main .file
    let m := meteredSeq L .main (rm.remaining+1) rm gs
    let out := m.out.map fun (a,t) =>
      { header := none, segments := a, trailing := t.remaining,
        globalsTrailing := z.remaining : ParsedFile }
    ⟨out, g.steps + m.steps, g.cells + m.cells, g.pushes + m.pushes⟩

/-- Both buffers in the embedded parser share one segment allowance. -/
theorem parseEmbedded_bound (L : Limits) (inp : Input) :
    ParseBound L (inp.globals.size + inp.main.size) (meteredEmbedded L inp) (parseEmbedded L inp) := by
  let rg := Reader.ofByteArray inp.globals .file
  let rm := Reader.ofByteArray inp.main .file
  let g := meteredSeq L .globals (rg.remaining+1) rg #[]
  have ge : g.out = seqLoop L .globals (rg.remaining+1) rg #[] := meteredSeq_eq ..
  obtain ⟨gw,gc,gp,gsucc⟩ := seqLoop_bound L .globals (rg.remaining+1) rg #[]
    (Nat.zero_le _) (by simp)
  have gr : rg.remaining = inp.globals.size := rfl
  have mr : rm.remaining = inp.main.size := rfl
  simp only [loopWork, Array.size_empty, Nat.sub_zero, Nat.zero_add] at gw gc gp gsucc
  have total : inp.globals.size + inp.main.size = rg.remaining + rm.remaining := by rw [gr,mr]
  rw [total]
  unfold meteredEmbedded parseEmbedded
  simp only
  rw [← ge]
  cases gh : g.out with
  | error e =>
    refine ⟨rfl, ?_, ?_, ?_, by simp⟩
    · exact Nat.le_trans gw (by unfold parseWork; omega)
    · exact Nat.le_trans gc (by unfold parseCells; omega)
    · exact Nat.le_trans gp (by omega)
  | ok p =>
    obtain ⟨gs,z⟩ := p
    obtain ⟨size,good,credit,creditCells⟩ := gsucc gs z gh
    have cap : gs.size ≤ L.maxSegments := size ▸ gp
    obtain ⟨mw,mc,mp,msucc⟩ := seqLoop_bound L .main (rm.remaining+1) rm gs cap good
    unfold loopWork at mw
    simp only
    rw [← meteredSeq_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases (meteredSeq L .main (rm.remaining+1) rm gs).out with
      | error e => rfl
      | ok p => cases p; rfl
    · simp only [parseWork, rg, rm] at credit mw ⊢
      omega
    · simp only [parseCells, rg, rm] at creditCells mc ⊢
      omega
    · simp only [rg, rm] at size mp ⊢
      omega
    · intro pf h
      split at h
      · contradiction
      rename_i hm
      cases h
      obtain ⟨sz,inv,_⟩ := msucc _ _ hm
      exact ⟨Nat.le_trans (Nat.le_of_eq sz) mp, inv⟩

/-- Total retained reference and retention-list slots, independently of
temporary allocations. Useful after a parser returns the completed array. -/
theorem SegmentsFit.retained {L : Limits} {a : Array Segment} (h : SegmentsFit L a) :
    (a.toList.map fun s => s.header.referred.length).sum ≤
      L.maxSegments * L.maxReferredSegments ∧
    (a.toList.map fun s => s.header.retention.length).sum ≤
      L.maxSegments * (L.maxReferredSegments + 8) := by
  have aux : ∀ xs : List Segment, (∀ s ∈ xs, HeaderFits L s.header) →
      (xs.map fun s => s.header.referred.length).sum ≤ xs.length * L.maxReferredSegments ∧
      (xs.map fun s => s.header.retention.length).sum ≤ xs.length * (L.maxReferredSegments + 8) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro all
      obtain ⟨cap,_,len⟩ := all x (by simp)
      obtain ⟨refs,bits⟩ := ih (fun s hs => all s (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      constructor <;> omega
  obtain ⟨refs,bits⟩ := aux a.toList (by simpa using h.2)
  simp only [Array.length_toList] at refs bits
  exact ⟨Nat.le_trans refs (Nat.mul_le_mul_right _ h.1),
    Nat.le_trans bits (Nat.mul_le_mul_right _ h.1)⟩

end JBIG2.Resources
