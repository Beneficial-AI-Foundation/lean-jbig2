import JBIG2Spec.Resources.Order

/-!
# Resource bounds through page selection (Plan §4 S3, T.88 7.1, D.1–D.3)

Combine parsing, embedded ordering where applicable, validation and
selection. File selection of all pages needs no projection. Embedded
selection always projects, stops searching on a hit and scans the list
for its length only for the multiple-page diagnostic. Both prefixes stop
at the first error and preserve the validated source slices.
-/

namespace JBIG2.Resources

variable {L : Limits} {inp : Input} {g : Structure} {bytes : Nat}

/-- The validated graph, its input ranges and the uniqueness required by
the final output ordering pass. -/
structure PrefixOK (L : Limits) (inp : Input) (g : Structure) : Prop where
  graph : GraphFits L g
  ranges : ∀ n ∈ g.nodes, n.seg.Fits inp
  unique : (pageNumbers g).Nodup

private def graphStage (m : GraphPrefixMeter) : StepMeter Structure :=
  ⟨m.out,m.work,m.cells + m.slots⟩

private def graphCap (L : Limits) (bytes : Nat) :=
  parseWork L bytes + orderWork L.maxSegments + graphScanWork L +
    (parseCells L + orderCells L.maxSegments + graphCells L +
      (5 * L.maxSegments + graphInserts L))

private theorem graphStage_bound {m : GraphPrefixMeter} {result : Except Error Structure}
    (h : GraphPrefixBound L inp bytes m result)
    (unique : ∀ s, result = .ok s → (pageNumbers s).Nodup) :
    StageBound (graphStage m) result (graphCap L bytes) (PrefixOK L inp) := by
  refine ⟨h.eq,Nat.add_le_add h.work (Nat.add_le_add h.cells h.slots),?_⟩
  intro s ok
  obtain ⟨fit,ranges⟩ := h.success s ok
  exact ⟨fit,ranges,unique s ok⟩

private def search (k : Nat) : List Nat → Nat × Bool
  | [] => (0,false)
  | x::xs =>
    if k == x then (1,true)
    else
      let tail := search k xs
      (tail.1 + 1,tail.2)

private theorem search_eq (k : Nat) (xs : List Nat) :
    (search k xs).2 = xs.contains k ∧ (search k xs).1 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    rw [search,List.contains_cons,List.length_cons]
    cases k == x with
    | true => exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
    | false => exact ⟨ih.1,Nat.succ_le_succ ih.2⟩

private def findNumber (k : Nat) (xs : List Nat) : StepMeter Nat :=
  let m := search k xs
  ⟨if m.2 then .ok k else .error (.malformed .decode 0 k 3),1 + m.1,0⟩

private def embeddedChoice (opt : DecodeOptions) (xs : List Nat) : StepMeter Nat :=
  match opt.pages,xs with
  | .only k,_ => findNumber k xs
  | .all,[] => .reject (.malformed .decode 0 0 1)
  | .all,[n] => ⟨.ok n,1,0⟩
  | .all,n::_ =>
    if opt.firstPage then ⟨.ok n,1,0⟩
    else ⟨.error (.malformed .decode 0 xs.length 2),1 + xs.length,0⟩

private theorem choice_eq (opt : DecodeOptions) (xs : List Nat) :
    let m := embeddedChoice opt xs
    m.out = (match opt.pages,xs with
      | .only n,_ => if xs.contains n then .ok n else .error (.malformed .decode 0 n 3)
      | .all,[] => .error (.malformed .decode 0 0 1)
      | .all,[n] => .ok n
      | .all,n::_ => if opt.firstPage then .ok n else .error (.malformed .decode 0 xs.length 2)) ∧
    m.work + m.alloc ≤ 1 + xs.length ∧ ∀ k, m.out = .ok k → k ∈ xs := by
  simp only [embeddedChoice]
  cases opt.pages with
  | only k =>
    obtain ⟨eq,len⟩ := search_eq k xs
    simp only [findNumber,eq,Nat.add_zero]
    refine ⟨trivial,Nat.add_le_add_left len 1,?_⟩
    intro n ok
    split at ok
    · rename_i mem
      cases ok
      exact List.contains_iff_mem.mp mem
    · cases ok
  | all =>
    cases xs with
    | nil => exact ⟨rfl,Nat.le_refl _,fun _ e => by cases e⟩
    | cons n xs =>
      cases xs with
      | nil => simp
      | cons k ks =>
        cases opt.firstPage <;> simp

/-- Standalone selection skips the projection entirely for all pages. -/
def mCheckSelection (g : Structure) : PageSelection → StepMeter Unit
  | .all => ⟨.ok (),1,0⟩
  | .only k => (meterPageNumbers g).bind fun xs => (findNumber k xs).map (fun _ => ())

/-- Embedded selection projects even when no explicit number was requested. -/
def mEmbeddedPage (opt : DecodeOptions) (g : Structure) : StepMeter Nat :=
  (meterPageNumbers g).bind (embeddedChoice opt)

/-- One fixed dispatch plus at most one full list traversal after projection. -/
def selectionCap (L : Limits) := pageNumbersCap L + (1 + L.maxPages)

/-- Complete selection check including the missing-page diagnostic. -/
theorem mCheckSelection_bound (h : GraphFits L g) (sel : PageSelection) :
    StageBound (mCheckSelection g sel) (checkSelection g sel) (selectionCap L) (fun _ => True) := by
  cases sel with
  | all =>
    exact ⟨rfl,by dsimp only [mCheckSelection,selectionCap]; omega,fun _ _ => trivial⟩
  | only k =>
    have nums := meterPageNumbers_bound h
    have count := nums.post _ rfl
    have cost := nums.cost
    obtain ⟨eq,le⟩ := search_eq k (pageNumbers g)
    simp only [mCheckSelection,checkSelection,StepMeter.bind,nums.eq,StepMeter.map,findNumber,eq]
    refine ⟨?_,by dsimp only [selectionCap]; omega,fun _ _ => trivial⟩
    split <;> rfl

/-- The chosen embedded page exists, including under firstPage recovery. -/
theorem mEmbeddedPage_bound (h : GraphFits L g) (opt : DecodeOptions) :
    StageBound (mEmbeddedPage opt g) (embeddedPage opt g) (selectionCap L)
      (fun k => k ∈ pageNumbers g) := by
  have nums := meterPageNumbers_bound h
  have count := nums.post _ rfl
  have cost := nums.cost
  obtain ⟨eq,le,post⟩ := choice_eq opt (pageNumbers g)
  simp only [mEmbeddedPage,StepMeter.bind,nums.eq]
  refine ⟨eq,by dsimp only [selectionCap]; omega,?_⟩
  intro k ok
  exact post k (eq.trans ok)

/-- Standalone pipeline through the page-selection check. -/
def filePrefix (L : Limits) (data : ByteArray) (opt : DecodeOptions) : Except Error Structure := do
  let g ← (parseFile L data >>= fun pf => validate L pf opt.graph)
  checkSelection g opt.pages
  pure g

/-- Embedded pipeline including logical ordering before graph validation. -/
def embeddedPrefix (L : Limits) (inp : Input) (opt : DecodeOptions) :
    Except Error (Structure × Nat) := do
  let g ← (parseEmbedded L inp >>= fun pf => validate L pf.orderEmbedded opt.graph)
  let k ← embeddedPage opt g
  pure (g,k)

/-- Meter through the standalone selection check. -/
def mFilePrefix (L : Limits) (data : ByteArray) (opt : DecodeOptions) : StepMeter Structure :=
  (graphStage (meteredGraphPrefix L opt.graph false (meteredFile L data))).bind fun g =>
    (mCheckSelection g opt.pages).map (fun _ => g)

/-- Meter both embedded buffers, ordering, validation and page choice. -/
def mEmbeddedPrefix (L : Limits) (inp : Input) (opt : DecodeOptions) :
    StepMeter (Structure × Nat) :=
  (graphStage (meteredGraphPrefix L opt.graph true (meteredEmbedded L inp))).bind fun g =>
    (mEmbeddedPage opt g).map (fun k => (g,k))

/-- Combined work and allocation through selection. For embedded streams
the byte argument includes both the main and globals buffers. -/
def decodePrefixCap (L : Limits) (bytes : Nat) := graphCap L bytes + selectionCap L

/-- Unconditional standalone prefix, including parser and graph failures. -/
theorem mFilePrefix_bound (L : Limits) (data : ByteArray) (opt : DecodeOptions) :
    StageBound (mFilePrefix L data opt) (filePrefix L data opt) (decodePrefixCap L data.size)
      (PrefixOK L {main := data}) := by
  have graph := graphStage_bound (parseFile_graph L data opt.graph)
    (fun _ ok => parseFile_pageNumbers_nodup ok)
  unfold mFilePrefix filePrefix decodePrefixCap
  apply graph.bind
  intro g h
  exact (mCheckSelection_bound h.graph opt.pages).map (f := fun _ => g) (fun _ _ => h)

/-- Unconditional embedded prefix, including the selected page's membership. -/
theorem mEmbeddedPrefix_bound (L : Limits) (inp : Input) (opt : DecodeOptions) :
    StageBound (mEmbeddedPrefix L inp opt) (embeddedPrefix L inp opt)
      (decodePrefixCap L (inputBytes inp))
      (fun x => PrefixOK L inp x.1 ∧ x.2 ∈ pageNumbers x.1) := by
  have graph := graphStage_bound (parseEmbedded_graph L inp opt.graph)
    (fun _ ok => parseEmbedded_pageNumbers_nodup ok)
  unfold mEmbeddedPrefix embeddedPrefix decodePrefixCap inputBytes
  rw [Nat.add_comm inp.main.size inp.globals.size]
  apply graph.bind
  intro g h
  exact (mEmbeddedPage_bound h.graph opt).map (f := fun k => (g,k)) (fun _ mem => ⟨h,mem⟩)

/-- Reassociate the actual file decoder at the prefix boundary. -/
theorem decodeFile_prefix (L : Limits) (data : ByteArray) (opt : DecodeOptions) :
    decodeFile L data opt = (do
      let g ← filePrefix L data opt
      decodeStructure L opt {main := data} g) := by
  simp only [decodeFile,decodeFileWith,filePrefix,bind_assoc,pure_bind]
  rfl

/-- Reassociate the actual embedded decoder at the prefix boundary. -/
theorem decodeEmbedded_prefix (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions) :
    decodeEmbedded L globals data opt =
      (let inp : Input := {main := data,globals := globals.getD ByteArray.empty}
       do
        let (g,k) ← embeddedPrefix L inp opt
        let pages ← decodeStructure L {opt with pages := .only k} inp g
        match pages.toList with
        | p :: _ => pure p
        | [] => throw (Error.malformed .decode 0 0 1)) := by
  simp only [decodeEmbedded,decodeEmbeddedWith,embeddedPrefix,bind_assoc,pure_bind]
  rfl

end JBIG2.Resources
