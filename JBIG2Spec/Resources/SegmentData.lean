import JBIG2.PageInfo
import JBIG2.SegmentData
import JBIG2Spec.Resources.Header

/-!
# Variable-size segment data headers (Plan §4 S3, T.88 7.4.2–3, 7.4.6–7,
7.4.12 and 7.4.14–15)

Charge each recursive dispatch, each element reversed and each fixed field
block. Count logical list-cell requests without assuming destructive reuse.
A rejected profile count pays no list cost. Extensions only advance a reader.
-/

namespace JBIG2.Resources

-- A definitionally identical name for the private accumulator in PageInfo.
private def profileLoop (r : Reader) (acc : List Nat) : Nat → Except Error (List Nat × Reader)
  | 0 => .ok (acc.reverse, r)
  | n+1 =>
    match r.u32 with
    | .error e => .error e
    | .ok (v,s) => profileLoop s (v::acc) n

private theorem profileLoop_eq (r : Reader) (n : Nat) :
    profileLoop r [] n = readU32s r n := by rfl'

private def reverseMeter : List Nat → List Nat → List Nat × Nat
  | [], ys => (ys,0)
  | v :: xs, ys =>
    let t := reverseMeter xs (v::ys)
    (t.1, t.2 + 1)

private theorem reverseMeter_eq (xs ys : List Nat) :
    reverseMeter xs ys = (xs.reverseAux ys, xs.length) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons v xs ih => simp only [reverseMeter, List.reverseAux, ih, List.length_cons]

private def profileMeter (r : Reader) (acc : List Nat) :
    Nat → HeaderMeter (List Nat × Reader)
  | 0 =>
    let rev := reverseMeter acc []
    ⟨.ok (rev.1,r), 1 + rev.2, rev.2⟩
  | n+1 =>
    match r.u32 with
    | .error e => ⟨.error e, 1, 0⟩
    | .ok (v,s) =>
      let t := profileMeter s (v::acc) n
      ⟨t.out, 1 + t.steps, 1 + t.cells⟩

private theorem profile_cost (r : Reader) (acc : List Nat) (n : Nat) :
    let m := profileMeter r acc n
    m.out = profileLoop r acc n ∧ m.steps = m.cells + 1 ∧
    (∀ p, m.out = .ok p → 4*n ≤ r.remaining ∧ m.cells = 2*n + acc.length) ∧
    ∀ e, m.out = .error e →
      r.remaining < 4*n ∧ m.cells = r.remaining/4 ∧
      e = Error.truncated r.stage (r.pos + 4*m.cells) 4 (r.remaining - 4*m.cells) := by
  induction n generalizing r acc with
  | zero => simp [profileMeter, profileLoop, reverseMeter_eq, Nat.add_comm]
  | succ n ih =>
    simp only [profileMeter, profileLoop]
    cases he : r.u32 with
    | error e =>
      obtain ⟨eq,lt⟩ := Reader.u32_error he
      simp only
      refine ⟨trivial,trivial,by simp,?_⟩
      intro a h
      cases h
      exact ⟨by omega, by omega, by simpa [Reader.truncErr] using eq⟩
    | ok p =>
      obtain ⟨v,s⟩ := p
      obtain ⟨pos, stop, _, stage, _⟩ := Reader.u32_spec he
      have rem : r.remaining = s.remaining+4 := by
        have := s.pos_le
        unfold Reader.remaining
        omega
      obtain ⟨eq,steps,ok,err⟩ := ih s (v::acc)
      simp only
      refine ⟨eq, by omega, ?_, ?_⟩
      · intro p h
        obtain ⟨a,b⟩ := ok p h
        rw [List.length_cons] at b
        exact ⟨by omega, by omega⟩
      · intro e h
        obtain ⟨a,b,c⟩ := err e h
        refine ⟨by omega, by omega, ?_⟩
        rw [c,stage]
        congr 1 <;> omega

/-- Actual profile accumulator and final reversal, starting empty. -/
def meteredU32s (r : Reader) (n : Nat) := profileMeter r [] n

/-- Each successful word is consed once. A complete read reverses the list
and a short read stops at its first partial word without reversing. -/
theorem readU32s_bound (r : Reader) (n : Nat) :
    let m := meteredU32s r n
    m.out = readU32s r n ∧ m.steps = m.cells + 1 ∧ m.cells ≤ 2 * (r.remaining/4) ∧
    (∀ p, readU32s r n = .ok p → 4*n ≤ r.remaining ∧ m.cells = 2*n) ∧
    ∀ e, readU32s r n = .error e → r.remaining < 4*n ∧ m.cells = r.remaining/4 ∧
      e = Error.truncated r.stage (r.pos + 4*m.cells) 4 (r.remaining - 4*m.cells) := by
  obtain ⟨eq,steps,ok,err⟩ := profile_cost r [] n
  rw [profileLoop_eq] at eq
  rw [eq] at ok err
  refine ⟨eq,steps,?_,ok,err⟩
  unfold meteredU32s
  cases he : readU32s r n with
  | error e => rw [(err e he).2.1]; omega
  | ok p =>
    obtain ⟨a,b⟩ := ok p he
    simp only [List.length_nil] at b
    omega

/-- Count field and length checks are one fixed block. Truncated or surplus
profile bytes are rejected before entering the count loop. -/
def meteredProfiles (r : Reader) : HeaderMeter (Profiles × Reader) :=
  match r.u32 with
  | .error e => ⟨.error e,1,0⟩
  | .ok (n,s) =>
    if s.remaining < 4*n then ⟨.error (s.truncErr (4*n)),1,0⟩
    else if s.remaining ≠ 4*n then
      ⟨.error (Error.malformed s.stage (s.pos + 4*n) s.remaining (4*n)),1,0⟩
    else
      let m := meteredU32s s n
      ⟨m.out.map (fun (xs,z) => (⟨xs⟩,z)),1+m.steps,m.cells⟩

/-- Exact result of the checked profile parser. -/
theorem meteredProfiles_eq (r : Reader) : (meteredProfiles r).out = parseProfiles r := by
  simp only [meteredProfiles, parseProfiles, bind, Except.bind, pure, Except.pure]
  cases r.u32 with
  | error e => rfl
  | ok p =>
    obtain ⟨n,s⟩ := p
    simp only
    split
    · rfl
    split
    · rfl
    simp only [(readU32s_bound _ _).1]
    cases readU32s s n <;> rfl

/-- Exact profile error from the count field or the length comparison. -/
def ProfileError (r : Reader) (e : Error) : Prop :=
  match r.u32 with
  | .error a => a = e
  | .ok (n,s) =>
    (s.remaining < 4*n ∧ e = s.truncErr (4*n)) ∨
    (4*n < s.remaining ∧ e = Error.malformed s.stage (s.pos+4*n) s.remaining (4*n))

/-- No word-read failure can occur after a successful length check. Every
failing profile costs one fixed block and no list cells. -/
theorem parseProfiles_error (r : Reader) (e : Error) :
    (parseProfiles r = .error e ↔ ProfileError r e) ∧
    (parseProfiles r = .error e → (meteredProfiles r).steps = 1 ∧ (meteredProfiles r).cells = 0) := by
  rw [← meteredProfiles_eq]
  unfold ProfileError meteredProfiles
  cases r.u32 with
  | error a => simp
  | ok p =>
    obtain ⟨n,s⟩ := p
    simp only
    split
    · rename_i lt
      simp [lt, show ¬ 4*n < s.remaining by omega, eq_comm]
    split
    · rename_i ne
      simp [show 4*n < s.remaining by omega, show ¬ s.remaining < 4*n by omega, eq_comm]
    have h : s.remaining = 4*n := by omega
    obtain ⟨eq,_,_,_,err⟩ := readU32s_bound s n
    rw [eq]
    cases he : readU32s s n with
    | error a => have := (err a he).1; omega
    | ok p => simp [Except.map,h]

/-- Uniform bound in the available data length and the exact costs on success. -/
theorem parseProfiles_bound (r : Reader) :
    let m := meteredProfiles r
    m.steps ≤ 2 * (r.remaining/4) + 1 ∧ m.cells ≤ 2 * (r.remaining/4) ∧
    ∀ p z, parseProfiles r = .ok (p,z) → 4+4*p.profiles.length = r.remaining ∧
      m.steps = 2+2*p.profiles.length ∧ m.cells = 2*p.profiles.length := by
  rw [← meteredProfiles_eq]
  unfold meteredProfiles
  cases he : r.u32 with
  | error e => simp
  | ok p =>
    obtain ⟨n,s⟩ := p
    obtain ⟨pos,stop,_⟩ := Reader.u32_spec he
    have rem : r.remaining = s.remaining+4 := by
      have := s.pos_le
      unfold Reader.remaining
      omega
    simp only
    split
    · simp
    split
    · simp
    obtain ⟨eq,cost,_,ok,err⟩ := readU32s_bound s n
    rw [eq]
    cases h : readU32s s n with
    | error a => have := (err a h).1; omega
    | ok p =>
      obtain ⟨xs,t⟩ := p
      have len := (readU32s_spec n h).1
      have cells := (ok _ h).2
      simp only [Except.map]
      refine ⟨by omega, by omega, ?_⟩
      intro p z hz
      cases hz
      simp only
      omega

/-- Read one extension type and skip the rest of the slice only when accepted.
No extension payload is copied or iterated, regardless of its length. -/
def meteredExtension (r : Reader) : HeaderMeter (Extension × Reader) :=
  match r.u32 with
  | .error e => ⟨.error e,1,0⟩
  | .ok (t,s) =>
    let ext : Extension := ⟨t⟩
    if ext.known || !ext.necessary then
      ⟨(s.skip s.remaining).map (fun z => (ext,z)),2,0⟩
    else ⟨.error (Error.unsupported s.stage r.pos t),1,0⟩

/-- All extensions cost one read and at most one checked skip. Every
successful skip ends exactly at the input stop. -/
theorem parseExtension_bound (r : Reader) :
    let m := meteredExtension r
    m.out = parseExtension r ∧ m.steps ≤ 2 ∧ m.cells = 0 ∧
    (∀ e, parseExtension r = .error e → m.steps = 1 ∧
      (e = r.truncErr 4 ∨ e.kind = .unsupported)) ∧
    ∀ a z, parseExtension r = .ok (a,z) → m.steps = 2 ∧ z.pos = r.stop ∧ z.data = r.data := by
  simp only [meteredExtension, parseExtension, bind, Except.bind, pure, Except.pure]
  cases he : r.u32 with
  | error e => simp [(Reader.u32_error he).1]
  | ok p =>
    obtain ⟨t,s⟩ := p
    obtain ⟨_,stop,data,_⟩ := Reader.u32_spec he
    simp only
    split
    · have le : s.pos + s.remaining ≤ s.stop := by
        have := s.pos_le
        unfold Reader.remaining
        omega
      simp only [Reader.skip, dite_eq_left le, Except.map]
      refine ⟨trivial, Nat.le_refl _, trivial, by simp, ?_⟩
      intro a z h
      cases h
      have := s.pos_le
      simp only [Reader.remaining]
      exact ⟨trivial, by omega, data⟩
    · exact ⟨rfl, Nat.le_succ _, rfl, by intro e h; cases h; exact ⟨rfl,.inr rfl⟩, by simp⟩

/-- AT loop, one two-byte read per nonterminal dispatch and a list cell
only on a successful return. -/
def meteredATs : Nat → Reader → HeaderMeter (List ATPixel × Reader)
  | 0, r => ⟨.ok ([],r),1,0⟩
  | n+1, r =>
    match readAT r with
    | .error e => ⟨.error e,1,0⟩
    | .ok (p,s) =>
      let m := meteredATs n s
      match m.out with
      | .error e => ⟨.error e,1+m.steps,m.cells⟩
      | .ok (ps,z) => ⟨.ok (p::ps,z),1+m.steps,1+m.cells⟩

/-- Composable bound on a header or part of one, including failures. -/
def DataHeaderBound {α : Type} (steps cells : Nat) (m : HeaderMeter α) (x : Except Error α) :
    Prop := m.out = x ∧ m.steps ≤ steps ∧ m.cells ≤ cells

/-- Exact AT result and dispatch bound. A missing byte at any position
fails before the recursive returns that would construct the list. -/
theorem readATs_bound (n : Nat) (r : Reader) :
    DataHeaderBound (n+1) n (meteredATs n r) (readATs n r) ∧
    (∀ e, readATs n r = .error e → (meteredATs n r).cells = 0) ∧
    ∀ p, readATs n r = .ok p → (meteredATs n r).cells = n := by
  induction n generalizing r with
  | zero => simp [DataHeaderBound, meteredATs, readATs]
  | succ n ih =>
    simp only [DataHeaderBound, meteredATs, readATs, bind, Except.bind, pure, Except.pure]
    cases readAT r with
    | error e => simp
    | ok p =>
      obtain ⟨a,s⟩ := p
      obtain ⟨⟨eq,steps,cells⟩,err,ok⟩ := ih s
      simp only [eq]
      cases he : readATs n s with
      | error e => simp [err e he]; omega
      | ok p => simp [ok p he]; omega

private def atom {α : Type} (x : Except Error α) : HeaderMeter α := ⟨x,1,0⟩
private def finish {α : Type} (x : α) : HeaderMeter α := ⟨.ok x,0,0⟩
private def next {α β : Type} (m : HeaderMeter α) (f : α → HeaderMeter β) : HeaderMeter β :=
  match m.out with
  | .error e => ⟨.error e,m.steps,m.cells⟩
  | .ok v =>
    let t := f v
    ⟨t.out,m.steps+t.steps,m.cells+t.cells⟩

private theorem atom_ok {α : Type} (x : Except Error α) : DataHeaderBound 1 0 (atom x) x :=
  ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
private theorem finish_ok {α : Type} (x : α) : DataHeaderBound 0 0 (finish x) (pure x) :=
  ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
private theorem next_ok {α β : Type} {m : HeaderMeter α} {f : α → HeaderMeter β}
    {x : Except Error α} {g : α → Except Error β} {s c t d : Nat}
    (one : DataHeaderBound s c m x) (two : ∀ a, DataHeaderBound t d (f a) (g a)) :
    DataHeaderBound (s+t) (c+d) (next m f) (x >>= g) := by
  obtain ⟨eq,a,b⟩ := one
  simp only [DataHeaderBound, next, eq, bind, Except.bind]
  cases x with
  | error e => exact ⟨rfl,Nat.le_trans a (Nat.le_add_right ..),Nat.le_trans b (Nat.le_add_right ..)⟩
  | ok v =>
    obtain ⟨h,cost,size⟩ := two v
    exact ⟨h,Nat.add_le_add a cost,Nat.add_le_add b size⟩

private theorem at_ok {n k : Nat} (h : n ≤ k) (r : Reader) :
    DataHeaderBound (k+1) k (meteredATs n r) (readATs n r) := by
  obtain ⟨a,b,c⟩ := (readATs_bound n r).1
  exact ⟨a,Nat.le_trans b (Nat.succ_le_succ h),Nat.le_trans c h⟩

/-- Symbol dictionary header with both AT lists and the two trailing counts. -/
def meteredSymbolHeader (r : Reader) : HeaderMeter (SymbolDictHeader × Reader) :=
  next (atom r.u16) fun (f,r1) =>
  next (atom (decodeSymbolDictFlags r.stage r.pos f)) fun flags =>
  next (meteredATs flags.atCount r1) fun (atPixels,r2) =>
  next (meteredATs flags.refAtCount r2) fun (refAtPixels,r3) =>
  next (atom r3.u32) fun (numExSyms,r4) =>
  next (atom r4.u32) fun (numNewSyms,r5) =>
  finish ({flags,atPixels,refAtPixels,numExSyms,numNewSyms},r5)

/-- At most four generic and two refinement AT cells, including on failure
of either symbol count after both lists have been constructed. -/
theorem symbolHeader_bound (r : Reader) :
    DataHeaderBound 12 6 (meteredSymbolHeader r) (parseSymbolDictHeader r) := by
  unfold meteredSymbolHeader parseSymbolDictHeader
  refine next_ok (atom_ok _) (t := 11) (d := 6) ?_
  rintro ⟨f,r1⟩
  refine next_ok (atom_ok _) (t := 10) (d := 6) ?_
  intro fl
  have cap : fl.atCount ≤ 4 := by unfold SymbolDictFlags.atCount; repeat' first | split | decide
  have ref : fl.refAtCount ≤ 2 := by unfold SymbolDictFlags.refAtCount; split <;> decide
  refine next_ok (at_ok cap r1) (t := 5) (d := 2) ?_
  rintro ⟨ps,r2⟩
  refine next_ok (at_ok ref r2) (t := 2) (d := 0) ?_
  rintro ⟨qs,r3⟩
  refine next_ok (atom_ok _) (t := 1) (d := 0) ?_
  rintro ⟨a,r4⟩
  refine next_ok (atom_ok _) (t := 0) (d := 0) ?_
  rintro ⟨b,r5⟩
  exact finish_ok _

/-- Text-region data header, including the optional Huffman flags block. -/
def meteredTextHeader (r : Reader) : HeaderMeter (TextRegionHeader × Reader) :=
  next (atom (parseRegionInfo r)) fun (region,r1) =>
  next (atom r1.u16) fun (f,r2) =>
  let flags := decodeTextFlags f
  next (atom (readTextHuff flags r2)) fun (huffFlags,r3) =>
  next (meteredATs flags.refAtCount r3) fun (refAtPixels,r4) =>
  next (atom r4.u32) fun (numInstances,r5) =>
  finish ({region,flags,huffFlags,refAtPixels,numInstances},r5)

/-- The number of instances is scalar here. It never controls header work. -/
theorem textHeader_bound (r : Reader) :
    DataHeaderBound 7 2 (meteredTextHeader r) (parseTextRegionHeader r) := by
  unfold meteredTextHeader parseTextRegionHeader
  refine next_ok (atom_ok _) (t := 6) (d := 2) ?_
  rintro ⟨region,r1⟩
  refine next_ok (atom_ok _) (t := 5) (d := 2) ?_
  rintro ⟨f,r2⟩
  refine next_ok (atom_ok _) (t := 4) (d := 2) ?_
  rintro ⟨hf,r3⟩
  have cap : (decodeTextFlags f).refAtCount ≤ 2 := by unfold TextFlags.refAtCount; split <;> decide
  refine next_ok (at_ok cap r3) (t := 1) (d := 0) ?_
  rintro ⟨ps,r4⟩
  refine next_ok (atom_ok _) (t := 0) (d := 0) ?_
  rintro ⟨n,r5⟩
  exact finish_ok _

/-- Generic header with the actual effective template selection. -/
def meteredGenericHeader (r : Reader) : HeaderMeter (GenericRegionHeader × Reader) :=
  next (atom (parseRegionInfo r)) fun (region,r1) =>
  next (atom r1.u8) fun (f,r2) =>
  next (atom (decodeGenericFlags r1.stage r1.pos f)) fun flags =>
  next (meteredATs flags.atCount r2) fun (atPixels,r3) =>
  finish ({region,flags,atPixels},r3)

/-- Twelve pairs suffice even for the extended arithmetic template. -/
theorem genericHeader_bound (r : Reader) :
    DataHeaderBound 16 12 (meteredGenericHeader r) (parseGenericRegionHeader r) := by
  unfold meteredGenericHeader parseGenericRegionHeader
  refine next_ok (atom_ok _) (t := 15) (d := 12) ?_
  rintro ⟨region,r1⟩
  refine next_ok (atom_ok _) (t := 14) (d := 12) ?_
  rintro ⟨f,r2⟩
  refine next_ok (atom_ok _) (t := 13) (d := 12) ?_
  intro fl
  have cap : fl.atCount ≤ 12 := by unfold GenericFlags.atCount; repeat' first | split | decide
  refine next_ok (at_ok cap r2) (t := 0) (d := 0) ?_
  rintro ⟨ps,r3⟩
  exact finish_ok _

/-- Refinement-region header with its optional pair of AT pixels. -/
def meteredRefineHeader (r : Reader) : HeaderMeter (RefineRegionHeader × Reader) :=
  next (atom (parseRegionInfo r)) fun (region,r1) =>
  next (atom r1.u8) fun (f,r2) =>
  next (atom (decodeRefineFlags r1.stage r1.pos f)) fun flags =>
  next (meteredATs flags.atCount r2) fun (atPixels,r3) =>
  finish ({region,flags,atPixels},r3)

/-- Two AT cells suffice across both refinement templates. -/
theorem refineHeader_bound (r : Reader) :
    DataHeaderBound 6 2 (meteredRefineHeader r) (parseRefineRegionHeader r) := by
  unfold meteredRefineHeader parseRefineRegionHeader
  refine next_ok (atom_ok _) (t := 5) (d := 2) ?_
  rintro ⟨region,r1⟩
  refine next_ok (atom_ok _) (t := 4) (d := 2) ?_
  rintro ⟨f,r2⟩
  refine next_ok (atom_ok _) (t := 3) (d := 2) ?_
  intro fl
  have cap : fl.atCount ≤ 2 := by unfold RefineFlags.atCount; split <;> decide
  refine next_ok (at_ok cap r2) (t := 0) (d := 0) ?_
  rintro ⟨ps,r3⟩
  exact finish_ok _

end JBIG2.Resources
