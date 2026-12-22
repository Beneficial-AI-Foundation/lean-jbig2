import JBIG2.SymbolDict
import JBIG2Spec.Resources.Bitmap
import JBIG2Spec.Resources.HuffFast
import JBIG2Spec.Resources.Mmr

/-!
# Collective symbol bitmaps (Plan §4 S3, T.88 6.5.5 step 4d and 6.5.9)

The collective guard bounds only the area. In particular an empty class
has zero width and need not have a checked height. A successful MMR row
always consumes a mode, even at width zero. Thus a failed MMR decode can
attempt at most one more such row than the available bits. Account for
packed initialization or raw extraction, the MMR loops and the separate
row, byte and allocation costs of cutting individual symbols.
-/

namespace JBIG2.Resources
open Mmr SymbolDict Spec.MmrEquiv

private theorem stopped (T : CodeTable Spec.Mmr.Mode) (y : Nat) (C : Array Nat)
    (fuel : Nat) (bm : Bitmap) (b : BitReader) (x : Nat) (black : Bool) (k : Nat)
    (out : Bitmap) (z : BitReader)
    (h : decodeRowT T 0 y C fuel bm b x false black k = .ok (out,z)) : z = b := by
  cases fuel <;> simp [decodeRowT] at h
  exact h.2.symm

private theorem zero_progress (fuel : Nat) (black : Bool) (T : CodeTable Spec.Mmr.Mode) (ht : ModeBudget T)
    (y : Nat) (C : Array Nat) (bm : Bitmap) (b : BitReader) (out : Bitmap) (z : BitReader)
    (h : decodeRowT T 0 y C (fuel+1) bm b 0 true black 0 = .ok (out,z)) :
    z.bitsLeft < b.bitsLeft := by
  rw [decodeRowT] at h
  generalize he : readCode T 1 b = res at h
  cases res with
  | error => simp at h
  | ok pair =>
    obtain ⟨m,u⟩ := pair
    have lt := ((ht b).2.2 m u he).1
    generalize hx : refB1B2 C 0 0 true black 0 = ref
    obtain ⟨q,p,k⟩ := ref
    cases m with
    | extension _ | eol => simp at h
    | pass =>
      simp only [hx, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      have hu : z = u := stopped T y C fuel bm u p black k out z h
      rw [hu]
      exact lt
    | vertical d =>
      simp only [hx, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      have hu : z = u := stopped T y C fuel bm u (Spec.Mmr.vTarget 0 q d) (!black) k out z h
      rw [hu]
      exact lt
    | horizontal =>
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      rename_i r₁ v h₁
      have a := ((readRun_bound black _ u 0).2.2.2.2 _ _ h₁).2.1
      split at h
      · cases h
      rename_i r₂ t h₂
      have d := ((readRun_bound (!black) _ v 0).2.2.2.2 _ _ h₂).2.1
      simp at h
      have hu : z = t := stopped T y C fuel (paint bm y 0 0) t 0 black 0 out z h
      rw [hu]
      omega

private theorem zero_cap
    (n m y : Nat) (bm : Bitmap) (C : Array Nat) (b : BitReader)
    (hw : bm.width = 0) (hc : C.size ≤ 0) (hn : b.bitsLeft < n) (hm : b.bitsLeft < m) :
    meteredMmrRows modeTable 0 n y bm C b = meteredMmrRows modeTable 0 m y bm C b := by
  induction n generalizing m y bm C b with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [meteredMmrRows, meteredMmrRows]
      cases he : (meteredMmrRow modeTable 0 y C (b.bitsLeft+1) bm b 0 true false 0).1 with
      | error => rfl
      | ok pair =>
        obtain ⟨out,z⟩ := pair
        obtain ⟨eq,_,post⟩ := mmr_row_bound 0 y C hc (b.bitsLeft+1) bm b 0 true false 0 hw
        rw [eq] at he
        have ow := (post out z he).1
        obtain ⟨_,oc,owd⟩ := changesOf_bound out y
        rw [decodeRow_eq] at he
        have lt := zero_progress b.bitsLeft false modeTable mode_bound y C bm b out z he
        cases n with
        | zero => omega
        | succ n =>
          cases m with
          | zero => omega
          | succ m =>
            dsimp only
            rw [ih (m+1) (y+1) out (changesOf out y) z ow (by omega) (by omega) (by omega)]

/-- Uniform row budget for an area-only guard, for at most n compressed bytes. -/
def collectiveRowsWork (area n : Nat) : Nat :=
  (500 + 2 * area) * (8 * n) + area + 225 * (area + 8*n + 1) + 1

/-- Capped metered work with no hypothesis on either side separately. -/
theorem collective_rows (w h area n : Nat) (b : BitReader)
    (ha : w*h ≤ area) (hb : b.bitsLeft ≤ 8*n) :
    (meteredMmrRows modeTable w h 0 (Bitmap.alloc w h false) #[] b).2 ≤
      collectiveRowsWork area n := by
  let k := min h (b.bitsLeft+1)
  by_cases hh : h = 0
  · subst h
    rw [meteredMmrRows]
    unfold collectiveRowsWork
    exact Nat.le_add_left ..
  by_cases hw : w = 0
  · subst w
    have eq : meteredMmrRows modeTable 0 h 0 (Bitmap.alloc 0 h false) #[] b =
        meteredMmrRows modeTable 0 k 0 (Bitmap.alloc 0 h false) #[] b := by
      by_cases l : h ≤ b.bitsLeft+1
      · rw [show k = h from Nat.min_eq_left l]
      · exact zero_cap _ _ _ _ _ _ rfl (Nat.le_refl _) (by omega) (by unfold k; omega)
    rw [eq]
    have cost := (mmr_rows_bound 0 k 0 (Bitmap.alloc 0 h false) #[] b rfl (Nat.zero_le _)).2.1
    have pay := Nat.mul_le_mul (show 500 ≤ 500 + 2 * area from Nat.le_add_right ..) hb
    unfold mmrCredit at cost
    unfold collectiveRowsWork
    have : k ≤ b.bitsLeft+1 := Nat.min_le_right ..
    omega
  · have wl := Nat.le_trans (Nat.le_mul_of_pos_right w (by omega : 0 < h)) ha
    have hl := Nat.le_trans (Nat.le_mul_of_pos_left h (by omega : 0 < w)) ha
    have cost := (mmr_rows_bound w h 0 (Bitmap.alloc w h false) #[] b rfl (Nat.zero_le _)).2.1
    have pay := Nat.mul_le_mul (show 500 + 2*w ≤ 500 + 2*area by omega) hb
    unfold mmrCredit at cost
    rw [Nat.mul_add h, Nat.mul_comm h w] at cost
    unfold collectiveRowsWork
    omega

/-- Bound raw extraction or MMR packed initialization without a side guard. -/
theorem collective_packed (w h : Nat) : packed w h ≤ w*h :=
  Nat.mul_le_mul_right h (by unfold Bitmap.strideOf; omega)

/-- The same bounded MMR subreader as in mmrCollective. -/
def collectiveSlice (br : BitReader) (n : Nat) (ok : br.bpos / 8 + n ≤ br.stop) : BitReader :=
  { data := br.data, bpos := 8 * (br.bpos / 8), stop := br.bpos / 8 + n, stage := .mmr
    stop_le := Nat.le_trans ok br.stop_le, bpos_le := by omega }

/-- Raw (n = 0) or MMR collective body trace, with exact byte requests
and actual MMR work even when the compressed data fail partway through. -/
structure CollectiveTrace (σ : Type) where
  out : Except Error (Bitmap × σ)
  bytes : Nat
  work : Nat

/-- Measure the actual body at the byte-aligned position. No packed bytes
are requested on outer truncation. -/
def meterCollectiveBody (w h n : Nat) (br : BitReader) : CollectiveTrace BitReader :=
  let pos := br.bpos / 8
  let size := packed w h
  if n = 0 then
    let bytes := if pos + size ≤ br.stop then size else 0
    ⟨uncompressed w h br, bytes, bytes⟩
  else if ok : pos + n ≤ br.stop then
    let sub := collectiveSlice br n ok
    let trace := meteredMmrRows modeTable w h 0 (Bitmap.alloc w h false) #[] sub
    let out := match trace.1 with
      | .error e => Except.error e
      | .ok (bm,_) => .ok (bm, { br with bpos := 8 * (pos + n), bpos_le := by omega })
    ⟨out, size, size + trace.2⟩
  else ⟨.error (.truncated .symbolDict pos n (br.stop-pos)), 0, 0⟩

/-- The raw reader extracts the packed rows, or fails before the extraction. -/
theorem collective_raw (w h : Nat) (br : BitReader) :
    let t := meterCollectiveBody w h 0 br
    t.out = uncompressed w h br ∧ t.bytes ≤ packed w h ∧ t.work = t.bytes ∧
    ∀ b u, t.out = .ok (b,u) → b.width = w ∧ b.height = h ∧
      b.data.size = t.bytes ∧ u.stop = br.stop ∧ u.data = br.data ∧ br.bpos / 8 ≤ u.bpos / 8 := by
  simp only [meterCollectiveBody, uncompressed, packed, ↓reduceIte]
  by_cases hx : br.bpos / 8 + Bitmap.strideOf w * h ≤ br.stop <;> simp only [hx, ↓reduceDIte, ↓reduceIte]
  · refine ⟨trivial, Nat.le_refl _, trivial, ?_⟩
    intro b u ok
    cases ok
    exact ⟨rfl,rfl, Bitmap.size_eq _,rfl,rfl,by dsimp only; omega⟩
  · exact ⟨trivial, Nat.zero_le _, trivial, fun _ _ ok => by cases ok⟩

/-- Bound the collective body by the area and the available input extent,
independently of the declared BMSIZE, including truncation. -/
theorem collective_body (w h n area extent : Nat) (br : BitReader)
    (ha : w*h ≤ area) (he : br.stop - br.bpos / 8 ≤ extent) :
    let t := meterCollectiveBody w h n br
    t.out = (if n = 0 then uncompressed w h br else mmrCollective w h n br) ∧
    t.bytes ≤ area ∧ t.work ≤ area + collectiveRowsWork area extent ∧
    ∀ b u, t.out = .ok (b,u) → b.width = w ∧ b.height = h ∧
      b.data.size = t.bytes ∧ u.stop = br.stop ∧ u.data = br.data ∧ br.bpos / 8 ≤ u.bpos / 8 := by
  have bytes := Nat.le_trans (collective_packed w h) ha
  by_cases hn : n = 0
  · subst n
    obtain ⟨eq,le,cost,post⟩ := collective_raw w h br
    exact ⟨eq, by omega, by omega, post⟩
  simp only [meterCollectiveBody, mmrCollective, hn, ↓reduceIte]
  split
  · rename_i ok
    let sub := collectiveSlice br n ok
    have bits : sub.bitsLeft ≤ 8 * extent := by
      simp only [BitReader.bitsLeft, sub, collectiveSlice]
      omega
    have cost := collective_rows w h area extent sub ha bits
    obtain ⟨eq,_,post⟩ := mmr_rows_bound w h 0 (Bitmap.alloc w h false) #[] sub rfl (Nat.zero_le _)
    refine ⟨?_, bytes, Nat.add_le_add bytes cost, ?_⟩
    · dsimp only
      rw [eq]
      unfold sub collectiveSlice
      cases decodeRows w h 0 (Bitmap.alloc w h false) #[] _ <;> rfl
    · intro b u out
      dsimp only at out
      rw [eq] at out
      split at out
      · contradiction
      · rename_i bm z hz
        obtain ⟨hw,hh,_⟩ := post bm z hz
        cases out
        refine ⟨hw,hh,?_,rfl,rfl,by dsimp only; omega⟩
        rw [b.size_eq, hw, hh]
        rfl
  · exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ ok => by cases ok⟩

/-- Include the BMSIZE read, rejecting both OOB and negative sizes.
The one fixed dispatch covers validation, alignment and the extent check. -/
def meterHuffCollective (tb : HuffTables) (w h : Nat) (st : Text.HuffState) :
    CollectiveTrace Text.HuffState :=
  let cost := 1 + (meteredDecode tb.bmSize st.br).1
  match tb.bmSize.decode st.br with
  | .error e => ⟨.error e, 0, cost⟩
  | .ok (none,br) => ⟨.error (.malformed .symbolDict (br.bpos/8) 1 16), 0, cost⟩
  | .ok (some size,br) =>
    if size < 0 then ⟨.error (.malformed .symbolDict (br.bpos/8) 0 16), 0, cost⟩
    else
      let t := meterCollectiveBody w h size.toNat br.alignToByte
      ⟨t.out.map (fun (b,u) => (b,{ st with br := u })), t.bytes, cost+t.work⟩

/-- Uniform work bound for a single Huffman collective before splitting. -/
def collectiveWork (area extent N R : Nat) :=
  1 + huffReadBudget N R + (area + collectiveRowsWork area extent)

/-- The exact production operation, including BMSIZE errors, body failures,
and zero-width classes. The reader's backing store and GR are preserved. -/
theorem huffCollective_bound {tb : HuffTables} {N P R : Nat} (ft : FastBound tb.bmSize N P R)
    (w h area extent : Nat) (st : Text.HuffState)
    (ha : w*h ≤ area) (he : st.br.stop - st.br.bpos / 8 ≤ extent) :
    let t := meterHuffCollective tb w h st
    t.out = huffCollective tb w h st ∧ t.bytes ≤ area ∧
    t.work ≤ collectiveWork area extent N R ∧
    ∀ b u, t.out = .ok (b,u) → b.width = w ∧ b.height = h ∧
      b.data.size = t.bytes ∧ u.br.stop = st.br.stop ∧ u.br.data = st.br.data ∧ u.gr = st.gr ∧
      st.br.bpos / 8 ≤ u.br.bpos / 8 := by
  obtain ⟨_,cost,adv⟩ := ft.decode st.br
  simp only [meterHuffCollective, huffCollective, collectiveWork]
  cases hz : tb.bmSize.decode st.br with
  | error => exact ⟨rfl, Nat.zero_le _, by dsimp only; omega, fun _ _ ok => by cases ok⟩
  | ok pair =>
    obtain ⟨size,br⟩ := pair
    obtain ⟨data,stop,_,pos,_⟩ := adv _ _ hz
    cases size with
    | none => exact ⟨rfl, Nat.zero_le _, by dsimp only; omega, fun _ _ ok => by cases ok⟩
    | some v =>
      dsimp only
      split
      · exact ⟨rfl, Nat.zero_le _, by dsimp only; omega, fun _ _ ok => by cases ok⟩
      · rename_i hn
        obtain ⟨_,m,_,ad,atop,_⟩ := br.alignToByte_spec
        obtain ⟨eq,bytes,work,post⟩ :=
          collective_body w h v.toNat area extent br.alignToByte ha (by omega)
        refine ⟨?_, bytes, Nat.add_le_add (Nat.add_le_add_left cost 1) work, ?_⟩
        · dsimp only
          rw [eq]
          by_cases zero : v = 0
          · simp only [zero, Int.toNat_zero, ↓reduceIte]
            cases uncompressed w h br.alignToByte <;> rfl
          · have nz : v.toNat ≠ 0 := by omega
            simp only [zero,nz,↓reduceIte]
            cases mmrCollective w h v.toNat br.alignToByte <;> rfl
        · intro b u ok
          dsimp only at ok
          cases hb : (meterCollectiveBody w h v.toNat br.alignToByte).out with
          | error => simp [hb, Except.map] at ok
          | ok pair =>
            obtain ⟨a,z⟩ := pair
            obtain ⟨hw,hh,sz,sl,dl,bp⟩ := post a z hb
            simp only [hb, Except.map, Except.ok.injEq, Prod.mk.injEq] at ok
            obtain ⟨rfl,rfl⟩ := ok
            exact ⟨hw,hh,sz,sl.trans (atop.trans stop),dl.trans (ad.trans data),rfl,
              by dsimp only; omega⟩

private def cutBytes (b : Bitmap) (x y : Nat) : Nat → Nat → Bitmap → Bitmap × Nat
  | _, 0, out => (out, 0)
  | c, n+1, out =>
    let t := cutBytes b x y (c+1) n (out.setByte y c (bitsAt b y (x+8*c)))
    (t.1, t.2+1)

private theorem cutBytes_eq (b : Bitmap) (x y c n : Nat) (out : Bitmap) :
    cutBytes b x y c n out = (columnBytes b x y c n out,n) ∧
    (columnBytes b x y c n out).width = out.width ∧
    (columnBytes b x y c n out).height = out.height := by
  induction n generalizing c out with
  | zero => simp [cutBytes, columnBytes]
  | succ n ih =>
    rw [cutBytes, columnBytes]
    simp only [(ih _ _).1, (ih _ _).2.1, (ih _ _).2.2, Bitmap.width_setByte,
      Bitmap.height_setByte, and_self]

private def cutRows (b : Bitmap) (x : Nat) : Nat → Nat → Bitmap → Bitmap × Nat
  | _, 0, out => (out, 0)
  | y, n+1, out =>
    let r := cutBytes b x y 0 out.stride out
    let t := cutRows b x (y+1) n r.1
    (t.1, t.2 + (1 + r.2))

private theorem cutRows_eq (b : Bitmap) (x y n : Nat) (out : Bitmap) :
    cutRows b x y n out = (columnRows b x y n out, n*(1+out.stride)) ∧
    (columnRows b x y n out).width = out.width ∧
    (columnRows b x y n out).height = out.height := by
  induction n generalizing y out with
  | zero => simp [cutRows, columnRows]
  | succ n ih =>
    rw [cutRows, columnRows]
    simp only [(cutBytes_eq ..).1, (ih _ _).1, (ih _ _).2.1, (ih _ _).2.2,
      Bitmap.stride, (cutBytes_eq ..).2.1, (cutBytes_eq ..).2.2, Nat.succ_mul, and_self]

/-- Meter the actual packed row and byte loops of one cut including
initialization of the destination. -/
def meterColumns (b : Bitmap) (x w : Nat) : Bitmap × Nat :=
  let dst := Bitmap.alloc w b.height false
  let t := cutRows b x 0 b.height dst
  (t.1, dst.data.size + t.2)

/-- Even a zero-width symbol incurs the row dispatches. -/
theorem columns_work (b : Bitmap) (x w : Nat) :
    meterColumns b x w = (columns b x w, b.height + 2 * packed w b.height) ∧
    (columns b x w).width = w ∧ (columns b x w).height = b.height := by
  let dst := Bitmap.alloc w b.height false
  obtain ⟨eq,hw,hh⟩ := cutRows_eq b x 0 b.height dst
  rw [columns_eq]
  refine ⟨?_,hw,hh⟩
  unfold meterColumns
  dsimp only
  rw [eq, Bitmap.size_eq, Nat.mul_add, Nat.mul_one, Nat.mul_comm b.height dst.stride]
  simp only [dst, Bitmap.width_alloc, Bitmap.height_alloc, Bitmap.stride, packed, Prod.mk.injEq]
  exact ⟨trivial,by omega⟩

/-- A split appends shared bitmap references and allocates each cut's
own packed data. Work counts cut dispatches, initialization, rows and bytes. -/
structure SplitTrace where
  out : Array Bitmap
  bytes : Nat
  work : Nat

/-- Meter one suffix of the width array. -/
def meterSplitColumns (b : Bitmap) (ws : Array Nat) :
    Nat → Nat → Nat → Array Bitmap → SplitTrace
  | _, _, 0, syms => ⟨syms,0,0⟩
  | i, x, n+1, syms =>
    match ws[i]? with
    | none => ⟨syms,0,1⟩
    | some w =>
      let m := meterColumns b x w
      let t := meterSplitColumns b ws (i+1) (x+w) n (syms.push m.1)
      ⟨t.out,m.1.data.size + t.bytes, 1 + m.2 + t.work⟩

/-- Per-symbol guard inherited from classLoop, vacuous for an empty class. -/
def CutSizes (L : Limits) (h : Nat) (ws : Array Nat) : Prop :=
  ∀ w ∈ ws, Dims L w h

/-- Per-cut bound including zero-width cuts and non-byte-aligned boundaries. -/
def cutWork (L : Limits) : Nat := 1 + (L.maxPageSide + 2 * maxPacked L)

/-- All widths in the requested range contribute exactly one new bitmap
slot, preserving the checked shapes of all earlier symbols. -/
theorem splitColumns_bound {L : Limits} (b : Bitmap) (ws : Array Nat)
    (cuts : CutSizes L b.height ws) (i x n : Nat) (syms : Array Bitmap)
    (fits : ∀ a ∈ syms, Fits L a) (le : i+n ≤ ws.size) :
    let m := meterSplitColumns b ws i x n syms
    m.out = splitColumns b ws i x n syms ∧ m.out.size = syms.size + n ∧
    m.bytes ≤ n * maxPacked L ∧ m.work ≤ n * cutWork L ∧ ∀ a ∈ m.out, Fits L a := by
  induction n generalizing i x syms with
  | zero => simpa [meterSplitColumns, splitColumns] using fits
  | succ n ih =>
    have hi : i < ws.size := by omega
    let a := columns b x ws[i]
    have d := cuts ws[i] (Array.getElem_mem hi)
    obtain ⟨eq,hw,hh⟩ := columns_work b x ws[i]
    have fa : Fits L a := by unfold Fits a; rw [hw,hh]; exact d
    have more : ∀ v ∈ syms.push a, Fits L v := by
      intro v hv
      rcases Array.mem_push.mp hv with hv | rfl
      · exact fits _ hv
      · exact fa
    obtain ⟨result,size,bytes,work,post⟩ := ih (i+1) (x+ws[i]) (syms.push a) more (by omega)
    rw [Array.size_push] at size
    rw [meterSplitColumns,splitColumns,Array.getElem?_eq_getElem hi]
    simp only [eq, Nat.succ_mul n]
    refine ⟨result, ?_, ?_, ?_, post⟩
    · exact size.trans (by omega)
    · rw [Nat.add_comm (n * maxPacked L)]
      exact Nat.add_le_add fa.bytes bytes
    · have step : 1 + (b.height + 2 * packed ws[i] b.height) ≤ cutWork L :=
        Nat.add_le_add_left (Nat.add_le_add d.2.1 (Nat.mul_le_mul_left 2 d.bytes)) _
      rw [Nat.add_comm (n * cutWork L)]
      exact Nat.add_le_add step work

/-- Finish one Huffman class. Work also counts one dispatch, the width
fold and one slot per appended symbol via the cut dispatch. -/
structure CollectiveClassTrace where
  out : Except Error (Array Bitmap × Text.HuffState)
  bytes : Nat
  work : Nat

/-- Charge the collective call even for an empty width array. An area
error stops before reading BMSIZE. Noncollective classes bypass the fold. -/
def meterCollectiveClass (p : Params) (tb : HuffTables) (h : Nat) (ws : Array Nat)
    (syms : Array Bitmap) (s : Text.HuffState) : CollectiveClassTrace :=
  if p.collective then
    let w := sumWidths ws
    let base := 1 + ws.size
    match checkCollective p w h (s.br.bpos/8) with
    | .error e => ⟨.error e,0,base⟩
    | .ok () =>
      let t := meterHuffCollective tb w h s
      match t.out with
      | .error e => ⟨.error e,t.bytes,base+t.work⟩
      | .ok (b,u) =>
        let cuts := meterSplitColumns b ws 0 0 ws.size syms
        ⟨.ok (cuts.out,u), t.bytes+cuts.bytes,base+t.work+cuts.work⟩
  else ⟨.ok (syms,s),0,1⟩

/-- Size bound for the intermediate and all destination buffers. -/
def collectiveClassBytes (L : Limits) (count : Nat) :=
  L.maxPageArea + count * maxPacked L

/-- Work for an entire class, expressed in the available bytes, Huffman
table bounds and number of symbols in this class. -/
def collectiveClassWork (L : Limits) (extent N R count : Nat) :=
  1 + count + collectiveWork L.maxPageArea extent N R + count * cutWork L

/-- The complete Huffman finish operation includes the full class work on
success and all work up to rejection on failure. No height bound is needed
for an empty class. Future calls have the same input extent upper bound. -/
theorem collectiveClass_bound {L : Limits} {p : Params} (limits : p.limits = some L)
    {tb : HuffTables} {N P R : Nat} (ft : FastBound tb.bmSize N P R)
    (agg : Text.HuffTables) (h : Nat) (ws : Array Nat) (syms : Array Bitmap)
    (s : Text.HuffState) {extent : Nat} (he : s.br.stop - s.br.bpos / 8 ≤ extent)
    (cuts : CutSizes L h ws) (fits : ∀ a ∈ syms, Fits L a) :
    let m := meterCollectiveClass p tb h ws syms s
    m.out = finishClass p (huffSource p tb agg) h ws syms s ∧
    m.bytes ≤ collectiveClassBytes L ws.size ∧ m.work ≤ collectiveClassWork L extent N R ws.size ∧
    ∀ out u, m.out = .ok (out,u) →
      out.size = syms.size + (if p.collective then ws.size else 0) ∧
      (∀ a ∈ out, Fits L a) ∧ u.br.stop - u.br.bpos / 8 ≤ extent ∧ u.gr = s.gr ∧
      u.br.stop = s.br.stop ∧ u.br.data = s.br.data := by
  simp only [meterCollectiveClass, finishClass, huffSource, collectiveClassBytes, collectiveClassWork]
  split
  · cases hg : checkCollective p (sumWidths ws) h (s.br.bpos/8) with
    | error e =>
      exact ⟨rfl, Nat.zero_le _, by dsimp only; omega, fun _ _ ok => by cases ok⟩
    | ok v =>
      cases v
      have area : sumWidths ws * h ≤ L.maxPageArea := by
        simp only [checkCollective, limits, Limits.check_ok_iff, Limits.get] at hg
        exact hg
      obtain ⟨eq,bytes,work,post⟩ :=
        huffCollective_bound ft (sumWidths ws) h L.maxPageArea extent s area he
      dsimp only
      rw [← eq]
      cases hb : (meterHuffCollective tb (sumWidths ws) h s).out with
      | error =>
        exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, fun _ _ ok => by cases ok⟩
      | ok pair =>
        obtain ⟨b,u⟩ := pair
        obtain ⟨_,height,_,stop,data,gr,pos⟩ := post b u hb
        have shapes : CutSizes L b.height ws := by rw [height]; exact cuts
        obtain ⟨result,size,bound,cost,ok⟩ :=
          splitColumns_bound b ws shapes 0 0 ws.size syms fits (by omega)
        dsimp only
        refine ⟨by rw [result], Nat.add_le_add bytes bound,
          Nat.add_le_add (Nat.add_le_add_left work _) cost, ?_⟩
        intro out v success
        cases success
        exact ⟨size,ok,by omega,gr,stop,data⟩
  · refine ⟨rfl,Nat.zero_le _,by dsimp only; omega,?_⟩
    intro out u ok
    cases ok
    exact ⟨rfl,fits,he,rfl,rfl,rfl⟩

/-- A reference row can be requested only when there is a next row.
Thus an unbounded width at height zero cannot create a change array.
The sum of one width allowance per row is the guarded area. -/
theorem collective_changes {area : Nat} (b : Bitmap) (y : Nat)
    (ha : b.width * b.height ≤ area) (hy : y < b.height) :
    (changesOf b y).size ≤ b.width ∧ b.width ≤ area ∧
    (changesOf b y).size * b.height ≤ area := by
  obtain ⟨_,size,work⟩ := changesOf_bound b y
  have le := Nat.le_trans size work
  exact ⟨le, Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) ha,
    Nat.le_trans (Nat.mul_le_mul_right _ le) ha⟩

end JBIG2.Resources
