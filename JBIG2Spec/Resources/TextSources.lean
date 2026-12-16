import JBIG2Spec.Resources.TextStep
import JBIG2Spec.Resources.SymbolCodes
import JBIG2Spec.Resources.Refine

/-!
# Text source work (T.88 6.4, 6.5)

Arithmetic integer charges count decisions including the sign and the selected
suffix. A refinement counts validation and the row and pixel iterations of
`meteredRefine`. These iterations each admit at most one decision with at most
16 renormalization shifts. Huffman charges use the fast lookup and raw bit
meters, including attempted reads on error. RSIZE borrows a bounded byte slice.
-/

namespace JBIG2.Resources

open MQ (Dec)
open IntDecode
open Huffman (FastTable)

/-- Follow the selector and charge exactly the selected number of suffix bits. -/
def rangeReads (off : Nat) : List (Nat × UInt64) → Dec → UInt32 → Nat
  | [], _, _ => 0
  | [(n, _)], _, _ => n
  | (n, _) :: r :: rs, d, prev =>
    let (b, d) := d.decode (off + (prev % 512).toNat)
    (if b then rangeReads off (r :: rs) d (nextPrev prev b) else n) + 1

theorem rangeReads_trace (off : Nat) (sign : Bool) (rs : List (Nat × UInt64))
    (d : Dec) (prev : UInt32) :
    rangeReads off rs d prev ≤ rangeBudget rs ∧
    ∃ k, Decisions d (rangeReads off rs d prev) k (selectRange off sign rs d prev).2 := by
  induction rs generalizing d prev with
  | nil => exact ⟨Nat.le_refl _, 0, .done d⟩
  | cons r rs ih =>
    obtain ⟨n, base⟩ := r
    cases rs with
    | nil => exact ⟨Nat.le_refl _, readBits_trace off sign base n d prev 0⟩
    | cons r rs =>
      let i := off + (prev % 512).toNat
      let next := nextPrev prev (d.decode i).1
      simp only [selectRange, rangeBudget, rangeReads]
      split
      · obtain ⟨hl, _, tr⟩ := ih (d.decode i).2 next
        exact ⟨Nat.succ_le_succ (Nat.le_trans hl (Nat.le_max_right ..)), _, .more i tr⟩
      · obtain ⟨_, tr⟩ := readBits_trace off sign base n (d.decode i).2 next 0
        exact ⟨Nat.succ_le_succ (Nat.le_max_left ..), _, .more i tr⟩

def iaxReads (d : Dec) (off : Nat) : Nat :=
  let (sign, d) := d.decode (off + 1)
  rangeReads off ranges d (nextPrev 1 sign) + 1

theorem iaxReads_trace (d : Dec) (off : Nat) :
    iaxReads d off ≤ 38 ∧
    ∃ k, Decisions d (iaxReads d off) k (decodeIAx d off).2 ∧ k ≤ 608 := by
  obtain ⟨hl, _, tr⟩ := rangeReads_trace off (d.decode (off + 1)).1 ranges
    (d.decode (off + 1)).2 (nextPrev 1 (d.decode (off + 1)).1)
  have count : iaxReads d off ≤ 38 := Nat.succ_le_succ hl
  have t := Decisions.more (off + 1) tr
  exact ⟨count, _, t, Nat.le_trans t.bounds.2.1 (Nat.mul_le_mul_left 16 count)⟩

/-- One validation and only the loops reached on valid parameters. -/
def textRefineWork (rp : Refine.Params) : Nat :=
  match Refine.validate rp with
  | none => 1
  | some _ => 1 + bitmapTicks rp.width rp.height

variable {L : Limits} {rp : Refine.Params}

theorem textRefineWork_le (h : Dims L rp.width rp.height) :
    textRefineWork rp ≤ 1 + (L.maxPageArea + L.maxPageSide) := by
  unfold textRefineWork
  split
  · omega
  · exact Nat.add_le_add_left h.ticks.1 _

theorem textRefineWork_trace (d : Dec) (rp : Refine.Params) :
    match Refine.decode rp d with
    | none => textRefineWork rp = 1 ∧ Refine.validate rp = none
    | some out => textRefineWork rp = 1 + bitmapTicks rp.width rp.height ∧
      PackedRun (Bitmap.alloc rp.width rp.height false) d (bitmapTicks rp.width rp.height) out := by
  cases h : Refine.decode rp d with
  | none =>
    have bad := (refine_invalid rp d).mp h
    exact ⟨by rw [textRefineWork, bad], bad⟩
  | some out =>
    obtain ⟨_, _, hv, _, run, _⟩ := refine_metered h
    exact ⟨by rw [textRefineWork, hv], run⟩

def arithTextCharges (base len : Nat) : TextCharges Dec where
  int t d := iaxReads d (base + t.offset)
  symbolId _ := len
  refine rp _ := textRefineWork rp

def arithTextCap (L : Limits) : TextCap :=
  ⟨38, 63, 1 + (L.maxPageArea + L.maxPageSide)⟩

/-- Arbitrary context base and retained size, including a dictionary's
shared decoder. IAID's trace has exactly `len` decisions by `decodeIAID_trace`. -/
theorem arithText_contract (L : Limits) (base len size : Nat) (width : len ≤ 63) :
    TextContract L (Text.arithSource base len) (fun d => d.cx.size = size)
      (arithTextCharges base len) (arithTextCap L) where
  int t d hd := by
    refine ⟨(iaxReads_trace d (base + t.offset)).1, ?_⟩
    intro v d' ok
    simp only [Text.arithSource, Except.ok.injEq] at ok
    exact (congrArg (fun r => r.2.cx.size) ok.symm).trans ((decodeIAx_size ..).trans hd)
  symbolId d hd := by
    refine ⟨width, ?_⟩
    intro v d' ok
    simp only [Text.arithSource, Except.ok.injEq] at ok
    exact (congrArg (fun r => r.2.cx.size) ok.symm).trans ((decodeIAID_size ..).trans hd)
  refine rp d hd dims := by
    refine ⟨textRefineWork_le dims, ?_⟩
    intro b d' ok
    simp only [Text.arithSource] at ok
    split at ok
    · rename_i r eq
      cases ok
      obtain ⟨w, ht, _, _, _, cx, _⟩ := refine_fits dims eq
      exact ⟨w, ht, cx.trans hd⟩
    · cases ok

/-- One envelope covers both standard and custom tables. Symbol IDs have
their own line count and zero range length. -/
def textLines (L : Limits) := max 22 L.maxHuffmanLines

def TextTable (L : Limits) (ft : FastTable) : Prop :=
  FastBound ft (textLines L) 255 255

structure TextTables (L : Limits) (tb : Text.HuffTables) : Prop where
  fs : TextTable L tb.fs
  ds : TextTable L tb.ds
  dt : TextTable L tb.dt
  rdw : TextTable L tb.rdw
  rdh : TextTable L tb.rdh
  rdx : TextTable L tb.rdx
  rdy : TextTable L tb.rdy
  rsize : TextTable L tb.rsize
  symCodes : FastBound tb.symCodes L.maxSymbolsTotal 63 0

theorem FastBound.weaken {ft : FastTable} {n p r n' p' r' : Nat} (h : FastBound ft n p r)
    (hn : n ≤ n') (hp : p ≤ p') (hr : r ≤ r') : FastBound ft n' p' r' :=
  ⟨Nat.le_trans h.count hn, fun e he =>
    ⟨Nat.le_trans (h.fields e he).1 hp, Nat.le_trans (h.fields e he).2 hr⟩, h.width⟩

theorem TextTable.standard (L : Limits) {ft : FastTable} {n : Nat}
    (ok : Huffman.standardFast n = some ft) : TextTable L ft :=
  (standard_fast ok).weaken (Nat.le_max_left ..) (by decide) (by decide)

theorem TextTable.user {r s : Reader} {t : Spec.Huffman.Table} {ft : FastTable}
    (ok : Huffman.parseCodeTable L r = .ok (t, ft, s)) : TextTable L ft :=
  ((meteredCodeTable_eq L r).2.2.2 t ft s ok).2.2.weaken
    (Nat.le_max_right ..) (Nat.le_refl _) (Nat.le_refl _)

/-- A fixed buffer, segment endpoint and context size throughout one region. -/
def HuffRetained (data : ByteArray) (stop size : Nat) (st : Text.HuffState) : Prop :=
  st.br.data = data ∧ st.br.stop = stop ∧ st.gr.size = size

open Spec.Huffman (standardTables)

/-- The fixed dictionary tables satisfy the same obligations as externally
selected text tables. No lookup of a standard table is assumed. -/
theorem TextTables.aggregate {hd : SymbolDictHeader} {inputs : Array Bitmap} {off : Nat}
    (checked : SymbolDict.checkDict L hd inputs.size off = .ok ()) :
    TextTables L (SymbolDict.aggTables (SymbolDict.Params.ofHeader hd inputs (some L))) := by
  have fixed (i : Nat) (hi : i < standardTables.length) :
      TextTable L (FastTable.ofCoded
        ((Spec.Huffman.assignCodes standardTables[i]).getD [])) :=
    (meteredStandard_eq (List.getElem_mem hi)).2.2.weaken
      (Nat.le_max_left ..) (by decide) (by decide)
  exact ⟨fixed 5 (by decide), fixed 7 (by decide), fixed 10 (by decide),
    fixed 14 (by decide), fixed 14 (by decide), fixed 14 (by decide), fixed 14 (by decide),
    fixed 0 (by decide), (meteredAggCodes_eq checked).2.2⟩

/-- At most one refinement slice reaches INITDEC. Its endpoints are
recorded even when the refinement template is invalid. -/
structure HuffRefineMeter where
  out : Except Error (Bitmap × Text.HuffState)
  slice : Option (Nat × Nat)
  work : Nat

def meterHuffRefine (tb : Text.HuffTables) (rp : Refine.Params) (st : Text.HuffState) :
    HuffRefineMeter :=
  let m := meteredDecode tb.rsize st.br
  let w := m.1 + 1
  match m.2 with
  | .ok (some size, br) =>
    if size < 0 then ⟨.error (Error.malformed .text (br.bpos / 8) 0 7), none, w⟩ else
    let br := br.alignToByte
    let pos := br.bpos / 8
    let stop := pos + size.toNat
    if h : stop ≤ br.stop then
      let result := Refine.decode rp (Dec.init br.data pos stop st.gr)
      let out := match result with
        | some (b, d) =>
          Except.ok (b, (⟨{ br with bpos := 8 * stop, bpos_le := by omega }, d.cx⟩ : Text.HuffState))
        | none => .error (Error.malformed .text pos rp.grTemplate 4)
      ⟨out, some (pos, stop), w + 1 + textRefineWork rp⟩
    else ⟨.error (Error.truncated .text pos size.toNat (br.stop - pos)), none, w⟩
  | .ok (none, br) => ⟨.error (Error.malformed .text (br.bpos / 8) 13 1), none, w⟩
  | .error e => ⟨.error e, none, w⟩

variable {tb : Text.HuffTables} {data : ByteArray} {stop size : Nat} {st : Text.HuffState}

/-- RSIZE decode, guard, INITDEC, validation and the refinement loops. -/
def huffRefineCap (L : Limits) : Nat :=
  huffReadBudget (textLines L) 255 + 1 + 1 + (1 + (L.maxPageArea + L.maxPageSide))

theorem meterHuffRefine_eq (ht : TextTable L tb.rsize) (rp : Refine.Params)
    (st : Text.HuffState) :
    (meterHuffRefine tb rp st).out = Text.huffRefine tb rp st := by
  simp only [meterHuffRefine, (FastBound.decode ht st.br).1, Text.huffRefine]
  cases tb.rsize.decode st.br with
  | error => rfl
  | ok pair =>
    obtain ⟨v, br⟩ := pair
    cases v with
    | none => rfl
    | some v =>
      dsimp only
      split
      · rfl
      split <;> rfl

/-- Every attempted slice lies inside the original reader. Its upper endpoint
is the exact return position, independent of the MQ decoder's lookahead. -/
theorem meterHuffRefine_bounds (ht : TextTable L tb.rsize) (dims : Dims L rp.width rp.height)
    (hs : HuffRetained data stop size st) :
    let m := meterHuffRefine tb rp st
    m.work ≤ huffRefineCap L ∧
    (∀ a b, m.slice = some (a,b) → st.br.bpos ≤ 8*a ∧ a ≤ b ∧ b ≤ stop ∧
      b ≤ data.size ∧ (Dec.init data a b st.gr).cx.size = size) ∧
    ∀ ib s', m.out = .ok (ib,s') → ib.width = rp.width ∧ ib.height = rp.height ∧
      HuffRetained data stop size s' ∧ ∃ a b, m.slice = some (a,b) ∧ s'.br.bpos = 8*b := by
  obtain ⟨eq, cost, adv⟩ := FastBound.decode ht st.br
  have work := textRefineWork_le dims
  obtain ⟨hd, he, hc⟩ := hs
  simp only [meterHuffRefine, eq, huffRefineCap]
  split
  · rename_i n br read
    obtain ⟨d, e, _, start, _⟩ := adv _ _ read
    split
    · exact ⟨by dsimp only; omega, (fun _ _ h => by cases h), fun _ _ h => by cases h⟩
    split
    · rename_i bound
      have d' : br.alignToByte.data = data := d.trans hd
      have e' : br.alignToByte.stop = stop := e.trans he
      refine ⟨by dsimp only; omega, ?_, ?_⟩
      · intro a b h
        cases h
        have pos : st.br.bpos ≤ 8 * (br.alignToByte.bpos / 8) := by
          simp only [BitReader.alignToByte]
          omega
        have lim := br.alignToByte.stop_le
        rw [d'] at lim
        rw [init_cx]
        exact ⟨pos, Nat.le_add_right .., Nat.le_trans bound (Nat.le_of_eq e'), Nat.le_trans bound lim, hc⟩
      · intro ib s' ok
        dsimp only at ok
        split at ok
        · rename_i b dec run
          cases ok
          obtain ⟨w, ht', _, _, _, ctx, _⟩ := refine_fits dims run
          rw [init_cx] at ctx
          exact ⟨w, ht', ⟨d', e', ctx.trans hc⟩, _, _, rfl, rfl⟩
        · cases ok
    · exact ⟨by dsimp only; omega, (fun _ _ h => by cases h), fun _ _ h => by cases h⟩
  · exact ⟨by dsimp only; omega, (fun _ _ h => by cases h), fun _ _ h => by cases h⟩
  · exact ⟨by dsimp only; omega, (fun _ _ h => by cases h), fun _ _ h => by cases h⟩

/-- Fast decoding preserves the borrowed reader and contexts on return.
The lookup bound covers the error branch as well. -/
theorem HuffRetained.int {ft : FastTable} (hs : HuffRetained data stop size st)
    (ht : TextTable L ft) :
    (meteredDecode ft st.br).1 ≤ huffReadBudget (textLines L) 255 ∧
    ∀ v s', Text.huffInt ft st = .ok (v,s') → HuffRetained data stop size s' := by
  obtain ⟨_, cost, adv⟩ := FastBound.decode ht st.br
  refine ⟨cost, ?_⟩
  intro v s' ok
  unfold Text.huffInt at ok
  split at ok
  · rename_i _ _ eq
    obtain ⟨d, e, _⟩ := adv _ _ eq
    cases ok
    exact ⟨d.trans hs.1, e.trans hs.2.1, hs.2.2⟩
  · cases ok

theorem HuffRetained.raw (hs : HuffRetained data stop size st) (L : Limits)
    {n : Nat} (hn : n ≤ 3) :
    (meteredRead st.br 0 n).1 ≤ huffReadBudget (textLines L) 255 ∧
    ∀ v s', Text.rawInt n st = .ok (v,s') → HuffRetained data stop size s' := by
  refine ⟨Nat.le_trans (meteredRead_eq st.br n).2 (by unfold huffReadBudget; omega), ?_⟩
  intro v s' ok
  unfold Text.rawInt at ok
  split at ok
  · rename_i _ _ eq
    obtain ⟨_, _, _, d, e, _⟩ := Spec.HuffmanEquiv.readBits_spec eq
    cases ok
    exact ⟨d.trans hs.1, e.trans hs.2.1, hs.2.2⟩
  · cases ok

def huffTextCharges (p : Text.Params) (tb : Text.HuffTables) : TextCharges Text.HuffState where
  int t st :=
    match t with
    | .iadt => (meteredDecode tb.dt st.br).1
    | .iafs => (meteredDecode tb.fs st.br).1
    | .iads => (meteredDecode tb.ds st.br).1
    | .iait => (meteredRead st.br 0 p.logStrips).1
    | .iari => (meteredRead st.br 0 1).1
    | .iardw => (meteredDecode tb.rdw st.br).1
    | .iardh => (meteredDecode tb.rdh st.br).1
    | .iardx => (meteredDecode tb.rdx st.br).1
    | .iardy => (meteredDecode tb.rdy st.br).1
    | _ => 1
  symbolId st := (meteredDecode tb.symCodes st.br).1
  refine rp st := (meterHuffRefine tb rp st).work

def huffTextCap (L : Limits) : TextCap :=
  ⟨huffReadBudget (textLines L) 255, huffReadBudget L.maxSymbolsTotal 0, huffRefineCap L⟩

theorem huffText_contract {p : Text.Params} (ht : TextTables L tb)
    (strips : p.logStrips ≤ 3) (data : ByteArray) (stop size : Nat) :
    TextContract L (Text.huffSource p tb) (HuffRetained data stop size)
      (huffTextCharges p tb) (huffTextCap L) where
  int t st hs := by
    cases t with
    | iadt => exact hs.int ht.dt
    | iafs => exact hs.int ht.fs
    | iads => exact hs.int ht.ds
    | iait => exact hs.raw L strips
    | iari => exact hs.raw L (n := 1) (by decide)
    | iardw => exact hs.int ht.rdw
    | iardh => exact hs.int ht.rdh
    | iardx => exact hs.int ht.rdx
    | iardy => exact hs.int ht.rdy
    | _ =>
      exact ⟨by change 1 ≤ huffReadBudget (textLines L) 255; unfold huffReadBudget; omega,
        fun _ _ eq => by cases eq⟩
  symbolId st hs := by
    obtain ⟨_, cost, adv⟩ := ht.symCodes.decode st.br
    refine ⟨cost, ?_⟩
    intro id s' ok
    simp only [Text.huffSource] at ok
    split at ok
    · rename_i v br read
      obtain ⟨d,e,_⟩ := adv _ _ read
      split at ok
      · cases ok
      · cases ok
        exact ⟨d.trans hs.1, e.trans hs.2.1, hs.2.2⟩
    · cases ok
    · cases ok
  refine rp st hs dims := by
    obtain ⟨cost, _, post⟩ := meterHuffRefine_bounds ht.rsize dims hs
    refine ⟨cost, ?_⟩
    intro b s' ok
    obtain ⟨w, h, retained, _⟩ := post b s' (by rw [meterHuffRefine_eq ht.rsize]; exact ok)
    exact ⟨w, h, retained⟩

/-- Logical entries, numeric and coded list nodes, and prefix bits. -/
def fastCells (ft : FastTable) : Nat :=
  ft.entries.size + ft.nums.length + ft.codes.length + codeStorage ft.codes

theorem FastBound.cells {ft : FastTable} {n p r : Nat} (h : FastBound ft n p r) :
    fastCells ft ≤ 4096 + n + n + p * n :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.storage.1 h.storage.2.1) h.count) h.bits

def textTableCells (tb : Text.HuffTables) : Nat :=
  fastCells tb.fs + fastCells tb.ds + fastCells tb.dt + fastCells tb.rdw +
  fastCells tb.rdh + fastCells tb.rdx + fastCells tb.rdy + fastCells tb.rsize +
  fastCells tb.symCodes

/-- Includes all nine references even if several point to the same table. -/
theorem TextTables.storage (ht : TextTables L tb) :
    textTableCells tb ≤ 8 * (4096 + 257 * textLines L) + 4096 + 65 * L.maxSymbolsTotal := by
  have val {ft : FastTable} (h : TextTable L ft) :
      fastCells ft ≤ 4096 + 257 * textLines L := by
    have := FastBound.cells h
    omega
  have := val ht.fs
  have := val ht.ds
  have := val ht.dt
  have := val ht.rdw
  have := val ht.rdh
  have := val ht.rdx
  have := val ht.rdy
  have := val ht.rsize
  have := ht.symCodes.cells
  unfold textTableCells
  omega

end JBIG2.Resources
