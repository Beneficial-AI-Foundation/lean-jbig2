import JBIG2.IntDecode
import JBIG2Spec.MQEquiv

/-!
# C3, fast = spec: the fast integer decoders equal the Annex A procedures

Plan.md §4 (C3, last clause: "the fast integer decoder equals the spec"), §5.1, §5.2
"Arithmetic coder and integers"; T.88 Annex A (A.2 `IAx` procedures, Figure A.1, Table A.1;
A.3 `IAID`), Annex E (the MQ decoder underneath). Secondary-source caveat of
`JBIG2Spec/IntCode.lean` applies (the procedures were read from SerenityOS, jbig2dec and
hayro-jbig2).

The fast decoders `JBIG2.IntDecode.decodeIAx d off` and `decodeIAID d off len` keep the
contexts of every procedure in **one** context array `d.cx`, procedure by procedure at fixed
offsets (`IntDecode.IAxKind.offset`, `IntDecode.iaidOffset`). The spec decoders `JBIG2.Spec.IntCode.decodeIAx` and
`decodeIAID` run the decision trees `iaxProc` / `iaidProc len` with the spec MQ decoder and a
context list of their own. The proof:

* `Regs start d s` — C2's register relation (`MQEquiv.Sim`) plus the `DECODE` invariant
  `0x8000 ≤ A < 0x10000`;
* `SliceRel cx off cxs` — the slice `[off, off + cxs.length)` of the packed array `cx` stands
  for the spec list `cxs` (`stateOf` of each byte);
* `Frame off n cx cx'` — `cx'` has the size of `cx` and agrees with it outside
  `[off, off + n)`.

`decode_slice` is one decision: fast `decode` at `off + k` and spec `decode` at `k` of the
slice return the same bit, and the three relations carry over. It is derived from C2's
`decode_sim` on the full array (spec list `cxOf d.cx`) and `decode_local` (spec `DECODE`
reads and writes only its own context, `decodeAt`). `run_slice` lifts it to any decision
tree whose contexts stay in the slice (`Proc.Asks`). `decodeIAx_eq_run` and
`decodeIAID_eq_run` show that the fast decoders, with their `UInt32`/`UInt64` arithmetic, *are*
the spec trees run on the fast MQ decoder (`fastStep off`), the latter for `len ≤ 63`.

Headlines: `c3_iax_fast_eq`, `c3_iaid_fast_eq` (one procedure on a slice, frame included),
`sliceRel_frame` (a procedure keeps every disjoint slice related), and for the standard
layout of a text region or symbol dictionary — the thirteen `IAx` sets and the `IAID` set
on one stream — `c3_iax_layout`, `c3_iaid_layout` (one call, `LayoutRel` preserved),
`c3_interleaved_rel` (any sequence of calls from related states) and `c3_interleaved` (any
sequence of calls from fresh contexts on a segment equals the spec procedures run on
separate fresh context lists sharing one MQ register state). `c3_decodeIntsFresh` /
`c3_decodeIdsFresh` are the single-procedure batch forms (`decodeIntsFresh data k =
Spec.IntCode.decodeIntsFresh data.toList k`, the latter for `len ≤ 63`).

Phase 5 use: start a region with `layoutRel_init` (or `regs_init` + `sliceRel_fresh` for a
larger array with generic/refinement contexts after `intContextsSize len`), then apply
`call_layout` per call; a non-integer decision in between (generic, refinement) is handled
with `decode_slice`/`run_slice` on its own slice and `sliceRel_frame` for the integer slices.
-/

namespace JBIG2.Spec.IntCodeEquiv

open JBIG2 JBIG2.MQ JBIG2.Spec.MQTable JBIG2.Spec.MQEquiv JBIG2.Spec.IntCode

/-! ## Relations -/

/-- Registers of the fast decoder `d` stand for the spec state `s` (C2's `Sim`), and `A` lies
in `[0x8000, 0x10000)` (the invariant between decisions). -/
structure Regs (start : Nat) (d : Dec) (s : Spec.MQ.State) : Prop where
  /-- Registers, pointer and data. -/
  sim : Sim start d s
  /-- `A ≥ 0x8000`. -/
  aLo : 0x8000 ≤ s.A
  /-- `A < 0x10000`. -/
  aHi : s.A < 0x10000

/-- The slice `[off, off + cxs.length)` of the packed context array `cx` stands for the spec
context list `cxs` of one procedure. -/
def SliceRel (cx : ByteArray) (off : Nat) (cxs : Spec.MQ.Contexts) : Prop :=
  off + cxs.length ≤ cx.size ∧ ∀ k < cxs.length, stateOf (ctxGet cx (off + k)) = cxs.get k

/-- `cx'` has the size of `cx` and the same context bytes outside `[off, off + n)`. -/
def Frame (off n : Nat) (cx cx' : ByteArray) : Prop :=
  cx'.size = cx.size ∧ ∀ j, (j < off ∨ off + n ≤ j) → ctxGet cx' j = ctxGet cx j

/-- `Frame` is reflexive. -/
theorem Frame.refl (off n : Nat) (cx : ByteArray) : Frame off n cx cx :=
  ⟨rfl, fun _ _ => rfl⟩

/-- `Frame` is transitive. -/
theorem Frame.trans {off n : Nat} {a b c : ByteArray} (h1 : Frame off n a b)
    (h2 : Frame off n b c) : Frame off n a c :=
  ⟨h2.1.trans h1.1, fun j hj => (h2.2 j hj).trans (h1.2 j hj)⟩

/-- **Frame lemma.** If a run changed `cx` only inside `[off, off + n)`, every slice disjoint
from that window is still related to the same spec list. -/
theorem sliceRel_frame {off n off' : Nat} {cx cx' : ByteArray} {cxs : Spec.MQ.Contexts}
    (hf : Frame off n cx cx') (hs : SliceRel cx off' cxs)
    (hd : off' + cxs.length ≤ off ∨ off + n ≤ off') : SliceRel cx' off' cxs := by
  refine ⟨by rw [hf.1]; exact hs.1, fun k hk => ?_⟩
  rw [hf.2 (off' + k) (by omega)]
  exact hs.2 k hk

/-! ## Spec `DECODE` is local in its context -/

/-- `DECODE` (Figure E.15) on one context state: the decision, the new registers and the new
state of the context. -/
def decodeAt (s : Spec.MQ.State) (st : Spec.MQ.CxState) :
    Bool × Spec.MQ.State × Spec.MQ.CxState :=
  let qe := (Spec.MQ.qeAt st.index).qe
  let A := (s.A - qe) % 0x10000
  if s.chigh < qe then
    let (d, A, st) := Spec.MQ.lpsExchange A st
    (d, Spec.MQ.renormd { s with A }, st)
  else
    let C := (s.chigh - qe) * 0x10000 + s.C % 0x10000
    let s := { s with A, C }
    if Spec.MQ.bit15 A then
      (st.mps, s, st)
    else
      let (d, st) := Spec.MQ.mpsExchange A st
      (d, Spec.MQ.renormd s, st)

/-- Writing back the state just read changes nothing. -/
theorem put_get_self (cxs : Spec.MQ.Contexts) (i : Nat) : cxs.put i (cxs.get i) = cxs := by
  by_cases h : i < cxs.length
  · simp [Spec.MQ.Contexts.put, Spec.MQ.Contexts.get, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h]
  · exact Spec.MQ.Contexts.put_of_length_le _ _ _ (by omega)

/-- Spec `DECODE` in context `i` reads only `cxs.get i` and writes only context `i`. -/
theorem decode_local (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts) (i : Nat) :
    Spec.MQ.decode s cxs i =
      ((decodeAt s (cxs.get i)).1, (decodeAt s (cxs.get i)).2.1,
        cxs.put i (decodeAt s (cxs.get i)).2.2) := by
  unfold Spec.MQ.decode decodeAt
  simp only
  split
  · rfl
  · split
    · simp only [put_get_self]
    · rfl

/-! ## The fast `DECODE` writes only its own context -/

private theorem renormS_cx (d : Dec) (i : Nat) (ns : UInt8) (bit : Bool) :
    ∀ (n : Nat) (a c ct : UInt32) (pos : Nat),
      (Dec.renormS d i ns bit n a c ct pos).cx = ctxSet d.cx i ns
  | 0, _, _, _, _ => rfl
  | n + 1, a, c, ct, pos => by
    simp only [Dec.renormS]
    split
    · split
      · rfl
      · exact renormS_cx d i ns bit n _ _ _ _
    · split
      · rfl
      · exact renormS_cx d i ns bit n _ _ _ _

/-- The fast `DECODE` in context `i` writes one byte at `i` and nothing else. -/
theorem decode_cx (d : Dec) (i : Nat) : ∃ ns, (d.decode i).2.cx = ctxSet d.cx i ns := by
  simp only [Dec.decode, Dec.step]
  split
  · exact ⟨ctxGet d.cx i, (MQEquiv.ctxSet_ctxGet _ _).symm⟩
  · exact ⟨_, renormS_cx _ _ _ _ _ _ _ _ _⟩

/-! ## One decision on a slice -/

/-- The spec context list a packed array stands for (index by index). -/
def cxOf (cx : ByteArray) : Spec.MQ.Contexts :=
  (List.range cx.size).map fun k => stateOf (ctxGet cx k)

/-- Every array is related (C2's `CxRel`) to its `cxOf`. -/
theorem cxRel_cxOf (cx : ByteArray) : CxRel cx (cxOf cx) := by
  refine ⟨by simp [cxOf], fun k => ?_⟩
  simp only [cxOf, Spec.MQ.Contexts.get, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < cx.size
  · simp [hk]
  · have hn : (List.range cx.size)[k]? = none := List.getElem?_eq_none (by simp; omega)
    rw [hn]
    unfold ctxGet
    simp only [hk, ↓reduceDIte]
    rfl

/-- **One decision on a slice.** Fast `DECODE` at `off + k` and spec `DECODE` at `k` of the
procedure's own list return the same decision; registers, the slice and (as a frame) the
rest of the array stay related. -/
theorem decode_slice {start off k : Nat} {d : Dec} {s : Spec.MQ.State}
    {cxs : Spec.MQ.Contexts} (hr : Regs start d s) (hs : SliceRel d.cx off cxs)
    (hk : k < cxs.length) :
    (d.decode (off + k)).1 = (Spec.MQ.decode s cxs k).1 ∧
    Regs start (d.decode (off + k)).2 (Spec.MQ.decode s cxs k).2.1 ∧
    SliceRel (d.decode (off + k)).2.cx off (Spec.MQ.decode s cxs k).2.2 ∧
    Frame off cxs.length d.cx (d.decode (off + k)).2.cx := by
  have hR : Rel start d s (cxOf d.cx) := ⟨hr.sim, cxRel_cxOf d.cx, hr.aLo, hr.aHi⟩
  obtain ⟨e1, h1⟩ := decode_sim hR (off + k)
  have hget : (cxOf d.cx).get (off + k) = cxs.get k := by
    rw [← (cxRel_cxOf d.cx).2]; exact hs.2 k hk
  have hG := decode_local s (cxOf d.cx) (off + k)
  have hL := decode_local s cxs k
  rw [hget] at hG
  rw [hG] at e1 h1
  rw [hL]
  obtain ⟨ns, hns⟩ := decode_cx d (off + k)
  have hfr : Frame off cxs.length d.cx (d.decode (off + k)).2.cx := by
    refine ⟨by rw [hns, ctxSet_size], fun j hj => ?_⟩
    rw [hns, ctxGet_ctxSet]
    have : ¬ (off + k = j ∧ off + k < d.cx.size) := by omega
    simp only [this, ite_false]
  refine ⟨e1, ⟨h1.sim, h1.aLo, h1.aHi⟩, ⟨?_, fun k' hk' => ?_⟩, hfr⟩
  · rw [hfr.1, Spec.MQ.Contexts.put_length]; exact hs.1
  · rw [Spec.MQ.Contexts.put_length] at hk'
    have hc := h1.cx.2 (off + k')
    rw [hc, contexts_get_put, contexts_get_put]
    have hlen : (cxOf d.cx).length = d.cx.size := by simp [cxOf]
    have hs1 := hs.1
    by_cases hkk : k = k'
    · subst hkk
      simp [hk, hlen, show off + k < d.cx.size by omega]
    · have n1 : ¬ (off + k = off + k' ∧ off + k < (cxOf d.cx).length) := by omega
      have n2 : ¬ (k = k' ∧ k < cxs.length) := by omega
      simp only [n1, n2, ite_false]
      rw [← (cxRel_cxOf d.cx).2]
      exact hs.2 k' hk'

/-! ## Decision trees on a slice -/

/-- The fast MQ decoder as a decision source for a procedure whose contexts start at `off`:
context `k` of the tree is context `off + k` of the array. -/
def fastStep (off : Nat) (d : Dec) (k : Nat) : Bool × Dec := d.decode (off + k)

/-- **A procedure on a slice.** Running a decision tree that asks only for contexts below the
length of its list on the fast decoder (contexts at `off + k`) and on the spec decoder (its
own list) gives the same result, related registers, a related slice, the same list length,
and leaves the array unchanged outside the slice. -/
theorem run_slice {α : Type} {start off : Nat} :
    ∀ (p : Proc α) (d : Dec) (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts),
      Regs start d s → SliceRel d.cx off cxs → p.Asks (· < cxs.length) →
      (p.run (fastStep off) d).1 = (p.run mqStep (s, cxs)).1 ∧
      Regs start (p.run (fastStep off) d).2 (p.run mqStep (s, cxs)).2.1 ∧
      SliceRel (p.run (fastStep off) d).2.cx off (p.run mqStep (s, cxs)).2.2 ∧
      (p.run mqStep (s, cxs)).2.2.length = cxs.length ∧
      Frame off cxs.length d.cx (p.run (fastStep off) d).2.cx
  | .done _, _, _, _, hr, hs, _ => ⟨rfl, hr, hs, rfl, Frame.refl _ _ _⟩
  | .ask cx k, d, s, cxs, hr, hs, hp => by
    obtain ⟨e1, r1, s1, f1⟩ := decode_slice hr hs hp.1
    have hlen := Spec.MQ.decode_length s cxs cx
    simp only [Proc.run, fastStep, mqStep]
    generalize d.decode (off + cx) = D at e1 r1 s1 f1
    generalize Spec.MQ.decode s cxs cx = E at e1 r1 s1 hlen
    obtain ⟨b, d'⟩ := D
    obtain ⟨b', s', c'⟩ := E
    simp only at e1 r1 s1 f1 hlen
    subst e1
    have hp' : (k b).Asks (· < c'.length) := by rw [hlen]; exact hp.2 b
    obtain ⟨i1, i2, i3, i4, i5⟩ := run_slice (k b) d' s' c' r1 s1 hp'
    rw [hlen] at i4 i5
    exact ⟨i1, i2, i3, i4, f1.trans i5⟩

/-- Running a sequential composition. -/
theorem run_bind {α β σ : Type} (step : σ → Nat → Bool × σ) (f : α → Proc β) :
    ∀ (p : Proc α) (s : σ),
      (p.bind f).run step s = (f (p.run step s).1).run step (p.run step s).2
  | .done _, _ => rfl
  | .ask cx k, s => by
    simp only [Proc.bind, Proc.run]
    exact run_bind step f (k (step s cx).1) (step s cx).2

/-! ## The fast `IAx` decoder is the spec tree run on the fast MQ decoder -/

private theorem iaxResult_eq (sign : Bool) (m : UInt64) :
    IntDecode.iaxResult sign m = Spec.IntCode.iaxResult sign m.toNat := by
  have e : (m == 0) = decide (m.toNat = 0) := by
    by_cases h : m = 0
    · subst h; rfl
    · have : m.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp (by simpa using h'))
      simp [h, this]
  unfold IntDecode.iaxResult Spec.IntCode.iaxResult
  rw [e]
  cases sign <;> simp

private theorem maxMagnitude_lt : maxMagnitude + 1 < 2 ^ 64 := by decide

private theorem mod512 (p : UInt32) : (p % 512).toNat = p.toNat % 512 := by
  rw [UInt32.toNat_mod]; rfl

private theorem acc_step (acc : UInt64) (b : Bool) (h : acc.toNat * 2 + 1 < 2 ^ 64) :
    (acc * 2 + if b then 1 else 0).toNat = acc.toNat * 2 + b.toNat := by
  have hb : (if b then (1 : UInt64) else 0).toNat = b.toNat := by cases b <;> rfl
  rw [UInt64.toNat_add, UInt64.toNat_mul, hb]
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have : b.toNat ≤ 1 := Bool.toNat_le b
  rw [h2, Nat.mod_eq_of_lt (a := acc.toNat * 2) (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem readBits_eq (off : Nat) (sign : Bool) (base : UInt64) :
    ∀ (n : Nat) (d : Dec) (prev : UInt32) (acc : UInt64), prev.toNat < 512 →
      base.toNat + (acc.toNat + 1) * 2 ^ n ≤ maxMagnitude + 1 →
      IntDecode.readBits off sign base n d prev acc =
        ((Spec.IntCode.readBits n prev.toNat acc.toNat).bind fun x =>
          Proc.done (Spec.IntCode.iaxResult sign (base.toNat + x.1))).run (fastStep off) d
  | 0, d, prev, acc, _, hb => by
    have hml := maxMagnitude_lt
    simp only [IntDecode.readBits, Spec.IntCode.readBits, Proc.bind, Proc.run, iaxResult_eq]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp at hb; omega)]
  | n + 1, d, prev, acc, hp, hb => by
    have hml := maxMagnitude_lt
    have hpw : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : (acc.toNat + 1) * 2 ^ (n + 1) = (acc.toNat * 2 + 2) * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    rw [e] at hb
    have h1 : (acc.toNat * 2 + 2) * 1 ≤ (acc.toNat * 2 + 2) * 2 ^ n := Nat.mul_le_mul_left _ hpw
    simp only [IntDecode.readBits, Spec.IntCode.readBits, Proc.bind, Proc.run, fastStep, mod512]
    generalize d.decode (off + prev.toNat % 512) = D
    obtain ⟨b, d'⟩ := D
    simp only
    rw [readBits_eq off sign base n d' _ _ (IntDecode.nextPrev_lt prev b hp),
      IntDecode.nextPrev_toNat prev b hp, acc_step acc b (by omega)]
    rw [acc_step acc b (by omega)]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    have : (acc.toNat * 2 + b.toNat + 1) * 2 ^ n ≤ (acc.toNat * 2 + 2) * 2 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- The continuation of `iaxProc` after the range prefix. -/
private def iaxTail (sign : Bool) (x : (Nat × Nat) × Nat) : Proc (Option Int) :=
  (Spec.IntCode.readBits x.1.1 x.2 0).bind fun y =>
    Proc.done (Spec.IntCode.iaxResult sign (x.1.2 + y.1))

private theorem selectRange_eq (off : Nat) (sign : Bool) :
    ∀ (l : List (Nat × UInt64)) (d : Dec) (prev : UInt32), prev.toNat < 512 →
      (∀ r ∈ l, r.2.toNat + 2 ^ r.1 ≤ maxMagnitude + 1) →
      IntDecode.selectRange off sign l d prev =
        ((Spec.IntCode.selectRange prev.toNat (l.map fun r => (r.1, r.2.toNat))).bind
          (iaxTail sign)).run (fastStep off) d
  | [], d, prev, _, _ => by
    simp only [IntDecode.selectRange, Spec.IntCode.selectRange, List.map_nil, Proc.bind,
      iaxTail, Spec.IntCode.readBits, Proc.run, iaxResult_eq]
    rfl
  | [(n, base)], d, prev, hp, hl => by
    have := hl (n, base) (by simp)
    simp only [IntDecode.selectRange, Spec.IntCode.selectRange, List.map_cons, List.map_nil,
      Proc.bind, iaxTail]
    exact readBits_eq off sign base n d prev 0 hp (by simpa using this)
  | (n, base) :: r' :: rs, d, prev, hp, hl => by
    simp only [List.map_cons]
    rw [IntDecode.selectRange, Spec.IntCode.selectRange]
    simp only [Proc.bind, Proc.run, fastStep, mod512]
    have key : ∀ (b : Bool) (d' : Dec),
        (if b = true then IntDecode.selectRange off sign (r' :: rs) d' (IntDecode.nextPrev prev b)
          else IntDecode.readBits off sign base n d' (IntDecode.nextPrev prev b) 0) =
        Proc.run (fastStep off)
          ((if b = true then
              Spec.IntCode.selectRange (Spec.IntCode.nextPrev prev.toNat b)
                ((r'.fst, r'.snd.toNat) :: List.map (fun r => (r.fst, r.snd.toNat)) rs)
            else Proc.done ((n, base.toNat), Spec.IntCode.nextPrev prev.toNat b)).bind
            (iaxTail sign)) d' := by
      intro b d'
      cases b with
      | true =>
        simp only [↓reduceIte]
        rw [← IntDecode.nextPrev_toNat prev true hp]
        exact selectRange_eq off sign (r' :: rs) d' _ (IntDecode.nextPrev_lt prev true hp)
          (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      | false =>
        have := hl (n, base) (by simp)
        simp only [Bool.false_eq_true, ↓reduceIte, Proc.bind, iaxTail]
        rw [← IntDecode.nextPrev_toNat prev false hp]
        exact readBits_eq off sign base n d' _ 0 (IntDecode.nextPrev_lt prev false hp)
          (by simpa using this)
    exact key (d.decode (off + prev.toNat % 512)).1 (d.decode (off + prev.toNat % 512)).2

/-- **The fast `IAx` decoder is the `IAx` tree.** For every decoder state and offset,
`decodeIAx d off` (with its `UInt32` `PREV` and `UInt64` value arithmetic) is the spec
decision tree `iaxProc` run on the fast MQ decoder with contexts at `off + k`. -/
theorem decodeIAx_eq_run (d : Dec) (off : Nat) :
    IntDecode.decodeIAx d off = iaxProc.run (fastStep off) d := by
  unfold IntDecode.decodeIAx iaxProc Spec.IntCode.readBit
  simp only [Proc.bind, Proc.run, fastStep]
  generalize d.decode (off + 1) = D
  obtain ⟨sign, d'⟩ := D
  simp only
  have h1 : (1 : UInt32).toNat < 512 := by decide
  rw [selectRange_eq off sign IntDecode.ranges d' _ (IntDecode.nextPrev_lt 1 sign h1)
    (by decide), IntDecode.ranges_eq, IntDecode.nextPrev_toNat 1 sign h1]
  rfl

/-! ## The fast `IAID` decoder is the spec tree run on the fast MQ decoder (`len ≤ 63`) -/

private theorem iaidLoop_eq (off : Nat) :
    ∀ (n : Nat) (d : Dec) (prev : UInt64), (prev.toNat + 1) * 2 ^ n ≤ 2 ^ 64 →
      (IntDecode.iaidLoop off n d prev).1.toNat =
          ((Spec.IntCode.iaidBits n prev.toNat).run (fastStep off) d).1 ∧
        (IntDecode.iaidLoop off n d prev).2 =
          ((Spec.IntCode.iaidBits n prev.toNat).run (fastStep off) d).2
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, d, prev, hb => by
    have hpw : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : (prev.toNat + 1) * 2 ^ (n + 1) = (prev.toNat * 2 + 2) * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    rw [e] at hb
    have h1 : (prev.toNat * 2 + 2) * 1 ≤ (prev.toNat * 2 + 2) * 2 ^ n :=
      Nat.mul_le_mul_left _ hpw
    have key : ∀ (b : Bool) (d' : Dec),
        (IntDecode.iaidLoop off n d' (prev * 2 + if b then 1 else 0)).1.toNat =
            ((Spec.IntCode.iaidBits n (prev.toNat * 2 + b.toNat)).run (fastStep off) d').1 ∧
          (IntDecode.iaidLoop off n d' (prev * 2 + if b then 1 else 0)).2 =
            ((Spec.IntCode.iaidBits n (prev.toNat * 2 + b.toNat)).run (fastStep off) d').2 := by
      intro b d'
      have hs := acc_step prev b (by omega)
      rw [← hs]
      refine iaidLoop_eq off n d' _ ?_
      rw [hs]
      have : b.toNat ≤ 1 := Bool.toNat_le b
      have : (prev.toNat * 2 + b.toNat + 1) * 2 ^ n ≤ (prev.toNat * 2 + 2) * 2 ^ n :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    simp only [IntDecode.iaidLoop, Spec.IntCode.iaidBits, Proc.run, fastStep]
    exact key (d.decode (off + prev.toNat)).1 (d.decode (off + prev.toNat)).2

private theorem iaidBits_leaves :
    ∀ (n prev : Nat), (Spec.IntCode.iaidBits n prev).Leaves
      (fun r => prev * 2 ^ n ≤ r ∧ r < (prev + 1) * 2 ^ n)
  | 0, prev => by simp [Spec.IntCode.iaidBits, Proc.Leaves]
  | n + 1, prev => fun d => by
    have ih := iaidBits_leaves n (prev * 2 + d.toNat)
    refine Proc.leaves_mono (fun r hr => ?_) _ ih
    have hb : d.toNat ≤ 1 := Bool.toNat_le d
    have e1 : prev * 2 ^ (n + 1) = (prev * 2) * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
    have e2 : (prev + 1) * 2 ^ (n + 1) = (prev * 2 + 2) * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    rw [e1, e2]
    have h1 : (prev * 2) * 2 ^ n ≤ (prev * 2 + d.toNat) * 2 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (prev * 2 + d.toNat + 1) * 2 ^ n ≤ (prev * 2 + 2) * 2 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private theorem and_idMask (x : UInt64) (len : Nat) (hl : len < 64) :
    (x &&& IntDecode.idMask len).toNat = x.toNat % 2 ^ len := by
  have hs : ((1 : UInt64) <<< len.toUInt64).toNat = 2 ^ len := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat']
    have h1 : len % 2 ^ 64 = len := Nat.mod_eq_of_lt (by omega)
    have h2 : len % 64 = len := Nat.mod_eq_of_lt hl
    have h3 : (1 : UInt64).toNat = 1 := rfl
    rw [h1, h2, h3, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hl)
  have hm : (IntDecode.idMask len).toNat = 2 ^ len - 1 := by
    unfold IntDecode.idMask
    have hle : (1 : UInt64) ≤ (1 : UInt64) <<< len.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, hs]; exact Nat.one_le_two_pow
    rw [UInt64.toNat_sub_of_le _ _ hle, hs]
    rfl
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

/-- **The fast `IAID` decoder is the `IAID` tree** for code lengths `len ≤ 63`: for every
decoder state and offset, `decodeIAID d off len` (with its `UInt64` `PREV` and mask) is the
spec decision tree `iaidProc len` run on the fast MQ decoder with contexts at `off + k`. -/
theorem decodeIAID_eq_run (d : Dec) (off len : Nat) (hlen : len ≤ 63) :
    IntDecode.decodeIAID d off len = (iaidProc len).run (fastStep off) d := by
  unfold IntDecode.decodeIAID iaidProc
  rw [run_bind]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hb : ((1 : UInt64).toNat + 1) * 2 ^ len ≤ 2 ^ 64 := by
    rw [h1]
    have : 2 ^ len ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hlen
    omega
  obtain ⟨e1, e2⟩ := iaidLoop_eq off len d 1 hb
  rw [h1] at e1 e2
  have hr := Proc.run_leaves (fastStep off) _ (Spec.IntCode.iaidBits len 1) d
    (iaidBits_leaves len 1)
  generalize IntDecode.iaidLoop off len d 1 = F at e1 e2
  generalize (Spec.IntCode.iaidBits len 1).run (fastStep off) d = G at e1 e2 hr
  obtain ⟨P, d1⟩ := F
  obtain ⟨r, d2⟩ := G
  simp only at e1 e2 hr ⊢
  subst e2
  simp only [Proc.run]
  rw [and_idMask P len (by omega), e1]
  simp only [Nat.one_mul] at hr
  have : (2 : Nat) ^ (len) * 2 = 2 * 2 ^ len := Nat.mul_comm _ _
  rw [Nat.mod_eq_sub_mod hr.1, Nat.mod_eq_of_lt (by omega)]

/-! ## C3, fast = spec: one procedure on a slice -/

/-- The spec `IAx` decoder is the tree run on the spec MQ decoder. -/
theorem spec_decodeIAx_eq (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts) :
    Spec.IntCode.decodeIAx s cxs = iaxProc.run mqStep (s, cxs) := by
  unfold Spec.IntCode.decodeIAx
  generalize iaxProc.run mqStep (s, cxs) = r
  obtain ⟨v, s', c'⟩ := r
  rfl

/-- The spec `IAID` decoder is the tree run on the spec MQ decoder. -/
theorem spec_decodeIAID_eq (len : Nat) (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts) :
    Spec.IntCode.decodeIAID len s cxs = (iaidProc len).run mqStep (s, cxs) := by
  unfold Spec.IntCode.decodeIAID
  generalize (iaidProc len).run mqStep (s, cxs) = r
  obtain ⟨v, s', c'⟩ := r
  rfl

/-- **C3 for `IAx` (fast = spec).** If the registers of the fast decoder `d` stand for the
spec state `s` and the 512 contexts at `off, …` of `d.cx` stand for the procedure's own spec
context list `cxs` (at least 512 long), then the fast `decodeIAx d off` returns exactly the
spec value (`none` = OOB) of `Spec.IntCode.decodeIAx s cxs`, the new registers and the slice
stay related, the spec list keeps its length, and every other byte of the context array is
unchanged. -/
theorem c3_iax_fast_eq {start off : Nat} {d : Dec} {s : Spec.MQ.State}
    {cxs : Spec.MQ.Contexts} (hr : Regs start d s) (hs : SliceRel d.cx off cxs)
    (hl : 512 ≤ cxs.length) :
    (IntDecode.decodeIAx d off).1 = (Spec.IntCode.decodeIAx s cxs).1 ∧
    Regs start (IntDecode.decodeIAx d off).2 (Spec.IntCode.decodeIAx s cxs).2.1 ∧
    SliceRel (IntDecode.decodeIAx d off).2.cx off (Spec.IntCode.decodeIAx s cxs).2.2 ∧
    (Spec.IntCode.decodeIAx s cxs).2.2.length = cxs.length ∧
    Frame off cxs.length d.cx (IntDecode.decodeIAx d off).2.cx := by
  rw [decodeIAx_eq_run, spec_decodeIAx_eq]
  exact run_slice iaxProc d s cxs hr hs
    (Proc.asks_mono (fun cx (h : cx < iaxContexts) => Nat.lt_of_lt_of_le h hl) _ iaxProc_asks)

/-- **C3 for `IAID` (fast = spec)**, code length `len ≤ 63`. If the registers of `d` stand
for `s` and the `2^len` contexts at `off, …` of `d.cx` stand for the `IAID` list `cxs` (at
least `2^len` long), then the fast `decodeIAID d off len` returns exactly the spec symbol ID
of `Spec.IntCode.decodeIAID len s cxs`, registers and slice stay related, the spec list keeps
its length, and every other byte of the context array is unchanged. -/
theorem c3_iaid_fast_eq {start off len : Nat} {d : Dec} {s : Spec.MQ.State}
    {cxs : Spec.MQ.Contexts} (hlen : len ≤ 63) (hr : Regs start d s)
    (hs : SliceRel d.cx off cxs) (hl : 2 ^ len ≤ cxs.length) :
    (IntDecode.decodeIAID d off len).1 = (Spec.IntCode.decodeIAID len s cxs).1 ∧
    Regs start (IntDecode.decodeIAID d off len).2 (Spec.IntCode.decodeIAID len s cxs).2.1 ∧
    SliceRel (IntDecode.decodeIAID d off len).2.cx off (Spec.IntCode.decodeIAID len s cxs).2.2 ∧
    (Spec.IntCode.decodeIAID len s cxs).2.2.length = cxs.length ∧
    Frame off cxs.length d.cx (IntDecode.decodeIAID d off len).2.cx := by
  rw [decodeIAID_eq_run d off len hlen, spec_decodeIAID_eq]
  exact run_slice (iaidProc len) d s cxs hr hs
    (Proc.asks_mono (fun cx (h : cx < 2 ^ len) => Nat.lt_of_lt_of_le h hl) _
      (iaidProc_asks len))

/-! ## Starting a region -/

/-- `INITDEC` (E.3.5) on a segment relates the registers, whatever the context array. -/
theorem regs_init (data : ByteArray) (start stop : Nat) (cx : ByteArray) :
    Regs start (Dec.init data start stop cx) (Spec.MQ.initdec (segment data start stop)) :=
  let h := init_sim data start stop cx (cxOf cx) (cxRel_cxOf cx)
  ⟨h.sim, h.aLo, h.aHi⟩

/-- Every slice of a reset array stands for a reset spec list (E.3.7). -/
theorem sliceRel_fresh (n off m : Nat) (h : off + m ≤ n) :
    SliceRel (JBIG2.MQ.freshContexts n) off (Spec.MQ.freshContexts m) := by
  refine ⟨by rw [freshContexts_size, Spec.MQ.freshContexts_length]; exact h, fun k _ => ?_⟩
  rw [ctxGet_freshContexts, Spec.MQ.freshContexts_get]
  rfl

/-! ## The standard layout: thirteen `IAx` sets and the `IAID` set on one stream -/


/-- The spec contexts of the integer procedures of a region: one list per `IAx` procedure
and the `IAID` list, each its own. -/
structure IntCxs where
  /-- Contexts of each `IAx` procedure (512 each). -/
  iax : IntDecode.IAxKind → Spec.MQ.Contexts
  /-- Contexts of the `IAID` procedure (`2^len`). -/
  iaid : Spec.MQ.Contexts

/-- All integer contexts reset (E.3.7), `IAID` code length `len`. -/
def IntCxs.fresh (len : Nat) : IntCxs :=
  ⟨fun _ => Spec.MQ.freshContexts 512, Spec.MQ.freshContexts (2 ^ len)⟩

/-- One integer-decoding call of a region: an `IAx` procedure or `IAID`. -/
inductive IntCall where
  /-- Decode an integer with the `IAx` procedure of this kind. -/
  | iax (t : IntDecode.IAxKind)
  /-- Decode a symbol ID. -/
  | iaid

/-- Spec side of one call: the procedure runs on its own context list; the MQ registers are
shared. A symbol ID `v` is returned as `some v`. -/
def specCall (len : Nat) (s : Spec.MQ.State) (c : IntCxs) :
    IntCall → Option Int × Spec.MQ.State × IntCxs
  | .iax t =>
    let r := Spec.IntCode.decodeIAx s (c.iax t)
    (r.1, r.2.1, { c with iax := fun u => if u = t then r.2.2 else c.iax u })
  | .iaid =>
    let r := Spec.IntCode.decodeIAID len s c.iaid
    (some (r.1 : Int), r.2.1, { c with iaid := r.2.2 })

/-- Fast side of one call: one `Dec`, the procedure's contexts at its layout offset. -/
def fastCall (len : Nat) (d : Dec) : IntCall → Option Int × Dec
  | .iax t => IntDecode.decodeIAx d t.offset
  | .iaid =>
    let r := IntDecode.decodeIAID d IntDecode.iaidOffset len
    (some (r.1 : Int), r.2)

/-- Spec side of a sequence of calls: the results and the final state. -/
def specCalls (len : Nat) :
    Spec.MQ.State → IntCxs → List IntCall → List (Option Int) × Spec.MQ.State × IntCxs
  | s, c, [] => ([], s, c)
  | s, c, call :: rest =>
    let r := specCall len s c call
    let rs := specCalls len r.2.1 r.2.2 rest
    (r.1 :: rs.1, rs.2)

/-- Fast side of a sequence of calls: the results and the final decoder. -/
def fastCalls (len : Nat) : Dec → List IntCall → List (Option Int) × Dec
  | d, [] => ([], d)
  | d, call :: rest =>
    let r := fastCall len d call
    let rs := fastCalls len r.2 rest
    (r.1 :: rs.1, rs.2)

/-- The fast decoder `d` stands for the spec state `s` with the integer context lists `c` in
the standard layout: registers related, each `IAx` list is 512 long and related to its slice
at `t.offset`, the `IAID` list is `2^len` long and related to its slice at `IntDecode.iaidOffset`.
Bytes past `intContextsSize len` (generic or refinement contexts) are not constrained. -/
structure LayoutRel (start len : Nat) (d : Dec) (s : Spec.MQ.State) (c : IntCxs) : Prop where
  /-- Registers. -/
  regs : Regs start d s
  /-- `IAx` list lengths. -/
  iaxLen : ∀ t, (c.iax t).length = 512
  /-- `IAx` slices. -/
  iax : ∀ t, SliceRel d.cx t.offset (c.iax t)
  /-- `IAID` list length. -/
  iaidLen : c.iaid.length = 2 ^ len
  /-- `IAID` slice. -/
  iaid : SliceRel d.cx IntDecode.iaidOffset c.iaid

/-- **C3, one `IAx` call in the layout.** Fast and spec return the same value, and the layout
relation is preserved (the other twelve `IAx` sets and the `IAID` set by the frame lemma). -/
theorem c3_iax_layout {start len : Nat} {d : Dec} {s : Spec.MQ.State} {c : IntCxs}
    (h : LayoutRel start len d s c) (t : IntDecode.IAxKind) :
    (fastCall len d (.iax t)).1 = (specCall len s c (.iax t)).1 ∧
    LayoutRel start len (fastCall len d (.iax t)).2 (specCall len s c (.iax t)).2.1
      (specCall len s c (.iax t)).2.2 := by
  obtain ⟨e1, r1, s1, l1, f1⟩ := c3_iax_fast_eq h.regs (h.iax t) (Nat.le_of_eq (h.iaxLen t).symm)
  rw [h.iaxLen t] at f1 l1
  simp only [fastCall, specCall]
  refine ⟨e1, r1, fun u => ?_, fun u => ?_, h.iaidLen, ?_⟩
  · by_cases hu : u = t
    · subst hu; simp [l1]
    · simp only [hu, ↓reduceIte]; exact h.iaxLen u
  · by_cases hu : u = t
    · subst hu; simpa using s1
    · simp only [hu, ↓reduceIte]
      refine sliceRel_frame f1 (h.iax u) ?_
      rw [h.iaxLen u]
      have := IntDecode.IAxKind.offset_disjoint u t hu
      simp only [IntDecode.iaxContexts] at this
      exact this
  · refine sliceRel_frame f1 h.iaid (Or.inr ?_)
    have := IntDecode.IAxKind.offset_add_le t
    simp only [IntDecode.iaxContexts] at this
    exact this

/-- **C3, one `IAID` call in the layout** (`len ≤ 63`). Fast and spec return the same symbol
ID, and the layout relation is preserved (the `IAx` sets by the frame lemma). -/
theorem c3_iaid_layout {start len : Nat} {d : Dec} {s : Spec.MQ.State} {c : IntCxs}
    (hlen : len ≤ 63) (h : LayoutRel start len d s c) :
    (fastCall len d .iaid).1 = (specCall len s c .iaid).1 ∧
    LayoutRel start len (fastCall len d .iaid).2 (specCall len s c .iaid).2.1
      (specCall len s c .iaid).2.2 := by
  obtain ⟨e1, r1, s1, l1, f1⟩ :=
    c3_iaid_fast_eq hlen h.regs h.iaid (by rw [h.iaidLen]; exact Nat.le_refl _)
  simp only [fastCall, specCall]
  refine ⟨by rw [e1], r1, h.iaxLen, fun u => ?_, by rw [l1, h.iaidLen], s1⟩
  refine sliceRel_frame f1 (h.iax u) (Or.inl ?_)
  rw [h.iaxLen u]
  have := IntDecode.IAxKind.offset_add_le u
  simp only [IntDecode.iaxContexts] at this
  exact this

/-- One call of either kind preserves the layout relation and agrees (`len ≤ 63`). -/
theorem call_layout {start len : Nat} {d : Dec} {s : Spec.MQ.State} {c : IntCxs}
    (hlen : len ≤ 63) (h : LayoutRel start len d s c) (call : IntCall) :
    (fastCall len d call).1 = (specCall len s c call).1 ∧
    LayoutRel start len (fastCall len d call).2 (specCall len s c call).2.1
      (specCall len s c call).2.2 := by
  cases call with
  | iax t => exact c3_iax_layout h t
  | iaid => exact c3_iaid_layout hlen h

/-- **C3, interleaved procedures (fast = spec).** From related states in the standard layout,
any sequence of `IAx` and `IAID` calls decoded by the fast decoders on one `Dec` (one shared
context array) gives the same results as the spec procedures run on separate context lists
sharing one MQ register state, and the final states are related (`len ≤ 63`). -/
theorem c3_interleaved_rel {start len : Nat} (hlen : len ≤ 63) :
    ∀ (calls : List IntCall) (d : Dec) (s : Spec.MQ.State) (c : IntCxs),
      LayoutRel start len d s c →
      (fastCalls len d calls).1 = (specCalls len s c calls).1 ∧
      LayoutRel start len (fastCalls len d calls).2 (specCalls len s c calls).2.1
        (specCalls len s c calls).2.2
  | [], _, _, _, h => ⟨rfl, h⟩
  | call :: rest, d, s, c, h => by
    obtain ⟨e1, h1⟩ := call_layout hlen h call
    obtain ⟨e2, h2⟩ := c3_interleaved_rel hlen rest _ _ _ h1
    simp only [fastCalls, specCalls]
    exact ⟨by rw [e1, e2], h2⟩

/-- The fresh layout (`freshIntContexts len`, `INITDEC` on a segment) stands for fresh spec
lists and the spec `INITDEC` on the same segment. -/
theorem layoutRel_init (data : ByteArray) (start stop len : Nat) :
    LayoutRel start len (Dec.init data start stop (IntDecode.freshIntContexts len))
      (Spec.MQ.initdec (segment data start stop)) (IntCxs.fresh len) := by
  have hcx : (Dec.init data start stop (IntDecode.freshIntContexts len)).cx =
      IntDecode.freshIntContexts len := by
    unfold Dec.init; dsimp only; rw [bytein_cx]
  refine ⟨regs_init _ _ _ _, fun _ => Spec.MQ.freshContexts_length _, fun t => ?_,
    Spec.MQ.freshContexts_length _, ?_⟩
  · rw [hcx]
    unfold IntDecode.freshIntContexts IntDecode.intContextsSize
    have := IntDecode.IAxKind.offset_add_le t
    simp only [IntDecode.iaxContexts] at this
    exact sliceRel_fresh _ _ _ (Nat.le_trans this (Nat.le_add_right _ _))
  · rw [hcx]
    exact sliceRel_fresh _ _ _ (Nat.le_refl _)

/-- **C3, interleaved, from the start of a region.** On the segment `data[start, stop)` with
all integer contexts reset in one array (`freshIntContexts len`, `len ≤ 63`), any sequence
of `IAx`/`IAID` calls decoded by the fast decoders returns exactly what the spec procedures
return on the same segment, each with its own fresh context list and one shared MQ register
state. -/
theorem c3_interleaved (data : ByteArray) (start stop len : Nat) (hlen : len ≤ 63)
    (calls : List IntCall) :
    (fastCalls len (Dec.init data start stop (IntDecode.freshIntContexts len)) calls).1 =
      (specCalls len (Spec.MQ.initdec (segment data start stop)) (IntCxs.fresh len) calls).1 :=
  (c3_interleaved_rel hlen calls _ _ _ (layoutRel_init data start stop len)).1

/-- **C3 for one procedure from the start (fast = spec).** `k` integers decoded by the fast
`IAx` decoder from fresh contexts equal the spec `decodeIntsFresh`, on every byte string. -/
theorem c3_decodeIntsFresh (data : ByteArray) (k : Nat) :
    IntDecode.decodeIntsFresh data k = Spec.IntCode.decodeIntsFresh data.toList k := by
  have main : ∀ (k : Nat) (d : Dec) (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts),
      Regs 0 d s → SliceRel d.cx 0 cxs → cxs.length = 512 →
      IntDecode.decodeIntsAt 0 k d = (iaxProc.runN mqStep k (s, cxs)).1 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _; rfl
    | succ k ih =>
      intro d s cxs hr hs hl
      obtain ⟨e1, r1, s1, l1, _⟩ := c3_iax_fast_eq hr hs (by omega)
      rw [spec_decodeIAx_eq] at e1 r1 s1 l1
      simp only [IntDecode.decodeIntsAt, Proc.runN]
      generalize IntDecode.decodeIAx d 0 = F at e1 r1 s1 ⊢
      generalize iaxProc.run mqStep (s, cxs) = R at e1 r1 s1 l1 ⊢
      obtain ⟨v, d'⟩ := F
      obtain ⟨w, s', c'⟩ := R
      simp only at e1 r1 s1 l1 ⊢
      rw [e1, ih _ _ _ r1 s1 (by rw [l1, hl])]
  unfold IntDecode.decodeIntsFresh Spec.IntCode.decodeIntsFresh
  have hcx : (Dec.init data 0 data.size (JBIG2.MQ.freshContexts IntDecode.iaxContexts)).cx =
      JBIG2.MQ.freshContexts IntDecode.iaxContexts := by
    unfold Dec.init; dsimp only; rw [bytein_cx]
  rw [main k _ _ _ (regs_init _ _ _ _) (by rw [hcx]; exact sliceRel_fresh _ _ _ (by decide))
    (Spec.MQ.freshContexts_length _), segment_full]
  rfl

/-- **C3 for `IAID` from the start (fast = spec)**, `len ≤ 63`: `k` symbol IDs decoded by the
fast `IAID` decoder from fresh contexts equal the spec `decodeIdsFresh`, on every byte
string. -/
theorem c3_decodeIdsFresh (data : ByteArray) (len k : Nat) (hlen : len ≤ 63) :
    IntDecode.decodeIdsFresh data len k = Spec.IntCode.decodeIdsFresh data.toList len k := by
  have main : ∀ (k : Nat) (d : Dec) (s : Spec.MQ.State) (cxs : Spec.MQ.Contexts),
      Regs 0 d s → SliceRel d.cx 0 cxs → cxs.length = 2 ^ len →
      IntDecode.decodeIdsAt 0 len k d = ((iaidProc len).runN mqStep k (s, cxs)).1 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _; rfl
    | succ k ih =>
      intro d s cxs hr hs hl
      obtain ⟨e1, r1, s1, l1, _⟩ := c3_iaid_fast_eq hlen hr hs (by omega)
      rw [spec_decodeIAID_eq] at e1 r1 s1 l1
      simp only [IntDecode.decodeIdsAt, Proc.runN]
      generalize IntDecode.decodeIAID d 0 len = F at e1 r1 s1 ⊢
      generalize (iaidProc len).run mqStep (s, cxs) = R at e1 r1 s1 l1 ⊢
      obtain ⟨v, d'⟩ := F
      obtain ⟨w, s', c'⟩ := R
      simp only at e1 r1 s1 l1 ⊢
      rw [e1, ih _ _ _ r1 s1 (by rw [l1, hl])]
  unfold IntDecode.decodeIdsFresh Spec.IntCode.decodeIdsFresh
  have hcx : (Dec.init data 0 data.size (JBIG2.MQ.freshContexts (2 ^ len))).cx =
      JBIG2.MQ.freshContexts (2 ^ len) := by
    unfold Dec.init; dsimp only; rw [bytein_cx]
  rw [main k _ _ _ (regs_init _ _ _ _) (by rw [hcx]; exact sliceRel_fresh _ _ _ (by omega))
    (Spec.MQ.freshContexts_length _), segment_full]

end JBIG2.Spec.IntCodeEquiv
