import JBIG2Spec.MQ

/-!
# Spec: arithmetic integer decoding (T.88 Annex A)

Plan.md §4 (C3), §5.2 "Arithmetic coder and integers".

T.88 Annex A defines two procedures that sit on top of the MQ decoder (Annex E,
`JBIG2Spec.MQ`):

* **A.2, the `IAx` procedures** (`IADH`, `IADW`, `IAEX`, `IAAI`, `IADT`, `IAFS`, `IADS`, `IAIT`,
  `IARI`, `IARDW`, `IARDH`, `IARDX`, `IARDY`). Each has its own 512 contexts. Steps:
  1. `PREV = 1`;
  2. follow Figure A.1, decoding every bit in context "`IAx` + `PREV`", using the rightmost 9
     bits of `PREV`;
  3. after each bit `D`: if `PREV < 256` then `PREV = (PREV << 1) OR D`, otherwise
     `PREV = (((PREV << 1) OR D) AND 511) OR 256`;
  4. the bits read give the value through Table A.1. That is: a sign bit `S`, then a
     prefix of up to five bits that selects one of six ranges, then the value bits:

     | prefix | value bits | range of `V` |
     |---|---|---|
     | `0` | 2 | 0 … 3 |
     | `10` | 4 | 4 … 19 |
     | `110` | 6 | 20 … 83 |
     | `1110` | 8 | 84 … 339 |
     | `11110` | 12 | 340 … 4435 |
     | `11111` | 32 | 4436 … 4436 + 2³² − 1 |

     The result is `V` if `S = 0` and `−V` if `S = 1`, except that `S = 1, V = 0` is
     **out-of-band** (OOB).
* **A.3, the `IAID` procedure** for symbol IDs, with code length `SBSYMCODELEN` and
  `2^SBSYMCODELEN` contexts: `PREV = 1`; `SBSYMCODELEN` times decode `D` in context `PREV`
  and set `PREV = (PREV << 1) OR D`; the result is `PREV − 2^SBSYMCODELEN`.

## Sources: secondary only

**The text of T.88 was not available** (see `docs/standard.md` §1.1). The procedures above
were read from three independent decoders at the commits pinned in `docs/standard.md` §1.2:

* [S] SerenityOS `JBIG2Loader.cpp` @5ed64982, `ArithmeticIntegerDecoder::decode` and
  `ArithmeticIntegerIDDecoder::decode`. It quotes A.2 steps 1–4 and the `PREV` rule of step 3
  from the 2018 text; the step texts above follow that quotation.
* [J] jbig2dec `jbig2_arith_int.c`, `jbig2_arith_iaid.c` @27817ffb (read only, nothing copied).
  It writes the step 3 rule as `((PREV << 1) & 511) | (PREV & 256) | D`. That is the same
  rule, because the prefix never sets bit 8.
* [H] hayro-jbig2 `integer_decoder.rs`, `symbol_id_decoder.rs` @82b252bc: the same rule and
  ranges.

All three agree on the ranges, the offsets 0, 4, 20, 84, 340, 4436, the value-bit counts 2, 4,
6, 8, 12, 32 (most significant bit first) and the OOB rule. Where they differ, it is only in
how they handle the 32-bit range in machine integers:
[J] clamps to `INT32_MAX`, [H] wraps, [S] wraps in `u32`. This spec computes in `Int` and
neither clamps nor wraps, so the largest magnitude is `4436 + 2³² − 1` (`maxMagnitude`).
Re-check everything here against the T.88 text when it is obtained.

## Design: a procedure is a decision tree

A coding procedure here is a `Proc α`: a tree whose inner nodes ask for one decision in a
given context and whose leaves hold the result. The tree depends only on the decisions, never
on the coder, so the same `iaxProc` / `iaidProc` serves three purposes:

* `Proc.run step` interprets the tree against any decision source `step`. The spec decoders
  `decodeIAx` / `decodeIAID` use the spec MQ decoder (`mqStep`, with a context list that
  belongs to this one procedure). The fast decoder of task 2.7 can be compared with it the
  same way.
* `Proc.follow` is the pure, decision-level form: decisions in, value out.
* `Proc.label` attaches to each decision the context in which the decoder reads it. The
  reference encoder (`JBIG2Encode/IntCode.lean`) computes the decisions of a value and labels
  them with this function. The output is the `(context, decision)` list that
  `JBIG2.Encode.MQ.encodeFresh` codes.

So C3 (task 2.8) splits into three parts:
1. C1 (`JBIG2.Spec.MQRoundTrip.roundTripFresh`): MQ decoding gives back the decisions.
2. `run_mqStep_of_follow` (proved below): reading the labelled contexts with the MQ decoder
   runs the tree along those decisions.
3. A pure lemma: `iaxProc.follow (iaxBits v) = some (v, [])` (the encoder's decisions lead to
   `v`). Its executable checks are the `#guard`s of the encoder file.
-/

namespace JBIG2.Spec.IntCode

open JBIG2.Spec.MQ

/-! ## Decision trees -/

/-- A coding procedure as a decision tree: `done a` ends with result `a`; `ask cx k` decodes
one decision `d` in context `cx` and continues with `k d`. -/
inductive Proc (α : Type) where
  /-- The procedure ends with this result. -/
  | done : α → Proc α
  /-- Decode one decision in context `cx`, continue with the branch for that decision. -/
  | ask : Nat → (Bool → Proc α) → Proc α

namespace Proc

variable {α β σ : Type}

/-- Sequential composition: run `p`, then the procedure chosen by its result. -/
def bind : Proc α → (α → Proc β) → Proc β
  | done a, f => f a
  | ask cx k, f => ask cx fun d => bind (k d) f

/-- Interpret a procedure against a decision source `step : σ → Nat → Bool × σ` (decode one
decision in a context, returning the decision and the new source state). -/
def run (step : σ → Nat → Bool × σ) : Proc α → σ → α × σ
  | done a, s => (a, s)
  | ask cx k, s =>
    let (d, s) := step s cx
    run step (k d) s

/-- Run a procedure `n` times in a row on one decision source. -/
def runN (step : σ → Nat → Bool × σ) (p : Proc α) : Nat → σ → List α × σ
  | 0, s => ([], s)
  | n + 1, s =>
    let (a, s) := p.run step s
    let (as, s) := runN step p n s
    (a :: as, s)

/-- The decision-level form: follow the tree along the decisions `ds`, returning the result
and the decisions not consumed, or `none` if `ds` ends inside the tree. -/
def follow : Proc α → List Bool → Option (α × List Bool)
  | done a, ds => some (a, ds)
  | ask _ _, [] => none
  | ask _ k, d :: ds => follow (k d) ds

/-- Attach to each decision of `ds` the context in which the procedure reads it, following
the tree; stops at a leaf or when `ds` runs out. This is the encoder's `(context, decision)`
list. -/
def label : Proc α → List Bool → List (Nat × Bool)
  | done _, _ => []
  | ask _ _, [] => []
  | ask cx k, d :: ds => (cx, d) :: label (k d) ds

/-- Every leaf satisfies `P`. -/
def Leaves (P : α → Prop) : Proc α → Prop
  | done a => P a
  | ask _ k => ∀ d, Leaves P (k d)

/-- Every context asked for satisfies `Q`. -/
def Asks (Q : Nat → Prop) : Proc α → Prop
  | done _ => True
  | ask cx k => Q cx ∧ ∀ d, Asks Q (k d)

/-- A property of every leaf holds of the result of any run. -/
theorem run_leaves (step : σ → Nat → Bool × σ) (P : α → Prop) :
    ∀ (p : Proc α) (s : σ), p.Leaves P → P (p.run step s).1
  | done a, _, h => h
  | ask cx k, s, h => by
    simp only [run]
    exact run_leaves step P (k (step s cx).1) _ (h _)

/-- `Leaves` through `bind`. -/
theorem leaves_bind (P : β → Prop) (f : α → Proc β) :
    ∀ (p : Proc α), p.Leaves (fun a => (f a).Leaves P) → (p.bind f).Leaves P
  | done _, h => h
  | ask _ k, h => fun d => leaves_bind P f (k d) (h d)

/-- `Leaves` is monotone in the property. -/
theorem leaves_mono {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ (p : Proc α), p.Leaves P → p.Leaves Q
  | done a, h => hPQ a h
  | ask _ k, h => fun d => leaves_mono hPQ (k d) (h d)

/-- `Asks` through `bind`. -/
theorem asks_bind (Q : Nat → Prop) (f : α → Proc β) :
    ∀ (p : Proc α), p.Asks Q → p.Leaves (fun a => (f a).Asks Q) → (p.bind f).Asks Q
  | done _, _, h => h
  | ask _ k, h, hl => ⟨h.1, fun d => asks_bind Q f (k d) (h.2 d) (hl d)⟩

/-- `Asks` is monotone in the property. -/
theorem asks_mono {Q R : Nat → Prop} (hQR : ∀ cx, Q cx → R cx) :
    ∀ (p : Proc α), p.Asks Q → p.Asks R
  | done _, _ => trivial
  | ask cx k, h => ⟨hQR cx h.1, fun d => asks_mono hQR (k d) (h.2 d)⟩

/-- A property true of every value holds at every leaf. -/
theorem leaves_all (P : α → Prop) (hP : ∀ a, P a) : ∀ (p : Proc α), p.Leaves P
  | done a => hP a
  | ask _ k => fun d => leaves_all P hP (k d)

end Proc

/-! ## The spec MQ decoder as a decision source -/

/-- The spec MQ decoder (`JBIG2.Spec.MQ.decode`) as a decision source. Its state is the coder
state and the context list of the procedure being run. -/
def mqStep (sc : State × Contexts) (cx : Nat) : Bool × (State × Contexts) :=
  let (d, s, cxs) := decode sc.1 sc.2 cx
  (d, (s, cxs))

/-- `decodeMany` on a concatenation of context lists is the two runs in sequence. -/
theorem decodeMany_append (s : State) (cxs : Contexts) (l₁ l₂ : List Nat) :
    decodeMany s cxs (l₁ ++ l₂) =
      let r₁ := decodeMany s cxs l₁
      let r₂ := decodeMany r₁.2.1 r₁.2.2 l₂
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction l₁ generalizing s cxs with
  | nil => rfl
  | cons cx rest ih =>
    simp only [List.cons_append, decodeMany, ih, List.cons_append]

/-- **The bridge used by C3.** If the procedure, followed along `ds`, consumes them exactly
and ends with `a`, and the MQ decoder, reading the contexts that `label` attaches to `ds`,
returns exactly `ds`, then running the procedure on the MQ decoder returns `a` and leaves the
decoder where `decodeMany` leaves it. -/
theorem run_mqStep_of_follow {α : Type} :
    ∀ (p : Proc α) (ds : List Bool) (a : α), p.follow ds = some (a, []) →
      ∀ (s : State) (cxs : Contexts),
        (decodeMany s cxs ((p.label ds).map (·.1))).1 = ds →
        p.run mqStep (s, cxs) = (a, (decodeMany s cxs ((p.label ds).map (·.1))).2)
  | .done a', ds, a, hf, s, cxs, _ => by
    simp only [Proc.follow, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    rfl
  | .ask _ _, [], _, hf, _, _, _ => by simp [Proc.follow] at hf
  | .ask cx k, d :: ds, a, hf, s, cxs, hd => by
    simp only [Proc.follow] at hf
    simp only [Proc.label, List.map_cons, decodeMany] at hd ⊢
    simp only [List.cons.injEq] at hd
    obtain ⟨hd1, hd2⟩ := hd
    simp only [Proc.run, mqStep, hd1]
    exact run_mqStep_of_follow (k d) ds a hf _ _ hd2

/-! ## A.2: the `IAx` procedures -/

/-- Number of contexts of one `IAx` procedure (`PREV` keeps 9 bits). -/
def iaxContexts : Nat := 512

/-- A.2 step 3: the update of `PREV` after the decision `d`. If `PREV < 256`, then
`PREV = (PREV << 1) OR D`; otherwise `PREV = (((PREV << 1) OR D) AND 511) OR 256`, written here as
`(2·PREV + D) mod 256 + 256` (the two forms agree, see the `#guard` below). -/
def nextPrev (prev : Nat) (d : Bool) : Nat :=
  if prev < 256 then prev * 2 + d.toNat else (prev * 2 + d.toNat) % 256 + 256

#guard (List.range 512).all fun p => [false, true].all fun d =>
  nextPrev p d ==
    if p < 256 then (p <<< 1) ||| d.toNat else (((p <<< 1) ||| d.toNat) &&& 511) ||| 256

/-- A.2 step 2: decode one bit in context "`IAx` + `PREV`", the rightmost 9 bits of `PREV`
being used, and update `PREV` (step 3). Returns the bit and the new `PREV`. -/
def readBit (prev : Nat) : Proc (Bool × Nat) :=
  .ask (prev % 512) fun d => .done (d, nextPrev prev d)

/-- Read `n` value bits, most significant first, accumulating onto `acc`; returns the value
and the final `PREV`. -/
def readBits : Nat → Nat → Nat → Proc (Nat × Nat)
  | 0, prev, acc => .done (acc, prev)
  | n + 1, prev, acc =>
    .ask (prev % 512) fun d => readBits n (nextPrev prev d) (acc * 2 + d.toNat)

/-- Table A.1 as `(number of value bits, offset)`, in the order of Figure A.1. -/
def ranges : List (Nat × Nat) :=
  [(2, 0), (4, 4), (6, 20), (8, 84), (12, 340), (32, 4436)]

/-- The prefix of Figure A.1: at each range but the last, a `0` bit selects it and a `1` bit
moves on; after the last `1` the last range is selected without a further bit. Returns the
selected `(bits, offset)` and `PREV`. -/
def selectRange (prev : Nat) : List (Nat × Nat) → Proc ((Nat × Nat) × Nat)
  | [] => .done ((0, 0), prev)
  | [r] => .done (r, prev)
  | r :: r' :: rs =>
    .ask (prev % 512) fun d =>
      if d then selectRange (nextPrev prev d) (r' :: rs) else .done (r, nextPrev prev d)

/-- A.2 step 4: the result from the sign bit `S` and the magnitude `V`: OOB (`none`) when
`S = 1` and `V = 0`, else `V` or `−V`. -/
def iaxResult (sign : Bool) (v : Nat) : Option Int :=
  if sign then (if v = 0 then none else some (-(v : Int))) else some (v : Int)

/-- **The `IAx` procedure (A.2, Figure A.1)** as a decision tree: `PREV = 1`, the sign bit,
the range prefix, the value bits; `none` is OOB. -/
def iaxProc : Proc (Option Int) :=
  (readBit 1).bind fun (sign, prev) =>
  (selectRange prev ranges).bind fun ((n, off), prev) =>
  (readBits n prev 0).bind fun (v, _) =>
  .done (iaxResult sign (off + v))

/-- **Spec `IAx` decoder.** Decode one integer with the spec MQ decoder state `s` and the
context list `cxs` of this `IAx` procedure (512 contexts, `freshContexts 512` at the start of a
region). Returns the value (`none` = OOB), the new decoder state and the new contexts. -/
def decodeIAx (s : State) (cxs : Contexts) : Option Int × State × Contexts :=
  let (v, s, cxs) := iaxProc.run mqStep (s, cxs)
  (v, s, cxs)

/-- Decode `k` integers in a row with one `IAx` procedure from fresh contexts (E.3.7), the
coder initialised on `data` (used by the round-trip tests). -/
def decodeIntsFresh (data : List UInt8) (k : Nat) : List (Option Int) :=
  (iaxProc.runN mqStep k (initdec data, freshContexts iaxContexts)).1

/-! ## A.3: the `IAID` procedure -/

/-- Read `n` bits with `PREV = (PREV << 1) OR D`, each in context `PREV`; returns the final
`PREV`. -/
def iaidBits : Nat → Nat → Proc Nat
  | 0, prev => .done prev
  | n + 1, prev => .ask prev fun d => iaidBits n (prev * 2 + d.toNat)

/-- **The `IAID` procedure (A.3)** with code length `len = SBSYMCODELEN`: `PREV = 1`, `len`
bits, result `PREV − 2^len`. -/
def iaidProc (len : Nat) : Proc Nat :=
  (iaidBits len 1).bind fun prev => .done (prev - 2 ^ len)

/-- **Spec `IAID` decoder.** Decode one symbol ID of code length `len` with the spec MQ decoder
state `s` and the `IAID` context list `cxs` (`2^len` contexts). -/
def decodeIAID (len : Nat) (s : State) (cxs : Contexts) : Nat × State × Contexts :=
  let (v, s, cxs) := (iaidProc len).run mqStep (s, cxs)
  (v, s, cxs)

/-- Decode `k` symbol IDs of code length `len` in a row from fresh contexts. -/
def decodeIdsFresh (data : List UInt8) (len k : Nat) : List Nat :=
  ((iaidProc len).runN mqStep k (initdec data, freshContexts (2 ^ len))).1

/-! ## Value bounds -/

/-- The largest magnitude an `IAx` procedure decodes: `4436 + 2³² − 1`. -/
def maxMagnitude : Nat := 4436 + 2 ^ 32 - 1

private theorem readBits_leaves :
    ∀ (n prev acc : Nat), (readBits n prev acc).Leaves (fun r => r.1 < (acc + 1) * 2 ^ n)
  | 0, _, acc => by simp [readBits, Proc.Leaves]
  | n + 1, prev, acc => fun d => by
    have ih := readBits_leaves n (nextPrev prev d) (acc * 2 + d.toNat)
    refine Proc.leaves_mono (fun r hr => ?_) _ ih
    have hb : d.toNat ≤ 1 := Bool.toNat_le d
    have e : (acc + 1) * 2 ^ (n + 1) = (acc * 2 + 2) * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    rw [e]
    have : (acc * 2 + d.toNat + 1) * 2 ^ n ≤ (acc * 2 + 2) * 2 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private theorem selectRange_leaves (P : (Nat × Nat) → Prop) :
    ∀ (prev : Nat) (l : List (Nat × Nat)), l ≠ [] → (∀ r ∈ l, P r) →
      (selectRange prev l).Leaves (fun x => P x.1)
  | _, [], h, _ => absurd rfl h
  | _, [r], _, hP => hP r (by simp)
  | prev, r :: r' :: rs, _, hP => fun d => by
    cases d with
    | false => exact hP r (by simp)
    | true =>
      exact selectRange_leaves P _ (r' :: rs) (by simp)
        (fun x hx => hP x (List.mem_cons_of_mem _ hx))

private theorem ranges_bound : ∀ r ∈ ranges, r.2 + 2 ^ r.1 ≤ maxMagnitude + 1 := by decide

/-- Every result of the `IAx` tree is OOB or an integer of magnitude at most
`maxMagnitude`. -/
theorem iaxProc_leaves :
    iaxProc.Leaves (fun o => ∀ v, o = some v → -(maxMagnitude : Int) ≤ v ∧ v ≤ maxMagnitude) := by
  unfold iaxProc readBit
  intro sign
  simp only [Proc.bind]
  apply Proc.leaves_bind
  refine Proc.leaves_mono (P := fun x => x.1.2 + 2 ^ x.1.1 ≤ maxMagnitude + 1) ?_ _
    (selectRange_leaves _ _ ranges (by decide) ranges_bound)
  intro ⟨⟨n, off⟩, prev⟩ hr
  apply Proc.leaves_bind
  refine Proc.leaves_mono ?_ _ (readBits_leaves n prev 0)
  intro ⟨v, _⟩ hv v' hv'
  simp only [Nat.zero_add, Nat.one_mul] at hv hr
  simp only [iaxResult] at hv'
  have hm : off + v ≤ maxMagnitude := by omega
  split at hv'
  · split at hv'
    · exact absurd hv' (by simp)
    · simp only [Option.some.injEq] at hv'; subst hv'; omega
  · simp only [Option.some.injEq] at hv'; subst hv'; omega

/-- **Value bound of `IAx`.** Whatever the decoder state and contexts, a decoded integer that
is not OOB lies in `[−(4436 + 2³² − 1), 4436 + 2³² − 1]`. -/
theorem decodeIAx_bound (s : State) (cxs : Contexts) (v : Int)
    (h : (decodeIAx s cxs).1 = some v) :
    -(maxMagnitude : Int) ≤ v ∧ v ≤ maxMagnitude :=
  Proc.run_leaves mqStep _ iaxProc (s, cxs) iaxProc_leaves v h

private theorem iaidBits_leaves :
    ∀ (n prev : Nat), (iaidBits n prev).Leaves
      (fun r => prev * 2 ^ n ≤ r ∧ r < (prev + 1) * 2 ^ n)
  | 0, prev => by simp [iaidBits, Proc.Leaves]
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

/-- Every result of the `IAID` tree of code length `len` is below `2^len`. -/
theorem iaidProc_leaves (len : Nat) : (iaidProc len).Leaves (· < 2 ^ len) := by
  unfold iaidProc
  apply Proc.leaves_bind
  refine Proc.leaves_mono (fun r hr => ?_) _ (iaidBits_leaves len 1)
  simp only [Proc.Leaves]
  omega

/-- **Value bound of `IAID`.** A decoded symbol ID of code length `len` is below `2^len`,
whatever the decoder state and contexts. -/
theorem decodeIAID_lt (len : Nat) (s : State) (cxs : Contexts) :
    (decodeIAID len s cxs).1 < 2 ^ len :=
  Proc.run_leaves mqStep _ (iaidProc len) (s, cxs) (iaidProc_leaves len)

/-! ## Context bounds -/

private theorem readBits_asks :
    ∀ (n prev acc : Nat), (readBits n prev acc).Asks (· < iaxContexts)
  | 0, _, _ => trivial
  | n + 1, prev, _ => ⟨Nat.mod_lt _ (by decide), fun _ => readBits_asks n _ _⟩

private theorem selectRange_asks :
    ∀ (prev : Nat) (l : List (Nat × Nat)), (selectRange prev l).Asks (· < iaxContexts)
  | _, [] => trivial
  | _, [_] => trivial
  | prev, _ :: r' :: rs => ⟨Nat.mod_lt _ (by decide), fun d => by
      cases d with
      | false => trivial
      | true => exact selectRange_asks _ (r' :: rs)⟩

/-- The `IAx` tree asks only for contexts below 512, so its 512-context list is never read
out of range. -/
theorem iaxProc_asks : iaxProc.Asks (· < iaxContexts) := by
  unfold iaxProc readBit
  refine ⟨by decide, fun sign => ?_⟩
  simp only [Proc.bind]
  refine Proc.asks_bind _ _ _ (selectRange_asks _ _) (Proc.leaves_all _ (fun _ => ?_) _)
  exact Proc.asks_bind _ _ _ (readBits_asks _ _ _) (Proc.leaves_all _ (fun _ => trivial) _)

private theorem iaidBits_asks :
    ∀ (n prev : Nat), (iaidBits n prev).Asks (fun cx => cx * 2 < (prev + 1) * 2 ^ n)
  | 0, _ => trivial
  | n + 1, prev => by
    have e2 : (prev + 1) * 2 ^ (n + 1) = (prev * 2 + 2) * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    refine ⟨?_, fun d => ?_⟩
    · rw [e2]
      have : (prev * 2 + 2) * 1 ≤ (prev * 2 + 2) * 2 ^ n := Nat.mul_le_mul_left _ hp
      omega
    · refine Proc.asks_mono (fun cx hcx => ?_) _ (iaidBits_asks n (prev * 2 + d.toNat))
      have hb : d.toNat ≤ 1 := Bool.toNat_le d
      rw [e2]
      have : (prev * 2 + d.toNat + 1) * 2 ^ n ≤ (prev * 2 + 2) * 2 ^ n :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- The `IAID` tree of code length `len` asks only for contexts below `2^len`, so its
`2^len`-context list is never read out of range. -/
theorem iaidProc_asks (len : Nat) : (iaidProc len).Asks (· < 2 ^ len) := by
  unfold iaidProc
  refine Proc.asks_bind _ _ _ ?_ (Proc.leaves_all _ (fun _ => trivial) _)
  refine Proc.asks_mono (fun cx hcx => ?_) _ (iaidBits_asks len 1)
  omega

end JBIG2.Spec.IntCode
