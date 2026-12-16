import JBIG2Spec.IntCode
import JBIG2Spec.MQRoundTrip
import JBIG2Encode.IntCode

/-!
# C3, inversion: arithmetic integer decoding inverts the reference encoder

Plan.md §4 (theorem C3, first two clauses), §5.2 "Arithmetic coder and integers", §5.3
(reference encoder); ITU-T T.88 Annex A (A.2 the `IAx` procedures, Figure A.1, Table A.1;
A.3 the `IAID` procedure).

C3 says: Annex A decoding inverts the reference integer encoder for every value in range and
for out-of-band (OOB), and the same holds for symbol IDs at every code length. (The third
clause, "the fast integer decoder equals the spec", is `JBIG2Spec/IntCodeEquiv.lean`.)

The proof has the three parts announced in `JBIG2Spec/IntCode.lean`:

1. **Decision level (pure).** Following the decision tree `iaxProc` along the encoder's
   decisions `iaxBits v` consumes them exactly and returns `v`, for every `v` with
   `|v| ≤ maxMagnitude` and for OOB (`iaxProc_follow`); following `iaidProc len` along
   `iaidBits len id` returns `id` for every `id < 2^len`, at every code length `len`
   (`iaidProc_follow`). The core facts: reading `n` bits most significant first rebuilds
   `x mod 2^n` (`readBits_follow`, `iaidBits_follow`), the range prefix selects the range the
   encoder chose (`selectRange_follow`), and for a magnitude `m ≤ maxMagnitude` that range
   `(n, off)` satisfies `off ≤ m < off + 2^n` (`prefixFor_ranges`: the six ranges of
   Table A.1 cover `0 … maxMagnitude`).
2. **The bridge** `run_mqStep_of_follow` (in `JBIG2Spec/IntCode.lean`), extended here to runs
   of the same procedure (`runN_mqStep_of_follow`).
3. **C1** (`JBIG2.Spec.MQRoundTrip.roundTripFresh`): the MQ decoder returns the decisions the
   reference MQ encoder coded.

Generic over the procedure: `runN_fresh_roundTrip` turns any procedure and any decision
encoder satisfying (1) into a byte-level round trip from fresh contexts. The headline
theorems are `c3_iax_roundTrip` / `c3_iax_roundTrip_seq` and `c3_iaid_roundTrip` /
`c3_iaid_roundTrip_seq`.

**Scope: one context list.** The sequences here are coded with ONE procedure on one MQ stream
with that procedure's own contexts, which is what C1 covers. A text region interleaves several
`IAx` procedures and `IAID` on one stream, each with its own contexts; that needs C1 over
several context lists (or a context-offset map on `Proc`) and is not claimed here.
-/

namespace JBIG2.Spec.IntCodeRoundTrip

open JBIG2.Spec.MQ JBIG2.Spec.IntCode JBIG2.Spec.MQRoundTrip JBIG2.Encode.MQ

/-! ## Decision trees: `follow`, `label` and `bind` -/

section Generic

variable {α β : Type}

/-- Following a tree along more decisions leaves the extra decisions unconsumed. -/
theorem follow_append :
    ∀ (p : Proc α) (ds r rest : List Bool) (a : α), p.follow ds = some (a, r) →
      p.follow (ds ++ rest) = some (a, r ++ rest)
  | .done a', ds, r, rest, a, h => by
    simp only [Proc.follow, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | .ask _ _, [], _, _, _, h => by simp [Proc.follow] at h
  | .ask _ k, d :: ds, r, rest, a, h => by
    simp only [Proc.follow, List.cons_append] at h ⊢
    exact follow_append (k d) ds r rest a h

/-- Following `p.bind f`: follow `p`, then follow `f` of its result on what is left. -/
theorem follow_bind (f : α → Proc β) :
    ∀ (p : Proc α) (ds r : List Bool) (a : α), p.follow ds = some (a, r) →
      (p.bind f).follow ds = (f a).follow r
  | .done a', ds, r, a, h => by
    simp only [Proc.follow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .ask _ _, [], _, _, h => by simp [Proc.follow] at h
  | .ask _ k, d :: ds, r, a, h => by
    simp only [Proc.follow] at h
    exact follow_bind f (k d) ds r a h

/-- When the tree consumes a prefix of `ds`, the decisions that `label` keeps are exactly that
prefix. -/
theorem label_snd :
    ∀ (p : Proc α) (ds r : List Bool) (a : α), p.follow ds = some (a, r) →
      (p.label ds).map (·.2) ++ r = ds
  | .done a', ds, r, a, h => by
    simp only [Proc.follow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .ask _ _, [], _, _, h => by simp [Proc.follow] at h
  | .ask _ k, d :: ds, r, a, h => by
    simp only [Proc.follow] at h
    simp only [Proc.label, List.map_cons, List.cons_append, List.cons.injEq, true_and]
    exact label_snd (k d) ds r a h

/-- If the tree consumes `ds` exactly, `label` keeps all of `ds`. -/
theorem label_snd_exact (p : Proc α) (ds : List Bool) (a : α)
    (h : p.follow ds = some (a, [])) : (p.label ds).map (·.2) = ds := by
  have := label_snd p ds [] a h
  rwa [List.append_nil] at this

/-- The spec MQ decoder returns one decision per context read. -/
theorem decodeMany_length :
    ∀ (s : State) (cxs : Contexts) (l : List Nat), (decodeMany s cxs l).1.length = l.length
  | _, _, [] => rfl
  | s, cxs, _ :: rest => by
    simp only [decodeMany, List.length_cons]
    rw [decodeMany_length]

/-- **The bridge for runs.** If every value of `as` is coded by decisions `enc a` that the
procedure consumes exactly, returning `a`, and the MQ decoder, reading all the contexts that
`label` attaches to these decisions one value after the other, returns all these decisions,
then running the procedure `as.length` times on the MQ decoder returns `as`. -/
theorem runN_mqStep_of_follow (p : Proc α) (enc : α → List Bool) :
    ∀ (as : List α), (∀ a ∈ as, p.follow (enc a) = some (a, [])) → ∀ (s : State) (cxs : Contexts),
      (decodeMany s cxs (as.flatMap fun a => (p.label (enc a)).map (·.1))).1 =
        as.flatMap enc →
      (p.runN mqStep as.length (s, cxs)).1 = as
  | [], _, _, _, _ => rfl
  | a :: as, hf, s, cxs, hd => by
    have hfa := hf a (List.mem_cons_self ..)
    simp only [List.flatMap_cons] at hd
    rw [decodeMany_append] at hd
    dsimp only at hd
    have hlen : (decodeMany s cxs ((p.label (enc a)).map (·.1))).1.length = (enc a).length := by
      rw [decodeMany_length, List.length_map]
      have := congrArg List.length (label_snd_exact p (enc a) a hfa)
      rwa [List.length_map] at this
    obtain ⟨h1, h2⟩ := List.append_inj hd hlen
    have hrun := run_mqStep_of_follow p (enc a) a hfa s cxs h1
    simp only [List.length_cons, Proc.runN, hrun]
    have ih := runN_mqStep_of_follow p enc as
      (fun b hb => hf b (List.mem_cons_of_mem _ hb)) _ _ h2
    rw [ih]

/-- The decisions `label` keeps over a run of values are the concatenated decisions. -/
theorem flatMap_label_snd (p : Proc α) (enc : α → List Bool) :
    ∀ (as : List α), (∀ a ∈ as, p.follow (enc a) = some (a, [])) →
      (as.flatMap fun a => (p.label (enc a)).map (·.2)) = as.flatMap enc
  | [], _ => rfl
  | a :: as, hf => by
    simp only [List.flatMap_cons]
    rw [label_snd_exact p (enc a) a (hf a (List.mem_cons_self ..)),
      flatMap_label_snd p enc as (fun b hb => hf b (List.mem_cons_of_mem _ hb))]

/-- **Byte-level round trip for any procedure (one context list).** If the procedure inverts
the decision encoder `enc` on every value of `as`, then decoding with `n` fresh contexts the bytes that
the reference MQ encoder writes for the labelled decisions of `as` (from `n` fresh contexts,
T.88 `FLUSH`) returns `as`. Built from C1 (`roundTripFresh`) and the bridge. -/
theorem runN_fresh_roundTrip (p : Proc α) (enc : α → List Bool) (n : Nat) (as : List α)
    (hf : ∀ a ∈ as, p.follow (enc a) = some (a, [])) :
    (p.runN mqStep as.length
      (initdec (encodeFresh n (as.flatMap fun a => p.label (enc a))), freshContexts n)).1 = as := by
  apply runN_mqStep_of_follow p enc as hf
  have c1 := roundTripFresh n (as.flatMap fun a => p.label (enc a))
  simp only [decodeFresh, List.map_flatMap] at c1
  rw [c1]
  exact flatMap_label_snd p enc as hf

end Generic

/-! ## Reading value bits -/

open JBIG2.Encode.IntCode (natBits prefixFor iaxBits encodeIAx encodeIAID encodeInts encodeIds)

private theorem bit_toNat (x n : Nat) : (x / 2 ^ n % 2 == 1).toNat = x / 2 ^ n % 2 := by
  have : x / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize x / 2 ^ n % 2 = b at *
  match b, this with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem acc_step (acc x n : Nat) :
    (acc * 2 + x / 2 ^ n % 2) * 2 ^ n + x % 2 ^ n = acc * 2 ^ (n + 1) + x % 2 ^ (n + 1) := by
  rw [Nat.mod_pow_succ, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ n),
    Nat.mul_comm (x / 2 ^ n % 2) (2 ^ n)]
  omega

/-- `IAx` value bits: reading `n` bits most significant first onto `acc` along the encoder's
`natBits n x` gives `acc · 2^n + (x mod 2^n)` (and some final `PREV`). -/
theorem readBits_follow :
    ∀ (n prev acc x : Nat) (rest : List Bool), ∃ p,
      (readBits n prev acc).follow (natBits n x ++ rest) =
        some ((acc * 2 ^ n + x % 2 ^ n, p), rest)
  | 0, prev, acc, x, rest => ⟨prev, by simp [readBits, natBits, Proc.follow, Nat.mod_one]⟩
  | n + 1, prev, acc, x, rest => by
    obtain ⟨p, hp⟩ := readBits_follow n (nextPrev prev (x / 2 ^ n % 2 == 1))
      (acc * 2 + (x / 2 ^ n % 2 == 1).toNat) x rest
    rw [bit_toNat, acc_step] at hp
    refine ⟨p, ?_⟩
    simp only [readBits, natBits, List.cons_append, Proc.follow, bit_toNat, hp]

/-- `IAID` bits: reading `n` bits with `PREV = 2·PREV + D` along `natBits n x` gives
`prev · 2^n + (x mod 2^n)`. -/
theorem iaidBits_follow :
    ∀ (n prev x : Nat) (rest : List Bool),
      (JBIG2.Spec.IntCode.iaidBits n prev).follow (natBits n x ++ rest) =
        some (prev * 2 ^ n + x % 2 ^ n, rest)
  | 0, prev, x, rest => by simp [JBIG2.Spec.IntCode.iaidBits, natBits, Proc.follow, Nat.mod_one]
  | n + 1, prev, x, rest => by
    simp only [JBIG2.Spec.IntCode.iaidBits, natBits, List.cons_append, Proc.follow,
      iaidBits_follow n _ x rest, bit_toNat, acc_step]

/-! ## Range selection (Table A.1) -/

/-- The range prefix: following `selectRange` along the encoder's prefix for magnitude `m`
selects the range the encoder chose. -/
theorem selectRange_follow (m : Nat) (rest : List Bool) :
    ∀ (prev : Nat) (l : List (Nat × Nat)), ∃ p,
      (selectRange prev l).follow ((prefixFor m l).1 ++ rest) =
        some (((prefixFor m l).2, p), rest)
  | prev, [] => ⟨prev, rfl⟩
  | prev, [(_, _)] => ⟨prev, rfl⟩
  | prev, (n, off) :: r' :: rs => by
    by_cases hm : m < off + 2 ^ n
    · refine ⟨nextPrev prev false, ?_⟩
      simp only [prefixFor, hm, ↓reduceIte, selectRange, List.cons_append, List.nil_append,
        Proc.follow, Bool.false_eq_true]
    · obtain ⟨p, hp⟩ := selectRange_follow m rest (nextPrev prev true) (r' :: rs)
      refine ⟨p, ?_⟩
      simp only [prefixFor, hm, ↓reduceIte, selectRange, List.cons_append, Proc.follow] at hp ⊢
      exact hp

/-- **Table A.1 covers `0 … maxMagnitude`.** For a magnitude `m ≤ maxMagnitude`, the range
`(n, off)` the encoder selects satisfies `off ≤ m < off + 2^n`. -/
theorem prefixFor_ranges (m : Nat) (hm : m ≤ maxMagnitude) :
    (prefixFor m ranges).2.2 ≤ m ∧ m < (prefixFor m ranges).2.2 + 2 ^ (prefixFor m ranges).2.1 := by
  simp only [maxMagnitude] at hm
  simp only [ranges, prefixFor]
  repeat' (split <;> rename_i h)
  all_goals (simp only at *; omega)

/-! ## A.2: the `IAx` decision-level inversion -/

/-- `v` is codable by an `IAx` procedure: OOB, or an integer of magnitude at most
`maxMagnitude = 4436 + 2³² − 1`. -/
def IAxInRange : Option Int → Prop
  | none => True
  | some w => w.natAbs ≤ maxMagnitude

/-- **C3 at the decision level, `IAx`.** For OOB and for every `v` with
`|v| ≤ maxMagnitude`, following the `IAx` decision tree along the reference encoder's
decisions consumes them all and returns `v`. -/
theorem iaxProc_follow (v : Option Int) (hv : IAxInRange v) :
    iaxProc.follow (iaxBits v) = some (v, []) := by
  cases v with
  | none => rfl
  | some w =>
    simp only [IAxInRange] at hv
    obtain ⟨hlo, hhi⟩ := prefixFor_ranges w.natAbs hv
    obtain ⟨p, hp⟩ := selectRange_follow w.natAbs
      (natBits (prefixFor w.natAbs ranges).2.1 (w.natAbs - (prefixFor w.natAbs ranges).2.2))
      (nextPrev 1 (decide (w < 0))) ranges
    simp only [iaxBits]
    generalize prefixFor w.natAbs ranges = pr at hlo hhi hp ⊢
    obtain ⟨pre, n, off⟩ := pr
    dsimp only at hlo hhi hp ⊢
    obtain ⟨q, hq⟩ := readBits_follow n p 0 (w.natAbs - off) []
    rw [List.append_nil] at hq
    unfold iaxProc readBit
    simp only [Proc.bind, Proc.follow, List.cons_append]
    rw [follow_bind _ _ _ _ _ hp]
    dsimp only
    rw [follow_bind _ _ _ _ _ hq]
    have hmod : (w.natAbs - off) % 2 ^ n = w.natAbs - off := Nat.mod_eq_of_lt (by omega)
    have hsum : off + (0 * 2 ^ n + (w.natAbs - off) % 2 ^ n) = w.natAbs := by
      rw [hmod]; omega
    simp only [Proc.follow, hsum, iaxResult]
    by_cases hw : w < 0
    · have h0 : w.natAbs ≠ 0 := by omega
      simp only [hw, decide_true, ↓reduceIte, h0, Option.some.injEq, Prod.mk.injEq, and_true]
      omega
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq, and_true]
      omega

/-- `iaxProc_follow` with further decisions after the value: they are left unconsumed. -/
theorem iaxProc_follow_append (v : Option Int) (hv : IAxInRange v) (rest : List Bool) :
    iaxProc.follow (iaxBits v ++ rest) = some (v, rest) := by
  simpa using follow_append iaxProc (iaxBits v) [] rest v (iaxProc_follow v hv)

/-! ## A.3: the `IAID` decision-level inversion -/

/-- **C3 at the decision level, `IAID`.** At every code length `len` and for every symbol ID
`id < 2^len`, following the `IAID` decision tree along the reference encoder's decisions
consumes them all and returns `id`. -/
theorem iaidProc_follow (len id : Nat) (h : id < 2 ^ len) :
    (iaidProc len).follow (JBIG2.Encode.IntCode.iaidBits len id) = some (id, []) := by
  have hb := iaidBits_follow len 1 id []
  rw [List.append_nil] at hb
  unfold iaidProc JBIG2.Encode.IntCode.iaidBits
  rw [follow_bind _ _ _ _ _ hb]
  simp only [Proc.follow, Nat.one_mul, Nat.mod_eq_of_lt h, Option.some.injEq, Prod.mk.injEq,
    and_true]
  omega

/-- `iaidProc_follow` with further decisions after the symbol ID: they are left
unconsumed. -/
theorem iaidProc_follow_append (len id : Nat) (h : id < 2 ^ len) (rest : List Bool) :
    (iaidProc len).follow (JBIG2.Encode.IntCode.iaidBits len id ++ rest) = some (id, rest) := by
  simpa using follow_append (iaidProc len) _ [] rest id (iaidProc_follow len id h)

/-! ## C3: byte-level round trips -/

/-- **C3, `IAx`, one value.** For OOB and for every integer `v` with `|v| ≤ 4436 + 2³² − 1`:
the reference encoder codes `v` in an `IAx` procedure's 512 fresh contexts and terminates the
MQ code-word with T.88's `FLUSH`; the spec `IAx` decoder, started on these bytes with 512 fresh
contexts, returns `v`. -/
theorem c3_iax_roundTrip (v : Option Int) (hv : IAxInRange v) :
    (decodeIAx (initdec (encodeFresh iaxContexts (encodeIAx v)))
      (freshContexts iaxContexts)).1 = v := by
  have hf := iaxProc_follow v hv
  have c1 := roundTripFresh iaxContexts (encodeIAx v)
  simp only [decodeFresh, encodeIAx, label_snd_exact _ _ _ hf] at c1
  have hrun := run_mqStep_of_follow iaxProc (iaxBits v) v hf _ _ c1
  simp only [decodeIAx, encodeIAx, hrun]

/-- **C3, `IAx`, sequences on one context list.** For every list `vs` of values, each OOB or
of magnitude at most `4436 + 2³² − 1`: coding them one after the other with one `IAx`
procedure (its 512 contexts, fresh at the start) and decoding the bytes with the spec `IAx`
decoder returns `vs`. -/
theorem c3_iax_roundTrip_seq (vs : List (Option Int)) (hv : ∀ v ∈ vs, IAxInRange v) :
    decodeIntsFresh (encodeInts vs) vs.length = vs :=
  runN_fresh_roundTrip iaxProc iaxBits iaxContexts vs
    (fun v hm => iaxProc_follow v (hv v hm))

/-- **C3, `IAID`, one symbol ID.** At every code length `len` and for every `id < 2^len`: the
reference encoder codes `id` in the `IAID` procedure's `2^len` fresh contexts (T.88 `FLUSH`);
the spec `IAID` decoder, started on these bytes with `2^len` fresh contexts, returns `id`. -/
theorem c3_iaid_roundTrip (len id : Nat) (h : id < 2 ^ len) :
    (decodeIAID len (initdec (encodeFresh (2 ^ len) (encodeIAID len id)))
      (freshContexts (2 ^ len))).1 = id := by
  have hf := iaidProc_follow len id h
  have c1 := roundTripFresh (2 ^ len) (encodeIAID len id)
  simp only [decodeFresh, encodeIAID, label_snd_exact _ _ _ hf] at c1
  have hrun := run_mqStep_of_follow (iaidProc len) _ id hf _ _ c1
  simp only [decodeIAID, encodeIAID, hrun]

/-- **C3, `IAID`, sequences on one context list.** At every code length `len`, for every list
`ids` of symbol IDs below `2^len`: coding them one after the other with the `IAID` procedure
(`2^len` contexts, fresh at the start) and decoding the bytes with the spec `IAID` decoder
returns `ids`. -/
theorem c3_iaid_roundTrip_seq (len : Nat) (ids : List Nat) (h : ∀ id ∈ ids, id < 2 ^ len) :
    decodeIdsFresh (encodeIds len ids) len ids.length = ids :=
  runN_fresh_roundTrip (iaidProc len) (JBIG2.Encode.IntCode.iaidBits len) (2 ^ len) ids
    (fun id hm => iaidProc_follow len id (h id hm))

end JBIG2.Spec.IntCodeRoundTrip
