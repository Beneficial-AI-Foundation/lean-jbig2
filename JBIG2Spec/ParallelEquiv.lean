import JBIG2.Parallel

/-!
# Exact equivalence for parallel page payloads (Plan.md §6.9, T.88 7.1, 7.4.6, clause 8)

The task changes when an immediate generic region is evaluated. The control procedure
still observes its result at the original node. The proof works for arbitrary states
and node lists, including skipped nodes, early stop and the first error.
-/

namespace JBIG2.Parallel

open Control

private theorem prepare_step (L : Limits) (opt : DecodeOptions) (inp : Input)
    (st : State) (i : Nat) (n : Node) :
    Control.step L opt inp st i n (prepare L inp n) = Control.step L opt inp st i n fast := by
  unfold prepare
  split
  · rename_i h
    simp only [immediate, Bool.or_eq_true, beq_iff_eq] at h
    cases hr : fast.dataReader inp n.seg with
    | error => rfl
    | ok r =>
      rcases h with h | h <;> simp only [Control.step, h, cached, hr] <;> rfl
  · rfl

private theorem pair_eq (L : Limits) (opt : DecodeOptions) (inp : Input)
    (i : Nat) (n : Node) (f : Unit → Except Error Next) :
    pair L opt inp i n f = advance L opt inp i n fast (f ()) := by
  change advance L opt inp i n (prepare L inp n) (f ()) = _
  cases f () with
  | error => rfl
  | ok next =>
    cases next with
    | stop => rfl
    | cont => simp only [advance, prepare_step]

private def serial (L : Limits) (opt : DecodeOptions) (inp : Input)
    (ns : List Node) (i : Nat) : Except Error Next → Except Error State
  | .error e => .error e
  | .ok (.stop st) => .ok st
  | .ok (.cont st) => walkWith fast L opt inp ns i st

private theorem serial_cons (L : Limits) (opt : DecodeOptions) (inp : Input)
    (i : Nat) (n : Node) (ns : List Node) (prev : Except Error Next) :
    serial L opt inp (n :: ns) i prev =
      serial L opt inp ns (i + 1) (advance L opt inp i n fast prev) := by
  cases prev with
  | error => rfl
  | ok next =>
    cases next with
    | stop => rfl
    | cont st =>
      simp only [serial, walkWith, advance]
      split
      · cases Control.step L opt inp st i n fast with
        | error => rfl
        | ok out =>
          cases out with
          | stop => rfl
          | cont st2 =>
            dsimp only
            let next := releaseReferred opt st2 n
            cases L.check .retainedBytes (next.retained + next.buffered) .page n.seg.dataStart <;> rfl
      · rfl

private theorem walk_eq (L : Limits) (opt : DecodeOptions) (inp : Input)
    (ns : List Node) (i : Nat) (prev : Except Error Next) :
    walk L opt inp ns i prev = serial L opt inp ns i prev := by
  fun_induction walk <;> try rfl
  all_goals rename_i ih; rw [ih]; simp only [pair_eq, serial_cons] <;> rfl

end JBIG2.Parallel

namespace JBIG2

/-- Parallel and sequential decoding agree on every file. This includes all page
metadata and bitmap bytes on success, or the complete first error on failure. -/
theorem decodeFileParallel_eq (L : Limits) (bytes : ByteArray) (opt : DecodeOptions) :
    decodeFileParallel L bytes opt = decodeFile L bytes opt := by
  simp only [decodeFileParallel, decodeFile, decodeFileWith, Parallel.decodeStructure,
    decodeStructure, Parallel.walk_eq, Parallel.serial]

end JBIG2
