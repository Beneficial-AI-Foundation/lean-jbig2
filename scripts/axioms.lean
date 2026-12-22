/-
Axiom audit, run by `scripts/check-hygiene.sh` via `lake env lean scripts/axioms.lean`
(Plan.md section 3 rule 1, task 0.3; adapted from jpeg2000-lean@e8114f5).

Every top-level theorem of the project must depend only on `propext`, `Classical.choice` and
`Quot.sound` (CLAUDE.md "Integrity rules", Plan.md section 3).  The guard parses the output of
this file and fails on any other axiom (including `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler` and the auxiliary axioms `native_decide` creates), and on any
`#print axioms` line that produced no result.  `scripts/hygiene.py` also fails if a
non-private `theorem` in `JBIG2/` or `JBIG2Spec/` is not listed here.

To add a check: make sure the module is reachable from the imports below (the umbrellas
import every module), then add one line
    #print axioms Namespace.theorem_name
under a comment naming the task.  `#print axioms` also works on a `def` (useful for public
entry points).  This file is a shared registry (CLAUDE.md): subagents report the lines to add;
the orchestrator adds them.  It is outside the libraries and never imported.
-/
import JBIG2
import JBIG2Spec
import JBIG2Encode

/-! ## Guard self-check

Two theorems defined here so that the check exercises a real `#print axioms` result even
before the project has theorems: one with no axioms, one that uses all three allowed ones. -/

namespace AxiomsSelfCheck

/-- No axioms at all. -/
theorem noAxioms (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- Excluded middle: depends on `propext`, `Classical.choice`, `Quot.sound`. -/
theorem allowedAxioms (p : Prop) : p ∨ ¬p := Classical.em p

end AxiomsSelfCheck

#print axioms AxiomsSelfCheck.noAxioms
#print axioms AxiomsSelfCheck.allowedAxioms

/-! ## Project theorems (one line per top-level theorem, grouped by task) -/

-- Phase 0, task 0.2: limits (JBIG2/Limits.lean)
#print axioms JBIG2.Limits.check_ok_iff
#print axioms JBIG2.Limits.check_error
#print axioms JBIG2.Limits.check_eq_error_iff
#print axioms JBIG2.Limits.tight_le_default
#print axioms JBIG2.Limits.tight_pos
