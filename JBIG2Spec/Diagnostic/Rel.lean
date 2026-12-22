import JBIG2.Error

/-!
# Exact error agreement for T.88 text and symbol procedures (Plan §4 C9, C11)
-/

namespace JBIG2.Spec.Diagnostic

/-- Relate successful results by `R` and require identical errors on failure. -/
def Rel {α β : Type} (R : α → β → Prop) : Except Error α → Except Error β → Prop
  | .ok x, .ok y => R x y
  | .error e, .error f => e = f
  | _, _ => False

end JBIG2.Spec.Diagnostic
