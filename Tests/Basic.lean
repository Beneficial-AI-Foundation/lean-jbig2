import JBIG2.Error
import JBIG2.Limits

/-!
# Unit tests: `Limits` and `Error` (Plan.md §3 rules 3 and 6, §4 S3; task 0.2)

Checks the documented defaults, the `tight` variant, the `Limits.get` mapping, `Limits.check`
at its boundary (equal to the bound, one above) and the fields of the errors it returns.
-/

namespace JBIG2.Tests.Basic

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL basic: {name}"
  return 1

/-- Whether an `Except` is `.ok`. -/
def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- The error of an `Except`, if any (`Except` has no `BEq` instance). -/
def err? {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- All limit kinds, for exhaustive checks. -/
def allKinds : List LimitKind :=
  [.pageSide, .pageArea, .pages, .segments, .referredSegments, .symbolsPerDict,
   .symbolsTotal, .symbolSide, .textInstances, .patterns, .gridCells, .huffmanLines,
   .retainedBytes, .decodedBytes, .work]

/-- Checks of the default and tight limits and of `get`. -/
def runLimits : IO Nat := do
  let d := Limits.default
  let t := Limits.tight
  let mut f := 0
  f := f + (← expect "default page side = 2^17" (d.maxPageSide == 131072))
  f := f + (← expect "default page area = 2^30" (d.maxPageArea == 1073741824))
  f := f + (← expect "default admits A0 at 600 dpi"
    (19866 ≤ d.maxPageSide && 28087 ≤ d.maxPageSide && 19866 * 28087 ≤ d.maxPageArea))
  f := f + (← expect "default symbols total = 2^20" (d.maxSymbolsTotal == 1048576))
  f := f + (← expect "default grid cells = 2^24" (d.maxGridCells == 16777216))
  f := f + (← expect "default decoded bytes = 2^30" (d.maxDecodedBytes == 1073741824))
  f := f + (← expect "default work = 2^34" (d.maxWork == 17179869184))
  let custom := { d with maxWork := 100, workBase := 10, workPerByte := 3 }
  f := f + (← expect "segment work base, relative allowance and absolute cap"
    ((custom.forSegment 0).maxWork == 10 && (custom.forSegment 29).maxWork == 97 &&
     (custom.forSegment 30).maxWork == 100 && (custom.forSegment (1 <<< 64)).maxWork == 100 &&
     ({ custom with maxWork := 1 }.forSegment 0).maxWork == 1))
  f := f + (← expect "default = {}" (d == ({} : Limits)))
  f := f + (← expect "tight ≤ default for every kind"
    (allKinds.all fun k => t.get k ≤ d.get k))
  f := f + (← expect "tight positive" (allKinds.all fun k => 0 < t.get k))
  f := f + (← expect "tight ≠ default" (t != d))
  f := f + (← expect "get pageSide" (d.get .pageSide == d.maxPageSide))
  f := f + (← expect "get symbolsTotal" (d.get .symbolsTotal == d.maxSymbolsTotal))
  f := f + (← expect "get work (tight)" (t.get .work == t.maxWork))
  f := f + (← expect "kinds distinct" (allKinds.eraseDups.length == 15))
  return f

/-- Checks of `Limits.check` at the boundary and of the errors it returns. -/
def runCheck : IO Nat := do
  let d := Limits.default
  let t := Limits.tight
  let mut f := 0
  f := f + (← expect "check at bound ok" (isOk (d.check .pageSide 131072 .page 10)))
  f := f + (← expect "check below bound ok" (isOk (d.check .pageSide 3 .page)))
  f := f + (← expect "check zero ok" (isOk (t.check .segments 0 .segment)))
  f := f + (← expect "check at bound ok, every kind"
    (allKinds.all fun k => isOk (t.check k (t.get k) .decode)))
  f := f + (← expect "check bound + 1 fails, every kind"
    (allKinds.all fun k =>
      err? (t.check k (t.get k + 1) .decode 7) ==
        some { kind := .limitExceeded k, stage := .decode, offset := 7,
               a := t.get k + 1, b := t.get k }))
  -- the summed symbol count of the FORCEDENTRY class does not wrap
  let huge := 0xFFFFFFFF + 2
  let e := err? (d.check .symbolsTotal huge .text 100)
  f := f + (← expect "check over bound fails"
    (e == some (Error.limitExceeded .symbolsTotal .text 100 huge 1048576)))
  match e with
  | some e =>
    f := f + (← expect "limit error kind" (e.kind == .limitExceeded .symbolsTotal))
    f := f + (← expect "limit error stage" (e.stage == .text))
    f := f + (← expect "limit error offset" (e.offset == 100))
    f := f + (← expect "limit error requested" (e.a == 4294967297))
    f := f + (← expect "limit error bound" (e.b == 1048576))
    f := f + (← expect "limit error isLimit" e.isLimit)
    f := f + (← expect "limit error limit?" (e.limit? == some .symbolsTotal))
  | none => f := f + (← expect "limit error present" false)
  f := f + (← expect "tight rejects 4097 side"
    (err? (t.check .pageSide 4097 .page) ==
      some (Error.limitExceeded .pageSide .page 0 4097 4096)))
  return f

/-- Checks of the error constructors and classification. -/
def runError : IO Nat := do
  let eT := Error.truncated .file 7
  let eM := Error.malformed .segment 12 3 4
  let eU := Error.unsupported .halftone
  let eL := Error.limitExceeded .gridCells .halftone 40 (1 <<< 32) (1 <<< 24)
  let mut f := 0
  f := f + (← expect "truncated fields"
    (eT.kind == .truncated && eT.stage == .file && eT.offset == 7 && eT.a == 0 && eT.b == 0))
  f := f + (← expect "malformed fields"
    (eM.kind == .malformed && eM.stage == .segment && eM.offset == 12 && eM.a == 3
      && eM.b == 4))
  f := f + (← expect "unsupported fields"
    (eU.kind == .unsupported && eU.stage == .halftone && eU.offset == 0))
  f := f + (← expect "isLimit" (eL.isLimit && !eT.isLimit && !eM.isLimit && !eU.isLimit))
  f := f + (← expect "limit?" (eL.limit? == some .gridCells && eM.limit? == none))
  f := f + (← expect "DecidableEq distinguishes" (eT != eM && eL == eL))
  f := f + (← expect "limit kinds distinguish errors"
    (eL != Error.limitExceeded .patterns .halftone 40 (1 <<< 32) (1 <<< 24)))
  f := f + (← expect "default error" ((default : Error).offset == 0))
  return f

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  return (← runLimits) + (← runCheck) + (← runError)

end JBIG2.Tests.Basic
