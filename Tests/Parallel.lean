import JBIG2.Parallel
import Tests.Control

/-!
# In-file page parallelism (Plan.md §6.9, T.88 7.1, 7.4.6 and Annex D)

Exercise independent MQ and MMR regions on adjacent pages in both organisations,
interleaving, failure order, shared limits and the serial fallbacks. Compare full
errors and the packed contents of every page against the production serial entry.
-/

namespace JBIG2.Tests.Parallel

open JBIG2.Tests.Decode

private def check (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL parallel: {name}"
  return 1

private def same (file : ByteArray) (L : Limits := Limits.default) (opt : DecodeOptions := {}) :
    Bool :=
  match decodeFile L file opt, decodeFileParallel L file opt with
  | .error a, .error b => a == b
  | .ok a, .ok b =>
    a.map (fun p => (p.number, p.defaultPixel, p.bitmap.data)) ==
      b.map (fun p => (p.number, p.defaultPixel, p.bitmap.data)) && pbmFile a == pbmFile b
  | _, _ => false

private def twoPages (random : Bool) (op : CombOp := .or) (bad : Bool := false)
    (unknownLength : Bool := false) : ByteArray :=
  let ty := if unknownLength then SegmentType.immediateGeneric else .immediateLosslessGeneric
  let body := genericData 13 7 4 3 .or patC (!unknownLength) unknownLength
  -- MMR and nonzero template. The worker can parse its header but decoding fails.
  let body := if bad then body.take 17 ++ [3] ++ body.drop 18 else body
  mkFile [seg 0 .pageInfo 1 (pageInfo 48 24),
    seg 1 .immediateGeneric 1 (genericData 48 24 0 0 op patA false),
    seg 2 .endOfPage 1 [], seg 3 .pageInfo 2 (pageInfo 17 11),
    seg 4 ty 2 body unknownLength,
    seg 5 .endOfPage 2 [], seg 6 .endOfFile 0 []] 2 random

-- Check the fixtures actually enter the scheduling paths, including the malformed worker.
private def canSchedule (file : ByteArray) (L : Limits := Limits.default)
    (opt : DecodeOptions := {}) : Bool := Id.run do
  let .ok parsed := parseFile L file | return false
  let .ok graph := validate L parsed opt.graph | return false
  let some a := graph.nodes[1]? | return false
  let some b := graph.nodes[4]? | return false
  let inp : Input := { main := file }
  let some p := graph.nodes[0]? | return false
  let .ok (.cont st) := JBIG2.Parallel.advance L opt inp 0 p JBIG2.Control.fast (.ok (.cont {}))
    | return false
  return JBIG2.Parallel.eligible L opt inp st a b

/-- Run parallel control and error-order checks, returning the failure count. -/
def run : IO Nat := do
  let mut failures := 0
  for random in [false, true] do
    let file := twoPages random
    let label := if random then "random access" else "sequential"
    failures := failures + (← check s!"{label}: MQ and MMR pair"
      (canSchedule file && same file && match decodeFileParallel Limits.default file with
       | .ok #[p, q] =>
         p.number == 1 && q.number == 2 && hasPixels p.bitmap 48 24 patA &&
         hasPixels q.bitmap 17 11 fun x y =>
           4 ≤ x && x < 17 && 3 ≤ y && y < 10 && patC (x - 4) (y - 3)
       | _ => false))
    let bad := twoPages random .or true
    failures := failures + (← check s!"{label}: worker error at original segment"
      (canSchedule bad && same bad &&
        failsWith (decodeFileParallel Limits.default bad) .malformed .segment (·.b == 7)))
    let both := twoPages random .xor true
    failures := failures + (← check s!"{label}: earlier page error wins"
      (canSchedule both && same both &&
        failsWith (decodeFileParallel Limits.default both) .malformed .page (·.b == 1)))
    failures := failures + (← check s!"{label}: tolerant placement reaches worker error"
      (same both Limits.default .lenient &&
        failsWith (decodeFileParallel Limits.default both .lenient) .malformed .segment (·.b == 7)))
    let budget : Limits := { maxDecodedBytes := 160 }
    failures := failures + (← check s!"{label}: cumulative decoded bytes before worker error"
      (canSchedule bad budget && same bad budget &&
        failsWith (decodeFileParallel budget bad) (.limitExceeded .decodedBytes) .page
          (fun e => e.a == 177 && e.b == 160)))
    let tight : Limits := { maxRetainedBytes := 144 }
    failures := failures + (← check s!"{label}: no scratch headroom"
      (!canSchedule file tight && same file tight && (decodeFileParallel tight file).toBool))
    let only : DecodeOptions := { pages := .only 1 }
    failures := failures + (← check s!"{label}: unselected worker error ignored"
      (!canSchedule bad Limits.default only && same bad Limits.default only &&
        (decodeFileParallel Limits.default bad only).toBool))
    let interleaved := mkFile Control.interleavedSegs 3 random
    failures := failures + (← check s!"{label}: interleaved pair and third page"
      (same interleaved && match decodeFileParallel Limits.default interleaved with
       | .ok #[a, b, c] => a.number == 1 && b.number == 2 && c.number == 3
       | _ => false))
    failures := failures + (← check s!"{label}: shared dictionary"
      (same (Control.globalFile false random)))
  let unknown := twoPages false .or false true
  failures := failures + (← check "unknown-length serial fallback"
    (!canSchedule unknown && same unknown && (decodeFileParallel Limits.default unknown).toBool))
  failures := failures + (← check "truncated file" (same ByteArray.empty))
  failures := failures + (← check "absent selection"
    (same (twoPages false) Limits.default { pages := .only 7 }))
  return failures

end JBIG2.Tests.Parallel
