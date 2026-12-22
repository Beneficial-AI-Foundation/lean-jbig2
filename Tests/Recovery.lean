import JBIG2.Recovery
import Tests.Decode

/-!
# Local recovery tests (Plan.md §4 S5, §7, T.88 7.1, 7.2.4, 7.4 and Annex D)

Check surviving pixels, exact diagnostics, reference lifetimes, page selection
and fatal boundaries through the public file and embedded entry points.
-/

namespace JBIG2.Tests.Recovery

open JBIG2.Tests.Decode

private def solid (x : Nat) : List UInt8 :=
  genericData 2 2 x 0 .xor (fun _ _ => true) true

-- The truncated four-column region overlaps the first painted strip. The
-- last strip is independent. Only the outer two columns at each end change.
private def damaged (fill random : Bool) : ByteArray :=
  let shortPayload := (genericData 4 2 1 0 .xor patA true).take 18
  mkFile [seg 0 .pageInfo 1 (pageInfo 8 2 fill false 0 .xor),
    seg 1 .immediateGeneric 1 (solid 0), seg 2 .immediateGeneric 1 shortPayload,
    seg 3 .immediateGeneric 1 (solid 6), seg 4 .endOfPage 1 [],
    seg 5 .pageInfo 2 (pageInfo 1 1 true), seg 6 .endOfPage 2 [], seg 7 .endOfFile 0 []] 2 random

private def painting : IO Nat := do
  let mut f := 0
  for fill in [false, true] do
    for random in [false, true] do
      let L := Limits.default
      let bytes := damaged fill random
      let label := s!"recovery default={fill} random={random}"
      f := f + (← expect label
        (match decodeFile L bytes, decodeFileRecovering L bytes with
         | .error e, .ok out =>
           e.kind == .truncated && e.stage == .mmr &&
           out.issues == #[⟨2, 1, .main, e⟩] &&
           match out.value with
           | #[p, q] => p.number == 1 && q.number == 2 &&
             hasPixels q.bitmap 1 1 (fun _ _ => true) &&
             hasPixels p.bitmap 8 2 (fun x _ => fill != (x < 2 || x ≥ 6))
           | _ => false
         | _, _ => false))
      f := f + (← expect s!"{label} selection"
        (match decodeFileRecovering L bytes (.only 2) with
         | .ok out => out.issues.isEmpty &&
           match out.value with
           | #[p] => p.number == 2 && hasPixels p.bitmap 1 1 (fun _ _ => true)
           | _ => false
         | _ => false))
      f := f + (← expect s!"{label} later budget failure"
        (failsWith (decodeFileRecovering { maxDecodedBytes := 2 } bytes)
          (.limitExceeded .decodedBytes) .page (fun e => e.a == 3 && e.b == 2)))
  return f

private def embedded : IO Nat := do
  let (header, data) := seg 0 .patternDict 0 [] (retain := ret true false)
  let globals := some (pack (header ++ data))
  let info := seg 1 .pageInfo 1 (pageInfo 4 2 false false 0 .xor)
  let dep := seg 2 .immediateHalftone 1 [] (refs := [0])
  let good := seg 3 .immediateGeneric 1 (solid 1)
  let bytes := pack ([info, dep, good].flatMap fun (h, d) => h ++ d)
  let L := { Limits.default with maxSegments := 4 }
  let mut f := 0
  f := f + (← expect "recovery global failure, dependent issue, independent painting"
    (match decodeEmbedded L globals bytes, decodeEmbeddedRecovering L globals bytes with
     | .error e, .ok out =>
       e.kind == .truncated &&
       out.issues == #[⟨0, 0, .globals, e⟩, ⟨2, 1, .main, .malformed .segment 30 2 0⟩] &&
       hasPixels out.value.bitmap 4 2 (fun x _ => x == 1 || x == 2)
     | _, _ => false))
  f := f + (← expect "recovery still counts globals against maxSegments"
    (failsWith (decodeEmbeddedRecovering { maxSegments := 3 } globals bytes)
      (.limitExceeded .segments) .file))
  f := f + (← expect "recovery does not repair a missing graph edge"
    (failsWith (decodeEmbeddedRecovering L none bytes) .malformed .segmentGraph))
  let clean := pack ([info, good].flatMap fun (h, d) => h ++ d)
  f := f + (← expect "recovery clean embedded image"
    (match decodeEmbedded L none clean, decodeEmbeddedRecovering L none clean with
     | .ok p, .ok out => out.issues.isEmpty && p.bitmap.data == out.value.bitmap.data
     | _, _ => false))
  return f

private def retention : IO Nat := do
  let intermediate (i : Nat) := seg i .intermediateGeneric 1
    (genericData 1 1 0 0 .or patA true) (retain := ret true false)
  -- Even though its retention bit is set, the first intermediate region
  -- must be consumed by the failed refinement to leave room for the second.
  let bytes := mkFile [seg 0 .pageInfo 1 (pageInfo 1 1), intermediate 1,
    seg 2 .immediateRefine 1 [] (refs := [1]) (retain := ret false true),
    intermediate 3, seg 4 .endOfPage 1 [], seg 5 .endOfFile 0 []] 1
  let L : Limits := { maxRetainedBytes := 2 }
  let mut f := 0
  f := f + (← expect "recovery consumes the failed refinement's reference"
    (match decodeFile L bytes, decodeFileRecovering L bytes with
     | .error e, .ok out => e.kind == .truncated && out.issues == #[⟨2, 1, .main, e⟩]
     | _, _ => false))
  f := f + (← expect "recovery cannot discard an over-budget intermediate"
    (failsWith (decodeFileRecovering { maxRetainedBytes := 1 } bytes)
      (.limitExceeded .retainedBytes) .page))
  return f

private def fatal : IO Nat := do
  let mut f := 0
  let L := Limits.default
  let file (body : List UInt8) := mkFile [seg 0 .pageInfo 1 (pageInfo 4 2),
    seg 1 .immediateGeneric 1 body, seg 2 .endOfPage 1 [], seg 3 .endOfFile 0 []] 1
  let color := file ((solid 0).take 16 ++ [12] ++ (solid 0).drop 17)
  f := f + (← expect "recovery cannot skip unsupported colour"
    (failsWith (decodeFileRecovering L color) .unsupported .segment))
  let oversized := file (genericData 5 1 0 0 .or patA true)
  f := f + (← expect "recovery cannot skip oversized region"
    (failsWith (decodeFileRecovering { maxPageSide := 4 } oversized)
      (.limitExceeded .pageSide) .mmr (fun e => e.a == 5 && e.b == 4)))
  -- The marker delimits an unknown-length MMR region. The forbidden
  -- nonzero template must remain fatal even after finding that marker.
  let bad := (solid 0).take 17 ++ [3, 0, 0] ++ be32 2
  let unknown := mkFile [seg 0 .pageInfo 1 (pageInfo 4 2),
    seg 1 .immediateGeneric 1 bad true, seg 2 .endOfPage 1 [], seg 3 .endOfFile 0 []] 1
  f := f + (← expect "recovery cannot skip an unknown-length failure"
    (failsWith (decodeFileRecovering L unknown) .malformed .segment (·.b == 7)))
  let truncated := pack (segHeader 0 .immediateGeneric 1 (some 32) ++ [1])
  f := f + (← expect "recovery cannot skip a truncated frame"
    (match decodeEmbedded L none truncated, decodeEmbeddedRecovering L none truncated with
     | .error a, .error b => a.kind == .truncated && a == b
     | _, _ => false))
  let root : System.FilePath := "corpus/files/artifex-tests/jbig2"
  if ← root.pathExists then
    for (name, err) in [("042_13.jb2", Error.malformed .symbolDict 5837 11 1),
                        ("042_14.jb2", Error.malformed .huffman 7735)] do
      let bytes ← IO.FS.readBinFile (root / name)
      f := f + (← expect s!"recovery keeps legacy refusal {name}"
        (match decodeFileRecovering L bytes with
         | .error e => e == err
         | _ => false))
  return f

/-- Check recoverable and fatal failures in all three organizations. -/
def run : IO Nat := do
  return (← painting) + (← embedded) + (← retention) + (← fatal)

end JBIG2.Tests.Recovery
