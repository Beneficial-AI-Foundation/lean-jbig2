import JBIG2.Lenient
import Tests.Decode

/-!
# Conservative leniency tests (Plan.md §7, task 11.3, T.88 7.2.4, 7.4.8 and Annex D)

The hand-built files include a strict success that the raw lenient preset
rejects at the same retention cap. Each case also exercises its embedded
counterpart, including a separate globals buffer for the dictionary.
-/

namespace JBIG2.Tests.Lenient

open JBIG2.Tests.Decode

private def hasError {α : Type} (result : Except Error α) (expected : Error) : Bool :=
  match result with
  | .error e => e == expected
  | .ok _ => false

-- The page grows to twelve bytes as the text releases the six-byte dictionary.
-- Raw deadRefs retains the dictionary, so it needs eighteen bytes instead.
private def retention : IO Nat := do
  let dict := seg 0 .symbolDict 0 huffDictData (retain := ret true false)
  let body := [seg 1 .pageInfo 1 (pageInfo 12 unknownPageHeight false true 6),
    seg 2 .immediateLosslessText 1 textData (refs := [0]) (retain := ret false false),
    seg 3 .endOfStripe 1 (be32 5)]
  let globals := some (pack (dict.1 ++ dict.2))
  let image := pack (body.flatMap fun (h, d) => h ++ d)
  let L : Limits := { maxRetainedBytes := 12, maxDecodedBytes := 12 }
  let expected := Encode.Text.compose textParams textPlan
  let ok (p : Page) := p.number == 1 && p.bitmap.toSpec == expected
  let mut f := 0
  for random in [false, true] do
    let file := mkFile (dict :: body ++ [seg 4 .endOfPage 1 [], seg 5 .endOfFile 0 []]) 1 random
    let off := 66 + dict.2.length + (if random then 33 else 0)
    f := f + (← expect s!"lenient retention file random={random}"
      (hasError (decodeFile L file .lenient) (.limitExceeded .retainedBytes .page off 18 12) &&
        match decodeFile L file, decodeFileLenient L file with
        | .ok #[p], .ok #[q] => ok p && ok q && p.bitmap.data == q.bitmap.data
        | _, _ => false))
  f := f + (← expect "lenient retention with globals"
    (hasError (decodeEmbedded L globals image .lenient)
         (.limitExceeded .retainedBytes .page 42 18 12) &&
      match decodeEmbedded L globals image, decodeEmbeddedLenient L globals image with
      | .ok p, .ok q => ok p && ok q && p.bitmap.data == q.bitmap.data
      | _, _ => false))
  let low := { L with maxRetainedBytes := 11 }
  f := f + (← expect "lenient retry keeps the cap and returns the retry error"
    (hasError (decodeEmbedded low globals image) (.limitExceeded .retainedBytes .page 42 12 11) &&
      hasError (decodeEmbeddedLenient low globals image)
        (.limitExceeded .retainedBytes .page 42 18 11)))
  return f

private def selection : IO Nat := do
  let L := Limits.default
  let first := [seg 0 .pageInfo 1 (pageInfo 16 8), seg 1 .immediateGeneric 1
    (genericData 16 8 0 0 .xor patC false)]
  let second := seg 3 .pageInfo 2 (pageInfo 8 3 true)
  let file := mkFile (first ++ [seg 2 .endOfPage 1 [], second, seg 4 .endOfPage 2 [],
    seg 5 .endOfFile 0 []]) 2
  let image := pack ((first ++ [second]).flatMap fun (h, d) => h ++ d)
  let mut f := 0
  f := f + (← expect "lenient file retry honors selected page and accepts XOR"
    (failsWith (decodeFile L file { pages := .only 1 }) .malformed .page (·.b == 1) &&
      onePageIs (decodeFileLenient L file (.only 1)) 16 8 patC))
  f := f + (← expect "lenient embedded retry chooses the first page and accepts XOR"
    (hasError (decodeEmbedded L none image) (.malformed .decode 0 2 2) &&
      match decodeEmbeddedLenient L none image with
      | .ok p => p.number == 1 && hasPixels p.bitmap 16 8 patC
      | _ => false))
  f := f + (← expect "lenient explicit second page skips malformed first page"
    (match decodeFileLenient L file (.only 2), decodeEmbeddedLenient L none image (.only 2) with
     | .ok #[p], .ok q => p.number == 2 && q.number == 2 && p.bitmap.data == q.bitmap.data &&
         hasPixels p.bitmap 8 3 (fun _ _ => true)
     | _, _ => false))
  let missing := Error.malformed .decode 0 9 3
  f := f + (← expect "lenient missing selection still fails"
    (hasError (decodeFileLenient L file (.only 9)) missing &&
      hasError (decodeEmbeddedLenient L none image (.only 9)) missing))
  return f

private def legacy : IO Nat := do
  let root : System.FilePath := "corpus/files/artifex-tests/jbig2"
  if !(← root.pathExists) then return 0
  let mut f := 0
  for (name, err) in [("042_13.jb2", Error.malformed .symbolDict 5837 11 1),
                      ("042_14.jb2", Error.malformed .huffman 7735)] do
    let bytes ← IO.FS.readBinFile (root / name)
    f := f + (← expect s!"lenient keeps the legacy refusal for {name}"
      (hasError (decodeFileLenient Limits.default bytes) err))
  return f

/-- Check strict successes, tolerant retries, limits and legacy refusals. -/
def run : IO Nat := do
  return (← retention) + (← selection) + (← legacy)

end JBIG2.Tests.Lenient
