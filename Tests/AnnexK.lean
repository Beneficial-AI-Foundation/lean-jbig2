import Tests.AnnexH

/-!
# Annex K conformance data (Plan.md §§1 and 8.2, T.88 08/2018 Table K.1)

Check the exact refusals documented in `docs/annex-h-audit.md` (TT1) and
`docs/annex-k-audit.md` (TT2–TT7). TT8 tests the colour exclusion in Plan.md §1.
Compare TT9 and TT10 with their reconstructed BMPs. Separately compare the H.1
stream with all three TT1 BMPs. The H.1 and TT1 inputs differ by two bytes.
-/

namespace JBIG2.Tests.AnnexK

open JBIG2.Tests.Decode (expect errorLine)
open JBIG2.Tests.AnnexH (parseBmp comparePage u16le u32le)

private def root : System.FilePath := "corpus/files/t88-annex-k"

-- Table K.1 uses an uppercase C for TT1, but the ZIP uses lowercase.
private def refusals : List (String × Error) :=
  [("codeStreamTest1_TT1", Error.truncated .text 179 2 0),
   ("codeStreamTest1_TT2", Error.truncated .mmr 68 0 0),
   ("codeStreamTest1_TT3", Error.malformed .symbolDict 91 0 9),
   ("codeStreamTest1_TT4", Error.malformed .symbolDict 91 0 9),
   ("codeStreamTest1_TT5", Error.malformed .symbolDict 86 0 9),
   ("codeStreamTest2_TT6", Error.malformed .symbolDict 85 0 9),
   ("codeStreamTest1_TT7", Error.malformed .symbolDict 91 0 9)]

private def checkRefusal (stem : String) (expected : Error) : IO Nat := do
  let path := root / s!"{stem}.jb2"
  if !(← path.pathExists) then return ← expect s!"Annex K missing {path}" false
  match decodeFile Limits.default (← IO.FS.readBinFile path) .strict with
  | .ok _ => expect s!"Annex K {stem} decoded, expected {errorLine expected}" false
  | .error e =>
    expect s!"Annex K {stem} expected {errorLine expected}, got {errorLine e}" (e == expected)

private def checkStream (path : System.FilePath) (stem : String) (count : Nat) : IO Nat := do
  if !(← path.pathExists) then return ← expect s!"Annex K missing {path}" false
  match decodeFile Limits.default (← IO.FS.readBinFile path) .strict with
  | .error e => expect s!"{path} failed with {errorLine e}" false
  | .ok pages =>
    let mut failures ← expect s!"{path} expected {count} pages, got {pages.size}"
      (pages.size == count)
    for i in [0:count] do
      let some page := pages[i]? | continue
      let bmp := root / s!"{stem}_TT0{i}.bmp"
      if !(← bmp.pathExists) then
        failures := failures + (← expect s!"Annex K missing {bmp}" false)
        continue
      match parseBmp (← IO.FS.readBinFile bmp) with
      | .error e => failures := failures + (← expect s!"Annex K {bmp} unreadable ({e})" false)
      | .ok ref =>
        if let some why := comparePage page ref then
          failures := failures + (← expect s!"{path} page {i + 1} vs {bmp}, {why}" false)
    return failures

private def checkColour : IO Nat := do
  let bmp := root / "codeStreamTest3_TT8_TT00.bmp"
  if !(← bmp.pathExists) then return ← expect s!"Annex K missing {bmp}" false
  let d ← IO.FS.readBinFile bmp
  -- BITMAPINFOHEADER, one plane, uncompressed RGB, 114 bytes per row padded to 116.
  let failures ← expect "Annex K TT8 expected a 38×8 24-bit RGB reference"
    (u16le d 0 == 0x4D42 && u32le d 10 == 54 && u32le d 14 == 40 &&
      u32le d 18 == 38 && u32le d 22 == 8 && u16le d 26 == 1 && u16le d 28 == 24 &&
      u32le d 30 == 0 && d.size == 54 + 116 * 8)
  -- The page information at byte 24 carries the colour flag at offset 16.
  return failures + (← checkRefusal "codeStreamTest3_TT8" (Error.unsupported .page 40 0x81))

/-- Run every Table K.1 case, even in the default corpus sample. -/
def run : IO Nat := do
  if !(← root.pathExists) then
    IO.println "  annexk: t88-annex-k absent, skipped"
    return 0
  let mut rejected := 0
  for (stem, expected) in refusals do
    rejected := rejected + (← checkRefusal stem expected)
  if rejected == 0 then
    IO.println "  annexk: TT1–TT7 rejected with all 7 audited diagnostics"
  let colour ← checkColour
  if colour == 0 then
    IO.println "  annexk: TT8 RGB header checked, colour rejected as unsupported"
  let mut pages := 0
  for stem in ["F01_200_TT9", "F01_200_TT10"] do
    pages := pages + (← checkStream (root / s!"{stem}.jb2") stem 1)
  if pages == 0 then
    IO.println "  annexk: TT9 and TT10 match both reconstructed pages"
  let h1 : System.FilePath := "corpus/files/jbig2dec/annex-h.jbig2"
  if !(← h1.pathExists) then
    IO.println "  annexk: Annex H.1 stream absent, separate comparison skipped"
    return rejected + colour + pages
  let hFailures ← checkStream h1 "codeStreamTest1_TT1" 3
  if hFailures == 0 then
    IO.println "  annexk: separate Annex H.1 stream matches all 3 TT1 reference BMPs"
  return rejected + colour + pages + hFailures

end JBIG2.Tests.AnnexK
