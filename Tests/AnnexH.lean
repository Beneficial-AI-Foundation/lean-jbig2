import JBIG2.Decode
import Tests.Decode

/-!
# Tests: the Annex H.1 example and the conformance groups (Plan.md §8.1, §8.2; task 6.6)

The evidence for the Phase 6 exit (M6): every conformance stream and the Annex H.1 example
decode bit-identically to jbig2dec and to the published reference bitmaps and checksums.
Corpus-backed throughout (skipped when `corpus/files` is absent; run from the repository
root). Every page is produced by `JBIG2.decodeFile` with the strict options unless stated.

1. **Annex H.1** (`annexH`; `jbig2dec/annex-h.jbig2`, the same bytes as SerenityOS's
   `annex-h.jbig2`): three pages of 64×56, 64×56 and 37×8; the document hash equals jbig2dec
   0.20's (`Tests.Decode.annexHHash`); when jbig2dec is usable (probed with `--version`),
   **each page** equals its page of `jbig2dec -t pbm -o` (compared page by page); SerenityOS's
   statement about the stream (`TestImageDecoder.cpp`, recorded in the manifest's `expect`):
   pages 1 and 2 are the same image and page 3 is page 2 from offset (4, 1). **Pending:** the
   reference images published with the stream are the figures of T.88 Annex H.1, and no text
   of T.88 has been obtained (`docs/standard.md` §1, §4) — the suite prints that the
   comparison is pending; it is not faked.
2. **Published checksums** (`checksums`): jbig2dec's `test_jbig2dec.py`
   (`corpus/files/jbig2dec-checksums/test_jbig2dec.py`, read and parsed here, not copied)
   lists 67 UBC streams with the SHA-1 of the file and of the decoded document (SHA-1 over
   the page rasters, padding bits = the default pixel, `Tests.Decode.rasters`). For each
   stream (`artifex-tests/jbig2/` or its `t89-halftone/` extraction): the file's SHA-1 must
   be the published one; the document hash of our pages must be the published one, except
   for `known_WHITE_PAGE_DECODED` (`042_13`, `042_14`: jbig2dec's white page is not a correct
   decode, Gotchas 0.6 — skipped and counted; the streams are non-conforming,
   `docs/deviations-from-spec.md`); when jbig2dec is usable, its live
   `--hash` must also print the published value (the oracle is the one that made the
   table). The 15 T.89 `*-stripe` streams (`Tests.Decode.deadRefsStreams`) break the
   retention rule of 7.2.4: the strict decoder must refuse them (`segmentGraph`) and the
   decoder with `deadRefs := true` must give the published hash (task 6.5's finding).
3. **Reference bitmaps** (`refImages`): the encoder inputs published with the streams, read
   by a small BMP reader (`parseBmp`: 1 bit per pixel, uncompressed, palette entries mapped
   to black when their luma is below 128, bottom-up or top-down rows, rows padded to 4
   bytes) into a raster of `ceil(w/8)`-byte rows with 1 = black and zero padding, compared
   byte for byte with our page (`Bitmap.pbm` with zero padding; on a mismatch the number of
   differing pixels is printed): every `042_*` page against `042.bmp` (1728×2339), every
   `amb_*` page against `amb.bmp` (800×1200), every SerenityOS `bitmap*.jbig2` (117
   streams, one 399×400 page each) against `bmp/bitmap.bmp`. hayro's references are PNG
   files: reading them needs a zlib inflater, which is not trivial, so they are **not**
   compared here (hayro's streams are compared with jbig2dec by `Tests.Decode`).
   `refDeviations` lists the streams whose page may not equal the reference, with the
   strict decoder's exact refusal and the reason (`042_13`, `042_14`: non-conforming, see
   `docs/deviations-from-spec.md`); every other difference is a failure, as is any decode
   error.

## Environment

* `JBIG2_CORPUS=1` — every stream of the groups above (67 checksum streams, 27 + 117
  reference-image streams). Otherwise a fixed sample (`sampleChecksums`, `sampleSerenity`;
  the `042_*`/`amb_*` sample of the checksum part is also compared with its BMP), so that
  `lake exe tests` stays under a minute (task 6.8's convention).
-/

namespace JBIG2.Tests.AnnexH

open JBIG2 JBIG2.Tests.Decode

/-! ## Small readers -/

/-- Little-endian 16-bit value at byte `i` (0 past the end). -/
def u16le (d : ByteArray) (i : Nat) : Nat := (byteAt d i).toNat + 256 * (byteAt d (i + 1)).toNat

/-- Little-endian 32-bit value at byte `i` (0 past the end). -/
def u32le (d : ByteArray) (i : Nat) : Nat := u16le d i + 65536 * u16le d (i + 2)

/-- Little-endian signed 32-bit value at byte `i`. -/
def i32le (d : ByteArray) (i : Nat) : Int :=
  let v := u32le d i
  if v < 2 ^ 31 then v else (v : Int) - 2 ^ 32

/-- Whether `JBIG2_CORPUS=1` asks for every stream (module doc). -/
def corpusAll : IO Bool := return (← IO.getEnv "JBIG2_CORPUS") == some "1"

/-! ## BMP reference images -/

/-- A bi-level image as page rasters: `height` rows of `ceil(width/8)` bytes, most significant
bit first, 1 = black, padding bits 0. -/
structure Raster where
  /-- Width in pixels. -/
  width : Nat
  /-- Height in rows. -/
  height : Nat
  /-- The rows, top first. -/
  data : ByteArray

/-- Reads a 1-bit-per-pixel uncompressed BMP (BITMAPINFOHEADER or later) into a `Raster`: a
palette entry is black when its luma `(299 R + 587 G + 114 B) / 1000` is below 128; a positive
height means bottom-up rows; source rows are padded to 4 bytes. -/
def parseBmp (d : ByteArray) : Except String Raster := do
  if byteAt d 0 != 0x42 || byteAt d 1 != 0x4D then throw "not a BMP file (no BM signature)"
  let off := u32le d 10
  let hs := u32le d 14
  if hs < 40 then throw s!"unsupported BMP header size {hs}"
  let w := i32le d 18
  let h := i32le d 22
  let bpp := u16le d 28
  let comp := u32le d 30
  let colours := u32le d 46
  if bpp != 1 then throw s!"{bpp} bits per pixel (only 1 is read)"
  if comp != 0 then throw s!"compression {comp} (only 0 is read)"
  if w ≤ 0 || h == 0 then throw s!"size {w} × {h}"
  if colours == 1 then throw "a one-entry palette"
  let black (k : Nat) : Bool :=
    let e := 14 + hs + 4 * k
    (114 * (byteAt d e).toNat + 587 * (byteAt d (e + 1)).toNat +
      299 * (byteAt d (e + 2)).toNat) / 1000 < 128
  let b0 := black 0
  let b1 := black 1
  let width := w.toNat
  let height := h.natAbs
  let src := (width + 31) / 32 * 4
  let dst := Bitmap.strideOf width
  if d.size < off + src * height then throw s!"pixel data truncated ({d.size} bytes)"
  let lastMask : UInt8 := if width % 8 == 0 then 0xFF else Bitmap.headMask (width % 8)
  let mut out := ByteArray.emptyWithCapacity (dst * height)
  for y in [0:height] do
    let row := if h < 0 then y else height - 1 - y
    for k in [0:dst] do
      let v := byteAt d (off + row * src + k)
      let px : UInt8 := match b0, b1 with
        | false, true => v
        | true, false => v ^^^ 0xFF
        | false, false => 0
        | true, true => 0xFF
      out := out.push (if k + 1 == dst then px &&& lastMask else px)
  return { width, height, data := out }

/-- The number of set bits of a byte. -/
def popCount (b : UInt8) : Nat := (List.range 8).countP fun k => (b >>> k.toUInt8) &&& 1 == 1

/-- The number of differing pixels of two rasters of the same size (bytes XORed). -/
def diffPixels (a b : ByteArray) : Nat := Id.run do
  let mut n := 0
  for i in [0:max a.size b.size] do
    n := n + popCount (byteAt a i ^^^ byteAt b i)
  return n

/-- Compares a page with a reference raster: `none` when every pixel is equal, else why not. -/
def comparePage (p : Page) (ref : Raster) : Option String :=
  if p.bitmap.width != ref.width || p.bitmap.height != ref.height then
    some s!"page {p.bitmap.width}×{p.bitmap.height}, reference {ref.width}×{ref.height}"
  else
    let mine := p.bitmap.pbm false
    if mine == ref.data then none
    else some s!"{diffPixels mine ref.data} pixels differ"

/-! ## 1. Annex H.1 -/

/-- Annex H.1 (module doc, part 1). -/
def annexH (tool : Bool) : IO Nat := do
  let p : System.FilePath := "corpus/files/jbig2dec/annex-h.jbig2"
  if !(← p.pathExists) then
    IO.println "  annexh: annex-h.jbig2 absent, skipped"
    return 0
  let bytes ← IO.FS.readBinFile p
  let mut f := 0
  match decodeFile Limits.default bytes with
  | .error e => f := f + (← expect s!"annex-h decodes ({errorLine e})" false)
  | .ok pages =>
    let sizes := pages.toList.map fun pg => (pg.bitmap.width, pg.bitmap.height)
    f := f + (← expect s!"annex-h: three pages 64×56, 64×56, 37×8 (got {sizes})"
      (sizes == [(64, 56), (64, 56), (37, 8)]))
    f := f + (← expect "annex-h: document hash = jbig2dec's"
      (sha1 (rasters pages) == annexHHash))
    -- SerenityOS's statement: pages 1 and 2 equal; page 3 = page 2 from (4, 1)
    if h : 2 < pages.size then
      let p1 := pages[0].bitmap
      let p2 := pages[1].bitmap
      let p3 := pages[2].bitmap
      f := f + (← expect "annex-h: pages 1 and 2 are the same image" (p1.data == p2.data))
      f := f + (← expect "annex-h: page 3 = page 2 from offset (4, 1)"
        ((List.range p3.height).all fun y => (List.range p3.width).all fun x =>
          p3.get x y == p2.get (x + 4) (y + 1)))
    if tool then
      match ← runJbig2dec p with
      | some (0, out, err) =>
        if (err.splitOn "FATAL").length > 1 then
          f := f + (← expect "annex-h: jbig2dec reports a fatal error" false)
        let mut off := 0
        for (pg, i) in pages.toList.zipIdx do
          let mine := pbmPage pg
          f := f + (← expect s!"annex-h: page {i + 1} = jbig2dec's page {i + 1}"
            (out.extract off (off + mine.size) == mine))
          off := off + mine.size
        f := f + (← expect "annex-h: jbig2dec writes no further page" (out.size == off))
      | _ => f := f + (← expect "annex-h: jbig2dec could not be run" false)
    IO.println s!"  annexh: annex-h.jbig2 {pages.size} pages, document hash \
      {if sha1 (rasters pages) == annexHHash then "= jbig2dec's" else "DIFFERS"}\
      {if tool then ", each page compared with jbig2dec's" else " (jbig2dec not installed)"}; \
      comparison with the reference images of T.88 Annex H.1 PENDING (the T.88 text is not \
      available, docs/standard.md §4)"
  return f

/-! ## 2. Published checksums -/

/-- One line of `test_jbig2dec.py`: file name, SHA-1 of the file, SHA-1 of the decoded
document, and the name of the constant the latter was given by (if any). -/
structure Checksum where
  /-- File name (`042_1.jb2`). -/
  name : String
  /-- SHA-1 of the file. -/
  fileSha1 : String
  /-- SHA-1 of the decoded document (`jbig2dec --hash`). -/
  decoded : String
  /-- The constant (`known_042_DECODED` …), or empty. -/
  constant : String

/-- The script with jbig2dec's published checksums (group `jbig2dec-checksums`). -/
def checksumScript : System.FilePath := "corpus/files/jbig2dec-checksums/test_jbig2dec.py"

/-- Parses `test_jbig2dec.py`: the constants `known_X = "…"` and the tuples
`('tests/ubc/NAME', "FILE_SHA1", DECODED)` where DECODED is a quoted hash or a constant. -/
def parseChecksums (src : String) : List Checksum := Id.run do
  let lines := src.splitOn "\n"
  let mut consts : List (String × String) := []
  for l in lines do
    let t := l.trimAscii.toString
    if t.startsWith "known_" then
      match t.splitOn "\"" with
      | lhs :: v :: _ => consts := consts ++ [((lhs.replace "=" "").trimAscii.toString, v)]
      | _ => pure ()
  let mut out : List Checksum := []
  for l in lines do
    match l.splitOn "('tests/ubc/" with
    | [_, rest] =>
      let name := (rest.splitOn "'").headD ""
      match rest.splitOn "\"" with
      | _ :: fsha :: tail :: [] =>
        let c := ((tail.replace "," "").replace ")" "").trimAscii.toString
        out := out ++ [{ name, fileSha1 := fsha, decoded := (consts.lookup c).getD "",
                         constant := c }]
      | _ :: fsha :: _ :: dsha :: _ =>
        out := out ++ [{ name, fileSha1 := fsha, decoded := dsha, constant := "" }]
      | _ => pure ()
    | _ => pure ()
  return out

/-- The streams of the checksum part in the default run (module doc). -/
def sampleChecksums : List String :=
  ["042_1.jb2", "042_3.jb2", "042_10.jb2", "042_13.jb2", "042_21.jb2", "amb_1.jb2",
   "amb_2.jb2", "200-2-0.jb2", "200-2-0-stripe.jb2", "200-lossless.jb2"]

/-- Where a stream of `test_jbig2dec.py` is in the corpus. -/
def ubcPath (name : String) : IO (Option System.FilePath) := do
  for d in ["corpus/files/artifex-tests/jbig2", "corpus/files/artifex-tests/jbig2/t89-halftone"] do
    let p := System.FilePath.mk d / name
    if ← p.pathExists then return some p
  return none

/-- The reference image of a UBC stream: `042.bmp` for `042_*`, `amb.bmp` for `amb_*`. -/
def ubcReference (name : String) : Option System.FilePath :=
  if name.startsWith "042_" then some "corpus/files/artifex-tests/jbig2/042.bmp"
  else if name.startsWith "amb_" then some "corpus/files/artifex-tests/jbig2/amb.bmp"
  else none

/-- Streams whose pages may differ from their reference image (module doc, part 3): the
name, the exact refusal of the strict decoder (`errorLine`) and the reason. Each must still
behave as stated: any other result (a page, or another error) is a failure. Both streams are
**non-conforming** (`docs/deviations-from-spec.md` §1, task 6.10): dated 21 March 1999, before
T.88 was approved, their encoder codes a REFAGGNINST = 1 symbol as a one-instance text region
(Table 17) instead of 6.5.8.2.2 (ID, RDX, RDY, refinement). Decoded with that reading both
give `042.bmp` with 0 differing pixels, and the same reading makes 30 conforming corpus
streams fail (T.88's own Annex H example among them). -/
def refDeviations : List (String × String × String) :=
  [("042_13.jb2",
     "JBIG2.ErrorKind.malformed stage JBIG2.Stage.symbolDict offset 5837 a 11 b 1",
     "pre-standard REFAGGNINST = 1 coding: IARDX (a = 11) OOB at the first one-instance \
      refinement of segment 3 (b = 1); jbig2dec, SerenityOS and hayro refuse it too \
      (jbig2dec hashes a white page, known_WHITE_PAGE_DECODED)"),
   ("042_14.jb2",
     "JBIG2.ErrorKind.malformed stage JBIG2.Stage.huffman offset 7735 a 0 b 0",
     "pre-standard REFAGGNINST = 1 coding (Huffman variant): read per 6.5.8.2.2 the data \
      desynchronise at once, the second symbol reads REFAGGNINST = 24 and its text region \
      finds no matching code at byte 7735; refused by jbig2dec, SerenityOS and hayro too")]

/-- Runs `jbig2dec -q -o /dev/null --hash p`: the printed document hash, if any. -/
def jbig2decHash (p : System.FilePath) : IO (Option String) := do
  let out ← (some <$> IO.Process.output
      { cmd := "jbig2dec", args := #["-q", "-o", "/dev/null", "--hash", p.toString] })
    <|> pure none
  return out.bind fun o =>
    (o.stdout.splitOn "\n").findSome? fun l =>
      match l.splitOn "Hash of decoded document: " with
      | [_, h] => some h.trimAscii.toString
      | _ => none

/-- Counters of the reference-image comparisons. -/
structure RefStats where
  /-- Pages equal to their reference image. -/
  same : Nat := 0
  /-- Streams on `refDeviations` that behaved as documented. -/
  known : Nat := 0

/-- Compares the pages of `name` (one page expected) with the reference image `ref`. -/
def checkReference (st : RefStats) (name : String) (ours : Except Error (Array Page))
    (ref : Raster) : IO (RefStats × Nat) := do
  match refDeviations.lookup name with
  | some (refusal, why) =>
    match ours with
    | .ok _ =>
      return (st, ← expect s!"{name}: on refDeviations ({why}) but decodes now — update the list"
        false)
    | .error e =>
      if errorLine e != refusal then
        return (st, ← expect s!"{name}: on refDeviations, refused with {errorLine e}, \
          expected {refusal}" false)
      IO.println s!"    known deviation {name}: {why}"
      return ({ st with known := st.known + 1 }, 0)
  | none =>
    match ours with
    | .error e => return (st, ← expect s!"{name}: decode fails ({errorLine e})" false)
    | .ok pages =>
      if h : pages.size = 1 then
        match comparePage pages[0] ref with
        | none => return ({ st with same := st.same + 1 }, 0)
        | some why => return (st, ← expect s!"{name}: page ≠ reference image ({why})" false)
      else return (st, ← expect s!"{name}: {pages.size} pages, one expected" false)

/-- Reads a reference image, printing why when it cannot. -/
def loadRaster (p : System.FilePath) : IO (Option Raster) := do
  if !(← p.pathExists) then return none
  match parseBmp (← IO.FS.readBinFile p) with
  | .ok r => return some r
  | .error e => IO.eprintln s!"  FAIL annexh: {p}: {e}"; return none

/-- The checksum part and the UBC reference images (module doc, parts 2 and 3). -/
def checksums (all tool : Bool) : IO (Nat × RefStats) := do
  if !(← checksumScript.pathExists) then
    IO.println "  annexh: test_jbig2dec.py absent, checksum part skipped"
    return (0, {})
  let table := parseChecksums (← IO.FS.readFile checksumScript)
  let mut f ← expect s!"test_jbig2dec.py: 67 entries parsed (got {table.length})"
    (table.length == 67 && table.all fun c => c.decoded.length == 40 && c.fileSha1.length == 40)
  let mut refs : List (System.FilePath × Option Raster) := []
  let mut rst : RefStats := {}
  let mut nRun := 0
  let mut nSame := 0
  let mut nDead := 0
  let mut nWhite := 0
  let mut nOracle := 0
  let mut missing := 0
  for c in table do
    if !all && !sampleChecksums.contains c.name then continue
    let some p ← ubcPath c.name | missing := missing + 1; continue
    nRun := nRun + 1
    let bytes ← IO.FS.readBinFile p
    f := f + (← expect s!"{c.name}: file SHA-1 = test_jbig2dec.py's" (sha1 bytes == c.fileSha1))
    if tool then
      let live ← jbig2decHash p
      if live == some c.decoded then nOracle := nOracle + 1
      else f := f + (← expect s!"{c.name}: jbig2dec --hash prints {live}, published {c.decoded}"
        false)
    let strict := decodeFile Limits.default bytes
    let ours ← if deadRefsStreams.contains c.name then do
        f := f + (← expect s!"{c.name}: strict decoder refuses (7.2.4, segmentGraph)"
          (failsWith strict .malformed .segmentGraph))
        nDead := nDead + 1
        pure (decodeFile Limits.default bytes { graph := { deadRefs := true } })
      else pure strict
    if c.constant == "known_WHITE_PAGE_DECODED" then
      nWhite := nWhite + 1
    else
      match ours with
      | .ok pages =>
        let h := sha1 (rasters pages)
        if h == c.decoded then nSame := nSame + 1
        else f := f + (← expect s!"{c.name}: document hash {h}, published {c.decoded}" false)
      | .error e => f := f + (← expect s!"{c.name}: decode fails ({errorLine e})" false)
    if let some rp := ubcReference c.name then
      let ref ← match refs.lookup rp with
        | some r => pure r
        | none => do
          let r ← loadRaster rp
          refs := refs ++ [(rp, r)]
          pure r
      match ref with
      | some r =>
        let (st, k) ← checkReference rst c.name ours r
        rst := st
        f := f + k
      | none => f := f + (← expect s!"{c.name}: reference image {rp} unreadable" false)
  IO.println s!"  annexh: checksums ({if all then "all" else "sample"}): {nRun} of \
    {table.length} streams, {nSame} = published document hash ({nDead} with deadRefs after a \
    strict refusal), {nWhite} known_WHITE_PAGE_DECODED skipped, {missing} not in corpus/files; \
    {if tool then s!"jbig2dec --hash = published on {nOracle}" else "jbig2dec not installed"}"
  return (f, rst)

/-! ## 3. SerenityOS reference image -/

/-- The SerenityOS streams of the default run (module doc). -/
def sampleSerenity : List String :=
  ["bitmap.jbig2", "bitmap-mmr.jbig2", "bitmap-halftone.jbig2", "bitmap-halftone-10bpp-mmr.jbig2",
   "bitmap-halftone-skip-grid-template3.jbig2", "bitmap-halftone-refine.jbig2",
   "bitmap-symbol.jbig2", "bitmap-refine.jbig2", "bitmap-stripe.jbig2"]

/-- Every SerenityOS `bitmap*.jbig2` (or the sample) against `bmp/bitmap.bmp`. -/
def serenity (all : Bool) (st : RefStats) : IO (Nat × RefStats × Nat) := do
  let dir : System.FilePath := "corpus/files/serenity/Tests/LibGfx/test-inputs/jbig2"
  let some ref ← loadRaster "corpus/files/serenity/Tests/LibGfx/test-inputs/bmp/bitmap.bmp"
    | IO.println "  annexh: serenity bitmap.bmp absent or unreadable, skipped"; return (0, st, 0)
  if !(← dir.pathExists) then return (0, st, 0)
  let files := (← dir.readDir).map (·.path) |>.qsort (fun a b => a.toString < b.toString)
  let mut f := 0
  let mut st := st
  let mut n := 0
  for p in files do
    let name := p.fileName.getD ""
    if !name.startsWith "bitmap" || p.extension != some "jbig2" then continue
    if !all && !sampleSerenity.contains name then continue
    n := n + 1
    let (st', k) ← checkReference st name (decodeFile Limits.default (← IO.FS.readBinFile p)) ref
    st := st'
    f := f + k
  return (f, st, n)

/-! ## Suite -/

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  if !(← System.FilePath.pathExists "corpus/files") then
    IO.println "  annexh: corpus/files absent, skipped"
    return 0
  let all ← corpusAll
  let tool ← haveJbig2dec
  let mut f ← annexH tool
  let (k, st) ← checksums all tool
  f := f + k
  let (k, st, nSer) ← serenity all st
  f := f + k
  IO.println s!"  annexh: reference images ({if all then "all" else "sample"}): {st.same} pages \
    equal to 042.bmp / amb.bmp / bitmap.bmp ({nSer} SerenityOS streams), {st.known} known \
    deviations; hayro PNG references not compared (no inflater)"
  return f

end JBIG2.Tests.AnnexH
