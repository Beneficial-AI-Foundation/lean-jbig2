import JBIG2.Image
import Tests.Decode

/-!
# `lake exe page-dump` (Plan.md §5.2, §8, §9; T.88 7.1, clause 8, Annex D.3; ISO 32000-1 §7.4.7; tasks 3.10, 7.3)

Decodes a JBIG2 file (sequential or random-access organisation) with `JBIG2.decodeFile`, or
a PDF-embedded stream and its optional `/JBIG2Globals` stream with `JBIG2.decodeEmbedded`
(`Limits.default`; strict options, `DecodeOptions.lenient` with `--lenient`), and writes its
pages. This module defines `main`, so it is never imported by `Tests/Main.lean`; the helpers
live in `Tests/Decode.lean`.

Usage:

    page-dump [--lenient] <file> <outprefix>     writes <outprefix>-<n>.pbm for page n = 1, 2, …
    page-dump [--lenient] --hash <file>          prints the jbig2dec-compatible document hash
    page-dump [--lenient] --embedded <stream> [<globals>] -o <out.pbm>
                                                 the page of an embedded stream, as one PBM
    page-dump [--lenient] --embedded <stream> [<globals>] --hash
                                                 its hash (= `jbig2dec -e --hash` for one page)

Each PBM file is `"P4\n{w} {h}\n"` followed by the page raster as jbig2dec writes it
(`Bitmap.pbm defaultPixel`: rows of ⌈w/8⌉ bytes, MSB first, 1 = black, padding bits = the
page's default pixel), so the concatenation of the files equals `jbig2dec -t pbm -o`.
`--hash` prints one line, the SHA-1 (`Tests.Decode.sha1`, implemented in Lean) of the
concatenated rasters without headers — what `jbig2dec --hash` prints as "Hash of decoded
document" (padding included, so it can differ from `scripts/decode-ref.py`'s own PBM hash,
which clears the padding bits; `scripts/diff-pages.py` compares with jbig2dec's hash). In
`--embedded` mode the globals are given by the caller (a PDF pairs them through
`/DecodeParms /JBIG2Globals`, never by file name); `scripts/diff-pdf-streams.py` runs this
mode over the `pdf_jbig2` corpus.

Exit status: 0 on success; 1 when decoding fails (the error on stderr as
`page-dump: error <kind> stage <stage> offset <o> a <a> b <b>`); 2 on a usage or I/O error.
-/

open JBIG2 JBIG2.Tests.Decode

/-- The usage message. -/
def usage : String :=
  "usage: page-dump [--lenient] <file> <outprefix>\n" ++
  "       page-dump [--lenient] --hash <file>\n" ++
  "       page-dump [--lenient] --embedded <stream> [<globals>] (-o <out.pbm> | --hash)"

/-- Reads a file, or prints the I/O error (exit status 2 follows). -/
def readInput (path : String) : IO (Option ByteArray) := do
  try some <$> IO.FS.readBinFile path
  catch e => do
    IO.eprintln s!"page-dump: cannot read {path}: {e}"
    return none

/-- The `--embedded` mode (module doc): `rest` holds the stream, the optional globals and
either `-o <out.pbm>` or `--hash`, in any order of the two groups. -/
def embeddedMain (opt : DecodeOptions) (rest : List String) : IO UInt32 := do
  let hash := rest.contains "--hash"
  let rest := rest.filter (· != "--hash")
  let (out, pos) := match rest.idxOf? "-o" with
    | some i => (rest[i + 1]?, rest.eraseIdx i |>.eraseIdx i)
    | none => (none, rest)
  let some (stream, globals?) := (match pos with
      | [s] => some (s, none)
      | [s, g] => some (s, some g)
      | _ => none)
    | IO.eprintln usage; return 2
  if hash == out.isSome || stream.startsWith "-" ||
      (globals?.map (·.startsWith "-")).getD false then
    IO.eprintln usage
    return 2
  let some data ← readInput stream | return 2
  let globals ← match globals? with
    | some g => readInput g
    | none => pure (some ByteArray.empty)
  let some gbytes := globals | return 2
  let gopt := if globals?.isSome then some gbytes else none
  match decodeEmbedded Limits.default gopt data opt with
  | .error e =>
    IO.eprintln s!"page-dump: error {errorLine e}"
    return 1
  | .ok p =>
    if hash then
      IO.println (sha1 (rasters #[p]))
      return 0
    let some o := out | return 2
    try IO.FS.writeBinFile o (pbmPage p)
    catch e =>
      IO.eprintln s!"page-dump: cannot write {o}: {e}"
      return 2
    return 0

/-- Entry point (module doc). -/
def main (args : List String) : IO UInt32 := do
  let opt : DecodeOptions := if args.contains "--lenient" then .lenient else .strict
  let args := args.filter (· != "--lenient")
  if let "--embedded" :: rest := args then
    return ← embeddedMain opt rest
  let (hash, path, prefix?) ← match args with
    | ["--hash", p] => pure (true, p, none)
    | [p, o] => if p.startsWith "--" then pure (false, "", none) else pure (false, p, some o)
    | _ => pure (false, "", none)
  if path.isEmpty || (!hash && prefix?.isNone) then
    IO.eprintln usage
    return 2
  let some bytes ← readInput path | return 2
  match decodeFile Limits.default bytes opt with
  | .error e =>
    IO.eprintln s!"page-dump: error {errorLine e}"
    return 1
  | .ok pages =>
    if hash then
      IO.println (sha1 (rasters pages))
      return 0
    let some pre := prefix? | return 2
    let mut n := 0
    for p in pages do
      n := n + 1
      try IO.FS.writeBinFile s!"{pre}-{n}.pbm" (pbmPage p)
      catch e =>
        IO.eprintln s!"page-dump: cannot write {pre}-{n}.pbm: {e}"
        return 2
    return 0
