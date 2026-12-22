import Tests.Decode

/-!
# `lake exe page-dump` (Plan.md §5.2, §8; T.88 7.1, clause 8; task 3.10)

Decodes a JBIG2 file (sequential or random-access organisation) with `JBIG2.decodeFile`
(`Limits.default`, strict options) and writes its pages. This module defines `main`, so it
is never imported by `Tests/Main.lean`; the helpers live in `Tests/Decode.lean`.

Usage:

    page-dump <file> <outprefix>     writes <outprefix>-<n>.pbm for page n = 1, 2, …
    page-dump --hash <file>          prints the jbig2dec-compatible document hash

Each PBM file is `"P4\n{w} {h}\n"` followed by the page raster as jbig2dec writes it
(`Bitmap.pbm defaultPixel`: rows of ⌈w/8⌉ bytes, MSB first, 1 = black, padding bits = the
page's default pixel), so the concatenation of the files equals `jbig2dec -t pbm -o`.
`--hash` prints one line, the SHA-1 (`Tests.Decode.sha1`, implemented in Lean) of the
concatenated rasters without headers — what `jbig2dec --hash` prints as "Hash of decoded
document" (padding included, so it can differ from `scripts/decode-ref.py`'s own PBM hash,
which clears the padding bits; `scripts/diff-pages.py` compares with jbig2dec's hash).

Exit status: 0 on success; 1 when decoding fails (the error on stderr as
`page-dump: error <kind> stage <stage> offset <o> a <a> b <b>`); 2 on a usage or I/O error.
-/

open JBIG2 JBIG2.Tests.Decode

/-- The usage message. -/
def usage : String :=
  "usage: page-dump <file> <outprefix>\n       page-dump --hash <file>"

/-- Entry point (module doc). -/
def main (args : List String) : IO UInt32 := do
  let (hash, path, prefix?) ← match args with
    | ["--hash", p] => pure (true, p, none)
    | [p, o] => if p.startsWith "--" then pure (false, "", none) else pure (false, p, some o)
    | _ => pure (false, "", none)
  if path.isEmpty || (!hash && prefix?.isNone) then
    IO.eprintln usage
    return 2
  let bytes ← try IO.FS.readBinFile path
    catch e => do
      IO.eprintln s!"page-dump: cannot read {path}: {e}"
      return 2
  match decodeFile Limits.default bytes with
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
