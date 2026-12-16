# Annex K audit of TT2–TT7

All six files fail in their first symbol dictionary. None gives a usable positive
test for the decoder feature named in Table K.1. Annex K of T.88 (08/2018)
is informative. Its zero-distortion claim is consistent with the BMP files
(each reconstructed BMP is byte-identical to its original), but the codestreams
violate the decoding procedures. Both presets reject these six streams. The [TT1 trace](annex-h-audit.md)
and [TT8–TT10 inventory](audit/profile.md#annex-k-inventory-and-discrepancies)
complete the ten cases.

## Reproduction

From the project root after the [corpus fetch](corpus.md), run
`python3 -I scripts/check-annex-k.py`. The script verifies the codestreams
and BMPs against the manifest, checks the discrepancies below, and measures
pixel differences if jbig2dec or Poppler is installed. It uses the project's
`decode-ref.py` for segment parsing and PDF wrapping. Its small arithmetic
reader is independent of Lean and covers only the first dictionaries in these
files. Exit success means the structural and bit-level evidence was reproduced.
External reader outputs are observations and can vary by version.

Offsets below count bytes from zero. All files have the sequential header,
page information at 13, and symbol dictionary segment 1 at 43 with data at 54.
TT5 adds a second dictionary. Text (type 7), generic (39), and end of page (49)
follow. TT6 uses codeStreamTest2 (37×8), the others codeStreamTest1 (64×56).

| TT | First dictionary, width × height | First Lean diagnostic | jbig2dec pixels different | Poppler pixels different |
|---|---|---|---:|---:|
| 2 | First class 5×8 | truncated MMR at 68 | 1027 | 1027 |
| 3 | 5×8, 6×6, 6×6 | malformed symbolDict at 91 | 83 | 1027 |
| 4 | Same as TT3 | malformed symbolDict at 91 | 83 | 1027 |
| 5 | 5×8, 6×6 | malformed symbolDict at 86 | 1027 | 1027 |
| 6 | 6×6, 6×6 | malformed symbolDict at 85 | 83 | 83 |
| 7 | Same as TT3 | malformed symbolDict at 91 | 1797 | 1027 |

On 2026-12-16 at `6667854` I reran the independent script, including
both reference comparisons. It reproduced every pixel count in the table
and the IAEX traces below. I also repeated the [inventory](audit/profile.md#annex-k-inventory-and-discrepancies)
and observed `26 members, all pairs match`. TT8 has page flags `81` hex,
TT9 has generic flags `01` (MMR) and TT10 has `00` (arithmetic). The
[full corpus run](deviations-from-spec.md#6-reproduction-and-results)
checks all ten through the strict decoder.

The 8.6x5 recheck at `953e7df` reproduced the initial strict diagnostics
(8.6k1) with both `decodeFile` and `Spec.decodeFile`, in strict and
lenient modes. The [Annex K suite](../Tests/AnnexK.lean) checks the exact
strict errors in `lake exe tests`.

The last two columns compare page rasters with row padding removed. jbig2dec
0.20 returned zero even on fatal errors (TT2 MMR, TT5 unknown refinement
symbol, TT6 refinement OOB). It warned about excessive exports on TT3–TT7.
Poppler pdfimages 25.03.0 reading the embedded equivalents reported dictionary
syntax errors in all six, a bad height delta on TT2 and excessive exports
on the others. Its PDF input omits the standalone header and end-of-page
segment. Neither a zero exit code nor the presence of a raster proves success.

## TT2 contains too few bytes for the first MMR bitmap

Flags 0x0015 select Tables B.5, B.3 and B.1 (§7.4.2.1.1). Starting at 64,
the first fields in MSB order are

| Bits | Value |
|---|---|
| 1110 100 | height delta 4 + 4 |
| 1110 010 | width delta 3 + 2 |
| 111110 | end of widths |
| 0 0001 | BMSIZE = 1 |
| 0000000 | alignment |

Under §6.5.9 and Table 19 the 5×8 collective bitmap therefore occupies
only byte 68. Its bits are `001 00110`. The first three select horizontal
mode (T.6 Table 1). The remaining five cannot even finish the first white
run (T.4 Tables 2 and 3). Reading across that boundary would consume data
belonging to later fields.

## TT3–TT7 never cover the symbols with export flags

All five dictionaries start arithmetic data at 72, use template 0 with nominal
AT positions, import nothing, and request export of every new symbol.
The first dictionaries in TT3, TT4 and TT7 are identical. Each arithmetic
payload ends in a lone FF. The marker suffix described by Annex E is absent
(§§E.2.9–10, E.3.4). The script gives the stream the benefit of an implied
marker and supplies ones, as Lean does at end of input. It decodes height and
width deltas with Annex A, renders the symbol pixels in context order using
Figure 3(a), and reads IAEX after the final width OOB.

| TT | Required flags | IAEX until first nonzero | Failing run | Current run limit |
|---|---:|---|---:|---:|
| 3, 4, 7 | 3 | 11 zeros, then −5 | 12 | 1032 |
| 5 | 2 | 7 zeros, then −76 | 8 | 1030 |
| 6 | 2 | 11 zeros, then −5 | 12 | 1030 |

**The negative run now causes each rejection.** Section 6.5.10 starts
at EXINDEX zero. Every zero toggles the flag and leaves the index
unchanged. All five streams still need flags when the negative length
arrives. The exact integers depend on the missing-marker convention.
With Lean's implicit fill, the original run limits of 8 or 6 stopped the
decoder among the zeros. The [current limits](audit/symbol.md#resource-policy)
allow the entire trace. `SymbolDict.exportLoop` rejects the negative value
as `malformed` with `a = 0` (EXINDEX) and `b = 9` (invalid run). The MQ
reader points to the final FF byte in both cases, one byte before the
exclusive stop. The offset and numeric details alone cannot distinguish
these causes.

To cross-check the Python trace in Lean, take segment 1 from `parseFile`,
use `Input.dataReader` and `parseSymbolDictHeader`, then follow
[`SymbolSegment.decodeArith`](../JBIG2/SymbolSegment.lean) with empty
inputs and fresh contexts. Run [`SymbolDict.heightLoop`](../JBIG2/SymbolDict.lean)
with the same initial state and budgets as `SymbolDict.decode`. From
the returned state, repeatedly call `(arithSource p).value .iaex`,
keeping its new state each time, up to the first nonzero value. This
gave the runs above and final `d.pos` values 91, 91, 86, 85, 91 for
TT3 through TT7 respectively. The [dictionary limit tests](../Tests/DictionaryLimits.lean)
also distinguish a negative last permitted run from budget exhaustion.

## Independent structural defects

* Every segment has a zero referred-to count and retention byte (§7.2.4).
  Every text region declares five instances. Under §7.4.3.2 Table 34 this
  gives SBNUMSYMS = 0, so no instance can have a valid symbol ID (§6.4.10).
  TT6 sets SBREFINE, which still requires a base symbol.
* TT5's second dictionary at 87 requests three exports with one new symbol
  and no inputs (§7.4.2.2 Table 31, §6.5.10). At most one is available.
* TT7 sets EXTTEMPLATE in the generic region while clearing file flag bit 2,
  contrary to D.4.2. Its generic compressed data matches all 113 bytes of
  TT3's after skipping 24 AT bytes instead of eight. This supports the
  coordinate list ending at byte 23 in §7.4.6.3 despite the conflicting
  “32-byte” wording. The file flag contradiction is independent of that typo.
  The [D.4.2 check](audit/file.md#extended-templates) preserves the
  declaration without requiring it for decoding. Correcting the flag
  leaves the earlier dictionary failure unchanged.

## Encoder evidence

The original pinned `t88.zip` contains `Software/JBIG2_SampleSoftware-A20180829.zip`.
The following observations are from reading members of that archive only.
The sample programs and batch files were never executed. These sources
explain the observed patterns without proving the exact binary used.

* `test/JBIG22.bat` pairs each TT2–TT7 output name with its corresponding
  `jbig2_ParamN.ini`. Param2 supplies 1 for the bitmap size setting.
* `source/Jbig2ENC.cpp` lines 470–477 write the configured size before
  encoding individual symbols. The paired `Jbig2DEC.cpp` lines 841–856
  treat it as a switch and decode per symbol. Section 6.5.9 requires the
  byte count of one collective image for the height class.
* The arithmetic path in `Jbig2ENC.cpp` lines 512–516 emits width OOB,
  then at dictionary end two zero IAEX values and a flush. The reader at
  `Jbig2DEC.cpp` lines 925–930 consumes two values and returns the symbol
  chain without applying the export loop. For all symbols exported, the
  simplest correct run pair is zero and the symbol count.
* `Jbig2ENC.cpp` line 116 writes zero for every reference and retention
  field. A replacement encoder must also emit proper dictionary references
  and retention flags. Fixing only the first error in each file cannot
  validate its reference image.

## Replaying the refusals

At `6667854` the commands below checked the complete errors in the
[diagnostic table](deviations-from-spec.md#3-annex-k-conformance-data-t88-082018-table-k1).
For each TT1–TT8 input, both presets and both decoders gave the same
error. The final two paths additionally check both production presets
on the legacy one-instance files, which failed at bytes 5837 and 7735
respectively. This check compares outcomes between implementations
and presets. The independent Python and bit-level checks above address
whether the outcomes follow the standard.

```sh
lake build tests
cat >.lake/Replay91.lean <<'LEAN'
import JBIG2Spec.Decode
import Tests.Decode
open JBIG2
def main (files : List String) : IO Unit := do
  for f in files do
    let bytes ← IO.FS.readBinFile f
    let mut first : Option Error := none
    for opt in [DecodeOptions.strict, .lenient] do
      let .error e := decodeFile Limits.default bytes opt | throw (IO.userError s!"Unexpected page in {f}")
      if let some saved := first then
        unless saved == e do throw (IO.userError "Error mismatch")
      first := some e
      if f.contains "TT" then
        let .error s := Spec.decodeFile Limits.default bytes opt | throw (IO.userError "Spec success")
        unless s == e do throw (IO.userError "Spec mismatch")
    if let some e := first then
      IO.println s!"{f} {Tests.Decode.errorLine e}"
LEAN
lake env lean --run .lake/Replay91.lean \
  corpus/files/t88-annex-k/*_TT[1-8].jb2 \
  corpus/files/artifex-tests/jbig2/042_1[34].jb2
```
