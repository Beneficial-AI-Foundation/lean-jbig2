# Bounded file regressions

Run `lake exe tests` and look for the `adversarial` suite.
[Tests/Adversarial.lean](../Adversarial.lean) constructs all 24 cases in memory
with the reference encoder. It supplies each file to `JBIG2.decodeFile` and
`JBIG2.Spec.decodeFile`. Both must return the expected page number, dimensions
and pixel, or the expected error including stage, byte offset and both details.
A separate check parses each complete file and checks the named graph rule
for reference violations. No downloaded fixture or external decoder is needed.

## Coverage of Plan §8.9

| Class | Cases | Required result |
|---|---:|---|
| Counts across dictionaries | 2 | Reject two imported symbols against a limit of one. Report the exact input-plus-new sum of 2³² against the total limit. |
| No new symbols or excessive export run | 3 | Accept an empty dictionary and re-export a black symbol. Reject a run that exceeds the symbol count. |
| Distant placement | 5 | Black at the origin, white for either signed offscreen text position and for a distant region. |
| Adaptive pixel | 1 | Reject the future row during generic template validation. |
| Refinement dimensions | 1 | Reject a width mismatch against a retained intermediate bitmap. |
| Grid arithmetic | 1 | Report 2³² cells against the 65,536-cell budget. |
| User Huffman tables | 3 | Reject overlapping codes at assignment, an empty code set at first use, and line 257 against the 256-line budget. |
| MMR progress | 1 | Report truncation at the end of the bitstream when consuming modes never advances the pixel cursor. |
| Nested aggregate text | 3 | Resolve a 16-level chain to a black pixel. Enforce both a smaller segment budget and a smaller nested instance budget on the same file. |
| Forward and cyclic references | 2 | Reject the first nondecreasing reference in both files with `refNotSmaller`. |
| Unknown page height | 1 | Reject a missing stripe end at page completion. |
| Region area | 1 | Reject a region that fits both side limits but exceeds the area budget on a one-pixel page. |

The base configuration is `Limits.tight`. One count case raises the
per-dictionary cap so the independent total cap is exercised. The other
overrides lower a single budget. All cases use strict decoding.
