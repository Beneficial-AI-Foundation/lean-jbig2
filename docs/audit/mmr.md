# MMR coding and framing audit

**Mandatory markers corrected. Flag and padding findings remain open.** The mode and run tables match T.6. Every MMR block in
the printed H.1 example ends at the expected offset. The reference file
writer now includes mandatory EOFB for unknown-length MMR (8.6m1).
Both decoder modes still accept some nonconforming inputs. These findings
need disposition before M8 sign-off.

Initial audit on 2026-12-16 at `118fd4ee7f015b49d922284619216ebc555ac477`.
Writer regression rechecked with the 8.6m1 fix on base `d30e239`.
Sources are the [verified PDFs](../standard.md#11-verified-downloads) of
T.88 (08/2018) and its normative reference T.6 (1988). Page numbers are
printed pages. Add 12 and 2 respectively for one-based PDF pages. I used
the layout-preserving text extractions and inspected the diagrams in the
PDFs, including the distance test in T.6 Figure 5 and the EOFB cases on
T.88 p. 20. This review replaces the preliminary source caveats in the MMR modules.

## Coding checks

Declarations below refer to [Spec.Mmr](../../JBIG2Spec/Mmr.lean),
[Encode.Mmr](../../JBIG2Encode/Mmr.lean) and the [fast Mmr decoder](../../JBIG2/Mmr.lean).
C7 evidence is in [MmrEquiv](../../JBIG2Spec/MmrEquiv.lean).
`c7_mmr_fast_eq` relates pixels, remaining bits and errors after the size
guard succeeds. `c7_mmr_roundTrip` checks the encoder inverse for either
termination choice with its size premise. Neither establishes which callers
must require EOFB.

| Clause and pages | Requirement and declarations | Evidence and disposition |
|---|---|---|
| T.6 2.2.1–2, p. 2, Fig 1 and 2.2.5, p. 8 | First reference white, then previous row. Initial imaginary white a0 precedes column zero. b1 is the next opposite-colour change, b2 the following change. Missing changes fall at width. | Matches `RowState.start`, `nextChange`, `b1`, `b2`, `decodeRows`. `refB1B2_spec`, `changesOf_eq`, `decodeRows_rel` |
| T.6 2.2.3–5, pp. 2–4, 7–8, Figs 2–5 | Pass only if b2 is strictly left of a1. Otherwise use vertical for distance ≤ 3, else horizontal with two runs. Only vertical flips the current colour. Horizontal may start with zero white pixels. Finish at the imaginary right edge. | Matches `encodeRowFrom`, `passStep`, `verticalStep`, `horizontalStep`, `rowDone`. `decodeRow_encodeRow`, `decodeRow_rel` |
| T.6 Tables 1–3, pp. 4–6 and 2.2.4, p. 8 | Transmit modes and run codes MSB first. Repeated 2560 make-ups for long spans, then the largest applicable make-up and a terminator, even for a zero remainder. | All entries match [MmrTables](../../JBIG2Spec/MmrTables.lean). `runBits`, `readRun_runBits`, `readCode_rel`, `modeCodes_prefixFree`, `runCodes_prefixFree` |
| T.6 2.3–2.4.1.3, pp. 8–9 and T.88 6.2.6, p. 20 | JBIG2 forbids all eight extension codes, including the Table 4 uncompressed entrance. No ordinary line-ending codes. | Matches `decodeRow` in both decoders. Extension and premature EOL report malformed details 3 and 4. Table 4 body and exits are excluded. All eight entrance variants rejected in replay. |
| T.6 2.4.1.1–2, p. 9 and T.88 6.2.6, p. 20 | White = 0, black = 1. Decode GBH rows. Where present, consume 24-bit EOFB (001001 hex) immediately after rows, then align to the next byte. | Matches `paint`, `decodeRows`, `skipEofb`, `align`, `BitReader.toReader`. `skipEofb_rel` and H.1. Required presence and padding discussed below. |

## T.88 call sites

| Clause and pages | Required framing and checked path | Evidence and disposition |
|---|---|---|
| 6.2.6, p. 20 and 7.4.6, pp. 73–75 | Known-length generic region. No AT bytes. EOFB optional. [decodeGenericSegment](../../JBIG2/GenericSegment.lean) dispatches the segment remainder to `Mmr.decode`. | Matches. [decodeGenericSegment_eq](../../JBIG2Spec/Decode/Regions.lean), H.1 at 00D0. [File.genericCoded](../../JBIG2Encode/File.lean) omits EOFB as allowed. |
| 6.2.6, p. 20, 7.2.7, p. 51 and 7.4.6.4, p. 75 | Unknown-length immediate generic region. EOFB mandatory, then byte alignment, 00 00 and a four-byte row count ≤ declared height. [unknownLength](../../JBIG2/File.lean) scans from byte 19. `splitRowCount` excludes the count, leaving 00 00 inside the reader. | Delimiter scan and row limit match. Both decoders exclude the delimiter and require EOFB (8.6m2b). The writer emits it (8.6m1). See finding 1. |
| 6.5.5, pp. 34–36 and 6.5.9, pp. 39–40, Table 19 | Huffman direct symbols. Read SDHUFFBMSIZE, align, decode TOTWIDTH × HCHEIGHT and cut columns left to right. Positive BMSIZE bounds the entire MMR slice, EOFB optional. Zero selects raw rows of ceil(TOTWIDTH / 8) bytes each. | [SymbolDict.huffCollective, mmrCollective and uncompressed](../../JBIG2/SymbolDict.lean) match sizes. `checkCollective` checks area. [huffCollective_sim](../../JBIG2Spec/Diagnostic/Collective.lean) and [splitColumns_toSpec](../../JBIG2Spec/SymbolDictEquiv/Columns.lean). [collBits](../../JBIG2Encode/SymbolDict.lean) aligns, omits optional EOFB and zero-pads raw rows. See finding 4. |
| 6.7.5, pp. 45–46, Table 27 and 7.4.4, pp. 69–70 | Pattern dictionary. Remaining segment bytes bound a single collective bitmap of width (GRAYMAX + 1) × HDPW and height HDPH. EOFB optional. Cut HDPW columns per pattern. | Matches [PatternDict.collective and cut](../../JBIG2/PatternDict.lean). [cut_toSpec](../../JBIG2Spec/HalftoneEquiv.lean), [patternDict_roundTrip](../../JBIG2Spec/HalftoneRoundTrip.lean). [encodePatternDict](../../JBIG2Encode/Halftone.lean) includes EOFB. Printed HPH in step 4(a) read as HDPH per Table 27. |
| 6.6.5, pp. 41–44, Table 23, 7.4.5, pp. 70–72 and C.5, pp. 103–104, Table C.4 | Each gray-scale plane has grid dimensions, runs MSB first and needs EOFB, even the last. Align before the next plane. Reconstruct by cumulative XOR. | [GrayScale.mmrPlanes and ungray](../../JBIG2/Halftone.lean), [specification](../../JBIG2Spec/GrayScale.lean), [decodeHalftoneSegment_eq](../../JBIG2Spec/Decode/Halftone.lean). `encodeGrayScale` includes each EOFB. `mmrPlanes_encode` and H.1 confirm valid framing. See finding 2. |

For a positive BMSIZE, the fast path uses `decodeRows` with an exact stop,
then skips to the end of that slice. The spec may consume EOFB in the
slice before discarding the remainder. Both implement 6.2.6 Note 2.
A known-length generic or pattern caller likewise discards unused bytes.
With a one-byte slice, `80 2A` returned a white 1×1 bitmap at bit 8 and
`00 80` failed. With four bytes, `80 08 00 80 2A` returned at bit 32.
The following byte was outside each slice.

## Findings and malformed inputs

1. **Unknown length.** The writer issue was fixed in 8.6m1.
   `Encode.File.genericData hd b true` now requests EOFB before byte
   alignment, the separate 00 00 delimiter and the count. Across all legal
   mode and run words the longest leading and trailing zero runs are seven
   and three. EOFB starts with eleven zeros and ends in one, so at most
   fourteen zeros meet at its start. Padding to the next byte leaves a
   nonzero final byte. [runMmrDelimiter](../../Tests/File.lean) checks the
   10×1 case below, including the following EOF, actual row count and all
   pixels. Known-length output stays unchanged. This helper is separate
   from C12's arithmetic page writers.
   At `cbd84db` the parser supplies the boundary and both generic region
   decoders exclude the two delimiter bytes before calling
   `decodeTerminated`. [Tests/File](../../Tests/File.lean) covers short,
   absent and incorrect markers and known-length omission.
2. **Gray-scale termination.** At `b6730b2` every plane requires EOFB.
   Two 1×1 white planes encoded as `80 80` fail at the first marker.
   Two properly terminated planes consume eight bytes and preserve the tail.
   [Halftone checks](../../JBIG2Spec/Halftone/Checks.lean) and
   [Tests/Halftone](../../Tests/Halftone.lean) check valid and mixed input,
   including missing first, middle, last and sole markers. The proofs
   `mmrPlanes_rel`, `mmrPlanesE_eq` and `mmrPlanes_encode` use the
   mandatory-marker C7 theorems from `bbaf2a8`.
3. **MMR flag combinations.** Sections 7.4.4.1.1, 7.4.5.1.1 and 7.4.6.2
   (pp. 69, 70, 73) require zero template fields with MMR, plus zero
   HENABLESKIP for halftones. [SegmentData](../../JBIG2/SegmentData.lean)
   accepts `03` in `decodePatternFlags` and `decodeGenericFlags`, and `0B`
   in `decodeHalftoneFlags`. These select template 1 and the last sets skip.
   The dispatch paths do not enforce these combinations. Separately,
   Table 2 (pp. 14–15) marks EXTTEMPLATE unused for MMR. Lean refuses
   EXTTEMPLATE with MMR (`11` hex). Section 7.4.6.2 does not explicitly
   require that bit to be zero. Review this stricter interpretation with
   the extended-template audit. TPGDON is ignored for MMR.
4. **Padding and invalid rows.** Raw collective row padding must be zero
   (6.5.9 step 3). A 1×1 raw byte `7F` succeeds as white at bit 8. T.6
   specifies zero padding after EOFB. Lean skips alignment bits without
   checking them. The writer emits zeros. The decoders also tolerate
   noncanonical make-up sequences, clamp horizontal overruns and substitute
   b1 for out-of-range vertical targets (`readRun`, `horizontalStep`,
   `vTarget`). They reject invalid prefixes and truncated rows. The width-zero
   case consumes one mode per row in this model. T.6 gives no explicit
   zero-width row convention.

These paths share the same checks in strict and lenient decoding. Record an
explicit decision on tolerating invalid data or add rejection checks and
regressions. The equivalence proofs include the current permissive behaviour.

## Reproduction

Use `pdftotext -layout` on each PDF. For T.6 printed pages 5–6, extract the 91
four-field rows (white length, bits, black length, bits) and 13 two-field
shared rows. Compare each ordered (bits, decimal length) pair, keeping leading
zeros. For page 4 read P, H, V(0), VR(1–3) and VL(1–3) in order, expand the
extension suffix over 0–7 and add half the p. 9 EOFB as EOL. I used Lean MCP
with `import JBIG2Spec.MmrTables`, `open JBIG2.Spec.Mmr` and the following,
substituting `blackCodes` for the second list and `modeCodes` with `reprStr`
for the third.

```lean
#eval whiteCodes.map fun (b,x) =>
  (String.ofList (b.map (fun (c : Bool) => if c then '1' else '0')), toString x)
```

Python comparison of the evaluated lists with the extracted text gave
**104 white, 104 black and 18 mode entries, zero mismatches**. The run counts
each include 64 terminating, 27 colour-specific and 13 common make-ups.
For each n from 0 to 7, decoding `Spec.Mmr.codeBits 10 (8+n)` as a 1×1
bitmap failed. So did decoding bytes `[2+n/4, (n%4)*64]` in the fast path.

### H.1 framing replay

Use slices of the printed hex listing on pp. 129–130, with offsets in hex
and counts in decimal. For each MMR slice use `BitReader.ofByteArray (pack bytes) .mmr`
and evaluate `Mmr.decodeRows w h 0 (Bitmap.alloc w h false) #[] reader`.
Record the returned reader's `bpos`, then `(Mmr.skipEofb reader').bpos` and
`((Mmr.skipEofb reader').toReader .mmr).pos`, all relative to that slice.
The raw case uses `SymbolDict.uncompressed`. Lean MCP returned these values.

| Offset | Block | Dimensions | Row bits | After EOFB check | Aligned bytes |
|---|---|---|---:|---:|---:|
| 0026 | Symbol collective | 5×8 | 59 | 59 | 8 |
| 0067 | Raw collective | 12×6 | 96 including padding | — | 12 |
| 00D0 | Generic | 54×44 | 204 | 204 | 26 |
| 00FC | Pattern collective | 64×4 | 297 | 297 | 38 |
| 0154 | Plane 1 | 8×9 | 33 | 57 | 8 |
| 015C | Plane 2 | 8×9 | 46 | 70 | 9 |
| 0165 | Plane 3 | 8×9 | 71 | 95 | 12 |
| 0171 | Plane 4 | 8×9 | 130 | 154 | 20 |

`GrayScale.mmrPlanes` also consumed 49 bytes for all four planes together.
The seven skipped bits in plane 1 match p. 140. See the [H.1 audit](../annex-h-audit.md)
for page comparisons.

### Unknown-length witness

```lean
import JBIG2Encode.File
import JBIG2.GenericSegment
open JBIG2

def black := Spec.Bitmap.new 10 1 true
def hdr : GenericRegionHeader := ⟨⟨10, 1, 0, 0, .or⟩, ⟨true, 0, false, false⟩, []⟩
def terminated := Encode.File.genericData hdr black true
def raw := terminated.take 18 ++ Encode.Mmr.encodeBytes black false ++ [0,0] ++ be32 1
#eval [raw, terminated].map fun bs =>
  (bs.length, (unknownLength (Reader.ofByteArray (pack bs))).toOption)
```

The old framing, reconstructed as `raw`, ends the bitmap with `26 A1 00`.
The fixed writer emits `26 A1 00 04 00 40` before the delimiter and row count.
Observed length pairs were `[(27, some 26), (30, some 30)]`. Decoding the
terminated version recovered all ten black pixels. For a white 1×1 row
the old framing puts just `80` before the delimiter. That version
measures 25 bytes. The corrected decoder rejects its missing EOFB.

## Mandatory marker verification

The combined decoder changes at `b6730b2` passed all 31 suites under
`JBIG2_CORPUS=1 lake exe tests`. The full run covered 374 standalone streams
with supported types and 160 embedded streams, including 11 with globals.
There were no unexplained embedded differences. The existing comparator
exceptions remain recorded in the [deviations ledger](../deviations-from-spec.md).
The build checked C11 again and the hygiene guard checked 1,343 theorems.
Flags and padding are tracked separately in 8.6m3 and 8.6m4.
