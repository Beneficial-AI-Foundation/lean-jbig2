# Symbol dictionaries and aggregation

**Keep both legacy refusals.** The one-instance rule is explicit in
6.5.8.2 step 3. The independent stream traces below reach both recorded
failure offsets. The decoder accepts redundant export runs and empty
height classes within the explicit work limits described in 8.6x below.

The original audit compared revision `1203f9703bae79d0f80fd31bb73611d8aeb774d9`
with [T.88 (08/2018)](../standard.md#11-verified-downloads). Pages are
printed numbers. Add 12 for PDF pages. I read the primary text and checked
Figures 23–25, 32–36, H.12 and the p. 36 formula in the PDF. The scripts
below ran independently of Lean. The 8.6x5 recheck at `953e7df` also ran
the default Lean suites and checked the selected corpus dictionaries.
Section 6.1 p. 13 leaves behavior outside the stream
restrictions undefined. Distinguish possible rejection of a valid stream
from acceptance of malformed input under project policy.

## Segment, tables and retained state

See [SegmentData](../../JBIG2/SegmentData.lean),
[SymbolSegment](../../JBIG2/SymbolSegment.lean),
[stored values](../../JBIG2Spec/Decode/Stored.lean),
[table selection](../../JBIG2Spec/Decode/Tables.lean) and
[segment agreement](../../JBIG2Spec/Decode/Symbols.lean).
`decodeSymbolSegment_eq` includes errors and retained contexts under
the well-coded hypothesis on referred tables. That hypothesis concerns
code assignment and does not impose the selector policy below.

| Clause and pages | Requirement and declaration | Evidence and disposition |
|---|---|---|
| 7.3.1–2, 53–54, 7.4.2.2, 58–59, Table 31 | Type 0 may be global or page-local, with any number of dictionary references and up to four tables, subject to page compatibility. Retrieve in reference order. SDINSYMS concatenates **exports** in that order and SDNUMINSYMS counts them. | Matches [Structure](../../JBIG2/Structure.lean) `mayRefer`, `refCountOk`, `checkRefPages`, `Referred.dicts`, `tables`, `symbols` and `numSymbols`. See `Referred.toSpec_symbols`, `Referred.symbols_length`, [Tests/Structure](../../Tests/Structure.lean). |
| 7.4.2.1, 55–58, Figs 32–36 | Read a big-endian 16-bit flag word, optional direct then refinement AT pairs, unsigned 32-bit export count then unsigned 32-bit new count. Counts may differ. | Matches `parseSymbolDictHeader`, `headerSize` = 10 + twice the number of pairs. `parseSymbolDictHeader_spec` proves lengths, byte bounds and count bounds. [Tests/SegmentData.runSymbolDict](../../Tests/SegmentData.lean) includes truncations. |
| 7.4.2.1.1, 56–57 | Bits 0 and 1 select Huffman and refinement/aggregation. Bits 2–3 select DH (B.4, B.5, user for 0,1,3), 4–5 DW (B.2, B.3, user), 6 BMSIZE and 7 AGGINST (B.1 or user). Reserved 13–15 zero. | `decodeSymbolDictFlags`, `decodeSymbolDictFlags_ok` match extraction and reject selector 2 and reserved bits. Missing conditional zeros detailed below. |
| 7.4.2.1.1, 56–57 | Context used and retained bits 8 and 9 both zero for direct Huffman. SDTEMPLATE 10–11 zero for Huffman. SDRTEMPLATE 12 zero without refinement. | `decodeSymbolSegment` checks context flags after parsing (malformed detail 23). Template conditions missing. See flag enumeration. |
| 7.4.2.1.2–3, 57–58, 6.2.5.4, 17 and 6.3.5.3, 22–23 | Arithmetic only, four signed (X,Y) pairs for template 0 and one otherwise. Omitted A2–4 effectively zero. Add two signed refinement pairs exactly for SDREFAGG with SDRTEMPLATE 0. Direct ATs and RA1 causal, RA2 anywhere in signed byte square. | `atCount`, `refAtCount`, `readATs` match order and sizes. [Generic and refinement validation](bitmap.md) enforces positions on use. Unused pairs follow the recovery policy below. |
| 7.4.2.1.6, 58 | Exactly as many referred tables as custom selectors. Bind them in DH, DW, BMSIZE, AGGINST order. Only DW requires OOB, the other three forbid it. | `SymbolSegment.selectTables`, `selectTable`, `selectTables_eq` match order. Missing table fails with detail 20. Surplus and OOB capability follow the [selector policy](huff.md). |
| 7.4.2.2 steps 3–7, 58–59, E.3.7–8, 123 | With reuse, require the **last referred dictionary** to retain contexts with matching SDHUFF, SDREFAGG, both templates and both AT lists. Restore GB and GR, otherwise zero index and MPS. Always reset integer contexts including IAID. Save final GB and GR only on request. | Matches `startContexts`, `sameParams`, `retained`, `decodeArith`, `decodeHuffman`. The arithmetic path appends fresh integer contexts to GR and extracts only the GR prefix on return. Huffman refinement carries GR alone, with no direct GB coding. `startContexts_eq`, `retained_eq`, [Tests/Decode.symbolTextChecks](../../Tests/Decode.lean) cover missing, unretained, mismatched and last dictionary selection (details 21–22). |

### Flag and AT policy

The two-byte parser admits 4,608 words. The segment-level context check
leaves 3,744, of which 354 satisfy all the flag-only restrictions. This
count excludes later checks on available references, tables and payload.
The conditional masks enforce zero DH, DW, BMSIZE and AGGINST selectors
for arithmetic, zero SDTEMPLATE for Huffman and zero SDRTEMPLATE and
AGGINST without refinement. Reproduce from the predicates above.

```python
parse = segment = valid = 0
for f in range(65536):
    if f >> 13 or (f>>2)&3 == 2 or (f>>4)&3 == 2:
        continue
    parse += 1
    h, r = f & 1, f & 2
    if h and not r and f & 0x300:
        continue
    segment += 1
    if (not h and f & 0xfc) or (h and f & 0xc00) or (not r and f & 0x1080):
        continue
    valid += 1
print(parse, segment, valid)
```

Output `4608 3744 354`. For generation use the conditional masks above
and the [Huffman caller requirements](huff.md). Preserve the broader
acceptance in both presets as 6.1 recovery, including `042_22.jb2`
(dictionary at byte 215 with flags 1000 hex). Run `lake exe tests`
and check `field-policy`. [dictionaryFiles](../../Tests/FieldPolicy.lean)
covers that flags word, ignored Huffman selectors for arithmetic and
accepted 0401 and 1001. Unused custom AGGINST in 0081 still consumes
a table (missing gives detail 20). Direct Huffman 03FD and 0201 fail
context checks first (detail 23). The parser rejects reserved selector
0009 and high bit 2001 (details 2 and 1).

Require every transmitted generic AT and RA1 to have signed-byte
coordinates with y < 0 or y = 0 and x < 0. RA2 can use the full
signed-byte square. Both decoders check causality on use. For example,
`04 00 00 00` followed by eight zero count bytes and `9F FF AC` for the
zero export run supplies (0,0) without decoding any symbol. The tests
accept that unused AT and an unused RA1 (0,0), but an active generic
AT (0,0) fails at symbolDict with details 3/11. See the [text
review](text.md) for active refinement checks.

## Decoding procedure

Compare [Spec.SymbolDict](../../JBIG2Spec/SymbolDict.lean) and
[SymbolDict](../../JBIG2/SymbolDict.lean), including the scripted guards
in the former. [Loop agreement](../../JBIG2Spec/SymbolDictEquiv.lean)
and [C9](../../JBIG2Spec/C9.lean) compare the two implementations.
`c9_dictionary_arithmetic` and `c9_dictionary_huffman` cover checked
region paths. [Tests/SymbolDict](../../Tests/SymbolDict.lean) also compares
random plans and mutations. Agreement alone cannot resolve a shared bound.

| Clause and pages | Requirement and declaration | Evidence and disposition |
|---|---|---|
| 6.5.1–4, 33–34, Tables 13–15, 7.4.2.2, 59 | Supply modes, statistics, applicable tables, template parameters, inputs and counts. Return SDEXSYMS of exactly SDNUMEXSYMS bitmaps. | Matches `Params.ofHeader`, `Result.exported`, `decode_exported_length`, `decode_exported_size`. Computations use Int for signed deltas and Nat for nonnegative sizes. `checkDict`, `checkAdd`, `checkCollective` apply resource limits. No general check of every Table 15 intermediate against 32 bits. See [integer](integer.md) and [Huffman](huff.md) domain reviews. |
| 6.5.5–7, 34–36, Figs 23–25 | Start height and decoded count at zero. Stop before the next class once all new symbols exist. Add IADH or selected DH, reset width and total, add IADW or selected DW until OOB, including after the last symbol. Only direct Huffman defers all bitmaps until after OOB. | Matches `heightLoop`, `nextHeight`, `classLoop`, `addSymbol`, `finishClass`, `heightLoop_spec`, `classLoop_sim`, subject to empty-class bound. Zero and negative deltas allowed, negative resulting dimensions rejected. Read HCEIGHT on p. 35 as HCHEIGHT. |
| 6.5.8.1, 37, Table 16 | Direct arithmetic bitmap of current width and class height. SDTEMPLATE and SDAT, no MMR, skip or typical prediction. | Matches `genericParams`, `arithSource.direct`. Direct GB statistics persist while the integer context array is swapped out and restored. See `arithSource_sized`, H.1 p. 146. |
| 6.5.8.2–6.5.8.2.1, 37 | Decode REFAGGNINST via IAAI or selected AGGINST. One selects refinement. More than one selects text. | Matches `symbolBitmap`, [symbolBitmap_sim](../../JBIG2Spec/SymbolDictEquiv/Symbol.lean). Zero has no defined bitmap branch and is rejected with negative counts (detail 3). Scripted `refAggBase` tests both branches. |
| 6.5.8.2.2, 37–39, Table 18, 6.4.10–11, 30–32 | Read ID, X and Y offsets directly (IARDX/IARDY or B.15 twice). Huffman adds size via B.1 and alignment. Use the referenced bitmap, current width and class height, SDRTEMPLATE, SDRAT, offsets unchanged and TPGRON off. | Matches `refineOne`, `refineParams`, `refineOne_sim`. No strip, RI, RDW, RDH or half-size adjustment. Step 4 repeats SBHUFFRDX while naming the Y procedure and B.15. Follow 6.4.11.4. Slice check discussed below. |
| 6.5.8.2 step 2, 37–38, Table 17 | Text region with stated dimensions and instance count, SBHUFF = SDHUFF, refinement on, one strip, top left, no transpose, zero fill, OR, DS offset zero and dictionary refinement parameters. B.6 FS, B.8 DS, B.11 DT, B.15 for all four refinement deltas, B.1 size. | Matches `aggParams`, `aggTables`, `arithSource.aggregate`, `huffSource.aggregate`, `aggParams_toSpec`, `nested_eq`. Shared arithmetic state continues through nested text. H.12 below. |
| 6.5.8.2.3–4, 39 | Fixed L = ceil(log₂(inputs + declared new)), IAID uses L, Huffman uses max(L,1) bits with value equal to ID. Legal IDs address inputs then only earlier decoded symbols, including earlier in the same class. | `Params.codeLen`, `uniformTable`, `addSymbol`, `refineOne` and [Text](../../JBIG2/Text.lean) match valid IDs. The aggregate Huffman table includes future codes, with lookup against the current array rejecting those IDs. Scripted forward-reference guard and uniform-code guard. |
| 6.5.5 step 4d, 36, 6.5.9, 39–40, Table 19, 6.2.6, 20 | Read BMSIZE and align. Zero gives HCHEIGHT rows of ceil(TOTWIDTH/8) bytes with zero low padding. Positive gives a bounded MMR block of those dimensions with optional EOFB. Advance past the block. Split left to right without gaps. | `huffCollective`, `uncompressed`, `mmrCollective`, `splitColumns`, `splitColumns_toSpec`. See [collective padding and slice boundaries](#collective-padding-and-slice-boundaries) below. |
| 6.5.10, 40 | Decode B.1 or IAEX runs starting at flag zero, toggle even for zero length. Require exact coverage, then select flagged inputs followed by flagged new entries in original order. | `exportLoop`, `selectExported`, `pushRange`, `finish`, `exportLoop_sim`, `finish_sim`. Negative runs, overshoot and count mismatch reject. See 8.6x below. |

On p. 36 both displayed sums stop at I−1, and the second has a
superscript −1. The example and the stated widths require the half-open
interval from the sum **before** I to the sum **through** I. The guards
cut widths 2 and 3 at columns 0–1 and 2–4. Keep that interpretation.

For 6.5.8.2.2 steps 5–7, `Text.huffRefine` checks nonnegative size
and availability, initializes MQ on exactly that slice, keeps GR and
advances the aligned reader by the declared count. It does not check
independently that MQ actually used the entire slice or had a physical
terminator. Even size zero can supply decisions through virtual fill.
See the [MQ audit](mq.md) for the malformed-data policy. Avoid equating
a lookahead pointer with a validated byte count.

## Collective padding and slice boundaries

The two presets use the same byte boundaries. Step 2 of 6.5.9 p. 39
skips the remainder of the byte containing the BMSIZE code. It gives
no value check for those bits. Step 3 explicitly requires zero fill in
**each raw row**. Even the last row here precedes the export field.
The writer's [uncompressedBits](../../JBIG2Encode/SymbolDict.lean) emits
zeros. A reader tolerates nonzero raw fill under 6.1 because the width
and row count determine the boundary. The packed implementation can
retain those bits in storage. Only the first TOTWIDTH pixels per row
contribute to symbol columns. In contrast, unused bits in the last byte
of the entire dictionary must be ignored under 7.1 p. 48.

[Tests/Padding](../../Tests/Padding.lean) at `38f8d9b` exercises these
rules through both embedded decoders in both presets. For a 1 × 2
glyph, row bytes `80 00`, `FF 00`, `80 7F` and `FF 7F` hex all produce
black above white. Changing the high bits to give `00 00` or `80 80`
produces two white or two black pixels. The following B.1 export runs
0 and 1 occupy `00000 00001`. Bytes `00 40` through `00 7F` therefore
cover all 64 possible unused suffixes without changing the exported glyph.

The same suite compares [fast](../../JBIG2/SymbolDict.lean) and
[diagnostic](../../JBIG2Spec/Diagnostic/Collective.lean) collective calls
to explicit pixels, bit positions, source, stop and stage on success or
to complete errors on failure. The proofs `uncompressed_sim` and
`mmrCollective_sim` relate the implementations. Run `lake exe tests`
after `lake build tests` and check `[PASS] padding (0 failures)`.

| Direct probes | Result |
|---|---|
| `rawWidth`, widths 1 through 16 | Two rows, white then black, with every low pad bit set. The reader stops at bit 16 or 32 before a 2A hex sentinel. Three bytes for two nine-pixel rows give truncation at symbolDict byte 0, requested 4, available 3. |
| `slices`, positive BMSIZE | A one-byte slice `FF`, four bytes `80 08 00 FF` and five bytes `80 08 00 80 F0` each give white and stop at bits 8, 32 and 40 respectively. No marker check may borrow the next field. A one-byte slice `00` followed by `80` fails truncated at MMR byte 0. Requesting two bytes with only one available fails earlier at symbolDict byte 0. |
| `slices`, width zero and height two | One byte `C0` supplies two V(0) modes and succeeds at bit 8. `80` leaves an incomplete second mode and gives truncation at MMR byte 0. A raw collective of width zero instead occupies zero bytes by step 3. |

See the [MMR review](mmr.md#padding-and-row-policy) for 6.2.6 Note 2,
required markers and the empty-row convention.

## Empty classes and export runs (8.6x)

### Resource policy

Step 4c(i) of 6.5.5 permits OOB as the first DW. Such a class updates
HCHEIGHT without advancing the symbol count. Direct Huffman still
decodes the collective field in step 4d, with total width zero. In
6.5.10 step 3 a zero-length run writes no flags. Step 4 still toggles
CUREXFLAG. Neither procedure sets a maximum count for these repetitions.

The following per-dictionary work limits apply in both presets and both
coding modes, independently of the symbol pixel budget. Let `n` be
SDNUMNEWSYMS and `t` be SDNUMINSYMS + SDNUMNEWSYMS.

| Guard | Bound | Point of enforcement |
|---|---|---|
| `emptyClassLimit n` (`a0f4afc`) | `n + 1024` | After completing an empty class, including its collective data if applicable. |
| `exportRunLimit t` (`2374092`) | `2 * t + 2 + 1024` | Before requesting another B.1 or IAEX value. Every run counts, including a zero. |

Each completed class either adds a symbol or uses an empty-class credit.
`heightClassFuel n` covers `n + emptyClassLimit n + 1` steps including
the completion check. The export bound covers canonical runs and leaves
extra room for redundant toggles. A finite bound matters even after the
last physical arithmetic byte because MQ can supply further decisions.
A conforming stream can exceed these implementation limits. The result is
`limitExceeded .work` at stage `symbolDict`, with `a` the requested count
and `b` the applicable bound. A negative or overshooting run within the
budget remains `malformed` (EXINDEX, detail 9). A wrong export count
gives the actual count and detail 10. The [Annex K audit](../annex-k-audit.md)
confirms that TT3–TT7 reach negative IAEX values.

### Zero total

Step 2 of 6.5.10 precedes the first completion test in step 5. Since
`ca3150e`, `exportLoop` consumes one zero even for `t = 0`. The
[writer](../../JBIG2Encode/SymbolDict.lean) emits `exportRuns [] = [0]`.
No symbols are selected. With `t > 0` and SDNUMEXSYMS zero, the runs
must still cover all `t` symbols. Integer contexts are fresh per
dictionary, including when bitmap contexts are retained.

| Coding | Writer bytes for zero total | Empty payload, both presets |
|---|---|---|
| Huffman | `00` (five zero bits from B.1, three padding bits) | `truncated` at the missing code |
| Arithmetic | `9F FF AC` (IAEX zero, MQ flush) | Implicit fill gives IAEX −2400, hence `malformed` detail 9 |

[Tests/Decode](../../Tests/Decode.lean) `zeroTotalChecks` exercises both
writers and the fast and specification embedded decoders under both
presets. In the separate consumption check, decoding B.1 zero from
`07` leaves three trailing one bits. The old
context-reuse fixture's four zero bytes decode to IAEX 4159965976. It
remains a negative test alongside the corrected retaining dictionary.
Reproduce the arithmetic values with `IntDecode.decodeIntsFresh` on
`pack []` or `pack [0,0,0,0]` and count 1. [Round-trip proof](../../JBIG2Spec/SymbolDictRoundTrip.lean)
`decode_items` consumes the zero item before returning the source state
related to the remaining items. The ordinary and
[diagnostic](../../JBIG2Spec/Diagnostic/Height.lean) `exportLoop_sim`
proofs cover the new termination order.

### Threshold evidence

Run `lake exe tests` and check `dictionary-limits`, `decode` and `annexk`.
[DictionaryLimits](../../Tests/DictionaryLimits.lean) compares both
segment decoders for arithmetic and Huffman coding with `n = t = 1`.
Empty class 1025 succeeds and 1026 exceeds the bound. Run 1028 can
complete the output. An overshoot or negative IAEX on that run still
fails with detail 9. Needing run 1029 fails with a work limit.
An even number of zero runs followed by 1 can validly export nothing.

Reproduce the positive boundary cases with header
`00 01 00 00 00 01 00 00 00 01` (direct Huffman, no inputs, one
new, one export). B.4 height delta 1, B.2 width delta 1 or OOB,
B.1 size zero, raw one-bit black rows and B.1 export runs yield these
payloads. The script constructs bytes independently. The suite verifies
both formerly rejected examples against the expected black bitmap.

```python
def pack(bits):
    bits += "0" * (-len(bits) % 8)
    return int(bits,2).to_bytes(len(bits)//8,"big")
empty = pack("0"+"111111"+"00000")
one = pack("0"+"10"+"111111"+"00000")
for skips, zeros in [(0,1), (0,5), (2,1)]:
    payload = skips*empty + one + b"\x80"*(skips+1) + pack("00000"*zeros+"00001")
    print(payload.hex())
```

| Payload hex | Decoded result |
|---|---|
| `5f80800040` | One black 1 × 1, runs 0,1. Within bounds. |
| `5f808000000004` | Same bitmap, five zeros then 1. |
| `7e007e005f808080800040` | Two empty classes then one black 1 × 3. |

### Zero-total corpus evidence

At `953e7df`, the [independent walker](../../scripts/walk-segments.py)
framed 543 standalone and embedded streams. Six more failed framing
and were excluded. Of 347 dictionary occurrences, four had zero total.
All were segment 1 without references, with zero new and exported counts.

| Corpus input | Data start | Arithmetic payload | Fast and specification result |
|---|---:|---|---|
| hayro `symbol_empty.jbig2` | 54 | `9F FF AC` | Empty dictionary, file accepted |
| Serenity `bitmap-symbol-empty.jbig2` | 54 | `9F FF AC` | Empty dictionary, file accepted |
| pdf.js `bitmap-symbol-empty/obj5.jb2e` | 41 | `9F FF AC` | Empty dictionary, embedded image accepted |
| hayro `malformed_reused_contexts_of_another_template.jbig2` | 54 | absent | `malformed symbolDict 66 0 9` |

The first three share the same 18-byte template 0 header. The last has
a 12-byte retaining template 2 header. Its first failure now occurs
before the later context mismatch. For each input, both
`decodeSymbolSegment` functions ran on segment 1's `Input.dataReader`
with default limits and no references. Both public file or embedded
decoders gave the listed outcomes under both presets.

To repeat the structural scan, run the following with `python3 -I` at the
repository root after fetching the corpus. It uses declared export counts
of earlier referenced dictionaries to identify candidates. The counts
include globals each time their stream is used.

```python
from pathlib import Path
import json, runpy
w = runpy.run_path("scripts/walk-segments.py")
files = failed = dictionaries = 0
for p in Path("corpus/files").rglob("*"):
    if p.suffix not in (".jb2", ".jbig2", ".jb2e"):
        continue
    embedded = p.suffix == ".jb2e"
    g = json.loads(p.with_suffix(".json").read_text()).get("globals") if embedded else None
    buf = {"main": p.read_bytes(), "globals": p.with_name(g["file"]).read_bytes() if g else None}
    try:
        _, segs, _ = w["walk"](buf["main"], buf["globals"], embedded)
    except w["ParseError"]:
        failed += 1
        continue
    files += 1
    exports = {}
    for s in sorted(segs, key=lambda x: x["num"]):
        if s["type"] != 0:
            continue
        dictionaries += 1
        b = buf[s["src"]][s["data"]:s["data"] + s["len"]]
        f = int.from_bytes(b[:2], "big")
        k = 2 + (0 if f & 1 else 2 if f & 0xc00 else 8)
        k += 4 if f & 2 and not f & 0x1000 else 0
        assert len(b) >= k + 8
        exports[s["num"]] = int.from_bytes(b[k:k+4], "big")
        n = int.from_bytes(b[k+4:k+8], "big") + sum(exports.get(i, 0) for i in s["refs"])
        if n == 0:
            print(p, s["num"], s["data"], b.hex(), s["refs"])
print(files, failed, dictionaries)
```

## Single-instance evidence

H.1 pp. 146–148 is informative. Segment 16 supplies a 6 × 6 direct
symbol. Segment 17 first refines ID 0 at offsets (0,0) with count one.
Count two then invokes text, placing IDs 0 and 1 at (0,0) and (8,0).
Export runs 0,3 re-export the input with both new symbols. In Figure H.12
sample all pixel centers with Poppler. The observed number of differing
rows in the 14 × 6 aggregate was `0`. See also [page comparison](../annex-h-audit.md).

```python
from subprocess import check_output
_, dims, _, data = check_output(["pdftoppm","-gray","-r","80","-f","158",
    "-singlefile","docs/ITU-T_T_88__08_2018.pdf"]).split(b"\n",3)
w = int(dims.split()[0])
def row(x,y,n):
    return [int(data[(657+8*y)*w+x+8*i] < 128) for i in range(n)]
print(sum(row(362,y,14) != row(141,y,6)+[0,0]+row(252,y,6) for y in range(6)))
```

### Replaying the two legacy prefixes

Use the [fetched corpus](../corpus.md). These two random-access files
have a 13-byte file header and seven short segment headers with one-byte
references and page associations. For the arithmetic prefix every decision
uses a fresh context. IADH, IADW, IAAI and IARDX each take a distinct
four-decision path in separate trees. The 12 IAID decisions also visit
distinct nodes. Thus Table E.1 row 0 suffices for all 28 decisions.
The short prefix contains no FF escape. This specialized replay uses
Annex A pp. 89–92 and Annex E pp. 113–123.

```python
from pathlib import Path
def stream(n):
    d = Path(f"corpus/files/artifex-tests/jbig2/042_{n}.jb2").read_bytes()
    i, sizes = 13, []
    for j in range(7):
        assert int.from_bytes(d[i:i+4],"big") == j
        i += 11 + (d[i+5] >> 5)
        sizes.append(int.from_bytes(d[i-4:i],"big"))
    start = i + sum(sizes[:3])
    header = 22 if n == 13 else 14
    print(start, start+header, d[start:start+header].hex())
    return d[start+header:start+sizes[3]]
d = stream(13)
a, c, p, ct = 0x8000, int.from_bytes(d[:2],"big") << 15, 1, 1
out = ""
for _ in range(28):
    a -= 0x5601
    low = (c >> 16) < 0x5601
    if len(out) == 24:
        print('RDX begins at',5833+p)
    out += str(int(low == (a >= 0x5601)))
    if low:
        a = 0x5601
    else:
        c -= 0x5601 << 16
    while a < 0x8000:
        if ct == 0:
            assert d[p] != 255
            p += 1
            c += d[p] << 8
            ct = 8
        a, c, ct = a*2, c*2, ct-1
print(out[:4],out[4:8],out[8:12],out[12:24],out[24:],p)
d = stream(14)
bits = "".join(f"{b:08b}" for b in d[:10])
print(bits[:8],bits[8:20],bits[20:22],bits[22:27],bits[27:32])
print(bits[32],bits[33:43],bits[43:45],bits[45:54],bits[54:66],int(bits[54:66],2))
```

- **042_13**. Segment 3 data start at 5811. The 22-byte header gives
  flags 0002 hex, 2,440 exports and 1,972 new symbols. Coding starts at
  5833. Output `0001 0001 0001 000100011110 1000 5` gives height,
  width and count all 1, ID 286, then negative zero (OOB) for IARDX.
  The final 5 is the relative MQ byte position after that read. The
  diagnostic uses the position **before** IARDX, printed as 5837.
- **042_14**. Segment 3 data start at 7715 and coding at 7729 after
  a 14-byte header with flags 0003 hex and the same counts. Output
  `01000001 000000000000 00 00000 00000` gives B.4 height 1, B.2 width
  1, B.1 count 1, ID 0, both B.15 offsets zero, size zero and alignment.
  Continuing with the current bounded MQ policy gives
  `0 1000001000 00 000000000 111010100001 3745`. Width delta 0,
  B.1 count 24, two B.11 values of 1 and B.6 first S zero put the
  ID at bit 54, byte 7729 + 6 = 7735. ID 3745 is outside even the
  full 2,440-code table. Only 469 symbols are available here.

These match [Tests/AnnexH.refDeviations](../../Tests/AnnexH.lean)
(`symbolDict 5837 11 1`, `huffman 7735 0 0`). The offsets called
data starts in [the legacy analysis](../deviations-from-spec.md)
are the starts of the **coded payloads**. Its alternative one-instance
text experiment is historical evidence. No draft specification was
assumed or needed to establish either failure.

**Strict and lenient modes** both take the specified branch, reject
these streams, and share the limits, selector, AT, padding and MQ
policies above. Lenient control options such as accepting dead references
do not change the dictionary procedure. No legacy fallback is required.
Profiles, general segment retention, text placement beyond Table 17 and
colour are separate reviews. The notes on coding order, reuse costs and
typical export sets impose no minimum class length or mandatory export
subset.
