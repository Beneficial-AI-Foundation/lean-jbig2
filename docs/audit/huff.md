# Huffman tables and code table segments

**Result.** The 184 rows of Tables B.1–B.15 agree with Lean on all prefix
codes, payload widths, bases, directions and OOB assignments. One printed
interval endpoint conflicts with its own encoding. The code uses the
encodable endpoint. The implementation also accepts some inputs outside
the restrictions of the standard, including values beyond signed 32 bits.

Reviewed 2026-12-16 at `a9a4198f9712b56ce3e0f990f1abf86d5d9ff157` (fixture update below)
against the [verified ITU-T T.88 (08/2018) PDF](../standard.md#11-verified-downloads),
SHA-256 `dff16153d2b959d78e0018bfc0a054bd4ba136b0a156021b03e4743bfa6af2d6`.
Add 12 to printed page numbers for one-based PDF pages. Annex B is
normative (p. 93). I compared the layout text, inspected Figure B.1 and
verified the B.7 discrepancy in the PDF. This supplies primary evidence for
the modules originally based on secondary sources.

## Procedure checks

Core declarations are in [Spec.Huffman](../../JBIG2Spec/Huffman.lean) and
[Huffman](../../JBIG2/Huffman.lean). Proofs include
[HuffmanEquiv](../../JBIG2Spec/HuffmanEquiv.lean) and
[HuffmanRoundTrip](../../JBIG2Spec/HuffmanRoundTrip.lean).

| Clause and pages | Requirement and implementation | Evidence and disposition |
|---|---|---|
| B.1–2, Figure B.1, pp. 93–94 | `Line`, `LineKind`, `Table`, `htoob` and `userTable` model ordered normal lines, then lower and upper lines and an optional OOB line. | Matches. `parseUserLines_spec` gives the lines, their bit representation, unread suffix and count bound. A zero-length prefix still occupies its transmitted slot. |
| B.2 steps 1–3, B.2.1–3, pp. 93–94 and 5.4, pp. 11–12 | [parseCodeTableHeader](../../JBIG2/SegmentData.lean) reads one flags byte and two signed big-endian 32-bit bounds. `decodeCodeTableFlags` uses bit 0 for HTOOB and adds one to fields 1–3 and 4–6 for HTPS and HTRS. Bit 7 set gives `malformed`. | Matches. `decodeCodeTableFlags_encode`, `parseCodeTableHeader_spec` give widths 1–8 and nine bytes of progress. Header well-formedness alone imposes no ordering on the bounds. |
| B.2 steps 4–5, pp. 93–94 | `readNormalLines` reads HTPS then HTRS bits, records the current base starting at HTLOW and advances by 2^RANGELEN even for an unused prefix. | `readNormalLines_spec`, `NormalChain`. Matches for HTLOW < HTHIGH, including stopping when the new base reaches or exceeds HTHIGH. See the boundary cases below. |
| B.2 steps 6–11, p. 94 | `parseUserLines` reads two more HTPS-bit lengths at bases HTLOW−1 and HTHIGH, each with 32 offset bits, then one length without offset if HTOOB. `parseCodeTable` assigns codes and returns the byte-aligned reader. | Matches. The [line limit](../../JBIG2/Limits.lean) includes both fixed lines and optional OOB, even if unused. Default 4096. `parseUserLines_limit` and [Tests/Huffman](../../Tests/Huffman.lean) cover insufficient budget, exact budget and truncation. |
| B.3, pp. 94–95 | `lenCount`, `lenMax`, `assignLoop`, `assignAtLen`, `assignPrefixCodes` start at length 1 with previous code and zero-length count both zero. Double the sum of the previous first code and previous count, then increment in line order among ties. | Matches. `assignPrefixCodes_eq`, `assignCodes_prefixFree`. `finish` drops unassigned entries and rejects oversized or oversubscribed codes. 255 covers all transmitted prefix lengths. Incomplete prefix codes are allowed. |
| B.4 steps 1–5, p. 95 | `decodeFrom` and `lookup` stop at the first matching prefix. `readValue` and `readValueR` take an unsigned MSB-first offset, subtract on the lower line and add otherwise. OOB consumes only its prefix. | Matches. `FastTable.decode` uses up to 12 lookup bits, then `slowFind` with a 255-bit window. `finishHit` checks actual consumption despite padded lookahead. `c4_huffman_fast_eq` covers result and remaining bits after successful assignment, erasing error details. [decodeReader_eq](../../JBIG2Spec/Decode/SymbolCodes.lean) preserves errors for well-coded tables. |
| B.4–5, pp. 95–102 | [Encode.Huffman](../../JBIG2Encode/Huffman.lean) uses `offsetFor`, `entryBits` and `encode` to invert the first applicable line. | `c4_huffman_roundTrip`, `c4_huffman_fast_roundTrip_bytes` cover successful encodings. `tableB1_complete` through `tableB15_complete` use representable bit ranges. These can exceed the B.2 numerical domain. |

**B.4 example, pp. 95–96.** I replayed the 13 printed bytes
`42 00 00 00 00 00 01 01 10 49 23 81 80`. Flags give no OOB, HTPS = 2,
HTRS = 5. From 0, the three width increments 16, 256 and 65536 reach
65808. The final four bytes split as `01 00100 / 10 01000 / 11 10000 / 00 / 11`
and seven zero padding bits. The resulting codes in line order are
`0, 10, 110, unused, 111`. Removing the unused lower line gives B.1.

## B.5 comparison, pp. 96–102

For each table number n below the implementation is
[`tableBn`, `codedBn` and `tableBn_prefixCode`](../../JBIG2Spec/HuffmanTables.lean).
The comparison at the end checks every printed line in order, including
the residual expression. The prefix proofs and `codeNums` guards provide
separate internal evidence. Omitted lower or upper lines contribute no code.

| Table | Page | HTOOB | Lines checked | Disposition |
|---|---:|---:|---:|---|
| B.1 A | 96 | 0 | 4 | Match |
| B.2 B | 97 | 1 | 7 | Match |
| B.3 C | 97 | 1 | 9 | Match |
| B.4 D | 97 | 0 | 6 | Match |
| B.5 E | 97 | 0 | 8 | Match |
| B.6 F | 98 | 0 | 14 | Match |
| B.7 G | 98 | 0 | 15 | Printed endpoint on line 5 |
| B.8 H | 99 | 1 | 21 | Match |
| B.9 I | 99 | 1 | 22 | Match |
| B.10 J | 100 | 1 | 21 | Match |
| B.11 K | 100 | 0 | 13 | Match |
| B.12 L | 101 | 0 | 13 | Match, final base 73 uses upper-line addition |
| B.13 M | 101 | 0 | 13 | Match |
| B.14 N | 101 | 0 | 5 | Match, no open ranges |
| B.15 O | 102 | 0 | 13 | Match |

**B.7 line 5.** The printed span ends at −32. Prefix `11011` has five
offset bits at base −64, hence 32 values ending at −33. The next prefix
`1010` with offset zero gives −32. This also agrees with B.2's base
increment. Retain the Lean line. To inspect the print, render PDF page 110
with `pdftoppm -f 110 -l 110 -singlefile -png docs/ITU-T_T_88__08_2018.pdf /tmp/t88-b7`.

## Segment and caller checks

| Clause and pages | Implementation | Evidence and disposition |
|---|---|---|
| 7.3–7.3.1, pp. 52–54 and 7.4.13, p. 80 | [SegmentType.ofCode](../../JBIG2/Segment.lean) maps 53 to tables. [mayRefer and refCountOk](../../JBIG2/Structure.lean) forbid outgoing references from tables and cap incoming table references per dictionary at four and per text region at eight. [Control.step](../../JBIG2/Decode.lean) parses and stores the table and lookup structure. | Matches. [Tests/Structure](../../Tests/Structure.lean) checks the caps and forbidden references. [Control.parseTable_eq](../../JBIG2Spec/Decode/Control.lean) preserves codes and errors. Both sides use the same line parser, so its independent evidence is `parseUserLines_spec` and the example above. |
| 7.4.2.1.1 and 7.4.2.1.6, pp. 56, 58 | [SymbolSegment.selectTables](../../JBIG2/SymbolSegment.lean) selects DH from B.4/5, DW from B.2/3, BMSIZE and AGGINST from B.1, or user tables in that order. | Matches the selectors. `decodeSymbolDictFlags_ok` and [SymbolSegment.selectTables_eq](../../JBIG2Spec/Decode/Tables.lean). See usage restrictions below. |
| 7.4.3.1.2 and 7.4.3.1.6, pp. 61–63 | [TextSegment.selectTables](../../JBIG2/TextSegment.lean) selects FS from B.6/7, DS from B.8–10, DT from B.11–13, RDW, RDH, RDX, RDY each from B.14/15, RSIZE from B.1, or user tables in that order. | Matches the selectors. `decodeTextHuffFlags_ok` and [TextSegment.selectTables_eq](../../JBIG2Spec/Decode/Tables.lean). Both selector lists advance only on a user table. |
| 7.4.3.1.7, pp. 63–68 | `readSymbolCodes` assigns the 35 four-bit run lengths and the expanded symbol lengths via B.3. `readSymLengths` treats 0–31 literally, 32 as 3–6 copies of the previous length, 33 and 34 as 3–10 and 11–138 zeroes. It rejects a missing previous value or overflow. Alignment precedes text decoding. | Matches Table 32 (pp. 63–64), despite two references to Table 29 in the prose. [readSymbolCodes_eq and readSymbolCodes_ok](../../JBIG2Spec/Decode/SymbolCodes.lean). Replaying Example 1's 27 bytes from p. 64 reproduced all 32 lengths, four padding bits and 28 assigned symbols. |
| 6.5.8.2–6.5.8.2.4, pp. 37–39 and 6.5.10 p. 40 | [SymbolDict.aggTables and huffSource](../../JBIG2/SymbolDict.lean) use B.6, B.8, B.11, B.15 for all four refinement deltas, and B.1 for refinement size. A single refinement reads the fixed-width ID, B.15 twice and B.1. Export runs use B.1. | Matches Table 17 and 6.5.8.2.2. The Y step repeats the X table name in print, but names the Y procedure and B.15. The ID width is at least one, based on inputs plus declared new symbols. [c9_dictionary_huffman](../../JBIG2Spec/C9.lean) covers the region path with valid table certificates. |

## Findings and limits

The following dispositions apply in **strict and lenient** modes. They share
the header, table parser, assignment, decoding and selector logic. Clause 6.1
(p. 13) leaves decoder behavior on streams violating restrictions undefined.
None of these observations requires changing the standard prefix codes.

* **Signed domain, B.2 p. 93.** The stated numerical range is −2³¹ through
  2³¹−1. Lean performs B.4's arithmetic in Int for every possible offset.
  B.1 prefix `111` followed by 32 ones yields 4295033103. The low-level
  encoder explicitly permits this in a guard. On the lower side B.15
  prefix `1111110` with 32 ones yields −4294967320. These are extensions
  outside the stated domain. Keep exact arithmetic for recovery in both
  modes and for C4 inversion. Callers must restrict generated data as below.
* **Table boundaries, B.2 step 5 and B.2.2–3, pp. 93–94.** The printed
  test follows the line read. Lean checks before each read, so HTLOW ≥
  HTHIGH means no normal lines. Such bounds cannot describe a first and
  last normal line under B.2.2–3. Also, step 5d exits on overshoot, which
  Lean accepts even though B.2.3 defines HTHIGH as exactly one past the
  last normal value. `Tests/Huffman.lean` checks equal bounds and the
  `lenient_table_past_hthigh` fixture. Preserve these as permissive input
  cases. `Control.step` also ignores any bytes left after table parsing.
* **Writer fixture.** [File.serUserLines and serCodeTable](../../JBIG2Encode/File.lean)
  write fields in the required order, MSB first with final zero padding.
  [parseCodeTableHeader_ser](../../JBIG2Spec/SegmentDataRoundTrip.lean)
  covers the header. **Fixture correction 8.6h1, 2026-12-16.** The last
  normal line of `sampleTable` starts at 23 and covers eight values through
  30. HTHIGH changed from 30 to **31**. The guard now checks
  `UserTable.exactHigh` alongside parser agreement, `chainOk` and `fieldsOk`.
  [genUserTable](../../Tests/Generated.lean) adds every normal span to
  HTLOW. The generated file checks independently compare HTHIGH with
  the last base plus its span, including dictionary and text references
  from [genTable](../../Tests/GeneratedText.lean). The former sample
  survives as a one-value overlap in [Tests/Huffman](../../Tests/Huffman.lean).
  `Tests.Generated.checkOvershoot` separately moves HTHIGH inside a
  random final span and checks parser agreement and both decoders.
  These malformed examples stay out of generated differential files.
  Reproduce with `lake exe tests` (huffman, generated, generated-text).
  This correction covers B.2.3. The sample still has an OOB code, so
  its use as SBHUFFDT in [Tests/Decode](../../Tests/Decode.lean) is a
  malformed compatibility test under 7.4.3.1.6. The conforming DT variant
  in `Tests.Selectors` removes the OOB flag and line.
* **Custom selectors, pp. 56, 58, 61–63.** The parsers reject reserved
  selector 2 where forbidden and reserved high bits. They do not enforce
  all conditional zero fields, for example refinement selectors when
  SBREFINE = 0. `Referred.tables` preserves order. A missing selected
  table is malformed (detail 20), but surplus tables within the structural
  caps are ignored. DW and DS must be able to code OOB and all other user
  selectors must lack that capability. Selection does not check these
  conditions. An OOB line with prefix length zero gives no usable OOB
  code even when HTOOB is set. Decoding still checks actual values and
  rejects OOB when a number is required. Retain these early failures
  and the tolerance of surplus references and unused codes under 6.1.
  Neither preset certifies that an accepted table is valid for its slot.
* **Invalid prefixes and insufficient data.** Three length-one entries
  oversubscribe the tree and cause `malformed` with details 53 and 7
  in `parseCodeTable`. A padded match requiring unavailable bits or an
  incomplete offset yields `truncated`. No matching prefix yields
  `malformed`, including when padding finds no candidate.
  `Tests/Huffman.lean` covers incomplete trees, truncation, 255-bit
  prefixes and lower-range offsets.

## Conforming callers and regression evidence (8.6h2c)

* For numeric Huffman fields use the intersection of **−2147483648 to
  2147483647**, the field domain and a line with an assigned code.
  A normal or upper line adds an unsigned offset to its base. A lower
  line subtracts it. Require 0 ≤ offset < 2^RANGELEN. For B.1 upper
  the signed maximum uses offset 2147417839, for B.15 lower the signed
  minimum uses 2147483623. `signed` in
  [FieldPolicy](../../Tests/FieldPolicy.lean) compares explicit bits,
  both decoded values and consumption (35 or 39 bits) at these endpoints,
  one beyond each and at all-one offsets. Another step beyond the latter
  fails to encode. A successful low-level encode proves representability
  only. No narrowing, saturation or extra C4 premise is needed.
* [Dictionary](symbol.md) Table 15 requires signed 32-bit HCDH and DW,
  unsigned 32-bit heights, widths, total width, indices and counts.
  REFAGGNINST must select a case (one or more), EXRUNLENGTH may be zero
  but cannot pass the remaining export flags. BMSIZE zero selects raw
  rows, positive sizes count MMR bytes. Refinement sizes count the actual
  compressed bytes. Apply the B.2 bound to each Huffman-coded number
  even when the destination is unsigned. See [text](text.md) for
  Table 11 and the distinct raw-bit and arithmetic paths.
* For a serialized user table require `UserTable.fieldsOk` (HTPS and
  HTRS in 1…8, lengths fitting those widths, signed 32-bit endpoints),
  `chainOk`, `exactHigh` (hence at least one normal line), and successful
  B.3 assignment. A zero PREFLEN contributes no code. Supply exactly
  one table reference per custom selector in DH, DW, BMSIZE, AGGINST
  order or FS, DS, DT, RDW, RDH, RDX, RDY, RSIZE order, skipping
  dictionary references. Set HTOOB and assign a nonzero OOB prefix
  for DW and DS. Omit the flag and line elsewhere (B.2.1, 7.4.2.1.6,
  7.4.3.1.6). Respect the conditional zero selectors even if unused.

Run `lake exe tests` and check the `selectors` and `field-policy` results.
[Selectors](../../Tests/Selectors.lean) checks all 128 variants of the
seven unused final bits (ignored per 7.1). Flipping the preceding bit
changes OOB PREFLEN from 2 to 3. With two leading bytes, incomplete
normal and OOB fields truncate at byte 12. Three lines exceed a limit
of two, and fit a limit of three. Its direct selector tests tag every
slot, truncate each list and swap OOB capabilities. Direct surplus
tests bypass graph caps. The public tests stay within them.

The 23 public files compare both decoders in both presets against pixels
or exact errors. DS and DT bind in reference order `[1,3,0]` across
dictionary 3, DH and DW in order `[1,0]`. Missing DT or DW gives detail
20, decoding OOB as DT or DH gives detail 1. In the tagged table,
removing or disabling OOB leaves prefix `11` unmatched after 17 DS-path
or 39 DW-path bits. The respective Huffman errors are at text data +45
or dictionary data +14. Surplus references, extra table bytes and
the overlapping upper range retain the expected image.

**Generator evidence (8.6h2d).** [GeneratedText](../../Tests/GeneratedText.lean)
keeps the original stress path and adds an `activeOnly` path. After
`lake build tests`, run the following with `lake env lean --stdin`.

```lean
import Tests.GeneratedText
open JBIG2.Tests.GeneratedText
#eval [false,true].map fun b =>
  ((genDict [] true false b).run' 0).map fun d => (d.hd.flags.huffAggInst, d.users.length)
#eval [false,true].map fun b =>
  ((genText [⟨1,1,[[true]]⟩] 32 32 .or true b).run' 1).map fun t =>
    (t.hd.flags.refine,t.hd.huffFlags.map (·.rdw),t.users.length)
```

* Seed 0 yields `[some (true, 4), some (false, 3)]`. With SDREFAGG
  clear, AGGINST changes from custom to selector zero (B.1). DH, DW
  and BMSIZE keep their three table references.
* Seed 1 yields `[some (false, some 3, 1), some (false, some 0, 0)]`.
  With SBREFINE clear, RDW changes from custom to zero, removing the
  sole table reference. RDH, RDX and RDY also use selector zero
  (like RDW, B.14), RSIZE uses zero (B.1). The forced all-custom
  draw additionally checks that only FS, DS and DT survive (flags
  003F hex and three tables).

Run `lake exe tests` and check `generated-text`. `selectorSeeds`
compares coded payloads and tests all four segments against the
reference results. For each generated stress file, `checkSelectors`
uses the same draws and resets inactive choices **before** emitting
tables and references. It checks the final random state, page images,
drop and segment counts, selector masks, exact table counts and OOB
capabilities in reference order. It decodes each segment and compares
both public file decoders with the composed pages. Only the original
files go to the optional output directory and jbig2dec comparison.
This establishes coverage of the selector rules. Other stream
restrictions have their own checks.

## Reproduce the row comparison

Run from the repository root with Poppler and Python. The script compares
each line in print order, including singleton and OOB rows. It computes
the canonical number independently by counting shorter code subtrees and
earlier ties. It checks the Lean literals and guard expectations against
the PDF, normalizing whitespace, minus, plus and infinity glyphs. Set
`verbose = True` to display every comparison. Expected final output is
`184 [(7, 5)]`. The two indices are one-based.

```sh
python3 -I - <<'PY'
import re, subprocess, ast
verbose = False
pdf = 'docs/ITU-T_T_88__08_2018.pdf'
raw = subprocess.check_output(['pdftotext','-layout','-f','108','-l','114',pdf,'-']).decode()
raw = raw.translate(str.maketrans('–−\uf02b\uf0a5', '--+∞'))
lean = open('JBIG2Spec/HuffmanTables.lean').read()
parts = re.split(r'Table B\.\d+ - Standard Huffman table [A-O]', raw)[1:]
assert len(parts) == 15
total = 0
diff = []
for n, part in enumerate(parts,1):
    src = lean.split(f'def tableB{n} : Table := [')[1].split(']')[0]
    rows = re.findall(r'⟨(\d+), (\d+), \(?(-?\d+)\)?, \.(\w+)⟩',src)
    codes = ast.literal_eval(lean.split(f'#guard codeNums codedB{n} == ')[1].splitlines()[0])
    flag = int(part.split()[1])
    assert flag == sum(k=='oob' for _,_,_,k in rows)
    lines = [s.strip() for s in part.splitlines()
             if re.match(r'^\s*(?:OOB|-?\d|-∞)',s) and 'Rec.' not in s]
    assert len(lines) == len(rows) == len(codes), (n,lines)
    lengths = [int(r[0]) for r in rows]
    for i, ((p,r,b,k),line) in enumerate(zip(rows,lines),1):
        p,r,b = map(int,(p,r,b))
        c = sum(1 << (p-j) for j in lengths if 0<j<p) + lengths[:i-1].count(p)
        assert c < 2**p and (p,c)==codes[i-1]
        prefix = format(c,f'0{p}b')
        expected = f'{b} {p} 0 {prefix}'
        if k=='oob':
            expected = f'OOB {p} {prefix}'
            assert (r,b)==(0,0)
        elif r:
            hi = b+2**r-1
            span = {'lower':f'-∞...{b}', 'upper':f'{b}...∞', 'normal':f'{b}...{hi}'}[k]
            expr = f'({b}-VAL)' if k=='lower' else (f'(VAL{-b:+})' if b else 'VAL')
            expected = f'{span} {p} {r} {prefix}+{expr} encoded as {r} bit' + ('s' if r!=1 else '')
        if verbose:
            print(n,i,expected)
        if re.sub(r'\s','',line) != expected.replace(' ',''):
            diff.append((n,i))
            print(n,i,'printed',line,'computed',expected)
    print(n,flag,len(rows))
    total += len(rows)
assert total == 184 and diff == [(7,5)]
print(total,diff)
PY
```

The table comparison and example replays were independent calculations.
The 8.6h2c review also ran the default Lean suite successfully.
The worked examples illustrate the procedures. The encoder construction
example on pp. 65–68 does not prescribe a unique way to choose lengths.
No Annex B table or procedure is excluded. Bitmap payloads, MMR and
arithmetic integers have separate audits.
