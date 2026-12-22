# Text regions and one-instance refinement

**Result.** The bilevel strip loop, eight placements, refinement displacement
and dictionary branch for one instance agree with T.88 (08/2018). Keep the
two legacy refusals. Both modes accept several out-of-domain fields. The
Huffman aggregate codebook also contains unavailable IDs, which fail later
at symbol lookup. These findings affect malformed input and diagnostics.

Initial review on 2026-12-16 at `1203f9703bae79d0f80fd31bb73611d8aeb774d9`.
The [caller checks](#caller-domains-and-malformed-recovery-86h2c) include later regressions.
Source is the [verified standard](../standard.md#11-verified-downloads),
SHA-256 `dff16153d2b959d78e0018bfc0a054bd4ba136b0a156021b03e4743bfa6af2d6`.
Pages are printed pages. Add 12 for one-based PDF pages. I checked the layout
text against the PDF diagrams for Figures 17–22 and 37–38 and the formulae
in Table 12. Reproduce with `pdftotext -layout docs/ITU-T_T_88__08_2018.pdf -`
and inspect PDF pages 39–40, 44 and 72. This supersedes provisional source
caveats in the text modules. Colour data in Figures 18 and 22 and 6.4.12
(pp. 32–33) are outside the bilevel scope.

## Segment inputs

| Requirement | Implementation and check | Disposition |
| --- | --- | --- |
| 7.4.3, pp. 59–62, Figures 37–38 | `JBIG2/SegmentData.lean`, `parseTextRegionHeader`, `TextFlags.headerSize`. After 17 region bytes read two flag bytes, Huffman flags only if Huffman (2 bytes), two signed AT pairs only for refinement template 0 (4 bytes), then unsigned 32-bit instance count. `parseTextRegionHeader_ser` in `JBIG2Spec/SegmentDataRoundTrip.lean` and `Tests/SegmentData.lean` exercise this layout. | Matches field order. Unused flags discussed below. |
| Text flags, pp. 60–61 | `decodeTextFlags_ok`, `fromSigned5_toSigned5`, `Text.Params.ofHeader`. Bits from LSB are Huffman 0, refinement 1, log strip size 2–3, corner 4–5, transpose 6, internal operator 7–8 (OR, AND, XOR, XNOR), fill 9, signed DS offset 10–14, refinement template 15. The five-bit value maps 0…15 unchanged and 16…31 to −16…−1 by subtracting 32. | Matches. Offset applies to subsequent S deltas only. External page combination is separate. |
| Huffman flags and matching, 7.4.3.1.2 and .6, pp. 61–63 | `decodeTextHuffFlags_ok`, `JBIG2/TextSegment.lean selectTables`, `selectTables_ok`. In increasing bit order the seven two-bit selectors choose FS B.6/7, DS B.8/9/10, DT B.11/12/13, then RDW, RDH, RDX, RDY each B.14/15. Value 3 consumes the next referred table. Value 2 is legal only for DS and DT. Bit 14 selects B.1 or the next custom RSIZE table. Bit 15 reserved. | Order and standard choices match. Missing table fails with detail 20. Surplus and OOB checks below. |
| 7.4.3.1.7, pp. 63–64, Table 32 | `readRunLengths`, `readSymLengths`, `readSymbolCodes`, `JBIG2Spec/Decode/SymbolCodes.lean readSymbolCodes_eq`. Read 35 four-bit lengths, assign B.3 codes. 0…31 literal, 32 repeats preceding length 3…6 times, 33 and 34 give 3…10 and 11…138 zeroes. Align after the symbol lengths and assign B.3 codes in symbol order. | See [Huffman review](huff.md) for run validity and table details. |
| 7.4.3.2, Table 34, p. 68 | `Referred.symbols`, `Referred.tables`, `decodeTextSegment`, `Text.decodeRegion`, `decodeRegionHuffman`. Concatenate exported symbols in reference order, preserving dictionary order. Arithmetic ID length is ceil(log₂ symbol count), Huffman uses the transmitted codebook. Fresh segment contexts. `checkRegion` and `checkCodeLen` impose resource limits. | Matches subject to limits. `JBIG2Spec/Decode/Text.lean decodeTextSegment_eq` covers dispatch. |

**Unused fields and custom tables.** Pages 61–62 require SBRTEMPLATE
and the five refinement selectors to be zero when SBREFINE is zero.
The parser omits these cross-field checks. The replay below locates
`042_11` text data at 60967. At +17 the words are 0001 and 1540 hex,
so the four RD selectors are all 1 with refinement disabled.
`Tests/SegmentData.lean` explicitly expects acceptance. A custom selector
still consumes a table even when unused. Pages 62–63 require exactly as
many table references as custom selectors and OOB capability **only** for
DS, where it is mandatory. The final table index is discarded and the
selector does not check capability. A DS table without OOB cannot end a
nonempty strip, but an extra table or unused OOB code can escape detection.
Keep this compatibility behavior in both presets under 6.1 (p. 13).
[FieldPolicy](../../Tests/FieldPolicy.lean) reproduces the 0001/1540
case and nonzero SBRTEMPLATE (8011). With refinement off, 00C0 or 4000
in the Huffman flags still require a table for RDW or RSIZE (detail 20
if absent). Reserved RDW selector 0080 and high bit 8000 fail earlier
in the segment parser (details 2 and 1). See [selector policy](huff.md).

## Bilevel procedure

The following names refer to `JBIG2Spec/Text.lean` and the corresponding
packed operations in `JBIG2/Text.lean`. Tables 9–11 (pp. 25–27) supply the
parameters, results and working variables. Figures 17, 19–21 (pp. 27–28)
give the nesting. I traced the following order through 6.4.5–11.

* **6.4.5–6, pp. 28–30.** `initLoop` fills SBW × SBH with SBDEFPIXEL,
  NINSTANCES and FIRSTS start at zero. `decodeLoop` reads DT₀ even for
  zero instances. For L = 2^LOGSBSTRIPS in {1,2,4,8}, initialize
  STRIPT = −DT₀·L. `startStrip` adds DT·L on each strip, including the
  first. Thus DT₀ = 2 and DT = 1 with L = 4 give −4 in signed arithmetic.
* **6.4.7–8, pp. 29–30.** Add DFS to persistent FIRSTS and start CURS
  there. `stripLoop` adds IDS + SBDSOFFSET to the advanced CURS for each
  subsequent instance. Negative deltas are possible (Note 2). Arithmetic
  uses IADT, IAFS, IADS respectively. Only IADS admits OOB here. Consume
  that terminator even on the last strip, rejecting a further instance
  beyond the declared count (detail 5). Each strip starts with an instance,
  so the count bounds the number of strips. Read the exit in 4a as return
  after the loop, the OOB in 4c(ii) as end of strip and the clipping
  instruction as applying to 4c(x), despite stale step references.
* **6.4.9–10, pp. 30–31.** `readCurT` consumes nothing for L = 1
  (CURT = 0), otherwise IAIT or exactly LOGSBSTRIPS raw Huffman-stream
  bits. `instanceStep` uses TI = STRIPT + CURT and reads ID via IAID or
  SBSYMCODES. `instanceBitmap_id_lt` checks the successful index bound.
  Missing symbol fails with detail 2. `Source.value` rejects unexpected
  OOB (detail 1). See [Annex A review](integer.md).
* **6.4.5 step 4c(vi–xii), pp. 29–30.** `place` uses the decoded
  instance dimensions, including refinement. `preAdvance` adds W−1
  for horizontal right or H−1 for transposed bottom. SI is then CURS.
  `placement` maps (SI,TI) to (x,y), swapping for transpose. Subtract
  W−1 on right and H−1 on bottom to get the top left. Combine clipped
  pixels with SBCOMBOP ([bitmap review](bitmap.md)). `postAdvance`
  handles horizontal left or transposed top. Increment NINSTANCES once.

Independent substitution with incoming CURS = 10, TI = 20, W = 3, H = 2
gives the following check of `Corner.ofRefCorner` and all four operations.
The source guards near lines 657–668 test fixed **SI** and total advance
separately.

| Transpose | Corner bits | Pre | Reference (x,y) | Top left | Post |
| --- | --- | ---: | --- | --- | ---: |
| 0 | 00 bottom left | 0 | (10,20) | (10,19) | 2 |
| 0 | 01 top left | 0 | (10,20) | (10,20) | 2 |
| 0 | 10 bottom right | 2 | (12,20) | (10,19) | 0 |
| 0 | 11 top right | 2 | (12,20) | (10,20) | 0 |
| 1 | 00 bottom left | 1 | (20,11) | (20,10) | 0 |
| 1 | 01 top left | 0 | (20,10) | (20,10) | 1 |
| 1 | 10 bottom right | 1 | (20,11) | (18,10) | 0 |
| 1 | 11 top right | 0 | (20,10) | (18,10) | 1 |

**Refinement, 6.4.11–11.5, pp. 31–32, Table 12.** With SBREFINE clear,
RI is implicitly zero. Otherwise read a full IARI integer or one raw
Huffman-stream bit. Zero returns the original symbol. One reads RDW, RDH,
RDX, RDY in order. `refineParams` uses source dimensions plus RDW and RDH,
rejecting negative results before natural conversion (detail 3).
`checkRefined` applies size limits. GRREFERENCEDX = floor(RDW/2) + RDX,
GRREFERENCEDY = floor(RDH/2) + RDY. Lean signed division by positive two
rounds down even for −1. Transposition leaves these image axes unchanged.
Use SBRTEMPLATE, its AT pairs where applicable, the selected reference
and TPGRON = 0. All agree.

Arithmetic continues on the same stream. `huffRefine` reads SBHUFFRSIZE,
rejects OOB or negative length (details 1 or 7), aligns and bounds the
byte slice, reporting truncation if short. It restarts arithmetic registers,
carries refinement probabilities and advances by the full size. There is
no independent check of arithmetic termination or actual consumption.
Even a zero-byte slice can supply virtual fill ([MQ review](mq.md),
E.3.6, p. 123). See the second refusal below.

### Caller domains and malformed recovery (8.6h2c)

**Refinement size.** For 6.4.11 step 7 and 6.5.8.2.2, count exactly
the compressed refinement bytes. [Encode.Text.huffItem](../../JBIG2Encode/Text.lean)
codes the length of `MQ.flushT88`, aligns, then emits those bytes.
Keep the bounded reader in both presets. A prefetch position does not
measure the logical length. Acceptance of a short unterminated block
or surplus bytes inside the declared length is recovery under 6.1.

`FieldPolicy.slices` uses a white reference. The terminated block
and two surplus bytes inside its declared slice both yield white.
An empty slice yields black even with following data, and one byte
00 yields white. Asking for two bytes with only one available gives
truncation at byte 1 (2/1). Negative and OOB sizes fail at byte 0
(0/7 and 13/1). In `refinementFiles` a black reference and raw CURT 1
give a dot at row 1 with RI 0. RI 1 with the exact size or two extra
declared bytes yields blank and finds the following DS terminator.
Zero size gives the dot again, and two requested bytes with one
available fail before decoding.

**Plan inputs.** Table 11 (pp. 26–27) requires signed 32-bit DT
(including the initial value), DFS, IDS, RDWI, RDHI, RDXI, RDYI and
coordinates STRIPT, FIRSTS, CURS, SI, TI. Keep each in −2147483648
through 2147483647, including the scaled strip origin. SBDSOFFSET
is signed five-bit (−16…15). Counts, sizes and IDI are unsigned
32-bit. The ID must index SBSYMS and have an IAID of the given
width or an assigned Huffman symbol code. Use a nonempty strip for
each transmitted strip and exactly SBNUMINSTANCES instances overall.

* CURT is zero without transmission for L = 1, otherwise 0…L−1
  (IAIT or LOGSBSTRIPS raw bits). `planOf` rounds T down to the strip
  origin, so this works for negative T too. `Plan.ordered` checks this
  range and the encoder's ordering convention. The latter is stronger
  than necessary for decoding (6.4.5 Note 2).
* RI is implicitly zero without refinement. Otherwise transmit exactly
  0 or 1 by IARI or one raw bit. `refItems` derives it from the optional
  refinement. Require nonnegative resulting dimensions and valid
  reference pixels, including a causal RA1 and signed-byte RA2.
* `Plan.valid` checks arithmetic representability (magnitude at most
  4436 + 2³² − 1) and the round-trip hypotheses. Callers still need the
  narrower domains above and, for Huffman, the [table checks](huff.md).
  Keep the low-level inversion hypotheses unchanged.

**Evidence.** Run `lake exe tests`. `field-policy` checks 22 direct
cases and 37 files through both public decoders in both modes. File
errors must agree including offsets, with independent expectations
for kind, stage and details. For STRIPT 2 and L = 2, IAIT 0 and 1
place dots at rows 2 and 3. Recovery accepts −1 and 2 (rows 1 and 4)
even in `Plan.valid`. One raw bit rejects both, three accept 7 and
reject 8. IARI 0 gives a dot at row 0, while 1, −1 and 2 all refine
to white. IAIT and IARI OOB fail at text with 7/1 and 8/1. RA1 (0,0)
is tolerated unused and fails on use (0/4). RA2 (127,−128) works.
A negative refined width fails (0/3). These out-of-domain recoveries
are shared under 6.1. No conforming case required a decoder change.

**Informative H.1 cross-check, pp. 149–150.** Segment 18 flags 8C12 hex
give L = 1, top left, horizontal, offset 3, refinement template 1.
IDs 1,0,1,2 have instance widths 6,6,5,14. For the third, deltas
(−1,2,1,−2) turn 6 × 6 into 5 × 8 with displacement (0,−1).
Origins along x are 0,8,16,23. Step xviii prints CURS = 18, but
16 + 5 − 1 = 20 and the next gap gives 23. The instance labels
also slip at ix and after xviii, and the fourth RI is omitted in the
trace. Follow the normative loop. See [Annex H checks](../annex-h-audit.md).

## Dictionary call sites and legacy data

Sections 6.5.8.2–6.5.8.2.4, pp. 37–39, Tables 17–18, compared with
`symbolBitmap`, `refineOne`, `refineParams`, `aggParams`, `aggTables`
and both sources in the two `SymbolDict.lean` modules.

* REFAGGNINST ≤ 0 fails. **Exactly one** takes Table 18. Read ID then
  IARDX and IARDY or two B.15 deltas. The repeated X table name for Y
  makes no numerical difference. Use the offsets directly with SYMWIDTH,
  HCHEIGHT, SDRTEMPLATE, SDRATs and TPGRON off. Huffman uses B.1 byte
  size and alignment. No strips, RI, RDW or RDH. A normal text region
  with SBNUMINSTANCES = 1 still uses the entire strip procedure.
* Larger counts use Table 17 on the dictionary stream with shared
  contexts, strip size 1, refinement on, top left, horizontal, OR,
  fill and DS offset zero, count REFAGGNINST. Huffman uses B.6, B.8,
  B.11, four B.15s and B.1 in selector order. Matches.
* Both paths use ceil(log₂(inputs + declared new)) bits for arithmetic
  IDs and at least one bit for Huffman. Only inputs plus already decoded
  symbols are available. Section 6.5.8.2.3 specifies that many Huffman
  codes. `aggTables` prebuilds codes for the **full** count, with
  `instanceBitmap` rejecting future IDs. The one-instance path similarly
  reads fixed-width bits before lookup. Same assignments on valid IDs.
  Record this diagnostic distinction if testing first-error location.

I independently replayed these prefixes from the repository root.
The script assumes these three random-access files with short reference
lists and one-byte reference and association fields. The arithmetic
prefix uses only fresh probability states (distinct integer kinds and
distinct tree nodes per call) and contains no FF. Thus Qe stays 5601 hex
for every decision sampled. The script prints raw codes with arithmetic
before/after byte positions or Huffman bit and absolute byte positions.
It deliberately stops before decoding any refinement pixels.

```sh
sha256sum corpus/files/artifex-tests/jbig2/042_1[34].jb2
python3 -I - <<'PY'
from pathlib import Path
def data(n):
    return Path(f'corpus/files/artifex-tests/jbig2/042_{n}.jb2').read_bytes()
def starts(b):
    i=13
    sizes=[]
    while True:
        t=b[i+4]&63
        i+=11+(b[i+5]>>5)
        sizes.append(int.from_bytes(b[i-4:i],'big'))
        if t==51: break
    return [i+sum(sizes[:j]) for j in range(len(sizes))]
for n in [11,13,14]:
    b=data(n)
    pos=starts(b)
    print(n,pos,b[pos[2]:pos[2]+22].hex(' '),b[pos[3]:pos[3]+22].hex(' '))
buf=data(13)[5833:5844]
assert 255 not in buf
C=int.from_bytes(buf[:2],'big')<<15
A,pos,ct=0x8000,1,1
def bit():
    global C,A,pos,ct
    q=0x5601
    A-=q
    if C>>16 < q:
        v=int(A>=q)
        A=q
    else:
        C-=q<<16
        v=int(A<q)
    while A<0x8000:
        if not ct:
            pos+=1
            C+=buf[pos]<<8
            ct=8
        C<<=1
        A<<=1
        ct-=1
    return str(v)
for tag,n in [('IADH',4),('IADW',4),('IAAI',4),('IAID',12),('IARDX',4)]:
    before=5833+pos
    code=''.join(bit() for _ in range(n))
    print(tag,code,before,5833+pos)
bits=''.join(f'{x:08b}' for x in data(14)[7729:7740])
p=0
def read(name,n):
    global p
    s=bits[p:p+n]
    print(name,p,7729+p//8,s)
    p+=n
read('DH',1)
read('DW',2)
read('AI',5)
read('ID',12)
read('X',1)
read('Y',1)
read('RSIZE',5)
read('alignment',5)
read('DW',1)
read('AI prefix',2)
read('AI',8)
read('DT0',1)
read('DT',1)
read('DFS prefix',2)
read('DFS',7)
read('ID',12)
PY
```

* **042_13**, SHA-256 `b72d638238e84ae56ef03a8f7b67ab203e88742a4bfc3d79fe9c5954b95640d8`.
  Segment 3 starts at 5811, flags 0002, coded bytes at 5833 after
  8 AT bytes, 4 refinement AT bytes and two counts. Segment 2 exports
  468, segment 3 declares 1972 new, hence 12 ID bits. IADH, IADW and
  IAAI each give 0001 (+1). IAID gives 000100011110 (286). The next
  line is `IARDX 1000 5837 5838`. Negative zero means OOB, illegal for
  X. `SymbolDict.Source.value` reports the pre-read offset 5837,
  malformed symbolDict (11,1).
* **042_14**, SHA-256 `dd8b3f97cbe01b01b408006070a87f7ffd162a40dec92f6d31dbdd133e158547`.
  Segment 3 starts at 7715, flags 0003, same counts, coded bytes at
  7729. B.4 0, B.2 10 and B.1 00001 give +1,+1,1. ID, X and Y
  are zero. B.1 00000 gives zero bytes, then five alignment bits.
  Under current fill handling the next DW starts at bit 32. DW = 0,
  AI = 16 + 8 = 24, then Table 17 DT₀ = DT = 1 and DFS = 0.
  The line `ID 54 7735 111010100001` gives 3745, exceeding even the
  full 2440-code table (469 symbols available). Malformed Huffman
  (0,0) at 7735. This explains the parser position independently of
  pixel values.

These offsets agree with `Tests/AnnexH.lean refDeviations`. See also
`Tests/Pdf.lean` for embedded refusals. The [prior draft-format
experiment](../deviations-from-spec.md) recovered the two pages by
forcing Table 17 for one instance and broke 30 distinct other streams.
I did not repeat that experiment. Retain the published branch in both modes.

## Evidence boundary

`instanceStep_spec`, `startStrip_spec`, `stripLoop_spec`, `decodeLoop_spec`
and the three dimension theorems in `JBIG2Spec/Text.lean` expose the
loop and output shape. `JBIG2Spec/C9.lean` gives `c9_text_arithmetic`
and `c9_text_huffman` for implementation agreement including diagnostic
outcomes under their hypotheses. `JBIG2Spec/TextRoundTrip.lean`
covers arithmetic composition under plan conditions. `Tests/Text.lean`
exercises both codings and mutations, `Tests/GeneratedText.lean`
covers custom coding, including [malformed selector cases](huff.md).
The 8.6h2c review ran the default build and test suite. Shared
placement functions and matching decoder outcomes still require the
independent standards checks above.
