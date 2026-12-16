# Arithmetic integers and symbol IDs

**Result.** All six branches of Figure A.1, all signed cases of Table A.1,
OOB and the separate IAID procedure agree with the Lean algorithms. The
32-bit payload limits the last branch. A.3's informal memory comparison
needs a symbol **count**. Two checks on invalid text values are absent in
both decoder modes, as detailed below.

Reviewed 2026-12-16 at `d30e239dda1d888ff2d9fa4a7c9ff614201bf459` throughout.
Source is the [verified T.88 (08/2018) PDF](../standard.md#11-verified-downloads),
SHA-256 `dff16153d2b959d78e0018bfc0a054bd4ba136b0a156021b03e4743bfa6af2d6`.
Page numbers are printed pages. Add 12 for one-based PDF pages. Annex A is
normative (p. 89). I checked the layout text and the PDF diagram directly.
This resolves the provisional secondary-source caveat in the integer modules.
The [MQ audit](mq.md) covers the underlying Annex E bit decisions.

## A.1 and A.2, pp. 89–91

The paired declarations below are in [Spec.IntCode](../../JBIG2Spec/IntCode.lean)
and [IntDecode](../../JBIG2/IntDecode.lean). The C3 proofs are in
[IntCodeEquiv](../../JBIG2Spec/IntCodeEquiv.lean) and
[IntCodeRoundTrip](../../JBIG2Spec/IntCodeRoundTrip.lean).

| Requirement | Declarations and evidence | Disposition |
|---|---|---|
| A.1, p. 89 and 4.2, pp. 7–9. Separate probability estimates per procedure and history | `IntCxs.fresh`, `specCall`, `IAxKind.index`, `IAxKind.offset`, `iaidOffset`, `intContextsSize`. `offset_disjoint`, `offset_add_le` and `c3_interleaved` | Matches. Thirteen disjoint 512-byte sets followed by IAID at relative offset 6656. One MQ stream, with each set adapting across its own calls. |
| A.2 steps 1–3, pp. 89–90. Restart PREV at 1 each call. Use its low nine bits **before** each decision, including sign and range decisions | `iaxProc`, `readBit`, `selectRange`, `readBits`, `nextPrev`, `decodeIAx`. `iaxProc_asks`, `nextPrev_lt`, `nextPrev_toNat` and the 512 × 2 bitwise guard in the specification | Matches. For decision d set q = 2·PREV + d. Below 256 use q. Otherwise forcing bit 8 after masking to nine bits gives 256 + (q mod 256). At PREV 255 the two successors are 510 and 511, at 256 they are 256 and 257. |
| Figure A.1, p. 90 and A.2 step 4, Table A.1, p. 91. Choose the range, read the payload and apply the sign | `ranges`, `ranges_eq`, `selectRange`, `readBits`, `iaxResult`, `iaxProc_leaves`, both `decodeIAx_bound` theorems, `c3_iax_fast_eq` | Matches the branch-by-branch check below. The fast accumulator and addition use UInt64, then convert to Int before negation. |
| A.2 p. 90, last paragraph. Preserve other sets across calls | `c3_iax_fast_eq`, `c3_iaid_fast_eq`, `c3_interleaved_rel` | Matches. Given related registers and an adequate related slice, each call preserves the relation and leaves bytes outside the slice unchanged. |

Figure A.1 reads the sign first. A zero exits the range tests, a one
continues, and the fifth one takes the last branch immediately. Read the
payload as an unsigned value most significant bit first and add the lower
endpoint. The prefixes below **exclude** the sign. The decision totals include it.

| Prefix | Payload bits | Magnitude | Decisions | Sign 0 | Sign 1 |
|---|---:|---:|---:|---|---|
| `0` | 2 | 0–3 | 4 | 0…3 | OOB, −1, −2, −3 |
| `10` | 4 | 4–19 | 7 | 4…19 | −4…−19 |
| `110` | 6 | 20–83 | 10 | 20…83 | −20…−83 |
| `1110` | 8 | 84–339 | 13 | 84…339 | −84…−339 |
| `11110` | 12 | 340–4435 | 18 | 340…4435 | −340…−4435 |
| `11111` | 32 | 4436–4294971731 | 38 | 4436…4294971731 | −4436…−4294971731 |

The complete first branch in payload order gives `0000` through `0011`
for 0 through 3, then `1000` for OOB (`none`), `1001` for −1, `1010`
for −2 and `1011` for −3. This accounts for the split negative entries in
Table A.1. No other leaf is reserved. A.2 defines its own sign handling
(5.4.4, p. 12). In particular, the positive zero leaf is a number.

**Table notation.** The infinity signs on p. 91 cannot extend the 32-bit
residual beyond 4294967295. The endpoints above follow Figure A.1 and
the explicit payload width in the table. `maxMagnitude` is 4436 + 2³² − 1.
No signed 32-bit clamp belongs in the decision tree. Individual callers
have their own variable widths.

## A.3, pp. 91–92

For width L = SBSYMCODELEN, after k decisions PREV is 2ᵏ plus the unsigned
k-bit prefix. The context before a decision therefore lies in 1…2ᴸ−1,
and even the final PREV fits in L+1 bits. Keeping the whole value implements
the specified low L+1 bits. Subtracting 2ᴸ at the end removes exactly the
leading one.

| Requirement | Declarations and evidence | Disposition |
|---|---|---|
| A.3 steps 1–2, p. 91. Exactly L decisions, full history, no sign, OOB or sliding window | `iaidBits`, `iaidProc`, `iaidLoop`, `iaidProc_asks` | Matches. Width zero consumes no decisions, uses no context and returns 0. The allocation still has one slot. |
| A.3 steps 3–4, p. 92. Remove the sentinel and return the ID | `decodeIAID`, `idMask`, `iaidProc_leaves`, both `decodeIAID_lt` theorems, `c3_iaid_fast_eq` | Matches through L = 63 for UInt64. At 63 all ones give final PREV = 2⁶⁴−1. The mask then returns 2⁶³−1. The specification uses Nat. The fast result bound alone does not establish equivalence above 63. |
| A.3 p. 92, 7.4.3.2 step 3 and Table 34 p. 68, 7.4.2.2 steps 3–7 p. 58, E.3.7–8 p. 123. Allocate 2ᴸ contexts, keep L fixed within a segment, reset integer statistics between segments | [decodeTextSegment](../../JBIG2/TextSegment.lean), `Text.decodeRegion`, `Text.freshContexts`, [SymbolSegment.decodeArith](../../JBIG2/SymbolSegment.lean), [DictArith.decodeArith_eq](../../JBIG2Spec/Diagnostic/DictArith.lean) | Matches. Text starts fresh. A dictionary may import or retain generic and refinement contexts. It appends fresh integer contexts and extracts only the bitmap contexts at completion. Nested aggregate text shares the dictionary stream and integer contexts. |

**Memory wording.** For N positive symbols and L = ⌈log₂ N⌉, N ≤ 2ᴸ < 2N.
The p. 92 comparison to twice the maximum ID fails literally for N = 3
(IDs 0–2, four contexts). The formula using N holds, including N = 1.
`Spec.SymbolDict.ceilLog2` also returns 0 for N = 0, where the logarithm
is undefined and no ID can be used. Unused bit patterns for non-power-of-two
counts remain ordinary IAID results. The symbol lookup rejects them. For
N = 3, decisions `11` produce ID 3 and the lookup fails.

**Implementation limits.** `Text.checkRegion` and `SymbolDict.checkDict`
bound counts. `Text.checkCodeLen_ok_iff` gives L ≤ 63 and either L = 0 or
2ᴸ < 2·maxSymbolsTotal. The dictionary computes L from its checked total
and caps it at 63. Excess returns `limitExceeded` for `symbolsTotal`.
The [default limit](../../JBIG2/Limits.lean) of 2²⁰ gives L ≤ 20.
The arithmetic bound of 63 makes no guarantee that an allocation of 2⁶³
bytes is feasible. The low-level decoder expects the caller to supply the
layout and width. Segment entry points derive the width.

## Uses and invalid values

I compared [Spec.Text](../../JBIG2Spec/Text.lean) with [Text](../../JBIG2/Text.lean)
and [Spec.SymbolDict](../../JBIG2Spec/SymbolDict.lean) with
[SymbolDict](../../JBIG2/SymbolDict.lean), including both `arithSource`
definitions. For every row the region-level proof evidence is
[`c9_text_arithmetic` and `c9_dictionary_arithmetic`](../../JBIG2Spec/C9.lean),
which include diagnostic errors and post-decode state. The clause comparisons
are independent of fast/spec agreement.

| Clause and pages | Use and declaration | Disposition |
|---|---|---|
| 6.4.5–9, pp. 27–30 | `decodeLoop`, `startStrip`, `stripLoop`, `readCurT` | Matches. IADT supplies initial and subsequent strip deltas, IAFS the first S delta, IADS subsequent S deltas or OOB to end a strip. IAIT supplies the within-strip T coordinate for every instance unless SBSTRIPS = 1, when it is implicitly zero. This resolves A.1's imprecise description of IADT. |
| 6.4.10–11.4, pp. 31–32 | `instanceStep`, `instanceBitmap` | Matches. IAID selects a symbol. With refinement enabled decode IARI, then for RI = 1 decode IARDW, IARDH, IARDX and IARDY in order. The one-bit **value** of RI uses a full A.2 integer (`0000` or `0001`). Only the Huffman path reads a raw flag. |
| 6.5.5–7, pp. 34–36 and 6.5.10, p. 40 | `heightLoop`, `classLoop`, `exportLoop` | Matches. IADH changes height, IADW changes width or ends the class with OOB. IAEX supplies export run lengths. Negative runs and runs extending beyond the total are rejected. |
| 6.5.8.2–6.5.8.2.4, pp. 37–39, Table 17 | `symbolBitmap`, `refineOne`, `aggParams`, `Params.codeLen` | Matches. IAAI gives the instance count. Nonpositive counts fail. One invokes IAID via 6.4.10, IARDX and IARDY directly, with no strip or RI fields. Larger counts invoke text decoding. Both use L from all input plus declared new symbols, even though only inputs and symbols already decoded are available. A.3's text-only description includes this direct cross-reference. |

**Strict and lenient.** Both use the same arithmetic procedures. Only IADS
and IADW accept OOB as a terminator. Elsewhere `Source.value` reports
`malformed` with kind index and detail 1. Missing symbol IDs give detail 2
at the relevant lookup. [Tests/AnnexH.lean](../../Tests/AnnexH.lean)
`refDeviations` records the legacy `042_13.jb2` one-instance failure at
offset 5837, IARDX index 11, detail 1. Its [Huffman counterpart](../deviations-from-spec.md)
does not use Annex A.

**Caller policy finding.** Table 11 (pp. 26–27) describes unsigned one-bit
RI and unsigned three-bit CURT. In both modes `instanceBitmap` branches on
zero versus any nonzero integer, so IARI = 2 enters refinement. When
`SBSTRIPS > 1`, `readCurT` passes even IAIT = −1 to coordinate arithmetic. Neither
case triggers a local range error. The [text caller tests](text.md#caller-domains-and-malformed-recovery-86h2c)
confirm this recovery on invalid inputs. Valid callers restrict RI to
0 or 1 and CURT to 0 through SBSTRIPS − 1. Clause 6.1 (p. 13) leaves decoder behavior outside
stream restrictions undefined. C3 and C9 do not promise rejection of every
out-of-range caller variable. No Annex A decision rule needs changing.

## Reproduction and scope

Render Figure A.1 with `pdftoppm -f 102 -l 102 -singlefile -png docs/ITU-T_T_88__08_2018.pdf /tmp/t88-a1`.
Read the facing table and examples with
`pdftotext -layout -f 101 -l 104 docs/ITU-T_T_88__08_2018.pdf -`.
I extracted both Lean `ranges` literals, checked them against the diagram,
checked the mask identity for all 1024 inputs and replayed the two printed
examples. This reproduces those source and arithmetic checks from the root.

```sh
python3 -I - <<'PY'
import re
for file in ('JBIG2/IntDecode.lean', 'JBIG2Spec/IntCode.lean'):
    line = open(file).read().split('def ranges :')[1].splitlines()[1]
    rows = [tuple(map(int, r)) for r in re.findall(r'\((\d+), (\d+)\)', line)]
    assert rows == [(2,0),(4,4),(6,20),(8,84),(12,340),(32,4436)]
    print(file, [(b, b + (1 << k) - 1) for k, b in rows])
for p in range(512):
    for d in (0, 1):
        q = 2*p + d
        assert (q if p < 256 else ((q & 511) | 256)) == (q if p < 256 else q%256 + 256)
for bits in ('0101000', '010'):
    p = 1
    for d in bits:
        print(p, end=' ')
        p = 2*p + int(d)
    print('final', p)
PY
```

The IADW example (p. 91) asks contexts 1, 2, 5, 10, 21, 42, 84.
Sign 0, selector `10` and residual `1000` yield 4 + 8 = 12. IAID (p. 92)
asks 1, 2, 5 and returns 10 − 8 = 2. The informative H.1 walkthrough
(pp. 148–149) also uses IARI values 0, 0 in the aggregate and 0, 0, 1
in the text region. See the [H.1 page comparison](../annex-h-audit.md).

[Encode.IntCode](../../JBIG2Encode/IntCode.lean) uses `prefixFor`, `natBits`,
`iaxBits` and `iaidBits` to generate decisions. The C3
`c3_iax_roundTrip_seq` and `c3_iaid_roundTrip_seq` proofs require
`IAxInRange` and IDs below 2ᴸ respectively. Outside those bounds low bits
can truncate. For example the encoder guard for maxMagnitude + 1 recovers
4436. [Encode.Text](../../JBIG2Encode/Text.lean) checks the magnitude and
ID bounds in `Plan.valid` and `instOk`, and emits binary RI via `refItems`.
These checks address representability, separate from caller field widths.

[Tests/IntCode.lean](../../Tests/IntCode.lean) checks `boundaryValues`
with both signs and OOB, `expectedDecisions`, `idsFor` at widths 0–16,
and `interleaveOk` across all sets. I inspected those tests and the proofs
at the revision above without rerunning the Lean suite. No Annex A procedure
is excluded. Huffman codes, raw fields, bitmap decoding, colour and stream
termination are outside this integer audit.
