# Arithmetic coding audit

**Result.** The reference encoder and both decoder conventions reproduce the
H.2 data. The complete register trace agrees at all 256 decisions. One byte
consumption is missing from the printed trace. Two encoder diagrams need the
interpretations below. No change to the arithmetic algorithms is indicated.

Reviewed 2026-12-16 at `3d936a5ed2859026c70e9433b808573f35e9d2d2` throughout.
Source is the [verified ITU-T T.88 (08/2018) PDF](../standard.md#11-verified-downloads),
SHA-256 `dff16153d2b959d78e0018bfc0a054bd4ba136b0a156021b03e4743bfa6af2d6`.
Pages below are printed numbers. Add 12 for the one-based PDF page. I inspected
the diagrams in the PDF and compared the tables using its layout-preserving text.
Annex E defines required output (p. 108). Annexes G and H are informative
(pp. 127 and 129). The 2018 text supersedes the provisional secondary-source
notes in the Lean files, including the earlier uncertainty over Annex G.

## Clause checks

Names refer to [Spec.MQ](../../JBIG2Spec/MQ.lean) for decoding and
[Encode.MQ](../../JBIG2Encode/MQ.lean) for encoding. C1 is
[MQRoundTrip.roundTripT88 and roundTripFresh](../../JBIG2Spec/MQRoundTrip.lean).
C2 uses [MQEquiv.decode_sim, decodeFresh_eq and ofReader_eq](../../JBIG2Spec/MQEquiv.lean)
for the [production decoder](../../JBIG2/MQ.lean). These proofs relate Lean
programs. The PDF comparisons below supply the separate transcription check.

| Clause and pages | Requirement and declaration checked | Evidence and disposition |
|---|---|---|
| E.1–E.2.1, pp. 108–110, Figs E.1–2 | Process context and decision pairs in order. Subdivide into Qe and A − Qe, exchange when the latter is smaller. Keep 16-bit A normalized and carry at bit 27 of C. `EncState`, `encodeMany`, `encodeFresh` | Matches. `encode_A_range`, C1, H.2 |
| E.2.2–4, pp. 110–112, Figs E.3–7 | `encode` compares the bit with MPS. `codeLps` always renormalizes. `codeMps` skips the update for a normalized remainder. Add Qe to C exactly for the upper interval. | Matches both exchanges and unchanged MPS path. C1, H.2 |
| E.2.5, pp. 112–113, Table E.1 | `qeTable`, `qeAt` select NMPS or NLPS on renormalization. Switch MPS only for a switching LPS. | All integer fields match. [MQTable.qeTab_agree](../../JBIG2Spec/MQTable.lean) covers every packed context byte. Decimal issue below. |
| E.2.6–7, pp. 112–115, Figs E.8–9 | `renormeStep`, `renormeLoop`, `byteout`, `byteout7`, `byteout8` shift both registers, decrement CT, output at zero, propagate carry into pending B and recheck FF. | Matches prose and H.2 with two diagram corrections below. `renorme_fuel_suffices` |
| E.2.8, pp. 114, 116, Fig E.10 | `initenc` starts A at 8000 hex, C at zero, CT at 12 and preceding byte at zero. | Matches H.2. A fresh output buffer needs no preceding-FF branch (CT 13). |
| E.2.9–10, pp. 114–115, 117–118, Figs E.11–12 | `setbits` fills low 16 bits then subtracts 8000 hex if at or above old C + A. `flush` shifts by CT and outputs twice, omitting a final pending FF. `flushT88` supplies FF AC. | Matches, including exactly one marker prefix when the second byte is FF. Optional trailing pair removal omitted. C1 and EC 257 |
| E.3–E.3.2, pp. 116, 118–121, Figs E.13–17 | `decodeMany`, `State.chigh`, `decode`, `mpsExchange`, `lpsExchange` compare high 16 bits against Qe, subtract Qe at equality or above, and use reduced A for conditional exchange. Lower path sets A to Qe in both cases. | Matches. `decode_A_range`, C2, H.2 |
| E.3.3–5, pp. 119, 121–122, Figs E.18–20 | `initdec` loads first byte at bit 16, calls `bytein`, shifts seven and subtracts seven from CT. `renormStep` refills before shifting at CT zero. Ordinary input contributes B shifted eight, stuffed input nine with CT seven. | Matches. `renormd_fuel_suffices`, C2 and H.2 including FF 88 and FF 37 |
| E.3.4, E.3.6, pp. 119, 122 | `bytein` treats FF followed by a byte strictly above 8F hex as a marker. BP stays at FF, C gains FF00 hex and CT becomes eight. | Matches. `MQRoundTrip.decodeAll_append_marker` and EC 254. Recovery scope below. |
| E.3.7–8, p. 123 | Reset index and MPS to zero. Save and restore the GB and GR statistics where requested. | Matches. `freshContexts_get`, [TextArith.decodeRegion](../../JBIG2Spec/Diagnostic/TextArith.lean) starts fresh. [SymbolSegment.startContexts and retained](../../JBIG2Spec/Decode/Stored.lean) and [decodeSymbolSegment_eq](../../JBIG2Spec/Decode/Symbols.lean) cover dictionary reuse including GR alone for Huffman refinement. |
| G, pp. 127–128, Figs G.1–3 | Replace E.20, E.15 and E.19. `initdecG` complements B. `decodeG` compares against reduced A and subtracts that A on the lower path. `byteinG` adds FF00 − (B shifted eight), FE00 − (B shifted nine) or zero at a marker, modulo 2³². | Matches. H.2 includes all software C values. `agreeEG` guards add seeded cases. General E/G equivalence is unproved and production uses E. |
| H.2, pp. 150–155, Table H.1 | `t88Data`, `t88Encoded`, `bitsOf`, `t88Pairs` use one fresh context and MSB-first decisions. | Both vectors match exactly. [Tests.MQ.runKnown](../../Tests/MQ.lean) includes fast/spec lockstep. Direct trace comparison below. |

## Findings and disposition

* **Figure E.8, p. 114.** The loop returns to the CT test below the shift box.
  Taken literally it can stall whenever a second shift is needed. E.2.6 requires
  repeated shifts. At EC 26, Qe is 1101 hex and the LPS requires three shifts
  to reach 8808 hex at EC 27. Lean repeats the shift box.
* **Figure E.9, p. 115.** The seven-bit output box shifts by 20 but prints
  mask `0x7FFFFF`. Lean retains 20 bits with `0xFFFFF`. In a scratch copy of
  the encoder definitions, replacing just `s.C % 0x100000` with
  `s.C % 0x800000` in `byteout7` changed H.2 output byte 23 (one-based)
  from `37` to `38` hex. The other 29 bytes matched. Keep the 20-bit mask.
* **Table E.1, p. 113.** All 47 indices, binary and hexadecimal Qe values,
  NMPS, NLPS and SWITCH agree. Switch is set only at 0, 6 and 14. Both
  transitions at 46 stay at 46. Of the printed decimal approximations, 36
  differ from rounding Qe × 3 / 131072 to six places using the p. 112 formula.
  All 47 agree with rounding Qe × 1.5 / 65535. The integer fields govern coding.
* **Table H.1, p. 153.** EC 106 has a blank IN cell in the PDF. With CT at
  zero, renormalization advances BP from offset 10 to 11 (both bytes zero).
  CT is seven at EC 107. Counting a second `00` at EC 106 reconciles the trace
  with the published bytes and all subsequent states. Keep the decoder unchanged.
* **Strict and lenient inputs.** Both modes use the same bounded MQ reader.
  E.3.6 leaves error recovery unspecified. For a known-length slice, `byteAt`
  supplies FF beyond its end. Neither mode independently validates a final
  FF AC or scans forward to resynchronize. Truncated arithmetic payloads can
  therefore produce decisions, subject to other syntax and resource checks.
  This is permissive handling of malformed data. For unknown-length arithmetic
  generic regions, 7.2.7 and 7.4.6.4 (pp. 51, 75) separately require FF AC
  followed by a four-byte row count. [unknownLength](../../JBIG2/File.lean)
  locates that delimiter before MQ decoding. Virtual FF bytes cannot supply it.

## Reproducing the trace

From the repository root use `pdftotext -layout docs/ITU-T_T_88__08_2018.pdf .lake/references/t88.txt`.
For a visual check of EC 106 render PDF page 165. Compare the 47 rows on
printed p. 113 in index order with the four fields of `qeTable`. Convert each
binary and hexadecimal entry to an integer and use the two formulas above
for the decimal column. Compare the two hex dumps on p. 150 with the Lean
vectors before evaluating the trace.

I evaluated the following in Lean MCP with `import JBIG2Encode.MQ`, then
`open JBIG2.Spec.MQ`, then the unchanged private definitions from `byteinG`
through `decodeG` copied from `JBIG2Spec/MQ.lean` into the scratch input.
For each `n` in 0, 50, 100, 150, 200, 250 evaluate
`#eval (rows.drop n).take 50` with the numeral substituted. Concatenate
the six lists. This avoids truncating the diagnostic output.

```lean
open JBIG2.Spec.MQ JBIG2.Encode.MQ

def auditTrace (e : EncState) (s g : State) (cx : Contexts) :
    List Bool → List (List Nat)
  | [] => [(flushT88 e).map UInt8.toNat]
  | d :: ds =>
    let st := cx.get 0
    let q := (qeAt st.index).qe
    let (e', c) := encode e cx 0 d
    let (x, s', a) := decode s cx 0
    let (y, g', b) := decodeG g cx 0
    let ok := x == d && y == d && c == a && c == b && e.A == s.A && s.A == g.A &&
      s.pos == g.pos && s.CT == g.CT
    [ok.toNat, d.toNat, st.index, st.mps.toNat, (decide (e.A - q < q)).toNat, q,
      e.A, e.C, e.CT, e'.B, e'.outRev.length, e'.outRev.headD 0, s.C, s.CT, byteAt s.data s.pos,
      s.pos, s'.pos, g.C] :: auditTrace e' s' g' c ds

def rows := auditTrace initenc (initdec t88Encoded) (initdecG t88Encoded)
  (freshContexts 1) (bitsOf t88Data)
```

Compare rows 1–256 with the whitespace-separated cells of Table H.1.
Each first field must be 1. The next fields are D, I, MPS, CE (1 means X),
Qe, A, encoder C, CT and **post-decision** B. The next two fields give
the cumulative output count including the dummy and the most recently
emitted byte. Show OUT only on a count increase above one. The last fields
are decoder C, CT, **pre-decision** B, old and new BP, and software C.
For IN use the bytes after old BP through new BP inclusive. Compare Qe and
A as four hex digits, C as eight and bytes as two. For EC 0 check the
dummy zero, zero C placeholders and first two input bytes `84 C7`. For
EC 257 compare the last list to the full encoded vector and its suffix
after the 25 already emitted bytes to `DB 6A DF FF AC`.

The run visited 22 distinct indices with 47 conditional exchanges. All
256 leading checks passed. Only EC 106 differed in the printed cells.
The decoder consumed 29 bytes, reading AC as lookahead while BP stayed
on FF. All 30 output bytes and all 32 reconstructed source bytes matched.
