# Segment headers, graph and retention

**Embedded ordering corrected.** T.88 7.1 and D.3 distinguish logical
segment order from physical storage. Since `a1151e5`, both embedded pipelines
sort the parsed segments from both buffers together before graph validation.
The [90-byte regression](#embedded-order-counterexample) now yields the
same white pixel in either storage order. Standalone files still require
increasing segment numbers.

**Repeated references corrected.** Since `67f6433`, one segment can
use the same live dictionary twice even if the first use clears retention.
The [wire tests](#repeated-targets) distinguish a second use in the same
header from use in a later segment. The [policy review](#graph-policy-replays)
at `265eb9e` found no further valid-input graph defect in these cases.

The initial review covered revision `2ce7bdfd5980a5c6d87cec740ba35b7c3e543f6a`
and [T.88 (08/2018)](../standard.md#11-verified-downloads). Pages are printed
numbers. I checked the primary text and rendered PDF pp. 60–64 for Figures
27–29 and the two header examples. The independent Python checks below
date from that review. The [file audit](file.md#embedded-order-and-pdf-contract)
records the follow-up at `3dde116`, including the Lean tests. Per 6.1 p. 13,
tolerating a stream that violates a restriction is a reader policy decision.
The order counterexample concerns valid data.

## Header and length review

See [Segment](../../JBIG2/Segment.lean), [File](../../JBIG2/File.lean),
[header round trips](../../JBIG2Spec/SegmentRoundTrip.lean),
[Tests/Segment](../../Tests/Segment.lean) and [Tests/File](../../Tests/File.lean).

| Clause and pages | Requirement and implementation | Evidence and disposition |
|---|---|---|
| 7.1, 47–48, 7.2.1–2, 48–49, Fig. 27 | Byte-aligned header and data. Read unsigned 32-bit number, flags, count and retention, references, page and data length. Number 0 through FFFFFFFF inclusive, gaps permitted. Unused final data bits must be zero and the decoder must ignore them. | Matches `parseHeader`, `readData`, `parseHeader_spec`, `parseHeader_progress`, `readSegment_spec`. Minimum 11 bytes. No global final-bit test is appropriate. Explicit internal row padding is separate, see [MMR review](mmr.md). |
| 7.2.3, 49, Fig. 28 | Type in bits 0–5, long page bit 6, deferred non-retain bit 7. | Matches extraction in `parseHeader` and `flags_decode`. Deferred contract unchecked, see below. |
| 7.2.4, 49–50, Fig. 29 | For R = 0…4, high three bits give R, low five give retention. Reject tags 5 and 6. For R ≥ 5 read tag 7 and 29-bit count followed by ceil((R+1)/8) bytes. Bit 0 is self, then references in order, LSB first in each byte. Unused retention bits must be zero. | `readCount`, `longCount`, `readRetention`, `bitsLSB`, `retainSelf`, `retainsReferred` match layout, checking the count limit before lists. `readCount_spec`, `parseHeader_retention_length`, `runForms`. **Permissive** on long R ≤ 4 and nonzero spare bits. |
| 7.2.5, 50–51 | Exactly R references, each lower than the current number. Width by **current number** is 1 byte through 256, 2 through 65536 and 4 thereafter. | Matches `refWidth`, `readRefNum`, `readRefs`, `resolveRefs`. `readRefs_spec`, `runForms` cover 256/257 and 65536/65537. No sort of the reference list. |
| 7.2.6, 51 | Page association unsigned 1 or 4 bytes, zero means global. First page numbered 1. | `readPage`, `readPage_spec` match encoding. No first-page number check. No further requirement for consecutive page numbers inferred. See page rules below. |
| 7.2.7, 51 | Four-byte data length excludes the header. FFFFFFFF signals unknown length for immediate generic type 38. | `parseHeader` rejects this sentinel on all other types, including 39. `dataLengthAt`, `readData`, `Input.dataReader` bound data by source. `readData_spec`, `parseFile_fits`, `parseEmbedded_spec`, `dataReader_ok`. |
| 7.2.7, 51, 7.4.6.4, 74–75, 6.2.6, 20 | Unknown length uses byte 18 for coding. Scan for FF AC in MQ or 00 00 in MMR and include the following four-byte row count. Actual rows cannot exceed declared height. | Matches `unknownLength`, `scanEnd` and [decodeGenericSegment](../../JBIG2/GenericSegment.lean). `unknownAtBytes` first skips 0 MMR or 2/8/24 arithmetic AT bytes so legal coordinate bytes cannot fake termination. `splitRowCount` supplies actual height. MMR excludes the delimiter from the coded slice and calls `decodeTerminated`. `runUnknownLength`, `runMmrDelimiter` include following EOF, marker failures and the 10 × 1 black row. |
| 7.4.8–11, 77–80 | Exactly 19 bytes page information, 4 end of stripe, 0 end of page and 0 EOF. | [PageInfo](../../JBIG2/PageInfo.lean) `parsePageInfo`, `parseEndOfStripe`, `parseEndOfPage`, `parseEndOfFile` use `expectEnd`. Corresponding `*_rd` proofs. Payload checks happen when decoded, so page selection may skip them. |
| 7.3, 52–53 | Only the 22 enumerated type numbers are defined. | `SegmentType.ofCode`, `toCode_ofCode`, `isDefined`, `checkHeader` match. Reserved codes survive parsing but fail validation. Use the explicit list including 54 despite the explanatory metadata nibble list on p. 53 calling 6–13 reserved. Colour decoding excluded. |

[Encode.File.mkHeader](../../JBIG2Encode/File.lean) chooses the short
form through four references, zero-pads unused bits and clears deferred
non-retain. The lower-level [serializer](../../JBIG2Encode/Segment.lean)
and `parseHeader_serialise` also support noncanonical parsed forms. Its
`WF` describes encodability, not the full graph or format restrictions.
For example, count byte 02 hex names zero references but has bit 1 set,
and `E0 00 00 01 03` gives long form for one reference. Both parse.

### Printed examples and type map

Both 7.2.8 examples on pp. 51–52 end at the page field, omitting the
four-byte data length required by Figure 27. Tests `ex1` and `ex2` supply
lengths 16 and 32 respectively. Example 1's 6B hex retains self and
references 1 and 3, releasing reference 2. Example 2's text describes
self retained and releases of references 1 and 8. The printed `02 FD`
gives the opposite decisions for the ten active bits and sets all six
spare bits. The two bytes matching the prose would be `FD 02`. Keep
Figure 29 and 7.2.4 as the rule. The example's informal upper cutoff
65535 also yields to 65536 in 7.2.5.

From the repository root, compare the fixtures to the PDF prefixes and
read the literal type mapping. Output columns give prefix size, supplied
length, self, one-based released reference positions and spare-bit value.

```python
from pathlib import Path
import re
s = Path("Tests/Segment.lean").read_text()
for i in (1,2):
    vals = s.split(f"def ex{i} : List UInt8 :=",1)[1].split("[",1)[1].split("]",1)[0]
    h = bytes(int(v.strip(),0) for v in vals.split(","))
    b = h[:-4]
    r = b[5]>>5
    if r == 7:
        r = int.from_bytes(b[5:9],"big") & ((1<<29)-1)
        flags = int.from_bytes(b[9:9+(r+8)//8],"little")
    else:
        flags = b[5]&31
    print(len(b), int.from_bytes(h[-4:],"big"), flags&1,
          [j for j in range(1,r+1) if not (flags>>j)&1], flags>>(r+1))
t = Path("JBIG2/Segment.lean").read_text().split("def ofCode :",1)[1].split("def toCode",1)[0]
codes = list(map(int,re.findall(r"\| (\d+) =>",t)))
assert codes == [0,4,6,7,16,20,22,23,36,38,39,40,42,43,48,49,50,51,52,53,54,62]
print(len(codes),64-len(codes))
```

Observed `10 16 1 [2] 0`, `33 32 0 [2, 3, 4, 5, 6, 7, 9] 63` and
`22 42` defined and reserved codes.

## Graph and logical order

[Structure](../../JBIG2/Structure.lean) validates before payload decoding.
`validate_segs` preserves the given order. `Structure.valid` proves
backward node indices and allowed types for resolved references, and
that a present page information index names a page information node no
later than the current node. See `ref_lt`, `ref_allowed`, `refsFin`,
`pageInfo_le` and `pageInfo_type`. These proofs do not establish every
condition below. Test names refer to [Tests/Structure](../../Tests/Structure.lean)
unless otherwise indicated.

| Clause and pages | Rule | Evidence and disposition |
|---|---|---|
| 7.1, 48, D.1–2, 105–106 | Increasing segment numbers for standalone files. Sequential header then data per segment. Random-access headers through required EOF, then all data in header order. | `seqLoop`, `headerLoop`, `dataLoop`, `checkHeader` match layout, reject duplicate numbers and descending standalone order. Tests/File `runOrganisations`, Structure `runRules`. Missing random-access EOF at physical end is tolerated as described below. |
| 7.1, 48, 7.2.5, 50–51, D.3, 106 | Embedded storage may be arbitrary. Logical precedence follows segment numbers. | `parseEmbedded` keeps physical order, globals then main. Both public pipelines pass `pf.orderEmbedded` to validation. `resolveRefs` checks smaller numbers and earlier nodes in that order. `runRules` exercises the validator directly on its supplied order. See the regression below. |
| 7.3.1, 53–54 | Type 0 → dictionaries and ≤ 4 tables. Text 4/6/7 → dictionaries and ≤ 8 tables. Halftone 20/22/23 → exactly one 16. Generic 36/38/39 → none for bilevel. Text and generic permit palettes if colour enabled. | `mayRefer`, `refCountOk`, `resolveRefs` match bilevel edges. All palette references report unsupported, including from extensions. `runRules` tests colour, wrong targets and counts. Exact user table requirements belong to the [selector audit](huff.md). |
| 7.3.1, 53–54, 8.2 steps 5d–6, 83–84 | Intermediate refinement 40 → exactly one intermediate 4/20/36/40. Immediate refinement 42/43 → zero or one such target. Only one non-extension consumer per intermediate. | Matches `isIntermediateRegion`, `checkInter`, `step` bypass for extensions. `runRules` tests reuse. The step 6 recommendation to consume every auxiliary buffer is not enforced as an extra minimum reference count. |
| 7.3.1, 53–54, 7.4.14–15, 80–81 | No references from 16 or 48–54. Extension 62 may refer to any types subject to its own restrictions. | Matches `mayRefer` with colour exclusion. [Tests/Control.extensionChecks](../../Tests/Control.lean) exercises optional and necessary extensions. Unknown necessary extensions fail. |
| 7.2.6, 51, 7.3.2, 54 | Regions, page information, end of stripe and end of page require nonzero page. EOF must be global. Others may be either. Targets must be global or on the same page. | `needsPage`, `checkRefPages`, `assocCompatible` match. `resolveAssoc` treats EOF as global. **Default tolerance** `eofPage` below. |
| 7.4.8, 77, 7.4.9, 79, D.4.3, 107 | Page information first on each page. Exactly one end of page last. Declared page count must match. | `checkPage`, `Aux.update`, `checkEnded`, `validateV` reject duplicate page info, regions or page trailers before info, anything after end and missing standalone ends for registered pages. Compare page count against info nodes. Early page-local resources are tolerated as described below. |
| 7.4.11–12, 80 | EOF last when present. If profiles exist the first segment must be global profiles. Later profiles are page-local, at most one per page, listing at least the global set. | EOF stops parsing. `checkHeader` and `validateV` reject further segments or trailing bytes. `parseProfiles` checks list extent only. No profile ordering or subset validation. See the [profile policy](profile.md#reader-policy-and-evidence). |

A missing EOF is valid for sequential organization under 7.4.11. For
random access `headerLoop` also succeeds on physical end, and `validateV`
never requires `sawEof`. A random-access file header declaring zero pages
followed by no segments reaches that branch. Ordinary missing-EOF files
with data often fail earlier when data are misread as headers.

`needsPageInfo` does not cover page-local dictionaries, tables, profiles
or extensions. The “page dict before page info” test accepts such a
dictionary. A page-local resource for an otherwise absent page can
escape even `checkEnded`, which visits only information nodes. Neither
page numbering starting at 1 nor early page-associated resources are
checked. Preserve the distinction between **global** resources, which
may precede any page, and these page-local cases.

### Embedded order counterexample

Section 7.1 p. 48 defines precedence by number for all organizations.
D.3 p. 106 permits arbitrary storage. Under [PDF 32000-1](../standard.md#11-verified-downloads)
7.4.7 p. 32 the image stream carries its page and globals go separately.
The file header, end of page and EOF shall be absent. The decoder tolerates
the latter two and permits page-zero segments in main. Those tolerances
are distinct from the following example, which needs none of them.

No globals. Store page information 0 followed by immediate generic
segments 2 then 1. All three belong to page 1. Page flags 40 hex allow
operator override (7.4.8.5 p. 78). Start with one white pixel. Both
regions code a white pixel at the origin using MMR vertical zero, padded
to 80 hex with optional EOFB omitted. Segment 1 uses XNOR, segment 2
AND. By 8.2 step 5a the logical result is white. Storage order yields
black. The Python check builds the bytes and evaluates these two operator
orders independently. [Control.walkWith](../../JBIG2/Decode.lean) paints
in the order of the validated nodes, which `validate_segs` relates to the
input to validation.

```python
from struct import pack
def segment(num,kind,payload):
    return pack(">IBBBI",num,kind,0,1,len(payload)) + payload
base = pack(">IIII",1,1,0,0)
page = segment(0,48,base+b"\x40\x00\x00")
def region(n,op):
    return segment(n,38,base+bytes([op,1,0x80]))
main = page + region(2,1) + region(1,3)
def render(regions):
    pixel = 0
    for r in regions:
        pixel = int(pixel == 0) if r[27] == 3 else pixel & 0
    return pixel
regions = [main[30:60],main[60:90]]
print(len(main), render(regions), render(sorted(regions)))
```

Observed `90 1 0` (bytes, storage pixel, logical pixel).
[Tests/EmbeddedOrder](../../Tests/EmbeddedOrder.lean) checks both permutations
and late page information against the logical white pixel through the fast
and specification decoders in strict and lenient modes. It also checks a
later-stored dictionary, interleaved release, duplicate diagnostics, original
buffer ranges and rejection of descending standalone numbers.
[EmbeddedOrder](../../JBIG2/EmbeddedOrder.lean) sorts whole descriptors,
so gaps and reference-list order survive. See the [replays](file.md#replays).

## Retention and lifetimes

| Clause and pages | Requirement | Implementation, evidence and disposition |
|---|---|---|
| 7.2.4, 49–50 | Self bit zero bars every reference. A zero on reference K permits this use but forbids **later segments** from referring to the target. Ones permit continued retention without requiring another use. | `Aux.update` adds unretained self to `dead`. `checkDead` rejects previously dead indices and marks cleared references dead. `runRules` covers both sources of death. Checks every occurrence against the incoming set before applying releases. |
| 7.2.3, 49 | Deferred non-retain promises retention by self and only attached extensions, with the final attached extension clearing its reference bit. Each attached extension refers solely to this target and any intervening segments must themselves be such extensions. | `deferredNonRetain` is stored and serialized but never checked or used to advance release. Normal retain bits still apply. The note permits avoiding expensive storage. Both presets tolerate inconsistent promises. |
| 7.1, 48, 7.2.4, 50, 7.3.2, 54 | A decoder may discard results with no possible future use. Global resources may be shared across pages. | `Control.keeps`, `State.put`, `releaseReferred` and `walkWith` use reference positions after processing even a skipped page or optional extension. `releasePage` drops only that page. [Tests/Control](../../Tests/Control.lean) `globalChecks`, `retentionChecks`, `interleavedChecks`, `extensionChecks` cover lifecycle and memory limits. |
| 7.3.1, 53, 8.1–2, 82–84 | A refinement consumes its intermediate input. Intermediate output becomes the new auxiliary buffer. An immediate result is placed and its buffer discarded. | `checkInter` exempts extensions. `Control.step` releases the input regardless of retain bit and stores a needed intermediate result under the new index. Supported optional extensions do not need decoded pixels. `runValid` tests 36 → 40 → 40 → 42. [Tests/Decode](../../Tests/Decode.lean) `storeChecks` and `refineChecks` cover stored data. |

A target with bit 7 set and self retained followed by two type 62
segments each referring solely to it should have reference bits 1 then
0. An ordinary consumer after that is dead. With no clearing extension
and an ordinary consumer instead, the bit 7 promise is violated even
though the normal dead set can still be empty. This is unrelated to
waiting until the end of a page. Dictionary bitmap-context retention
in 7.4.2.2 is a [separate mechanism](symbol.md).

### Repeated targets

Sections 7.2.4–5 and 7.3.1 impose no general distinctness rule. A clear
restricts **later segments** in numerical order. Table 34 (7.4.3.2 p. 68)
assembles the text symbol array in reference order. We count each
occurrence and concatenate the corresponding array each time.
`checkDead` searches the incoming set for the first violation. On success
it folds `releaseIndex` over the same pairs. A keep leaves the set alone,
so it cannot reverse a clear elsewhere in the header. `Control.referredInputs`
preserves order and multiplicity during decoding. `releaseReferred` applies
the clears after the segment. Previously a clear could trigger a false
`deadReference` within that segment. The updated
[resource proof](../../JBIG2Spec/Resources/GraphStep.lean) charges the
second traversal on success. `checkDead_bound` and `step_bound` preserve
the previous bounds by counting a retention-bit lookup only through its
requested index or the end of the list.

[Tests/Structure](../../Tests/Structure.lean) `repeatedWire` uses embedded
page information 0, retained dictionary 1 exporting one black pixel and
text region 2 referring to [1,1]. Its one-bit ID selects symbol **1**,
which would be unavailable after deduplication. An optional text region
3 refers to dictionary 1 again. Both public decoders check the following
outcomes. A strict failure is `malformed` at `segmentGraph` with the
start offset of header 3, a = 3 and b = 1.

| Count byte (hex) | Reference bits in order | Through region 2, both modes | With region 3, strict | With region 3, lenient |
|---|---|---|---|---|
| 40 | 0, 0 | black | failure | black |
| 42 | 1, 0 | black | failure | black |
| 44 | 0, 1 | black | failure | black |
| 46 | 1, 1 | black | black | black |

`repeatedTargets` also checks the resolved node indices [2,1,2] for
references [9,7,9], a later use of the still-live 7, and the first
already-dead target 9 after two live uses of 7. Type 42 still rejects
two references to the same intermediate with `refCount`.

### Strict and lenient policy

- Default strict graph options have `deadRefs = false` but
  `eofPage = true`. Thus a nonzero EOF association in main is normalized
  to global even in default strict decoding. Setting `eofPage = false`
  rejects it. The globals-buffer page-zero requirement is independent.
- `DecodeOptions.lenient` enables `deadRefs`, forcing storage of reusable
  results and suppressing release by reference bits. Page-end cleanup,
  refinement consumption, type, count and page compatibility checks
  remain. Higher retained memory can reach configured limits.
- Both modes share the count, padding, deferred bit, page-first, profile
  and order behavior above. [Control simulation](../../JBIG2Spec/Decode/Control.lean)
  `walkWith_sim` compares these choices across implementations. It
  cannot certify the preceding format interpretations.

## Graph policy replays

Run `lake build tests && lake exe tests` from the root. At `265eb9e`
both `[PASS] structure (0 failures)` and `[PASS] graphpolicy (0 failures)`
cover the synthetic cases even without a corpus.
[Tests/GraphPolicy](../../Tests/GraphPolicy.lean) checks 51 standalone
byte streams per preset, comparing production and specification results
to expected page numbers and pixels or exact errors. It also checks the
graph rule independently and switches off EOF normalization explicitly.

Under 6.1 we retain the following recovery choices for malformed inputs.
They allow image decoding where the graph and bounded payloads give an
unambiguous result. Success does not certify producer conformance.

| Fixture group | Evidence and decision for both presets except where noted |
|---|---|
| `retention` (14) | A retained dictionary with two attached comments (keep then clear) yields white. An ordinary dictionary consumer yields black. Deferred bit 7 is an optimization hint for the decoder. Missing self retention, missing final clear, interruption by page information and an ordinary consumer contrary to that promise are tolerated. Actual release by self, attached or ordinary extension still gives `deadReference` on later use in strict mode. Lenient recovers black in all three cases. A missing dictionary fails `refMissing` at offset 43 in both. |
| `association` (9) | A local dictionary yields black with same-page text even when the dictionary precedes page information. An orphan comment for page 2 creates no page. A sole page numbered 2 keeps its number. Accepting early metadata accommodates the 27 files below. Global page information, global-to-local or cross-page references, a comment after page end and a missing standalone page end fail the corresponding graph checks. |
| `profiles` (7) | Global ID 1 and page IDs 1 and 01000000 hex yield white. Early or duplicate page lists and omission of the global ID also decode. IDs describe claims and do not change the decoding procedure. A reference from type 52 fails `refType`. A count of FFFFFFFF hex without IDs gives truncation at offset 28. One extra byte gives malformed at offset 32. |
| `lengths` (14) | The long form supplies its own count and byte extent, so R = 0 and 1 remain readable. Ignore spare header bits in short form and in the long nine-reference example (02 01 and 02 FD hex). Reject reserved tags 5 and 6, unknown length on type 39, data exceeding the source, extra page information data and nonempty EOP or EOF. Separately, 7.1 **requires** ignoring unused final data bits. MMR vertical zero with 80 or FF hex gives the same black XNOR result. |
| `endings` (7) | Sequential with or without EOF and random access with EOF produce white. A nonzero EOF page is tolerated by default, and fails `eofPage` with the switch off. A second sequential EOF and a trailing random-access byte fail `trailingBytes`. A random-access header declaring zero pages with no segments yields an empty array despite D.2. See [file audit](file.md#file-layout-and-header). |

Two further distinctions matter for `retention`. A retained but unused
dictionary need never be consumed (7.2.4). For intermediates, 8.2 step 6
recommends empty auxiliary buffers at completion. We enforce the maximum
of one non-extension consumer and leave unconsumed pixels off the page.
The immediate black MMR pixel paints black, while the same intermediate
pixel left alone or referenced only by a comment leaves the page white.
Page cleanup releases any remaining page-local storage.

## Reproduce the corpus observations

After [corpus fetch](../corpus.md), run this independent header scan on
the three standalone groups used by `Tests/Structure.runCorpus`. It counts
files per condition, including overlapping conditions, without decoding
payloads. It assumes these fixtures have canonical long counts. The
reference bits for each segment are applied together.

```python
from pathlib import Path
from collections import Counter
def headers(d):
    assert d[:8] == bytes.fromhex("974a42320d0a1a0a")
    i = 9 if d[8]&2 else 13
    def get(n):
        nonlocal i
        assert i+n <= len(d)
        i += n
        return int.from_bytes(d[i-n:i],"big")
    while i < len(d):
        start = i
        num,f,c = get(4),get(1),get(1)
        r = c>>5
        if r == 7:
            r = (c&31)*2**24 + get(3)
            assert 4 < r < 100000
            bits = sum(get(1)<<(8*j) for j in range((r+8)//8))
        else:
            assert r <= 4
            bits = c&31
        refs = [get(1 if num<=256 else 2 if num<=65536 else 4) for _ in range(r)]
        page,size = get(4 if f&64 else 1),get(4)
        yield num,f&63,page,bits,refs,f>>7,start
        if d[8]&1:
            if size == 0xffffffff:
                assert f&63 == 38
                g = d[i+17]
                at = 0 if g&1 else 2 if g&6 else 24 if g&16 else 8
                i = d.index(b"\0\0" if g&1 else b"\xff\xac", i+18+at)+6
            else:
                i += size
            assert i <= len(d)
        if f&63 == 51:
            return
groups = ["jbig2dec","artifex-tests","serenity"]
counts = Counter()
examples = {}
for group in groups:
    for path in sorted((Path("corpus/files")/group).rglob("*")):
        if path.suffix not in [".jb2",".jbig2"]:
            continue
        dead, pages, seen = set(), set(), set()
        hs = list(headers(path.read_bytes()))
        for num,t,p,b,refs,dnr,off in hs:
            def hit(k):
                seen.add(k)
                examples.setdefault(k,(path.name,off,num,t,p,b,refs[:6]))
            if t == 51 and p: hit("EOF page")
            if t != 51 and p and p not in pages:
                if t != 48: hit("before page info")
                if not pages and p != 1: hit("first page")
                pages.add(p)
            if b >> (1+len(refs)): hit("unused bits")
            if dnr: hit("deferred")
            if len(refs)!=len(set(refs)): hit("duplicate")
            if dead.intersection(refs): hit("dead")
            dead.update(x for j,x in enumerate([num]+refs) if not (b>>j)&1)
        counts.update(seen)
        counts["files"] += 1
        counts["headers"] += len(hs)
print(counts)
print(examples)
```

Observed 1,327 headers across 186 files. Of those files, 27 have
nonzero EOF association and 27 begin a page before its information.
In `042_1.jb2` these are header offsets 57 (EOF) and 13 (page 1
extension). Fifteen files refer to a released result, matching the
number of striped fixtures in `knownDeviations`. In
`200-10-0-stripe.jb2` segment 5 at offset 69 refers to released
pattern dictionary 2. No set spare bits, deferred flags, duplicate
references or non-1 first pages appeared in this sample. The synthetic
tests above exercise these cases. This scan does not cover embedded
PDFs, malformed-input suites or all profile and colour restrictions.
