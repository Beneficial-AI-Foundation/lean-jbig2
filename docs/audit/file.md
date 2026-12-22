# File organizations and PDF embedding

**Embedded ordering fixed and verified.** Both public decoders now
apply one segment-number order across the globals and image buffers before
graph validation. The shuffled painting, late dictionary and interleaved
release cases pass in both modes. The [D.4.2 review](#extended-templates)
also corrected a refusal of valid bilevel files with bit 3 set. Actual
colour features remain outside the supported scope.

The original review covered revision `867d1fc2815db4144bca254d060df0084456815a`.
The ordering fix is `a1151e5`. I repeated the replays and inventory and ran
the [PDF differential](#pdf-corpus-results) at `3dde116` on 2026-12-16.
I checked [the verified documents](../standard.md#11-verified-downloads)
using `.lake/references/t88.txt`, the PDF diagrams for Figures D.1 and D.2
and the text and layout of PDF 32000-1:2008. The SHA-256 digests matched
the recorded values. Page numbers below are printed numbers.
For T.88 (08/2018) add 12 and for the Adobe document add 8 to get
one-based PDF pages. Annex D is normative. The filename extensions and
marker suggestions are advisory. PDF imposes additional restrictions.

## File layout and header

The parser is in [File.lean](../../JBIG2/File.lean), the graph checks in
[Structure.lean](../../JBIG2/Structure.lean) and the drawing order in
[Decode.lean](../../JBIG2/Decode.lean). The
[ordering helper](../../JBIG2/EmbeddedOrder.lean) preserves the physical
segment descriptors.

| Clause and page | Requirement and implementation | Evidence and disposition |
|---|---|---|
| 7.1 p. 48, D.1 p. 105, Fig D.1 | Sequential files alternate byte-aligned segment headers and their data. Segment numbers increase, gaps allowed. | Matches `parseFile`, `readOrganised`, `seqLoop`, `readSegment`, `checkHeader`. [Tests/File.runOrganisations](../../Tests/File.lean) and [Tests/Structure.runRules](../../Tests/Structure.lean). EOF is optional here under 7.4.11 p. 80. |
| 7.1 p. 48, D.2 pp. 105–106, Fig D.2 | Random-access files place all headers through EOF first, then data in matching order. Same increasing numbers. | `headerLoop` and `dataLoop` preserve offsets and order. Physical end without mandatory EOF is tolerated as described below. Both organizations reject trailing bytes after the complete stream. |
| 7.2.7 p. 51, 7.4.6.4 p. 75 | `dataLengthAt` uses the declared extent or scans an unknown-length type 38, skipping AT pairs first. It counts the delimiter and four-byte row count. | `readData_spec`, `parseFile_fits`, `parseFile_count`, `dataReader_ok`, `runUnknownLength` and `runMmrDelimiter`. The MMR reader now excludes the separate delimiter and requires EOFB. See [MMR audit](mmr.md) and [page audit](page.md). |
| D.3 p. 106, 7.1 p. 48 | Each embedded segment is contiguous header then data. Carrier order and intervening carrier bytes do not define precedence. | `parseEmbedded` consumes extracted segment bytes without a standalone header. The caller removes carrier data. `parseEmbedded_spec` bounds both sources and their combined segment count. `orderEmbedded_spec` preserves both bounds after sorting. |
| D.4.1–3 pp. 106–107, 5.4.2–4 p. 12 | `parseFileHeader` checks `97 4A 42 32 0D 0A 1A 0A`. Flag bit 0 selects random (0) or sequential (1). Bit 1 omits the big-endian page count when set. Header length 13 or 9 bytes. | Matches `FileHeader.flags`, `encodedSize`, `parseFileHeader_spec` and [parseFileHeader_serialise](../../JBIG2Spec/SegmentRoundTrip.lean). `readPageCount` checks limits. `validateV` counts page-information nodes. An [orphan comment](syntax.md#graph-policy-replays) contributes no page. |
| D.4.2 pp. 106–107 | Bit 2 declares availability of 12-AT generic regions. Bit 3 must be set for coloured regions. Bits 4–7 must be zero. | `runHeader` parses and reserializes all 16 defined combinations. Reserved bits give malformed at byte 8 even with bit 3 set. Store both declarations and dispatch according to local fields. See below. |

**EOF policy.** D.2 requires an EOF header to separate the headers from
the data. Reaching physical end while expecting another header leaves
zero bytes for *all* payloads. Both presets retain that parser exit under
6.1. No search for a guessed data start is made. A page information
segment needs 19 bytes, so this exit cannot recover a valid nonempty
page. The 13-byte header-only replay below succeeds with zero pages.
This differs from D.1, where each segment carries its data immediately
and a final EOF is optional. In D.2 the decoder reads the data
for all listed headers after the EOF header. Only excess bytes count as
trailing.

At `265eb9e`, [Tests/GraphPolicy](../../Tests/GraphPolicy.lean) `endings`
checks these cases in both file decoders and both modes. For a one-pixel
white page, appending an extra sequential EOF leaves 11 trailing bytes.
Appending one byte after the random-access data leaves one. Both fail
`trailingBytes` with those counts at `segmentGraph`. The
[graph policy replays](syntax.md#graph-policy-replays) cover EOF page
normalization, payload lengths, page numbering and profile metadata.
The separate PDF producer rules are [below](#embedded-order-and-pdf-contract).

### Extended templates

D.4.2 is a one-way condition. Active 12-AT coding in any generic segment
requires file bit 2. Setting it without using that template is allowed.
For types 36, 38 and 39 the active case is MMR = 0, GBTEMPLATE = 0,
EXTTEMPLATE = 1 in the generic flags **17 bytes from the data start**.
[GenericFlags.atCount and parseGenericRegionHeader](../../JBIG2/SegmentData.lean)
take twelve pairs there, and `unknownAtBytes` skips 24 bytes on this path.
See 6.2.2 Table 2 pp. 14–15, 7.4.6.2–3 pp. 73–74, the
[bitmap audit](bitmap.md) on unused bits and the
[Annex K audit](../annex-k-audit.md#independent-structural-defects)
on the conflicting printed byte count. A raw bit 4 test alone would
incorrectly conflate active templates with unused flags.

**Reader policy.** The region fields determine the template and the
extent of the AT coordinates. An otherwise decodable 12-AT region with a
missing bit 2 is a producer violation. Under 6.1 p. 13 both presets accept
it using the same local layout. This avoids a file-wide payload scan,
including skipped pages, and retains the first error in decoding order.
The same local logic handles D.3, which has no declaration. These choices
do not relax local template, coordinate or size checks.

**Colour declaration.** The second implication on p. 106 likewise requires
bit 3 when a region is coloured. It imposes no requirement to include
a coloured region when the bit is set. At `a5fab70`, even the white
bilevel page with file flags 09 below failed as unsupported at offset 8.
The parser now keeps `FileHeader.colour` alongside `extTemplates`.
Named records default the new field to false. Positional constructors
take a fourth argument after `pageCount`. `FileHeader.flags` emits it,
and `parseFileHeader_rd` and `parseFileHeader_serialise` cover both
values with unchanged page-count and limit premises.

The file flag has no pixel effect. Page bit 7, by contrast, makes the
background transparent (7.4.8.5 p. 78). A bilevel decoder cannot represent
that page even when there is no coloured region. The [colour checks](profile.md#colour-boundary)
apply independently when those segments are processed. A selected-page
decode need not inspect skipped payloads.

**Evidence.** Run `lake build tests && lake exe tests`. In the file suite
`runDeclarations` checks both decoders and both presets for each combination
of bits 2 and 3, using 1 × 1 pages with known counts.

| Fixture | Expected result |
|---|---|
| Neither feature used | White, including flags 09 and 0D hex. |
| Active 12-AT generic type 36, 38 or 39, sequential and random access | Intermediate stays off the page. Immediate types draw black. Missing bit 2 exercises recovery. Embedded type 39 draws black without any file header. |
| Transparent page, flags 80 hex | Unsupported at page byte 40. |
| Isolated colour guards on an inconsistent bilevel page | Region flags 0C hex (colour with REPLACE) give unsupported at segment byte 70, detail 12/4. A palette gives unsupported at its header byte 43, detail 54/1. These probes stop before the rest of the payload. |
| Published TT7 and a copy changing only byte 8 from 01 to 05 hex | Both fail earlier on the [negative export run](../annex-k-audit.md), malformed at symbolDict byte 91, detail 0/9. The synthetic cases above reach the actual template path. |
| Published TT8 and a copy changing only byte 8 from 01 to 09 hex | Both fail on page flags 81 hex at byte 40, unsupported with detail 129/0. See the [TT8 inventory](profile.md#colour-boundary). |

The [inventory](#fixture-inventory) confirms both original file bytes.
The modified copies are constructed in memory. These changes correct
only the declaration and leave other stream defects intact.

[Builder.file](../../JBIG2Encode/File.lean) accepts the declaration from
its caller. [Tests/Generated](../../Tests/Generated.lean) accumulates it
for immediate and intermediate generic regions. The public
[encodeGeneric and encodeSymbols](../../JBIG2Encode/Encode.lean) use no
12-AT generic template and keep local resources page-associated. Their
embedded output omits the header and both page/file end segments, and
preserves the input page number. The four [C12 proofs](../../JBIG2Spec/RoundTrip.lean)
concern those successful encodings.

## Embedded order and PDF contract

| Clause and printed page | Requirement and implementation | Evidence and disposition |
|---|---|---|
| T.88 7.1 p. 48, 7.2.4–5 pp. 49–51, 7.3.2 p. 54, 8.2 pp. 83–85, D.3 p. 106 | Numerical precedence governs references, release and page composition. Physical storage may be shuffled. | `parseEmbedded` reads globals then main. Both [production](../../JBIG2/Decode.lean) and [specification](../../JBIG2Spec/Decode/Pipeline.lean) pass `pf.orderEmbedded` to validation. `resolveRefs`, `checkDead`, `checkPage` and the page walk therefore use numerical precedence. [C11](../../JBIG2Spec/C11.lean) covers both errors and pages. |
| PDF 7.4.7 pp. 31–34, Table 12 | JBIG2Decode is for monochrome image XObjects, never inline images. Use D.3 without carrier markers, standalone header, EOP or EOF. | [API example](../api.md) takes bytes after preceding filters. Host parsing, XObject checks and removal of carrier data belong to the consumer. No magic header detection or conversion. Both modes tolerate EOP and EOF, contrary to the PDF producer restriction. [Tests/Api.embeddedChecks](../../Tests/Api.lean) includes these and a rejected standalone header. |
| PDF 7.4.7 p. 32, Examples 1–2 pp. 33–34 | All page-zero segments go in a separate globals stream even for a single consumer. Multiple images may share it. The image holds the represented page. Association 1 is recommended. | `decodeEmbeddedWith` takes optional globals. `checkHeader` rejects page-associated globals, but accepts globals in main. A sole page numbered 2 works. `embeddedPage` rejects no page or multiple pages by default. Lenient selects the page with the lowest page information segment number. Explicit selection requires that page. See replay and [PDF corpus decisions](../deviations-from-spec.md#2-embedded-pdf-streams-task-74-2026-12-16). |
| PDF 8.9.3–4 pp. 204–205, 8.9.5.1 Table 89 pp. 206–207 | One bit per sample, MSB first, top row first, byte-aligned rows, ignore padding. Dimensions come from the image dictionary. | [Page.rows, stride and checkDims](../../JBIG2/Image.lean) zero padding and use the actual bitmap size. `checkDims_ok_iff` covers the separate consumer check. Width and height mismatch diagnostics use `b = 4` and `5`. Apply limits before decoding. [Tests/Pdf.classify](../../Tests/Pdf.lean) compares dimensions. |
| PDF 8.6.4.2 p. 143, 8.9.5.2 pp. 209–211, Table 90, 8.9.6.2 pp. 213–214 | DeviceGray 0 is black. Default Decode is [0 1]. Stencil 0 paints by default and [1 0] reverses it. | `Page.toPdfSamples` inverts visible JBIG2 bits for the default, preserves them for [1 0], and clears padding. Zero bits in its result paint a stencil. `layoutChecks` and the one-pixel replay cover packing. Filter inversion follows reader practice. Section 7.4.7 does not explicitly specify polarity. The helper covers these two Decode arrays, without performing PDF rendering. |

[PDF embedding](../standard.md#6-pdf-embedding-iso-32000-747-the-jbig2decode-filter)
and the [consumer API](../api.md) distinguish the required stream layout
from decoder tolerances. ISO 32000-2 was not reviewed.

## Replays

Run the following in the built checkout with
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --stdin`.
For `runs62` the outer pair is strict then lenient. Each inner pair is
production then specification, summarized as width, height and black pixel
count or the error. `file62` gives visible rows from both file decoders.

```lean
import JBIG2.Image
import JBIG2Spec.Decode
import JBIG2Encode.File
open JBIG2
def summary62 (r : Except Error Spec.Page) := match r with
  | .error e => reprStr e
  | .ok p =>
    let b := p.bitmap
    reprStr (b.width, b.height, (b.rows.flatten.filter id).length)
def emb62 (g b : List UInt8) (o : DecodeOptions) :=
  let globals := if g.isEmpty then none else some (pack g)
  [summary62 ((decodeEmbedded Limits.default globals (pack b) o).map Page.toSpec),
   summary62 (Spec.decodeEmbedded Limits.default globals (pack b) o)]
def runs62 (g b : List UInt8) := [emb62 g b {}, emb62 g b .lenient]
def seg62 (i t a : Nat) (d : List UInt8) :=
  be32 i ++ [t.toUInt8, 0, a.toUInt8] ++ be32 d.length ++ d
def base62 := be32 1 ++ be32 1 ++ be32 0 ++ be32 0
def page62 := seg62 0 48 1 (base62 ++ [64, 0, 0])
def op62 (i op : Nat) := seg62 i 38 1 (base62 ++ [op.toUInt8, 1, 128])
#eval [runs62 [] (page62 ++ op62 1 3 ++ op62 2 1),
       runs62 [] (page62 ++ op62 2 1 ++ op62 1 3)]
def file62 (d : List UInt8) (o : DecodeOptions) :=
  let a := ((decodeFile Limits.default (pack d) o).map (Array.map Page.toSpec))
  [a, Spec.decodeFile Limits.default (pack d) o].map fun r => match r with
    | .error e => reprStr e
    | .ok ps => reprStr (ps.toList.map fun p : Spec.Page => p.bitmap.rows)
def ext62 :=
  let hd : GenericRegionHeader :=
    ⟨⟨1, 1, 0, 0, .or⟩, ⟨false, 0, false, true⟩, Spec.Generic.Template.nominalAT .ext⟩
  seg62 1 39 1 (Encode.File.genericData hd (.new 1 1 true))
def end62 := seg62 2 49 1 [] ++ seg62 3 51 0 []
#eval ([1, 5] : List UInt8).map fun f =>
  let d := fileId ++ [f] ++ be32 1 ++ page62 ++ ext62 ++ end62
  [file62 d {}, file62 d .lenient]
#eval runs62 [] (page62 ++ ext62)
#eval file62 (fileId ++ [0] ++ be32 0) {}
#eval ([1, 5, 9, 17] : List UInt8).map fun f =>
  file62 (fileId ++ [f] ++ be32 1 ++ page62 ++ end62) {}
#eval runs62 [] (page62 ++ end62)
#eval runs62 page62 []
#eval match decodeEmbedded Limits.default none (pack (page62 ++ ext62)) with
  | .error _ => none
  | .ok p => some (p.rows.data, (p.toPdfSamples).data, (p.toPdfSamples true).data)
```

* The [90-byte example](syntax.md#embedded-order-counterexample) returns
  `(1, 1, 0)` for both storage orders, in both modes and both decoders.
  XNOR with white then AND with white yields white. Before the fix the
  swapped stream gave black, `(1, 1, 1)`.
* With an active extended template, flags 01 and 05 hex both produce one
  black pixel in both presets. Embedded without the file header also works.
  The random-access zero-page header with no EOF returns an empty array.
* With no region, flags 01, 05 and 09 hex produce a white pixel.
  Flags 11 hex yield malformed at offset 8.
  Embedded EOP and EOF are accepted. Page information in globals fails
  at segmentGraph offset 0. Black gives bytes 80, 00 and 80 hex for
  `rows`, default PDF and inverted Decode respectively.

### PDF example and a cross-stream release

Recover the two Lean list definitions from Example 1 locally using
`python3 -I`. This extracts the hex payloads only. It does not interpret the
typeset example as a literal PDF with object offsets or stream lengths.

```python
import re, subprocess
text = subprocess.check_output(["pdftotext","-layout","-f","41","-l","41",
    ".lake/references/PDF32000_2008.pdf","-"]).decode()
main, glob = [bytes.fromhex(''.join(s.split())) for s in re.findall(r"\bstream\s+([\s\da-fA-F]+)>", text)]
print("def m62 : List UInt8 := " + str(list(main)))
print("def g62 : List UInt8 := " + str(list(glob)))
```

Append the two printed definitions to the preceding Lean block, then append
the following and run it together.

```lean
#eval (m62.length, g62.length)
#eval runs62 g62 m62
#eval runs62 g62 (m62.drop 30 ++ m62.take 30)
#eval runs62 [] (g62 ++ m62)
#eval runs62 [] m62
def note62 :=
  be32 3 ++ [62, 0x20, 0, 0] ++ be32 9 ++ be32 0x20000000 ++ [65, 0, 66, 0, 0]
def retained62 := m62.set 35 0x22
#eval runs62 (g62 ++ note62) retained62
#eval runs62 (note62 ++ g62) retained62
#eval runs62 [] (g62 ++ retained62 ++ note62)
#eval match decodeFile Limits.default
    (pack (fileId ++ [1] ++ be32 1 ++ g62 ++ retained62 ++ note62 ++ seg62 4 49 1 [])) with
  | .ok a => a.toList.map (fun p : Page => summary62 (.ok p.toSpec))
  | .error e => [reprStr e]
```

The main stream has 72 bytes and globals 61. Both modes and both decoders
return `(52, 66, 234)` for the published split, for the swapped page information
and text segments, and for the out-of-contract concatenation of globals and
main. Omitting globals fails at main offset 30 with `malformed` at
`segmentGraph`, `a = 2, b = 0`.

The modified text header retains dictionary 0. Global comment 3 refers to
that dictionary and clears its retention bit (7.4.15.1 p. 81). The logical
sequence is dictionary 0, page information 1, text 2, comment 3. With globals
`[0,3]` and main `[1,2]` each buffer is already sorted. Processing all globals
first formerly released the dictionary too early, so strict decoding failed
at main offset 30. With globals `[3,0]` both modes formerly failed at globals
offset 0. Now both splits and the logical concatenation give `(52, 66, 234)`
through both APIs and presets. The standalone sequential control agrees.

[Tests/EmbeddedOrder](../../Tests/EmbeddedOrder.lean) uses a generated black
symbol to test this release pattern without requiring the PDF. It also
checks a genuine release before text, physical source ranges and duplicate
numbers. A duplicate after the shuffled 90-byte example fails at offset 90
with `malformed` at `segmentGraph`, `a = 1, b = 1`. Stable ordering preserves
the second occurrence's location.

## Fixture inventory

This read-only `python3 -I` check counts images, not unique globals streams.
It scans extents and fields only. The unknown-length branch is specific to
the observed ordinary arithmetic template 0 fixture. The separate differential
below runs the decoders.

```python
from pathlib import Path
from collections import Counter
import json
root=Path("corpus/files/pdf_jbig2/extracted")
def segments(d):
    i=0
    while i<len(d):
        assert i+11<=len(d)
        n=int.from_bytes(d[i:i+4],"big")
        t=d[i+4]
        c=d[i+5]>>5
        j=i+6
        if c==7:
            c=int.from_bytes(d[i+5:i+9],"big") & 0x1fffffff
            j=i+9+(c+8)//8
        else: assert c<=4
        j+=c*(1 if n<=256 else 2 if n<=65536 else 4)
        k=j+(4 if t&64 else 1)
        assert k+4<=len(d)
        a=int.from_bytes(d[j:k],"big")
        l=int.from_bytes(d[k:k+4],"big")
        if l==0xffffffff:
            assert t&63==38 and d[k+21]==0
            l=d.index(b"\xff\xac",k+30)+6-(k+4)
        assert k+4+l<=len(d)
        yield n,t&63,a,d[k+4:k+4+l]
        i=k+4+l
count=Counter()
for p in sorted(root.rglob("*.jb2e")):
    g=(json.loads(p.with_suffix(".json").read_text()).get("globals") or {}).get("file")
    count["images"]+=1
    count["withGlobals"]+=bool(g)
    d=p.read_bytes()
    if d.startswith(bytes.fromhex("97 4A 42 32 0D 0A 1A 0A")):
        print("standalone",p); continue
    try:
        G=[s[:3] for s in segments(p.with_name(g).read_bytes())] if g else []
        M=[s[:3] for s in segments(d)]
    except AssertionError:
        print("unscanned",p); continue
    count["scanned"]+=1
    count["globalPage"]+=any(a!=0 for _,_,a in G)
    count["globalInMain"]+=any(a==0 and t!=51 for _,t,a in M)
    count["otherPage"]+=any(a>1 for _,_,a in M)
    count["EOP"]+=any(t==49 for _,t,_ in G+M)
    count["EOF"]+=any(t==51 for _,t,_ in G+M)
    ns=[n for n,_,_ in G+M]
    if ns!=sorted(set(ns)): print("order",p,G,M)
print(count)
base=Path("corpus/files")
headers = Counter()
for path in base.rglob("*"):
    if path.suffix in (".jb2", ".jbig2"):
        with path.open("rb") as stream:
            head=stream.read(9)
        if len(head)==9 and head[:8]==bytes.fromhex("974a42320d0a1a0a"):
            headers[head[8]]+=1
print(headers)
files = list((base/"t88-annex-k").glob("*.jb2"))
files += list((base/"hayro-jbig2/hayro-jbig2/tests/streams").glob("generic_template0_ext*.jbig2"))
for p in sorted(files):
    d=p.read_bytes()
    assert d[:8]==bytes.fromhex("97 4A 42 32 0D 0A 1A 0A") and d[8]&3==1
    print(p.stem,hex(d[8]),[(n,hex(b[17])) for n,t,_,b in segments(d[13:]) if t in (36,38,39)])
```

Of 160 images, 11 supplied globals. Excluding `jbig2_file_header` (standalone
signature) and `bug_867501` (incomplete extent), 158 scanned. Five had EOP
and one EOF. Every page-associated segment used page 1. Every segment in a
globals buffer used page 0. No main stream contained a page-zero segment
other than EOF. Exactly two globals-plus-main sequences changed order under
sorting.

| Image | Globals numbers | Main numbers |
|---|---|---|
| pdf.js `bitmap-p32-eof/obj6.jb2e` | 2 | 0, 1, 3, 4 |
| Serenity `jbig2-globals/obj6.jb2e` | 1 | 0, 2, 3 |

Among .jb2 and .jbig2 files with the standalone signature, 68 had file
flags 00 hex, 315 had 01, two had 03 and three had 05. None carried bit 3.
The [synthetic declarations](#extended-templates) cover the valid bilevel case with bit 3 set.

All ten Annex K files use file flags 01 hex. TT7 alone has an active
extended generic segment (number 3, generic flags 10 hex at byte 161).
The three hayro `generic_template0_ext*` files all set file flags 05 hex
and generic flags 10, 10 and 18 hex at byte 71. The published TT7 anomaly
therefore has a contrasting set of correctly declared files.

## PDF corpus results

The [final replay](../deviations-from-spec.md#6-reproduction-and-results)
at `6667854` reproduced the counts below with 37 passing suites. In the
earlier run at `3dde116` I ran `JBIG2_CORPUS=1 lake exe tests` with [Tests/Pdf](../../Tests/Pdf.lean),
jbig2dec 0.20 and Poppler pdfimages 25.03.0. The suite pairs globals by
the JSON sidecar, checks the dimensions and retries leniently only on strict
failure. The [recorded deviations](../deviations-from-spec.md#2-embedded-pdf-streams-task-74-2026-12-16)
describe the known cases. All 32 suites passed, including `embedded-order`.

| PDF differential class | Images |
|---|---:|
| Identical to jbig2dec and Poppler | 115 |
| Identical to jbig2dec only | 12 |
| Recorded deviations meeting their expectations | 31 |
| Lenient only | 2 |
| Unchecked or unexplained | 0 |
| Total | 160 |

[Tests/Api](../../Tests/Api.lean) counted 154 strict successes, two lenient
recoveries and four refusals. Of 156 decoded pages, 155 matched the sidecar
dimensions. The exception was `bug_674771` (3562 × 851 instead of 400 × 400).
The comparison with jbig2dec agreed directly on 134 images, including mutual
failures. The other 26 matched jbig2dec on equivalent streams. Independently
of the classes above, Poppler matched our raster on 135 images, differed on
23 (including cases where only Poppler returned a page) and failed on two.

Both reordered images above produced **399 × 400** pixels and 20,000 bytes
of `Page.rows` under strict and lenient decoding. Each raster matched the pixels in
`jbig2dec -e -t pbm` byte for byte. The SHA-1 of each packed raster was
`93611aabe6558d1041cc78656b740f1d1c3b62ed`. Both reference tools returned
that hash. For the Serenity image, jbig2dec warned about a possible terminating
marker and Poppler reported segment handlers reading too many bytes.
Both still returned the matching page. To reproduce the reference checks, run

```sh
for dir in pdf.js/test/pdfs/bitmap-p32-eof serenity/Tests/LibPDF/jbig2-globals
do
  path=corpus/files/pdf_jbig2/extracted/$dir
  python3 -I scripts/decode-ref.py --oracle jbig2dec --oracle poppler --hash \
    -e "$path/obj6.jb2e" --globals "$path/obj3.globals"
done
```
