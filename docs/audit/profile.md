# Profiles, extensions, colour and informative material

**The decoder reads profile lists but does not validate profile claims.**
Both modes apply the same profile, extension and colour rules. Necessary
unknown extensions and colour content are outside the supported subset.
A file flag alone also causes rejection, even where page pixels could be
bilevel. The Annex K inventory below identifies two misleading samples.

Reviewed 2026-12-16 at `867d1fc2815db4144bca254d060df0084456815a`.
The source is the [verified ITU-T T.88 (08/2018) PDF](../standard.md#11-verified-downloads),
SHA-256 `dff16153d2b959d78e0018bfc0a054bd4ba136b0a156021b03e4743bfa6af2d6`.
Pages are printed numbers. Add 12 for one-based PDF pages. I checked the
layout text and rendered PDF pages 93–94, 138 and 173–174 for Figures
58–59 and Tables F.7–8 and K.1. Reproduce the text with
`pdftotext -layout docs/ITU-T_T_88__08_2018.pdf -`. I ran the independent
inventory below. Lean evidence is from source review, without a build or
test run. Section 6.1 p. 13 leaves behavior on invalid input unspecified.

## Profiles

Annex F pp. 124–126 is normative. It recommends implementing one of
F.1–F.7, yet also prints F.8. Without an explicit declaration the assumed
profile is 1. The preamble describes 1 as covering everything, but the note
under F.8 limits the 16-pixel templates in 1 and 2 to four adaptive pixels.
Keep the extended template available for bilevel decoding. Neither default
selection nor an ID certifies a stream or implies full decoder support.

| Table and ID (decimal) | Generic coding | Refinement | Halftone | Numerical coding | Extra restrictions |
| --- | --- | --- | --- | --- | --- |
| F.1, 1 | Any | Any | Any | Any | See F.8 note |
| F.2, 2 | Arithmetic | Any | Any | Arithmetic | See F.8 note |
| F.3, 3 | Arithmetic 10/13 pixels | 10 pixels | No skip mask | Arithmetic | Subset of 2 |
| F.4, 4 | MMR | 10 pixels | No skip mask | Huffman | |
| F.5, 5 | MMR | None | No skip mask | Huffman | Subset of 4 |
| F.6, 6 | As 3 | As 3 | As 3 | As 3 | Low-memory rules below |
| F.7, 7 | As 5 | None | As 5 | As 5 | Same low-memory rules |
| F.8, 8 | Arithmetic 16 pixels | None | No skip mask | Arithmetic | Generic only, GBTEMPLATE 0, EXTTEMPLATE 1, AT y from −31 through 0, at least two stripes per page |

For 6 and 7 every page needs at least two stripes. A stripe with text
cannot also contain halftone or generic regions. All regions must be
immediate. With SDREFAGG set, every REFAGGNINST must be one. This last
condition does not grant refinement capability to 7. The reserved ID
space is 0…00FFFFFF hex, including 100…FFF for ITU-T fax. Private IDs
can start at 01000000. T.89 transport lies outside [project scope](../../Plan.md).

| Clause | Implementation and evidence | Disposition |
| --- | --- | --- |
| 7.3.1–2 pp. 53–54, 7.4.12 p. 80 | Type 52 refers to nothing. [Structure](../../JBIG2/Structure.lean) `mayRefer` enforces this. [PageInfo](../../JBIG2/PageInfo.lean) `parseProfiles` reads a big-endian u32 count and exactly that many u32 IDs. `parseProfiles_spec` establishes extent and ID bounds. [Tests/Region](../../Tests/Region.lean) checks zero, IDs 1 and 42, short, excess and huge-count cases. | Layout matches. The count is checked against remaining bytes before building the list. `readU32s` is non-tail-recursive and there is no separate count limit. Review stack use for a large **fully supplied** list. The short-input test cannot answer that question. |
| 7.4.12 p. 80, Annex F | If present the first segment must be global profiles. Each later list must be page-local, unique per page and include every global ID. The stream and each page must satisfy all applicable claims. [Decode](../../JBIG2/Decode.lean) and [Spec.Control](../../JBIG2Spec/Decode/Control.lean) `step` discard the parsed list. | **Validation gap.** Neither mode checks placement, multiplicity, containment or profile restrictions. Unknown IDs stay opaque. See [syntax audit](syntax.md). A page success makes no claim about profile conformance. |

[Tests/Control](../../Tests/Control.lean) `extensionChecks` demonstrates
tolerance. Its global list [1,3] follows dictionary 0, whose Huffman coding
already violates profile 3. Its page-local empty list appears without an
initial global list. Keep those cases as malformed-input tests. Add a
positive case with a leading global [1] and one page-local [1] before
tightening validation.

## Extensions

* **7.2.3–4 pp. 49–50, 7.3.1–2 pp. 53–54.** Type 62 may refer to
  any segment type subject to the extension and general reference rules.
  `mayRefer` allows this, except that palette references are rejected
  separately. `checkInter` excludes extensions from the single-consumer
  count. `walkWith` applies `releaseReferred` even for skipped page
  nodes. `Tests.Structure` and `extensionChecks` cover intermediate
  sharing and release. Segment header bit 7 means deferred non-retain.
  The [syntax audit](syntax.md) details the unchecked extension sequence
  promise. This settles the 2018 meaning without dating its introduction.
* **7.4.14 p. 80.** `parseExtension` reads a u32 type and consumes the
  remaining body. Bit 29 reserves the type for standardization. Bit 30
  marks dependence on the exact encoding of referred segments, relevant
  to editing. Bit 31 makes support necessary for correct output and
  requires bit 29 too. `Extension.dependent`, `necessary` and `known`
  classify the word. Optional unknowns are skipped. Necessary unknowns
  fail with `unsupported` at the type word with the raw value, even if
  bit 29 is missing. This is a diagnostic choice for invalid data.
  `parseExtension_spec` checks extent. `Tests.Region` covers 7FFFFFFF,
  A0000001, 80000000 and truncation. The control test's 80001234 is
  itself invalid. Use A0001234 for a separate well-formed header test.
* **7.4.15–15.2 pp. 80–81.** Comments apply to referred segments, else
  the associated page, else the stream. Type 20000000 hex uses ISO
  8859-1 bytes, 20000002 uses UCS-2 units. Each name and value ends
  with a zero unit and the list has an extra zero unit. The two
  constants in `PageInfo` agree. `Tests.Region` includes terminated
  pairs. Both modes skip bodies without validating or exposing metadata.
  `Tests.Control.comment` supplies only `41 00 42 00` after the type,
  missing the final 00. Retain this as a tolerance case and add a
  terminated comment to positive controls.

`step_sim` and `walk_sim` cover control agreement. Both paths use the
same metadata parsers. Page selection may skip an unselected page's
payload entirely. A selected-page success cannot validate every extension.

## Colour boundary

| Requirement | Checked path and disposition |
| --- | --- |
| D.4.2 p. 106, file flags | Coloured regions require bit 3. The converse is unstated. [File](../../JBIG2/File.lean) `parseFileHeader` rejects the flag alone at byte 8 after checking reserved bits. [Tests/File](../../Tests/File.lean) expects `unsupported` for 09. **Scope decision needed** for an otherwise bilevel file with 09 and no coloured pages. The current refusal is broader than rejecting actual colour. |
| 7.4.8.5 p. 78, page bit 7 | Zero excludes coloured segments. One makes the background transparent irrespective of bit 2, even without coloured regions. `decodePageFlags` and `Tests.Region` reject the bit alone. Appropriate for a bilevel result without alpha. |
| 7.4.1.5 p. 55, Figure 31 | COLEXTFLAG is bit 3 and requires external REPLACE (Note 3). [Region](../../JBIG2/Region.lean) `decodeRegionFlags` rejects 0C as unsupported and 08 as malformed detail 3. `decodeRegionFlags_ok`, `Tests.Region` and `Tests.SegmentData` check the boundary. |
| 6.2.7 pp. 20–21, Table 37 pp. 74–75, 6.4.5 pp. 28–30, 6.4.12 pp. 32–33, Table 34 p. 68 | Generic colour appends a four-byte foreground ID. Text locates its suffix by a final four-byte section size and uses T.45 for one ID per instance. Both use transparent backgrounds and default plus additional colours. Excluded before decoding by `parseRegionInfo`. No T.45 or palette rendering claim. |
| 6.8 pp. 46–47, Tables 28–30, 7.4.16 pp. 81–82, Figures 58–59 | Type 54 supplements 32 default colours. Header flags carry continuation and colour space, followed by component count (1–255), component size (1, 2 or 4 octets), and u32 value count. [SegmentData](../../JBIG2/SegmentData.lean) `parseColourPalette_error` establishes unconditional refusal at data start. The control dispatcher rejects type 54 at the segment header instead. |
| 7.3.1 pp. 53–54 | Palettes have no references. Coloured text and generic regions can refer to palettes. `Structure` rejects palette references early as `refColour` (`unsupported`, segmentGraph), even from extensions. `Tests.Structure` covers the text path. |

These readings resolve the colour and flag questions in the provisional
[clause map](../standard.md). For the separate template questions see the
[bitmap audit](bitmap.md). Figure 50 and bytes 0–23 support 24 bytes
despite the printed 32. Internal calls use EXTTEMPLATE false. The unused
bit has no explicit zero requirement. D.4.2 bit 2 signals use of a
12-AT generic template independently of colour.

## Informative material

Annexes A–F are integral, G–K informative. Clauses 9–11 pp. 85–88 give
inverse coding and control guidance and optional page decomposition
(Figure 60). They impose no new decoder steps. The reference writer
and round-trip proofs cover their stated subsets only.

| Pages | Subject and disposition |
| --- | --- |
| G, 127–128 | Arithmetic decoding with software conventions. See [MQ comparison](mq.md) against normative Annex E. |
| H, 129–155 | Example stream and arithmetic test sequence. See [H.1](../annex-h-audit.md) and [H.2](mq.md). |
| I, 156–157 | Patent notices specific to ISO/IEC 14492. No decoding requirement or legal conclusion. |
| J, 158–160 | Example encoding methods and references. The suggested lossy mode, resolution and stripe choices do not restrict decoder acceptance. |
| K, 161–164 | Electronic conformance data and sample software. K.1.2 and K.2–3 describe tools and invocation. No bundled program was executed. K.1.3 Table K.1 checked below. |

## Annex K inventory and discrepancies

[Tests/AnnexK](../../Tests/AnnexK.lean) `run` covers all ten streams.
The archive uses lowercase initial c for TT1. All twelve reconstructed
BMPs match their original pixels. That comparison alone cannot validate
a codestream.

| Stream | Advertised feature | Evidence and disposition |
| --- | --- | --- |
| TT1 | Multipage Huffman | Two changed symbol-code bytes relative to H.1. Truncated text at 179. Only the separate H.1 input supplies the three positive page comparisons. |
| TT2–7 | Huffman, arithmetic, template 1, dictionary refinement, text refinement, expanded context respectively | [First dictionary checks](../annex-k-audit.md) explain truncation at 68 then malformed dictionaries at 91, 91, 86, 85 and 91 respectively. Preserve refusals. |
| TT8 | Palette text | RGB reference 38 × 8. `checkColour` expects unsupported page flag 81 hex at 40. File byte 8 is 01, missing the required colour indication. Text flags at 97 + 16 are 08, colour with OR. This example also violates the REPLACE rule. Keep as an exclusion test. |
| TT9 | Generic labelled Huffman | Type 39 at data offset 54, generic flags 01 at 71 select **MMR** under 7.4.6.2 p. 73. This is no test of Annex B numerical coding. |
| TT10 | Generic arithmetic | Same offsets, generic flags 00. `checkStream` compares both TT9 and TT10 against their respective 1728 × 2339 reconstructions. |

Run from the repository root with the corpus present. The scan verifies
the inner archive and every member against the manifest, compares TT1–7
bytewise, strips RGB row padding for TT8 and normalizes inverted
black/white palette indices for TT9–10. The short header loop assumes
the sequential, small-number, one-byte association layouts of TT8–10
only. Output starts with `26 members, all pairs match`. The remaining
rows show test, type, data offset and bytes at data + 16 and + 17.

```sh
python3 -I - <<'PY'
from pathlib import Path
import hashlib, json, zipfile
def records(x):
    if isinstance(x, dict):
        if 'extract_to' in x:
            yield x
        for v in x.values():
            yield from records(v)
    if isinstance(x, list):
        for v in x:
            yield from records(v)
entries = list(records(json.loads(Path('corpus/manifest.json').read_text())))
a, = [m for m in entries if m['extract_to'].endswith('ConformanceData-A20180829.zip')]
root = Path('corpus/files')
def read(m):
    b = (root/m['extract_to']).read_bytes()
    assert len(b) == m['size'] and hashlib.sha256(b).hexdigest() == m['sha256']
    return b
read(a)
with zipfile.ZipFile(root/a['extract_to']) as z:
    assert {x.filename for x in z.infolist() if not x.is_dir()} == {m['name'] for m in a['members']}
    files = {Path(m['name']).name: read(m) for m in a['members']}
    assert all(z.read(m['name']) == files[Path(m['name']).name] for m in a['members'])
def raster(b):
    assert b[:2] == b'BM' and b[30:34] == bytes(4)
    start = int.from_bytes(b[10:14],'little')
    w,h = [int.from_bytes(b[i:i+4],'little') for i in [18,22]]
    depth = int.from_bytes(b[28:30],'little')
    stride = 4*((w*depth+31)//32)
    assert depth in (1,24) and start+h*stride == len(b)
    data = b[start:]
    if depth == 24:
        return w,h,b''.join(data[i:i+3*w] for i in range(0,len(data),stride))
    pal = [b[i:i+3] for i in [54,58]]
    assert set(pal) == {bytes(3),b'\xff'*3}
    assert w%32==0
    return w,h,data if pal[0]==bytes(3) else bytes(255-x for x in data)
for n,name in enumerate([1,1,1,1,1,2,1,3,0,0],1):
    base = f'codeStreamTest{name}' if name else 'F01_200'
    stem = f'{base}_TT{n}'
    b = files[stem+'.jb2']
    refs = ['codeStreamTest1','codeStreamTest1','codeStreamTest2'] if n==1 else [base]
    for i,r in enumerate(refs):
        if n <= 7:
            assert files[f'{stem}_TT0{i}.bmp']==files[r+'.bmp']
            continue
        assert raster(files[f'{stem}_TT0{i}.bmp'])==raster(files[r+'.bmp'])
print(len(files),'members, all pairs match')
for n in [8,9,10]:
    b=files[('codeStreamTest3' if n==8 else 'F01_200')+f'_TT{n}.jb2']
    assert b[8] == 1
    i=13
    while i<len(b):
        t=b[i+4]&63
        i+=11+(b[i+5]>>5)
        size=int.from_bytes(b[i-4:i],'big')
        if t in [48,7,39]: print(n,t,i,b[i+16:i+18].hex())
        i+=size
PY
```
