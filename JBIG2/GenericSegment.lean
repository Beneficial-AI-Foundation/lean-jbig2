import JBIG2.Generic
import JBIG2.Mmr

/-!
# Generic region segments: header + data → region bitmap (Plan.md §3, §5.2 "Segments and pages"; T.88 7.4.6, 7.2.7; task 3.9)

`decodeGenericSegment L data unknownLength` decodes the data part of a generic region
segment (types 36, 38, 39; T.88 7.4.6) into its region segment information field (7.4.1)
and its region bitmap:

1. **Header** (7.4.6.1–7.4.6.3): `parseGenericRegionHeader` — the region information field,
   the generic region flags (MMR, GBTEMPLATE, TPGDON, EXTTEMPLATE) and the AT pixels. Its
   errors keep the reader's stage (`Input.dataReader` gives `segment`).
   `GenericFlags.checkMMR` then rejects MMR with a nonzero GBTEMPLATE as
   `malformed` at the flags byte, with `a` = raw flags and `b` = 7 (forbidden combination).
2. **Unknown data length** (7.2.7, 7.4.6.4): an immediate generic region whose segment
   header declared the data length `0xFFFFFFFF` (`unknownLength = true`; `parseFile`
   measured the length, which **includes** the end marker and the 4-byte row count,
   `JBIG2/File.lean`) ends with a 32-bit **row count**: the number of rows actually coded.
   The region bitmap then has that many rows (not the region information height), and the
   coded data handed to the decoder is the data after the header **minus those last 4
   bytes**. MQ reads the `FF AC` marker. MMR must contain EOFB immediately after the
   last row, before alignment and the separate `00 00` delimiter. The MMR reader excludes
   that delimiter. A row count larger than the region information height is
   `malformed` (as jbig2dec `jbig2_immediate_generic_region`: "segment contains more rows
   than stated in header"); fewer than 4 bytes after the header is `truncated`. The
   returned `RegionInfo` carries the row count as its height, so page make-up places the
   bitmap that was decoded. jbig2dec hands its decoders the whole remaining data, row count
   included; hayro-jbig2 strips it like this module — the bytes past the end marker never
   influence a decode, so both give the same bitmap (Gotchas 3.7a: an unknown-length MMR
   region must be decoded with the row count, e.g. hayro `generic_unknown_length_mmr`,
   region height 150 vs 109 rows).
3. **Dispatch** on the MMR bit: MMR = 1 → `Mmr.decodeTerminated` for unknown data length
   and `Mmr.decode` for known length (6.2.6);
   MMR = 0 → `JBIG2.Generic.decodeRegion L hdr` (6.2.5, task 3.4; fresh contexts, E.3.7).
   Both check `w × h` against `Limits` (`checkBitmapSize`) before allocating.

For a known data length the coded data is everything after the header (the reader's end
is the segment's end); what the decoders leave unread is not checked here.

Errors are data (Plan.md §3 rule 6): row count errors (truncation or a count above
the region height) carry the reader's stage, the offset of the row count field and
`a` = row count, `b` = region height for the latter. Decoder errors keep the decoders'
stages (`generic`, `mmr`, `mq`).

For MMR framing see T.88 (08/2018) 6.2.6, 7.2.7 and 7.4.6.4 (`docs/audit/mmr.md`).
The original unknown-length rules used jbig2dec `jbig2.c` / `jbig2_generic.c`
(`jbig2_immediate_generic_region`) at commit `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9` and
hayro-jbig2 (commits pinned in `docs/standard.md` §1.2), read only, nothing copied.
-/

namespace JBIG2

/-- The 32-bit row count at the end of the data of an unknown-length generic region
(T.88 7.2.7) and a reader over the coded data before it. `r` is positioned after the
region's data header; fails with `truncated` when fewer than 4 bytes remain. -/
def splitRowCount (r : Reader) : Except Error (Nat × Reader) := do
  if r.remaining < 4 then throw (r.truncErr 4)
  let coded ← r.subReader (r.remaining - 4)
  let r4 ← r.skip (r.remaining - 4)
  let (rows, _) ← r4.u32
  pure (rows, coded)

/-- Check the coding restriction of 7.4.6.2 after reading the raw header.
For MMR, GBTEMPLATE must be zero. TPGDON and EXTTEMPLATE are unused.
Report the original flags byte at its absolute position in the source. -/
def GenericFlags.checkMMR (fl : GenericFlags) (data : Reader) : Except Error Unit :=
  if fl.mmr && fl.template != 0 then .error (.malformed data.stage (data.pos + 17) fl.encode 7)
  else .ok ()

/-- Decodes a generic region segment's data part (T.88 7.4.6; see the module doc): `data`
is a reader over exactly the segment's data (`Input.dataReader`), `unknownLength` whether
the segment header declared the data length unknown (7.2.7; the region bitmap then has the
row count's number of rows). Returns the region information field (with that height) and
the region bitmap. Unknown-length MMR requires EOFB before the segment delimiter. -/
def decodeGenericSegment (L : Limits) (data : Reader) (unknownLength : Bool) :
    Except Error (RegionInfo × Bitmap) := do
  let (hdr, r) ← parseGenericRegionHeader data
  hdr.flags.checkMMR data
  let (hdr, coded) ←
    if unknownLength then do
      let (rows, coded) ← splitRowCount r
      if rows > hdr.region.height then
        throw (Error.malformed r.stage coded.stop rows hdr.region.height)
      pure ({ hdr with region := { hdr.region with height := rows } }, coded)
    else pure (hdr, r)
  if hdr.flags.mmr then
    let (b, _) ←
      if unknownLength then do
        let body ← coded.subReader (coded.remaining - 2)
        Mmr.decodeTerminated L hdr.region.width hdr.region.height body
      else Mmr.decode L hdr.region.width hdr.region.height coded
    pure (hdr.region, b)
  else
    let (b, _) ← Generic.decodeRegion L hdr coded
    pure (hdr.region, b)

end JBIG2
