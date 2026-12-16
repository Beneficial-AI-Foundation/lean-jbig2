import JBIG2.Structure
import JBIG2.EmbeddedOrder
import JBIG2.Page
import JBIG2.GenericSegment
import JBIG2.RefineSegment
import JBIG2.Huffman
import JBIG2.TextSegment
import JBIG2.HalftoneSegment

/-!
# The control procedure: stream → pages (Plan.md §1, §3, §5.2 "Segments and pages", §9; T.88 7.1, 7.2.4, clause 8, Annex D; tasks 3.10, 4.7, 5.6, 6.5, 7.1, 7.2)

`JBIG2.decodeFile L bytes` decodes a JBIG2 file (sequential or random-access organisation,
T.88 Annex D.1, D.2) into its pages, `JBIG2.decodeEmbedded L globals data` an embedded
stream (D.3, as PDF stores it) into its one page:

1. `parseFile` (task 1.3; `parseEmbedded` for an embedded stream) — the segments and their
   data ranges, followed by `ParsedFile.orderEmbedded` for embedded streams only;
2. `validate` (task 1.6) — the segment graph, checked **once, before any decoding**
   (Plan.md §5.2): references point backwards to allowed types, every region has an earlier
   page information segment of its page, pages end properly;
3. `decodeStructure` — the control procedure of T.88 7.1 over the validated `Structure`:
   one structurally recursive pass over the nodes in stream order.

`decodeStructure L opt inp s` is the **internal control procedure** both entry points
use: `decodeEmbedded L globals data` (task 7.1; below) runs `parseEmbedded` on
`{ main := data, globals }` and orders the segments by number across both buffers before
calling the same `validate` and `decodeStructure`. It reads every
segment's data through `Input.dataReader`, so it works for both buffers of the embedded
organisation. The consumer API (`Page` accessors, the PDF sample convention) is
`JBIG2/Image.lean`; `docs/api.md` documents it.

## Replacing stages (Plan.md §5.1, C11)

`decodeFileWith` and `decodeEmbeddedWith` take the organisation's parser and a common
`Control.Stages` record. The control flow, resource checks, retention and page selection
are shared. The entry points below supply the production parser and `Control.fast`.
Both explicit page ends and the final flush use the same page operations.

## Options (`DecodeOptions`)

The defaults (`{}`, `DecodeOptions.strict`) are the strict decoder (with `graph.eofPage`
on, task 1.6). `DecodeOptions.lenient` turns on every tolerance that exists:
`graph.deadRefs`, `graph.eofPage`, `lenientOp`, `lenientRefine` and `firstPage`. Task 7.4
decides, from the PDF corpus, whether any of them becomes a default.

## Page selection (`DecodeOptions.pages`)

`.all` (the default) decodes every page; `.only n` decodes page `n` only and is checked
against the stream's pages first (`checkSelection`: missing → `malformed`, stage `decode`,
`a = n`, `b = 3`). Segments of the other pages are **skipped** by `walk` — not parsed, not
decoded, not counted against `maxDecodedBytes` — but their retention bits still release what
they refer to, so the store holds what a full decode would hold. A segment may refer only to
segments of its own page or global ones (7.3.2, `validate`), so the selected page is the
page a full decode gives, unless a skipped page would have failed (an error in another page
does not stop the selected one).

## The embedded organisation (`decodeEmbedded`; T.88 D.3, ISO 32000-1 §7.4.7)

PDF stores a JBIG2 image as an embedded stream: no file header, no end-of-page or
end-of-file segments (the last page is finished at the end of the input, as in the pass
below), the global segments (page 0) in a separate `/JBIG2Globals` stream that several images
may share and that is parsed first. Embedded segments can be stored in any order.
Graph checks, retention and painting use increasing segment numbers across both buffers.
The PDF clause says the stream holds **one page**, whose
page association "should be" 1 (`docs/standard.md` §6). The decoder:

* accepts any page number (the "should" is not enforced; `Page.number` reports it);
* a stream with no page information segment: `malformed`, stage `decode`, `a = 0`, `b = 1`;
* a stream with several pages: strict `malformed`, stage `decode`, `a` = the number of
  pages, `b = 2`; with `firstPage` (lenient) the first page in segment-number order, the others
  skipped (page selection above);
* `pages := .only n` selects page `n` (missing: `b = 3`).

Error offsets are positions in the buffer the failing segment came from (`Segment.source`:
the globals stream or the image stream); the consumer cannot tell which from the error
alone.

## The pass (one step per node, `step`)

* **Page information** (48, 7.4.8): parsed (`parsePageInfo`, stage `page`); a new page
  buffer is made (`PageState.new`, 8.1 steps 1–3) and the page is **opened** next to the
  pages already open (below, "Several open pages").
* **Immediate generic region** (38, 39 — lossless or not, 8.2 treats them alike):
  `decodeGenericSegment` (6.2, 7.4.6; unknown data length when the header declared
  `0xFFFFFFFF`, 7.2.7), then `PageState.placeRegion` (8.2 step 5a; the combination operator
  rule of `JBIG2/Page.lean`, strict unless `DecodeOptions.lenientOp`).
* **Intermediate generic region** (36, 8.2 step 5b): `decodeGenericSegment` (its data length
  is always known, 1.2), the result is **stored** (below), not placed (jbig2dec 0.20 does not
  implement type 36: it stops with "unhandled segment type"; SerenityOS
  `handle_intermediate_direct_region`, hayro `store_region` keep it).
* **Generic refinement region** (40 intermediate, 42 immediate, 43 immediate lossless;
  7.4.7, `decodeRefineSegment` in `JBIG2/RefineSegment.lean`). The reference (7.4.7.4): the
  stored result of the referred intermediate region when the segment refers to one
  (`validate` allows at most one reference, of an intermediate region type, exactly one for
  type 40), else the page under the region. On a page of unknown height, untouched rows
  below the buffer still use the page default within its width. A referred result
  that is not stored (released by retention under `Options.deadRefs`, or never stored) is
  `malformed`, stage `segment`, offset = the header start, `a` = the segment's number, `b` =
  the referred number. The referred intermediate result is **consumed**: an intermediate
  region may be referred to by only one non-extension segment (7.3.1, `validate`), so it is
  released at once (as jbig2dec does). Immediate results (42, 43; 8.2 step 5d) are placed
  with `PageState.placeRegion` and the region's operator; a refinement that refers to no
  region was required to use REPLACE (7.4.7.5) and is exempt from the page's "operator not
  overridden" rule (7.4.8.5 NOTE 1, `lenientOp := true` for that call). Intermediate results
  (40; 5e) are stored. `DecodeOptions.lenientRefine` skips the 7.4.7.5 operator and
  geometry rules.
* **Code table** (53, 7.4.13, B.2): `Huffman.parseCodeTable` (header, lines, B.3 code
  assignment, lookup table); the table is **stored** for later text regions and symbol
  dictionaries (`State.table?`).
* **Symbol dictionary** (0, 7.4.2; task 5.6): `decodeSymbolSegment`
  (`JBIG2/SymbolSegment.lean`) with what the referred segments provide, in the order of
  reference (`referredInputs`: stored dictionaries and code tables; a referred result
  that is not stored, or a region, is `malformed`, stage `segment`, `a` = the segment's
  number, `b` = the referred number). The dictionary — its exported symbols (shared
  bitmaps) and, with the "retained" bit, its bitmap coding contexts — is **stored** like
  a code table (it may be global). It needs no open page.
* **Text regions** (4 intermediate, 6 immediate, 7 immediate lossless; 7.4.3; task 5.6):
  `decodeTextSegment` (`JBIG2/TextSegment.lean`) with the referred dictionaries and
  tables in order; an immediate result is placed with `PageState.placeRegion` (8.2 step
  5a), an intermediate one (4) stored like 36 (5b), for a refinement to refer to.
* **Pattern dictionary** (16, 7.4.4; task 6.5): `decodePatternDictSegment`
  (`JBIG2/HalftoneSegment.lean`); the dictionary (header and patterns) is **stored** like a
  symbol dictionary (it may be global). It refers to nothing and needs no open page.
* **Halftone regions** (20 intermediate, 22 immediate, 23 immediate lossless; 7.4.5; task
  6.5): `decodeHalftoneSegment` against the patterns of the one referred pattern dictionary
  (`referredPatterns`; `validate` requires exactly one reference, to a pattern dictionary; a
  referred dictionary that is not stored is `malformed`, stage `segment`, `a` = the
  segment's number, `b` = the referred number); an immediate result is placed with
  `PageState.placeRegion` and the region's external operator (8.2 step 5a), an intermediate
  one (20) stored like 36 (5b), for a refinement to refer to.
* **End of stripe** (50, 7.4.10): `parseEndOfStripe`, `PageState.endOfStripe`.
* **End of page** (49, 7.4.9): `parseEndOfPage`; the segment's page is finished
  (`PageState.finish`, final height of a striped page of unknown height) and emitted; the
  other open pages stay open.
* **End of file** (51, 7.4.11): `parseEndOfFile`; the pass stops (validation already
  rejects any segment after it).
* **Profiles** (52, 7.4.12) and **extension** (62, 7.4.14, comments 7.4.15): parsed
  (`parseProfiles`, `parseExtension`: exact lengths; a necessary unknown extension is
  `unsupported`) and otherwise ignored.
* **Every other type** — the colour palette (54, T.88 08/2018 clause 6.8, out of scope:
  `docs/standard.md`): `Error.unsupported`, stage `segment`, offset = the segment's header
  start, `a` = the type code, `b` = the segment number. (A reserved type cannot reach the
  pass: `validate` rejects it; it takes the same branch.) With task 6.5 every other type of
  T.88 is decoded.
* After the last node (or an end of file segment), the pages still open are finished and
  emitted in the order of their page information segments (an embedded stream has no end
  of page segment; in a file organisation `validate` requires one per page).

## The store of retained results (7.2.4, 8.2; `State.store`)

Results that later segments may refer to — intermediate region results (4, 20, 36, 40),
code tables (53), symbol dictionaries (0) and pattern dictionaries (16) — are kept in a map
from **node index** to the result and its page number (0 for a global segment),
`State.store`:

* A result is stored only when its segment's own retention bit is 1 (7.2.4: "If the retain
  bit for this segment value is 0, then no segment may refer to this segment"), or when
  `Options.deadRefs` tolerates references to released segments.
* After a segment has been decoded, every referred-to segment whose retention bit in this
  segment's header is 0 is **released** (7.2.4: no later segment may refer to it), unless
  `Options.deadRefs`. An intermediate region is released as soon as a refinement consumes
  it (above).
* When a page ends (its end of page segment, or the end of the input) the results of that
  page are released: a segment may refer only to segments of its own page or global ones
  (7.3.2, `validate`'s `refPage`). Global results stay until retention releases them (a
  global dictionary or table is stored once and shared by every page that refers to it).
  So what is retained at any time is the global results not yet released plus the results
  of the open pages: a long multi-page file with per-page dictionaries keeps the store
  bounded by one page's worth (tested in `Tests/Control.lean`).
* **Retained memory** (Plan.md §3 rule 3): the packed bytes of the stored bitmaps are
  summed (`State.retained`); before a result is stored, the sum with it **and the open
  pages' buffers** (`State.buffered`) is checked against `Limits.maxRetainedBytes` (`limitExceeded
  .retainedBytes`, stage `page`, offset = the segment's data start). After a continued
  step releases its references, check the sum again to cover new or grown page buffers.
  A skipped node can only release results. A dictionary counts
  the packed bytes of its exported symbols and of its retained contexts
  (`SymbolDictionary.bytes`; a symbol re-exported by a later dictionary is shared but
  counted again: an over-estimate); a pattern dictionary the packed bytes of its patterns
  (`PatternDictionary.bytes`). Code tables are not counted: each is bounded by
  `Limits.maxHuffmanLines` (its lookup table by 2¹² entries) and their number by
  `Limits.maxSegments`.

**Several open pages** (task 7.2). T.88 does not forbid interleaving the segments of
several pages (each segment carries its page association, 7.2.6), so the state keeps
**one page buffer per open page**, keyed by page number (`State.opened`): a page opens at
its page information segment and ends at its own end of page segment (or at the end of the
input); every region and end of stripe segment is applied to the page of its own
association. `validate` guarantees that such a page is open (`noPageInfo`,
`afterEndOfPage`, `duplicatePageInfo`); if it were not, `openPage` returns `malformed`,
stage `page`, offset = the header start, `a` = the page number, `b = 7`. The number of open
pages is at most `Limits.maxPages` (`validate`'s `pageLimit` bounds the page information
segments) and their buffers are counted against `maxDecodedBytes` and `maxRetainedBytes`
(below). **Page order:** `decodeStructure` returns the pages in the order of their page
information segments (`pageNumbers`), whatever order they end in. jbig2dec 0.20 keeps
one current page (`ctx->current_page`): a page information segment marks the previous page
complete, every region goes to the current page whatever its association, an end of page
completes the current page, and `jbig2_page_out` returns completed pages in slot order,
i.e. page information order. On a stream whose pages do not interleave (every corpus
stream) the two agree; on an interleaved stream jbig2dec draws the regions on the wrong
page and we do not follow it (recorded in the ledger).

**Decoded bytes** (Plan.md §3 rule 3, `Limits.maxDecodedBytes`, §9): the packed size of
every emitted page (`strideOf width × height`) is summed in `Nat` (`State.decoded`). For a
page of known height the sum with the open pages' buffers (`State.buffered`) and the new
page is checked **before** its buffer is allocated; after every change to a page
(`updatePage`: a region placed, an end of stripe — the buffer of a page of unknown height
grows) the emitted bytes plus the open buffers are checked again; every page's final size
is checked again when it is emitted. Excess: `limitExceeded .decodedBytes`, stage `page`,
offset of the segment's data, `a` = the total, `b` = the bound.

**Errors** are data (Plan.md §3 rule 6). Offsets are positions in the buffer the segment
came from (`Segment.source`): the data offset for the page make-up errors of
`JBIG2/Page.lean` and the decoders' own offsets otherwise.

**Termination.** `walk` is structurally recursive on the list of nodes; every stage it
calls is total. No fuel.

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
The control procedure follows 7.1 and clause 8 as described by SerenityOS `JBIG2Loader.cpp`
(`decode_data`) and jbig2dec `jbig2.c`/`jbig2_segment.c`/`jbig2_page.c`
(`jbig2_data_in`, `jbig2_parse_segment`, `jbig2_page_info`, `jbig2_complete_page`,
`jbig2_end_of_page`, `jbig2_page_out`) at the
commits pinned in `docs/standard.md` §1.2, read only, nothing copied. Re-check against the
text when it is available.
-/

namespace JBIG2

/-- A decoded page: its bitmap (1 = black, `Bitmap`), its default pixel value (7.4.8.5
bit 2; also the value of the padding bits in jbig2dec's rasters, `Bitmap.pbm`), its page
number (the page association of its segments, 7.2.6) and its page information segment
(7.4.8; resolutions, flags, striping). `defaultPixel` equals `info.flags.defaultPixel`;
it is a field so that consumers need not look into `info`. -/
structure Page where
  /-- The page number (page association, 7.2.6). -/
  number : Nat
  /-- The page information segment of the page (7.4.8). -/
  info : PageInfo
  /-- The page bitmap: `info.width` wide; `info.height` rows, or for a page of unknown
  height the last end row + 1 (`PageState.finish`). -/
  bitmap : Bitmap
  /-- The page's default pixel value (`info.flags.defaultPixel`). -/
  defaultPixel : Bool

/-- Which pages a decode produces (`DecodeOptions.pages`; module doc, "Page selection"). -/
inductive PageSelection where
  /-- Every page, in the order of their page information segments. -/
  | all
  /-- Only the page with this page number (page association, 7.2.6). -/
  | only (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Whether a segment associated with page `q` (0 = global) is processed under the
selection: global segments always, page segments when their page is selected. -/
def PageSelection.decodes : PageSelection → Nat → Bool
  | .all, _ => true
  | .only p, q => q == 0 || q == p

/-- Options of the control procedure and of the entry points `decodeFile` and
`decodeEmbedded`. The defaults (`{}` = `DecodeOptions.strict`) are the strict decoder,
except `graph.eofPage` (on by default since task 1.6); `DecodeOptions.lenient` turns on every
tolerance that exists. -/
structure DecodeOptions where
  /-- Options of the structure check (`validate`, task 1.6): `eofPage` (an end-of-file
  segment with a page association; on by default) and `deadRefs` (references to segments
  whose retention ended, 7.2.4; off by default). -/
  graph : Options := {}
  /-- Combine a region with its own operator even when the page does not allow overriding
  (jbig2dec; `PageState.placeRegion`). -/
  lenientOp : Bool := false
  /-- Skip the operator and geometry rules of 7.4.7.5 for refinement region segments (a
  refinement of the page area must use REPLACE; a refinement of a region must have its
  size, location and operator; jbig2dec checks neither; `decodeRefineSegment`). -/
  lenientRefine : Bool := false
  /-- The pages to decode (module doc, "Page selection"): all (the default) or the one page
  with a given number. Segments of other pages are skipped, not decoded. -/
  pages : PageSelection := .all
  /-- `decodeEmbedded` only: an embedded stream with several pages (PDF allows one) gives its
  first page instead of failing (`malformed`, stage `decode`, `b = 2`). -/
  firstPage : Bool := false

/-- The strict decoder: the defaults. -/
def DecodeOptions.strict : DecodeOptions := {}

/-- The lenient decoder: every tolerance that exists turned on — `graph.eofPage`,
`graph.deadRefs`, `lenientOp`, `lenientRefine`, `firstPage` (each documented at its field);
all pages. Keeping references alive with `graph.deadRefs` can require more retained
bytes. At the same limits, a stream that succeeds in strict mode can therefore fail
with `limitExceeded .retainedBytes` in lenient mode. -/
def DecodeOptions.lenient : DecodeOptions :=
  { graph := { eofPage := true, deadRefs := true }, lenientOp := true,
    lenientRefine := true, firstPage := true }

namespace Control

/-- A result kept for later segments (module doc, "The store"). -/
inductive Stored where
  /-- An intermediate region result (4, 20, 36, 40): its region information and bitmap. -/
  | region (ri : RegionInfo) (b : Bitmap)
  /-- A code table (53): the table (B.2) and its lookup table. -/
  | table (t : Spec.Huffman.Table) (ft : Huffman.FastTable)
  /-- A symbol dictionary (0): its exported symbols and retained contexts. -/
  | dict (d : SymbolDictionary)
  /-- A pattern dictionary (16): its header and patterns. -/
  | patterns (d : PatternDictionary)

/-- The bytes a stored result counts towards `Limits.maxRetainedBytes` (bitmaps and retained
contexts; module doc). -/
def Stored.bytes : Stored → Nat
  | .region _ b => b.data.size
  | .table _ _ => 0
  | .dict d => d.bytes
  | .patterns d => d.bytes

/-- A page being made up (module doc, "Several open pages"): its page number, the index of
its page information node, and its page state. -/
structure OpenPage where
  /-- The page number (page association, 7.2.6). -/
  number : Nat
  /-- The index of the page's page information node. -/
  index : Nat
  /-- The page under make-up. -/
  state : PageState

/-- The state of the control procedure between two segments: the pages open (being made up),
the pages emitted so far, the packed bytes of those pages, and the store of retained results
with its size. -/
structure State where
  /-- The open pages by page number (at most `Limits.maxPages`: `validate` bounds the page
  information segments). -/
  opened : Std.HashMap Nat OpenPage := ∅
  /-- The bytes of the open pages' buffers (the sum of `bitmap.data.size` over `opened`). -/
  buffered : Nat := 0
  /-- The pages emitted so far, in the order they ended (`decodeStructure` returns them in
  the order of their page information segments). -/
  pages : Array Page := #[]
  /-- The packed bytes of the emitted pages (`strideOf width × height` each). -/
  decoded : Nat := 0
  /-- The retained results: node index ↦ (page number, 0 for global; result). -/
  store : Std.HashMap Nat (Nat × Stored) := ∅
  /-- The sum of `Stored.bytes` over `store`. -/
  retained : Nat := 0

/-- The packed size of a `w × h` bitmap in bytes. -/
def packedBytes (w h : Nat) : Nat := Bitmap.strideOf w * h

namespace State

/-- The stored result of node `j`, if any. -/
def stored? (st : State) (j : Nat) : Option Stored := (st.store.get? j).map (·.2)

/-- The stored code table of node `j`, if any (for text regions and symbol dictionaries,
phase 5). -/
def table? (st : State) (j : Nat) : Option (Spec.Huffman.Table × Huffman.FastTable) :=
  match st.stored? j with
  | some (.table t ft) => some (t, ft)
  | _ => none

/-- The open page with number `p`, if any. -/
def page? (st : State) (p : Nat) : Option PageState :=
  (st.opened.get? p).map (·.state)

/-- Opens page `p` (page information node `i`) with state `ps`. -/
def openNew (st : State) (p i : Nat) (ps : PageState) : State :=
  { st with opened := st.opened.insert p { number := p, index := i, state := ps },
            buffered := st.buffered + ps.bitmap.data.size }

/-- Replaces the state of the open page with number `p` (no-op when none is open), keeping
`buffered` up to date. -/
def setPage (st : State) (p : Nat) (ps : PageState) : State :=
  match st.opened.get? p with
  | some op =>
    { st with opened := st.opened.insert p { op with state := ps },
              buffered := st.buffered - op.state.bitmap.data.size + ps.bitmap.data.size }
  | none => st

/-- Closes the open page with number `p`: the page and the state without it. -/
def close (st : State) (p : Nat) : Option (OpenPage × State) :=
  (st.opened.get? p).map fun op =>
    (op, { st with opened := st.opened.erase p,
                   buffered := st.buffered - op.state.bitmap.data.size })

/-- Releases the stored result of node `j` (no-op when none is stored). -/
def release (st : State) (j : Nat) : State :=
  match st.store.get? j with
  | some (_, s) => { st with store := st.store.erase j, retained := st.retained - s.bytes }
  | none => st

/-- Releases every stored result of page `p`. -/
def releasePage (st : State) (p : Nat) : State :=
  let gone := st.store.fold (fun acc _ (q, s) => if q == p then acc + s.bytes else acc) 0
  { st with store := st.store.filter (fun _ (q, _) => q != p), retained := st.retained - gone }

/-- Stores the result `s` of node `i` of page `p` when `keep` (module doc): the retained
bytes with it and the open pages' buffers are checked against `Limits.maxRetainedBytes`
first (`limitExceeded .retainedBytes`, stage `page`, at `offset`). -/
def put (L : Limits) (st : State) (i p : Nat) (s : Stored) (keep : Bool) (offset : Nat) :
    Except Error State := do
  if !keep then return st
  L.check .retainedBytes (st.retained + s.bytes + st.buffered) .page offset
  let st := st.release i
  pure { st with store := st.store.insert i (p, s), retained := st.retained + s.bytes }

end State

/-- Stages common to all three organisations (T.88 Annex D). Segment decoders include
their data header parsers. The caller supplies the organisation-specific parser separately. -/
structure Stages where
  validate : Limits → ParsedFile → Options → Except Error Structure
  dataReader : Input → Segment → Except Error Reader
  parsePageInfo : Limits → Reader → Except Error (PageInfo × Reader)
  parseEndOfStripe : Reader → Except Error (EndOfStripe × Reader)
  parseEndOfPage : Reader → Except Error (Unit × Reader)
  parseEndOfFile : Reader → Except Error (Unit × Reader)
  parseProfiles : Reader → Except Error (Profiles × Reader)
  parseExtension : Reader → Except Error (Extension × Reader)
  parseCodeTable : Limits → Reader → Except Error (Spec.Huffman.Table × Huffman.FastTable × Reader)
  generic : Limits → Reader → Bool → Except Error (RegionInfo × Bitmap)
  refinement : Limits → Reader → RefineReference → Bool → Except Error (RegionInfo × Bitmap)
  symbolDict : Limits → Reader → List Referred → Except Error SymbolDictionary
  text : Limits → Reader → List Referred → Except Error (RegionInfo × Bitmap)
  patternDict : Limits → Reader → Except Error PatternDictionary
  halftone : Limits → Reader → PatternDictionary → Except Error (RegionInfo × Bitmap)
  newPage : Limits → PageInfo → Nat → Except Error PageState
  placeRegion : PageState → RegionInfo → Bitmap → Nat → Bool → Except Error PageState
  endOfStripe : PageState → Nat → Nat → Except Error PageState
  finish : PageState → Nat → Except Error Bitmap

/-- The production stages for the T.88 control procedure. -/
def fast : Stages where
  validate := @JBIG2.validate
  dataReader := Input.dataReader
  parsePageInfo := JBIG2.parsePageInfo
  parseEndOfStripe := JBIG2.parseEndOfStripe
  parseEndOfPage := JBIG2.parseEndOfPage
  parseEndOfFile := JBIG2.parseEndOfFile
  parseProfiles := JBIG2.parseProfiles
  parseExtension := JBIG2.parseExtension
  parseCodeTable := Huffman.parseCodeTable
  generic := decodeGenericSegment
  refinement := @decodeRefineSegment
  symbolDict := decodeSymbolSegment
  text := decodeTextSegment
  patternDict := decodePatternDictSegment
  halftone := decodeHalftoneSegment
  newPage := @PageState.new
  placeRegion := @PageState.placeRegion
  endOfStripe := @PageState.endOfStripe
  finish := @PageState.finish

/-- Finishes the open page `op` (`PageState.finish`, errors at `offset`), checks the
decoded-bytes total, emits it and releases its stored results. The page must already be
closed (`State.close`). -/
def emitPage (L : Limits) (st : State) (op : OpenPage) (offset : Nat)
    (stages : Stages := fast) : Except Error State := do
  let b ← stages.finish op.state offset
  let total := st.decoded + packedBytes b.width b.height
  L.check .decodedBytes total .page offset
  let page : Page :=
    { number := op.number, info := op.state.info, bitmap := b,
      defaultPixel := op.state.defaultPixel }
  let st' : State := { st with decoded := total, pages := st.pages.push page }
  pure (st'.releasePage op.number)

/-- Finishes and emits the open page with number `p` (end of page, 7.4.9); no-op when none
is open. -/
def endPage (L : Limits) (st : State) (p : Nat) (offset : Nat)
    (stages : Stages := fast) : Except Error State :=
  match st.close p with
  | some (op, st) => emitPage L st op offset stages
  | none => .ok st

/-- Finishes and emits every open page, in the order of their page information segments
(the end of the input; errors at `offset`). -/
def emitAll (L : Limits) (st : State) (offset : Nat)
    (stages : Stages := fast) : Except Error State :=
  let ops := st.opened.toArray.map (·.2) |>.qsort (fun a b => a.index < b.index)
  ops.foldlM (fun st op => emitPage L st op offset stages) { st with opened := ∅, buffered := 0 }

/-- The page number of a node (0 for a global node; `validate` gives every region, end of
stripe and end of page segment a page). -/
def pageOf (n : Node) : Nat :=
  match n.assoc with
  | .page p => p
  | .global => 0

/-- The open page of node `n` (module doc, "Several open pages"). None open — unreachable
after `validate` (`noPageInfo`, `afterEndOfPage`) — is `malformed`, stage `page`, offset =
the header start, `a` = the page number, `b = 7`. -/
def openPage (st : State) (n : Node) : Except Error PageState :=
  match st.page? (pageOf n) with
  | some ps => .ok ps
  | none => .error (Error.malformed .page n.seg.headerStart (pageOf n) 7)

/-- Stores the new state `ps` of node `n`'s page and checks the decoded bytes so far — the
emitted pages and every open page's buffer — against `Limits.maxDecodedBytes`
(`limitExceeded .decodedBytes`, stage `page`, at `offset`; a page of unknown height grows). -/
def updatePage (L : Limits) (st : State) (n : Node) (ps : PageState) (offset : Nat) :
    Except Error State := do
  let st := st.setPage (pageOf n) ps
  L.check .decodedBytes (st.decoded + st.buffered) .page offset
  pure st

/-- Whether node `n`'s own result must be stored (its retention bit, or `deadRefs`). -/
def keeps (opt : DecodeOptions) (n : Node) : Bool :=
  n.seg.header.retainSelf || opt.graph.deadRefs

/-- The reference of a refinement node (7.4.7.4; module doc): the stored region of its one
referred node (`malformed`, stage `segment`, `a` = its number, `b` = the referred number,
when none is stored), or the page buffer and the fill for its unallocated rows. -/
def refineReference (st : State) (n : Node) (page : Bitmap) (fillBelow : Bool := false) :
    Except Error RefineReference :=
  match n.refs with
  | [] => .ok (.page page fillBelow)
  | j :: _ =>
    match st.stored? j with
    | some (.region ri b) => .ok (.region ri b)
    | _ => .error (Error.malformed .segment n.seg.headerStart n.number
        (n.seg.header.referred.headD 0))

/-- What the referred-to segments of a symbol dictionary or text region node provide, in the
order of reference (`Referred`): stored dictionaries and code tables. A referred result that
is not stored, or is a region, is `malformed`, stage `segment`, `a` = the segment's number,
`b` = the referred number (as `refineReference`). -/
def referredInputs (st : State) (n : Node) : Except Error (List Referred) :=
  (n.refs.zip n.seg.header.referred).mapM fun (j, num) =>
    match st.stored? j with
    | some (.dict d) => .ok (.dict d)
    | some (.table _ ft) => .ok (.table ft)
    | _ => .error (Error.malformed .segment n.seg.headerStart n.number num)

/-- The pattern dictionary of a halftone region node (7.4.5.2): the stored dictionary of its
one referred node (`validate`: exactly one, a pattern dictionary). Not stored, or no
reference: `malformed`, stage `segment`, `a` = the segment's number, `b` = the referred number
(0 when none; as `refineReference`). -/
def referredPatterns (st : State) (n : Node) : Except Error PatternDictionary :=
  match n.refs with
  | j :: _ =>
    match st.stored? j with
    | some (.patterns d) => .ok d
    | _ => .error (Error.malformed .segment n.seg.headerStart n.number
        (n.seg.header.referred.headD 0))
  | [] => .error (Error.malformed .segment n.seg.headerStart n.number 0)

/-- Releases the referred segments of `n` whose retention bit in `n`'s header is 0 (7.2.4),
unless `deadRefs` (module doc). -/
def releaseReferred (opt : DecodeOptions) (st : State) (n : Node) : State :=
  if opt.graph.deadRefs then st
  else
    (n.refs.zipIdx).foldl
      (fun st (j, k) => if n.seg.header.retainsReferred k then st else st.release j) st

/-- The result of one step: go on with the new state, or stop (end of file). -/
inductive Next where
  /-- Continue with this state. -/
  | cont (st : State)
  /-- Stop after an end-of-file segment, with this state. -/
  | stop (st : State)

/-- One step of the control procedure (module doc): applies node `n`, at index `i`, to the
state. -/
def step (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State) (i : Nat) (n : Node)
    (stages : Stages := fast) : Except Error Next := do
  let r ← stages.dataReader inp n.seg
  let off := n.seg.dataStart
  let L := L.forSegment n.seg.dataLen
  match n.type with
  | .pageInfo =>
    let (pi, _) ← stages.parsePageInfo L (r.withStage .page)
    if pi.height ≠ unknownPageHeight then
      L.check .decodedBytes (st.decoded + st.buffered + packedBytes pi.width pi.height)
        .page off
    let ps ← stages.newPage L pi off
    pure (.cont (st.openNew (pageOf n) i ps))
  | .immediateGeneric | .immediateLosslessGeneric =>
    let ps ← openPage st n
    let (ri, b) ← stages.generic L r n.seg.header.dataLength.isNone
    let ps ← stages.placeRegion ps ri b off opt.lenientOp
    pure (.cont (← updatePage L st n ps off))
  | .intermediateGeneric =>
    let _ ← openPage st n
    let (ri, b) ← stages.generic L r n.seg.header.dataLength.isNone
    pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
  | .intermediateRefine | .immediateRefine | .immediateLosslessRefine =>
    let ps ← openPage st n
    let ref ← refineReference st n ps.bitmap (ps.unknownHeight && ps.defaultPixel)
    let (ri, b) ← stages.refinement L r ref opt.lenientRefine
    -- the referred intermediate region is consumed (7.3.1: referred to only once)
    let st := match n.refs with
      | j :: _ => st.release j
      | [] => st
    if n.type == .intermediateRefine then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← stages.placeRegion ps ri b off (opt.lenientOp || n.refs.isEmpty)
      pure (.cont (← updatePage L st n ps off))
  | .symbolDict =>
    let refs ← referredInputs st n
    let d ← stages.symbolDict L r refs
    pure (.cont (← st.put L i (pageOf n) (.dict d) (keeps opt n) off))
  | .intermediateText | .immediateText | .immediateLosslessText =>
    let ps ← openPage st n
    let refs ← referredInputs st n
    let (ri, b) ← stages.text L r refs
    if n.type == .intermediateText then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← stages.placeRegion ps ri b off opt.lenientOp
      pure (.cont (← updatePage L st n ps off))
  | .patternDict =>
    let d ← stages.patternDict L r
    pure (.cont (← st.put L i (pageOf n) (.patterns d) (keeps opt n) off))
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone =>
    let ps ← openPage st n
    let pd ← referredPatterns st n
    let (ri, b) ← stages.halftone L r pd
    if n.type == .intermediateHalftone then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← stages.placeRegion ps ri b off opt.lenientOp
      pure (.cont (← updatePage L st n ps off))
  | .tables =>
    let (t, ft, _) ← stages.parseCodeTable L r
    pure (.cont (← st.put L i (pageOf n) (.table t ft) (keeps opt n) off))
  | .endOfStripe =>
    let ps ← openPage st n
    let (e, _) ← stages.parseEndOfStripe (r.withStage .page)
    let ps ← stages.endOfStripe ps e.endRow off
    pure (.cont (← updatePage L st n ps off))
  | .endOfPage =>
    let _ ← openPage st n
    let _ ← stages.parseEndOfPage (r.withStage .page)
    pure (.cont (← endPage L st (pageOf n) off stages))
  | .endOfFile =>
    let _ ← stages.parseEndOfFile r
    pure (.stop st)
  | .profiles =>
    let _ ← stages.parseProfiles r
    pure (.cont st)
  | .extension =>
    let _ ← stages.parseExtension r
    pure (.cont st)
  | t => throw (Error.unsupported .segment n.seg.headerStart t.toCode n.number)

/-- The pass over the nodes in stream order, `i` the index of the first (structural
recursion on the list). After each node its referred segments are released as their
retention bits say (`releaseReferred`). A node of a page that `opt.pages` does not select
is skipped (not decoded), but its retention bits still release what it refers to.
Check the combined charge after release so a growing page can replace its last input. -/
def walkWith (stages : Stages) (L : Limits) (opt : DecodeOptions) (inp : Input) : List Node → Nat → State →
    Except Error State
  | [], _, st => .ok st
  | n :: rest, i, st =>
    if opt.pages.decodes (pageOf n) then
      match step L opt inp st i n stages with
      | .error e => .error e
      | .ok (.stop st') => .ok st'
      | .ok (.cont st') =>
        let next := releaseReferred opt st' n
        match L.check .retainedBytes (next.retained + next.buffered) .page n.seg.dataStart with
        | .error e => .error e
        | .ok _ => walkWith stages L opt inp rest (i + 1) next
    else walkWith stages L opt inp rest (i + 1) (releaseReferred opt st n)

/-- The production pass over the nodes in stream order. -/
def walk (L : Limits) (opt : DecodeOptions) (inp : Input) : List Node → Nat → State →
    Except Error State :=
  walkWith fast L opt inp

end Control

/-- The page numbers of a validated structure, in the order of their page information
segments (`Structure.pages`). -/
def pageNumbers (s : Structure) : List Nat :=
  s.pages.toList.map fun i => (s.nodes[i]?.map Control.pageOf).getD 0

/-- The pages `ps` in the order of the page numbers `nums` (page numbers are unique,
`validate`'s `duplicatePageInfo`); a page whose number is not listed is dropped. -/
def orderPages (nums : List Nat) (ps : Array Page) : Array Page :=
  let byNum : Std.HashMap Nat Page := ps.foldl (fun m p => m.insert p.number p) ∅
  (nums.filterMap byNum.get?).toArray

/-- The control procedure of T.88 7.1 over a validated `Structure` whose segments come from
the buffers `inp` (module doc): walks the nodes in stream order, finishes the pages still
open at the end, and returns the pages in the order of their page information segments
(module doc, "Several open pages"). Reused by the embedded entry point (task 7.1). -/
def decodeStructure (L : Limits) (opt : DecodeOptions) (inp : Input) (s : Structure)
    (stages : Control.Stages := Control.fast) : Except Error (Array Page) := do
  let st ← Control.walkWith stages L opt inp s.nodes.toList 0 {}
  let st ← Control.emitAll L st 0 stages
  pure (orderPages (pageNumbers s) st.pages)

/-- Checks a page selection against the pages of a structure: `.only n` for a page `n` that
the stream does not have is `malformed`, stage `decode`, `a = n`, `b = 3`. -/
def checkSelection (s : Structure) : PageSelection → Except Error Unit
  | .all => .ok ()
  | .only n => if (pageNumbers s).contains n then .ok () else .error (Error.malformed .decode 0 n 3)

/-- The file pipeline with replaceable parser and common stages (Plan.md §5.1). -/
def decodeFileWith (parse : Limits → ByteArray → Except Error ParsedFile) (stages : Control.Stages)
    (L : Limits) (bytes : ByteArray) (opt : DecodeOptions := {}) :
    Except Error (Array Page) := do
  let pf ← parse L bytes
  let s ← stages.validate L pf opt.graph
  checkSelection s opt.pages
  decodeStructure L opt { main := bytes } s stages

/-- Decodes a JBIG2 file (sequential or random-access organisation, T.88 Annex D.1, D.2):
`parseFile`, `validate`, then the control procedure `decodeStructure` (module doc). Returns
the pages in the order of their page information segments — all of them, or with `opt.pages = .only n` exactly page `n`
(missing: `malformed`, stage `decode`, `a = n`, `b = 3`). The colour palette segment (54)
is `unsupported` (module doc). -/
def decodeFile (L : Limits) (bytes : ByteArray) (opt : DecodeOptions := {}) :
    Except Error (Array Page) :=
  decodeFileWith parseFile Control.fast L bytes opt

/-- The page an embedded stream decodes to (module doc, "The embedded organisation"):
the selected page if `opt.pages = .only n` (missing: `b = 3`); else its only page; no page
is `malformed`, stage `decode`, `a = 0`, `b = 1`; several pages are `malformed`, stage
`decode`, `a` = their count, `b = 2`, unless `opt.firstPage` (then the first). -/
def embeddedPage (opt : DecodeOptions) (s : Structure) : Except Error Nat :=
  let nums := pageNumbers s
  match opt.pages, nums with
  | .only n, _ => if nums.contains n then .ok n else .error (Error.malformed .decode 0 n 3)
  | .all, [] => .error (Error.malformed .decode 0 0 1)
  | .all, [n] => .ok n
  | .all, n :: _ =>
    if opt.firstPage then .ok n else .error (Error.malformed .decode 0 nums.length 2)

/-- The embedded pipeline with replaceable parser and common stages (Plan.md §5.1). -/
def decodeEmbeddedWith (parse : Limits → Input → Except Error ParsedFile) (stages : Control.Stages)
    (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions := {}) : Except Error Page := do
  let inp : Input := { main := data, globals := globals.getD ByteArray.empty }
  let pf ← parse L inp
  let s ← stages.validate L pf.orderEmbedded opt.graph
  let n ← embeddedPage opt s
  let pages ← decodeStructure L { opt with pages := .only n } inp s stages
  match pages.toList with
  | p :: _ => pure p
  | [] => throw (Error.malformed .decode 0 0 1)

/-- Decodes an embedded JBIG2 stream as PDF stores it (T.88 Annex D.3; ISO 32000-1 §7.4.7;
module doc, "The embedded organisation"): `globals` is the `/JBIG2Globals` stream (`none`
when the image dictionary has none; it may be shared by several images), `data` the image
stream after the filters in front of `/JBIG2Decode`. `parseEmbedded` (globals first), then
`ParsedFile.orderEmbedded`, then `validate` and `decodeStructure` restricted to the stream's
one page (`embeddedPage`).
Errors carry offsets into the buffer of the segment that failed (globals or `data`). -/
def decodeEmbedded (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (opt : DecodeOptions := {}) : Except Error Page :=
  decodeEmbeddedWith parseEmbedded Control.fast L globals data opt

end JBIG2
