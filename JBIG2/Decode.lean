import JBIG2.Structure
import JBIG2.Page
import JBIG2.GenericSegment
import JBIG2.RefineSegment
import JBIG2.Huffman
import JBIG2.TextSegment
import JBIG2.HalftoneSegment

/-!
# The control procedure: stream → pages (Plan.md §3, §5.2 "Segments and pages", §9; T.88 7.1, clause 8; tasks 3.10, 4.7, 5.6, 6.5)

`JBIG2.decodeFile L bytes` decodes a JBIG2 file (sequential or random-access organisation,
T.88 Annex D.1, D.2) into its pages:

1. `parseFile` (task 1.3) — the segments and their data ranges;
2. `validate` (task 1.6) — the segment graph, checked **once, before any decoding**
   (Plan.md §5.2): references point backwards to allowed types, every region has an earlier
   page information segment of its page, pages end properly;
3. `decodeStructure` — the control procedure of T.88 7.1 over the validated `Structure`:
   one structurally recursive pass over the nodes in stream order.

`decodeStructure L opt inp s` is the **internal control procedure** the later entry points
reuse: task 7.1 adds `decodeEmbedded L globals bytes` (`parseEmbedded` on
`{ main, globals }`, then the same `validate` and `decodeStructure`), and task 4.7 / 7.2
extend its `State` (intermediate region store with retention, dictionaries, tables) and its
dispatch. It reads every segment's data through `Input.dataReader`, so it works for both
buffers of the embedded organisation.

## The pass (one step per node, `step`)

* **Page information** (48, 7.4.8): parsed (`parsePageInfo`, stage `page`); a page still
  open is first **finished and emitted** (as jbig2dec `jbig2_page_info` does when a new page
  begins; in the embedded organisation pages have no end of page segment), then a new page
  buffer is made (`PageState.new`, 8.1 steps 1–3).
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
  type 40), else the part of the open page's buffer under the region. A referred result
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
* **End of page** (49, 7.4.9): `parseEndOfPage`; the page is finished (`PageState.finish`,
  final height of a striped page of unknown height) and emitted.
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
* After the last node, a page still open is finished and emitted (an embedded stream has
  no end of page segment; in a file organisation `validate` requires one).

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
* When a page ends (end of page, a new page information segment, the end of the input) the
  results of that page are released: a segment may refer only to segments of its own page
  or global ones (7.3.2, `validate`'s `refPage`). Global results stay until retention
  releases them.
* **Retained memory** (Plan.md §3 rule 3): the packed bytes of the stored bitmaps are
  summed (`State.retained`); before a result is stored, the sum with it **and the open
  page's buffer** is checked against `Limits.maxRetainedBytes` (`limitExceeded
  .retainedBytes`, stage `page`, offset = the segment's data start). A dictionary counts
  the packed bytes of its exported symbols and of its retained contexts
  (`SymbolDictionary.bytes`; a symbol re-exported by a later dictionary is shared but
  counted again: an over-estimate); a pattern dictionary the packed bytes of its patterns
  (`PatternDictionary.bytes`). Code tables are not counted: each is bounded by
  `Limits.maxHuffmanLines` (its lookup table by 2¹² entries) and their number by
  `Limits.maxSegments`.

**One page at a time.** Segments of a page are applied to the page opened by its page
information segment. T.88 does not forbid interleaving the segments of two pages, but no
source decoder supports it (jbig2dec keeps one current page). A region, end of stripe or
end of page segment whose page is not the page currently open is `unsupported`, stage
`page`, offset = its header start, `a` = its page number, `b` = the open page's number (0
when none is open) — a gap for 7.2 to close (keep several pages open) if a real stream
needs it.

**Decoded bytes** (Plan.md §3 rule 3, `Limits.maxDecodedBytes`, §9): the packed size of
every emitted page (`strideOf width × height`) is summed in `Nat`. For a page of known
height the sum including the new page is checked **before** its buffer is allocated; every
page's actual size is checked again when it is emitted (that is the check for a page of
unknown height, whose buffer growth is bounded by `maxPageSide`/`maxPageArea` meanwhile).
Excess: `limitExceeded .decodedBytes`, stage `page`, offset of the segment's data, `a` =
the total, `b` = the bound.

**Errors** are data (Plan.md §3 rule 6). Offsets are positions in the buffer the segment
came from (`Segment.source`): the data offset for the page make-up errors of
`JBIG2/Page.lean` and the decoders' own offsets otherwise.

**Termination.** `walk` is structurally recursive on the list of nodes; every stage it
calls is total. No fuel.

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
The control procedure follows 7.1 and clause 8 as described by SerenityOS `JBIG2Loader.cpp`
(`decode_data`) and jbig2dec `jbig2.c`/`jbig2_segment.c`/`jbig2_page.c`
(`jbig2_data_in`, `jbig2_parse_segment`, `jbig2_page_info`, `jbig2_complete_page`) at the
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

/-- Options of the control procedure. The defaults are the strict decoder. -/
structure DecodeOptions where
  /-- Options of the structure check (`validate`, task 1.6). -/
  graph : Options := {}
  /-- Combine a region with its own operator even when the page does not allow overriding
  (jbig2dec; `PageState.placeRegion`). -/
  lenientOp : Bool := false
  /-- Skip the operator and geometry rules of 7.4.7.5 for refinement region segments (a
  refinement of the page area must use REPLACE; a refinement of a region must have its
  size, location and operator; jbig2dec checks neither; `decodeRefineSegment`). -/
  lenientRefine : Bool := false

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

/-- The state of the control procedure between two segments: the page currently open (its
number and page state), the pages emitted so far, the packed bytes of those pages, and the
store of retained results with its size. -/
structure State where
  /-- The page currently open: its number and state. -/
  cur : Option (Nat × PageState) := none
  /-- The pages emitted so far, in order. -/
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
bytes with it and the open page's buffer are checked against `Limits.maxRetainedBytes`
first (`limitExceeded .retainedBytes`, stage `page`, at `offset`). -/
def put (L : Limits) (st : State) (i p : Nat) (s : Stored) (keep : Bool) (offset : Nat) :
    Except Error State := do
  if !keep then return st
  let pageBytes := match st.cur with
    | some (_, ps) => ps.bitmap.data.size
    | none => 0
  L.check .retainedBytes (st.retained + s.bytes + pageBytes) .page offset
  let st := st.release i
  pure { st with store := st.store.insert i (p, s), retained := st.retained + s.bytes }

end State

/-- Finishes the open page, if any (`PageState.finish`, errors at `offset`), checks the
decoded-bytes total, emits it and releases its stored results. -/
def emit (L : Limits) (st : State) (offset : Nat) : Except Error State :=
  match st.cur with
  | none => .ok st
  | some (n, ps) => do
    let b ← ps.finish offset
    let total := st.decoded + packedBytes b.width b.height
    L.check .decodedBytes total .page offset
    let page : Page :=
      { number := n, info := ps.info, bitmap := b, defaultPixel := ps.defaultPixel }
    let st' : State := { st with cur := none, decoded := total, pages := st.pages.push page }
    pure (st'.releasePage n)

/-- The page number of a node (0 for a global node; `validate` gives every region, end of
stripe and end of page segment a page). -/
def pageOf (n : Node) : Nat :=
  match n.assoc with
  | .page p => p
  | .global => 0

/-- The open page's state when the node belongs to it; otherwise `unsupported` (module
doc: one page at a time). -/
def openPage (st : State) (n : Node) : Except Error PageState :=
  match st.cur with
  | some (p, ps) =>
    if pageOf n = p then .ok ps
    else .error (Error.unsupported .page n.seg.headerStart (pageOf n) p)
  | none => .error (Error.unsupported .page n.seg.headerStart (pageOf n) 0)

/-- Whether node `n`'s own result must be stored (its retention bit, or `deadRefs`). -/
def keeps (opt : DecodeOptions) (n : Node) : Bool :=
  n.seg.header.retainSelf || opt.graph.deadRefs

/-- The reference of a refinement node (7.4.7.4; module doc): the stored region of its one
referred node (`malformed`, stage `segment`, `a` = its number, `b` = the referred number,
when none is stored), or the page buffer `page` when it refers to nothing. -/
def refineReference (st : State) (n : Node) (page : Bitmap) : Except Error RefineReference :=
  match n.refs with
  | [] => .ok (.page page)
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
def step (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State) (i : Nat) (n : Node) :
    Except Error Next := do
  let r ← inp.dataReader n.seg
  let off := n.seg.dataStart
  match n.type with
  | .pageInfo =>
    let (pi, _) ← parsePageInfo L (r.withStage .page)
    let st ← emit L st off
    if pi.height ≠ unknownPageHeight then
      L.check .decodedBytes (st.decoded + packedBytes pi.width pi.height) .page off
    let ps ← PageState.new L pi off
    pure (.cont { st with cur := some (pageOf n, ps) })
  | .immediateGeneric | .immediateLosslessGeneric =>
    let ps ← openPage st n
    let (ri, b) ← decodeGenericSegment L r n.seg.header.dataLength.isNone
    let ps ← ps.placeRegion ri b off opt.lenientOp
    pure (.cont { st with cur := some (pageOf n, ps) })
  | .intermediateGeneric =>
    let _ ← openPage st n
    let (ri, b) ← decodeGenericSegment L r n.seg.header.dataLength.isNone
    pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
  | .intermediateRefine | .immediateRefine | .immediateLosslessRefine =>
    let ps ← openPage st n
    let ref ← refineReference st n ps.bitmap
    let (ri, b) ← decodeRefineSegment L r ref opt.lenientRefine
    -- the referred intermediate region is consumed (7.3.1: referred to only once)
    let st := match n.refs with
      | j :: _ => st.release j
      | [] => st
    if n.type == .intermediateRefine then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← ps.placeRegion ri b off (opt.lenientOp || n.refs.isEmpty)
      pure (.cont { st with cur := some (pageOf n, ps) })
  | .symbolDict =>
    let refs ← referredInputs st n
    let d ← decodeSymbolSegment L r refs
    pure (.cont (← st.put L i (pageOf n) (.dict d) (keeps opt n) off))
  | .intermediateText | .immediateText | .immediateLosslessText =>
    let ps ← openPage st n
    let refs ← referredInputs st n
    let (ri, b) ← decodeTextSegment L r refs
    if n.type == .intermediateText then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← ps.placeRegion ri b off opt.lenientOp
      pure (.cont { st with cur := some (pageOf n, ps) })
  | .patternDict =>
    let d ← decodePatternDictSegment L r
    pure (.cont (← st.put L i (pageOf n) (.patterns d) (keeps opt n) off))
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone =>
    let ps ← openPage st n
    let pd ← referredPatterns st n
    let (ri, b) ← decodeHalftoneSegment L r pd
    if n.type == .intermediateHalftone then
      pure (.cont (← st.put L i (pageOf n) (.region ri b) (keeps opt n) off))
    else
      let ps ← ps.placeRegion ri b off opt.lenientOp
      pure (.cont { st with cur := some (pageOf n, ps) })
  | .tables =>
    let (t, ft, _) ← Huffman.parseCodeTable L r
    pure (.cont (← st.put L i (pageOf n) (.table t ft) (keeps opt n) off))
  | .endOfStripe =>
    let ps ← openPage st n
    let (e, _) ← parseEndOfStripe (r.withStage .page)
    let ps ← ps.endOfStripe e.endRow off
    pure (.cont { st with cur := some (pageOf n, ps) })
  | .endOfPage =>
    let _ ← openPage st n
    let _ ← parseEndOfPage (r.withStage .page)
    pure (.cont (← emit L st off))
  | .endOfFile =>
    let _ ← parseEndOfFile r
    pure (.stop st)
  | .profiles =>
    let _ ← parseProfiles r
    pure (.cont st)
  | .extension =>
    let _ ← parseExtension r
    pure (.cont st)
  | t => throw (Error.unsupported .segment n.seg.headerStart t.toCode n.number)

/-- The pass over the nodes in stream order, `i` the index of the first (structural
recursion on the list). After each node its referred segments are released as their
retention bits say (`releaseReferred`). -/
def walk (L : Limits) (opt : DecodeOptions) (inp : Input) : List Node → Nat → State →
    Except Error State
  | [], _, st => .ok st
  | n :: rest, i, st =>
    match step L opt inp st i n with
    | .error e => .error e
    | .ok (.stop st') => .ok st'
    | .ok (.cont st') => walk L opt inp rest (i + 1) (releaseReferred opt st' n)

end Control

/-- The control procedure of T.88 7.1 over a validated `Structure` whose segments come from
the buffers `inp` (module doc): walks the nodes in stream order and returns the pages in
the order they end. Reused by the embedded entry point (task 7.1). -/
def decodeStructure (L : Limits) (opt : DecodeOptions) (inp : Input) (s : Structure) :
    Except Error (Array Page) := do
  let st ← Control.walk L opt inp s.nodes.toList 0 {}
  let st ← Control.emit L st 0
  pure st.pages

/-- Decodes a JBIG2 file (sequential or random-access organisation, T.88 Annex D.1, D.2):
`parseFile`, `validate`, then the control procedure `decodeStructure` (module doc). Returns
the pages in stream order. The colour palette segment (54) is `unsupported` (module doc). -/
def decodeFile (L : Limits) (bytes : ByteArray) (opt : DecodeOptions := {}) :
    Except Error (Array Page) := do
  let pf ← parseFile L bytes
  let s ← validate L pf opt.graph
  decodeStructure L opt { main := bytes } s

end JBIG2
