import JBIG2.Structure
import JBIG2.Page
import JBIG2.GenericSegment

/-!
# The control procedure: stream → pages (Plan.md §3, §5.2 "Segments and pages", §9; T.88 7.1, clause 8; task 3.10)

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
* **End of stripe** (50, 7.4.10): `parseEndOfStripe`, `PageState.endOfStripe`.
* **End of page** (49, 7.4.9): `parseEndOfPage`; the page is finished (`PageState.finish`,
  final height of a striped page of unknown height) and emitted.
* **End of file** (51, 7.4.11): `parseEndOfFile`; the pass stops (validation already
  rejects any segment after it).
* **Profiles** (52, 7.4.12) and **extension** (62, 7.4.14, comments 7.4.15): parsed
  (`parseProfiles`, `parseExtension`: exact lengths; a necessary unknown extension is
  `unsupported`) and otherwise ignored.
* **Every other type** — symbol dictionary (0), text regions (4, 6, 7), pattern dictionary
  (16), halftone regions (20, 22, 23), the **intermediate** generic region (36; task 4.7
  adds the store of intermediate regions), refinement regions (40, 42, 43), tables (53),
  colour palette (54): `Error.unsupported`, stage `segment`, offset = the segment's header
  start, `a` = the type code, `b` = the segment number. **These are phase gaps** (the
  ledger's tasks 4.7, 5.x, 6.x add them), not decisions: Plan.md §3 rule 5 (the fast decoder
  accepts exactly what the specification accepts) is about the fast and the spec decoder
  of one stage, and the spec control procedure (8.1) will have the same coverage as this
  one at each phase. (A reserved type cannot reach the pass: `validate` rejects it; it
  takes the same branch.)
* After the last node, a page still open is finished and emitted (an embedded stream has
  no end of page segment; in a file organisation `validate` requires one).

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

namespace Control

/-- The state of the control procedure between two segments: the page currently open (its
number and page state), the pages emitted so far and the packed bytes of those pages. -/
structure State where
  /-- The page currently open: its number and state. -/
  cur : Option (Nat × PageState) := none
  /-- The pages emitted so far, in order. -/
  pages : Array Page := #[]
  /-- The packed bytes of the emitted pages (`strideOf width × height` each). -/
  decoded : Nat := 0

/-- The packed size of a `w × h` bitmap in bytes. -/
def packedBytes (w h : Nat) : Nat := Bitmap.strideOf w * h

/-- Finishes the open page, if any (`PageState.finish`, errors at `offset`), checks the
decoded-bytes total and emits it. -/
def emit (L : Limits) (st : State) (offset : Nat) : Except Error State :=
  match st.cur with
  | none => .ok st
  | some (n, ps) => do
    let b ← ps.finish offset
    let total := st.decoded + packedBytes b.width b.height
    L.check .decodedBytes total .page offset
    pure { cur := none, decoded := total,
           pages := st.pages.push
             { number := n, info := ps.info, bitmap := b, defaultPixel := ps.defaultPixel } }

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

/-- The result of one step: go on with the new state, or stop (end of file). -/
inductive Next where
  /-- Continue with this state. -/
  | cont (st : State)
  /-- Stop after an end-of-file segment, with this state. -/
  | stop (st : State)

/-- One step of the control procedure (module doc): applies node `n` to the state. -/
def step (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State) (n : Node) :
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

/-- The pass over the nodes in stream order (structural recursion on the list). -/
def walk (L : Limits) (opt : DecodeOptions) (inp : Input) : List Node → State →
    Except Error State
  | [], st => .ok st
  | n :: rest, st =>
    match step L opt inp st n with
    | .error e => .error e
    | .ok (.stop st') => .ok st'
    | .ok (.cont st') => walk L opt inp rest st'

end Control

/-- The control procedure of T.88 7.1 over a validated `Structure` whose segments come from
the buffers `inp` (module doc): walks the nodes in stream order and returns the pages in
the order they end. Reused by the embedded entry point (task 7.1). -/
def decodeStructure (L : Limits) (opt : DecodeOptions) (inp : Input) (s : Structure) :
    Except Error (Array Page) := do
  let st ← Control.walk L opt inp s.nodes.toList {}
  let st ← Control.emit L st 0
  pure st.pages

/-- Decodes a JBIG2 file (sequential or random-access organisation, T.88 Annex D.1, D.2):
`parseFile`, `validate`, then the control procedure `decodeStructure` (module doc). Returns
the pages in stream order. Segment types this phase does not decode yet are
`unsupported` (module doc). -/
def decodeFile (L : Limits) (bytes : ByteArray) (opt : DecodeOptions := {}) :
    Except Error (Array Page) := do
  let pf ← parseFile L bytes
  let s ← validate L pf opt.graph
  decodeStructure L opt { main := bytes } s

end JBIG2
