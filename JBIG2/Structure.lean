import Std.Data.HashMap
import Std.Data.HashSet
import JBIG2.File

/-!
# Structure validation: the segment graph, checked once before decoding (Plan.md §3 "Structure" stage, §5.2 "Segments and pages"; T.88 7.1, 7.2.4, 7.2.5, 7.3.1, 7.3.2, 7.4.9; task 1.6)

`validate L pf` takes the segments of a parsed stream (`ParsedFile`, task 1.3) and either
returns a `Structure` or an `Error` of stage `segmentGraph`. It runs **once, before any
decoding** (Plan.md §5.2): afterwards the control procedure (tasks 3.10, 7.2) and the spec
control procedure (8.1) need no reference or page check of their own.

Clause numbers are those of T.88 (08/2018) as quoted by secondary sources — the T.88 text was
not available when this was written (`docs/standard.md` §1). The rules of 7.3.1 and 7.3.2
are quoted verbatim in comments of SerenityOS `JBIG2Loader.cpp` ([S],
`validate_segment_header_references`, `validate_segment_header_page_associations`,
`validate_segment_header_retention_flags`, `validate_segment_order`, `scan_for_page_size`,
`scan_for_page_numbers`) at the commit pinned in `docs/standard.md` §1.2; jbig2dec
`jbig2_segment.c`/`jbig2_page.c` ([J]) checks almost none of them (it warns and goes on).
See `docs/audit/syntax.md` and `docs/audit/file.md` for the subsequent primary-text review.

## The result

The validator uses the supplied segment order. Standalone files supply header order.
For D.3 the public decoders pass `pf.orderEmbedded` after `parseEmbedded` reads globals
then main. This puts both buffers in segment-number order (7.1) while keeping each
segment's source and offsets. Direct callers of `validate` must supply that order too.

A `Structure` is the array of segments in validation order, each a `Node` with
its `Segment`, its resolved page association (`PageAssoc`: `global` for page 0, `page p`
otherwise; an end-of-file segment is always `global`), its referred-to segments as **indices
into the array** and the index of its page's page information segment. The invariant
`Structure.valid` says that every referred-to index is **strictly smaller** than the
referring index and names a segment of a type that 7.3.1 allows (`mayRefer`), and that the
page information index is at most the node's own and names a page information segment.
`Structure.refsFin` gives the references as `List (Fin i)`, so any recursion of the control
procedure along references terminates structurally (`Structure.depth` is an example
accepted by Lean without fuel). `validate_segs` proves the nodes carry exactly the input's
segments, in order.

## Rules (each failure is a `Rule`; `Violation.toError` maps it to an `Error`)

Per segment, in validation order:

* `reservedType` — a type code outside 7.3's list (1.2 keeps it as `SegmentType.reserved`).
* `afterEndOfFile` — a segment after EOF in validation order. Parsing stops at EOF
  in each physical buffer. An embedded segment from the other buffer can sort after it.
* `duplicateNumber` — a segment number seen before (SerenityOS rejects; numbers identify
  segments, 7.2.2). `outOfOrder` — in the sequential and random-access organisations, numbers
  must increase (7.1, quoted by [S]: "the segments must appear in the file in increasing
  order of their segment numbers. However, in the embedded organization (see D.3), this is
  not the case"; gaps are allowed).
* `refNotSmaller` — a referred-to number not smaller than the segment's own (7.2.5).
  `refMissing` — a referred-to number that names no **earlier** segment in validation order
  (random-access order equals header order, 1.3).
* `refType` — the referred type is not allowed for the referring type (7.3.1, `mayRefer`):
  symbol dictionary → symbol dictionaries and tables; text region (4, 6, 7) → symbol
  dictionaries, tables, colour palettes; pattern dictionary → nothing; halftone region
  (20, 22, 23) → a pattern dictionary; generic region (36, 38, 39) → colour palettes;
  refinement region (40, 42, 43) → an intermediate region (4, 20, 36, 40); page
  information, end of page, end of stripe, end of file, profiles, tables, colour palette →
  nothing; extension → anything ("unless the extension segment's type imposes some
  restriction"; none is known). `refColour` (kind `unsupported`) — a reference to a colour
  palette: 7.3.1 allows it only when the region has COLEXTFLAG = 1, which is out of scope
  (Plan.md §1; 1.4 refuses COLEXTFLAG = 1 as `unsupported` too).
* `refCount` — symbol dictionary: at most 4 tables; text region: at most 8 tables; halftone
  region: exactly one reference; intermediate refinement (40): exactly one; immediate
  refinement (42, 43): zero or one (7.3.1).
* `intermediateReused` — an intermediate region referred to by a second non-extension
  segment (7.3.1).
* `deadReference` — the retention flags (7.2.4, quoted by [S]): "If the retain bit for this
  segment value is 0, then no segment may refer to this segment. If the retain bit for the
  first referred-to segment value is 0, then no segment after this one may refer to the first
  segment that this segment refers to". Real streams break it (`Options.deadRefs`).
* `pageMissing` — a region, page information, end of page or end of stripe segment with page
  association 0 (7.3.2). `eofPage` — an end-of-file segment with a page association (7.3.2
  forbids it; the Power JBIG2 conformance streams `042_*`/`amb_*` do it, so it is tolerated
  by default, `Options.eofPage`, and such a segment's association resolves to `global`).
  `globalsPage` — a segment of a PDF globals stream with a page association (ISO 32000-1
  §7.4.7: `/JBIG2Globals` holds the page-0 segments).
* `refPage` — a page-0 segment refers to a segment of a page, or a segment of page `p` refers
  to a segment of a page other than `p` (7.3.2).
* `noPageInfo` — a region, end of stripe or end of page segment whose page has no earlier
  page information segment (8.2: a page starts with its page information; [S] "EndOfStripe
  before PageInformation", jbig2dec "page info possibly missing"). `duplicatePageInfo` — a
  second page information segment for one page ([S] "Multiple PageInformation segments").
  `afterEndOfPage` — a segment of page `p` after the end of page segment of `p` (7.4.9 "each
  page must have exactly one end of page segment"; [S] "Found segment after EndOfPage").
* `pageLimit` (kind `limitExceeded .pages`) — more pages (page information segments) than
  `Limits.maxPages`.

After the last segment:

* `missingEndOfPage` — sequential and random-access organisations: a page without an end of
  page segment (7.4.9, [S] "Missing EndOfPage segment"). ISO 32000-1 §7.4.7 requires PDF
  producers to omit the file header, end-of-page segments and end-of-file segment.
  Both decoder presets tolerate end-of-page and end-of-file segments in embedded
  data, subject to the normal graph and payload checks.
* `pageCount` — a file header page count that differs from the number of page information
  segments ([S] `scan_for_page_numbers`, which counts distinct non-zero associations).
* `trailingBytes` — bytes after an end-of-file segment (`ParsedFile.trailing`,
  `globalsTrailing`; jbig2dec warns "garbage beyond end of file", hayro accepts them only in
  lenient mode).

**Not checked here, and why.** Total segments against `Limits.maxSegments`: checked while
reading (1.3, `parseFile_count`). Referred-to segments per segment against
`Limits.maxReferredSegments`: checked while reading the header (1.2). There is no `Limits`
field for the total number of references; it is at most `maxSegments ×
maxReferredSegments` and the check here is linear in it (hash lookups). Declared sizes: page
information sizes are checked by 1.4 (`parsePageInfo`, or at page make-up for unknown
heights) and region sizes by the region stages (`checkBitmapSize`); nothing here decodes
segment data, so no further declared size is available. Page striping and end-of-stripe
rows, end of stripe on a non-striped page, a page whose height is unknown ending without an
end of stripe: they need the page information data — page make-up (3.9). Whether an
embedded stream holds exactly one page (PDF): `embeddedPage` in `JBIG2/Decode.lean`.
A reference listed twice by one segment: no source rejects it (an intermediate region listed twice is `intermediateReused`).

**Errors** (Plan.md §3 rule 6): stage `segmentGraph`; offset = the header start of the
offending segment in its own buffer (0 for the file-level rules `pageCount` and
`trailingBytes`); `a` = its segment number; `b` = the referred-to number (`refNotSmaller`,
`refMissing`, `refType`, `refColour`, `refPage`, `intermediateReused`, `deadReference`),
the type code (`reservedType`), the page number (page rules), or the count (`refCount`,
`pageCount`: declared vs found as `a`/`b`); `pageLimit` follows the `limitExceeded`
convention (`a` requested, `b` bound). `validateV` returns the `Violation` with its `Rule`
for tests and triage.

**Termination.** One structurally recursive pass over the list of segments
(`loop`), and structural recursion over each segment's reference list; lookups use hash
maps keyed by segment and page numbers.
-/

namespace JBIG2

/-! ## The reference table of 7.3.1 -/

namespace SegmentType

/-- Region segments (7.3): text, halftone, generic and refinement regions, of every kind. -/
def isRegion : SegmentType → Bool
  | .intermediateText | .immediateText | .immediateLosslessText
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone
  | .intermediateGeneric | .immediateGeneric | .immediateLosslessGeneric
  | .intermediateRefine | .immediateRefine | .immediateLosslessRefine => true
  | _ => false

/-- Intermediate region segments (types 4, 20, 36, 40): their result is kept for one
refinement instead of being drawn on the page. -/
def isIntermediateRegion : SegmentType → Bool
  | .intermediateText | .intermediateHalftone | .intermediateGeneric
  | .intermediateRefine => true
  | _ => false

/-- Text region segments (types 4, 6, 7). -/
def isText : SegmentType → Bool
  | .intermediateText | .immediateText | .immediateLosslessText => true
  | _ => false

/-- Halftone region segments (types 20, 22, 23). -/
def isHalftone : SegmentType → Bool
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone => true
  | _ => false

/-- Generic region segments (types 36, 38, 39). -/
def isGeneric : SegmentType → Bool
  | .intermediateGeneric | .immediateGeneric | .immediateLosslessGeneric => true
  | _ => false

/-- Segment types that must be associated with a page (7.3.2): region segments, page
information, end of page, end of stripe. -/
def needsPage (t : SegmentType) : Bool :=
  t.isRegion || t == .pageInfo || t == .endOfPage || t == .endOfStripe

/-- Segment types that need an earlier page information segment of their page: region
segments, end of stripe, end of page (8.2). -/
def needsPageInfo (t : SegmentType) : Bool :=
  t.isRegion || t == .endOfPage || t == .endOfStripe

end SegmentType

/-- Whether a segment of type `t` may refer to a segment of type `u` (T.88 7.3.1, quoted by
SerenityOS `validate_segment_header_references`; module doc). Counts are checked
separately (`refCountOk`). -/
def mayRefer (t u : SegmentType) : Bool :=
  match t with
  | .symbolDict => u == .symbolDict || u == .tables
  | .intermediateText | .immediateText | .immediateLosslessText =>
    u == .symbolDict || u == .tables || u == .colourPalette
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone =>
    u == .patternDict
  | .intermediateGeneric | .immediateGeneric | .immediateLosslessGeneric =>
    u == .colourPalette
  | .intermediateRefine | .immediateRefine | .immediateLosslessRefine =>
    u.isIntermediateRegion
  | .extension => true
  | _ => false

/-- The reference counts of 7.3.1, given the referring type and the referred types: a
symbol dictionary refers to at most 4 tables, a text region to at most 8; a halftone region
refers to exactly one segment, an intermediate refinement region to exactly one, an
immediate refinement region to at most one. -/
def refCountOk (t : SegmentType) (us : List SegmentType) : Bool :=
  let tables := (us.filter (· == .tables)).length
  match t with
  | .symbolDict => tables ≤ 4
  | .intermediateText | .immediateText | .immediateLosslessText => tables ≤ 8
  | .intermediateHalftone | .immediateHalftone | .immediateLosslessHalftone => us.length == 1
  | .intermediateRefine => us.length == 1
  | .immediateRefine | .immediateLosslessRefine => us.length ≤ 1
  | _ => true

/-! ## The result -/

/-- A resolved page association (7.2.6, 7.3.2): `global` for page 0 (every segment of a PDF
globals stream, shared dictionaries and tables, end of file), `page p` for `p ≠ 0`. -/
inductive PageAssoc where
  /-- Not associated with a page (page association 0, or an end-of-file segment). -/
  | global
  /-- Associated with page `p` (`p ≠ 0`). -/
  | page (p : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- One segment of a `Structure`: the segment, its resolved page, its referred-to segments as
indices into `Structure.nodes` (each smaller than this node's own index, `Structure.valid`)
and the index of its page's page information segment (`none` for global segments and for
segments that precede their page's page information, which only non-region types may). -/
structure Node where
  /-- The segment (header, source buffer, data range), as returned by 1.3. -/
  seg : Segment
  /-- The resolved page association. -/
  assoc : PageAssoc
  /-- Indices of the referred-to segments, in header order (7.2.5). -/
  refs : List Nat
  /-- Index of the page information segment of this node's page (its own index for a page
  information segment). -/
  pageInfo : Option Nat
  deriving Repr, Inhabited

namespace Node

/-- The segment type. -/
def type (n : Node) : SegmentType := n.seg.header.type

/-- The segment number. -/
def number (n : Node) : Nat := n.seg.header.number

end Node

/-- Every referred-to index of node `i` is smaller than `i` and names a segment whose type
node `i` may refer to (7.3.1). -/
def RefsOk (a : Array Node) : Prop :=
  ∀ (i : Nat) (hi : i < a.size), ∀ r ∈ a[i].refs,
    ∃ hr : r < i, mayRefer a[i].type (a[r]'(Nat.lt_trans hr hi)).type = true

/-- The page information index of node `i` is at most `i` and names a page information
segment. -/
def PageInfoOk (a : Array Node) : Prop :=
  ∀ (i : Nat) (hi : i < a.size) (j : Nat), a[i].pageInfo = some j →
    ∃ hj : j ≤ i, (a[j]'(Nat.lt_of_le_of_lt hj hi)).type = .pageInfo

/-- The invariant of a `Structure`'s node array. -/
def Valid (a : Array Node) : Prop := RefsOk a ∧ PageInfoOk a

/-- A validated segment graph (module doc). The control procedure walks `nodes` in order;
`refsFin` gives each node's references as indices of type `Fin i`. -/
structure Structure where
  /-- The file header (`none` for the embedded organisation). -/
  header : Option FileHeader
  /-- The segments in validation order, with their original buffer offsets. -/
  nodes : Array Node
  /-- Indices of the page information segments, in validation order (one per page). -/
  pages : Array Nat
  /-- References point backwards to allowed types; page information indices are valid. -/
  valid : Valid nodes

namespace Structure

/-- Every referred-to index is smaller than the referring index. -/
theorem ref_lt (s : Structure) {i : Nat} (hi : i < s.nodes.size) {r : Nat}
    (hr : r ∈ s.nodes[i].refs) : r < i := by
  obtain ⟨h, -⟩ := s.valid.1 i hi r hr
  exact h

/-- Every referred-to index is within the node array. -/
theorem ref_lt_size (s : Structure) {i : Nat} (hi : i < s.nodes.size) {r : Nat}
    (hr : r ∈ s.nodes[i].refs) : r < s.nodes.size :=
  Nat.lt_trans (s.ref_lt hi hr) hi

/-- Every referred-to segment has a type the referring segment may refer to (7.3.1). -/
theorem ref_allowed (s : Structure) {i : Nat} (hi : i < s.nodes.size) {r : Nat}
    (hr : r ∈ s.nodes[i].refs) :
    mayRefer s.nodes[i].type (s.nodes[r]'(s.ref_lt_size hi hr)).type = true := by
  obtain ⟨_, h⟩ := s.valid.1 i hi r hr
  exact h

/-- The page information index of a node is at most its own index. -/
theorem pageInfo_le (s : Structure) {i : Nat} (hi : i < s.nodes.size) {j : Nat}
    (hj : s.nodes[i].pageInfo = some j) : j ≤ i := by
  obtain ⟨h, -⟩ := s.valid.2 i hi j hj
  exact h

/-- The page information index of a node names a page information segment. -/
theorem pageInfo_type (s : Structure) {i : Nat} (hi : i < s.nodes.size) {j : Nat}
    (hj : s.nodes[i].pageInfo = some j) :
    (s.nodes[j]'(Nat.lt_of_le_of_lt (s.pageInfo_le hi hj) hi)).type = .pageInfo := by
  obtain ⟨_, h⟩ := s.valid.2 i hi j hj
  exact h

/-- The references of node `i` as indices of type `Fin i` (strictly earlier nodes). -/
def refsFin (s : Structure) (i : Nat) (hi : i < s.nodes.size) : List (Fin i) :=
  s.nodes[i].refs.attach.map fun r => ⟨r.1, s.ref_lt hi r.2⟩

/-- `refsFin` lists exactly the node's references. -/
theorem mem_refsFin (s : Structure) {i : Nat} (hi : i < s.nodes.size) (j : Fin i) :
    j ∈ s.refsFin i hi ↔ j.val ∈ s.nodes[i].refs := by
  simp only [refsFin, List.mem_map, List.mem_attach, true_and]
  constructor
  · rintro ⟨⟨r, hr⟩, rfl⟩
    exact hr
  · intro h
    exact ⟨⟨j.val, h⟩, rfl⟩

/-- The values of `refsFin` are the node's references, in order. -/
theorem refsFin_val (s : Structure) {i : Nat} (hi : i < s.nodes.size) :
    (s.refsFin i hi).map Fin.val = s.nodes[i].refs := by
  simp [refsFin, List.map_attach_eq_pmap, List.map_pmap, List.pmap_eq_map]

/-- The length of the longest chain of references starting at node `i` (0 for a node that
refers to nothing). An example of recursion along references: Lean accepts it by the
decreasing index, with no fuel (Plan.md §3 rule 2). Exponential without memoisation — for
tests and proofs, not for decoding. -/
def depth (s : Structure) (i : Nat) (hi : i < s.nodes.size) : Nat :=
  (s.refsFin i hi).attach.foldl
    (fun acc j => max acc (depth s j.1.val (Nat.lt_trans j.1.isLt hi) + 1)) 0
termination_by i
decreasing_by exact j.1.isLt

end Structure

/-! ## Violations -/

/-- The rule a stream breaks (module doc). -/
inductive Rule where
  /-- A reserved segment type (7.3). -/
  | reservedType
  /-- A segment after an end-of-file segment. -/
  | afterEndOfFile
  /-- A segment number used twice. -/
  | duplicateNumber
  /-- Segment numbers not increasing in a sequential or random-access file (7.1). -/
  | outOfOrder
  /-- A referred-to number not smaller than the referring number (7.2.5). -/
  | refNotSmaller
  /-- A referred-to number naming no earlier segment. -/
  | refMissing
  /-- A referred-to type not allowed for the referring type (7.3.1). -/
  | refType
  /-- A reference to a colour palette (COLEXTFLAG, out of scope): `unsupported`. -/
  | refColour
  /-- Wrong number of references or tables (7.3.1). -/
  | refCount
  /-- An intermediate region referred to by two non-extension segments (7.3.1). -/
  | intermediateReused
  /-- A reference to a segment that is no longer retained (7.2.4). -/
  | deadReference
  /-- A region, page information, end of page or end of stripe segment of page 0 (7.3.2). -/
  | pageMissing
  /-- An end-of-file segment associated with a page (7.3.2). -/
  | eofPage
  /-- A globals-stream segment associated with a page (ISO 32000-1 §7.4.7). -/
  | globalsPage
  /-- A reference across pages, or from page 0 to a page (7.3.2). -/
  | refPage
  /-- A region, end of stripe or end of page before its page's page information. -/
  | noPageInfo
  /-- A second page information segment for one page. -/
  | duplicatePageInfo
  /-- A segment of a page after that page's end of page segment (7.4.9). -/
  | afterEndOfPage
  /-- A page without an end of page segment in a file organisation (7.4.9). -/
  | missingEndOfPage
  /-- The file header's page count differs from the number of pages (D.4.3). -/
  | pageCount
  /-- Bytes after an end-of-file segment. -/
  | trailingBytes
  /-- More pages than `Limits.maxPages`: `limitExceeded .pages`. -/
  | pageLimit
  deriving Repr, DecidableEq, Inhabited

/-- A rule violation: the rule, the offset of the offending segment's header and two detail
numbers (module doc). -/
structure Violation where
  /-- The rule broken. -/
  rule : Rule
  /-- Header start of the offending segment (0 for file-level rules). -/
  offset : Nat
  /-- The segment number (or a requested count). -/
  a : Nat
  /-- A second number: referred-to number, page, type code, count or bound. -/
  b : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The `Error` of a violation (stage `segmentGraph`): `unsupported` for `refColour`,
`limitExceeded .pages` for `pageLimit`, `malformed` otherwise. -/
def Violation.toError (v : Violation) : Error :=
  match v.rule with
  | .refColour => Error.unsupported .segmentGraph v.offset v.a v.b
  | .pageLimit => Error.limitExceeded .pages .segmentGraph v.offset v.a v.b
  | _ => Error.malformed .segmentGraph v.offset v.a v.b

/-- Tolerances for rules that real streams break (all `false` = strict, except `eofPage`).
Task 7.4 decides the final set. -/
structure Options where
  /-- Accept an end-of-file segment with a page association (the Power JBIG2 conformance
  streams do it; 7.3.2 forbids it). Its association resolves to `global`. -/
  eofPage : Bool := true
  /-- Accept references to segments whose retention has ended (7.2.4). -/
  deadRefs : Bool := false
  deriving Repr, Inhabited

/-! ## The validator -/

/-- What the pass remembers besides the nodes. -/
structure Aux where
  /-- Segment number → node index. -/
  byNumber : Std.HashMap Nat Nat := ∅
  /-- Page number → index of its page information segment. -/
  pageInfos : Std.HashMap Nat Nat := ∅
  /-- Pages whose end of page segment has been seen. -/
  ended : Std.HashSet Nat := ∅
  /-- Intermediate regions already referred to by a non-extension segment (indices). -/
  usedInter : Std.HashSet Nat := ∅
  /-- Segments no longer retained (indices, 7.2.4). -/
  dead : Std.HashSet Nat := ∅
  /-- Indices of page information segments, in order. -/
  pages : Array Nat := #[]
  /-- The number of the previous segment. -/
  last : Option Nat := none
  /-- An end-of-file segment has been seen. -/
  sawEof : Bool := false

/-- What a new node must satisfy relative to the nodes before it (`valid_push`). -/
def NodeOk (a : Array Node) (n : Node) : Prop :=
  (∀ r ∈ n.refs, ∃ hr : r < a.size, mayRefer n.type a[r].type = true) ∧
  (∀ j, n.pageInfo = some j →
    (j = a.size ∧ n.type = .pageInfo) ∨ ∃ hj : j < a.size, a[j].type = .pageInfo)

/-- Pushing a node that satisfies `NodeOk` keeps the array valid. -/
theorem valid_push {a : Array Node} {n : Node} (ha : Valid a) (hn : NodeOk a n) :
    Valid (a.push n) := by
  constructor
  · intro i hi r hr
    rw [Array.size_push] at hi
    by_cases hlt : i < a.size
    · rw [Array.getElem_push_lt hlt] at hr ⊢
      obtain ⟨h1, h2⟩ := ha.1 i hlt r hr
      refine ⟨h1, ?_⟩
      rw [Array.getElem_push_lt (Nat.lt_trans h1 hlt)]
      exact h2
    · have hi' : i = a.size := by omega
      subst hi'
      rw [Array.getElem_push_eq] at hr ⊢
      obtain ⟨h1, h2⟩ := hn.1 r hr
      refine ⟨h1, ?_⟩
      rw [Array.getElem_push_lt h1]
      exact h2
  · intro i hi j hj
    rw [Array.size_push] at hi
    by_cases hlt : i < a.size
    · simp only [Array.getElem_push_lt hlt] at hj
      obtain ⟨h1, h2⟩ := ha.2 i hlt j hj
      refine ⟨h1, ?_⟩
      rw [Array.getElem_push_lt (Nat.lt_of_le_of_lt h1 hlt)]
      exact h2
    · have hi' : i = a.size := by omega
      subst hi'
      simp only [Array.getElem_push_eq] at hj
      rcases hn.2 j hj with ⟨rfl, ht⟩ | ⟨h1, h2⟩
      · exact ⟨Nat.le_refl _, by rw [Array.getElem_push_eq]; exact ht⟩
      · refine ⟨Nat.le_of_lt h1, ?_⟩
        rw [Array.getElem_push_lt h1]
        exact h2

/-- The empty array is valid. -/
theorem valid_empty : Valid (#[] : Array Node) :=
  ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- A violation at segment `s` (offset its header start, `a` its number). -/
def viol (s : Segment) (r : Rule) (b : Nat := 0) : Violation :=
  { rule := r, offset := s.headerStart, a := s.header.number, b }

/-- Fails with `v` unless `c` holds. -/
def need (c : Bool) (v : Violation) : Except Violation Unit :=
  if c then .ok () else .error v

/-- Resolves referred-to numbers to indices of earlier nodes: each must be smaller than the
segment's own number (7.2.5), name an earlier segment (`byNumber`), not be a colour palette (`refColour`, out
of scope) and have an allowed type (7.3.1). The result carries the proof `NodeOk` needs. -/
def resolveRefs (nodes : Array Node) (byNumber : Std.HashMap Nat Nat) (s : Segment) :
    (ms : List Nat) → Except Violation
      { l : List Nat // ∀ r ∈ l, ∃ hr : r < nodes.size,
          mayRefer s.header.type nodes[r].type = true }
  | [] => .ok ⟨[], by simp⟩
  | m :: ms =>
    if m < s.header.number then
      match byNumber.get? m with
      | none => .error (viol s .refMissing m)
      | some j =>
        if hj : j < nodes.size then
          if nodes[j].type == .colourPalette then .error (viol s .refColour m)
          else if ht : mayRefer s.header.type nodes[j].type = true then
            match resolveRefs nodes byNumber s ms with
            | .error e => .error e
            | .ok ⟨l, hl⟩ =>
              .ok ⟨j :: l, by
                intro r hr
                rcases List.mem_cons.mp hr with rfl | hr
                · exact ⟨hj, ht⟩
                · exact hl r hr⟩
          else .error (viol s .refType m)
        else .error (viol s .refMissing m)
    else .error (viol s .refNotSmaller m)

/-- The type of node `j` (`reserved 0` out of range, which never happens for resolved
references). -/
def typeAt (nodes : Array Node) (j : Nat) : SegmentType :=
  match nodes[j]? with
  | some n => n.type
  | none => .reserved 0

/-- The resolved association of node `j` (`global` out of range). -/
def assocAt (nodes : Array Node) (j : Nat) : PageAssoc :=
  match nodes[j]? with
  | some n => n.assoc
  | none => .global

/-- 7.3.2 for one reference: a page-0 segment refers only to page-0 segments; a segment of
page `p` refers only to page-0 segments and segments of page `p`. -/
def assocCompatible (own other : PageAssoc) : Bool :=
  match other with
  | .global => true
  | .page q => own == .page q

/-- Checks the page rule of 7.3.2 for every reference. -/
def checkRefPages (nodes : Array Node) (s : Segment) (own : PageAssoc) :
    List Nat → Except Violation Unit
  | [] => .ok ()
  | j :: js => do
    need (assocCompatible own (assocAt nodes j))
      (viol s .refPage ((nodes[j]?).map Node.number |>.getD 0))
    checkRefPages nodes s own js

/-- Checks and updates the set of intermediate regions already referred to by a
non-extension segment (7.3.1). -/
def checkInter (nodes : Array Node) (s : Segment) :
    Std.HashSet Nat → List Nat → Except Violation (Std.HashSet Nat)
  | used, [] => .ok used
  | used, j :: js =>
    if (typeAt nodes j).isIntermediateRegion then
      if used.contains j then
        .error (viol s .intermediateReused ((nodes[j]?).map Node.number |>.getD 0))
      else checkInter nodes s (used.insert j) js
    else checkInter nodes s used js

/-- Apply a single retention bit after validating the whole reference list.
Keeping a target cannot undo a release at another position. -/
def releaseIndex (dead : Std.HashSet Nat) (p : Nat × Bool) : Std.HashSet Nat :=
  if p.2 then dead else dead.insert p.1

/-- Check 7.2.4 against the set of dead segments at entry. Repeated uses in
this segment are allowed. Any zero retention bit bars the target from later
segments. Perform the updates in a second pass over the same list. -/
def checkDead (nodes : Array Node) (s : Segment) (tolerate : Bool)
    (dead : Std.HashSet Nat) (bits : List (Nat × Bool)) : Except Violation (Std.HashSet Nat) :=
  match bits.find? (fun p => dead.contains p.1 && !tolerate) with
  | some (j, _) => .error (viol s .deadReference ((nodes[j]?).map Node.number |>.getD 0))
  | none => .ok (bits.foldl releaseIndex dead)

/-- The resolved page association of a header (an end-of-file segment is always
`global`). -/
def resolveAssoc (h : SegmentHeader) : PageAssoc :=
  if h.type == .endOfFile || h.page == 0 then .global else .page h.page

/-- The page information index of a new node at index `nodes.size`, with the proof
`NodeOk` needs. -/
def pageInfoOf (nodes : Array Node) (pageInfos : Std.HashMap Nat Nat) (t : SegmentType)
    (assoc : PageAssoc) :
    { o : Option Nat // ∀ j, o = some j →
        (j = nodes.size ∧ t = .pageInfo) ∨ ∃ hj : j < nodes.size, nodes[j].type = .pageInfo } :=
  if ht : t = .pageInfo then ⟨some nodes.size, by intro j hj; cases hj; exact .inl ⟨rfl, ht⟩⟩
  else
    match assoc with
    | .global => ⟨none, by intro j hj; cases hj⟩
    | .page p =>
      match pageInfos.get? p with
      | none => ⟨none, by intro j hj; cases hj⟩
      | some j =>
        if h : j < nodes.size then
          if h2 : nodes[j].type = .pageInfo then
            ⟨some j, by intro j' hj'; cases hj'; exact .inr ⟨h, h2⟩⟩
          else ⟨none, by intro j hj; cases hj⟩
        else ⟨none, by intro j hj; cases hj⟩

/-- The segment-level checks that come before the references: type, end of file, number,
order, page association. -/
def checkHeader (opt : Options) (fileOrg : Bool) (aux : Aux) (s : Segment) :
    Except Violation Unit := do
  let h := s.header
  need h.type.isDefined (viol s .reservedType h.type.toCode)
  need (!aux.sawEof) (viol s .afterEndOfFile)
  need (!aux.byNumber.contains h.number) (viol s .duplicateNumber h.number)
  if fileOrg then
    match aux.last with
    | some l => need (l < h.number) (viol s .outOfOrder l)
    | none => pure ()
  need (s.source == .main || h.page == 0) (viol s .globalsPage h.page)
  need (!h.type.needsPage || h.page != 0) (viol s .pageMissing)
  need (h.type != .endOfFile || h.page == 0 || opt.eofPage) (viol s .eofPage h.page)

/-- The page-level checks of a segment of page `p` (module doc): after its end of page,
before its page information, a second page information, the page limit. -/
def checkPage (L : Limits) (aux : Aux) (s : Segment) (assoc : PageAssoc) :
    Except Violation Unit := do
  match assoc with
  | .global => pure ()
  | .page p =>
    need (!aux.ended.contains p) (viol s .afterEndOfPage p)
    let t := s.header.type
    if t == .pageInfo then
      need (!aux.pageInfos.contains p) (viol s .duplicatePageInfo p)
      if aux.pages.size + 1 > L.maxPages then
        .error { rule := .pageLimit, offset := s.headerStart, a := aux.pages.size + 1,
                 b := L.maxPages }
    else if t.needsPageInfo then
      need (aux.pageInfos.contains p) (viol s .noPageInfo p)

/-- The state after a node at index `i` has been accepted. -/
def Aux.update (aux : Aux) (i : Nat) (n : Node) (used dead : Std.HashSet Nat) : Aux :=
  let t := n.type
  let pageInfos := match n.assoc with
    | .page p => if t == .pageInfo then aux.pageInfos.insert p i else aux.pageInfos
    | .global => aux.pageInfos
  let ended := match n.assoc with
    | .page p => if t == .endOfPage then aux.ended.insert p else aux.ended
    | .global => aux.ended
  { byNumber := aux.byNumber.insert n.number i
    pageInfos
    ended
    usedInter := used
    dead := if n.seg.header.retainSelf then dead else dead.insert i
    pages := if t == .pageInfo then aux.pages.push i else aux.pages
    last := some n.number
    sawEof := aux.sawEof || t == .endOfFile }

/-- Checks one segment against the nodes before it and builds its node (with the proof
`NodeOk`) and the next state. -/
def step (L : Limits) (opt : Options) (fileOrg : Bool) (nodes : Array Node) (aux : Aux)
    (s : Segment) : Except Violation ({ n : Node // n.seg = s ∧ NodeOk nodes n } × Aux) :=
  match checkHeader opt fileOrg aux s with
  | .error e => .error e
  | .ok () =>
    match resolveRefs nodes aux.byNumber s s.header.referred with
    | .error e => .error e
    | .ok ⟨refs, hrefs⟩ =>
      let t := s.header.type
      let assoc := resolveAssoc s.header
      let checks : Except Violation (Std.HashSet Nat × Std.HashSet Nat) := do
        need (refCountOk t (refs.map (typeAt nodes))) (viol s .refCount refs.length)
        checkRefPages nodes s assoc refs
        let used ← if t == .extension then pure aux.usedInter
          else checkInter nodes s aux.usedInter refs
        let bits := refs.zipIdx.map fun (j, k) => (j, s.header.retainsReferred k)
        let dead ← checkDead nodes s opt.deadRefs aux.dead bits
        checkPage L aux s assoc
        pure (used, dead)
      match checks with
      | .error e => .error e
      | .ok (used, dead) =>
        let pi := pageInfoOf nodes aux.pageInfos t assoc
        let n : Node := { seg := s, assoc, refs, pageInfo := pi.1 }
        .ok (⟨n, rfl, hrefs, pi.2⟩, aux.update nodes.size n used dead)

/-- The pass over the segments, in the supplied order (structural recursion on the list). -/
def loop (L : Limits) (opt : Options) (fileOrg : Bool) :
    List Segment → (nodes : Array Node) → Aux → Valid nodes →
      Except Violation ({ a : Array Node // Valid a } × Aux)
  | [], nodes, aux, h => .ok (⟨nodes, h⟩, aux)
  | s :: rest, nodes, aux, h =>
    match step L opt fileOrg nodes aux s with
    | .error e => .error e
    | .ok (n, aux') => loop L opt fileOrg rest (nodes.push n.1) aux' (valid_push h n.2.2)

/-- In a file organisation every page has an end of page segment (7.4.9). -/
def checkEnded (nodes : Array Node) (ended : Std.HashSet Nat) :
    List Nat → Except Violation Unit
  | [] => .ok ()
  | i :: is =>
    match nodes[i]? with
    | some n =>
      match n.assoc with
      | .page p =>
        if ended.contains p then checkEnded nodes ended is
        else .error (viol n.seg .missingEndOfPage p)
      | .global => checkEnded nodes ended is
    | none => checkEnded nodes ended is

/-- Validates the segment graph of a parsed stream, reporting the first rule broken as a
`Violation` (module doc). -/
def validateV (L : Limits) (pf : ParsedFile) (opt : Options := {}) :
    Except Violation Structure :=
  let fileOrg := pf.header.isSome
  match loop L opt fileOrg pf.segments.toList #[] {} valid_empty with
  | .error e => .error e
  | .ok (⟨nodes, hv⟩, aux) =>
    let fin : Except Violation Unit := do
      if fileOrg then checkEnded nodes aux.ended aux.pages.toList
      match pf.header with
      | some { pageCount := some n, .. } =>
        need (n == aux.pages.size) { rule := .pageCount, offset := 0, a := n, b := aux.pages.size }
      | _ => pure ()
      need (pf.trailing == 0 && pf.globalsTrailing == 0)
        { rule := .trailingBytes, offset := 0, a := pf.trailing, b := pf.globalsTrailing }
    match fin with
    | .error e => .error e
    | .ok () => .ok { header := pf.header, nodes, pages := aux.pages, valid := hv }

/-- Validates the segment graph in the supplied order (stage `segmentGraph`). For embedded
streams pass `pf.orderEmbedded` to apply logical precedence across both buffers. -/
def validate (L : Limits) (pf : ParsedFile) (opt : Options := {}) : Except Error Structure :=
  match validateV L pf opt with
  | .ok s => .ok s
  | .error v => .error v.toError

/-! ## The nodes are the input's segments -/

/-- The loop pushes one node per segment, carrying that segment. -/
theorem loop_segs {L : Limits} {opt : Options} {fo : Bool} :
    ∀ (segs : List Segment) (nodes : Array Node) (aux : Aux) (h : Valid nodes) r aux',
      loop L opt fo segs nodes aux h = .ok (r, aux') →
      r.1.toList.map Node.seg = nodes.toList.map Node.seg ++ segs
  | [], nodes, aux, h, r, aux', hl => by
    simp only [loop, Except.ok.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    simp
  | s :: rest, nodes, aux, h, r, aux', hl => by
    simp only [loop] at hl
    split at hl
    · cases hl
    · rename_i n aux2 _
      have := loop_segs rest _ _ _ r aux' hl
      rw [this, Array.toList_push, List.map_append]
      simp [n.2.1]

/-- A validated structure has one node per segment of the input, in order, each carrying its
segment. -/
theorem validateV_segs {L : Limits} {pf : ParsedFile} {opt : Options} {s : Structure}
    (h : validateV L pf opt = .ok s) : s.nodes.toList.map Node.seg = pf.segments.toList := by
  simp only [validateV] at h
  split at h
  · cases h
  · rename_i nodes hv aux hl
    split at h
    · cases h
    · cases h
      have := loop_segs _ _ _ _ _ _ hl
      simpa using this

/-- `validate` succeeds exactly when `validateV` does, with the same structure. -/
theorem validate_ok_iff {L : Limits} {pf : ParsedFile} {opt : Options} {s : Structure} :
    validate L pf opt = .ok s ↔ validateV L pf opt = .ok s := by
  unfold validate
  split <;> simp_all

/-- A structure returned by `validate` has one node per segment of the input, in order. -/
theorem validate_segs {L : Limits} {pf : ParsedFile} {opt : Options} {s : Structure}
    (h : validate L pf opt = .ok s) : s.nodes.toList.map Node.seg = pf.segments.toList :=
  validateV_segs (validate_ok_iff.mp h)

/-- Every error of `validate` has stage `segmentGraph`. -/
theorem validate_error_stage {L : Limits} {pf : ParsedFile} {opt : Options} {e : Error}
    (h : validate L pf opt = .error e) : e.stage = .segmentGraph := by
  unfold validate at h
  split at h
  · cases h
  · cases h
    rename_i v _
    unfold Violation.toError
    split <;> rfl

end JBIG2
