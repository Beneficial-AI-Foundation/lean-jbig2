import JBIG2.Error

/-!
# Resource limits (Plan.md §3 rules 2, 3 and 5, §4 S3, §5.4, §8 items 8–9, §9)

Every stage takes an explicit `Limits` value. Every size and count the stream declares
(T.88 7.4 segment data headers: page information, region information, symbol dictionary,
text region, pattern dictionary, halftone region, user Huffman tables) and every quantity
derived from them is computed in unbounded `Nat` and checked against the matching field
**before** anything of that size is allocated or iterated; excess yields an `Error` of kind
`limitExceeded` (via `Limits.check`). Sums across dictionaries are formed in `Nat` before the
check, so the 32-bit wrap of the FORCEDENTRY class (CVE-2021-30860) cannot be written. The
fields also justify the fuel of the decoder's loops (Plan.md §3 rule 2) and the widths of
its fixed-size integers (Plan.md §5.4): a width is chosen so that every value `Limits`
admits fits, so the fast decoder never refuses what the specification accepts (rule 5).

The defaults aim to reject no real document — scanned books and drawings in PDFs, up to A0
at 600 dpi — while bounding memory and time; every field is documented with its reason.
`Limits.tight` is a small variant for fuzzing (Plan.md §8 item 8). safe-pdf maps its image
area and decoded-bytes budgets onto `maxPageArea` and `maxDecodedBytes` (Plan.md §9).

Reference sizes: A4 at 600 dpi is 4960 × 7016 pixels (35 Mpx, 4.3 MiB packed); A0 at
600 dpi is 19866 × 28087 (558 Mpx, 67 MiB packed).
-/

namespace JBIG2

/-- Explicit resource limits for the decoder (Plan.md §4 S3). Sides are in pixels, areas in
pixels, sizes in bytes, counts in items, work in units (one pixel decided, copied or
composed, or one code read). -/
structure Limits where
  /-- Maximum width and height of the page and of every region bitmap (T.88 7.4.8 page
  information, 7.4.1 region segment information: 32-bit fields; a page of unknown height,
  0xFFFFFFFF, is bounded by this as it grows through its stripes). Default 2¹⁷ = 131072,
  over four times the long side of A0 at 600 dpi, so that per-row quantities stay small. -/
  maxPageSide : Nat := 1 <<< 17
  /-- Maximum area in pixels of the page and of every region bitmap. Default 2³⁰ (1 Gpx,
  128 MiB packed at one bit per pixel): admits A0 at 600 dpi (558 Mpx). -/
  maxPageArea : Nat := 1 <<< 30
  /-- Maximum number of pages in one input (page numbers are 32-bit, T.88 7.2.6). Default
  2¹⁶ = 65536, far above any book; a PDF image holds one page. -/
  maxPages : Nat := 1 <<< 16
  /-- Maximum number of segments in one input, global segments included (segment numbers
  are 32-bit, T.88 7.2.2). Default 2²⁰ ≈ 10⁶: a symbol-coded page has a handful of
  segments, so this admits 10⁵-page files; bounds the segment table and the graph check. -/
  maxSegments : Nat := 1 <<< 20
  /-- Maximum number of referred-to segments of one segment (T.88 7.2.4: up to 2²⁹ − 1 in the
  long form). Default 2¹² = 4096; encoders refer to one or two dictionaries per region.
  Bounds the reference list read before the graph check (Plan.md §8 item 9: references that
  point forwards or in a cycle are rejected by the graph check, not by this field). -/
  maxReferredSegments : Nat := 1 <<< 12
  /-- Maximum number of new symbols (`SDNUMNEWSYMS`) and of exported symbols
  (`SDNUMEXSYMS`) of one symbol dictionary (T.88 7.4.2.1.4–5, 32-bit fields). Default 2¹⁸ =
  262144: a global dictionary shared by every page of a scanned book holds tens of
  thousands of symbols. Guards CVE-2009-0195/0196 (export runs beyond the dictionary). -/
  maxSymbolsPerDict : Nat := 1 <<< 18
  /-- Maximum number of symbols available to one symbol dictionary or text region: the
  input symbols summed over every referred-to dictionary plus the new ones (`SDNUMINSYMS +
  SDNUMNEWSYMS`, `SBNUMSYMS`, T.88 6.5.5, 7.4.3.1). The sum is formed in `Nat` before the
  check (FORCEDENTRY, CVE-2021-30860, CVE-2022-38171, CVE-2022-38784). Default 2²⁰, so
  symbol-ID code lengths (`SBSYMCODELEN`, `SDSYMCODELEN`) are at most 20 bits. -/
  maxSymbolsTotal : Nat := 1 <<< 20
  /-- Maximum width and height of one symbol, including aggregate and refined symbols and
  the height classes of a symbol dictionary (T.88 6.5.5–6.5.8). Default 2¹⁶ = 65536: glyphs
  are tens to hundreds of pixels, but some encoders store large connected components as
  symbols; memory is bounded separately by `maxRetainedBytes`. -/
  maxSymbolSide : Nat := 1 <<< 16
  /-- Maximum number of symbol instances of one text region (`SBNUMINSTANCES`, T.88
  7.4.3.1.4, 32-bit). Default 2²⁰ ≈ 10⁶: a dense A4 page has about 10⁴ characters. -/
  maxTextInstances : Nat := 1 <<< 20
  /-- Maximum number of patterns of one pattern dictionary (`GRAYMAX + 1`, T.88 6.7.5,
  7.4.4.1.4, 32-bit). Default 2¹⁶: halftones use at most a few hundred grey levels; also
  bounds `HBPP` (the grey-scale bit planes, T.88 6.6.5) to 16. -/
  maxPatterns : Nat := 1 <<< 16
  /-- Maximum number of cells of one halftone grid (`HGW × HGH`, T.88 6.6.5, 7.4.5.1.2;
  the product is formed in `Nat`). Default 2²⁴ ≈ 1.7 × 10⁷: an A4 halftone at 600 dpi with
  4-pixel cells has 2.2 × 10⁶. Guards CVE-2016-9601 (a grid of 2³² cells). -/
  maxGridCells : Nat := 1 <<< 24
  /-- Maximum number of lines of one Huffman table: a user table's range lines (T.88 B.2,
  7.4.13) or a table built from code lengths (B.3). Default 2¹²; the standard tables
  (B.5) have at most 35 lines. Guards CVE-2017-7975 (huge user tables). -/
  maxHuffmanLines : Nat := 1 <<< 12
  /-- Maximum total bytes of bitmaps retained across segments: symbols of every live
  dictionary, patterns, intermediate region results and the page buffer (T.88 7.2.4
  retention flags, 8.2). Default 2³⁰ (1 GiB): eight maximum-area pages. -/
  maxRetainedBytes : Nat := 1 <<< 30
  /-- Maximum total bytes of decoded output over all pages of one input. Default 2³⁰
  (1 GiB), equal to safe-pdf's `maxDecodedTotalBytes` (Plan.md §9). -/
  maxDecodedBytes : Nat := 1 <<< 30
  /-- Maximum work units of one stage invocation (one region, dictionary or page make-up):
  pixels decided, copied or composed, codes read, grid cells placed. Default 2³⁴ — sixteen
  times a maximum-area page, so that refinement, aggregation and composition of a full page
  fit; bounds time (Plan.md §8 item 9: MMR data that never advances, CVE-2009-1183;
  unbounded nesting, CVE-2019-9543/9545). -/
  maxWork : Nat := 1 <<< 34
  /-- Fixed work allowance for small or highly compressed segments. -/
  workBase : Nat := 1 <<< 25
  /-- Additional work units per byte of segment data, subject to maxWork. -/
  workPerByte : Nat := 8192
  deriving Repr, DecidableEq, Inhabited

namespace Limits

/-- Apply once at dispatch, using the measured data length of this segment alone. -/
def forSegment (L : Limits) (bytes : Nat) : Limits :=
  { L with maxWork := min L.maxWork (L.workBase + bytes * L.workPerByte) }

/-- A stage request must fit both budgets, including at equality. -/
theorem work_fits (L : Limits) (bytes work : Nat) :
    work ≤ (L.forSegment bytes).maxWork ↔
      work ≤ L.maxWork ∧ work ≤ L.workBase + bytes * L.workPerByte := by
  simp only [forSegment]
  omega

/-- The default limits (each field's default; see the field docstrings). -/
def default : Limits := {}

/-- Tight limits for fuzzing and tests (Plan.md §8 item 8): small pages (4096 side, 2²²
pixels), few segments, symbols and cells, so that a fuzzer explores structure rather than
large allocations. Every value is positive and at most the corresponding `default` value
(`tight_le_default`). -/
def tight : Limits where
  maxPageSide := 4096
  maxPageArea := 1 <<< 22
  maxPages := 16
  maxSegments := 1024
  maxReferredSegments := 64
  maxSymbolsPerDict := 4096
  maxSymbolsTotal := 1 <<< 14
  maxSymbolSide := 1024
  maxTextInstances := 1 <<< 14
  maxPatterns := 256
  maxGridCells := 1 <<< 16
  maxHuffmanLines := 256
  maxRetainedBytes := 1 <<< 22
  maxDecodedBytes := 1 <<< 22
  maxWork := 1 <<< 26

/-- The bound a `Limits` value sets for a limit kind (the field named by the kind). -/
def get (L : Limits) : LimitKind → Nat
  | .pageSide => L.maxPageSide
  | .pageArea => L.maxPageArea
  | .pages => L.maxPages
  | .segments => L.maxSegments
  | .referredSegments => L.maxReferredSegments
  | .symbolsPerDict => L.maxSymbolsPerDict
  | .symbolsTotal => L.maxSymbolsTotal
  | .symbolSide => L.maxSymbolSide
  | .textInstances => L.maxTextInstances
  | .patterns => L.maxPatterns
  | .gridCells => L.maxGridCells
  | .huffmanLines => L.maxHuffmanLines
  | .retainedBytes => L.maxRetainedBytes
  | .decodedBytes => L.maxDecodedBytes
  | .work => L.maxWork

/-- Checks `requested ≤ L.get kind` (Plan.md §3 rule 3); otherwise fails with
`Error.limitExceeded kind stage offset requested (L.get kind)`. `requested` is an unbounded
`Nat`, computed before the check. -/
def check (L : Limits) (kind : LimitKind) (requested : Nat) (stage : Stage)
    (offset : Nat := 0) : Except Error Unit :=
  if requested ≤ L.get kind then .ok ()
  else .error (Error.limitExceeded kind stage offset requested (L.get kind))

/-- `check` succeeds exactly when the requested value is within the limit. -/
theorem check_ok_iff (L : Limits) (k : LimitKind) (n : Nat) (s : Stage) (o : Nat) :
    L.check k n s o = .ok () ↔ n ≤ L.get k := by
  unfold check
  by_cases h : n ≤ L.get k <;> simp [h]

/-- When `check` fails, it fails with the `limitExceeded` error for that kind, stage,
offset, requested value and bound, and the requested value exceeds the bound. -/
theorem check_error {L : Limits} {k : LimitKind} {n : Nat} {s : Stage} {o : Nat} {e : Error}
    (h : L.check k n s o = .error e) :
    e = Error.limitExceeded k s o n (L.get k) ∧ L.get k < n := by
  unfold check at h
  by_cases hn : n ≤ L.get k
  · simp [hn] at h
  · simp [hn] at h
    exact ⟨h.symm, Nat.lt_of_not_le hn⟩

/-- `check` fails exactly when the requested value exceeds the limit, and then with the
error naming that limit, stage, offset, requested value and bound. -/
theorem check_eq_error_iff (L : Limits) (k : LimitKind) (n : Nat) (s : Stage) (o : Nat) :
    L.check k n s o = .error (Error.limitExceeded k s o n (L.get k)) ↔ L.get k < n := by
  unfold check
  by_cases hn : n ≤ L.get k
  · simp [hn]
  · simp [hn]
    exact Nat.lt_of_not_le hn

/-- Every bound of `tight` is at most the corresponding bound of `default`. -/
theorem tight_le_default (k : LimitKind) : tight.get k ≤ default.get k := by
  cases k <;> decide

/-- Every bound of `tight` is positive. -/
theorem tight_pos (k : LimitKind) : 0 < tight.get k := by
  cases k <;> decide

end Limits

end JBIG2
