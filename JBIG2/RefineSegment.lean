import JBIG2.Refine
import JBIG2.Combine

/-!
# Generic refinement region segments: header + reference → region bitmap (Plan.md §3, §5.2 "Segments and pages"; T.88 7.4.7, 6.3; task 4.7)

`decodeRefineSegment L data ref lenient` decodes the data part of a generic refinement
region segment (types 40, 42, 43; T.88 7.4.7) against its reference bitmap (7.4.7.4) into
its region segment information field (7.4.1) and its region bitmap:

1. **Header** (7.4.7.1–7.4.7.3): `parseRefineRegionHeader` — the region information field,
   the refinement flags (GRTEMPLATE, TPGRON) and, for GRTEMPLATE 0, the two AT pixels. Its
   errors keep the reader's stage (the caller's; `Input.dataReader` gives `segment`).
2. **Reference bitmap** (7.4.7.4, `RefineReference`), chosen by the control procedure:
   * `region ri b` — the segment refers to an intermediate region segment (types 36, 40;
     4 and 20 from phases 5 and 6) whose stored result is `b` with region information `ri`.
     7.4.7.5 (as quoted by SerenityOS `decode_generic_refinement_region`): "this segment's
     region bitmap size, location, and external combination operator must be equal to that
     other segment's". A difference is `malformed` (stage `refine`, offset = the data
     start, `a` = 0 width, 1 height, 2 x, 3 y, 4 operator — the first that differs, `b` =
     3) unless `lenient`. The reference is `b` itself with **GRREFERENCEDX/DY = the referred
     location minus this location** (0 when they agree, as the strict rule requires; with
     `lenient` the difference, as hayro `decode_into` computes it; jbig2dec always uses 0).
   * `page p` — the segment refers to no region (types 42, 43): 7.4.7.4 refines **the part
     of the page buffer under the region**. The reference is `pageArea p ri`: a fresh
     `GRW × GRH` bitmap of 0s onto which the page is combined with REPLACE at `(−x, −y)`
     — the page pixels under the region, and **0 wherever the region lies outside the page
     buffer** (for a page of unknown height: below the rows covered so far) — with DX = DY
     = 0. This is hayro's `page_bitmap_area` and SerenityOS's `page.bits->subbitmap(rect)`.
     jbig2dec 0.20 refines against the **whole** page with DX = DY = 0, i.e. pixel `(i, j)`
     of the region is predicted from page pixel `(i, j)`, not `(x + i, y + j)` — equal only
     for a region at `(0, 0)` (Gotchas 4.2: the whole page with DX = −x does not reproduce
     hayro `refine_page_part`; the cropped area does). 7.4.7.5: "If this segment does not
     refer to another region segment then its external combination operator must be
     REPLACE" (SerenityOS quoting it; jbig2dec and hayro do not check): another operator is
     `malformed` (stage `refine`, offset = the data start, `a` = the operator code, `b` =
     2) unless `lenient`. The area's size is checked against `Limits` (`checkBitmapSize`,
     stage `refine`) before it is allocated.
3. **Decoding** (7.4.7.5 steps 2–4): `Refine.decodeRegion L hdr reference dx dy r` — fresh
   contexts (E.3.7), the MQ decoder over the rest of the data, the region size checked
   against `Limits` first. What the decoder leaves unread is not checked.

The caller places an immediate result on the page with the region's operator (8.2 step 5d;
`PageState.placeRegion` — a refinement that refers to no region is exempt from the page's
"operator not overridden" rule, 7.4.8.5 NOTE 1) and stores an intermediate one (5e).

Errors are data (Plan.md §3 rule 6). Termination: no recursion here; the decoders are
structurally recursive.

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
The rules come from SerenityOS `JBIG2Loader.cpp` (`decode_generic_refinement_region`, which
quotes 7.4.7.4–7.4.7.5), jbig2dec `jbig2_refinement.c` (`jbig2_refinement_region`) and
hayro-jbig2 `lib.rs` (`page_bitmap_area`) / `decode/generic_refinement.rs` (`decode_into`)
at the commits pinned in `docs/standard.md` §1.2, read only, nothing copied.
-/

namespace JBIG2

/-- The reference bitmap of a refinement region segment (7.4.7.4; module doc). -/
inductive RefineReference where
  /-- The stored result of the referred intermediate region segment: its region
  information and its bitmap. -/
  | region (ri : RegionInfo) (b : Bitmap)
  /-- No region is referred to: the page buffer (the area under the region is refined). -/
  | page (p : Bitmap)

/-- The part of the page buffer `p` under the region `ri`: a `ri.width × ri.height` bitmap
whose pixel `(i, j)` is page pixel `(ri.x + i, ri.y + j)` inside the page buffer and 0
outside it (module doc). Unchecked: the caller checks the size against `Limits` first. -/
def pageArea (p : Bitmap) (ri : RegionInfo) : Bitmap :=
  (Bitmap.alloc ri.width ri.height false).combine p (-(ri.x : Int)) (-(ri.y : Int)) .replace

/-- The first field in which the referred region's information `ref` differs from the
refining segment's `ri` (0 width, 1 height, 2 x, 3 y, 4 operator), if any (7.4.7.5). -/
def regionMismatch (ri ref : RegionInfo) : Option Nat :=
  if ri.width ≠ ref.width then some 0
  else if ri.height ≠ ref.height then some 1
  else if ri.x ≠ ref.x then some 2
  else if ri.y ≠ ref.y then some 3
  else if ri.op ≠ ref.op then some 4
  else none

/-- Decodes a generic refinement region segment's data part (T.88 7.4.7; module doc): `data`
is a reader over exactly the segment's data (`Input.dataReader`), `ref` the reference
selected by the control procedure (7.4.7.4), `lenient` skips the operator and geometry
rules of 7.4.7.5. Returns the region information field and the refined region bitmap. -/
def decodeRefineSegment (L : Limits) (data : Reader) (ref : RefineReference)
    (lenient : Bool := false) : Except Error (RegionInfo × Bitmap) := do
  let (hdr, r) ← parseRefineRegionHeader data
  let ri := hdr.region
  let (reference, dx, dy) ← match ref with
    | .region rri b =>
      match regionMismatch ri rri with
      | some k =>
        if lenient then pure (b, (rri.x : Int) - ri.x, (rri.y : Int) - ri.y)
        else throw (Error.malformed .refine data.pos k 3)
      | none => pure (b, (0 : Int), (0 : Int))
    | .page p => do
      if ri.op ≠ .replace && !lenient then
        throw (Error.malformed .refine data.pos ri.op.toNat 2)
      checkBitmapSize L ri.width ri.height .refine data.pos
      pure (pageArea p ri, (0 : Int), (0 : Int))
  let (b, _) ← Refine.decodeRegion L hdr reference dx dy r
  pure (ri, b)

/-! ## Checks -/

-- The area under a region: page pixels inside, 0 outside (a 4 × 3 page of 1s; region
-- 3 × 2 at (2, 2) covers columns 2–3 of row 2 only).
#guard
  let a := pageArea (Bitmap.alloc 4 3 true) { width := 3, height := 2, x := 2, y := 2, op := .replace }
  a.width == 3 && a.height == 2 &&
    [a.get 0 0, a.get 1 0, a.get 2 0, a.get 0 1, a.get 1 1, a.get 2 1] ==
      [true, true, false, false, false, false]
#guard regionMismatch { width := 3, height := 2, x := 2, y := 2, op := .or }
  { width := 3, height := 2, x := 2, y := 2, op := .or } == none
#guard regionMismatch { width := 3, height := 2, x := 2, y := 2, op := .or }
  { width := 3, height := 2, x := 2, y := 5, op := .xor } == some 3

end JBIG2
