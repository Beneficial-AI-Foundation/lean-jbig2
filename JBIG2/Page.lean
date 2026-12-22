import JBIG2.PageInfo
import JBIG2.Combine

/-!
# Page make-up (Plan.md §3, §5.2 "Segments and pages"; T.88 clause 8 (8.1, 8.2), 7.4.8, 7.4.10; task 3.9)

The page buffer of one page and the operations the control procedure (7.1, task 3.10
`JBIG2.decodeFile`) applies to it:

* `PageState.new L pi` — from a page information segment (7.4.8; 8.2 steps 1–3): allocate
  the page buffer under `Limits` and fill it with the page's **default pixel value**
  (7.4.8.5 bit 2).
* `placeRegion st ri b` — an immediate direct region's bitmap `b`, placed with its top-left
  pixel at `(ri.x, ri.y)` with `Bitmap.combine` (task 3.2, C5; 8.2 step 5a), clipped to the
  page.
* `endOfStripe st row` — an end-of-stripe segment (7.4.10).
* `finish st` — the page bitmap when the page ends (end of page, 7.4.9, or end of input),
  with its final height for a page of unknown height.

`PageState` keeps the `Limits` it was created with, so growth is checked against the same
bounds. On a fresh white page, OR with an exactly page-sized bitmap at the origin
can take the source directly, clearing just its row padding. The optional witness
`PageState.white` is invalidated on growth and after every placement. Record literals
can omit it. Positional users of the internal `PageState.mk` must pass a trailing
`none` for a buffer without a known fill.

## Decisions (strict decoder; recorded for `docs/standard.md` and the ledger)

* **Combination operator.** A region is always combined with **its own** external
  combination operator (7.4.1, `RegionInfo.op`) — jbig2dec `jbig2_page_add_result` and
  SerenityOS `handle_immediate_direct_region` both do. The page flag "combination operator
  overridden" (7.4.8.5 bit 6) does not select a different operator: per 7.4.8.5 NOTE 1 (as
  quoted by SerenityOS `validate_segment_combination_operator_consistency`), when the bit is
  0 every direct region segment of the page **must** carry the page default operator. A
  region violating that is `malformed` (SerenityOS; `b` = 1, `a` = the region's operator
  code), unless `placeRegion` is called with `lenientOp := true` (jbig2dec ignores the flag
  and combines with the region's operator; 7.4 decides the default for real streams). The
  NOTE's exception — a refinement region referring to no region must use REPLACE when the
  bit is 0 — is the refinement caller's to pass (`lenientOp`), not checked here.
* **Known height.** The page is `width × height`, allocated as in `Bitmap.new` (Plan.md §3
  rule 3: `checkBitmapSize`). Regions partly or wholly outside are clipped (`combine`);
  jbig2dec skips a region starting below the page without decoding it, we decode it (so a
  malformed off-page region is an error here; the visible page is the same).
* **Unknown height** (`0xFFFFFFFF`, 7.4.8.2; the page is then striped, `parsePageInfo`): the
  buffer starts with 0 rows and **grows** (filled with the default pixel) to cover every
  placed region (`ri.y + b.height` rows, as jbig2dec's `jbig2_image_resize` in
  `jbig2_page_add_result`) and every end row (`row + 1` rows); each new height is checked
  with `checkBitmapSize` against `maxPageSide`/`maxPageArea` before the buffer grows
  (`limitExceeded`, stage `page`). The **final height is the last end row + 1**: rows below
  it (from a region that broke 7.4.10) are cut off. A page of unknown height finished
  without any end-of-stripe segment is `malformed` (`b` = 6; "a page whose height was
  originally unknown must contain at least one end of stripe segment", 7.4.8.6/8.2 as
  quoted by SerenityOS). jbig2dec differs in two corner cases: it allocates the first
  stripe with the maximum stripe size and never shrinks, so its page is
  `max (maxStripe, lowest placed row + 1)` rows tall, and it accepts a page without end of
  stripe. On every corpus stream the last end row + 1 equals the lowest placed row + 1.
* **End of stripe** (7.4.10, 7.4.8.6, as quoted by SerenityOS): only on a striped page
  (`b` = 2); each end row lies strictly below the previous one (`b` = 3); on a page of
  known height it lies inside the page (`b` = 4); the stripe — end row minus the previous
  end row, or the end row itself for the first stripe — is at most the maximum stripe size
  (`b` = 5; the literal rule; SerenityOS allows one more row, with a FIXME). All
  `malformed`, `a` = the end row. jbig2dec only warns about a non-increasing end row. The
  rule that no segment after an end of stripe modifies rows on or above its end row is not
  checked (neither jbig2dec nor SerenityOS checks it).
* Errors are data (Plan.md §3 rule 6), stage `page`, at the `offset` the caller passes (the
  segment's data offset).

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
The rules above come from jbig2dec `jbig2_page.c` (`jbig2_page_info`,
`jbig2_end_of_stripe`, `jbig2_page_add_result`, `jbig2_complete_page`) and
`jbig2_generic.c` at commit `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9`, and SerenityOS
`JBIG2Loader.cpp` (`scan_for_page_size`, `decode_page_information`,
`validate_segment_combination_operator_consistency`) at commit
`5ed6498235ddb6ef5aef8a80a5f0d3863b70e0e5` (it quotes the 2018 text), read only, nothing
copied. Re-check against the text when it is available.
-/

namespace JBIG2

namespace Bitmap

/-- The bitmap with `h ≥ height` rows: the new rows (padding included) are `fill`.
Unchecked: callers check `checkBitmapSize` first. Rows are appended to the same buffer (same
stride), so a uniquely owned buffer grows in place. -/
def growTo (b : Bitmap) (h : Nat) (fill : Bool) : Bitmap :=
  if hle : b.height ≤ h then
    { width := b.width, height := h,
      data := pushN b.data (if fill then 0xFF else 0) (strideOf b.width * (h - b.height)),
      size_eq := by
        rw [size_pushN, b.size_eq, ← Nat.mul_add, Nat.add_sub_cancel' hle] }
  else b

/-- The first `h` rows of the bitmap when `h < height` (a copy of them); the bitmap itself
otherwise. -/
def cropTo (b : Bitmap) (h : Nat) : Bitmap :=
  if hlt : h < b.height then
    { width := b.width, height := h,
      data := b.data.extract 0 (strideOf b.width * h),
      size_eq := by
        have : strideOf b.width * h ≤ b.data.size := by
          rw [b.size_eq]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
        rw [ByteArray.size_extract, Nat.min_eq_left this, Nat.sub_zero] }
  else b

/-- `growTo` gives the requested height when it is not below the current one. -/
theorem height_growTo {b : Bitmap} {h : Nat} (fill : Bool) (hle : b.height ≤ h) :
    (b.growTo h fill).height = h := by
  simp [growTo, hle]

/-- `cropTo` gives the requested height when it is not above the current one. -/
theorem height_cropTo {b : Bitmap} {h : Nat} (hle : h ≤ b.height) :
    (b.cropTo h).height = h := by
  unfold cropTo
  split
  · rfl
  · omega

/-- Clear the padding of the first `n` rows, one masked byte per row. -/
def clearTails (b : Bitmap) (c : Nat) : Nat → Bitmap
  | 0 => b
  | n+1 => (b.setByte n c (b.byteAt n c)).clearTails c n

/-- Restore white page padding when taking ownership of a whole region. -/
def clearPadding (b : Bitmap) : Bitmap :=
  if b.width % 8 = 0 then b else b.clearTails (b.width / 8) b.height

private theorem clearTails_shape (b : Bitmap) (c n : Nat) :
    (b.clearTails c n).width = b.width ∧ (b.clearTails c n).height = b.height := by
  induction n generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [clearTails]
    simpa only [width_setByte, height_setByte] using ih (b.setByte n c (b.byteAt n c))

/-- Clearing padding changes neither dimension of the region. -/
theorem clearPadding_shape (b : Bitmap) :
    b.clearPadding.width = b.width ∧ b.clearPadding.height = b.height := by
  unfold clearPadding
  split
  · exact ⟨rfl,rfl⟩
  · exact clearTails_shape ..

end Bitmap

/-- The state of one page during page make-up (see the module doc). -/
structure PageState where
  /-- The limits the page was created under (growth is checked against them). -/
  limits : Limits
  /-- The page information segment (7.4.8). -/
  info : PageInfo
  /-- The page buffer: `info.width` wide; `info.height` rows for a known height, else the
  rows covered so far. -/
  bitmap : Bitmap
  /-- The end row of the last end-of-stripe segment, if any (7.4.10). -/
  endRow : Option Nat := none
  /-- Optional proof of a completely white buffer, including padding. -/
  white : Option (PLift (bitmap = Bitmap.alloc bitmap.width bitmap.height false)) := none

namespace PageState

/-- Whether the page height is unknown (`0xFFFFFFFF`, 7.4.8.2). -/
def unknownHeight (st : PageState) : Bool := st.info.height = unknownPageHeight

/-- The page's default pixel value (7.4.8.5 bit 2): the value of every pixel no region
covers, and of the padding bits of jbig2dec's rasters (`Bitmap.pbm`). -/
def defaultPixel (st : PageState) : Bool := st.info.flags.defaultPixel

/-- Creates the page from its page information (8.2 steps 1–3): a `width × height` buffer
filled with the default pixel value, checked against `L` first (as in `Bitmap.new`); for an
unknown height a buffer of 0 rows (the width checked against `maxPageSide`) that grows as
regions and end-of-stripe segments arrive. Errors at `offset`, stage `page`. -/
def new (L : Limits) (pi : PageInfo) (offset : Nat := 0) : Except Error PageState := do
  let h := if pi.height = unknownPageHeight then 0 else pi.height
  checkBitmapSize L pi.width h .page offset
  let bitmap := Bitmap.alloc pi.width h pi.flags.defaultPixel
  pure { limits := L, info := pi, bitmap
         white := if f : pi.flags.defaultPixel = false then some ⟨by simp [bitmap, f]⟩ else none }

/-- Grows the buffer of a page of unknown height to at least `h` rows, checking
`width × h` against the limits first; a no-op for a known height or when the buffer is
already tall enough. -/
def ensureRows (st : PageState) (h : Nat) (offset : Nat) : Except Error PageState := do
  if !st.unknownHeight || h ≤ st.bitmap.height then return st
  checkBitmapSize st.limits st.bitmap.width h .page offset
  pure { st with bitmap := st.bitmap.growTo h st.defaultPixel, white := none }

/-- The operator a direct region is combined with (see the module doc): its own; when the
page does not allow overriding (7.4.8.5 bit 6 = 0) it must equal the page default, else
`malformed` (`b` = 1, `a` = the region's operator code) unless `lenientOp`. -/
def regionOp (st : PageState) (op : CombOp) (offset : Nat) (lenientOp : Bool := false) :
    Except Error CombOp :=
  if st.info.flags.opOverride || lenientOp || op == st.info.flags.defaultOp then .ok op
  else .error (Error.malformed .page offset op.toNat 1)

/-- Exact coverage and an all-white page make the source itself the OR result. -/
@[inline] def canReuse (st : PageState) (b : Bitmap) (x y : Nat) (op : CombOp) : Bool :=
  decide (st.white.isSome ∧ x = 0 ∧ y = 0 ∧ op = .or ∧
    b.width = st.bitmap.width ∧ b.height = st.bitmap.height)

/-- Reuse a full-page OR source when every destination bit is clear. -/
@[inline] def compose (st : PageState) (b : Bitmap) (x y : Nat) (op : CombOp) : Bitmap :=
  if st.canReuse b x y op then
    b.clearPadding
  else st.bitmap.combine b x y op

/-- Places a region bitmap `b` (8.2 step 5a): combines it into the page with its top-left
pixel at `(ri.x, ri.y)` and the operator of `regionOp`, clipped to the page (`combine`, C5).
On a page of unknown height the buffer first grows to `ri.y + b.height` rows (checked).
`ri.width`/`ri.height` are not used: the bitmap's own size is (for an unknown-length
generic region they agree with the decoded size, `decodeGenericSegment`). -/
def placeRegion (st : PageState) (ri : RegionInfo) (b : Bitmap) (offset : Nat := 0)
    (lenientOp : Bool := false) : Except Error PageState := do
  let op ← st.regionOp ri.op offset lenientOp
  let st ← st.ensureRows (ri.y + b.height) offset
  pure { st with bitmap := st.compose b ri.x ri.y op, white := none }

/-- Applies an end-of-stripe segment with end row `row` (7.4.10; checks in the module doc,
all `malformed` with `a` = `row`): records the end row and, for a page of unknown height,
grows the buffer to `row + 1` rows (checked). -/
def endOfStripe (st : PageState) (row : Nat) (offset : Nat := 0) : Except Error PageState := do
  if !st.info.striped then throw (Error.malformed .page offset row 2)
  let stripe ← match st.endRow with
    | some p =>
      if row ≤ p then throw (Error.malformed .page offset row 3)
      pure (row - p)
    | none => pure row
  if !st.unknownHeight && st.info.height ≤ row then
    throw (Error.malformed .page offset row 4)
  if st.info.maxStripe < stripe then throw (Error.malformed .page offset row 5)
  let st ← st.ensureRows (row + 1) offset
  pure { st with endRow := some row }

/-- The final height of the page: the page height, or for a page of unknown height the
last end row + 1 (`none` when no end-of-stripe segment arrived). -/
def finalHeight (st : PageState) : Option Nat :=
  if st.unknownHeight then st.endRow.map (· + 1) else some st.info.height

/-- The finished page bitmap (8.2, end of page): the buffer itself for a known height; for
an unknown height the first `last end row + 1` rows (the buffer always has at least that
many, `endOfStripe` grew it), and `malformed` (`b` = 6) when no end-of-stripe segment
arrived. Its raster as jbig2dec writes it is `(← st.finish).pbm st.defaultPixel`. -/
def finish (st : PageState) (offset : Nat := 0) : Except Error Bitmap :=
  match st.finalHeight with
  | some h => .ok (st.bitmap.cropTo h)
  | none => .error (Error.malformed .page offset 0 6)

end PageState

end JBIG2
