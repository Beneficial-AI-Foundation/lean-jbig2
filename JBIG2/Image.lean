import JBIG2.Decode

/-!
# The consumer API: pages and the PDF sample convention (Plan.md §1 "What we build", §9; T.88 7.4.8, Annex D.3; ISO 32000-1 §7.4.7; task 7.1)

`import JBIG2.Image` gives a consumer everything it needs (`docs/api.md`):

* the entry points of `JBIG2/Decode.lean`: `decodeEmbedded L globals data opt` (a PDF
  `/JBIG2Decode` image stream and its optional `/JBIG2Globals`, one `Page`) and
  `decodeFile L bytes opt` (a JBIG2 file, `Array Page`), with `DecodeOptions` (`strict` = `{}`,
  `lenient`, page selection);
* `Limits` (`JBIG2/Limits.lean`) and `Error` (`JBIG2/Error.lean`, errors as data);
* the `Page` accessors below and the PDF helpers.

## The page layout (`Page`)

`Page.width` × `Page.height` pixels; `Page.rows` holds `height` rows of `Page.stride` =
`⌈width / 8⌉` bytes, row 0 (the top) first, **most significant bit first**, **1 = black**
(the JBIG2 convention, T.88 6.2), and **every padding bit 0** (the bits of a row's last
byte beyond `width`; `Bitmap.pbm b false`). That is the raster of a PBM P4 file without its
header. (jbig2dec's `--hash` uses padding bits equal to the page's default pixel:
`p.bitmap.pbm p.defaultPixel`.) `Page.xRes` / `Page.yRes` are the page information
segment's resolutions in pixels per metre (7.4.8.3, 7.4.8.4), 0 when unknown; real streams
often carry 0 or garbage there (Gotchas 0.6). `Page.defaultPixel` is the page's default
pixel value (7.4.8.5), the colour of every pixel no region painted.

## The PDF sample convention (`Page.toPdfSamples`)

JBIG2 codes black as 1. A 1-bit PDF image sample of 0 is black under the default `/Decode
[0 1]` (DeviceGray). ISO 32000-1 §7.4.7 does not say which way the filter's output goes;
PDF readers (pdf.js, MuPDF, poppler, PDFium) **invert** the decoded bits, so that JBIG2 black
shows black (`docs/standard.md` §6; Plan.md §9: confirmed against two readers at M7, task
7.3). `Page.toPdfSamples p decodeInverted` is the page as the 1-bit DeviceGray values a PDF
reader paints, with the image dictionary's `/Decode` already applied:

* `decodeInverted = false` (no `/Decode`, or `[0 1]`): value = 1 − JBIG2 pixel, i.e. the
  filter's output itself — 0 = black;
* `decodeInverted = true` (`/Decode [1 0]`): value = JBIG2 pixel — the image shows inverted
  (JBIG2 black is painted white).

Layout as `Page.rows` (stride, MSB first, padding bits 0).

**`/ImageMask true` (stencil masks).** The samples of a stencil mask are the filter's
output, and with `/Decode [0 1]` a sample of 0 marks the area painted with the current
colour (`[1 0]`: a sample of 1). So the painted pixels are exactly the **0 bits of
`toPdfSamples p decodeInverted`** for either `/Decode`; with the default `/Decode` these are
the JBIG2 black pixels (1 bits of `Page.rows`). The consumer composes the mask; nothing here
depends on the colour space.

## Dimensions (`Page.checkDims`)

The image dictionary's `/Width` and `/Height` must be re-validated against the decoded page
(Plan.md §9; corpus: pdfium `bug_674771` declares 400×400 for a 3562×851 page).
`Page.checkDims p w h`: width differing is `malformed`, stage `decode`, `a` = the page's
width, `b = 4`; height differing (width equal) `a` = the page's height, `b = 5`. What to do
then (reject, crop, pad) is the consumer's choice. Note that `decodeEmbedded` has already
allocated the page under `Limits`: to refuse a large stream before decoding, pass limits
derived from the dictionary's dimensions (`maxPageSide`, `maxPageArea`, `maxDecodedBytes`).

## Error codes of stage `decode`

All `malformed`, offset 0: `b = 1` an embedded stream with no page (`a = 0`); `b = 2` an
embedded stream with several pages, strict (`a` = their count); `b = 3` a selected page
that the stream lacks (`a` = its number); `b = 4`, `b = 5` `checkDims` (above).
-/

namespace JBIG2

namespace Bitmap

/-- The bitmap with every pixel inverted (black ↔ white). The padding bits are inverted too;
they are don't-care (`JBIG2/Bitmap.lean`). -/
def invert (b : Bitmap) : Bitmap where
  width := b.width
  height := b.height
  data := ⟨b.data.data.map (· ^^^ 0xFF)⟩
  size_eq := by
    have h := b.size_eq
    simp only [ByteArray.size, Array.size_map] at h ⊢
    exact h

/-- Inverting keeps the width. -/
@[simp] theorem width_invert (b : Bitmap) : b.invert.width = b.width := rfl

/-- Inverting keeps the height. -/
@[simp] theorem height_invert (b : Bitmap) : b.invert.height = b.height := rfl

end Bitmap

namespace Page

/-- The page width in pixels (the page information segment's width, 7.4.8.1). -/
def width (p : Page) : Nat := p.bitmap.width

/-- The page height in pixels (the declared height, or for a striped page of unknown height
the last end row + 1, 7.4.8.2). -/
def height (p : Page) : Nat := p.bitmap.height

/-- The bytes of one row of `rows`: `⌈width / 8⌉`. -/
def stride (p : Page) : Nat := Bitmap.strideOf p.width

/-- The packed rows (module doc): `height` rows of `stride` bytes, MSB first, 1 = black,
padding bits 0. -/
def rows (p : Page) : ByteArray := p.bitmap.pbm false

/-- The pixel at column `x`, row `y` (`true` = black; `false` outside the page). -/
def get (p : Page) (x y : Nat) : Bool := p.bitmap.get x y

/-- The X resolution in pixels per metre (7.4.8.3; 0 = unknown). -/
def xRes (p : Page) : Nat := p.info.xRes

/-- The Y resolution in pixels per metre (7.4.8.4; 0 = unknown). -/
def yRes (p : Page) : Nat := p.info.yRes

/-- The page as the 1-bit DeviceGray values a PDF reader paints (module doc, "The PDF sample
convention"): with `decodeInverted = false` (`/Decode [0 1]`, the default) the inverted
JBIG2 pixels (0 = black), with `decodeInverted = true` (`/Decode [1 0]`) the JBIG2 pixels.
Layout as `rows`; padding bits 0. For an `/ImageMask` stencil the painted pixels are the 0
bits. -/
def toPdfSamples (p : Page) (decodeInverted : Bool := false) : ByteArray :=
  if decodeInverted then p.rows else p.bitmap.invert.pbm false

/-- Checks the page against the image dictionary's `/Width` `w` and `/Height` `h` (module
doc, "Dimensions"): `malformed`, stage `decode`, `a` = the page's width and `b = 4`, or `a`
= the page's height and `b = 5`, when they differ. -/
def checkDims (p : Page) (w h : Nat) : Except Error Unit :=
  if p.width ≠ w then .error (Error.malformed .decode 0 p.width 4)
  else if p.height ≠ h then .error (Error.malformed .decode 0 p.height 5)
  else .ok ()

/-- `checkDims` succeeds exactly when the dimensions agree. -/
theorem checkDims_ok_iff (p : Page) (w h : Nat) :
    p.checkDims w h = .ok () ↔ p.width = w ∧ p.height = h := by
  unfold checkDims
  by_cases hw : p.width = w <;> by_cases hh : p.height = h <;> simp [hw, hh]

end Page

end JBIG2
