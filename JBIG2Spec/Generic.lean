import JBIG2Spec.Bitmap
import JBIG2Spec.MQ
import JBIG2.SegmentData
import JBIG2Encode.MQ

/-!
# Spec: generic region decoding with arithmetic coding (T.88 6.2.5)

Plan.md §4 (C6), §5.1, §5.2 "Generic regions". T.88 clauses (08/2018 numbering, see
`docs/standard.md`): 6.2.5.2 (coding order and edge conventions), 6.2.5.3 (the fixed
templates, Figures 3(a)–6, and the extended template of Amd 2, Figure 3(b)), 6.2.5.4 (the
adaptive template pixels and their field, Figure 7), 6.2.5.7 (decoding the bitmap, with
typical prediction TPGDON and the skip mask USESKIP/SKIP; the reused SLTP contexts are
Figures 8–11).

This is the **specification** the fast decoder (3.4, a sliding context register) is proved
equal to (C6) and the reference encoder (3.5) mirrors. It is literal and slow: one pixel at
a time, the context of a pixel is the value of the bitmap decoded so far at each offset of
the template (`contextOf`), read with `Spec.Bitmap.getI` — **every pixel outside the bitmap
reads 0** (6.2.5.2) and every pixel not yet decoded reads 0 (the bitmap starts all 0; the
admissibility rule below means no template pixel is ever ahead of the current one, see
`offsets_causal`).

## Procedure (6.2.5.7)

`decode p s cxs` with `p : Params`, an MQ decoder state `s` and the context list `cxs`
(`JBIG2.Spec.MQ`; passed in so that a symbol dictionary can continue its contexts, and
returned updated). First `validate p` (template and AT pixels, below); `none` if it fails.
Then, with `LTP = 0` and `GBREG` all 0, for each row `y = 0 … GBH − 1`:

* if `TPGDON = 1`: decode `SLTP` in the fixed context `Template.sltpContext` and set
  `LTP = LTP XOR SLTP`;
* if `LTP = 1`: the row is **typical** — every pixel of row `y` is set to the pixel above it
  (row −1 reads 0, so a typical row 0 is all 0); no other decision is decoded;
* otherwise, for `x = 0 … GBW − 1`: if `USESKIP` and `SKIP[x, y] = 1` the pixel is set to 0
  and nothing is decoded; else the pixel is the decision decoded in context
  `contextOf GBREG x y offsets`.

Loops are structurally recursive on the number of rows / pixels left (`rowLoop`,
`pixelLoop`, `copyLoop`); `decode` is total.

## Context bit order (adopted; binds 3.4 and 3.5)

`contextOf b x y [o₀, o₁, …]` = Σₖ `b(x + oₖ.x, y + oₖ.y)` · 2ᵏ: element `k` of the offset
list is bit `k` of the context. The lists below are in that order (bit 0 first; `Aᵢ` is the
`i`-th AT pixel of the header, `GBATXᵢ, GBATYᵢ`).

| bit | T0 (Fig. 3(a)) | T1 (Fig. 4) | T2 (Fig. 5) | T3 (Fig. 6) | extended (Fig. 3(b)) |
|---|---|---|---|---|---|
| 0 | (−1,0) | (−1,0) | (−1,0) | (−1,0) | (−1,0) |
| 1 | (−2,0) | (−2,0) | (−2,0) | (−2,0) | A1 |
| 2 | (−3,0) | (−3,0) | A1 | (−3,0) | A7 |
| 3 | (−4,0) | A1 | (1,−1) | (−4,0) | A8 |
| 4 | A1 | (2,−1) | (0,−1) | A1 | A10 |
| 5 | (2,−1) | (1,−1) | (−1,−1) | (1,−1) | A6 |
| 6 | (1,−1) | (0,−1) | (−2,−1) | (0,−1) | (1,−1) |
| 7 | (0,−1) | (−1,−1) | (1,−2) | (−1,−1) | (0,−1) |
| 8 | (−1,−1) | (−2,−1) | (0,−2) | (−2,−1) | (−1,−1) |
| 9 | (−2,−1) | (2,−2) | (−1,−2) | (−3,−1) | A3 |
| 10 | A2 | (1,−2) | | | A12 |
| 11 | A3 | (0,−2) | | | A9 |
| 12 | (1,−2) | (−1,−2) | | | A5 |
| 13 | (0,−2) | | | | A2 |
| 14 | (−1,−2) | | | | A4 |
| 15 | A4 | | | | A11 |

Nominal AT positions: T0 A1..A4 = (3,−1), (−3,−1), (2,−2), (−2,−2); T1 A1 = (3,−1);
T2, T3 A1 = (2,−1); extended A1..A12 = (−2,0), (0,−2), (−2,−1), (−1,−2), (1,−2), (2,−1),
(−3,0), (−4,0), (2,−2), (3,−1), (−2,−2), (−3,−1) — at these, the extended template forms
exactly the contexts of T0 with its nominal AT pixels (`#guard` below).
SLTP contexts (Figures 8–11, in this order): T0 `0x9B25`, T1 `0x0795`, T2 `0x00E5`,
T3 `0x0195`, extended `0x9B25` (T0's).

**Sources and cross-check** (no T.88 text read; secondary sources at the commits pinned in
`docs/standard.md` §1.2):
* T0–T3 order, nominal AT pixels and the SLTP constants: jbig2dec `jbig2_generic.c`
  (`jbig2_decode_generic_template{0,1,2,3}_unopt`: `out_byte`, `pd`, `ppd` masks and the AT
  shifts `<< 4, 10, 11, 15` / `<< 3` / `<< 2` / `<< 4`; `GB_stats[0x9B25]`, `[0x0795]`,
  `[0xE5]`, `[0x0195]` in the `_TPGDON` functions). hayro-jbig2 `decode/generic.rs`
  (`gather_template*_custom`, `sltp_context`) uses the identical order and constants
  (checked bit by bit). jbig2dec's own comment says the order is implementation dependent
  (6.2.5.3).
* SerenityOS `JBIG2Loader.cpp` (`compute_context_0..3`) uses a **different permutation**
  (AT pixels in the top bits, rows MSB-first) with SLTP constants `0x3395`, `0x03CD`,
  `0x0271`, `0x02C5`. The permutation is a relabelling of contexts, so the decoded bitmaps
  agree; what must agree is the pixel pattern of the SLTP context, and the `#guard`
  `sltp_matches_serenity` checks that each SerenityOS constant, read as a neighbourhood in
  SerenityOS's order, has context = our constant in our order (all four templates).
  The bit order matters for exchange of contexts only (symbol dictionaries retaining
  contexts, `decode`'s `cxs`) and for the fast decoder, which must reproduce it (C6).
* Extended template (Amd 2): jbig2dec does not implement it ("12 adaptive template pixels
  (NYI)"), nor does SerenityOS; the order is hayro-jbig2's (`EXTENDED_TEMPLATE_BITS =
  [1, 13, 9, 14, 12, 5, 2, 3, 11, 4, 15, 10]` for A1..A12, fixed pixels (−1,0)→0,
  (1,−1)→6, (0,−1)→7, (−1,−1)→8; SLTP context of template 0) — chosen there so that the
  nominal positions give template 0's contexts. hayro-jbig2 is the oracle for these streams.

## Adaptive pixels: admissibility (6.2.5.4, Figure 7) — decision

`ATAdmissible p` ⇔ `p.y < 0 ∨ (p.y = 0 ∧ p.x < 0)`: the AT pixel lies in a row above, or to
the left in the current row — a pixel already decoded. **Decision: an inadmissible AT pixel
makes `validate`, hence `decode`, return `none`** (jbig2dec: fatal "adaptive template pixel
is out of field", `pixel_outside_field`; hayro: `InvalidAtPixel`; SerenityOS:
`check_valid_adaptive_template_pixel`). The Figure 7 field also bounds the offsets to
`[-128, 127]`; for AT pixels read from a header (signed bytes, `ATPixel.WF`) that bound
holds by construction, so on parsed headers this rule rejects exactly what jbig2dec's
`pixel_outside_field` rejects. The spec does not add the bound: AT positions set by other
procedures (e.g. 6.7.5, `GBATX1 = −HDPW`, possibly < −128) are accepted when causal; 6.1
decides how such callers relate to jbig2dec (which casts `HDPW` to `int8`). By Plan §3
rule 5, 3.4 must accept exactly these AT pixels (a general path for non-nominal ones).
Also rejected by `validate`: GBTEMPLATE ≥ 4, EXTTEMPLATE with GBTEMPLATE ≠ 0, and an AT list
whose length is not 4 / 1 / 1 / 1 / 12. The nominal positions have no special status here.

**Skip mask.** `skip = some SKIP` is USESKIP = 1. SKIP is read with `Spec.Bitmap.get`
(0 outside), so its size is not checked (jbig2dec reads it the same way; SerenityOS rejects
a size mismatch — its only caller, 6.6.5.1, always passes HGW × HGH). Skipped pixels
consume no decision; typical rows ignore SKIP (as jbig2dec, SerenityOS).
-/

namespace JBIG2.Spec.Generic

open JBIG2 (ATPixel)
open JBIG2.Spec (Bitmap)
open JBIG2.Spec.MQ (State Contexts)

/-! ## Templates -/

/-- The five templates: GBTEMPLATE 0–3 (Figures 3(a), 4, 5, 6) and the extended template of
Amd 2 (EXTTEMPLATE = 1 with GBTEMPLATE = 0, Figure 3(b)). -/
inductive Template where
  /-- GBTEMPLATE = 0: 16 pixels, 4 adaptive. -/
  | t0
  /-- GBTEMPLATE = 1: 13 pixels, 1 adaptive. -/
  | t1
  /-- GBTEMPLATE = 2: 10 pixels, 1 adaptive. -/
  | t2
  /-- GBTEMPLATE = 3: 10 pixels, 1 adaptive. -/
  | t3
  /-- EXTTEMPLATE = 1 (GBTEMPLATE = 0): 16 pixels, 12 adaptive. -/
  | ext
  deriving Repr, DecidableEq, Inhabited

namespace Template

/-- The template selected by GBTEMPLATE and EXTTEMPLATE; `none` for GBTEMPLATE ≥ 4 or
EXTTEMPLATE with GBTEMPLATE ≠ 0. -/
def ofFlags (gbTemplate : Nat) (ext : Bool) : Option Template :=
  match gbTemplate, ext with
  | 0, false => some .t0
  | 0, true => some .ext
  | 1, false => some .t1
  | 2, false => some .t2
  | 3, false => some .t3
  | _, _ => none

/-- Number of AT pixels: 4, 1, 1, 1, 12. -/
def atCount : Template → Nat
  | .t0 => 4 | .t1 => 1 | .t2 => 1 | .t3 => 1 | .ext => 12

/-- Number of context bits: 16, 13, 10, 10, 16 (2^bits contexts). -/
def bits : Template → Nat
  | .t0 => 16 | .t1 => 13 | .t2 => 10 | .t3 => 10 | .ext => 16

/-- Number of contexts, `2 ^ bits`. -/
def contextCount (t : Template) : Nat := 2 ^ t.bits

/-- The context in which SLTP is decoded (Figures 8–11; the extended template reuses
template 0's): `0x9B25`, `0x0795`, `0x00E5`, `0x0195`, `0x9B25` (jbig2dec, hayro). -/
def sltpContext : Template → Nat
  | .t0 => 0x9B25 | .t1 => 0x0795 | .t2 => 0x00E5 | .t3 => 0x0195 | .ext => 0x9B25

/-- The nominal AT pixels (6.2.5.4). -/
def nominalAT : Template → List ATPixel
  | .t0 => [⟨3, -1⟩, ⟨-3, -1⟩, ⟨2, -2⟩, ⟨-2, -2⟩]
  | .t1 => [⟨3, -1⟩]
  | .t2 => [⟨2, -1⟩]
  | .t3 => [⟨2, -1⟩]
  | .ext => [⟨-2, 0⟩, ⟨0, -2⟩, ⟨-2, -1⟩, ⟨-1, -2⟩, ⟨1, -2⟩, ⟨2, -1⟩, ⟨-3, 0⟩, ⟨-4, 0⟩,
      ⟨2, -2⟩, ⟨3, -1⟩, ⟨-2, -2⟩, ⟨-3, -1⟩]

/-- An AT pixel as an offset. -/
def off (a : ATPixel) : Int × Int := (a.x, a.y)

/-- The template's offsets `(dx, dy)` **in context bit order** (element `k` is bit `k`, see
the module doc's table), with the AT pixels `as` substituted; `none` unless `as` has exactly
`atCount` elements. -/
def offsets : Template → List ATPixel → Option (List (Int × Int))
  | .t0, [a1, a2, a3, a4] => some
      [(-1, 0), (-2, 0), (-3, 0), (-4, 0), off a1, (2, -1), (1, -1), (0, -1), (-1, -1),
       (-2, -1), off a2, off a3, (1, -2), (0, -2), (-1, -2), off a4]
  | .t1, [a1] => some
      [(-1, 0), (-2, 0), (-3, 0), off a1, (2, -1), (1, -1), (0, -1), (-1, -1), (-2, -1),
       (2, -2), (1, -2), (0, -2), (-1, -2)]
  | .t2, [a1] => some
      [(-1, 0), (-2, 0), off a1, (1, -1), (0, -1), (-1, -1), (-2, -1), (1, -2), (0, -2),
       (-1, -2)]
  | .t3, [a1] => some
      [(-1, 0), (-2, 0), (-3, 0), (-4, 0), off a1, (1, -1), (0, -1), (-1, -1), (-2, -1),
       (-3, -1)]
  | .ext, [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] => some
      [(-1, 0), off a1, off a7, off a8, off a10, off a6, (1, -1), (0, -1), (-1, -1),
       off a3, off a12, off a9, off a5, off a2, off a4, off a11]
  | _, _ => none

end Template

/-! ## Adaptive-pixel admissibility (6.2.5.4, Figure 7) -/

/-- An offset is **causal**: it points to a row above, or to the left in the current row,
i.e. to a pixel decoded before the current one (raster order, 6.2.5.2). -/
def Causal (o : Int × Int) : Prop := o.2 < 0 ∨ (o.2 = 0 ∧ o.1 < 0)

instance : DecidablePred Causal := fun o => by unfold Causal; infer_instance

/-- An AT pixel is admissible when it is causal (see the module doc for the decision and
its sources). -/
def ATAdmissible (a : ATPixel) : Prop := Causal (a.x, a.y)

instance : DecidablePred ATAdmissible := fun a => by unfold ATAdmissible; infer_instance

/-! ## Parameters and validation -/

/-- Parameters of the generic region decoding procedure with MMR = 0 (6.2.2, Table 2). -/
structure Params where
  /-- GBW, the width of the region. -/
  width : Nat
  /-- GBH, the height of the region. -/
  height : Nat
  /-- GBTEMPLATE (0–3). -/
  gbTemplate : Nat
  /-- EXTTEMPLATE (Amd 2; only with GBTEMPLATE = 0). -/
  ext : Bool := false
  /-- TPGDON, typical prediction. -/
  tpgdon : Bool := false
  /-- GBAT: the AT pixels A1, A2, … in header order (4, 1, 1, 1 or 12 of them). -/
  atPixels : List ATPixel
  /-- USESKIP and SKIP: `some SKIP` when USESKIP = 1. -/
  skip : Option Bitmap := none
  deriving Repr, Inhabited

/-- Checks the template and the AT pixels: the template from GBTEMPLATE/EXTTEMPLATE, every AT
pixel admissible, exactly `atCount` of them. Returns the template and its offsets. -/
def validate (p : Params) : Option (Template × List (Int × Int)) :=
  match Template.ofFlags p.gbTemplate p.ext with
  | none => none
  | some t =>
    if p.atPixels.all (fun a => decide (ATAdmissible a)) then
      (t.offsets p.atPixels).map fun offs => (t, offs)
    else none

/-! ## Contexts -/

/-- The pixel at offset `o` from `(x, y)`; 0 outside the bitmap. -/
def pixelAt (b : Bitmap) (x y : Nat) (o : Int × Int) : Bool :=
  b.getI ((x : Int) + o.1) ((y : Int) + o.2)

/-- The context of pixel `(x, y)`: Σₖ `pixelAt b x y oₖ` · 2ᵏ over the offsets in bit
order (element 0 is the least significant bit). -/
def contextOf (b : Bitmap) (x y : Nat) : List (Int × Int) → Nat
  | [] => 0
  | o :: os => (pixelAt b x y o).toNat + 2 * contextOf b x y os

/-- Whether SKIP marks pixel `(x, y)` (never, without USESKIP). -/
def skipAt (skip : Option Bitmap) (x y : Nat) : Bool :=
  match skip with
  | none => false
  | some sk => sk.get x y

/-! ## Decoding (6.2.5.7) -/

/-- Decodes pixels `x, x+1, …` (`n` of them) of row `y`, left to right (step 3 d). -/
def pixelLoop (offs : List (Int × Int)) (skip : Option Bitmap) (y : Nat) :
    (n x : Nat) → Bitmap → State → Contexts → Bitmap × State × Contexts
  | 0, _, b, s, cxs => (b, s, cxs)
  | n + 1, x, b, s, cxs =>
    if skipAt skip x y then
      pixelLoop offs skip y n (x + 1) (b.set x y false) s cxs
    else
      let (d, s, cxs) := MQ.decode s cxs (contextOf b x y offs)
      pixelLoop offs skip y n (x + 1) (b.set x y d) s cxs

/-- Sets pixels `x, x+1, …` (`n` of them) of row `y` to the pixel above (row −1 reads 0):
a typical row (step 3 c). -/
def copyLoop (y : Nat) : (n x : Nat) → Bitmap → Bitmap
  | 0, _, b => b
  | n + 1, x, b => copyLoop y n (x + 1) (b.set x y (b.getI x ((y : Int) - 1)))

/-- Step 3 b: with TPGDON, decode SLTP in the template's fixed context and toggle `LTP`;
without, `LTP` stays as it is. -/
def ltpStep (t : Template) (tpgdon : Bool) (ltp : Bool) (s : State) (cxs : Contexts) :
    Bool × State × Contexts :=
  if tpgdon then
    let (sltp, s, cxs) := MQ.decode s cxs t.sltpContext
    (Bool.xor ltp sltp, s, cxs)
  else (ltp, s, cxs)

/-- Decodes rows `y, y+1, …` (`n` of them), carrying `LTP` (step 3). -/
def rowLoop (t : Template) (offs : List (Int × Int)) (tpgdon : Bool) (skip : Option Bitmap)
    (w : Nat) : (n y : Nat) → (ltp : Bool) → Bitmap → State → Contexts →
    Bitmap × State × Contexts
  | 0, _, _, b, s, cxs => (b, s, cxs)
  | n + 1, y, ltp, b, s, cxs =>
    match ltpStep t tpgdon ltp s cxs with
    | (ltp, s, cxs) =>
      if ltp then
        rowLoop t offs tpgdon skip w n (y + 1) ltp (copyLoop y w 0 b) s cxs
      else
        match pixelLoop offs skip y w 0 b s cxs with
        | (b, s, cxs) => rowLoop t offs tpgdon skip w n (y + 1) ltp b s cxs

/-- The generic region decoding procedure with MMR = 0 (6.2.5.7), from MQ state `s` and
contexts `cxs` (indexed by context value; a list shorter than `contextCount` reads the
initial state beyond its end, `JBIG2.Spec.MQ.Contexts.get`). Returns GBREG, the MQ state and
the contexts after the region, or `none` when `validate p` fails. -/
def decode (p : Params) (s : State) (cxs : Contexts) : Option (Bitmap × State × Contexts) :=
  match validate p with
  | none => none
  | some (t, offs) =>
    some (rowLoop t offs p.tpgdon p.skip p.width p.height 0 false
      (Bitmap.new p.width p.height false) s cxs)

/-- The number of contexts the region uses (`2 ^ bits` of its template), 0 when invalid. -/
def contextCount (p : Params) : Nat :=
  match validate p with
  | none => 0
  | some (t, _) => t.contextCount

/-- Decodes a region alone: `INITDEC` on `data` and `contextCount p` fresh contexts (E.3.7);
the bitmap only. -/
def decodeFresh (p : Params) (data : List UInt8) : Option Bitmap :=
  (decode p (MQ.initdec data) (MQ.freshContexts (contextCount p))).map (·.1)

/-! ## Theorems -/

/-- `decode` fails exactly when validation fails. -/
theorem decode_isSome (p : Params) (s : State) (cxs : Contexts) :
    (decode p s cxs).isSome = (validate p).isSome := by
  unfold decode
  split <;> simp_all

/-- `pixelLoop` keeps the dimensions. -/
theorem pixelLoop_dims (offs : List (Int × Int)) (skip : Option Bitmap) (y : Nat) :
    ∀ (n x : Nat) (b : Bitmap) (s : State) (cxs : Contexts),
      (pixelLoop offs skip y n x b s cxs).1.width = b.width ∧
      (pixelLoop offs skip y n x b s cxs).1.height = b.height
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, x, b, s, cxs => by
    unfold pixelLoop
    split
    · have := pixelLoop_dims offs skip y n (x + 1) (b.set x y false) s cxs
      simp only [Bitmap.width_set, Bitmap.height_set] at this; exact this
    · have := pixelLoop_dims offs skip y n (x + 1)
        (b.set x y (MQ.decode s cxs (contextOf b x y offs)).1)
        (MQ.decode s cxs (contextOf b x y offs)).2.1 (MQ.decode s cxs (contextOf b x y offs)).2.2
      simp only [Bitmap.width_set, Bitmap.height_set] at this; exact this

/-- `copyLoop` keeps the dimensions. -/
theorem copyLoop_dims (y : Nat) :
    ∀ (n x : Nat) (b : Bitmap), (copyLoop y n x b).width = b.width ∧
      (copyLoop y n x b).height = b.height
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, x, b => by
    unfold copyLoop
    have := copyLoop_dims y n (x + 1) (b.set x y (b.getI x ((y : Int) - 1)))
    simp only [Bitmap.width_set, Bitmap.height_set] at this; exact this

/-- `rowLoop` keeps the dimensions. -/
theorem rowLoop_dims (t : Template) (offs : List (Int × Int)) (tpgdon : Bool)
    (skip : Option Bitmap) (w : Nat) :
    ∀ (n y : Nat) (ltp : Bool) (b : Bitmap) (s : State) (cxs : Contexts),
      (rowLoop t offs tpgdon skip w n y ltp b s cxs).1.width = b.width ∧
      (rowLoop t offs tpgdon skip w n y ltp b s cxs).1.height = b.height
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, y, ltp, b, s, cxs => by
    unfold rowLoop
    split
    rename_i l s' c' _
    split
    · obtain ⟨h1, h2⟩ := copyLoop_dims y w 0 b
      rw [← h1, ← h2]; exact rowLoop_dims t offs tpgdon skip w n _ _ _ _ _
    · split
      rename_i b' s'' c'' hp
      obtain ⟨h1, h2⟩ := pixelLoop_dims offs skip y w 0 b s' c'
      rw [hp] at h1 h2
      rw [← h1, ← h2]; exact rowLoop_dims t offs tpgdon skip w n _ _ _ _ _

/-- The decoded region has the declared size `GBW × GBH`. -/
theorem decode_dims {p : Params} {s : State} {cxs : Contexts}
    {r : Bitmap × State × Contexts} (h : decode p s cxs = some r) :
    r.1.width = p.width ∧ r.1.height = p.height := by
  unfold decode at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    exact rowLoop_dims _ _ _ _ _ _ _ _ _ _ _

/-- The offsets of a template have `bits` elements. -/
theorem offsets_length {t : Template} {as : List ATPixel} {offs : List (Int × Int)}
    (h : t.offsets as = some offs) : offs.length = t.bits := by
  unfold Template.offsets at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- With admissible AT pixels every template offset is causal: the context of a pixel
reads only pixels decoded before it. -/
theorem offsets_causal {t : Template} {as : List ATPixel} {offs : List (Int × Int)}
    (h : t.offsets as = some offs) (hA : ∀ a ∈ as, ATAdmissible a) :
    ∀ o ∈ offs, Causal o := by
  unfold Template.offsets at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    intro o ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA <;>
    (repeat' (first | (rcases ho with rfl | ho) | subst ho)) <;>
    first | decide | assumption | (exact hA) | (simp_all [ATAdmissible, Template.off])

/-- Validation yields offsets that are all causal. -/
theorem validate_causal {p : Params} {t : Template} {offs : List (Int × Int)}
    (h : validate p = some (t, offs)) : ∀ o ∈ offs, Causal o := by
  unfold validate at h
  split at h
  · cases h
  · split at h
    · rename_i hall
      rcases ho : Template.offsets _ p.atPixels with _ | offs'
      · rw [ho] at h; cases h
      · rw [ho] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine offsets_causal ho ?_
        intro a ha
        simpa using List.all_eq_true.mp hall a ha
    · cases h

/-- A context value is below `2 ^ (number of offsets)`. -/
theorem contextOf_lt (b : Bitmap) (x y : Nat) :
    ∀ offs : List (Int × Int), contextOf b x y offs < 2 ^ offs.length
  | [] => by simp [contextOf]
  | o :: os => by
    have := contextOf_lt b x y os
    have : (pixelAt b x y o).toNat ≤ 1 := by cases pixelAt b x y o <;> decide
    simp only [contextOf, List.length_cons, Nat.pow_succ]
    omega

/-- The SLTP context is a valid context of the template. -/
theorem sltpContext_lt (t : Template) : t.sltpContext < t.contextCount := by
  cases t <;> decide

/-- The nominal AT pixels are admissible and have the template's count. -/
theorem nominalAT_ok (t : Template) :
    (t.nominalAT.all fun a => decide (ATAdmissible a)) = true ∧
      t.nominalAT.length = t.atCount := by
  cases t <;> decide

/-! ## Checks -/

section Checks

/-- A test bitmap with an irregular pattern. -/
private def testBitmap : Bitmap :=
  Bitmap.ofFn 13 5 fun x y => (x * 7 + y * 13 + x * y * 3) % 5 < 2

/-- Pixel as a number (0 outside, negative coordinates included). -/
private def px (b : Bitmap) (x y : Int) : Nat := (b.getI x y).toNat

/-- jbig2dec's `pd`/`ppd` register for row `y` at column `x`: bit `i` = pixel
`(x + 15 − i, y)` (`jbig2_decode_generic_template*_unopt`). -/
private def reg (b : Bitmap) (x y : Int) : Nat :=
  (List.range 32).foldl (fun acc (i : Nat) => acc + px b (x + 15 - i) y * 2 ^ i) 0

/-- jbig2dec's `out_byte`: bit `i` = pixel `(x − 1 − i, y)`. -/
private def outByte (b : Bitmap) (x y : Int) : Nat :=
  (List.range 16).foldl (fun acc (i : Nat) => acc + px b (x - 1 - i) y * 2 ^ i) 0

/-- jbig2dec's `CONTEXT` formulas, transcribed from the `_unopt` decoders. -/
private def jbig2decContext (t : Nat) (ats : List ATPixel) (b : Bitmap) (x y : Int) : Nat :=
  let a (i : Nat) : Nat := let p := ats.getD i ⟨0, 0⟩; px b (x + p.x) (y + p.y)
  let pd := reg b x (y - 1)
  let ppd := reg b x (y - 2)
  let ob := outByte b x y
  match t with
  | 0 => (ob &&& 0x000F) ||| (a 0 <<< 4) ||| ((pd >>> 8) &&& 0x03E0) ||| (a 1 <<< 10) |||
      (a 2 <<< 11) ||| ((ppd >>> 2) &&& 0x7000) ||| (a 3 <<< 15)
  | 1 => (ob &&& 0x0007) ||| (a 0 <<< 3) ||| ((pd >>> 9) &&& 0x01F0) |||
      ((ppd >>> 4) &&& 0x1E00)
  | 2 => (ob &&& 0x003) ||| (a 0 <<< 2) ||| ((pd >>> 11) &&& 0x078) ||| ((ppd >>> 7) &&& 0x380)
  | _ => (ob &&& 0x00F) ||| (a 0 <<< 4) ||| ((pd >>> 9) &&& 0x3E0)

/-- Every pixel of `b`: spec context = jbig2dec's, for template `t` with AT pixels `at`. -/
private def agreesWithJbig2dec (t : Template) (tn : Nat) (ats : List ATPixel) (b : Bitmap) :
    Bool :=
  match t.offsets ats with
  | none => false
  | some offs =>
    (List.range b.height).all fun y => (List.range b.width).all fun x =>
      contextOf b x y offs == jbig2decContext tn ats b x y

-- Nominal and custom AT pixels, all four templates, every pixel of the test bitmap.
#guard agreesWithJbig2dec .t0 0 (Template.nominalAT .t0) testBitmap
#guard agreesWithJbig2dec .t0 0 [⟨-1, -1⟩, ⟨-5, -3⟩, ⟨4, -1⟩, ⟨-7, 0⟩] testBitmap
#guard agreesWithJbig2dec .t1 1 (Template.nominalAT .t1) testBitmap
#guard agreesWithJbig2dec .t1 1 [⟨-6, -2⟩] testBitmap
#guard agreesWithJbig2dec .t2 2 (Template.nominalAT .t2) testBitmap
#guard agreesWithJbig2dec .t2 2 [⟨5, -3⟩] testBitmap
#guard agreesWithJbig2dec .t3 3 (Template.nominalAT .t3) testBitmap
#guard agreesWithJbig2dec .t3 3 [⟨-3, 0⟩] testBitmap

-- One pixel per template, against a value worked out from jbig2dec's formula.
#guard (Template.offsets .t2 (Template.nominalAT .t2)).map
  (contextOf (Bitmap.ofFn 4 2 fun x y => [[true, false, true, true],
    [false, true, true, false]].getD y [] |>.getD x false) 2 1) == some 89

/-- The extended template at its nominal AT pixels forms template 0's contexts (hayro). -/
private def extMatchesT0 (b : Bitmap) : Bool :=
  match Template.offsets .ext (Template.nominalAT .ext),
      Template.offsets .t0 (Template.nominalAT .t0) with
  | some e, some z =>
    (List.range b.height).all fun y => (List.range b.width).all fun x =>
      contextOf b x y e == contextOf b x y z
  | _, _ => false

#guard extMatchesT0 testBitmap

/-- hayro's extended-template formula: fixed pixels at bits 0, 6, 7, 8 and A1..A12 at bits
`[1, 13, 9, 14, 12, 5, 2, 3, 11, 4, 15, 10]` (`decode_bitmap_extended_template`). -/
private def hayroExtContext (ats : List ATPixel) (b : Bitmap) (x y : Int) : Nat :=
  let fixed := px b (x - 1) y + px b (x + 1) (y - 1) * 2 ^ 6 + px b x (y - 1) * 2 ^ 7 +
    px b (x - 1) (y - 1) * 2 ^ 8
  let bitsOf := [1, 13, 9, 14, 12, 5, 2, 3, 11, 4, 15, 10]
  ((List.range 12).foldl (fun acc i =>
    let p := ats.getD i ⟨0, 0⟩
    acc + px b (x + p.x) (y + p.y) * 2 ^ (bitsOf.getD i 0)) fixed)

private def extAgreesWithHayro (ats : List ATPixel) (b : Bitmap) : Bool :=
  match Template.offsets .ext ats with
  | none => false
  | some offs =>
    (List.range b.height).all fun y => (List.range b.width).all fun x =>
      contextOf b x y offs == hayroExtContext ats b x y

#guard extAgreesWithHayro (Template.nominalAT .ext) testBitmap
#guard extAgreesWithHayro [⟨-5, 0⟩, ⟨0, -3⟩, ⟨-2, -4⟩, ⟨-1, -1⟩, ⟨7, -2⟩, ⟨2, -1⟩, ⟨-3, 0⟩,
  ⟨-4, -1⟩, ⟨2, -3⟩, ⟨3, -2⟩, ⟨-6, -2⟩, ⟨-3, -1⟩] testBitmap

/-- SerenityOS's context orders (`compute_context_0..3`), bit 0 first, nominal AT pixels. -/
private def serenityOrder : Template → List (Int × Int)
  | .t0 => [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (2, -1), (1, -1), (0, -1), (-1, -1), (-2, -1),
      (1, -2), (0, -2), (-1, -2), (-2, -2), (2, -2), (-3, -1), (3, -1)]
  | .t1 => [(-1, 0), (-2, 0), (-3, 0), (2, -1), (1, -1), (0, -1), (-1, -1), (-2, -1),
      (2, -2), (1, -2), (0, -2), (-1, -2), (3, -1)]
  | .t2 => [(-1, 0), (-2, 0), (1, -1), (0, -1), (-1, -1), (-2, -1), (1, -2), (0, -2),
      (-1, -2), (2, -1)]
  | _ => [(-1, 0), (-2, 0), (-3, 0), (-4, 0), (1, -1), (0, -1), (-1, -1), (-2, -1),
      (-3, -1), (2, -1)]

/-- SerenityOS's SLTP constants (Figures 8–11 in its order). -/
private def serenitySltp : Template → Nat
  | .t0 => 0b0011001110010101
  | .t1 => 0b0001111001101
  | .t2 => 0b1001110001
  | _ => 0b1011000101

/-- The neighbourhood whose pixel at `order[k]` around `(8, 4)` is bit `k` of `c`. -/
private def neighbourhood (order : List (Int × Int)) (c : Nat) : Bitmap :=
  Bitmap.ofFn 16 6 fun x y =>
    (List.range order.length).any fun k =>
      let o := order.getD k (0, 0)
      (8 : Int) + o.1 == (x : Int) && (4 : Int) + o.2 == (y : Int) && c / 2 ^ k % 2 == 1

/-- SerenityOS's SLTP constant, as a neighbourhood, has our SLTP context in our order. -/
private def sltpMatchesSerenity (t : Template) : Bool :=
  match t.offsets t.nominalAT with
  | none => false
  | some offs => contextOf (neighbourhood (serenityOrder t) (serenitySltp t)) 8 4 offs ==
      t.sltpContext

#guard sltpMatchesSerenity .t0 && sltpMatchesSerenity .t1 && sltpMatchesSerenity .t2 &&
  sltpMatchesSerenity .t3

-- Admissibility: jbig2dec's `pixel_outside_field` on every signed-byte pair.
#guard (List.range 256).all fun i => (List.range 256).all fun j =>
  let x : Int := (i : Int) - 128
  let y : Int := (j : Int) - 128
  decide (ATAdmissible ⟨x, y⟩) ==
    ((y < -128 || y > 0 || x < -128 || (y < 0 && x > 127) || (y == 0 && x >= 0)) == false)

-- Validation.
#guard (validate { width := 1, height := 1, gbTemplate := 0, atPixels := Template.nominalAT .t0 }).isSome
#guard (validate { width := 1, height := 1, gbTemplate := 1, atPixels := [⟨0, 0⟩] }).isNone
#guard (validate { width := 1, height := 1, gbTemplate := 1, atPixels := [⟨5, 0⟩] }).isNone
#guard (validate { width := 1, height := 1, gbTemplate := 2, atPixels := [⟨5, 1⟩] }).isNone
#guard (validate { width := 1, height := 1, gbTemplate := 2, atPixels := [⟨-200, 0⟩] }).isSome
#guard (validate { width := 1, height := 1, gbTemplate := 3, atPixels := [] }).isNone
#guard (validate { width := 1, height := 1, gbTemplate := 0, atPixels := [⟨-1, 0⟩] }).isNone
#guard (validate { width := 1, height := 1, gbTemplate := 4, atPixels := [⟨-1, 0⟩] }).isNone
#guard (validate { width := 1, height := 1, gbTemplate := 1, ext := true, atPixels := [] }).isNone
#guard (validate
  { width := 1, height := 1, gbTemplate := 0, ext := true, atPixels := Template.nominalAT .ext }
  ).isSome

/-! Decoding hand-built MQ streams. The 4 × 2 region, GBTEMPLATE = 2, nominal A1 = (2, −1):

    row 0: 1 0 1 1
    row 1: 0 1 1 0

Contexts by hand (bit order of the table): row 0 — x0: 0; x1: (−1,0) = 1 → 1; x2: (−2,0) = 1
→ 2; x3: (−1,0) = 1 → 1. Row 1 — x0: A1 (2,0) = 1 → 4, (0,−1) = 1 → 16: 20; x1: A1 (3,0)
→ 4, (1,−1) = (2,0) → 8, (−1,−1) = (0,0) → 32: 44; x2: (−1,0) → 1, (1,−1) = (3,0) → 8,
(0,−1) = (2,0) → 16, (−2,−1) = (0,0) → 64: 89; x3: (−1,0) → 1, (−2,0) → 2, (0,−1) = (3,0)
→ 16, (−1,−1) = (2,0) → 32: 51. -/

private def rowsOf (w : Nat) (rows : List (List Bool)) : Bitmap :=
  Bitmap.ofFn w rows.length fun x y => (rows.getD y []).getD x false

private def target : Bitmap :=
  rowsOf 4 [[true, false, true, true], [false, true, true, false]]

private def t2Params : Params := { width := 4, height := 2, gbTemplate := 2, atPixels := [⟨2, -1⟩] }

private def handPairs : List (Nat × Bool) :=
  [(0, true), (1, false), (2, true), (1, true), (20, false), (44, true), (89, true), (51, false)]

#guard decodeFresh t2Params (JBIG2.Encode.MQ.encodeFresh 1024 handPairs) == some target

-- Skip: SKIP marks (1, 0) and (3, 1); those pixels consume no decision and read 0.
#guard decodeFresh { t2Params with skip := some (rowsOf 4 [[false, true, false, false],
    [false, false, false, true]]) }
  (JBIG2.Encode.MQ.encodeFresh 1024
    [(0, true), (2, true), (1, true), (20, false), (44, true), (89, true)]) == some target

-- TPGDON, 4 × 3: row 0 typical (SLTP = 1: all 0), row 1 decoded (SLTP = 1 toggles LTP
-- back to 0; rows above are 0, so contexts 0, 1, 2, 1), row 2 typical (SLTP = 1: copy).
#guard decodeFresh { t2Params with height := 3, tpgdon := true }
  (JBIG2.Encode.MQ.encodeFresh 1024
    [(0xE5, true), (0xE5, true), (0, true), (1, false), (2, true), (1, true), (0xE5, true)]) ==
  some (rowsOf 4 [[false, false, false, false], [true, false, true, true],
    [true, false, true, true]])

/-- Decision pairs that make the spec decode `b` (pixels in raster order, contexts from the
spec; no TPGDON, no skip). -/
private def pairsFor (offs : List (Int × Int)) (b : Bitmap) : List (Nat × Bool) :=
  (List.range b.height).flatMap fun y => (List.range b.width).map fun x =>
    (contextOf b x y offs, b.get x y)

/-- Encode `b` with the spec's contexts and decode it back. -/
private def roundTrips (t : Nat) (ext : Bool) (ats : List ATPixel) (b : Bitmap) : Bool :=
  let p : Params := { width := b.width, height := b.height, gbTemplate := t, ext := ext, atPixels := ats }
  match validate p with
  | none => false
  | some (tt, offs) =>
    decodeFresh p (JBIG2.Encode.MQ.encodeFresh tt.contextCount (pairsFor offs b)) == some b

#guard roundTrips 0 false (Template.nominalAT .t0) testBitmap
#guard roundTrips 0 false [⟨-1, -1⟩, ⟨-5, -3⟩, ⟨4, -1⟩, ⟨-7, 0⟩] testBitmap
#guard roundTrips 1 false (Template.nominalAT .t1) testBitmap
#guard roundTrips 2 false [⟨5, -3⟩] testBitmap
#guard roundTrips 3 false (Template.nominalAT .t3) testBitmap
#guard roundTrips 0 true [⟨-5, 0⟩, ⟨0, -3⟩, ⟨-2, -4⟩, ⟨-1, -1⟩, ⟨7, -2⟩, ⟨2, -1⟩, ⟨-3, 0⟩,
  ⟨-4, -1⟩, ⟨2, -3⟩, ⟨3, -2⟩, ⟨-6, -2⟩, ⟨-3, -1⟩] testBitmap

end Checks

end JBIG2.Spec.Generic
