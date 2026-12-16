import JBIG2Spec.Generic
import JBIG2Encode.MQ

/-!
# Spec: generic refinement region decoding (T.88 6.3)

Plan.md §4 (C8), §5.2. T.88 clauses (08/2018 numbering, see `docs/standard.md`): 6.3.2
(input parameters, Table 6), 6.3.5.3 (the fixed and adaptive templates: Figure 12, the
13-pixel template with the AT pixels at their nominal locations, and Figure 13, the 10-pixel
template), 6.3.5.6 (decoding the refinement bitmap, with typical prediction TPGRON; the reused
SLTP contexts are Figures 14 and 15, the 3 × 3 typical-prediction window Figure 16).
**The T.88 text was not available**: the figures are known from secondary sources only
(SerenityOS quotes the figure captions and step texts; see the bit-order table below).

This is the **specification** the fast refinement decoder (4.2) is proved equal to (C8, 4.4)
and the reference encoder (4.3) mirrors. It follows `JBIG2.Spec.Generic` closely: literal and
slow, one pixel at a time; the context of a pixel is read with `Spec.Bitmap.getI` from the
region decoded so far (**0 outside, and 0 where not yet decoded** — the region starts all 0
and the region offsets are causal, `offsets_causal`) and from the reference bitmap GRREFERENCE
at `(x − GRREFERENCEDX + dx, y − GRREFERENCEDY + dy)` (**0 outside** the reference).

## Procedure (6.3.5.6)

`decode p s cxs` with `p : Params`, an MQ decoder state `s` and the context list `cxs`
(passed in so that text regions and symbol dictionaries can share the refinement contexts
across calls, and returned updated). First `validate p` (template and AT pixels, below);
`none` if it fails. Then, with `LTP = 0` and `GRREG` all 0, for each row `y = 0 … GRH − 1`:

* if `TPGRON = 1`: decode `SLTP` in the fixed context `Template.sltpContext` and set
  `LTP = LTP XOR SLTP`;
* for `x = 0 … GRW − 1`: if `LTP = 1` and the 3 × 3 window of the reference centred at
  `(x − DX, y − DY)` (`window3`, reference pixels 0 outside) is uniform, the pixel takes that
  value and nothing is decoded (`typicalValue`, TPGRPIX/TPGRVAL); otherwise the pixel is the
  decision decoded in context `contextOf GRREG GRREFERENCE DX DY x y offsets`.

With `LTP = 0` every pixel is decoded. Loops are structurally recursive on the number of rows
/ pixels left (`rowLoop`, `pixelLoop`); `decode` is total.

## Context bit order (adopted; binds 4.2, 4.3, 4.4)

`contextOf` = `Generic.contextOf GRREG x y region` + 2^|region| · `refContext GRREFERENCE
(x − DX) (y − DY) reference`, i.e. bit `k` of the context is the pixel at offset `k` of the
concatenation `region ++ reference` (region pixels in the low bits). Offsets `(dx, dy)`;
`R` = region (GRREG), `F` = reference (GRREFERENCE, relative to `(x − DX, y − DY)`); `A1` =
(GRATX1, GRATY1) in the region, `A2` = (GRATX2, GRATY2) in the reference.

| bit | T0 (Fig. 12) | T1 (Fig. 13) |
|---|---|---|
| 0 | R (−1,0) | R (−1,0) |
| 1 | R (1,−1) | R (1,−1) |
| 2 | R (0,−1) | R (0,−1) |
| 3 | R A1 | R (−1,−1) |
| 4 | F (1,1) | F (1,1) |
| 5 | F (0,1) | F (0,1) |
| 6 | F (−1,1) | F (1,0) |
| 7 | F (1,0) | F (0,0) |
| 8 | F (0,0) | F (−1,0) |
| 9 | F (−1,0) | F (0,−1) |
| 10 | F (1,−1) | |
| 11 | F (0,−1) | |
| 12 | F A2 | |

Nominal AT positions (Figure 12): A1 = (−1,−1), A2 = (−1,−1). SLTP contexts (Figures 14,
15): **T0 `0x100`, T1 `0x080`** — in both, only the bit of F (0,0) is set.

**Sources and cross-check** (no T.88 text; secondary sources at the commits pinned in
`docs/standard.md` §1.2):
* jbig2dec `jbig2_refinement.c` (`jbig2_decode_refinement_template0_unopt` /
  `template1_unopt` and `mkctx0` / `mkctx1` list the bits literally, `<< 0 … << 12`): the
  table above, bit for bit (`#guard agreesWithJbig2dec`, all pixels, several DX/DY and AT
  pixels).
* SerenityOS `JBIG2Loader.cpp` (`compute_context_0` / `_1`, MSB first): the **same order**
  (`#guard agreesWithSerenity`); its SLTP constants `0b0000100000000` (T0, "Figure 14") and
  `0b0010000000` (T1, "Figure 15") are `0x100`, `0x080`.
* hayro-jbig2 `decode/generic_refinement.rs` (`RefinementContextGatherer`, a shift register):
  the reference group in the low bits and the region group above it — a permutation of the
  same pixels (hayro bit `j` = our bit `j + 4` for `j < 9` (T0) / `j < 6` (T1), region bits
  above, derived from `gather_template0_custom` / `gather_template1` and the shift masks); its
  SLTP constants `0b10000` (T0) and `0b1000` (T1) are F (0,0) in its order
  (`#guard sltpMatchesHayro`).
* **Deviation: jbig2dec's SLTP context for GRTEMPLATE = 1 is `0x40`** (`start_context` in
  `jbig2_decode_refinement_TPGRON`), i.e. F (1,0), not F (0,0). SerenityOS (quoting Figure 15)
  and hayro both use F (0,0); we follow them (2 of 3 sources, and both template SLTP contexts
  are then "the reference pixel at the current position"). Streams with GRTEMPLATE = 1 and
  TPGRON = 1 may therefore decode differently in jbig2dec; the only one in the corpus
  (hayro `refine_template1_tpgron.jbig2`) is not decodable by jbig2dec 0.20 anyway
  ("unhandled segment type 'intermediate generic region'"). Re-check with the text.

## Adaptive pixels — decision

`A1` (in the region) must be **causal**, `Generic.ATAdmissible` (y < 0 ∨ y = 0 ∧ x < 0);
otherwise `validate`, hence `decode`, returns `none` (jbig2dec: `pixel_outside_field`,
fatal; SerenityOS: `check_valid_adaptive_template_pixel`; hayro does not check). `A2` (in the
reference) is **unrestricted**: the whole reference is known (SerenityOS: "allowed to contain
any value"; hayro: no check; jbig2dec: `refpixel_outside_field` only bounds it to signed
bytes, which holds for every A2 read from a header — the spec does not add that bound, as for
generic regions). GRTEMPLATE ≥ 2 is rejected; the AT list must have exactly 2 elements for
T0 and none for T1.

## Typical prediction (6.3.5.6, Figure 16) — sources

jbig2dec `implicit_value` (all 8 neighbours equal to the centre), SerenityOS (all 9 equal to
the top-left), hayro `tpgr_all_same` (three 3-bit rows equal and all 0 or all 1) agree: a
pixel of a typical row is implicit iff the 3 × 3 reference window around the corresponding
reference pixel is uniform, reference pixels outside the reference reading 0. In all three,
SLTP is decoded only when TPGRON = 1 and rows with `LTP = 0` decode every pixel.
-/

namespace JBIG2.Spec.Refine

open JBIG2 (ATPixel)
open JBIG2.Spec (Bitmap)
open JBIG2.Spec.MQ (State Contexts)
open JBIG2.Spec.Generic (Causal ATAdmissible)

/-! ## Templates -/

/-- The two refinement templates: GRTEMPLATE 0 (Figure 12, 13 pixels, 2 adaptive) and
GRTEMPLATE 1 (Figure 13, 10 pixels, none adaptive). -/
inductive Template where
  /-- GRTEMPLATE = 0: 13 pixels, 2 adaptive (one in the region, one in the reference). -/
  | t0
  /-- GRTEMPLATE = 1: 10 pixels, no adaptive pixel. -/
  | t1
  deriving Repr, DecidableEq, Inhabited

namespace Template

/-- The template selected by GRTEMPLATE; `none` for GRTEMPLATE ≥ 2. -/
def ofGrTemplate : Nat → Option Template
  | 0 => some .t0
  | 1 => some .t1
  | _ => none

/-- Number of AT pixels: 2, 0. -/
def atCount : Template → Nat
  | .t0 => 2 | .t1 => 0

/-- Number of context bits: 13, 10 (2^bits contexts). -/
def bits : Template → Nat
  | .t0 => 13 | .t1 => 10

/-- Number of contexts, `2 ^ bits`. -/
def contextCount (t : Template) : Nat := 2 ^ t.bits

/-- The context in which SLTP is decoded (Figures 14, 15): the context whose only set pixel is
the reference pixel at the current position, `0x100` / `0x080` (SerenityOS, hayro; jbig2dec
uses `0x40` for T1, see the module doc). -/
def sltpContext : Template → Nat
  | .t0 => 0x100 | .t1 => 0x080

/-- The nominal AT pixels (Figure 12): A1 = A2 = (−1, −1); none for T1. -/
def nominalAT : Template → List ATPixel
  | .t0 => [⟨-1, -1⟩, ⟨-1, -1⟩]
  | .t1 => []

end Template

/-- The offsets of a refinement template, in context bit order: `region` (bits `0 …
region.length − 1`, read in GRREG) then `reference` (the bits above, read in GRREFERENCE). -/
structure Offsets where
  /-- Offsets into the region being decoded, relative to `(x, y)`. -/
  region : List (Int × Int)
  /-- Offsets into the reference bitmap, relative to `(x − DX, y − DY)`. -/
  reference : List (Int × Int)
  deriving Repr, DecidableEq, Inhabited

namespace Template

/-- An AT pixel as an offset. -/
def off (a : ATPixel) : Int × Int := (a.x, a.y)

/-- The template's offsets in context bit order (the module doc's table) with the AT pixels
`as` substituted; `none` unless `as` has exactly `atCount` elements. -/
def offsets : Template → List ATPixel → Option Offsets
  | .t0, [a1, a2] => some
      ⟨[(-1, 0), (1, -1), (0, -1), off a1],
       [(1, 1), (0, 1), (-1, 1), (1, 0), (0, 0), (-1, 0), (1, -1), (0, -1), off a2]⟩
  | .t1, [] => some
      ⟨[(-1, 0), (1, -1), (0, -1), (-1, -1)],
       [(1, 1), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1)]⟩
  | _, _ => none

end Template

/-! ## Parameters and validation -/

/-- Parameters of the generic refinement region decoding procedure (6.3.2, Table 6). -/
structure Params where
  /-- GRW, the width of the region. -/
  width : Nat
  /-- GRH, the height of the region. -/
  height : Nat
  /-- GRTEMPLATE (0 or 1). -/
  grTemplate : Nat
  /-- GRREFERENCE, the reference bitmap. -/
  reference : Bitmap
  /-- GRREFERENCEDX: region pixel `x` corresponds to reference pixel `x − DX`. -/
  refDX : Int := 0
  /-- GRREFERENCEDY: region pixel `y` corresponds to reference pixel `y − DY`. -/
  refDY : Int := 0
  /-- TPGRON, typical prediction. -/
  tpgron : Bool := false
  /-- GRAT: `[A1, A2]` = (GRATX1, GRATY1) in the region, (GRATX2, GRATY2) in the reference,
  for GRTEMPLATE 0; empty for GRTEMPLATE 1. -/
  atPixels : List ATPixel
  deriving Repr, Inhabited

/-- The region AT pixel (the first of the list, if any) is admissible; the reference AT pixel
is unrestricted (module doc). -/
def regionATOk : List ATPixel → Bool
  | [] => true
  | a1 :: _ => decide (ATAdmissible a1)

/-- Checks the template and the AT pixels: GRTEMPLATE < 2, A1 admissible, exactly `atCount`
AT pixels. Returns the template and its offsets. -/
def validate (p : Params) : Option (Template × Offsets) :=
  match Template.ofGrTemplate p.grTemplate with
  | none => none
  | some t =>
    if regionATOk p.atPixels then
      (t.offsets p.atPixels).map fun offs => (t, offs)
    else none

/-! ## Contexts -/

/-- The context part read in the reference: Σₖ `r(rx + oₖ.x, ry + oₖ.y)` · 2ᵏ (0 outside). -/
def refContext (r : Bitmap) (rx ry : Int) : List (Int × Int) → Nat
  | [] => 0
  | o :: os => (r.getI (rx + o.1) (ry + o.2)).toNat + 2 * refContext r rx ry os

/-- The context of pixel `(x, y)`: the region part (`Generic.contextOf` on GRREG decoded so
far) in the low bits, the reference part, read around `(x − DX, y − DY)`, above it. -/
def contextOf (b r : Bitmap) (dx dy : Int) (x y : Nat) (offs : Offsets) : Nat :=
  Generic.contextOf b x y offs.region +
    2 ^ offs.region.length * refContext r ((x : Int) - dx) ((y : Int) - dy) offs.reference

/-- The 3 × 3 window of typical prediction (Figure 16). -/
def window3 : List (Int × Int) :=
  [(-1, -1), (0, -1), (1, -1), (-1, 0), (0, 0), (1, 0), (-1, 1), (0, 1), (1, 1)]

/-- TPGRPIX/TPGRVAL: `some v` when every reference pixel of the 3 × 3 window centred at
`(rx, ry)` is `v` (0 outside the reference), else `none`. -/
def typicalValue (r : Bitmap) (rx ry : Int) : Option Bool :=
  let m := r.getI rx ry
  if window3.all (fun o => r.getI (rx + o.1) (ry + o.2) == m) then some m else none

/-- The implicit value of pixel `(x, y)` in a row with the given `LTP`: none when `LTP = 0`,
else `typicalValue` at the corresponding reference pixel. -/
def implicitAt (r : Bitmap) (dx dy : Int) (ltp : Bool) (x y : Nat) : Option Bool :=
  if ltp then typicalValue r ((x : Int) - dx) ((y : Int) - dy) else none

/-! ## Decoding (6.3.5.6) -/

/-- Decodes pixels `x, x+1, …` (`n` of them) of row `y`, left to right (steps 3 c, 3 d):
implicit pixels (only when `LTP = 1`) take their value, the others are decoded. -/
def pixelLoop (offs : Offsets) (r : Bitmap) (dx dy : Int) (ltp : Bool) (y : Nat) :
    (n x : Nat) → Bitmap → State → Contexts → Bitmap × State × Contexts
  | 0, _, b, s, cxs => (b, s, cxs)
  | n + 1, x, b, s, cxs =>
    match implicitAt r dx dy ltp x y with
    | some v => pixelLoop offs r dx dy ltp y n (x + 1) (b.set x y v) s cxs
    | none =>
      match MQ.decode s cxs (contextOf b r dx dy x y offs) with
      | (d, s, cxs) => pixelLoop offs r dx dy ltp y n (x + 1) (b.set x y d) s cxs

/-- Step 3 b: with TPGRON, decode SLTP in the template's fixed context and toggle `LTP`;
without, `LTP` stays as it is. -/
def ltpStep (t : Template) (tpgron : Bool) (ltp : Bool) (s : State) (cxs : Contexts) :
    Bool × State × Contexts :=
  if tpgron then
    match MQ.decode s cxs t.sltpContext with
    | (sltp, s, cxs) => (Bool.xor ltp sltp, s, cxs)
  else (ltp, s, cxs)

/-- Decodes rows `y, y+1, …` (`n` of them), carrying `LTP` (step 3). -/
def rowLoop (t : Template) (offs : Offsets) (r : Bitmap) (dx dy : Int) (tpgron : Bool)
    (w : Nat) : (n y : Nat) → (ltp : Bool) → Bitmap → State → Contexts →
    Bitmap × State × Contexts
  | 0, _, _, b, s, cxs => (b, s, cxs)
  | n + 1, y, ltp, b, s, cxs =>
    match ltpStep t tpgron ltp s cxs with
    | (ltp, s, cxs) =>
      match pixelLoop offs r dx dy ltp y w 0 b s cxs with
      | (b, s, cxs) => rowLoop t offs r dx dy tpgron w n (y + 1) ltp b s cxs

/-- The generic refinement region decoding procedure (6.3.5.6), from MQ state `s` and
contexts `cxs` (indexed by context value; a list shorter than `contextCount` reads the
initial state beyond its end). Returns GRREG, the MQ state and the contexts after the
region, or `none` when `validate p` fails. -/
def decode (p : Params) (s : State) (cxs : Contexts) : Option (Bitmap × State × Contexts) :=
  match validate p with
  | none => none
  | some (t, offs) =>
    some (rowLoop t offs p.reference p.refDX p.refDY p.tpgron p.width p.height 0 false
      (Bitmap.new p.width p.height false) s cxs)

/-- The number of contexts the region uses (`2 ^ bits` of its template), 0 when invalid. -/
def contextCount (p : Params) : Nat :=
  match validate p with
  | none => 0
  | some (t, _) => t.contextCount

/-- Decodes a region alone: `INITDEC` on `data` and `contextCount p` fresh contexts; the
bitmap only. -/
def decodeFresh (p : Params) (data : List UInt8) : Option Bitmap :=
  (decode p (MQ.initdec data) (MQ.freshContexts (contextCount p))).map (·.1)

/-! ## Theorems -/

/-- `decode` fails exactly when validation fails. -/
theorem decode_isSome (p : Params) (s : State) (cxs : Contexts) :
    (decode p s cxs).isSome = (validate p).isSome := by
  unfold decode
  split <;> simp_all

/-- `pixelLoop` keeps the dimensions. -/
theorem pixelLoop_dims (offs : Offsets) (r : Bitmap) (dx dy : Int) (ltp : Bool) (y : Nat) :
    ∀ (n x : Nat) (b : Bitmap) (s : State) (cxs : Contexts),
      (pixelLoop offs r dx dy ltp y n x b s cxs).1.width = b.width ∧
      (pixelLoop offs r dx dy ltp y n x b s cxs).1.height = b.height
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, x, b, s, cxs => by
    unfold pixelLoop
    split
    · rename_i v _
      have := pixelLoop_dims offs r dx dy ltp y n (x + 1) (b.set x y v) s cxs
      simp only [Bitmap.width_set, Bitmap.height_set] at this; exact this
    · split
      rename_i d s' c' _
      have := pixelLoop_dims offs r dx dy ltp y n (x + 1) (b.set x y d) s' c'
      simp only [Bitmap.width_set, Bitmap.height_set] at this; exact this

/-- `rowLoop` keeps the dimensions. -/
theorem rowLoop_dims (t : Template) (offs : Offsets) (r : Bitmap) (dx dy : Int)
    (tpgron : Bool) (w : Nat) :
    ∀ (n y : Nat) (ltp : Bool) (b : Bitmap) (s : State) (cxs : Contexts),
      (rowLoop t offs r dx dy tpgron w n y ltp b s cxs).1.width = b.width ∧
      (rowLoop t offs r dx dy tpgron w n y ltp b s cxs).1.height = b.height
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, y, ltp, b, s, cxs => by
    unfold rowLoop
    split
    rename_i l s' c' _
    split
    rename_i b' s'' c'' hp
    obtain ⟨h1, h2⟩ := pixelLoop_dims offs r dx dy l y w 0 b s' c'
    rw [hp] at h1 h2
    rw [← h1, ← h2]; exact rowLoop_dims t offs r dx dy tpgron w n _ _ _ _ _

/-- The decoded region has the declared size `GRW × GRH`. -/
theorem decode_dims {p : Params} {s : State} {cxs : Contexts}
    {res : Bitmap × State × Contexts} (h : decode p s cxs = some res) :
    res.1.width = p.width ∧ res.1.height = p.height := by
  unfold decode at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    exact rowLoop_dims _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The offsets of a template have `bits` elements in all (region and reference). -/
theorem offsets_length {t : Template} {as : List ATPixel} {offs : Offsets}
    (h : t.offsets as = some offs) : offs.region.length + offs.reference.length = t.bits := by
  unfold Template.offsets at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- With an admissible region AT pixel every **region** offset is causal: the region part of
the context reads only pixels decoded before the current one. -/
theorem offsets_causal {t : Template} {as : List ATPixel} {offs : Offsets}
    (h : t.offsets as = some offs) (hA : regionATOk as = true) :
    ∀ o ∈ offs.region, Causal o := by
  unfold Template.offsets at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    intro o ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  · simp only [regionATOk, decide_eq_true_eq] at hA
    rcases ho with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact hA
  · rcases ho with rfl | rfl | rfl | rfl <;> decide

/-- Validation yields region offsets that are all causal. -/
theorem validate_causal {p : Params} {t : Template} {offs : Offsets}
    (h : validate p = some (t, offs)) : ∀ o ∈ offs.region, Causal o := by
  unfold validate at h
  split at h
  · cases h
  · split at h
    · rename_i hok
      rcases ho : Template.offsets _ p.atPixels with _ | offs'
      · rw [ho] at h; cases h
      · rw [ho] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact offsets_causal ho hok
    · cases h

/-- The reference part of a context is below `2 ^ (number of reference offsets)`. -/
theorem refContext_lt (r : Bitmap) (rx ry : Int) :
    ∀ offs : List (Int × Int), refContext r rx ry offs < 2 ^ offs.length
  | [] => by simp [refContext]
  | o :: os => by
    have := refContext_lt r rx ry os
    have : (r.getI (rx + o.1) (ry + o.2)).toNat ≤ 1 := by
      cases r.getI (rx + o.1) (ry + o.2) <;> decide
    simp only [refContext, List.length_cons, Nat.pow_succ]
    omega

/-- A context value is below `2 ^ (number of offsets)`. -/
theorem contextOf_lt (b r : Bitmap) (dx dy : Int) (x y : Nat) (offs : Offsets) :
    contextOf b r dx dy x y offs < 2 ^ (offs.region.length + offs.reference.length) := by
  have h1 := Generic.contextOf_lt b x y offs.region
  have h2 := refContext_lt r ((x : Int) - dx) ((y : Int) - dy) offs.reference
  unfold contextOf
  rw [Nat.pow_add]
  generalize Generic.contextOf b x y offs.region = a at h1 ⊢
  generalize refContext r ((x : Int) - dx) ((y : Int) - dy) offs.reference = c at h2 ⊢
  generalize 2 ^ offs.region.length = P at h1 ⊢
  generalize 2 ^ offs.reference.length = Q at h2 ⊢
  have : P * (c + 1) ≤ P * Q := Nat.mul_le_mul_left P h2
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- A valid parameter set's contexts are below its `contextCount`. -/
theorem contextOf_lt_contextCount {p : Params} {t : Template} {offs : Offsets}
    (h : validate p = some (t, offs)) (b : Bitmap) (x y : Nat) :
    contextOf b p.reference p.refDX p.refDY x y offs < t.contextCount := by
  have hl : offs.region.length + offs.reference.length = t.bits := by
    unfold validate at h
    split at h
    · cases h
    · split at h
      · rcases ho : Template.offsets _ p.atPixels with _ | offs'
        · rw [ho] at h; cases h
        · rw [ho] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact offsets_length ho
      · cases h
  have := contextOf_lt b p.reference p.refDX p.refDY x y offs
  rw [hl] at this
  exact this

/-- The SLTP context is a valid context of the template. -/
theorem sltpContext_lt (t : Template) : t.sltpContext < t.contextCount := by
  cases t <;> decide

/-- The nominal AT pixels are accepted and have the template's count. -/
theorem nominalAT_ok (t : Template) :
    regionATOk t.nominalAT = true ∧ t.nominalAT.length = t.atCount := by
  cases t <;> decide

/-! ## Checks -/

section Checks

/-- A test region with an irregular pattern. -/
private def testRegion : Bitmap :=
  Bitmap.ofFn 11 6 fun x y => (x * 7 + y * 13 + x * y * 3) % 5 < 2

/-- A test reference with another pattern and another size. -/
private def testRef : Bitmap :=
  Bitmap.ofFn 9 7 fun x y => (x * 5 + y * 3 + x * y) % 7 < 3

/-- Pixel as a number (0 outside, negative coordinates included). -/
private def px (b : Bitmap) (x y : Int) : Nat := (b.getI x y).toNat

/-- jbig2dec's `mkctx0` / `mkctx1` (`jbig2_refinement.c`), transcribed literally. -/
private def jbig2decContext (t : Nat) (ats : List ATPixel) (b r : Bitmap) (dx dy x y : Int) :
    Nat :=
  let g0 := ats.getD 0 ⟨0, 0⟩
  let g1 := ats.getD 1 ⟨0, 0⟩
  match t with
  | 0 =>
    px b (x - 1) (y + 0) ||| (px b (x + 1) (y - 1) <<< 1) ||| (px b (x + 0) (y - 1) <<< 2) |||
    (px b (x + g0.x) (y + g0.y) <<< 3) |||
    (px r (x - dx + 1) (y - dy + 1) <<< 4) ||| (px r (x - dx + 0) (y - dy + 1) <<< 5) |||
    (px r (x - dx - 1) (y - dy + 1) <<< 6) ||| (px r (x - dx + 1) (y - dy + 0) <<< 7) |||
    (px r (x - dx + 0) (y - dy + 0) <<< 8) ||| (px r (x - dx - 1) (y - dy + 0) <<< 9) |||
    (px r (x - dx + 1) (y - dy - 1) <<< 10) ||| (px r (x - dx + 0) (y - dy - 1) <<< 11) |||
    (px r (x - dx + g1.x) (y - dy + g1.y) <<< 12)
  | _ =>
    px b (x - 1) (y + 0) ||| (px b (x + 1) (y - 1) <<< 1) ||| (px b (x + 0) (y - 1) <<< 2) |||
    (px b (x - 1) (y - 1) <<< 3) |||
    (px r (x - dx + 1) (y - dy + 1) <<< 4) ||| (px r (x - dx + 0) (y - dy + 1) <<< 5) |||
    (px r (x - dx + 1) (y - dy + 0) <<< 6) ||| (px r (x - dx + 0) (y - dy + 0) <<< 7) |||
    (px r (x - dx - 1) (y - dy + 0) <<< 8) ||| (px r (x - dx + 0) (y - dy - 1) <<< 9)

/-- SerenityOS's `compute_context_0` / `_1` (MSB first), transcribed. -/
private def serenityContext (t : Nat) (ats : List ATPixel) (b r : Bitmap) (dx dy x y : Int) :
    Nat :=
  let a0 := ats.getD 0 ⟨0, 0⟩
  let a1 := ats.getD 1 ⟨0, 0⟩
  let rx := x - dx
  let ry := y - dy
  let push (acc v : Nat) : Nat := acc * 2 + v
  let rows : List Int := [-1, 0, 1]
  match t with
  | 0 =>
    let refPart := rows.foldl (fun acc (j : Int) => rows.foldl (fun acc (i : Int) =>
      if j == -1 && i == -1 then push acc (px r (rx + a1.x) (ry + a1.y))
      else push acc (px r (rx + i) (ry + j))) acc) 0
    let acc := push refPart (px b (x + a0.x) (y + a0.y))
    let acc := push (push acc (px b x (y - 1))) (px b (x + 1) (y - 1))
    push acc (px b (x - 1) y)
  | _ =>
    let refPart := rows.foldl (fun acc (j : Int) => rows.foldl (fun acc (i : Int) =>
      if (j == -1 && (i == -1 || i == 1)) || (j == 1 && i == -1) then acc
      else push acc (px r (rx + i) (ry + j))) acc) 0
    let acc := push (push (push refPart (px b (x - 1) (y - 1))) (px b x (y - 1)))
      (px b (x + 1) (y - 1))
    push acc (px b (x - 1) y)

/-- Every pixel of `b`: spec context = `other`'s, for template `t` with AT pixels `ats`. -/
private def agreesWith (other : Nat → List ATPixel → Bitmap → Bitmap → Int → Int → Int → Int →
    Nat) (t : Template) (tn : Nat) (ats : List ATPixel) (b r : Bitmap) (dx dy : Int) : Bool :=
  match t.offsets ats with
  | none => false
  | some offs =>
    (List.range b.height).all fun y => (List.range b.width).all fun x =>
      contextOf b r dx dy x y offs == other tn ats b r dx dy x y

/-- The offset/AT combinations of the context checks. -/
private def cases0 : List (List ATPixel × Int × Int) :=
  [(Template.nominalAT .t0, 0, 0), (Template.nominalAT .t0, 2, -1),
   ([⟨-3, -2⟩, ⟨2, 3⟩], -1, 2), ([⟨-1, 0⟩, ⟨0, 0⟩], 3, 1), ([⟨5, -1⟩, ⟨-4, -5⟩], -2, -3)]

-- Template 0: jbig2dec's and SerenityOS's formulas, every pixel, several DX/DY and AT pixels.
#guard cases0.all fun (ats, dx, dy) =>
  agreesWith jbig2decContext .t0 0 ats testRegion testRef dx dy &&
  agreesWith serenityContext .t0 0 ats testRegion testRef dx dy
-- Template 1.
#guard [((0 : Int), (0 : Int)), (2, -1), (-1, 2), (3, 1), (-4, -3)].all fun (dx, dy) =>
  agreesWith jbig2decContext .t1 1 [] testRegion testRef dx dy &&
  agreesWith serenityContext .t1 1 [] testRegion testRef dx dy

/-- hayro's bit order (derived from `RefinementContextGatherer`: new pixels and shift masks),
bit 0 first: the reference group, then the region group. -/
private def hayroOrder : Template → Offsets
  | .t0 => ⟨[], [(1, 1), (0, 1), (-1, 1), (1, 0), (0, 0), (-1, 0), (1, -1), (0, -1), (-1, -1)]⟩
  | .t1 => ⟨[], [(1, 1), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1)]⟩

/-- hayro's SLTP constants `0b10000`, `0b1000`. -/
private def hayroSltp : Template → Nat
  | .t0 => 0b10000 | .t1 => 0b1000

/-- The reference whose pixel at `hayroOrder[k]` around `(4, 4)` is bit `k` of `c` (bits
`≥ 9` / `≥ 6`, hayro's region group, must be 0 in an SLTP context). -/
private def neighbourhood (order : List (Int × Int)) (c : Nat) : Bitmap :=
  Bitmap.ofFn 9 9 fun x y =>
    (List.range order.length).any fun k =>
      let o := order.getD k (0, 0)
      (4 : Int) + o.1 == (x : Int) && (4 : Int) + o.2 == (y : Int) && c / 2 ^ k % 2 == 1

/-- hayro's SLTP constant, as a reference neighbourhood (empty region), has our SLTP context
in our order. -/
private def sltpMatchesHayro (t : Template) : Bool :=
  match t.offsets t.nominalAT with
  | none => false
  | some offs =>
    contextOf (Bitmap.new 9 9 false) (neighbourhood (hayroOrder t).reference (hayroSltp t))
      0 0 4 4 offs == t.sltpContext

#guard sltpMatchesHayro .t0 && sltpMatchesHayro .t1
-- SerenityOS's SLTP constants (`0b000'010'000'000'0`, `0b0'010'00'000'0`; same order as ours).
#guard Template.sltpContext .t0 == 0b0000100000000 && Template.sltpContext .t1 == 0b0010000000

-- Admissibility of A1: jbig2dec's `pixel_outside_field` on every signed-byte pair; A2 free.
#guard (List.range 256).all fun i => (List.range 256).all fun j =>
  let x : Int := (i : Int) - 128
  let y : Int := (j : Int) - 128
  regionATOk [⟨x, y⟩, ⟨x, -y⟩] ==
    ((y < -128 || y > 0 || x < -128 || (y < 0 && x > 127) || (y == 0 && x >= 0)) == false)

-- Validation.
private def vp (t : Nat) (ats : List ATPixel) : Params :=
  { width := 1, height := 1, grTemplate := t, reference := Bitmap.new 1 1 false, atPixels := ats }
#guard (validate (vp 0 (Template.nominalAT .t0))).isSome
#guard (validate (vp 0 [⟨-1, 0⟩, ⟨5, 7⟩])).isSome
#guard (validate (vp 0 [⟨0, 0⟩, ⟨-1, -1⟩])).isNone
#guard (validate (vp 0 [⟨1, 0⟩, ⟨-1, -1⟩])).isNone
#guard (validate (vp 0 [⟨-1, -1⟩])).isNone
#guard (validate (vp 1 [])).isSome
#guard (validate (vp 1 [⟨-1, -1⟩, ⟨-1, -1⟩])).isNone
#guard (validate (vp 2 [])).isNone

-- Typical prediction window.
#guard typicalValue (Bitmap.new 3 3 true) 1 1 == some true
#guard typicalValue (Bitmap.new 3 3 true) 0 1 == none
#guard typicalValue (Bitmap.new 3 3 true) 5 5 == some false

/-! Decoding hand-built MQ streams.

Template 1, 2 × 2 region, reference all 1 (2 × 2), DX = DY = 0, target

    row 0: 1 0
    row 1: 1 1

Contexts by hand (bit order of the table, F = reference around (x, y)): (0,0): F(1,1),
F(0,1), F(1,0), F(0,0) = 1 → 16 + 32 + 64 + 128 = 240. (1,0): R(−1,0) = 1 → 1; F(0,1) → 32,
F(0,0) → 128, F(−1,0) → 256: 417. (0,1): R(0,−1) → 4; F(1,0) → 64, F(0,0) → 128,
F(0,−1) → 512: 708. (1,1): R(−1,0) → 1, R(−1,−1) → 8; F(0,0) → 128, F(−1,0) → 256,
F(0,−1) → 512: 905.

TPGRON, template 1, 3 × 1 region, reference 4 × 3 with column 3 black, DY = −1 (region row 0
↔ reference row 1): SLTP = 1 (context 0x80) makes row 0 typical; x = 0, 1 have a uniform 0
window (implicit 0), x = 2 does not (column 3) and is decoded in context F(1,1) → 16, F(1,0)
→ 64: 80, value 1. -/

private def rowsOf (w : Nat) (rows : List (List Bool)) : Bitmap :=
  Bitmap.ofFn w rows.length fun x y => (rows.getD y []).getD x false

private def handT1 : Params :=
  { width := 2, height := 2, grTemplate := 1, reference := Bitmap.new 2 2 true, atPixels := [] }

#guard decodeFresh handT1
  (JBIG2.Encode.MQ.encodeFresh 1024 [(240, true), (417, false), (708, true), (905, true)]) ==
  some (rowsOf 2 [[true, false], [true, true]])

private def tpRef : Bitmap :=
  rowsOf 4 [[false, false, false, true], [false, false, false, true], [false, false, false, true]]

private def handTp : Params :=
  { width := 3, height := 1, grTemplate := 1, reference := tpRef, refDY := -1, tpgron := true,
    atPixels := [] }

#guard decodeFresh handTp
  (JBIG2.Encode.MQ.encodeFresh 1024 [(0x80, true), (80, true)]) ==
  some (rowsOf 3 [[false, false, true]])

/-- Decision pairs that make the spec decode `b` (a small reference encoder for the checks):
with TPGRON, a row is coded typical exactly when every implicit pixel already has its
implicit value; SLTP = previous LTP xor this row's; implicit pixels emit nothing. -/
private def pairsFor (t : Template) (offs : Offsets) (p : Params) (b : Bitmap) :
    List (Nat × Bool) :=
  let r := p.reference
  let rowTypical (y : Nat) : Bool :=
    p.tpgron && (List.range b.width).all fun x =>
      match implicitAt r p.refDX p.refDY true x y with
      | some v => v == b.get x y
      | none => true
  let rec go : List Nat → Bool → List (Nat × Bool)
    | [], _ => []
    | y :: ys, ltp =>
      let l := rowTypical y
      let sltp := if p.tpgron then [(t.sltpContext, Bool.xor ltp l)] else []
      let px := (List.range b.width).flatMap fun x =>
        match implicitAt r p.refDX p.refDY l x y with
        | some _ => []
        | none => [(contextOf b r p.refDX p.refDY x y offs, b.get x y)]
      sltp ++ px ++ go ys l
  go (List.range b.height) false

/-- Encode `b` with the spec's contexts and decode it back. -/
private def roundTrips (p : Params) (b : Bitmap) : Bool :=
  match validate p with
  | none => false
  | some (t, offs) =>
    decodeFresh p (JBIG2.Encode.MQ.encodeFresh t.contextCount (pairsFor t offs p b)) == some b

/-- `b` refined from a reference = `b` with a few pixels flipped and shifted by (sx, sy). -/
private def perturbed (b : Bitmap) (sx sy : Int) : Bitmap :=
  Bitmap.ofFn (b.width + 2) (b.height + 1) fun x y =>
    Bool.xor (b.getI ((x : Int) - sx) ((y : Int) - sy)) ((x * 3 + y * 5) % 11 == 0)

/-- A region with large uniform areas (so that typical prediction has implicit pixels). -/
private def blocky : Bitmap :=
  Bitmap.ofFn 14 9 fun x y => (x / 4 + y / 3) % 2 == 0 || (x == 6 && y == 4)

private def rp (t : Nat) (ats : List ATPixel) (ref : Bitmap) (dx dy : Int) (tp : Bool)
    (b : Bitmap) : Params :=
  { width := b.width, height := b.height, grTemplate := t, reference := ref, refDX := dx,
    refDY := dy, tpgron := tp, atPixels := ats }

#guard roundTrips (rp 0 (Template.nominalAT .t0) (perturbed testRegion 1 0) 1 0 false testRegion)
  testRegion
#guard roundTrips (rp 0 [⟨-3, -2⟩, ⟨2, 3⟩] (perturbed testRegion (-1) 1) (-1) 1 false testRegion)
  testRegion
#guard roundTrips (rp 1 [] (perturbed testRegion 0 0) 0 0 false testRegion) testRegion
#guard roundTrips (rp 0 (Template.nominalAT .t0) (perturbed blocky 0 0) 0 0 true blocky) blocky
#guard roundTrips (rp 0 [⟨-2, 0⟩, ⟨1, -2⟩] (perturbed blocky 2 1) 2 1 true blocky) blocky
#guard roundTrips (rp 1 [] (perturbed blocky 0 0) 0 0 true blocky) blocky
#guard roundTrips (rp 1 [] blocky 0 0 true blocky) blocky

/-- Typical prediction really skips pixels in these checks (the TPGRON streams are shorter
than the decision count of the plain ones). -/
private def tpSkips (t : Nat) (ats : List ATPixel) : Bool :=
  let p := rp t ats blocky 0 0 true blocky
  match validate p with
  | none => false
  | some (tt, offs) =>
    (pairsFor tt offs p blocky).length < blocky.width * blocky.height

#guard tpSkips 0 (Template.nominalAT .t0) && tpSkips 1 []

end Checks

end JBIG2.Spec.Refine
