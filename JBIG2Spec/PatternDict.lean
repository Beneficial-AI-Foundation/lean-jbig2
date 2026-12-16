import JBIG2Spec.Generic
import JBIG2Spec.Mmr

/-!
# Spec: the pattern dictionary decoding procedure (T.88 6.7)

Plan.md §4 (C10), §5.2 "Halftones". T.88 (08/2018 numbering, `docs/standard.md`): 6.7.2
(input parameters, Table 24), 6.7.5 (decoding the collective bitmap and cutting it into
patterns; generic region parameters of Table 27). Header fields: 7.4.4.1
(`JBIG2.PatternDictHeader`).

## Procedure (6.7.5)

1. The **collective bitmap** `B_HDC` is one generic region of width `HDPW · (GRAYMAX + 1)` and
   height `HDPH`, decoded with the parameters of Table 27: MMR = HDMMR, GBTEMPLATE =
   HDTEMPLATE, TPGDON = 0, USESKIP = 0, EXTTEMPLATE = 0 (Table 27 does not list it; SerenityOS
   sets it to 0, `docs/standard.md` §3) and the AT pixels
   `A1 = (−HDPW, 0)` and, for HDTEMPLATE = 0, `A2 = (−3, −1)`, `A3 = (2, −2)`, `A4 = (−2, −2)`
   (`atPixels`). With HDMMR = 0 the region is decoded by `Spec.Generic.decodeFresh` (INITDEC on
   the data and fresh contexts, E.3.7); with HDMMR = 1 by `Spec.Mmr.decode` on the bits of the
   data (whatever follows the bitmap is ignored).
2. Pattern `GRAY` (`0 ≤ GRAY ≤ GRAYMAX`) is the `HDPW × HDPH` sub-bitmap of `B_HDC` made of
   columns `HDPW · GRAY … HDPW · (GRAY + 1) − 1`, all rows (`cut`).

`decode` returns the GRAYMAX + 1 patterns (`decode_length`), each `HDPW × HDPH`
(`decode_dims`), or `none` when the generic decoding fails (MMR error, or an invalid
HDTEMPLATE ≥ 4, which `Spec.Generic.validate` rejects). The collective bitmap is
`HDPW · (GRAYMAX + 1)` pixels wide, unbounded here: the caller (6.2/6.5) checks it against
`Limits` before decoding.

## Decision: A1 = (−HDPW, 0) without the −128 bound (open question of task 3.3)

HDPW is an unsigned byte (1–255), so `−HDPW` lies in `[−255, −1]` while a header AT pixel is a
signed byte. The sources differ for HDPW > 128:

* jbig2dec (`jbig2_decode_pattern_dict`: `rparams.gbat[0] = -(int8_t) params->HDPW` into an
  `int8_t` field) and SerenityOS (`adaptive_template_pixels[0].x = -inputs.width` into an `i8`)
  wrap the value to 8 bits: HDPW = 128 still gives −128, but HDPW = 129 … 255 gives a
  **non-negative** x with y = 0, which both then reject as an AT pixel out of its field
  (jbig2dec `pixel_outside_field`, SerenityOS `check_valid_adaptive_template_pixel`) — the
  dictionary fails to decode.
* hayro-jbig2 (`decode/pattern.rs`: `x: -(pattern_width as i16)`) keeps the true value and
  decodes such dictionaries.

**Decision:** the spec uses `A1 = (−HDPW, 0)` exactly, as an `Int` (hayro; the literal reading
of Table 27 — the −128 … 127 field of Figure 7 constrains AT pixels coded in a header, and
`Spec.Generic` deliberately has no lower bound for this caller). `−HDPW` is always causal
(y = 0, x < 0), so `validate` accepts it for every HDPW ≥ 1. Consequence: for HDPW > 128 the
spec decodes dictionaries that jbig2dec and SerenityOS reject; jbig2dec is no oracle there
(hayro is). For HDPW ≤ 128 all three agree. The fast decoder (6.2) must accept these AT
pixels (Plan §3 rule 5).

**HDMMR = 1 with HDTEMPLATE ≠ 0** (SerenityOS rejects; jbig2dec warns) is left to the segment
layer (6.5, as the ledger says): with HDMMR = 1 this spec ignores HDTEMPLATE.

**Sources** (no T.88 text read; secondary sources at the commits pinned in
`docs/standard.md` §1.2): jbig2dec `jbig2_halftone.c` (`jbig2_decode_pattern_dict`,
`jbig2_hd_new`: the collective image composed with REPLACE at `−i · HDPW`), SerenityOS
`JBIG2Loader.cpp` (`pattern_dictionary_decoding_procedure`, quoting 6.7.5 and Table 27),
hayro-jbig2 `src/decode/pattern.rs`. Re-check against the text.
-/

namespace JBIG2.Spec.PatternDict

open JBIG2 (ATPixel)
open JBIG2.Spec (Bitmap)

/-! ## Parameters -/

/-- The parameters of the pattern dictionary decoding procedure (6.7.2, Table 24). -/
structure Params where
  /-- HDMMR. -/
  mmr : Bool
  /-- HDPW, the width of each pattern. -/
  width : Nat
  /-- HDPH, the height of each pattern. -/
  height : Nat
  /-- GRAYMAX: the dictionary holds GRAYMAX + 1 patterns. -/
  grayMax : Nat
  /-- HDTEMPLATE (ignored when HDMMR = 1). -/
  template : Nat
  deriving Repr, Inhabited

/-- The parameters from a parsed pattern dictionary header (7.4.4.1, Table 35). -/
def Params.ofHeader (hd : PatternDictHeader) : Params where
  mmr := hd.mmr
  width := hd.width
  height := hd.height
  grayMax := hd.grayMax
  template := hd.template

/-- HNUMPATS = GRAYMAX + 1, the number of patterns. -/
def Params.count (p : Params) : Nat := p.grayMax + 1

/-- The width of the collective bitmap, `HDPW · (GRAYMAX + 1)`. -/
def Params.collectiveWidth (p : Params) : Nat := p.width * p.count

/-- The AT pixels of Table 27: `A1 = (−HDPW, 0)`; for HDTEMPLATE = 0 also `A2 = (−3, −1)`,
`A3 = (2, −2)`, `A4 = (−2, −2)`; one AT pixel for the other templates (the list is empty for an
invalid HDTEMPLATE ≥ 4, which `Spec.Generic.validate` rejects anyway). -/
def atPixels (p : Params) : List ATPixel :=
  match p.template with
  | 0 => [⟨-(p.width : Int), 0⟩, ⟨-3, -1⟩, ⟨2, -2⟩, ⟨-2, -2⟩]
  | 1 | 2 | 3 => [⟨-(p.width : Int), 0⟩]
  | _ => []

/-- Table 27: the generic region parameters of the collective bitmap (MMR = 0 path):
GBW = HDPW · (GRAYMAX + 1), GBH = HDPH, GBTEMPLATE = HDTEMPLATE, EXTTEMPLATE = 0, TPGDON = 0,
USESKIP = 0, the AT pixels `atPixels`. -/
def genericParams (p : Params) : Generic.Params where
  width := p.collectiveWidth
  height := p.height
  gbTemplate := p.template
  ext := false
  tpgdon := false
  atPixels := atPixels p
  skip := none

/-! ## Decoding (6.7.5) -/

/-- Step 1: the collective bitmap `B_HDC`, by MMR (HDMMR = 1, `Spec.Mmr.decode` on the bits of
`data`, MSB first) or by the arithmetic generic decoder from a fresh MQ decoder and fresh
contexts (HDMMR = 0). -/
def collective (p : Params) (data : List UInt8) : Option Bitmap :=
  if p.mmr then
    match Mmr.decode p.collectiveWidth p.height (bitsOfList data) with
    | .ok (b, _) => some b
    | .error _ => none
  else Generic.decodeFresh (genericParams p) data

/-- Step 2: pattern `g` cut from the collective bitmap — columns `HDPW · g … HDPW · (g + 1) − 1`,
all `HDPH` rows. -/
def cut (p : Params) (coll : Bitmap) (g : Nat) : Bitmap :=
  Bitmap.ofFn p.width p.height fun x y => coll.get (p.width * g + x) y

/-- **The pattern dictionary decoding procedure** (6.7.5): HPATS, the GRAYMAX + 1 patterns
`HPATS[0] … HPATS[GRAYMAX]` of `HDPW × HDPH`, cut from the collective bitmap decoded from
`data`; `none` when the collective bitmap cannot be decoded. -/
def decode (p : Params) (data : List UInt8) : Option (List Bitmap) :=
  (collective p data).map fun coll => (List.range p.count).map (cut p coll)

/-! ## Theorems -/

/-- The AT pixels of a valid HDTEMPLATE are all admissible (causal), whatever HDPW is: the
spec needs no −128 bound (see the module doc). -/
theorem atPixels_admissible (p : Params) (hw : 0 < p.width) :
    ∀ a ∈ atPixels p, Generic.ATAdmissible a := by
  intro a ha
  unfold atPixels at ha
  split at ha <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    (repeat' (first | (rcases ha with rfl | ha) | subst ha)) <;>
    simp [Generic.ATAdmissible, Generic.Causal] <;> omega

/-- For HDTEMPLATE ≤ 3 the collective-bitmap parameters pass `Spec.Generic.validate`. -/
theorem genericParams_valid (p : Params) (hw : 0 < p.width) (ht : p.template < 4) :
    (Generic.validate (genericParams p)).isSome := by
  have hadm := atPixels_admissible p hw
  have hall : ((atPixels p).all fun a => decide (Generic.ATAdmissible a)) = true :=
    List.all_eq_true.mpr fun a ha => decide_eq_true (hadm a ha)
  unfold Generic.validate
  simp only [genericParams] at hall ⊢
  have : p.template = 0 ∨ p.template = 1 ∨ p.template = 2 ∨ p.template = 3 := by omega
  rcases this with h | h | h | h <;>
    simp only [h, atPixels, Generic.Template.ofFlags] at hall ⊢ <;>
    simp [hall, Generic.Template.offsets]

/-- Every cut pattern is `HDPW × HDPH`. -/
theorem cut_dims (p : Params) (coll : Bitmap) (g : Nat) :
    (cut p coll g).width = p.width ∧ (cut p coll g).height = p.height := ⟨rfl, rfl⟩

/-- The dictionary has GRAYMAX + 1 patterns. -/
theorem decode_length {p : Params} {data : List UInt8} {pats : List Bitmap}
    (h : decode p data = some pats) : pats.length = p.grayMax + 1 := by
  unfold decode at h
  cases hc : collective p data with
  | none => rw [hc] at h; cases h
  | some coll =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    simp [Params.count]

/-- Every pattern of the dictionary is `HDPW × HDPH` and well formed. -/
theorem decode_dims {p : Params} {data : List UInt8} {pats : List Bitmap}
    (h : decode p data = some pats) :
    ∀ b ∈ pats, b.width = p.width ∧ b.height = p.height ∧ b.WF := by
  unfold decode at h
  cases hc : collective p data with
  | none => rw [hc] at h; cases h
  | some coll =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    intro b hb
    simp only [List.mem_map] at hb
    obtain ⟨g, -, rfl⟩ := hb
    exact ⟨rfl, rfl, Bitmap.wf_ofFn _ _ _⟩

/-- Pixel `(x, y)` of pattern `g` is pixel `(HDPW · g + x, y)` of the collective bitmap. -/
theorem get_cut (p : Params) (coll : Bitmap) (g x y : Nat) (hx : x < p.width) (hy : y < p.height) :
    (cut p coll g).get x y = coll.get (p.width * g + x) y := by
  simp [cut, Bitmap.get_ofFn, hx, hy]

/-! ## Checks -/

section Checks

-- Table 27's AT pixels, HDPW above the signed-byte range included.
#guard (Generic.validate (genericParams ⟨false, 200, 3, 1, 0⟩)).isSome
#guard (Generic.validate (genericParams ⟨false, 4, 4, 15, 3⟩)).isSome
#guard (Generic.validate (genericParams ⟨false, 4, 4, 15, 4⟩)).isNone
#guard atPixels ⟨false, 129, 1, 0, 0⟩ == [⟨-129, 0⟩, ⟨-3, -1⟩, ⟨2, -2⟩, ⟨-2, -2⟩]

-- Cutting: a 3-pattern collective bitmap of 2 × 2 patterns.
#guard
  let coll := Bitmap.ofFn 6 2 fun x y => (x + y) % 3 == 0
  let p : Params := ⟨false, 2, 2, 2, 0⟩
  (List.range 3).map (fun g => (cut p coll g).rows) ==
    [[[true, false], [false, false]], [[false, true], [true, false]],
     [[false, false], [false, true]]]

end Checks

end JBIG2.Spec.PatternDict
