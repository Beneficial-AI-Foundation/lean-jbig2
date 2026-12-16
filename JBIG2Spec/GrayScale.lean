import JBIG2Spec.Generic
import JBIG2Spec.Mmr

/-!
# Spec: the grey-scale image decoding procedure (T.88 Annex C)

Plan.md §4 (C10), §5.2 "Halftones". T.88 (08/2018 numbering, `docs/standard.md`): Annex C —
C.2 (input parameters, Table C.1), C.5 (decoding the grey-scale image; the generic region
parameters of a bit plane, Table C.4). Used by the halftone region decoding procedure
(6.6.5 step 4, `JBIG2Spec/Halftone.lean`).

## Procedure (C.5)

A grey-scale image of `GSW × GSH` values with `GSBPP` bits per value is coded as `GSBPP` bit
planes `GSPLANES[GSBPP − 1]` (most significant) … `GSPLANES[0]`, **Gray-coded**: the true value
of a plane is its coded value XOR the true value of the next more significant plane.

1. Decode `GSPLANES[GSBPP − 1]` with the generic region decoding procedure (Table C.4).
2. For `J = GSBPP − 2` down to 0: decode `GSPLANES[J]` (Table C.4) and set
   `GSPLANES[J][x, y] = GSPLANES[J + 1][x, y] XOR GSPLANES[J][x, y]`.
3. `GSVALS[x, y] = Σ_J GSPLANES[J][x, y] · 2^J`.

Here the coded planes are decoded first, most significant first (`arithPlanes` / `mmrPlanes`,
the only part that reads data), and the Gray decoding is a pure step afterwards (`ungray`):
decoding a plane never reads another plane (each is a fresh generic region), so this is the
same as interleaving the XOR as C.5 does, and it separates the coder from the arithmetic for
the equivalence proof (C10).

**Table C.4** (generic parameters of every plane): MMR = GSMMR, GBW = GSW, GBH = GSH,
GBTEMPLATE = GSTEMPLATE, TPGDON = 0, USESKIP = GSUSESKIP, SKIP = GSKIP, EXTTEMPLATE = 0
(not listed; SerenityOS sets 0, `docs/standard.md` §3), and the AT pixels
`A1 = (3, −1)` if GSTEMPLATE ≤ 1 else `(2, −1)`, `A2 = (−3, −1)`, `A3 = (2, −2)`,
`A4 = (−2, −2)` — i.e. each template's nominal AT pixels (`atPixels_eq_nominal`), only A1 for
templates 1–3.

**Coding of the planes.**

* GSMMR = 0: **one** MQ decoder (INITDEC on the data) and **one** context list (fresh, the
  template's `2^bits` contexts, E.3.7) for all planes in sequence — the state and the contexts
  run on from plane to plane (jbig2dec passes one `as` and one `GB_stats`; SerenityOS one
  decoder and one `contexts`; hayro one decoder and one context vector).
* GSMMR = 1: each plane is an MMR bitmap (`Spec.Mmr.decode`) starting at a byte boundary:
  after a plane its optional EOFB is consumed and the bits up to the next byte boundary are
  skipped (`Spec.Mmr.decode` does both), and the next plane starts there (jbig2dec
  `jbig2_decode_halftone_mmr`: consumes EOFB, `consumed_bytes += (consumed_bits + 7) / 8`;
  hayro adds each plane's consumed byte count; SerenityOS requires EOFB after each plane —
  stricter, not followed: EOFB is optional here as in `Spec.Mmr`). **The skip mask is not
  used with MMR** (MMR coding has no USESKIP: jbig2dec ignores it and warns when
  HENABLESKIP = 1 with HMMR = 1; hayro's MMR path ignores it); GSTEMPLATE is ignored too.

**GSBPP = 0** (a halftone with a one-pattern dictionary, HBPP = ⌈log₂ 1⌉ = 0): no plane is
decoded and every value is 0 (hayro). C.5 step 1 is undefined there; SerenityOS indexes
plane −1, jbig2dec computes HBPP ≥ 1 and decodes one plane (whose only possible effect is
on the data consumed: its values are clamped to the single pattern). Recorded as a
deviation from jbig2dec for 6.6/7.4.

Everything is unbounded (`Nat` values, no 16-bit `GSVALS` as jbig2dec, which rejects
HBPP > 16); the caller bounds GSW · GSH · GSBPP with `Limits`. Loops are structural on the
number of planes.

**Sources** (no T.88 text read; secondary sources at the commits pinned in
`docs/standard.md` §1.2): SerenityOS `JBIG2Loader.cpp` (`grayscale_image_decoding_procedure`,
quoting C.5 and Table C.4), jbig2dec `jbig2_halftone.c` (`jbig2_decode_gray_scale_image`) and
`jbig2_mmr.c` (`jbig2_decode_halftone_mmr`), hayro-jbig2 `src/gray_scale.rs`. Re-check
against the text.
-/

namespace JBIG2.Spec.GrayScale

open JBIG2 (ATPixel)
open JBIG2.Spec (Bitmap)
open JBIG2.Spec.MQ (State Contexts)

/-- ⌈log₂ n⌉ (0 for `n ≤ 1`): the least `L` with `n ≤ 2 ^ L` (`le_two_pow_ceilLog2`). -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-! ## Parameters -/

/-- The parameters of the grey-scale image decoding procedure (C.2, Table C.1). -/
structure Params where
  /-- GSMMR. -/
  mmr : Bool
  /-- GSUSESKIP and GSKIP: `some GSKIP` when GSUSESKIP = 1 (used with GSMMR = 0 only). -/
  skip : Option Bitmap := none
  /-- GSBPP, the number of bit planes. -/
  bpp : Nat
  /-- GSW, the width of the image. -/
  width : Nat
  /-- GSH, the height of the image. -/
  height : Nat
  /-- GSTEMPLATE (ignored when GSMMR = 1). -/
  template : Nat
  deriving Repr, Inhabited

/-- The AT pixels of Table C.4 for GSTEMPLATE `t`: `A1 = (3, −1)` if `t ≤ 1` else `(2, −1)`;
`A2 = (−3, −1)`, `A3 = (2, −2)`, `A4 = (−2, −2)` for `t = 0` only (one AT pixel for templates
1–3; empty for an invalid `t ≥ 4`, which `Spec.Generic.validate` rejects anyway). -/
def atPixels (t : Nat) : List ATPixel :=
  match t with
  | 0 => [⟨3, -1⟩, ⟨-3, -1⟩, ⟨2, -2⟩, ⟨-2, -2⟩]
  | 1 => [⟨3, -1⟩]
  | 2 | 3 => [⟨2, -1⟩]
  | _ => []

/-- Table C.4: the generic region parameters of a bit plane (MMR = 0 path). -/
def genericParams (p : Params) : Generic.Params where
  width := p.width
  height := p.height
  gbTemplate := p.template
  ext := false
  tpgdon := false
  atPixels := atPixels p.template
  skip := p.skip

/-! ## Decoding the coded planes -/

/-- Decodes `n` coded bit planes in sequence (most significant first) with the arithmetic
generic decoder, on one MQ state and one context list carried from plane to plane. Returns the
planes in decoding order, the MQ state and the contexts; `none` when the parameters are
invalid. -/
def arithPlanes (gp : Generic.Params) :
    (n : Nat) → State → Contexts → Option (List Bitmap × State × Contexts)
  | 0, s, cxs => some ([], s, cxs)
  | n + 1, s, cxs =>
    match Generic.decode gp s cxs with
    | none => none
    | some (b, s, cxs) =>
      match arithPlanes gp n s cxs with
      | none => none
      | some (bs, s, cxs) => some (b :: bs, s, cxs)

/-- Decodes `n` coded `w × h` bit planes in sequence (most significant first) with MMR, each
starting at a byte boundary (after the previous plane's optional EOFB and alignment, done by
`Spec.Mmr.decode`). Returns the planes in decoding order and the remaining bits; `none` on an
MMR error. -/
def mmrPlanes (w h : Nat) : (n : Nat) → List Bool → Option (List Bitmap × List Bool)
  | 0, bits => some ([], bits)
  | n + 1, bits =>
    match Mmr.decode w h bits with
    | .error _ => none
    | .ok (b, rest) =>
      match mmrPlanes w h n rest with
      | none => none
      | some (bs, rest) => some (b :: bs, rest)

/-! ## Gray decoding and values -/

/-- `GSPLANES[J + 1] XOR GSPLANES[J]` over a `w × h` image (C.5 step 3 b). -/
def xorPlane (w h : Nat) (hi lo : Bitmap) : Bitmap :=
  Bitmap.ofFn w h fun x y => Bool.xor (hi.get x y) (lo.get x y)

/-- Gray decoding (C.5 steps 1–3): from the coded planes, most significant first, and the true
value of the plane above (`none` for the most significant plane, which is kept as decoded),
the true planes, most significant first. -/
def ungray (w h : Nat) : Option Bitmap → List Bitmap → List Bitmap
  | _, [] => []
  | none, c :: cs => c :: ungray w h (some c) cs
  | some hi, c :: cs =>
    let t := xorPlane w h hi c
    t :: ungray w h (some t) cs

/-- `Σ_J GSPLANES[J][x, y] · 2^J` over the true planes **least significant first**
(C.5 step 4). -/
def value (planes : List Bitmap) (x y : Nat) : Nat :=
  match planes with
  | [] => 0
  | pl :: rest => (pl.get x y).toNat + 2 * value rest x y

/-- GSVALS from the true planes (most significant first): `GSH` rows of `GSW` values, row `y`
lists `GSVALS[0, y] … GSVALS[GSW − 1, y]`. -/
def values (w h : Nat) (planesMsbFirst : List Bitmap) : List (List Nat) :=
  (List.range h).map fun y => (List.range w).map fun x => value planesMsbFirst.reverse x y

/-- The coded planes, most significant first: arithmetic (INITDEC on `data`, fresh contexts of
the plane template) or MMR (on the bits of `data`, MSB first). -/
def codedPlanes (p : Params) (data : List UInt8) : Option (List Bitmap) :=
  if p.mmr then (mmrPlanes p.width p.height p.bpp (bitsOfList data)).map (·.1)
  else
    let gp := genericParams p
    (arithPlanes gp p.bpp (MQ.initdec data) (MQ.freshContexts (Generic.contextCount gp))).map
      (·.1)

/-- **The grey-scale image decoding procedure** (Annex C, C.5): GSVALS as `GSH` rows of `GSW`
values (row `y`, column `x` = `GSVALS[x, y]`), each below `2 ^ GSBPP` (`decode_lt`); `none`
when a plane cannot be decoded. -/
def decode (p : Params) (data : List UInt8) : Option (List (List Nat)) :=
  (codedPlanes p data).map fun coded => values p.width p.height (ungray p.width p.height none coded)

/-! ## Theorems -/

/-- `n ≤ 2 ^ ⌈log₂ n⌉`. -/
theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · simp only [Nat.pow_zero]; omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- The AT pixels of Table C.4 are each valid template's nominal AT pixels. -/
theorem atPixels_eq_nominal :
    atPixels 0 = Generic.Template.nominalAT .t0 ∧ atPixels 1 = Generic.Template.nominalAT .t1 ∧
      atPixels 2 = Generic.Template.nominalAT .t2 ∧
      atPixels 3 = Generic.Template.nominalAT .t3 := ⟨rfl, rfl, rfl, rfl⟩

/-- `arithPlanes` decodes exactly `n` planes. -/
theorem arithPlanes_length (gp : Generic.Params) :
    ∀ (n : Nat) (s : State) (cxs : Contexts) {r : List Bitmap × State × Contexts},
      arithPlanes gp n s cxs = some r → r.1.length = n
  | 0, _, _, _, h => by simp only [arithPlanes, Option.some.injEq] at h; subst h; rfl
  | n + 1, s, cxs, r, h => by
    unfold arithPlanes at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hr
        simp only [Option.some.injEq] at h; subst h
        simp only [List.length_cons, arithPlanes_length gp n _ _ hr]

/-- `mmrPlanes` decodes exactly `n` planes. -/
theorem mmrPlanes_length (w h : Nat) :
    ∀ (n : Nat) (bits : List Bool) {r : List Bitmap × List Bool},
      mmrPlanes w h n bits = some r → r.1.length = n
  | 0, _, _, hr => by simp only [mmrPlanes, Option.some.injEq] at hr; subst hr; rfl
  | n + 1, bits, r, hr => by
    unfold mmrPlanes at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · rename_i hm
        simp only [Option.some.injEq] at hr; subst hr
        simp only [List.length_cons, mmrPlanes_length w h n _ hm]

/-- The coded planes are GSBPP planes. -/
theorem codedPlanes_length {p : Params} {data : List UInt8} {cs : List Bitmap}
    (h : codedPlanes p data = some cs) : cs.length = p.bpp := by
  unfold codedPlanes at h
  split at h
  · cases hm : mmrPlanes p.width p.height p.bpp (bitsOfList data) with
    | none => rw [hm] at h; cases h
    | some r =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact mmrPlanes_length _ _ _ _ hm
  · simp only at h
    cases ha : arithPlanes (genericParams p) p.bpp (MQ.initdec data)
        (MQ.freshContexts (Generic.contextCount (genericParams p))) with
    | none => rw [ha] at h; cases h
    | some r =>
      rw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact arithPlanes_length _ _ _ _ ha

/-- Gray decoding keeps the number of planes. -/
theorem ungray_length (w h : Nat) :
    ∀ (hi : Option Bitmap) (cs : List Bitmap), (ungray w h hi cs).length = cs.length
  | _, [] => by simp [ungray]
  | none, c :: cs => by simp [ungray, ungray_length w h _ cs]
  | some _, c :: cs => by simp [ungray, ungray_length w h _ cs]

/-- A value of `k` planes is below `2 ^ k`. -/
theorem value_lt (x y : Nat) : ∀ planes : List Bitmap, value planes x y < 2 ^ planes.length
  | [] => by simp [value]
  | pl :: rest => by
    have := value_lt x y rest
    have : (pl.get x y).toNat ≤ 1 := by cases pl.get x y <;> decide
    simp only [value, List.length_cons, Nat.pow_succ]
    omega

/-- The decoded image has `GSH` rows of `GSW` values. -/
theorem decode_dims {p : Params} {data : List UInt8} {gi : List (List Nat)}
    (h : decode p data = some gi) : gi.length = p.height ∧ ∀ row ∈ gi, row.length = p.width := by
  unfold decode at h
  cases hc : codedPlanes p data with
  | none => rw [hc] at h; cases h
  | some cs =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h; subst h
    refine ⟨by simp [values], ?_⟩
    intro row hrow
    simp only [values, List.mem_map] at hrow
    obtain ⟨y, -, rfl⟩ := hrow
    simp

/-- Every decoded value is below `2 ^ GSBPP`. -/
theorem decode_lt {p : Params} {data : List UInt8} {gi : List (List Nat)}
    (h : decode p data = some gi) : ∀ row ∈ gi, ∀ v ∈ row, v < 2 ^ p.bpp := by
  unfold decode at h
  cases hc : codedPlanes p data with
  | none => rw [hc] at h; cases h
  | some cs =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h; subst h
    intro row hrow v hv
    simp only [values, List.mem_map] at hrow
    obtain ⟨y, -, rfl⟩ := hrow
    simp only [List.mem_map] at hv
    obtain ⟨x, -, rfl⟩ := hv
    have := value_lt x y (ungray p.width p.height none cs).reverse
    rwa [List.length_reverse, ungray_length, codedPlanes_length hc] at this

/-! ## Checks -/

section Checks

#guard (List.range 10).map ceilLog2 == [0, 0, 1, 2, 2, 3, 3, 3, 3, 4]
#guard ceilLog2 16 == 4 && ceilLog2 17 == 5 && ceilLog2 (2 ^ 32) == 32

/-- A plane from a list of rows (`'#'` = 1). -/
private def plane (rows : List String) : Bitmap :=
  Bitmap.ofFn ((rows.headD "").length) rows.length fun x y =>
    ((rows.getD y "").toList.getD x '.') == '#'

-- Gray decoding of the values 0 … 7 in one row: the Gray code of `v` is `v XOR (v >> 1)`,
-- planes (most significant first) 00001111, 00111100, 01100110.
#guard values 8 1 (ungray 8 1 none
  [plane ["....####"], plane ["..####.."], plane [".##..##."]]) == [[0, 1, 2, 3, 4, 5, 6, 7]]

-- No plane: every value is 0.
#guard values 3 2 (ungray 3 2 none []) == [[0, 0, 0], [0, 0, 0]]
#guard decode { mmr := false, bpp := 0, width := 2, height := 1, template := 0 } [] ==
  some [[0, 0]]

end Checks

end JBIG2.Spec.GrayScale
