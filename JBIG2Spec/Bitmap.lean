import JBIG2.Bitmap

/-!
# Specification bitmaps and combination operators (Plan.md §5.1, §5.2; T.88 6.2, 8.2)

The specification's bitmap is read **pixel by pixel**: a width, a height and the rows as
lists of pixels, row 0 (top) first, each row from column 0 (left), `true` = 1 = black
(T.88 6.2 bitmap conventions). It is executable and has decidable equality, so the
generic-region spec (3.3), the equality theorems (C5, C6) and the tests compare bitmaps
with `=`. Reading is total: `get` (and `getI` at signed coordinates) returns `false` (0)
for every pixel outside the bitmap, as the template pixels of 6.2.5.3 require; `set` is a
no-op outside. A spec bitmap is well formed (`WF`) when it has `height` rows of `width`
pixels; every constructor here yields one, and `ext` says that well-formed bitmaps of the
same size are equal when they read the same everywhere.

The **abstraction function** `JBIG2.Bitmap.toSpec` maps a packed bitmap
(`JBIG2/Bitmap.lean`) to the spec bitmap with the same pixels. It commutes with reading
(`toSpec_get`, `toSpec_getI`), writing (`toSpec_set`, `toSpec_setByte`) and allocation
(`toSpec_alloc`, `toSpec_new`); padding bits are invisible to it.

The five **combination operators** of T.88 8.2 per pixel (`CombOp.apply`, operand order
`dst src`: the result for a destination (page or region) pixel `dst` combined with a
source pixel `src`): OR, AND, XOR, XNOR (= NOT XOR) and REPLACE (the result is `src`).
`pbm` is the PBM P4 raster of a spec bitmap (rows of `⌈width / 8⌉` bytes, MSB first,
padding bits 0).

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
The operator semantics and operand order follow jbig2dec `jbig2_image.c`
(`jbig2_image_compose`: `dst |= src`, `dst &= src`, `dst ^= src`, `dst ^= ~src`,
`dst = src`) at commit `27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9`; re-check against 8.2
when the text is available.
-/

namespace JBIG2

/-- A combination operator of T.88 8.2 applied to one pixel: `apply op dst src` is the new
value of a destination pixel `dst` combined with the source pixel `src` (REPLACE takes
`src`). -/
def CombOp.apply : CombOp → Bool → Bool → Bool
  | .or, d, s => d || s
  | .and, d, s => d && s
  | .xor, d, s => Bool.xor d s
  | .xnor, d, s => !(Bool.xor d s)
  | .replace, _, s => s

/-- The truth tables of the five operators (destination first, then source). -/
theorem CombOp.apply_table :
    (CombOp.or.apply false false, CombOp.or.apply false true, CombOp.or.apply true false,
      CombOp.or.apply true true) = (false, true, true, true) ∧
    (CombOp.and.apply false false, CombOp.and.apply false true, CombOp.and.apply true false,
      CombOp.and.apply true true) = (false, false, false, true) ∧
    (CombOp.xor.apply false false, CombOp.xor.apply false true, CombOp.xor.apply true false,
      CombOp.xor.apply true true) = (false, true, true, false) ∧
    (CombOp.xnor.apply false false, CombOp.xnor.apply false true,
      CombOp.xnor.apply true false, CombOp.xnor.apply true true) = (true, false, false, true) ∧
    (CombOp.replace.apply false false, CombOp.replace.apply false true,
      CombOp.replace.apply true false, CombOp.replace.apply true true) =
      (false, true, false, true) := by
  decide

/-- REPLACE ignores the destination. -/
theorem CombOp.apply_replace (d s : Bool) : CombOp.replace.apply d s = s := rfl

namespace Spec

/-- A bitmap read pixel by pixel (see the module doc): `rows` lists the rows top to bottom,
each row left to right, `true` = black. -/
structure Bitmap where
  /-- Width in pixels. -/
  width : Nat
  /-- Height in pixels. -/
  height : Nat
  /-- The rows, top first; well formed when there are `height` rows of `width` pixels. -/
  rows : List (List Bool)
  deriving Repr, DecidableEq, Inhabited

namespace Bitmap

/-- Well formed: `height` rows of `width` pixels each. -/
def WF (b : Bitmap) : Prop := b.rows.length = b.height ∧ ∀ r ∈ b.rows, r.length = b.width

/-- The `w × h` bitmap whose pixels are all `v` (T.88 8.2: a page filled with its default
pixel value). -/
def new (w h : Nat) (v : Bool) : Bitmap := ⟨w, h, List.replicate h (List.replicate w v)⟩

/-- The `w × h` bitmap with pixel `(x, y)` equal to `f x y`. -/
def ofFn (w h : Nat) (f : Nat → Nat → Bool) : Bitmap :=
  ⟨w, h, (List.range h).map fun y => (List.range w).map fun x => f x y⟩

/-- Pixel `(x, y)`; `false` (0) outside the bitmap. -/
def get (b : Bitmap) (x y : Nat) : Bool :=
  if x < b.width ∧ y < b.height then (b.rows.getD y []).getD x false else false

/-- Pixel at signed coordinates; `false` at negative ones and outside the bitmap. -/
def getI (b : Bitmap) (x y : Int) : Bool :=
  match x, y with
  | .ofNat x, .ofNat y => b.get x y
  | _, _ => false

/-- Sets pixel `(x, y)` to `v`; a no-op outside the bitmap. -/
def set (b : Bitmap) (x y : Nat) (v : Bool) : Bitmap :=
  if x < b.width ∧ y < b.height then
    { b with rows := b.rows.set y ((b.rows.getD y []).set x v) }
  else b

/-- Eight pixels as a byte, the first in the most significant bit. -/
def packByte (f : Nat → Bool) : UInt8 :=
  ((List.range 8).foldl (fun acc k => acc * 2 + if f k then 1 else 0) 0).toUInt8

/-- The PBM P4 raster (no header): `height` rows of `⌈width / 8⌉` bytes, MSB first,
1 = black, padding bits 0. -/
def pbm (b : Bitmap) : List UInt8 :=
  (List.range b.height).flatMap fun y =>
    (List.range (JBIG2.Bitmap.strideOf b.width)).map fun c =>
      packByte fun k => b.get (8 * c + k) y

/-! ### Lemmas -/

/-- `new` is well formed. -/
theorem wf_new (w h : Nat) (v : Bool) : (new w h v).WF := by
  refine ⟨by simp [new], ?_⟩
  intro r hr
  simp only [new, List.mem_replicate] at hr
  rw [hr.2]; simp [new]

/-- `ofFn` is well formed. -/
theorem wf_ofFn (w h : Nat) (f : Nat → Nat → Bool) : (ofFn w h f).WF := by
  refine ⟨by simp [ofFn], ?_⟩
  intro r hr
  simp only [ofFn, List.mem_map] at hr
  obtain ⟨y, -, rfl⟩ := hr
  simp [ofFn]

/-- `set` keeps the width. -/
@[simp] theorem width_set (b : Bitmap) (x y : Nat) (v : Bool) : (b.set x y v).width = b.width := by
  unfold set; split <;> rfl

/-- `set` keeps the height. -/
@[simp] theorem height_set (b : Bitmap) (x y : Nat) (v : Bool) :
    (b.set x y v).height = b.height := by
  unfold set; split <;> rfl

/-- `set` keeps a bitmap well formed. -/
theorem wf_set {b : Bitmap} (hb : b.WF) (x y : Nat) (v : Bool) : (b.set x y v).WF := by
  unfold set
  split
  · refine ⟨by simp [hb.1], ?_⟩
    intro r hr
    simp only at hr ⊢
    rcases List.mem_or_eq_of_mem_set hr with h | h
    · exact hb.2 r h
    · rw [h, List.length_set]
      have hy : y < b.rows.length := by rw [hb.1]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy, Option.getD_some]
      exact hb.2 _ (List.getElem_mem hy)
  · exact hb

/-- Outside the bitmap every pixel reads `false`. -/
theorem get_eq_false {b : Bitmap} {x y : Nat} (h : ¬ (x < b.width ∧ y < b.height)) :
    b.get x y = false := by
  unfold get; rw [ite_eq_right h]

/-- Pixels of `ofFn`. -/
theorem get_ofFn (w h : Nat) (f : Nat → Nat → Bool) (x y : Nat) :
    (ofFn w h f).get x y = (decide (x < w ∧ y < h) && f x y) := by
  simp only [get, ofFn]
  by_cases hin : x < w ∧ y < h
  · simp [hin, List.getD_eq_getElem?_getD]
  · simp only [hin, ite_false, decide_false, Bool.false_and]

/-- Pixels of `new`. -/
theorem get_new (w h : Nat) (v : Bool) (x y : Nat) :
    (new w h v).get x y = (decide (x < w ∧ y < h) && v) := by
  simp only [get, new]
  by_cases hin : x < w ∧ y < h
  · simp [hin, List.getD_eq_getElem?_getD]
  · simp only [hin, ite_false, decide_false, Bool.false_and]

/-- Reading after `set`: the written pixel reads `v` when it is inside the bitmap; every
other pixel is unchanged. -/
theorem get_set {b : Bitmap} (hb : b.WF) (x y : Nat) (v : Bool) (x' y' : Nat) :
    (b.set x y v).get x' y' =
      if x' = x ∧ y' = y ∧ x < b.width ∧ y < b.height then v else b.get x' y' := by
  by_cases hin : x < b.width ∧ y < b.height
  · have hs : b.set x y v = { b with rows := b.rows.set y ((b.rows.getD y []).set x v) } := by
      unfold set; rw [ite_eq_left hin]
    rw [hs]
    unfold get
    simp only
    by_cases hin' : x' < b.width ∧ y' < b.height
    · rw [ite_eq_left hin', ite_eq_left hin']
      have hy : y < b.rows.length := by rw [hb.1]; exact hin.2
      have hy' : y' < b.rows.length := by rw [hb.1]; exact hin'.2
      have hrow : ∀ r ∈ b.rows, r.length = b.width := hb.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set, hy, hy', getElem?_pos,
        Option.getD_some]
      by_cases hyy : y = y'
      · subst hyy
        have hx : x < b.rows[y].length := by rw [hrow _ (List.getElem_mem hy)]; exact hin.1
        have hx' : x' < b.rows[y].length := by rw [hrow _ (List.getElem_mem hy)]; exact hin'.1
        simp only [ite_true, List.getElem?_set, hx, hx', getElem?_pos, Option.getD_some]
        by_cases hxx : x = x'
        · subst hxx; simp [hin]
        · simp [hxx, Ne.symm hxx]
      · simp [hyy, Ne.symm hyy]
    · rw [ite_eq_right hin', ite_eq_right hin']
      split
      · rename_i h; obtain ⟨rfl, rfl, -, -⟩ := h; exact absurd hin hin'
      · rfl
  · have : b.set x y v = b := by unfold set; rw [ite_eq_right hin]
    rw [this, ite_eq_right]
    exact fun h => hin ⟨h.2.2.1, h.2.2.2⟩

/-- The written pixel reads back. -/
theorem get_set_self {b : Bitmap} (hb : b.WF) {x y : Nat} (v : Bool) (hx : x < b.width)
    (hy : y < b.height) : (b.set x y v).get x y = v := by
  rw [get_set hb, ite_eq_left ⟨rfl, rfl, hx, hy⟩]

/-- Every other pixel is unchanged by `set`. -/
theorem get_set_ne {b : Bitmap} (hb : b.WF) {x y x' y' : Nat} (v : Bool)
    (h : x' ≠ x ∨ y' ≠ y) : (b.set x y v).get x' y' = b.get x' y' := by
  rw [get_set hb, ite_eq_right]
  rintro ⟨h1, h2, -, -⟩
  cases h <;> contradiction

/-- Reading at signed coordinates: natural coordinates read `get`, negative ones `false`. -/
theorem getI_eq (b : Bitmap) (x y : Int) :
    b.getI x y = if 0 ≤ x ∧ 0 ≤ y then b.get x.toNat y.toNat else false := by
  unfold getI
  cases x <;> cases y <;> simp <;> omega

/-- Extensionality: well-formed bitmaps of the same size that read the same everywhere are
equal. -/
theorem ext {a b : Bitmap} (ha : a.WF) (hb : b.WF) (hw : a.width = b.width)
    (hh : a.height = b.height) (hg : ∀ x y, x < a.width → y < a.height → a.get x y = b.get x y) :
    a = b := by
  obtain ⟨wa, ha', ra⟩ := a
  obtain ⟨wb, hb', rb⟩ := b
  simp only at hw hh
  subst hw; subst hh
  obtain ⟨la, ra'⟩ := ha
  obtain ⟨lb, rb'⟩ := hb
  simp only at la ra' lb rb' hg
  congr
  apply List.ext_getElem (by rw [la, lb])
  intro y hya hyb
  have hy : y < ha' := la ▸ hya
  have lra := ra' _ (List.getElem_mem hya)
  have lrb := rb' _ (List.getElem_mem hyb)
  apply List.ext_getElem (by rw [lra, lrb])
  intro x hxa hxb
  have hx : x < wa := lra ▸ hxa
  have := hg x y hx hy
  unfold get at this
  simp only [ite_eq_left (show x < wa ∧ y < ha' from ⟨hx, hy⟩), List.getD_eq_getElem?_getD,
    hya, hyb, hxa, hxb, getElem?_pos, Option.getD_some] at this
  exact this

/-- A well-formed bitmap is the `ofFn` of its pixels. -/
theorem eq_ofFn {b : Bitmap} (hb : b.WF) : b = ofFn b.width b.height b.get := by
  apply ext hb (wf_ofFn _ _ _) rfl rfl
  intro x y hx hy
  rw [get_ofFn, decide_eq_true ⟨hx, hy⟩, Bool.true_and]

end Bitmap

end Spec

namespace Bitmap

/-- The abstraction function: the spec bitmap with the same size and pixels (padding bits
are not pixels). -/
def toSpec (b : Bitmap) : Spec.Bitmap := Spec.Bitmap.ofFn b.width b.height b.get

/-- `toSpec` keeps the width. -/
@[simp] theorem toSpec_width (b : Bitmap) : b.toSpec.width = b.width := rfl

/-- `toSpec` keeps the height. -/
@[simp] theorem toSpec_height (b : Bitmap) : b.toSpec.height = b.height := rfl

/-- `toSpec` is well formed. -/
theorem toSpec_wf (b : Bitmap) : b.toSpec.WF := Spec.Bitmap.wf_ofFn _ _ _

/-- Reading commutes with the abstraction. -/
theorem toSpec_get (b : Bitmap) (x y : Nat) : b.toSpec.get x y = b.get x y := by
  unfold toSpec
  rw [Spec.Bitmap.get_ofFn]
  by_cases hin : x < b.width ∧ y < b.height
  · rw [decide_eq_true hin, Bool.true_and]
  · rw [decide_eq_false hin, Bool.false_and, get_eq_false hin]

/-- Reading at signed coordinates commutes with the abstraction. -/
theorem toSpec_getI (b : Bitmap) (x y : Int) : b.toSpec.getI x y = b.getI x y := by
  rw [Spec.Bitmap.getI_eq, getI_eq, toSpec_get]

/-- Writing a pixel commutes with the abstraction. -/
theorem toSpec_set (b : Bitmap) (x y : Nat) (v : Bool) :
    (b.set x y v).toSpec = b.toSpec.set x y v := by
  apply Spec.Bitmap.ext (toSpec_wf _) (Spec.Bitmap.wf_set (toSpec_wf _) _ _ _)
    (by simp) (by simp)
  intro x' y' _ _
  rw [toSpec_get, Spec.Bitmap.get_set (toSpec_wf _), toSpec_get, get_set]
  rfl

/-- Writing a byte of a row: the spec bitmap gets the bits of `v` at the pixels of that byte
inside the bitmap. -/
theorem toSpec_setByte (b : Bitmap) (y c : Nat) (v : UInt8) :
    (b.setByte y c v).toSpec =
      Spec.Bitmap.ofFn b.width b.height fun x y' =>
        if y' = y ∧ x / 8 = c then bitAt v (x % 8) else b.get x y' := by
  apply Spec.Bitmap.ext (toSpec_wf _) (Spec.Bitmap.wf_ofFn _ _ _) (width_setByte b y c v)
    (height_setByte b y c v)
  intro x y' hx hy
  simp only [toSpec_width, width_setByte, toSpec_height, height_setByte] at hx hy
  rw [toSpec_get, get_setByte, Spec.Bitmap.get_ofFn, decide_eq_true ⟨hx, hy⟩, Bool.true_and]
  by_cases h : y' = y ∧ x / 8 = c
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl, hx, hy⟩, ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), ite_eq_right h]

/-- A fresh bitmap abstracts to the spec's fresh bitmap. -/
theorem toSpec_alloc (w h : Nat) (fill : Bool) :
    (alloc w h fill).toSpec = Spec.Bitmap.new w h fill := by
  apply Spec.Bitmap.ext (toSpec_wf _) (Spec.Bitmap.wf_new _ _ _) rfl rfl
  intro x y _ _
  rw [toSpec_get, get_alloc, Spec.Bitmap.get_new]
  rfl

/-- A successful `new` abstracts to the spec's fresh bitmap. -/
theorem toSpec_new {L : Limits} {w h : Nat} {fill : Bool} {s : Stage} {o : Nat} {b : Bitmap}
    (hb : new L w h fill s o = .ok b) : b.toSpec = Spec.Bitmap.new w h fill := by
  rw [(eq_alloc_of_new hb).1, toSpec_alloc]

end Bitmap

end JBIG2
