import JBIG2.Bytes
import JBIG2.Limits

/-!
# Region segment information field and combination operators (Plan.md §3, §5.2; task 1.4)

The 17-byte **region segment information field** of T.88 7.4.1, which starts the data part of
every region segment (text 7.4.3, halftone 7.4.5, generic 7.4.6, generic refinement 7.4.7),
and the **combination operators** of clause 8.2 (`CombOp`) shared with page make-up
(`JBIG2/Page.lean`, task 3.9) and the page default operator of 7.4.8.5 (`JBIG2/PageInfo.lean`).

Layout (all multi-byte fields most significant byte first):

| Bytes | Field |
|---|---|
| 0–3 | region segment bitmap width |
| 4–7 | region segment bitmap height |
| 8–11 | region segment bitmap X location |
| 12–15 | region segment bitmap Y location |
| 16 | region segment flags |

Region segment flags: bits 0–2 the **external combination operator** (0 OR, 1 AND, 2 XOR,
3 XNOR, 4 REPLACE; 5–7 are not defined → `malformed`); bit 3 the colour extension flag
`COLEXTFLAG` of Amd 3 (T.88 2018) → `unsupported` (with NOTE 3 of 7.4.1: when it is 1 the
operator must be REPLACE, otherwise `malformed`); bits 4–7 reserved, must be 0 →
`malformed`. Strictness follows SerenityOS `decode_region_segment_information_field` and
hayro-jbig2's strict mode (`parse_region_segment_info`); jbig2dec ignores bits 3–7.

**Values are kept raw.** The four 32-bit fields are kept as `Nat < 2³²` exactly as stored: every
source read (jbig2dec, SerenityOS, hayro-jbig2) reads them as unsigned and leaves their
interpretation (e.g. a location used as a signed offset, a height of `0xFFFFFFFF` in a generic
region of unknown data length, 7.2.7 / 7.4.6.4, whose real height is the row count at the end
of the data) to the region and page stages. Hence the parser applies **no** `Limits` check;
`checkBitmapSize` is the shared check that the stages apply to the size they actually
allocate (Plan.md §3 rule 3).

Errors: every error carries the reader's `stage` (the caller picks `.segment` or a region
stage). Flag errors have as offset the absolute position of the flags byte, `a` = the flags
byte, `b` = 1 reserved bits set, 2 undefined operator, 3 COLEXTFLAG with an operator other
than REPLACE, 4 COLEXTFLAG (`unsupported`).

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1);
clause numbers and layouts come from SerenityOS `JBIG2Loader.cpp`/`JBIG2Shared.h`, jbig2dec
`jbig2_segment.c`/`jbig2_generic.c` and hayro-jbig2 `decode/mod.rs` at the commits pinned in
`docs/standard.md` §1.2. Re-check against the text when it is available.
-/

namespace JBIG2

/-- The combination operators of T.88 8.2 (region segment flags, 7.4.1, values 0–4; the page
default operator of 7.4.8.5 uses values 0–3). -/
inductive CombOp where
  /-- 0: OR. -/
  | or
  /-- 1: AND. -/
  | and
  /-- 2: XOR. -/
  | xor
  /-- 3: XNOR. -/
  | xnor
  /-- 4: REPLACE. -/
  | replace
  deriving Repr, DecidableEq, Inhabited

namespace CombOp

/-- The code of an operator in the stream (0 OR, 1 AND, 2 XOR, 3 XNOR, 4 REPLACE). -/
def toNat : CombOp → Nat
  | .or => 0
  | .and => 1
  | .xor => 2
  | .xnor => 3
  | .replace => 4

/-- The operator with a given code, if the code is defined (0–4). -/
def ofNat? : Nat → Option CombOp
  | 0 => some .or
  | 1 => some .and
  | 2 => some .xor
  | 3 => some .xnor
  | 4 => some .replace
  | _ => none

/-- Decoding the code of an operator gives the operator back. -/
theorem ofNat?_toNat (c : CombOp) : ofNat? c.toNat = some c := by
  cases c <;> rfl

/-- Every code is below 5. -/
theorem toNat_lt (c : CombOp) : c.toNat < 5 := by
  cases c <;> decide

/-- A decoded operator has the code it was decoded from. -/
theorem toNat_of_ofNat? {n : Nat} {c : CombOp} (h : ofNat? n = some c) : c.toNat = n := by
  match n, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h => cases h; rfl
  | _ + 5, h => cases h

/-- A code decodes exactly when it is below 5. -/
theorem ofNat?_isSome_iff (n : Nat) : (ofNat? n).isSome ↔ n < 5 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | k + 5 => simp [ofNat?]

end CombOp

/-- The region segment information field (T.88 7.4.1). Sizes and locations are the raw 32-bit
values (see the module doc). -/
structure RegionInfo where
  /-- Region segment bitmap width. -/
  width : Nat
  /-- Region segment bitmap height (`0xFFFFFFFF` is possible in an immediate generic region
  of unknown data length, 7.2.7). -/
  height : Nat
  /-- Region segment bitmap X location. -/
  x : Nat
  /-- Region segment bitmap Y location. -/
  y : Nat
  /-- External combination operator (flags bits 0–2). -/
  op : CombOp
  deriving Repr, DecidableEq, Inhabited

/-- Decodes the region segment flags byte `f` (T.88 7.4.1) read at absolute `offset`: bits 4–7
must be 0, bit 3 (`COLEXTFLAG`) is `unsupported` (or `malformed` when the operator is not
REPLACE), bits 0–2 must be a defined operator. -/
def decodeRegionFlags (stage : Stage) (offset f : Nat) : Except Error CombOp :=
  if f / 16 ≠ 0 then .error (Error.malformed stage offset f 1)
  else if f / 8 % 2 = 1 then
    if f % 8 = 4 then .error (Error.unsupported stage offset f 4)
    else .error (Error.malformed stage offset f 3)
  else match CombOp.ofNat? (f % 8) with
    | some op => .ok op
    | none => .error (Error.malformed stage offset f 2)

/-- The flags byte that encodes an operator decodes to that operator. -/
theorem decodeRegionFlags_toNat (stage : Stage) (offset : Nat) (c : CombOp) :
    decodeRegionFlags stage offset c.toNat = .ok c := by
  cases c <;> rfl

/-- A decoded operator has the code held in bits 0–2 of the flags byte, and the flags byte is
that code (bits 3–7 are 0). -/
theorem decodeRegionFlags_ok {stage : Stage} {offset f : Nat} {c : CombOp}
    (h : decodeRegionFlags stage offset f = .ok c) : c.toNat = f := by
  unfold decodeRegionFlags at h
  by_cases h1 : f / 16 ≠ 0
  · simp [h1] at h
  · by_cases h2 : f / 8 % 2 = 1
    · simp only [h1, h2, ↓reduceIte] at h; split at h <;> cases h
    · simp only [h1, h2, ↓reduceIte] at h
      split at h
      · rename_i op hop; cases h
        have := CombOp.toNat_of_ofNat? hop
        omega
      · cases h

/-- Parses the 17-byte region segment information field (T.88 7.4.1). No `Limits` check (see
the module doc and `checkBitmapSize`). -/
def parseRegionInfo (r : Reader) : Except Error (RegionInfo × Reader) := do
  let (width, r) ← r.u32
  let (height, r) ← r.u32
  let (x, r) ← r.u32
  let (y, r) ← r.u32
  let (f, r') ← r.u8
  let op ← decodeRegionFlags r.stage r.pos f
  pure ({ width, height, x, y, op }, r')

/-- A successful `parseRegionInfo` consumes exactly 17 bytes, keeps buffer, end and stage, and
returns 32-bit sizes and locations. -/
theorem parseRegionInfo_spec {r r' : Reader} {ri : RegionInfo}
    (h : parseRegionInfo r = .ok (ri, r')) :
    r'.pos = r.pos + 17 ∧ r'.stop = r.stop ∧ r'.data = r.data ∧ r'.stage = r.stage ∧
    ri.width < 4294967296 ∧ ri.height < 4294967296 ∧ ri.x < 4294967296 ∧
    ri.y < 4294967296 := by
  simp only [parseRegionInfo, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨w, r1⟩ := p1
  split at h; · cases h
  rename_i p2 h2; obtain ⟨hh, r2⟩ := p2
  split at h; · cases h
  rename_i p3 h3; obtain ⟨x, r3⟩ := p3
  split at h; · cases h
  rename_i p4 h4; obtain ⟨y, r4⟩ := p4
  split at h; · cases h
  rename_i p5 h5; obtain ⟨f, r5⟩ := p5
  split at h; · cases h
  cases h
  obtain ⟨a1, b1, c1, d1, e1⟩ := Reader.u32_spec h1
  obtain ⟨a2, b2, c2, d2, e2⟩ := Reader.u32_spec h2
  obtain ⟨a3, b3, c3, d3, e3⟩ := Reader.u32_spec h3
  obtain ⟨a4, b4, c4, d4, e4⟩ := Reader.u32_spec h4
  obtain ⟨a5, b5, c5, d5, -⟩ := Reader.u8_spec h5
  dsimp only at *
  refine ⟨by omega, by rw [b5, b4, b3, b2, b1], by rw [c5, c4, c3, c2, c1],
    by rw [d5, d4, d3, d2, d1], e1, e2, e3, e4⟩

/-- Checks the size of a bitmap about to be allocated (page or region) against `Limits`
(Plan.md §3 rule 3): width and height against `maxPageSide`, then the area, formed in `Nat`,
against `maxPageArea`. -/
def checkBitmapSize (L : Limits) (w h : Nat) (stage : Stage) (offset : Nat := 0) :
    Except Error Unit := do
  L.check .pageSide w stage offset
  L.check .pageSide h stage offset
  L.check .pageArea (w * h) stage offset

/-- `checkBitmapSize` succeeds exactly when both sides and the area are within the limits. -/
theorem checkBitmapSize_ok_iff (L : Limits) (w h : Nat) (s : Stage) (o : Nat) :
    checkBitmapSize L w h s o = .ok () ↔
      w ≤ L.maxPageSide ∧ h ≤ L.maxPageSide ∧ w * h ≤ L.maxPageArea := by
  unfold checkBitmapSize Limits.check
  by_cases h1 : w ≤ L.maxPageSide <;> by_cases h2 : h ≤ L.maxPageSide <;>
    by_cases h3 : w * h ≤ L.maxPageArea <;>
    simp [Limits.get, h1, h2, h3, bind, Except.bind]

end JBIG2
