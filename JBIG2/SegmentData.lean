import JBIG2.Segment
import JBIG2.PageInfo

/-!
# Data headers of the coded segment types (Plan.md §3, §5.2; task 1.5)

Typed records and parsers for the fixed-layout **data headers** that start the data part of
the coded segment types (T.88 7.4.2–7.4.7, 7.4.13 with Annex B.2), and the rejection of the
colour palette segment (type 54, Amd 3):

| Segment (type) | Clause | Header layout (bytes) | Size |
|---|---|---|---|
| symbol dictionary (0) | 7.4.2.1 | flags 2 · AT 8 / 2 / 0 · refinement AT 4 / 0 · SDNUMEXSYMS 4 · SDNUMNEWSYMS 4 | 10–22 |
| text region (4, 6, 7) | 7.4.3.1 | region info 17 · flags 2 · Huffman flags 2 / 0 · refinement AT 4 / 0 · SBNUMINSTANCES 4 | 23–29 (fixed part) |
| pattern dictionary (16) | 7.4.4.1 | flags 1 · HDPW 1 · HDPH 1 · GRAYMAX 4 | 7 |
| halftone region (20, 22, 23) | 7.4.5.1 | region info 17 · flags 1 · HGW 4 · HGH 4 · HGX 4 (signed) · HGY 4 (signed) · HRX 2 · HRY 2 | 38 |
| generic region (36, 38, 39) | 7.4.6.1 | region info 17 · flags 1 · AT 0 (MMR) / 8 (template 0) / 24 (extended) / 2 | 18–42 |
| generic refinement region (40, 42, 43) | 7.4.7.1 | region info 17 · flags 1 · AT 4 / 0 | 18 or 22 |
| code table (53) | 7.4.13, B.2.1–B.2.3 | flags 1 · HTLOW 4 (signed) · HTHIGH 4 (signed) | 9 |
| colour palette (54) | Amd 3 | — | `unsupported` |

Every parser works on a `Reader` over one segment's data (task 1.3) and returns the record
and the reader **just past the header**, i.e. at the coded data that the decoding stages
(3.9, 4.7, 5.6, 6.5) consume. The parsers are written in the round-trip style of
`JBIG2/Region.lean` (fields read in order with `u8`/`u16`/`u32`/`i32`, the number of
adaptive-template pixels a function of the flags, no inline `if` around a read), so that task
1.7 proves `parse (serialise x) = x` with `rd_u8`/`rd_u16`/`rd_u32`/`rd_i32`, the flag
lemmas `decode*_encode` below and `toSigned8_fromSigned8`. Every parser has a progress lemma
(`parse*_spec`): it advances by exactly the header size, which is a function of the flags.

**Text region: where the fixed part stops.** `parseTextRegionHeader` reads 7.4.3.1.1–7.4.3.1.4.
When SBHUFF = 1 the returned reader stands at the **symbol ID Huffman decoding table**
(7.4.3.1.5 / 7.4.3.1.7: 35 four-bit RUNCODE lengths, then the run-coded symbol code lengths,
whose number SBNUMSYMS is the symbol count summed over the referred dictionaries), which is
bit-packed, depends on the referred-to segments and belongs to task 5.6; the coded data
follow it. When SBHUFF = 0 the reader stands at the arithmetic-coded data.

**Adaptive-template pixels** are kept as signed bytes (`ATPixel`, `Int` in `[-128, 127]`),
in stream order (x then y, A1 first). Their admissibility (6.2.5.4 / Figure 7: an AT pixel
must lie in the already decoded part of the window — `y < 0`, or `y = 0` and `x < 0`; for
refinement the window rules of 6.3.5.3) is **not** checked here: it is a decoding rule, left
to the region decoders (3.3/3.4, 4.1/4.2), which know the template in use (hayro-jbig2 checks
it while parsing, SerenityOS and jbig2dec in the decoder).

**Counts are not checked here.** SDNUMEXSYMS, SDNUMNEWSYMS, SBNUMINSTANCES, GRAYMAX, the
grid size HGW × HGH and the region sizes are kept as raw `Nat` (< 2³²); nothing is allocated
from them here. The decoding stages check them against `Limits` before they allocate
(Plan.md §3 rule 3). Every header has a fixed, small size, so nothing here is unbounded.

## Decisions (strict decoder)

The parsers reject (a) **reserved bits** that are set, (b) **undefined values** of defined
fields and (c) the one field combination that makes the header layout ambiguous. Every other
cross-field rule quoted from the text ("must be 0 when …") is **left to the decoding tasks**
(listed below), because conforming-suite producers break some of them (042_22.jb2 sets
SDRTEMPLATE with SDREFAGG = 0; 042_11.jb2 sets the refinement Huffman selectors with
SBREFINE = 0, `docs/standard.md` §5) and because only the decoder knows whether a field is in
effect. Such fields are kept raw, so the round trip needs no extra condition for them.

* Symbol dictionary flags (7.4.2.1.1): bits 13–15 reserved → `malformed` (SerenityOS, hayro
  strict). SDHUFFDH = 2 or SDHUFFDW = 2 (no table assigned) → `malformed`, whatever SDHUFF is
  (hayro rejects in the parser; SerenityOS rejects when the tables are selected). AT bytes:
  none if SDHUFF = 1; else 8 for SDTEMPLATE = 0, otherwise 2 (7.4.2.1.2). Refinement AT: 4
  bytes iff SDREFAGG = 1 and SDRTEMPLATE = 0 (7.4.2.1.3). Left to 5.6: SDHUFF = 0 ⇒ SDHUFFDH,
  SDHUFFDW, SDHUFFBMSIZE, SDHUFFAGGINST = 0; SDHUFF = 1 ⇒ SDTEMPLATE = 0; SDHUFF = 1 and
  SDREFAGG = 0 ⇒ both context bits 0; SDREFAGG = 0 ⇒ SDRTEMPLATE = 0 (all SerenityOS).
* Text region flags (7.4.3.1.1): all sixteen bits are defined (SBHUFF, SBREFINE, LOGSBSTRIPS,
  REFCORNER, TRANSPOSED, SBCOMBOP 2 bits, SBDEFPIXEL, SBDSOFFSET 5-bit two's complement,
  SBRTEMPLATE), so nothing is rejected there. Huffman flags (7.4.3.1.2): bit 15 reserved →
  `malformed` (SerenityOS; hayro strict; jbig2dec warns); SBHUFFFS = 2 and SBHUFFRDW/RDH/RDX/RDY
  = 2 (no table assigned) → `malformed`, whatever SBREFINE is (SerenityOS; 042_11 uses value 1).
  Left to 5.6: SBREFINE = 0 ⇒ SBRTEMPLATE = 0 and refinement selectors 0.
* **Colour.** The colour flag of a text (or generic, halftone, refinement) region is
  `COLEXTFLAG`, bit 3 of the region segment flags (7.4.1, Amd 3); `parseRegionInfo` returns
  `unsupported` for it (task 1.4), so no colour section (6.4.12) is ever reached. The colour
  palette segment (type 54) → `parseColourPalette` = `unsupported` (as SerenityOS; jbig2dec
  does not know the type).
* Pattern dictionary flags (7.4.4.1.1): bits 3–7 reserved → `malformed`. HDPW = 0 or
  HDPH = 0 → `malformed` (SerenityOS; hayro). Left to 6.5: HDMMR = 1 ⇒ HDTEMPLATE = 0.
* Halftone region flags (7.4.5.1.1): all bits defined (HMMR, HTEMPLATE, HENABLESKIP, HCOMBOP 3
  bits, HDEFPIXEL); HCOMBOP 5–7 (undefined operators) → `malformed`. HGX, HGY are signed
  32-bit; HRX, HRY are unsigned 16-bit 8.8 fixed point, kept raw. Left to 6.5: HMMR = 1 ⇒
  HTEMPLATE = 0.
* Generic region flags (7.4.6.2): bits 5–7 reserved → `malformed`. **EXTTEMPLATE** (bit 4,
  Amd 2) with MMR = 1 or GBTEMPLATE ≠ 0 → `malformed`: the survey says the extended template
  is used only with MMR = 0 and GBTEMPLATE = 0, and hayro-jbig2 silently ignores the bit
  otherwise; rejecting keeps the AT field size unambiguous (`docs/standard.md` §3, open point
  3). **Extended AT field: 24 bytes** (`GBATX1, GBATY1, …, GBATX12, GBATY12`, 12 signed
  pairs) as hayro-jbig2 reads it; SerenityOS reports that 7.4.6.3 announces a "32-byte field"
  but shows 24 bytes (`docs/standard.md` §3, open point 1) — re-check with the text. AT
  bytes: none if MMR = 1, 24 if EXTTEMPLATE = 1, 8 for GBTEMPLATE = 0, otherwise 2. Left to
  3.9: MMR = 1 ⇒ GBTEMPLATE = 0 (quoted by SerenityOS, jbig2dec warns) and TPGDON with MMR.
  The 4-byte row count at the end of an unknown-length immediate generic region (7.2.7) is
  task 1.3's / 3.9's business, not part of this header.
* Generic refinement region flags (7.4.7.2): bits 2–7 reserved → `malformed` (SerenityOS;
  hayro strict; jbig2dec warns). AT: 4 bytes iff GRTEMPLATE = 0 (7.4.7.3).
* Code table flags (B.2.1): bit 7 reserved → `malformed` (SerenityOS). HTPS = bits 1–3 + 1,
  HTRS = bits 4–6 + 1. HTLOW and HTHIGH are signed 32-bit (B.2.2, B.2.3); their order and
  the table lines are task 4.6's.

Error details: flag errors carry as offset the absolute position of the flags field, `a` =
the flags value and `b` = 1 reserved bits set, 2 an undefined field value, 5 EXTTEMPLATE
with MMR = 1 or GBTEMPLATE ≠ 0. A zero pattern size has the offset of that byte, `a` = 0,
`b` = 6. The colour palette error is `unsupported` at the start of the data, `a` = 54.
Truncation errors are the reader's (`Error.truncated`, offset of the failed read). Every
error carries the reader's `stage` (the caller chooses `.segment` or the region's stage).

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
Layouts, bit positions and clause numbers (2018 numbering) come from SerenityOS
`JBIG2Loader.cpp`/`JBIG2Shared.cpp`, jbig2dec `jbig2_symbol_dict.c`, `jbig2_text.c`,
`jbig2_halftone.c`, `jbig2_generic.c`, `jbig2_refinement.c`, `jbig2_huffman.c` and
hayro-jbig2 `decode/{symbol,text,pattern,halftone,generic,generic_refinement,mod}.rs` at the
commits pinned in `docs/standard.md` §1.2, and were checked against the data headers of
`annex-h.jbig2` (Annex H.1). Re-check every decision above against the text when it is
available.
-/

namespace JBIG2

/-! ## Signed bytes and adaptive-template pixels -/

/-- The two's complement value of an 8-bit pattern `v < 256`. -/
def toSigned8 (v : Nat) : Int := if v < 128 then (v : Int) else (v : Int) - 256

/-- The 8-bit two's complement pattern of an `Int` in `[-128, 128)`. -/
def fromSigned8 (i : Int) : Nat := if 0 ≤ i then i.toNat else (i + 256).toNat

/-- `toSigned8` maps `[0, 256)` onto `[-128, 128)`. -/
theorem toSigned8_range {v : Nat} (_h : v < 256) : -128 ≤ toSigned8 v ∧ toSigned8 v < 128 := by
  unfold toSigned8; split <;> omega

/-- `toSigned8` inverts `fromSigned8` on `[-128, 128)`, whose patterns are bytes. -/
theorem toSigned8_fromSigned8 {i : Int} (h1 : -128 ≤ i) (h2 : i < 128) :
    toSigned8 (fromSigned8 i) = i ∧ fromSigned8 i < 256 := by
  unfold toSigned8 fromSigned8
  by_cases h : 0 ≤ i
  · simp only [h, ↓reduceIte]; split <;> omega
  · simp only [h, ↓reduceIte]; split <;> omega

/-- `fromSigned8` inverts `toSigned8` on bytes. -/
theorem fromSigned8_toSigned8 {v : Nat} (h : v < 256) : fromSigned8 (toSigned8 v) = v := by
  unfold toSigned8 fromSigned8; split <;> split <;> omega

/-- The two's complement value of a 5-bit pattern `v < 32` (SBDSOFFSET, 7.4.3.1.1). -/
def toSigned5 (v : Nat) : Int := if v < 16 then (v : Int) else (v : Int) - 32

/-- The 5-bit two's complement pattern of an `Int` in `[-16, 16)`. -/
def fromSigned5 (i : Int) : Nat := if 0 ≤ i then i.toNat else (i + 32).toNat

/-- `toSigned5` inverts `fromSigned5` on `[-16, 16)`, whose patterns are below 32. -/
theorem toSigned5_fromSigned5 {i : Int} (h1 : -16 ≤ i) (h2 : i < 16) :
    toSigned5 (fromSigned5 i) = i ∧ fromSigned5 i < 32 := by
  unfold toSigned5 fromSigned5
  by_cases h : 0 ≤ i
  · simp only [h, ↓reduceIte]; split <;> omega
  · simp only [h, ↓reduceIte]; split <;> omega

/-- `fromSigned5` inverts `toSigned5` on 5-bit patterns, and `toSigned5` lands in
`[-16, 16)`. -/
theorem fromSigned5_toSigned5 {v : Nat} (h : v < 32) :
    fromSigned5 (toSigned5 v) = v ∧ -16 ≤ toSigned5 v ∧ toSigned5 v < 16 := by
  unfold toSigned5 fromSigned5; split <;> split <;> omega

/-- An adaptive-template pixel offset (AT pixel), two signed bytes in stream order: x, then
y. Admissibility is checked by the decoders (see the module doc). -/
structure ATPixel where
  /-- Horizontal offset (`ATXk`), in `[-128, 127]`. -/
  x : Int
  /-- Vertical offset (`ATYk`), in `[-128, 127]`. -/
  y : Int
  deriving Repr, DecidableEq, Inhabited

/-- Both offsets of an AT pixel are signed bytes. -/
def ATPixel.WF (p : ATPixel) : Prop := -128 ≤ p.x ∧ p.x < 128 ∧ -128 ≤ p.y ∧ p.y < 128

/-- Reads one AT pixel: two signed bytes. -/
def readAT (r : Reader) : Except Error (ATPixel × Reader) := do
  let (x, r) ← r.u8
  let (y, r) ← r.u8
  pure (⟨toSigned8 x, toSigned8 y⟩, r)

/-- Reads `n` AT pixels (`2 n` bytes). Structural on `n`. -/
def readATs : Nat → Reader → Except Error (List ATPixel × Reader)
  | 0, r => .ok ([], r)
  | n + 1, r => do
    let (p, r) ← readAT r
    let (ps, r) ← readATs n r
    pure (p :: ps, r)

/-! ## Progress helpers -/

/-- `u8` advances by 1. -/
private theorem adv_u8 {r r' : Reader} {v : Nat} (h : r.u8 = .ok (v, r')) : Adv r r' 1 ∧ v < 256 := by
  obtain ⟨a, b, c, d, e⟩ := Reader.u8_spec h; exact ⟨⟨a, b, c, d⟩, e⟩

/-- `u16` advances by 2. -/
private theorem adv_u16 {r r' : Reader} {v : Nat} (h : r.u16 = .ok (v, r')) :
    Adv r r' 2 ∧ v < 65536 := by
  obtain ⟨a, b, c, d, e⟩ := Reader.u16_spec h; exact ⟨⟨a, b, c, d⟩, e⟩

/-- `u32` advances by 4. -/
private theorem adv_u32 {r r' : Reader} {v : Nat} (h : r.u32 = .ok (v, r')) :
    Adv r r' 4 ∧ v < 4294967296 := by
  obtain ⟨a, b, c, d, e⟩ := Reader.u32_spec h; exact ⟨⟨a, b, c, d⟩, e⟩

/-- `i32` advances by 4. -/
private theorem adv_i32 {r r' : Reader} {v : Int} (h : r.i32 = .ok (v, r')) :
    Adv r r' 4 ∧ -2147483648 ≤ v ∧ v < 2147483648 := by
  obtain ⟨a, b, c, d, e⟩ := Reader.i32_spec h; exact ⟨⟨a, b, c, d⟩, e⟩

/-- `parseRegionInfo` advances by 17. -/
private theorem adv_regionInfo {r r' : Reader} {ri : RegionInfo}
    (h : parseRegionInfo r = .ok (ri, r')) : Adv r r' 17 := by
  obtain ⟨a, b, c, d, -⟩ := parseRegionInfo_spec h; exact ⟨a, b, c, d⟩

/-- A successful `readAT` advances by 2 and returns signed bytes. -/
theorem readAT_spec {r r' : Reader} {p : ATPixel} (h : readAT r = .ok (p, r')) :
    Adv r r' 2 ∧ p.WF := by
  simp only [readAT, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨x, r1⟩ := p1
  split at h; · cases h
  rename_i p2 h2; obtain ⟨y, r2⟩ := p2
  cases h
  obtain ⟨a1, x1⟩ := adv_u8 h1
  obtain ⟨a2, y1⟩ := adv_u8 h2
  obtain ⟨u1, u2⟩ := toSigned8_range x1
  obtain ⟨v1, v2⟩ := toSigned8_range y1
  exact ⟨Adv.trans a1 a2, u1, u2, v1, v2⟩

/-- A successful `readATs n` returns `n` signed-byte pixels and advances by `2 n`. -/
theorem readATs_spec : ∀ {n : Nat} {r r' : Reader} {ps : List ATPixel},
    readATs n r = .ok (ps, r') → ps.length = n ∧ Adv r r' (2 * n) ∧ ∀ p ∈ ps, p.WF
  | 0, r, r', ps, h => by
    simp only [readATs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ⟨by simp, rfl, rfl, rfl⟩, by simp⟩
  | n + 1, r, r', ps, h => by
    simp only [readATs, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i q hq
        simp only [pure, Except.pure, Except.ok.injEq] at h
        cases h
        obtain ⟨hl, ha, hw⟩ := readATs_spec hq
        obtain ⟨hb, hpw⟩ := readAT_spec hp
        refine ⟨by simp [hl], ?_, ?_⟩
        · have := Adv.trans hb ha
          rw [show 2 * (n + 1) = 2 + 2 * n by omega]; exact this
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hpw
          · exact hw x hx

/-- A Boolean field decoded as `decide (n = 1)` from a bit `n < 2` has `toNat` equal to it. -/
private theorem toNat_decide_eq_one {n : Nat} (h : n < 2) : (decide (n = 1)).toNat = n := by
  by_cases e : n = 1 <;> simp [e] <;> omega

/-- A Boolean field decoded as `decide (n = 1)` from `n = b.toNat` is `b`. -/
private theorem bool_field {b : Bool} {n : Nat} (h : n = b.toNat) : decide (n = 1) = b := by
  subst h; cases b <;> rfl

/-- `Bool.toNat` is a bit. -/
private theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

/-! ## Symbol dictionary (7.4.2) -/

/-- Symbol dictionary flags (T.88 7.4.2.1.1), 16 bits. Selector and template fields keep
their raw codes. -/
structure SymbolDictFlags where
  /-- Bit 0, SDHUFF: Huffman coding. -/
  huff : Bool
  /-- Bit 1, SDREFAGG: refinement/aggregate coding. -/
  refAgg : Bool
  /-- Bits 2–3, SDHUFFDH: 0 Table B.4, 1 Table B.5, 3 user-supplied (2 is undefined). -/
  huffDH : Nat
  /-- Bits 4–5, SDHUFFDW: 0 Table B.2, 1 Table B.3, 3 user-supplied (2 is undefined). -/
  huffDW : Nat
  /-- Bit 6, SDHUFFBMSIZE: user-supplied table for the collective bitmap size. -/
  huffBMSize : Bool
  /-- Bit 7, SDHUFFAGGINST: user-supplied table for the aggregate instance count. -/
  huffAggInst : Bool
  /-- Bit 8: bitmap coding context used. -/
  ctxUsed : Bool
  /-- Bit 9: bitmap coding context retained. -/
  ctxRetained : Bool
  /-- Bits 10–11, SDTEMPLATE. -/
  template : Nat
  /-- Bit 12, SDRTEMPLATE. -/
  rTemplate : Nat
  deriving Repr, DecidableEq, Inhabited

namespace SymbolDictFlags

/-- Well-formed flags: field codes in range, no undefined selector. -/
def WF (fl : SymbolDictFlags) : Prop :=
  fl.huffDH < 4 ∧ fl.huffDH ≠ 2 ∧ fl.huffDW < 4 ∧ fl.huffDW ≠ 2 ∧ fl.template < 4 ∧
    fl.rTemplate < 2

/-- The 16-bit flags field of well-formed flags (reserved bits 0). -/
def encode (fl : SymbolDictFlags) : Nat :=
  fl.huff.toNat + 2 * fl.refAgg.toNat + 4 * fl.huffDH + 16 * fl.huffDW +
    64 * fl.huffBMSize.toNat + 128 * fl.huffAggInst.toNat + 256 * fl.ctxUsed.toNat +
    512 * fl.ctxRetained.toNat + 1024 * fl.template + 4096 * fl.rTemplate

/-- Number of AT pixels (7.4.2.1.2): none with SDHUFF, 4 for SDTEMPLATE 0, else 1. -/
def atCount (fl : SymbolDictFlags) : Nat := if fl.huff then 0 else if fl.template = 0 then 4 else 1

/-- Number of refinement AT pixels (7.4.2.1.3): 2 if SDREFAGG and SDRTEMPLATE = 0. -/
def refAtCount (fl : SymbolDictFlags) : Nat := if fl.refAgg ∧ fl.rTemplate = 0 then 2 else 0

/-- Size in bytes of the symbol dictionary data header with these flags. -/
def headerSize (fl : SymbolDictFlags) : Nat := 10 + 2 * fl.atCount + 2 * fl.refAtCount

end SymbolDictFlags

/-- Decodes the symbol dictionary flags `f` read at absolute `offset`: bits 13–15 must be 0,
SDHUFFDH and SDHUFFDW must not be 2. -/
def decodeSymbolDictFlags (stage : Stage) (offset f : Nat) : Except Error SymbolDictFlags :=
  if f / 8192 ≠ 0 then .error (Error.malformed stage offset f 1)
  else if f / 4 % 4 = 2 ∨ f / 16 % 4 = 2 then .error (Error.malformed stage offset f 2)
  else .ok
    { huff := f % 2 = 1, refAgg := f / 2 % 2 = 1, huffDH := f / 4 % 4, huffDW := f / 16 % 4,
      huffBMSize := f / 64 % 2 = 1, huffAggInst := f / 128 % 2 = 1,
      ctxUsed := f / 256 % 2 = 1, ctxRetained := f / 512 % 2 = 1,
      template := f / 1024 % 4, rTemplate := f / 4096 % 2 }

/-- Well-formed symbol dictionary flags decode from their encoding. -/
theorem decodeSymbolDictFlags_encode {fl : SymbolDictFlags} (h : fl.WF) (s : Stage) (o : Nat) :
    decodeSymbolDictFlags s o fl.encode = .ok fl ∧ fl.encode < 65536 := by
  obtain ⟨huff, refAgg, dh, dw, bm, agg, cu, cr, t, rt⟩ := fl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [SymbolDictFlags.encode] at *
  have := toNat_le_one huff; have := toNat_le_one refAgg; have := toNat_le_one bm
  have := toNat_le_one agg; have := toNat_le_one cu; have := toNat_le_one cr
  refine ⟨?_, by omega⟩
  unfold decodeSymbolDictFlags
  split
  · omega
  split
  · omega
  simp only [Except.ok.injEq, SymbolDictFlags.mk.injEq]
  refine ⟨bool_field (by omega), bool_field (by omega), by omega, by omega, bool_field (by omega),
    bool_field (by omega), bool_field (by omega), bool_field (by omega), by omega, by omega⟩

/-- Decoded symbol dictionary flags are well formed and encode back to the 16-bit field. -/
theorem decodeSymbolDictFlags_ok {s : Stage} {o f : Nat} {fl : SymbolDictFlags}
    (h : decodeSymbolDictFlags s o f = .ok fl) : fl.WF ∧ fl.encode = f := by
  unfold decodeSymbolDictFlags at h
  split at h; · cases h
  split at h; · cases h
  rename_i n1 n2
  simp only [Except.ok.injEq] at h; subst h
  simp only [SymbolDictFlags.WF, SymbolDictFlags.encode]
  rw [toNat_decide_eq_one (by omega), toNat_decide_eq_one (by omega),
    toNat_decide_eq_one (by omega), toNat_decide_eq_one (by omega),
    toNat_decide_eq_one (by omega), toNat_decide_eq_one (by omega)]
  omega

/-- The symbol dictionary segment data header (T.88 7.4.2.1.1–7.4.2.1.5). -/
structure SymbolDictHeader where
  /-- Flags (7.4.2.1.1). -/
  flags : SymbolDictFlags
  /-- AT pixels `SDATX1, SDATY1, …` (7.4.2.1.2): `flags.atCount` of them. -/
  atPixels : List ATPixel
  /-- Refinement AT pixels `SDRATX1, SDRATY1, SDRATX2, SDRATY2` (7.4.2.1.3):
  `flags.refAtCount` of them. -/
  refAtPixels : List ATPixel
  /-- SDNUMEXSYMS, number of exported symbols (7.4.2.1.4); not checked here. -/
  numExSyms : Nat
  /-- SDNUMNEWSYMS, number of new symbols (7.4.2.1.5); not checked here. -/
  numNewSyms : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Parses a symbol dictionary data header (T.88 7.4.2.1); the reader is left at the coded
data (7.4.2.2). -/
def parseSymbolDictHeader (r : Reader) : Except Error (SymbolDictHeader × Reader) := do
  let (f, r1) ← r.u16
  let flags ← decodeSymbolDictFlags r.stage r.pos f
  let (atPixels, r2) ← readATs flags.atCount r1
  let (refAtPixels, r3) ← readATs flags.refAtCount r2
  let (numExSyms, r4) ← r3.u32
  let (numNewSyms, r5) ← r4.u32
  pure ({ flags, atPixels, refAtPixels, numExSyms, numNewSyms }, r5)

/-- A successful `parseSymbolDictHeader` advances by exactly `flags.headerSize` bytes and
returns well-formed flags, the announced number of signed-byte AT pixels and 32-bit
counts. -/
theorem parseSymbolDictHeader_spec {r r' : Reader} {hd : SymbolDictHeader}
    (h : parseSymbolDictHeader r = .ok (hd, r')) :
    Adv r r' hd.flags.headerSize ∧ hd.flags.WF ∧
    hd.atPixels.length = hd.flags.atCount ∧ (∀ p ∈ hd.atPixels, p.WF) ∧
    hd.refAtPixels.length = hd.flags.refAtCount ∧ (∀ p ∈ hd.refAtPixels, p.WF) ∧
    hd.numExSyms < 4294967296 ∧ hd.numNewSyms < 4294967296 := by
  simp only [parseSymbolDictHeader, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨f, r1⟩ := p1
  split at h; · cases h
  rename_i fl hfl
  split at h; · cases h
  rename_i p2 h2; obtain ⟨ats, r2⟩ := p2
  split at h; · cases h
  rename_i p3 h3; obtain ⟨rats, r3⟩ := p3
  split at h; · cases h
  rename_i p4 h4; obtain ⟨ex, r4⟩ := p4
  split at h; · cases h
  rename_i p5 h5; obtain ⟨nw, r5⟩ := p5
  cases h
  obtain ⟨a1, -⟩ := adv_u16 h1
  obtain ⟨wf, -⟩ := decodeSymbolDictFlags_ok hfl
  obtain ⟨l2, a2, w2⟩ := readATs_spec h2
  obtain ⟨l3, a3, w3⟩ := readATs_spec h3
  obtain ⟨a4, b4⟩ := adv_u32 h4
  obtain ⟨a5, b5⟩ := adv_u32 h5
  refine ⟨?_, wf, l2, w2, l3, w3, b4, b5⟩
  have := Adv.trans (Adv.trans (Adv.trans (Adv.trans a1 a2) a3) a4) a5
  simp only [SymbolDictFlags.headerSize]
  rw [show 10 + 2 * fl.atCount + 2 * fl.refAtCount =
    2 + 2 * fl.atCount + 2 * fl.refAtCount + 4 + 4 by omega]
  exact this

/-! ## Text region (7.4.3) -/

/-- Text region segment flags (T.88 7.4.3.1.1), 16 bits, all defined. -/
structure TextFlags where
  /-- Bit 0, SBHUFF. -/
  huff : Bool
  /-- Bit 1, SBREFINE. -/
  refine : Bool
  /-- Bits 2–3, LOGSBSTRIPS (strip size `2 ^ logStrips`). -/
  logStrips : Nat
  /-- Bits 4–5, REFCORNER: 0 BOTTOMLEFT, 1 TOPLEFT, 2 BOTTOMRIGHT, 3 TOPRIGHT. -/
  refCorner : Nat
  /-- Bit 6, TRANSPOSED. -/
  transposed : Bool
  /-- Bits 7–8, SBCOMBOP (OR, AND, XOR, XNOR; never REPLACE). -/
  combOp : CombOp
  /-- Bit 9, SBDEFPIXEL. -/
  defPixel : Bool
  /-- Bits 10–14, SBDSOFFSET, 5-bit two's complement, in `[-16, 15]`. -/
  dsOffset : Int
  /-- Bit 15, SBRTEMPLATE. -/
  rTemplate : Nat
  deriving Repr, DecidableEq, Inhabited

namespace TextFlags

/-- Well-formed text region flags. -/
def WF (fl : TextFlags) : Prop :=
  fl.logStrips < 4 ∧ fl.refCorner < 4 ∧ fl.combOp ≠ .replace ∧ -16 ≤ fl.dsOffset ∧
    fl.dsOffset < 16 ∧ fl.rTemplate < 2

/-- The 16-bit flags field. -/
def encode (fl : TextFlags) : Nat :=
  fl.huff.toNat + 2 * fl.refine.toNat + 4 * fl.logStrips + 16 * fl.refCorner +
    64 * fl.transposed.toNat + 128 * fl.combOp.toNat + 512 * fl.defPixel.toNat +
    1024 * fromSigned5 fl.dsOffset + 32768 * fl.rTemplate

/-- Number of refinement AT pixels (7.4.3.1.3): 2 if SBREFINE and SBRTEMPLATE = 0. -/
def refAtCount (fl : TextFlags) : Nat := if fl.refine ∧ fl.rTemplate = 0 then 2 else 0

/-- Size in bytes of the fixed part of the text region data header with these flags
(region information included). -/
def headerSize (fl : TextFlags) : Nat :=
  17 + 2 + (if fl.huff then 2 else 0) + 2 * fl.refAtCount + 4

end TextFlags

/-- Decodes the text region segment flags (every 16-bit value is valid). -/
def decodeTextFlags (f : Nat) : TextFlags :=
  { huff := f % 2 = 1, refine := f / 2 % 2 = 1, logStrips := f / 4 % 4,
    refCorner := f / 16 % 4, transposed := f / 64 % 2 = 1, combOp := CombOp.ofNat4 (f / 128),
    defPixel := f / 512 % 2 = 1, dsOffset := toSigned5 (f / 1024 % 32),
    rTemplate := f / 32768 % 2 }

/-- `CombOp.ofNat4` gives an operator whose code is the argument modulo 4. -/
theorem CombOp.toNat_ofNat4 (n : Nat) : (CombOp.ofNat4 n).toNat = n % 4 := by
  unfold CombOp.ofNat4
  split <;> simp_all [CombOp.toNat] <;> omega

/-- `CombOp.ofNat4 n` is the operator `c ≠ REPLACE` whose code is `n % 4`. -/
theorem CombOp.ofNat4_eq {n : Nat} {c : CombOp} (hc : c ≠ .replace) (h : n % 4 = c.toNat) :
    CombOp.ofNat4 n = c := by
  unfold CombOp.ofNat4; rw [h]; cases c <;> simp_all [CombOp.toNat]

/-- An operator other than REPLACE has a code below 4. -/
theorem CombOp.toNat_lt_four {c : CombOp} (h : c ≠ .replace) : c.toNat < 4 := by
  cases c <;> simp_all [CombOp.toNat]

/-- Well-formed text region flags decode from their encoding. -/
theorem decodeTextFlags_encode {fl : TextFlags} (h : fl.WF) :
    decodeTextFlags fl.encode = fl ∧ fl.encode < 65536 := by
  obtain ⟨huff, refine, ls, rc, tr, op, dp, ds, rt⟩ := fl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [TextFlags.encode] at *
  have := toNat_le_one huff; have := toNat_le_one refine; have := toNat_le_one tr
  have := toNat_le_one dp
  have hop := CombOp.toNat_lt_four h3
  obtain ⟨e5, l5⟩ := toSigned5_fromSigned5 h4 h5
  refine ⟨?_, by omega⟩
  unfold decodeTextFlags
  simp only [TextFlags.mk.injEq]
  refine ⟨bool_field (by omega), bool_field (by omega), by omega, by omega, bool_field (by omega),
    CombOp.ofNat4_eq h3 (by omega), bool_field (by omega), ?_, by omega⟩
  rw [show (huff.toNat + 2 * refine.toNat + 4 * ls + 16 * rc + 64 * tr.toNat + 128 * op.toNat +
      512 * dp.toNat + 1024 * fromSigned5 ds + 32768 * rt) / 1024 % 32 = fromSigned5 ds by omega]
  exact e5

/-- Decoded text region flags are well formed and encode back to the 16-bit field. -/
theorem decodeTextFlags_ok {f : Nat} (hf : f < 65536) :
    (decodeTextFlags f).WF ∧ (decodeTextFlags f).encode = f := by
  obtain ⟨e5, l5, u5⟩ := fromSigned5_toSigned5 (show f / 1024 % 32 < 32 by omega)
  have hop := CombOp.toNat_ofNat4 (f / 128)
  refine ⟨⟨by simp [decodeTextFlags]; omega, by simp [decodeTextFlags]; omega,
    CombOp.ofNat4_ne_replace _, l5, u5, by simp [decodeTextFlags]; omega⟩, ?_⟩
  simp only [decodeTextFlags, TextFlags.encode]
  rw [toNat_decide_eq_one (by omega), toNat_decide_eq_one (by omega),
    toNat_decide_eq_one (by omega), toNat_decide_eq_one (by omega), hop, e5]
  omega

/-- Text region segment Huffman flags (T.88 7.4.3.1.2), present iff SBHUFF = 1. Raw codes. -/
structure TextHuffFlags where
  /-- Bits 0–1, SBHUFFFS: 0 Table B.6, 1 Table B.7, 3 user-supplied (2 undefined). -/
  fs : Nat
  /-- Bits 2–3, SBHUFFDS: 0–2 Tables B.8–B.10, 3 user-supplied. -/
  ds : Nat
  /-- Bits 4–5, SBHUFFDT: 0–2 Tables B.11–B.13, 3 user-supplied. -/
  dt : Nat
  /-- Bits 6–7, SBHUFFRDW: 0 Table B.14, 1 Table B.15, 3 user-supplied (2 undefined). -/
  rdw : Nat
  /-- Bits 8–9, SBHUFFRDH: as `rdw`. -/
  rdh : Nat
  /-- Bits 10–11, SBHUFFRDX: as `rdw`. -/
  rdx : Nat
  /-- Bits 12–13, SBHUFFRDY: as `rdw`. -/
  rdy : Nat
  /-- Bit 14, SBHUFFRSIZE: 0 Table B.1, 1 user-supplied. -/
  rsize : Nat
  deriving Repr, DecidableEq, Inhabited

namespace TextHuffFlags

/-- Well-formed Huffman flags: codes in range, no undefined selector. -/
def WF (hf : TextHuffFlags) : Prop :=
  hf.fs < 4 ∧ hf.fs ≠ 2 ∧ hf.ds < 4 ∧ hf.dt < 4 ∧ hf.rdw < 4 ∧ hf.rdw ≠ 2 ∧ hf.rdh < 4 ∧
    hf.rdh ≠ 2 ∧ hf.rdx < 4 ∧ hf.rdx ≠ 2 ∧ hf.rdy < 4 ∧ hf.rdy ≠ 2 ∧ hf.rsize < 2

/-- The 16-bit Huffman flags field (bit 15 = 0). -/
def encode (hf : TextHuffFlags) : Nat :=
  hf.fs + 4 * hf.ds + 16 * hf.dt + 64 * hf.rdw + 256 * hf.rdh + 1024 * hf.rdx +
    4096 * hf.rdy + 16384 * hf.rsize

end TextHuffFlags

/-- Decodes the text region Huffman flags `f` read at absolute `offset`: bit 15 must be 0,
SBHUFFFS and SBHUFFRDW/RDH/RDX/RDY must not be 2. -/
def decodeTextHuffFlags (stage : Stage) (offset f : Nat) : Except Error TextHuffFlags :=
  if f / 32768 ≠ 0 then .error (Error.malformed stage offset f 1)
  else if f % 4 = 2 ∨ f / 64 % 4 = 2 ∨ f / 256 % 4 = 2 ∨ f / 1024 % 4 = 2 ∨
      f / 4096 % 4 = 2 then .error (Error.malformed stage offset f 2)
  else .ok
    { fs := f % 4, ds := f / 4 % 4, dt := f / 16 % 4, rdw := f / 64 % 4, rdh := f / 256 % 4,
      rdx := f / 1024 % 4, rdy := f / 4096 % 4, rsize := f / 16384 % 2 }

/-- Well-formed Huffman flags decode from their encoding. -/
theorem decodeTextHuffFlags_encode {hf : TextHuffFlags} (h : hf.WF) (s : Stage) (o : Nat) :
    decodeTextHuffFlags s o hf.encode = .ok hf ∧ hf.encode < 32768 := by
  obtain ⟨fs, ds, dt, rdw, rdh, rdx, rdy, rs⟩ := hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  simp only [TextHuffFlags.encode] at *
  refine ⟨?_, by omega⟩
  unfold decodeTextHuffFlags
  split
  · omega
  split
  · omega
  simp only [Except.ok.injEq, TextHuffFlags.mk.injEq]
  omega

/-- Decoded Huffman flags are well formed and encode back to the 16-bit field. -/
theorem decodeTextHuffFlags_ok {s : Stage} {o f : Nat} {hf : TextHuffFlags}
    (h : decodeTextHuffFlags s o f = .ok hf) :
    hf.WF ∧ hf.encode = f := by
  unfold decodeTextHuffFlags at h
  split at h; · cases h
  split at h; · cases h
  simp only [Except.ok.injEq] at h; subst h
  simp only [TextHuffFlags.WF, TextHuffFlags.encode]
  omega

/-- The fixed part of a text region segment data header (T.88 7.4.3.1.1–7.4.3.1.4). The
symbol ID Huffman table (7.4.3.1.5, SBHUFF = 1) is not part of it (see the module doc). -/
structure TextRegionHeader where
  /-- Region segment information field (7.4.1). -/
  region : RegionInfo
  /-- Text region segment flags (7.4.3.1.1). -/
  flags : TextFlags
  /-- Huffman flags (7.4.3.1.2): `some` iff SBHUFF = 1. -/
  huffFlags : Option TextHuffFlags
  /-- Refinement AT pixels (7.4.3.1.3): `flags.refAtCount` of them. -/
  refAtPixels : List ATPixel
  /-- SBNUMINSTANCES, number of symbol instances (7.4.3.1.4); not checked here. -/
  numInstances : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Reads the Huffman flags if SBHUFF = 1, otherwise nothing. -/
def readTextHuff (fl : TextFlags) (r : Reader) : Except Error (Option TextHuffFlags × Reader) :=
  if fl.huff then do
    let (f, r1) ← r.u16
    let hf ← decodeTextHuffFlags r.stage r.pos f
    pure (some hf, r1)
  else .ok (none, r)

/-- A successful `readTextHuff` reads 2 bytes and returns well-formed Huffman flags when
SBHUFF = 1, and reads nothing and returns `none` otherwise. -/
theorem readTextHuff_spec {fl : TextFlags} {r r' : Reader} {o : Option TextHuffFlags}
    (h : readTextHuff fl r = .ok (o, r')) :
    Adv r r' (if fl.huff then 2 else 0) ∧ (o.isSome = fl.huff) ∧ ∀ hf, o = some hf → hf.WF := by
  unfold readTextHuff at h
  cases hh : fl.huff
  · simp only [hh, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨by simp, rfl, rfl, rfl⟩, rfl, by simp⟩
  · simp only [hh, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h ⊢
    split at h; · cases h
    rename_i p1 h1; obtain ⟨f, r1⟩ := p1
    split at h; · cases h
    rename_i hf hhf
    cases h
    obtain ⟨a1, f1⟩ := adv_u16 h1
    obtain ⟨wf, -⟩ := decodeTextHuffFlags_ok hhf
    refine ⟨a1, rfl, ?_⟩
    intro x hx; cases hx; exact wf

/-- Parses the fixed part of a text region data header (T.88 7.4.3.1.1–7.4.3.1.4). The
reader is left at the symbol ID Huffman table (SBHUFF = 1) or at the arithmetic-coded data
(SBHUFF = 0). A region information field with COLEXTFLAG = 1 is `unsupported`
(`parseRegionInfo`). -/
def parseTextRegionHeader (r : Reader) : Except Error (TextRegionHeader × Reader) := do
  let (region, r1) ← parseRegionInfo r
  let (f, r2) ← r1.u16
  let flags := decodeTextFlags f
  let (huffFlags, r3) ← readTextHuff flags r2
  let (refAtPixels, r4) ← readATs flags.refAtCount r3
  let (numInstances, r5) ← r4.u32
  pure ({ region, flags, huffFlags, refAtPixels, numInstances }, r5)

/-- A successful `parseTextRegionHeader` advances by exactly `flags.headerSize` bytes and
returns well-formed flags, Huffman flags exactly when SBHUFF = 1, the announced number of
signed-byte refinement AT pixels and a 32-bit instance count. -/
theorem parseTextRegionHeader_spec {r r' : Reader} {hd : TextRegionHeader}
    (h : parseTextRegionHeader r = .ok (hd, r')) :
    Adv r r' hd.flags.headerSize ∧ hd.flags.WF ∧ hd.huffFlags.isSome = hd.flags.huff ∧
    (∀ hf, hd.huffFlags = some hf → hf.WF) ∧
    hd.refAtPixels.length = hd.flags.refAtCount ∧ (∀ p ∈ hd.refAtPixels, p.WF) ∧
    hd.numInstances < 4294967296 := by
  simp only [parseTextRegionHeader, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨ri, r1⟩ := p1
  split at h; · cases h
  rename_i p2 h2; obtain ⟨f, r2⟩ := p2
  split at h; · cases h
  rename_i p3 h3; obtain ⟨hfo, r3⟩ := p3
  split at h; · cases h
  rename_i p4 h4; obtain ⟨rats, r4⟩ := p4
  split at h; · cases h
  rename_i p5 h5; obtain ⟨n, r5⟩ := p5
  cases h
  have a1 := adv_regionInfo h1
  obtain ⟨a2, f2⟩ := adv_u16 h2
  obtain ⟨a3, s3, w3⟩ := readTextHuff_spec h3
  obtain ⟨l4, a4, w4⟩ := readATs_spec h4
  obtain ⟨a5, b5⟩ := adv_u32 h5
  refine ⟨?_, (decodeTextFlags_ok f2).1, s3, w3, l4, w4, b5⟩
  have := Adv.trans (Adv.trans (Adv.trans (Adv.trans a1 a2) a3) a4) a5
  exact this

/-! ## Pattern dictionary (7.4.4) -/

/-- The pattern dictionary segment data header (T.88 7.4.4.1), 7 bytes. -/
structure PatternDictHeader where
  /-- Flags bit 0, HDMMR. -/
  mmr : Bool
  /-- Flags bits 1–2, HDTEMPLATE. -/
  template : Nat
  /-- HDPW, width of the patterns (7.4.4.1.2), 1–255. -/
  width : Nat
  /-- HDPH, height of the patterns (7.4.4.1.3), 1–255. -/
  height : Nat
  /-- GRAYMAX, largest grey-scale value (7.4.4.1.4); not checked here. -/
  grayMax : Nat
  deriving Repr, DecidableEq, Inhabited

namespace PatternDictHeader

/-- The flags byte of a pattern dictionary header (bits 3–7 = 0). -/
def encodeFlags (hd : PatternDictHeader) : Nat := hd.mmr.toNat + 2 * hd.template

/-- Well-formed pattern dictionary header. -/
def WF (hd : PatternDictHeader) : Prop :=
  hd.template < 4 ∧ 0 < hd.width ∧ hd.width < 256 ∧ 0 < hd.height ∧ hd.height < 256 ∧
    hd.grayMax < 4294967296

end PatternDictHeader

/-- Decodes the pattern dictionary flags byte (bits 3–7 must be 0) into `(HDMMR, HDTEMPLATE)`. -/
def decodePatternFlags (stage : Stage) (offset f : Nat) : Except Error (Bool × Nat) :=
  if f / 8 ≠ 0 then .error (Error.malformed stage offset f 1)
  else .ok (f % 2 = 1, f / 2 % 4)

/-- Fails with `malformed` (`a` = 0, `b` = 6) on a zero pattern size read at `offset`. -/
def checkPatternSide (stage : Stage) (offset v : Nat) : Except Error Unit :=
  if v = 0 then .error (Error.malformed stage offset 0 6) else .ok ()

/-- The flags byte of a pattern dictionary decodes back. -/
theorem decodePatternFlags_encode (mmr : Bool) (t : Nat) (ht : t < 4) (s : Stage) (o : Nat) :
    decodePatternFlags s o (mmr.toNat + 2 * t) = .ok (mmr, t) ∧ mmr.toNat + 2 * t < 8 := by
  have := toNat_le_one mmr
  refine ⟨?_, by omega⟩
  unfold decodePatternFlags
  split
  · omega
  simp only [Except.ok.injEq, Prod.mk.injEq]
  exact ⟨bool_field (by omega), by omega⟩

/-- Parses a pattern dictionary data header (T.88 7.4.4.1); the reader is left at the coded
collective bitmap (7.4.4.2). -/
def parsePatternDictHeader (r : Reader) : Except Error (PatternDictHeader × Reader) := do
  let (f, r1) ← r.u8
  let (mmr, template) ← decodePatternFlags r.stage r.pos f
  let (width, r2) ← r1.u8
  checkPatternSide r1.stage r1.pos width
  let (height, r3) ← r2.u8
  checkPatternSide r2.stage r2.pos height
  let (grayMax, r4) ← r3.u32
  pure ({ mmr, template, width, height, grayMax }, r4)

/-- A successful `parsePatternDictHeader` advances by exactly 7 bytes and returns a
well-formed header. -/
theorem parsePatternDictHeader_spec {r r' : Reader} {hd : PatternDictHeader}
    (h : parsePatternDictHeader r = .ok (hd, r')) : Adv r r' 7 ∧ hd.WF := by
  simp only [parsePatternDictHeader, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨f, r1⟩ := p1
  split at h; · cases h
  rename_i p hp; obtain ⟨mmr, t⟩ := p
  split at h; · cases h
  rename_i p2 h2; obtain ⟨w, r2⟩ := p2
  split at h; · cases h
  rename_i u hw
  split at h; · cases h
  rename_i p3 h3; obtain ⟨hh, r3⟩ := p3
  split at h; · cases h
  rename_i u' hh'
  split at h; · cases h
  rename_i p4 h4; obtain ⟨g, r4⟩ := p4
  cases h
  obtain ⟨a1, -⟩ := adv_u8 h1
  obtain ⟨a2, b2⟩ := adv_u8 h2
  obtain ⟨a3, b3⟩ := adv_u8 h3
  obtain ⟨a4, b4⟩ := adv_u32 h4
  unfold decodePatternFlags at hp
  split at hp; · cases hp
  simp only [Except.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  unfold checkPatternSide at hw hh'
  split at hw; · cases hw
  split at hh'; · cases hh'
  refine ⟨Adv.trans (Adv.trans (Adv.trans a1 a2) a3) a4, ?_, ?_, b2, ?_, b3, b4⟩ <;> dsimp only <;> omega

/-! ## Halftone region (7.4.5) -/

/-- Halftone region segment flags (T.88 7.4.5.1.1), 8 bits, all defined. -/
structure HalftoneFlags where
  /-- Bit 0, HMMR. -/
  mmr : Bool
  /-- Bits 1–2, HTEMPLATE. -/
  template : Nat
  /-- Bit 3, HENABLESKIP. -/
  enableSkip : Bool
  /-- Bits 4–6, HCOMBOP (5–7 undefined). -/
  combOp : CombOp
  /-- Bit 7, HDEFPIXEL. -/
  defPixel : Bool
  deriving Repr, DecidableEq, Inhabited

namespace HalftoneFlags

/-- Well-formed halftone flags. -/
def WF (fl : HalftoneFlags) : Prop := fl.template < 4

/-- The flags byte. -/
def encode (fl : HalftoneFlags) : Nat :=
  fl.mmr.toNat + 2 * fl.template + 8 * fl.enableSkip.toNat + 16 * fl.combOp.toNat +
    128 * fl.defPixel.toNat

end HalftoneFlags

/-- Decodes the halftone region flags byte `f < 256` read at absolute `offset`: HCOMBOP must be
a defined operator. -/
def decodeHalftoneFlags (stage : Stage) (offset f : Nat) : Except Error HalftoneFlags :=
  match CombOp.ofNat? (f / 16 % 8) with
  | none => .error (Error.malformed stage offset f 2)
  | some combOp => .ok
    { mmr := f % 2 = 1, template := f / 2 % 4, enableSkip := f / 8 % 2 = 1, combOp,
      defPixel := f / 128 % 2 = 1 }

/-- Well-formed halftone flags decode from their encoding. -/
theorem decodeHalftoneFlags_encode {fl : HalftoneFlags} (h : fl.WF) (s : Stage) (o : Nat) :
    decodeHalftoneFlags s o fl.encode = .ok fl ∧ fl.encode < 256 := by
  obtain ⟨mmr, t, sk, op, dp⟩ := fl
  simp only [HalftoneFlags.WF, HalftoneFlags.encode] at *
  have := toNat_le_one mmr; have := toNat_le_one sk; have := toNat_le_one dp
  have := CombOp.toNat_lt op
  refine ⟨?_, by omega⟩
  unfold decodeHalftoneFlags
  rw [show (mmr.toNat + 2 * t + 8 * sk.toNat + 16 * op.toNat + 128 * dp.toNat) / 16 % 8 =
    op.toNat by omega, CombOp.ofNat?_toNat]
  simp only [Except.ok.injEq, HalftoneFlags.mk.injEq]
  refine ⟨?_, by omega, ?_, trivial, ?_⟩
  · exact bool_field (by omega)
  · exact bool_field (by omega)
  · exact bool_field (by omega)

/-- Decoded halftone flags are well formed and encode back to the flags byte. -/
theorem decodeHalftoneFlags_ok {s : Stage} {o f : Nat} {fl : HalftoneFlags}
    (hf : f < 256) (h : decodeHalftoneFlags s o f = .ok fl) : fl.WF ∧ fl.encode = f := by
  unfold decodeHalftoneFlags at h
  split at h
  · cases h
  rename_i op hop
  simp only [Except.ok.injEq] at h; subst h
  have := CombOp.toNat_of_ofNat? hop
  simp only [HalftoneFlags.WF, HalftoneFlags.encode]
  rw [toNat_decide_eq_one (by omega), toNat_decide_eq_one (by omega),
    toNat_decide_eq_one (by omega), this]
  omega

/-- The halftone region segment data header (T.88 7.4.5.1), 38 bytes. -/
structure HalftoneHeader where
  /-- Region segment information field (7.4.1). -/
  region : RegionInfo
  /-- Halftone region segment flags (7.4.5.1.1). -/
  flags : HalftoneFlags
  /-- HGW, width of the grey-scale image (7.4.5.1.2.1); not checked here. -/
  gridWidth : Nat
  /-- HGH, height of the grey-scale image (7.4.5.1.2.2); not checked here. -/
  gridHeight : Nat
  /-- HGX, horizontal offset of the grid (7.4.5.1.2.3), signed 32-bit, 8.8 fixed point. -/
  gridX : Int
  /-- HGY, vertical offset of the grid (7.4.5.1.2.4), signed 32-bit, 8.8 fixed point. -/
  gridY : Int
  /-- HRX, horizontal coordinate of the grid vector (7.4.5.1.3.1), unsigned 16-bit, 8.8. -/
  vecX : Nat
  /-- HRY, vertical coordinate of the grid vector (7.4.5.1.3.2), unsigned 16-bit, 8.8. -/
  vecY : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Parses a halftone region data header (T.88 7.4.5.1); the reader is left at the coded
grey-scale image (7.4.5.2). -/
def parseHalftoneHeader (r : Reader) : Except Error (HalftoneHeader × Reader) := do
  let (region, r1) ← parseRegionInfo r
  let (f, r2) ← r1.u8
  let flags ← decodeHalftoneFlags r1.stage r1.pos f
  let (gridWidth, r3) ← r2.u32
  let (gridHeight, r4) ← r3.u32
  let (gridX, r5) ← r4.i32
  let (gridY, r6) ← r5.i32
  let (vecX, r7) ← r6.u16
  let (vecY, r8) ← r7.u16
  pure ({ region, flags, gridWidth, gridHeight, gridX, gridY, vecX, vecY }, r8)

/-- A successful `parseHalftoneHeader` advances by exactly 38 bytes and returns
well-formed flags and fields within their widths. -/
theorem parseHalftoneHeader_spec {r r' : Reader} {hd : HalftoneHeader}
    (h : parseHalftoneHeader r = .ok (hd, r')) :
    Adv r r' 38 ∧ hd.flags.WF ∧ hd.gridWidth < 4294967296 ∧ hd.gridHeight < 4294967296 ∧
    -2147483648 ≤ hd.gridX ∧ hd.gridX < 2147483648 ∧ -2147483648 ≤ hd.gridY ∧
    hd.gridY < 2147483648 ∧ hd.vecX < 65536 ∧ hd.vecY < 65536 := by
  simp only [parseHalftoneHeader, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨ri, r1⟩ := p1
  split at h; · cases h
  rename_i p2 h2; obtain ⟨f, r2⟩ := p2
  split at h; · cases h
  rename_i fl hfl
  split at h; · cases h
  rename_i p3 h3; obtain ⟨gw, r3⟩ := p3
  split at h; · cases h
  rename_i p4 h4; obtain ⟨gh, r4⟩ := p4
  split at h; · cases h
  rename_i p5 h5; obtain ⟨gx, r5⟩ := p5
  split at h; · cases h
  rename_i p6 h6; obtain ⟨gy, r6⟩ := p6
  split at h; · cases h
  rename_i p7 h7; obtain ⟨vx, r7⟩ := p7
  split at h; · cases h
  rename_i p8 h8; obtain ⟨vy, r8⟩ := p8
  cases h
  have a1 := adv_regionInfo h1
  obtain ⟨a2, b2⟩ := adv_u8 h2
  obtain ⟨wf, -⟩ := decodeHalftoneFlags_ok b2 hfl
  obtain ⟨a3, b3⟩ := adv_u32 h3
  obtain ⟨a4, b4⟩ := adv_u32 h4
  obtain ⟨a5, c5, d5⟩ := adv_i32 h5
  obtain ⟨a6, c6, d6⟩ := adv_i32 h6
  obtain ⟨a7, b7⟩ := adv_u16 h7
  obtain ⟨a8, b8⟩ := adv_u16 h8
  refine ⟨?_, wf, b3, b4, c5, d5, c6, d6, b7, b8⟩
  exact Adv.trans (Adv.trans (Adv.trans (Adv.trans (Adv.trans (Adv.trans (Adv.trans
    a1 a2) a3) a4) a5) a6) a7) a8

/-! ## Generic region (7.4.6) -/

/-- Generic region segment flags (T.88 7.4.6.2). -/
structure GenericFlags where
  /-- Bit 0, MMR. -/
  mmr : Bool
  /-- Bits 1–2, GBTEMPLATE. -/
  template : Nat
  /-- Bit 3, TPGDON. -/
  tpgdon : Bool
  /-- Bit 4, EXTTEMPLATE (Amd 2): the 12-AT-pixel template; only with MMR = 0, GBTEMPLATE = 0. -/
  ext : Bool
  deriving Repr, DecidableEq, Inhabited

namespace GenericFlags

/-- Well-formed generic region flags: EXTTEMPLATE only with MMR = 0 and GBTEMPLATE = 0. -/
def WF (fl : GenericFlags) : Prop := fl.template < 4 ∧ (fl.ext → fl.mmr = false ∧ fl.template = 0)

/-- The flags byte (bits 5–7 = 0). -/
def encode (fl : GenericFlags) : Nat :=
  fl.mmr.toNat + 2 * fl.template + 8 * fl.tpgdon.toNat + 16 * fl.ext.toNat

/-- Number of AT pixels (7.4.6.3): none with MMR, 12 extended, 4 for GBTEMPLATE 0, else 1. -/
def atCount (fl : GenericFlags) : Nat :=
  if fl.mmr then 0 else if fl.template = 0 then (if fl.ext then 12 else 4) else 1

/-- Size in bytes of the generic region data header (region information included). -/
def headerSize (fl : GenericFlags) : Nat := 18 + 2 * fl.atCount

end GenericFlags

/-- Decodes the generic region flags byte `f` read at absolute `offset`: bits 5–7 must be 0,
EXTTEMPLATE only with MMR = 0 and GBTEMPLATE = 0. -/
def decodeGenericFlags (stage : Stage) (offset f : Nat) : Except Error GenericFlags :=
  if f / 32 ≠ 0 then .error (Error.malformed stage offset f 1)
  else if f / 16 % 2 = 1 ∧ (f % 2 = 1 ∨ f / 2 % 4 ≠ 0) then
    .error (Error.malformed stage offset f 5)
  else .ok { mmr := f % 2 = 1, template := f / 2 % 4, tpgdon := f / 8 % 2 = 1,
             ext := f / 16 % 2 = 1 }

/-- Well-formed generic region flags decode from their encoding. -/
theorem decodeGenericFlags_encode {fl : GenericFlags} (h : fl.WF) (s : Stage) (o : Nat) :
    decodeGenericFlags s o fl.encode = .ok fl ∧ fl.encode < 32 := by
  obtain ⟨mmr, t, tp, ext⟩ := fl
  obtain ⟨h1, h2⟩ := h
  simp only [GenericFlags.encode] at *
  have := toNat_le_one mmr; have := toNat_le_one tp; have := toNat_le_one ext
  refine ⟨?_, by omega⟩
  unfold decodeGenericFlags
  split
  · omega
  split
  · rename_i _ hc
    cases ext
    · simp at hc; omega
    · obtain ⟨hm, ht⟩ := h2 rfl; subst hm; subst ht
      simp only [Bool.toNat_false, Bool.toNat_true] at hc; omega
  simp only [Except.ok.injEq, GenericFlags.mk.injEq]
  refine ⟨?_, by omega, ?_, ?_⟩
  · exact bool_field (by omega)
  · exact bool_field (by omega)
  · exact bool_field (by omega)

/-- Decoded generic region flags are well formed and encode back to the flags byte. -/
theorem decodeGenericFlags_ok {s : Stage} {o f : Nat} {fl : GenericFlags}
    (h : decodeGenericFlags s o f = .ok fl) : fl.WF ∧ fl.encode = f := by
  unfold decodeGenericFlags at h
  split at h; · cases h
  split at h; · cases h
  rename_i n1 n2
  simp only [Except.ok.injEq] at h; subst h
  simp only [GenericFlags.WF]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro he
    simp only [decide_eq_true_eq] at he
    refine ⟨?_, by omega⟩
    simp only [decide_eq_false_iff_not]; omega
  · simp only [GenericFlags.encode]
    rw [toNat_decide_eq_one (by omega), toNat_decide_eq_one (by omega),
      toNat_decide_eq_one (by omega)]
    omega

/-- The generic region segment data header (T.88 7.4.6.1–7.4.6.3). -/
structure GenericRegionHeader where
  /-- Region segment information field (7.4.1). -/
  region : RegionInfo
  /-- Generic region segment flags (7.4.6.2). -/
  flags : GenericFlags
  /-- AT pixels `GBATX1, GBATY1, …` (7.4.6.3): `flags.atCount` of them (0, 1, 4 or 12). -/
  atPixels : List ATPixel
  deriving Repr, DecidableEq, Inhabited

/-- Parses a generic region data header (T.88 7.4.6.1–7.4.6.3); the reader is left at the
coded data (and, for an unknown-length region, the trailing row count, 7.2.7). -/
def parseGenericRegionHeader (r : Reader) : Except Error (GenericRegionHeader × Reader) := do
  let (region, r1) ← parseRegionInfo r
  let (f, r2) ← r1.u8
  let flags ← decodeGenericFlags r1.stage r1.pos f
  let (atPixels, r3) ← readATs flags.atCount r2
  pure ({ region, flags, atPixels }, r3)

/-- A successful `parseGenericRegionHeader` advances by exactly `flags.headerSize` bytes and
returns well-formed flags and the announced number of signed-byte AT pixels. -/
theorem parseGenericRegionHeader_spec {r r' : Reader} {hd : GenericRegionHeader}
    (h : parseGenericRegionHeader r = .ok (hd, r')) :
    Adv r r' hd.flags.headerSize ∧ hd.flags.WF ∧ hd.atPixels.length = hd.flags.atCount ∧
    (∀ p ∈ hd.atPixels, p.WF) := by
  simp only [parseGenericRegionHeader, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨ri, r1⟩ := p1
  split at h; · cases h
  rename_i p2 h2; obtain ⟨f, r2⟩ := p2
  split at h; · cases h
  rename_i fl hfl
  split at h; · cases h
  rename_i p3 h3; obtain ⟨ats, r3⟩ := p3
  cases h
  have a1 := adv_regionInfo h1
  obtain ⟨a2, -⟩ := adv_u8 h2
  obtain ⟨wf, -⟩ := decodeGenericFlags_ok hfl
  obtain ⟨l3, a3, w3⟩ := readATs_spec h3
  exact ⟨Adv.trans (Adv.trans a1 a2) a3, wf, l3, w3⟩

/-! ## Generic refinement region (7.4.7) -/

/-- Generic refinement region segment flags (T.88 7.4.7.2). -/
structure RefineFlags where
  /-- Bit 0, GRTEMPLATE. -/
  template : Nat
  /-- Bit 1, TPGRON. -/
  tpgron : Bool
  deriving Repr, DecidableEq, Inhabited

namespace RefineFlags

/-- Well-formed refinement flags. -/
def WF (fl : RefineFlags) : Prop := fl.template < 2

/-- The flags byte (bits 2–7 = 0). -/
def encode (fl : RefineFlags) : Nat := fl.template + 2 * fl.tpgron.toNat

/-- Number of AT pixels (7.4.7.3): 2 for GRTEMPLATE 0, else none. -/
def atCount (fl : RefineFlags) : Nat := if fl.template = 0 then 2 else 0

/-- Size in bytes of the refinement region data header (region information included). -/
def headerSize (fl : RefineFlags) : Nat := 18 + 2 * fl.atCount

end RefineFlags

/-- Decodes the refinement region flags byte `f` read at absolute `offset`: bits 2–7 must
be 0. -/
def decodeRefineFlags (stage : Stage) (offset f : Nat) : Except Error RefineFlags :=
  if f / 4 ≠ 0 then .error (Error.malformed stage offset f 1)
  else .ok { template := f % 2, tpgron := f / 2 % 2 = 1 }

/-- Well-formed refinement flags decode from their encoding. -/
theorem decodeRefineFlags_encode {fl : RefineFlags} (h : fl.WF) (s : Stage) (o : Nat) :
    decodeRefineFlags s o fl.encode = .ok fl ∧ fl.encode < 4 := by
  obtain ⟨t, tp⟩ := fl
  simp only [RefineFlags.WF, RefineFlags.encode] at *
  have := toNat_le_one tp
  refine ⟨?_, by omega⟩
  unfold decodeRefineFlags
  split
  · omega
  simp only [Except.ok.injEq, RefineFlags.mk.injEq]
  exact ⟨by omega, bool_field (by omega)⟩

/-- Decoded refinement flags are well formed and encode back to the flags byte. -/
theorem decodeRefineFlags_ok {s : Stage} {o f : Nat} {fl : RefineFlags}
    (h : decodeRefineFlags s o f = .ok fl) : fl.WF ∧ fl.encode = f := by
  unfold decodeRefineFlags at h
  split at h; · cases h
  simp only [Except.ok.injEq] at h; subst h
  simp only [RefineFlags.WF, RefineFlags.encode]
  rw [toNat_decide_eq_one (by omega)]
  omega

/-- The generic refinement region segment data header (T.88 7.4.7.1–7.4.7.3). -/
structure RefineRegionHeader where
  /-- Region segment information field (7.4.1). -/
  region : RegionInfo
  /-- Generic refinement region segment flags (7.4.7.2). -/
  flags : RefineFlags
  /-- AT pixels `GRATX1, GRATY1, GRATX2, GRATY2` (7.4.7.3): `flags.atCount` of them. -/
  atPixels : List ATPixel
  deriving Repr, DecidableEq, Inhabited

/-- Parses a generic refinement region data header (T.88 7.4.7.1–7.4.7.3); the reader is left
at the coded data. -/
def parseRefineRegionHeader (r : Reader) : Except Error (RefineRegionHeader × Reader) := do
  let (region, r1) ← parseRegionInfo r
  let (f, r2) ← r1.u8
  let flags ← decodeRefineFlags r1.stage r1.pos f
  let (atPixels, r3) ← readATs flags.atCount r2
  pure ({ region, flags, atPixels }, r3)

/-- A successful `parseRefineRegionHeader` advances by exactly `flags.headerSize` bytes and
returns well-formed flags and the announced number of signed-byte AT pixels. -/
theorem parseRefineRegionHeader_spec {r r' : Reader} {hd : RefineRegionHeader}
    (h : parseRefineRegionHeader r = .ok (hd, r')) :
    Adv r r' hd.flags.headerSize ∧ hd.flags.WF ∧ hd.atPixels.length = hd.flags.atCount ∧
    (∀ p ∈ hd.atPixels, p.WF) := by
  simp only [parseRefineRegionHeader, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨ri, r1⟩ := p1
  split at h; · cases h
  rename_i p2 h2; obtain ⟨f, r2⟩ := p2
  split at h; · cases h
  rename_i fl hfl
  split at h; · cases h
  rename_i p3 h3; obtain ⟨ats, r3⟩ := p3
  cases h
  have a1 := adv_regionInfo h1
  obtain ⟨a2, -⟩ := adv_u8 h2
  obtain ⟨wf, -⟩ := decodeRefineFlags_ok hfl
  obtain ⟨l3, a3, w3⟩ := readATs_spec h3
  exact ⟨Adv.trans (Adv.trans a1 a2) a3, wf, l3, w3⟩

/-! ## Code table (7.4.13, Annex B.2) -/

/-- The code table header (T.88 B.2.1–B.2.3), 9 bytes; the table lines follow (task 4.6). -/
structure CodeTableHeader where
  /-- Flags bit 0, HTOOB: the table has an out-of-band value. -/
  oob : Bool
  /-- HTPS = flags bits 1–3 + 1: bits of a prefix length, 1–8. -/
  prefixSize : Nat
  /-- HTRS = flags bits 4–6 + 1: bits of a range length, 1–8. -/
  rangeSize : Nat
  /-- HTLOW, signed 32-bit (B.2.2). -/
  low : Int
  /-- HTHIGH, signed 32-bit (B.2.3). -/
  high : Int
  deriving Repr, DecidableEq, Inhabited

namespace CodeTableHeader

/-- The flags byte (bit 7 = 0). -/
def encodeFlags (hd : CodeTableHeader) : Nat :=
  hd.oob.toNat + 2 * (hd.prefixSize - 1) + 16 * (hd.rangeSize - 1)

/-- Well-formed code table header. -/
def WF (hd : CodeTableHeader) : Prop :=
  1 ≤ hd.prefixSize ∧ hd.prefixSize ≤ 8 ∧ 1 ≤ hd.rangeSize ∧ hd.rangeSize ≤ 8 ∧
    -2147483648 ≤ hd.low ∧ hd.low < 2147483648 ∧ -2147483648 ≤ hd.high ∧ hd.high < 2147483648

end CodeTableHeader

/-- Decodes the code table flags byte `f` read at absolute `offset` (bit 7 must be 0) into
`(HTOOB, HTPS, HTRS)`. -/
def decodeCodeTableFlags (stage : Stage) (offset f : Nat) : Except Error (Bool × Nat × Nat) :=
  if f / 128 ≠ 0 then .error (Error.malformed stage offset f 1)
  else .ok (f % 2 = 1, f / 2 % 8 + 1, f / 16 % 8 + 1)

/-- The flags byte of a code table header decodes back. -/
theorem decodeCodeTableFlags_encode (oob : Bool) (ps rs : Nat) (h1 : 1 ≤ ps) (h2 : ps ≤ 8)
    (h3 : 1 ≤ rs) (h4 : rs ≤ 8) (s : Stage) (o : Nat) :
    decodeCodeTableFlags s o (oob.toNat + 2 * (ps - 1) + 16 * (rs - 1)) = .ok (oob, ps, rs) ∧
      oob.toNat + 2 * (ps - 1) + 16 * (rs - 1) < 128 := by
  have := toNat_le_one oob
  refine ⟨?_, by omega⟩
  unfold decodeCodeTableFlags
  split
  · omega
  simp only [Except.ok.injEq, Prod.mk.injEq]
  exact ⟨bool_field (by omega), by omega, by omega⟩

/-- Parses a code table header (T.88 B.2.1–B.2.3); the reader is left at the table lines. -/
def parseCodeTableHeader (r : Reader) : Except Error (CodeTableHeader × Reader) := do
  let (f, r1) ← r.u8
  let (oob, prefixSize, rangeSize) ← decodeCodeTableFlags r.stage r.pos f
  let (low, r2) ← r1.i32
  let (high, r3) ← r2.i32
  pure ({ oob, prefixSize, rangeSize, low, high }, r3)

/-- A successful `parseCodeTableHeader` advances by exactly 9 bytes and returns a
well-formed header. -/
theorem parseCodeTableHeader_spec {r r' : Reader} {hd : CodeTableHeader}
    (h : parseCodeTableHeader r = .ok (hd, r')) : Adv r r' 9 ∧ hd.WF := by
  simp only [parseCodeTableHeader, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i p1 h1; obtain ⟨f, r1⟩ := p1
  split at h; · cases h
  rename_i p hp; obtain ⟨oob, ps, rs⟩ := p
  split at h; · cases h
  rename_i p2 h2; obtain ⟨lo, r2⟩ := p2
  split at h; · cases h
  rename_i p3 h3; obtain ⟨hi, r3⟩ := p3
  cases h
  obtain ⟨a1, -⟩ := adv_u8 h1
  obtain ⟨a2, c2, d2⟩ := adv_i32 h2
  obtain ⟨a3, c3, d3⟩ := adv_i32 h3
  unfold decodeCodeTableFlags at hp
  split at hp; · cases hp
  simp only [Except.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl, rfl⟩ := hp
  refine ⟨Adv.trans (Adv.trans a1 a2) a3, ?_, ?_, ?_, ?_, c2, d2, c3, d3⟩ <;> dsimp only <;> omega

/-! ## Colour palette (Amd 3) -/

/-- The colour palette segment (type 54, Amd 3, T.88 6.8) is not supported: always
`unsupported` at the start of its data, `a` = 54. -/
def parseColourPalette (r : Reader) : Except Error (Unit × Reader) :=
  .error (Error.unsupported r.stage r.pos 54)

/-- `parseColourPalette` never succeeds. -/
theorem parseColourPalette_error (r : Reader) :
    parseColourPalette r = .error (Error.unsupported r.stage r.pos 54) := rfl

end JBIG2
