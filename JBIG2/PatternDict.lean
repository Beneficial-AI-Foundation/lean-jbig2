import JBIG2.Generic
import JBIG2.Mmr
import JBIG2.Combine
import JBIG2Spec.PatternDict

/-!
# The fast pattern dictionary decoder (T.88 6.7)

Plan.md §4 (C10), §5.2 "Halftones", §6 (performance). T.88 (08/2018 numbering,
`docs/standard.md`): 6.7.2 (parameters, Table 24), 6.7.5 (the collective bitmap and the cut
into patterns, Table 27), 7.4.4 (the segment data, `JBIG2.PatternDictHeader`).
**Secondary-source caveat:** no T.88 text has been read in this project; the procedure is the
specification's (`JBIG2.Spec.PatternDict`, `JBIG2Spec/PatternDict.lean`, read first: its
module doc records the sources and the HDPW > 128 decision followed here).

## Shape: the specification, step for step (for C10, task 6.4)

| `JBIG2.Spec.PatternDict` | here |
|---|---|
| `Params`, `Params.ofHeader`, `count`, `collectiveWidth`, `atPixels` | **reused** |
| `genericParams` (spec `Generic.Params`) | `genericParams` (fast `Generic.Params`; `genericParams_toSpec` by `rfl`) |
| `collective` (`Spec.Mmr.decode` / `Spec.Generic.decodeFresh`) | `collective` (`JBIG2.Mmr.decode` / `JBIG2.Generic.decode` on `Dec.ofReader r (freshContexts …)`) |
| `cut p coll g` (`Bitmap.ofFn`) | `cut p coll g` (`Bitmap.combine` with REPLACE of `coll` at `(−HDPW · g, 0)` into a fresh `HDPW × HDPH` bitmap: byte-level copies) |
| `decode p data` (`(List.range count).map (cut …)`) | `decode L p r` (`cutAll`, an `Array` built by a count-down loop) |

`Except Error` fails exactly where the specification returns `none`: an MMR error (passed
through, stage `.mmr`) or an invalid HDTEMPLATE (`Generic.decode` = `none` exactly when
`Spec.Generic.validate` fails, `JBIG2.Generic.validate_toSpec`; here `malformed`, stage
`.patternDict`, `a` = HDTEMPLATE, `b` = 1). The only other failures are the limits of
`decodeRegion` (and the size check inside `Mmr.decode`, which `decodeRegion` has already
passed).

## HDPW > 128 (Plan §3 rule 5)

The AT pixel `A1 = (−HDPW, 0)` is an `ATPixel` with `Int` coordinates (`JBIG2.ATPixel`), so
the fast generic parameters carry `−255 … −1` exactly; `JBIG2.Generic.validate` **is**
`Spec.Generic.validate` (no −128 bound), so every HDPW ≥ 1 is accepted, as the spec does.
`A1` is never a nominal AT pixel (its `y` is 0), so the collective bitmap always takes the
general path of `JBIG2.Generic` (`generalRow`: the context from `Bitmap.getI` at the validated
offsets) — correct for any offset, slower than the register path; collective bitmaps are
small (a few hundred patterns of a few pixels).

## Limits (Plan §3 rule 3)

`decodeRegion` checks, before anything is allocated: HNUMPATS = GRAYMAX + 1 against
`maxPatterns` (in `Nat`), then the collective bitmap `HDPW · (GRAYMAX + 1) × HDPH` with
`checkBitmapSize` (stage `.patternDict`). The patterns together have the collective
bitmap's area (`HNUMPATS · HDPW · HDPH`), so the cut allocates no more than that.
-/

namespace JBIG2.PatternDict

open JBIG2.MQ (Dec)
open JBIG2.Spec.PatternDict (Params)

/-- Table 27: the fast generic region parameters of the collective bitmap (MMR = 0 path) —
GBW = HDPW · (GRAYMAX + 1), GBH = HDPH, GBTEMPLATE = HDTEMPLATE, EXTTEMPLATE = 0,
TPGDON = 0, USESKIP = 0, the AT pixels of the specification (`Spec.PatternDict.atPixels`,
`A1 = (−HDPW, 0)` exactly). -/
def genericParams (p : Params) : Generic.Params where
  width := p.collectiveWidth
  height := p.height
  gbTemplate := p.template
  ext := false
  tpgdon := false
  atPixels := Spec.PatternDict.atPixels p
  skip := none

/-- The fast collective-bitmap parameters abstract to the specification's. -/
theorem genericParams_toSpec (p : Params) :
    (genericParams p).toSpec = Spec.PatternDict.genericParams p := rfl

/-- Step 1 (6.7.5): the collective bitmap `B_HDC` from the reader `r` positioned at the coded
data (`[r.pos, r.stop)`): MMR (HDMMR = 1, `Mmr.decode`, which checks the size against `L`) or
the arithmetic generic decoder from a fresh MQ decoder and fresh contexts (HDMMR = 0). The
arithmetic path allocates **unchecked**: callers check the size first (`decodeRegion`). -/
def collective (L : Limits) (p : Params) (r : Reader) : Except Error Bitmap :=
  if p.mmr then
    match Mmr.decode L p.collectiveWidth p.height r with
    | .ok (b, _) => .ok b
    | .error e => .error e
  else
    let gp := genericParams p
    match Generic.decode gp (Dec.ofReader r (MQ.freshContexts (Generic.contextCount gp))) with
    | some (b, _) => .ok b
    | none => .error (Error.malformed .patternDict r.pos p.template 1)

/-- Step 2: pattern `g` — columns `HDPW · g … HDPW · (g + 1) − 1` of the collective bitmap, all
`HDPH` rows: the collective bitmap combined with REPLACE at `(−HDPW · g, 0)` into a fresh
`HDPW × HDPH` bitmap (byte-level copies, `Bitmap.combine`; every pixel of the pattern is
covered, so the fill value does not matter). -/
def cut (p : Params) (coll : Bitmap) (g : Nat) : Bitmap :=
  Bitmap.combine (Bitmap.alloc p.width p.height false) coll (-((p.width * g : Nat) : Int)) 0
    .replace

/-- Appends the patterns `g, g + 1, …, g + n − 1` to `acc` (structural on `n`). -/
def cutAll (p : Params) (coll : Bitmap) : (n g : Nat) → Array Bitmap → Array Bitmap
  | 0, _, acc => acc
  | n + 1, g, acc => cutAll p coll n (g + 1) (acc.push (cut p coll g))

/-- **The pattern dictionary decoding procedure** (6.7.5), the specification's
`Spec.PatternDict.decode` step for step: the GRAYMAX + 1 patterns `HPATS[0] … HPATS[GRAYMAX]`
cut from the collective bitmap decoded from `r`. No limit is checked here except the size
check inside `Mmr.decode`: use `decodeRegion`. -/
def decode (L : Limits) (p : Params) (r : Reader) : Except Error (Array Bitmap) :=
  match collective L p r with
  | .error e => .error e
  | .ok coll => .ok (cutAll p coll p.count 0 (Array.mkEmpty p.count))

/-- Decodes a pattern dictionary segment's data: `hdr` its parsed header (7.4.4.1) and `r` the
reader at the coded data (7.4.4.2). Checks first, before any allocation: HNUMPATS =
GRAYMAX + 1 ≤ `maxPatterns`, then the collective bitmap `HDPW · (GRAYMAX + 1) × HDPH` with
`checkBitmapSize` (stage `.patternDict`). Returns HPATS. -/
def decodeRegion (L : Limits) (hdr : PatternDictHeader) (r : Reader) :
    Except Error (Array Bitmap) := do
  let p := Params.ofHeader hdr
  L.check .patterns p.count .patternDict r.pos
  checkBitmapSize L p.collectiveWidth p.height .patternDict r.pos
  decode L p r

/-! ## Theorems -/

/-- `cutAll` appends exactly `n` patterns. -/
theorem size_cutAll (p : Params) (coll : Bitmap) :
    ∀ (n g : Nat) (acc : Array Bitmap), (cutAll p coll n g acc).size = acc.size + n
  | 0, _, _ => rfl
  | n + 1, g, acc => by
    rw [cutAll, size_cutAll p coll n (g + 1), Array.size_push]; omega

/-- A decoded dictionary has GRAYMAX + 1 patterns (as `Spec.PatternDict.decode_length`). -/
theorem decode_size {L : Limits} {p : Params} {r : Reader} {pats : Array Bitmap}
    (h : decode L p r = .ok pats) : pats.size = p.grayMax + 1 := by
  unfold decode at h
  split at h
  · cases h
  · rename_i coll _
    simp only [Except.ok.injEq] at h
    subst h
    rw [size_cutAll]
    simp [Params.count]

/-! ## Checks -/

-- Cutting a 3-pattern collective bitmap of 10 × 2 patterns (pattern g = column parity
-- shifted by g, crossing byte boundaries).
#guard
  let coll := (List.range 30).foldl (fun b x =>
    (List.range 2).foldl (fun b y => b.set x y ((x + y) % 3 == 0)) b) (Bitmap.alloc 30 2 false)
  let p : Params := ⟨false, 10, 2, 2, 0⟩
  let pats := cutAll p coll 3 0 #[]
  pats.size == 3 && (List.range 3).all fun g => (List.range 10).all fun x =>
    (List.range 2).all fun y =>
      (pats.getD g (Bitmap.alloc 0 0 false)).get x y == ((10 * g + x + y) % 3 == 0)

end JBIG2.PatternDict
