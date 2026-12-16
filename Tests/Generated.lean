import JBIG2.Decode
import JBIG2Spec.CombineEquiv
import JBIG2Spec.Mmr
import JBIG2Encode.File
import JBIG2Encode.Huffman
import Tests.Decode

/-!
# Generated streams: random refinement and Huffman-table files (Plan.md §8; task 4.8)

A seeded random generator writes JBIG2 files with the reference file writer
(`JBIG2Encode/File.lean`) and checks them three ways (Phase 4 exit, M4: "random refinement
and Huffman streams from the reference encoder decode identically in spec and
implementation"):

1. **Whole file.** `JBIG2.decodeFile` (strict options) must return exactly the pages the
   generator composed: a reference page per page information segment, filled with the
   default pixel and combined region by region with `Spec.Bitmap.combine` (the spec of
   combination, C5) — so the control procedure, page make-up, the store of intermediate
   results and the refinement reference selection (7.4.7.4) are all exercised.
2. **Per region, spec = implementation.** For every coded region the fast decoder
   (`Generic.decodeRegion`, `Mmr.decode`, `Refine.decodeRegion`, from the parsed data
   header) and the specification decoder (`Spec.Generic.decodeFresh`,
   `Spec.Mmr.decodeBytes`, `Spec.Refine.decodeFresh`) both return the encoded bitmap. The
   refinement check uses random reference offsets DX, DY in −3…3 (the control procedure
   always uses 0, 0). C6/C7/C8 prove this; here it is an end-to-end smoke test.
3. **Code tables.** For every code table segment, `Huffman.parseCodeTable` returns the
   generated table (B.2 round trip, `File.UserTable.toTable`), and random values encoded with
   `Encode.Huffman.encodeMany` decode to the same values with the fast decoder
   (`Huffman.decodeSeqR` over the `FastTable`) and the spec decoder
   (`Spec.Huffman.decodeSeq`).

## The generator

Per file 1–2 pages (sequential organisation, or random access one time in four), each
`1…48 × 1…40` with a random default pixel, default operator (OR/AND/XOR/XNOR), "operator
overridden" flag (regions then use any of the five operators, else the page's), and
striping one time in four (an end of stripe at the last row). Then 1–4 of:

* an immediate generic region (38/39), MQ: every template, the extended template (Amd 2),
  TPGDON, nominal or random admissible AT pixels (y in −8…0), one time in five an unknown
  data length (type 38 only, 7.2.7);
* an immediate generic region, MMR;
* an intermediate generic region (36, MQ or MMR, retained) refined by 42/43, possibly
  through an intermediate refinement 40: region refinements, consumption of stored results;
* a refinement of the page (42/43, no reference, REPLACE): of the whole page one time in
  two, else of a random area, possibly partly outside the page;
* a code table segment (53) with a random valid user table: 1–10 normal lines,
  lower/upper lines, OOB one time in two, prefix lengths from a random full binary tree
  (Kraft sum 1, so B.3 accepts; a degenerate tree one time in four gives codes longer than
  the 12-bit lookup width, the slow path), sometimes a normal line with `PREFLEN = 0`,
  HTPS/HTRS the smallest widths that hold the values plus random slack.
  HTHIGH is exactly one past the last normal value (B.2.3). Separate
  robustness checks exercise overlaps without writing them to generated files.

Region sizes are `1…40 × 1…30` at `(0…w+7, 0…h+7)` (clipping exercised). Refined bitmaps
are mutations of the reference (scattered flips, a few changed rows, or none, so TPGRON
has typical rows to find); random bitmaps mix noise densities, repeated rows (TPGDON) and
uniform rows.

## Environment

* `JBIG2_GENERATED_CASES` — number of files (default 12); `JBIG2_GENERATED_SEED` — seed
  (default 1).
* `JBIG2_GENERATED_DIR` — when set, every file is also written there as `gen-NNNN.jb2`
  with `manifest.tsv` (one line per file: name, the SHA-1 of our pages as `jbig2dec --hash`
  prints it, and `-` or the reason jbig2dec cannot be compared), for
  `scripts/diff-generated.py`.

## jbig2dec

When `jbig2dec --version` runs, every file without a known jbig2dec 0.20 gap is decoded
with `jbig2dec -t pbm -o` and compared byte for byte with our pages (`Tests.Decode.pbmFile`).
Skipped (and counted per reason): type 36 (not implemented, "NYI"), a page refinement of a
sub-area (jbig2dec refines against the whole page, `/* TODO: subset */`), the extended
template (refused), a refinement with GRTEMPLATE 1 and TPGRON (jbig2dec decodes SLTP in
context 0x40 instead of 0x080; Gotchas 4.1), and a code table whose lines end exactly on a
byte boundary (jbig2dec's `boffset + HTPS >= bitlen` check is off by one and stops with
"segment too short"; `JBIG2/Huffman.lean` module doc). Only the first reason of a file is
counted.
-/

namespace JBIG2.Tests.Generated

open JBIG2 JBIG2.Encode.File JBIG2.Tests.Decode

/-! ## Random numbers -/

/-- The generator monad: a xorshift64 state. -/
abbrev Gen := StateM UInt64

/-- The next 64-bit value (xorshift64). -/
def nextU : Gen UInt64 := modifyGet fun (s : UInt64) =>
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  (s, s)

/-- A value in `0 … n − 1` (0 when `n = 0`). -/
def below (n : Nat) : Gen Nat := do
  let v ← nextU
  return if n == 0 then 0 else v.toNat % n

/-- An integer in `lo … hi`. -/
def irange (lo hi : Int) : Gen Int := do
  return lo + ((← below (hi - lo + 1).toNat) : Int)

/-- `true` with probability `num / den`. -/
def coin (num den : Nat) : Gen Bool := return (← below den) < num

/-- A random element (the default of an empty list). -/
def pick {α : Type} [Inhabited α] (xs : List α) : Gen α := do
  return xs[← below xs.length]?.getD default

/-- A random permutation. -/
def shuffle {α : Type} : List α → Gen (List α)
  | [] => return []
  | x :: xs => do
    let rest ← shuffle xs
    let k ← below (rest.length + 1)
    return rest.take k ++ x :: rest.drop k

/-! ## Random bitmaps -/

/-- A random row of `w` pixels, black with probability `d / 8`. -/
def genRow (w d : Nat) : Gen (List Bool) := (List.range w).mapM fun _ => coin d 8

/-- A random `w × h` bitmap: noise of a random density, some rows repeating the row above
(typical rows for TPGDON) and some uniform rows. -/
def genBitmap (w h : Nat) : Gen Spec.Bitmap := do
  let d ← pick [1, 2, 4, 6, 7]
  let rep ← pick [0, 1, 2]
  let mut rows : Array (List Bool) := #[]
  let mut prev : List Bool := List.replicate w false
  for _ in [0:h] do
    let k ← below 6
    let row ← if k < rep then pure prev
      else if k == 5 then pure (List.replicate w (← coin 1 2))
      else genRow w d
    rows := rows.push row
    prev := row
  return ⟨w, h, rows.toList⟩

/-- A mutation of `b` (the refined bitmap): scattered flips, a few rows changed, or `b`
itself. -/
def mutate (b : Spec.Bitmap) : Gen Spec.Bitmap := do
  let mode ← below 3
  if mode == 2 then return b
  let chosen ← (List.range b.height).mapM fun _ => coin 1 4
  let rows ← (b.rows.zip chosen).mapM fun (row, c) =>
    if mode == 0 then row.mapM fun v => do return (if ← coin 1 16 then !v else v)
    else if c then row.mapM fun v => do return (if ← coin 1 3 then !v else v)
    else pure row
  return { b with rows }

/-- The page pixels under a `w × h` area at `(x, y)`, 0 outside the page (the reference of
a page refinement, 7.4.7.4). -/
def area (page : Spec.Bitmap) (x y w h : Nat) : Spec.Bitmap :=
  Spec.Bitmap.ofFn w h fun i j => page.get (x + i) (y + j)

/-- A fast bitmap with the pixels of a spec bitmap. -/
def ofSpec (b : Spec.Bitmap) : Bitmap :=
  (List.range b.height).foldl (fun bm y =>
    (List.range b.width).foldl (fun bm x => bm.set x y (b.get x y)) bm)
    (Bitmap.alloc b.width b.height false)

/-! ## Random headers -/

/-- A random admissible generic AT pixel (y in −8…0; x < 0 on row 0). -/
def genGenericAT : Gen ATPixel := do
  let y ← irange (-8) 0
  let x ← if y == 0 then irange (-8) (-1) else irange (-8) 8
  return ⟨x, y⟩

/-- `n` AT pixels: the nominal ones half the time, else random admissible ones. -/
def genGenericATs (nominal : List ATPixel) : Gen (List ATPixel) := do
  if ← coin 1 2 then return nominal
  nominal.mapM fun _ => genGenericAT

/-- A random MQ generic region header for the region `ri` (every template, extended one
time in eight with template 0). -/
def genGenericHeader (ri : RegionInfo) : Gen GenericRegionHeader := do
  let t ← below 4
  let ext ← if t == 0 then coin 1 8 else pure false
  let tmpl : Spec.Generic.Template :=
    if ext then .ext else match t with | 0 => .t0 | 1 => .t1 | 2 => .t2 | _ => .t3
  let ats ← genGenericATs tmpl.nominalAT
  return { region := ri, flags := { mmr := false, template := t, tpgdon := ← coin 1 2, ext },
           atPixels := ats }

/-- An MMR generic region header for the region `ri`. -/
def mmrHeader (ri : RegionInfo) : GenericRegionHeader :=
  { region := ri, flags := { mmr := true, template := 0, tpgdon := false, ext := false },
    atPixels := [] }

/-- A random refinement region header for the region `ri`: GRTEMPLATE 0 (nominal or random
AT: A1 admissible, A2 anywhere in −8…8) or 1, TPGRON random. -/
def genRefineHeader (ri : RegionInfo) : Gen RefineRegionHeader := do
  let t ← below 2
  let ats ← if t == 1 then pure []
    else if ← coin 1 2 then pure [⟨-1, -1⟩, ⟨-1, -1⟩]
    else do
      let a1 ← genGenericAT
      pure [a1, ⟨← irange (-8) 8, ← irange (-8) 8⟩]
  return { region := ri, flags := { template := t, tpgron := ← coin 1 2 }, atPixels := ats }

/-! ## Random user tables -/

/-- The smallest `k ≥ 1` with `v < 2^k`. -/
def bitsFor (v : Nat) : Nat := Id.run do
  let mut k := 1
  for _ in [0:64] do
    if v < 2 ^ k then return k
    k := k + 1
  return k

/-- The depths of the leaves of a random full binary tree with `m ≥ 1` leaves (Kraft sum
1): split a random leaf, or the deepest one when `deep` (codes up to `m − 1` bits). -/
def genDepths (m : Nat) (deep : Bool) : Gen (List Nat) := do
  let mut leaves : Array Nat := #[0]
  for _ in [1:m] do
    let i ← if deep then pure (leaves.size - 1) else below leaves.size
    let d := leaves[i]?.getD 0
    leaves := (leaves.modify i fun _ => d + 1).push (d + 1)
  return leaves.toList

/-- A random valid user table (module doc). -/
def genUserTable : Gen UserTable := do
  let n ← irange 1 10
  let n := n.toNat
  let oob ← coin 1 2
  let m := n + 2 + oob.toNat
  let depths ← shuffle (← genDepths m (← coin 1 4))
  let zeroLine ← if ← coin 1 6 then below n else pure n
  let prefs := (depths.zip (List.range m)).map fun (d, i) => if i == zeroLine then 0 else d
  let ranges ← (List.range n).mapM fun _ => below 11
  let ps := min 8 (bitsFor (prefs.foldl max 0) + (← below 3))
  let rs := min 8 (bitsFor (ranges.foldl max 0) + (← below 3))
  let low ← irange (-1000) 1000
  -- Keep the draw formerly used for HTHIGH to preserve subsequent seeded choices.
  let _ ← nextU
  let high := ranges.foldl (fun base r => base + 2 ^ r) low
  return { header := { oob, prefixSize := ps, rangeSize := rs, low, high },
           lines := (prefs.take n).zip ranges,
           lowerPref := prefs[n]?.getD 1, upperPref := prefs[n + 1]?.getD 1,
           oobPref := prefs[n + 2]?.getD 0 }

/-- A random value coded by a coded table: the value of a random entry (OOB for the OOB
line; lower and upper lines with small or full 32-bit offsets). -/
def genValue (cs : Spec.Huffman.CodedTable) : Gen (Option Int) := do
  let some (l, _) := cs[← below cs.length]? | return some 0
  let off ← if l.rangeLen ≥ 32 then do
      if ← coin 1 2 then pure (← below 20) else pure (← below (2 ^ 32))
    else below (2 ^ l.rangeLen)
  return match l.kind with
    | .oob => none
    | .lower => some (l.rangeLow - off)
    | _ => some (l.rangeLow + off)

/-! ## Cases -/

/-- A region or table to check on its own (module doc, checks 2 and 3). -/
inductive Item where
  /-- A generic region (MQ or MMR) coding `b`. -/
  | generic (hd : GenericRegionHeader) (b : Spec.Bitmap)
  /-- A refinement region coding `b` against `ref` (checked at offsets `dx`, `dy`). -/
  | refine (hd : RefineRegionHeader) (ref b : Spec.Bitmap) (dx dy : Int)
  /-- A code table segment and values to code with it. -/
  | table (u : UserTable) (vals : List (Option Int))

/-- A generated file and what it must decode to. -/
structure Case where
  /-- The file. -/
  file : ByteArray
  /-- The expected pages. -/
  pages : List Spec.Bitmap
  /-- The regions and tables to check on their own. -/
  items : List Item
  /-- Why jbig2dec cannot be compared (empty: it can). -/
  skip : List String

/-- Reasons for skipping jbig2dec (module doc). -/
def nyi36 : String := "type 36 (jbig2dec NYI)"
/-- See `nyi36`. -/
def subArea : String := "page refinement of a sub-area (jbig2dec uses the whole page)"
/-- See `nyi36`. -/
def extTmpl : String := "extended template (jbig2dec refuses)"
/-- See `nyi36`. -/
def t1Tpgron : String := "GRTEMPLATE 1 with TPGRON (jbig2dec SLTP context 0x40)"

/-- See `nyi36`. -/
def tableEnd : String :=
  "code table lines ending on a byte boundary (jbig2dec off by one: \"segment too short\")"

/-- The state threaded through page generation. -/
structure St where
  /-- The file so far. -/
  b : Builder := {}
  /-- Items to check. -/
  items : Array Item := #[]
  /-- jbig2dec skip reasons. -/
  skip : List String := []
  /-- Whether the extended template was used. -/
  ext : Bool := false

/-- Adds a reason to skip jbig2dec (once). -/
def St.noJbig2dec (s : St) (r : String) : St :=
  if s.skip.contains r then s else { s with skip := s.skip ++ [r] }

/-- A random region geometry on a `pw × ph` page with operator `op`. -/
def genRegion (pw ph : Nat) (op : CombOp) : Gen RegionInfo := do
  return { width := 1 + (← below 40), height := 1 + (← below 30), x := ← below (pw + 8),
           y := ← below (ph + 8), op }

/-- Generates one page (number `pno`): its segments go into the builder; returns the
expected page. -/
def genPage (s : St) (pno : Nat) : Gen (St × Spec.Bitmap) := do
  let pw := 1 + (← below 48)
  let ph := 1 + (← below 40)
  let defPix ← coin 1 3
  let defOp ← pick [CombOp.or, .and, .xor, .xnor]
  let override ← coin 1 2
  let striped ← coin 1 4
  let info : PageInfo :=
    { width := pw, height := ph, xRes := 0, yRes := 0,
      flags := { lossless := false, refinements := true, defaultPixel := defPix,
                 defaultOp := defOp, auxBuffers := false, opOverride := override },
      striped, maxStripe := if striped then ph else 0 }
  let mut s := s
  let (_, b) := s.b.add .pageInfo pno (pageInfoData info)
  s := { s with b }
  let mut page := Spec.Bitmap.new pw ph defPix
  let n ← irange 1 4
  for _ in [0:n.toNat] do
    let op ← if override then pick [CombOp.or, .and, .xor, .xnor, .replace] else pure defOp
    let kind ← below 6
    if kind ≤ 2 then
      -- immediate generic region, MQ (kinds 0, 1) or MMR (kind 2)
      let ri ← genRegion pw ph op
      let hd ← if kind == 2 then pure (mmrHeader ri) else genGenericHeader ri
      let bm ← genBitmap ri.width ri.height
      let ty ← pick [SegmentType.immediateGeneric, .immediateLosslessGeneric]
      let unk ← if kind < 2 && ty == .immediateGeneric then coin 1 5 else pure false
      let (_, b) := s.b.add ty pno (genericData hd bm unk) (unknownLength := unk)
      s := { s with b, items := s.items.push (.generic hd bm), ext := s.ext || hd.flags.ext }
      if hd.flags.ext then s := s.noJbig2dec extTmpl
      page := Spec.Bitmap.combine page bm ri.x ri.y op
    else if kind == 3 then
      -- intermediate generic region (36), refined once or twice (40, then 42/43)
      let ri ← genRegion pw ph op
      let hd ← if ← coin 1 3 then pure (mmrHeader ri) else genGenericHeader ri
      let bm0 ← genBitmap ri.width ri.height
      let (n36, b) := s.b.add .intermediateGeneric pno (genericData hd bm0) (retainSelf := true)
      s := { s with b, items := s.items.push (.generic hd bm0), ext := s.ext || hd.flags.ext }
      s := s.noJbig2dec nyi36
      if hd.flags.ext then s := s.noJbig2dec extTmpl
      let steps ← irange 1 2
      let mut cur := bm0
      let mut refNo := n36
      for k in [0:steps.toNat] do
        let hr ← genRefineHeader ri
        let nb ← mutate cur
        let dx ← irange (-3) 3
        let dy ← irange (-3) 3
        let data := refineData hr cur nb
        let retRef ← coin 1 2
        let last := k + 1 == steps.toNat
        let lossless ← coin 1 2
        let (no, b) :=
          if last then
            s.b.add (if lossless then .immediateLosslessRefine else .immediateRefine) pno data
              (refs := [refNo]) (retainRefs := [retRef])
          else
            s.b.add .intermediateRefine pno data (refs := [refNo]) (retainSelf := true)
              (retainRefs := [retRef])
        s := { s with b, items := s.items.push (.refine hr cur nb dx dy) }
        cur := nb
        refNo := no
      page := Spec.Bitmap.combine page cur ri.x ri.y op
    else if kind == 4 then
      -- refinement of the page (no reference, REPLACE)
      let whole ← coin 1 2
      let ri ← if whole then pure { width := pw, height := ph, x := 0, y := 0, op := .replace }
        else genRegion pw ph .replace
      let hr ← genRefineHeader ri
      let ref := area page ri.x ri.y ri.width ri.height
      let nb ← mutate ref
      let dx ← irange (-3) 3
      let dy ← irange (-3) 3
      let ty ← pick [SegmentType.immediateRefine, .immediateLosslessRefine]
      let (_, b) := s.b.add ty pno (refineData hr ref nb)
      s := { s with b, items := s.items.push (.refine hr ref nb dx dy) }
      if !whole then s := s.noJbig2dec subArea
      if hr.flags.template == 1 && hr.flags.tpgron then s := s.noJbig2dec t1Tpgron
      page := Spec.Bitmap.combine page nb ri.x ri.y .replace
    else
      -- code table segment
      let u ← genUserTable
      let cs := (Spec.Huffman.assignCodes u.toTable).getD []
      let k ← irange 1 24
      let vals ← (List.range k.toNat).mapM fun _ => genValue cs
      let (_, b) := s.b.add .tables pno u.data (retainSelf := ← coin 1 2)
      s := { s with b, items := s.items.push (.table u vals) }
      let nbits := (serUserLines u.header u.normals u.lowerPref u.upperPref u.oobPref).length
      if nbits % 8 == 0 then s := s.noJbig2dec tableEnd
  if striped then
    let (_, b) := s.b.add .endOfStripe pno (endOfStripeData (ph - 1))
    s := { s with b }
  let (_, b) := s.b.add .endOfPage pno []
  return ({ s with b }, page)

/-- Generates one file (module doc). -/
def genCase : Gen Case := do
  let nPages := if ← coin 1 4 then 2 else 1
  let mut s : St := {}
  let mut pages : Array Spec.Bitmap := #[]
  for i in [0:nPages] do
    let (s', p) ← genPage s (i + 1)
    s := s'
    pages := pages.push p
  let (_, b) := s.b.add .endOfFile 0 []
  let random ← coin 1 4
  return { file := b.file nPages random s.ext, pages := pages.toList, items := s.items.toList,
           skip := s.skip }

/-! ## Checks -/

/-- Check 1: `decodeFile` returns the expected pages. -/
def checkFile (c : Case) : Except String (Array Page) :=
  match decodeFile Limits.default c.file with
  | .error e => .error s!"decodeFile fails: {errorLine e}"
  | .ok pages =>
    if pages.size != c.pages.length then .error s!"{pages.size} pages, {c.pages.length} expected"
    else if (pages.toList.zip c.pages).all (fun (p, e) => p.bitmap.toSpec == e) then .ok pages
    else .error "a page differs from the composed reference page"

/-- Checks 2 and 3 on one item: `none` when it passes, else what failed. -/
def checkItem : Item → Option String
  | .generic hd b =>
    let coded := genericCoded hd b
    match parseGenericRegionHeader (Reader.ofByteArray (pack (genericData hd b))) with
    | .error _ => some "generic: header does not parse"
    | .ok (hd', r) =>
      if hd' != hd then some "generic: header differs" else
      if hd.flags.mmr then
        let fast := match Mmr.decode Limits.default b.width b.height r with
          | .ok (bm, _) => bm.toSpec == b
          | .error _ => false
        let spec := match Spec.Mmr.decodeBytes b.width b.height coded with
          | .ok (sb, _) => sb == b
          | .error _ => false
        if fast && spec then none else some s!"MMR: fast {fast}, spec {spec}"
      else
        let fast := match Generic.decodeRegion Limits.default hd' r with
          | .ok (bm, _) => bm.toSpec == b
          | .error _ => false
        let spec := Spec.Generic.decodeFresh (Generic.Params.ofHeader hd').toSpec coded == some b
        if fast && spec then none
        else some s!"generic (template {hd.flags.template}, ext {hd.flags.ext}, tpgdon \
          {hd.flags.tpgdon}): fast {fast}, spec {spec}"
  | .refine hd ref b dx dy =>
    let data := refineData hd ref b dx dy
    let coded := Encode.Refine.encodeBytes (refineParams hd ref dx dy) b
    match parseRefineRegionHeader (Reader.ofByteArray (pack data)) with
    | .error _ => some "refine: header does not parse"
    | .ok (hd', r) =>
      if hd' != hd then some "refine: header differs" else
      let fast := match Refine.decodeRegion Limits.default hd' (ofSpec ref) dx dy r with
        | .ok (bm, _) => bm.toSpec == b
        | .error _ => false
      let spec := Spec.Refine.decodeFresh (refineParams hd ref dx dy) coded == some b
      if fast && spec then none
      else some s!"refine (template {hd.flags.template}, tpgron {hd.flags.tpgron}, \
        DX {dx}, DY {dy}): fast {fast}, spec {spec}"
  | .table u vals =>
    match Huffman.parseCodeTable Limits.default (Reader.ofByteArray (pack u.data)) with
    | .error e => some s!"table: parseCodeTable fails ({errorLine e})"
    | .ok (t, ft, _) =>
      if t != u.toTable then some "table: parsed table differs" else
      match Spec.Huffman.assignCodes t with
      | none => some "table: B.3 rejects"
      | some cs =>
        match Encode.Huffman.encodeMany cs vals with
        | none => some "table: a value has no code"
        | some bits =>
          let bytes := Encode.Huffman.encodeBytes bits
          let n := vals.length
          let fast := (Huffman.decodeSeqR (List.replicate n ft)
            (BitReader.ofByteArray (pack bytes))).toOption == some vals
          let spec := Spec.Huffman.decodeSeq (List.replicate n cs) (bitsOfList bytes) == some vals
          if fast && spec then none else some s!"table: fast {fast}, spec {spec}"

/-- Reads a natural number from the environment. -/
def envNat (name : String) (dflt : Nat) : IO Nat := do
  return ((← IO.getEnv name).bind String.toNat?).getD dflt

/-- A file name `gen-NNNN.jb2`. -/
def fileName (i : Nat) : String :=
  let s := toString i
  "gen-" ++ "".pushn '0' (4 - s.length) ++ s ++ ".jb2"

/-- Compares our pages of a file with jbig2dec's (`-t pbm -o`): `some true` when equal,
`none` when jbig2dec could not be run. -/
def jbig2decAgrees (bytes : ByteArray) (pages : Array Page) : IO (Option Bool) := do
  let (h, tmp) ← IO.FS.createTempFile
  h.write bytes
  h.flush
  let res ← runJbig2dec tmp
  try IO.FS.removeFile tmp catch _ => pure ()
  return res.map fun (code, out, err) =>
    code == 0 && (err.splitOn "FATAL").length == 1 && out == pbmFile pages

/-- Robustness only. Move HTHIGH inside the final normal line, keeping the same
line count. Check the permissive parser and both decoders on the overlapping value.
Use a separate PRNG state so these inputs never enter the differential corpus. -/
private def checkOvershoot (seed : UInt64) : IO Nat := do
  let mut st := seed
  let mut fails := 0
  for i in [0:40] do
    let (u, next) := genUserTable.run st
    st := next
    let some last := u.normals.getLast? |
      return fails + (← expect s!"overshoot {i} missing normal line" false)
    if last.rangeLen > 0 then
      let (offset, next) := (below (2 ^ last.rangeLen - 1)).run st
      st := next
      let high := last.rangeLow + 1 + (offset : Int)
      let bad := { u with header := { u.header with high } }
      fails := fails + (← expect s!"overshoot {i} boundary"
        (u.exactHigh && bad.chainOk && !bad.exactHigh && high < u.header.high))
      if let some why := checkItem (.table bad [some high, some (u.header.high - 1)]) then
        fails := fails + (← expect s!"overshoot {i} {why}" false)
  return fails

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let count ← envNat "JBIG2_GENERATED_CASES" 12
  let seed ← envNat "JBIG2_GENERATED_SEED" 1
  let dir ← IO.getEnv "JBIG2_GENERATED_DIR"
  if let some d := dir then IO.FS.createDirAll d
  let tool ← haveJbig2dec
  let mut st : UInt64 := UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + 0x2545F4914F6CDD1D)
  if st == 0 then st := 1
  let mut f ← checkOvershoot st
  let mut nItems := 0
  let mut nTables := 0
  let mut nRefine := 0
  let mut nSame := 0
  let mut skips : List (String × Nat) := []
  let mut manifest := ""
  for i in [0:count] do
    let (c, st') := genCase.run st
    st := st'
    for it in c.items do
      nItems := nItems + 1
      match it with
      | .table u _ =>
        nTables := nTables + 1
        f := f + (← expect s!"generated case {i} B.2.3" u.exactHigh)
      | .refine .. => nRefine := nRefine + 1
      | _ => pure ()
      if let some why := checkItem it then
        f := f + (← expect s!"generated case {i} (seed {seed}): {why}" false)
    let pages? := checkFile c
    let hash := match pages? with
      | .ok pages => sha1 (rasters pages)
      | .error _ => "error"
    if let .error why := pages? then
      f := f + (← expect s!"generated case {i} (seed {seed}): {why}" false)
    if let some d := dir then
      IO.FS.writeBinFile (System.FilePath.mk d / fileName i) c.file
      let why := if c.skip.isEmpty then "-" else "; ".intercalate c.skip
      manifest := manifest ++ s!"{fileName i}\t{hash}\t{why}\n"
    if !tool then continue
    match c.skip, pages? with
    | r :: _, _ =>
      skips := match skips.find? (·.1 == r) with
        | some _ => skips.map fun (r', k) => if r' == r then (r', k + 1) else (r', k)
        | none => skips ++ [(r, 1)]
    | [], .ok pages =>
      match ← jbig2decAgrees c.file pages with
      | some true => nSame := nSame + 1
      | some false =>
        f := f + (← expect s!"generated case {i} (seed {seed}): jbig2dec differs" false)
      | none => f := f + (← expect s!"generated case {i}: jbig2dec could not be run" false)
    | [], .error _ => pure ()
  if let some d := dir then
    IO.FS.writeFile (System.FilePath.mk d / "manifest.tsv") manifest
  let jb := if tool then
      s!"jbig2dec: {nSame} identical, skipped {skips.map fun (r, k) => s!"{k} × {r}"}"
    else "jbig2dec not installed, comparison skipped"
  IO.println s!"  generated: {count} files (seed {seed}), {nItems} regions/tables checked \
    ({nRefine} refinements, {nTables} code tables); {jb}"
  return f

end JBIG2.Tests.Generated
