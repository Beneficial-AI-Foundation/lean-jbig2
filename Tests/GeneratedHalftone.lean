import JBIG2.Decode
import JBIG2.HalftoneSegment
import JBIG2Encode.File
import JBIG2Encode.Halftone
import Tests.Generated

/-!
# Generated streams: random pattern dictionary and halftone region files (Plan.md §8; task 6.6)

A seeded random generator writes JBIG2 files made of pattern dictionaries (type 16) and
halftone regions (types 20, 22, 23) with the reference encoders of task 6.3
(`JBIG2Encode/Halftone.lean`: `patternDictData`, `halftoneData`, `halftoneOf`, `gridValues`)
and the file writer of task 4.8 (`JBIG2Encode/File.lean`), and checks them three ways — the
Phase 6 "generated halftone files through spec, implementation and jbig2dec" evidence:

1. **Whole file.** `JBIG2.decodeFile` (strict options) returns exactly the pages the generator
   composed: a page of the default pixel, each region combined with `Spec.Bitmap.combine`;
   a halftone region's bitmap is the specification's own rendering of the encoded grid
   (`Spec.Halftone.renderRows` of `Encode.Halftone.gridValues` over an HDEFPIXEL fill),
   independent of any decoder.
2. **Per segment, spec = fast = encoded.** Every pattern dictionary:
   `Spec.PatternDict.decode` of the coded data and the fast `decodePatternDictSegment` both
   return the generated patterns. Every halftone region: `Spec.Halftone.decode` of the coded
   grey-scale image and the fast `decodeHalftoneSegment` (against the decoded dictionary)
   both return the rendered region (and the region information). Generic and refinement
   regions go through `Tests.Generated.checkItem`.
3. **jbig2dec** (when `jbig2dec --version` runs): each file without a known jbig2dec 0.20 gap
   is decoded with `jbig2dec -t pbm -o` and compared byte for byte with our pages.

## The generator

Per file 1–2 pages (random access one time in four); one time in three a global pattern
dictionary (page 0) that every page may use. Each page (`1…64 × 1…48`, random default pixel
and operator, "operator overridden" one time in two, striped one time in four) gets a page
pattern dictionary when there is no global one (else one time in two), then 1–3 of:

* **a halftone region** (seven times in eight) referring to one of the page's dictionaries:
  `1…48 × 1…40` at `(0…pw+3, 0…ph+3)`; HMMR one time in three, else HTEMPLATE 0–3 and
  HENABLESKIP one time in two; HCOMBOP any of the five; HDEFPIXEL = 1 one time in eight; a grid
  of `1…12 × 1…12` cells (`1…4` columns for wide patterns) at HGX, HGY in −8…8 pixels (8.8),
  axis-aligned (HRX = 256·HPW, HRY = 0) one time in two, else any vector with
  HRX ≤ 256·(HPW + 2), HRY < 1024; grey values from `halftoneOf` on a random target bitmap
  one time in two, else uniformly random below HNUMPATS. Type 22 or 23; one time in eight an
  **intermediate region (20)** instead, refined by an immediate refinement region (42/43,
  `Tests.Generated.genRefineHeader`, the bitmap a mutation of the halftone region);
* **a generic region** (one time in eight; MQ templates 0–3 with nominal or random AT pixels
  and TPGDON, or MMR) under or over the halftones, so that the operators act on content.

**Pattern dictionaries:** HDMMR one time in three, else HDTEMPLATE 0–3 (HDMMR = 1 uses
template 0); HDPH 1…8; HDPW 1…8, or 129…140 one time in sixteen (**HDPW > 128**, at most 6
patterns); HNUMPATS = GRAYMAX + 1: 2…16, or **one pattern** (HBPP = 0, no coded data) one time
in ten, or 33…300 patterns (HBPP 6…9) one time in eight; the patterns are random bitmaps
(`Tests.Generated.genBitmap`).

## Environment

* `JBIG2_GENERATED_HALFTONE_CASES` — number of files (default 10);
  `JBIG2_GENERATED_HALFTONE_SEED` — seed (default 1).
* `JBIG2_GENERATED_HALFTONE_DIR` — when set, every file is also written there as
  `genht-NNNN.jb2` with `manifest.tsv` (name, the SHA-1 of our pages as `jbig2dec --hash`
  prints it, `-` or the jbig2dec gaps), the format of `scripts/diff-generated.py`.

## jbig2dec 0.20 gaps (skipped, counted per first reason)

Task 6.5's findings (Gotchas 6.1, 6.5; `Tests.Decode.halftoneDeviations`): a halftone region
with **HDEFPIXEL = 1** (jbig2dec fills the region with the byte 0x01, `memset`); an
**intermediate halftone region** (20; jbig2dec does not keep it for the refinement);
**HDPW > 128** (jbig2dec reads A1 = −HDPW as an `int8` and refuses the dictionary, even one
no region uses: "adaptive template pixel is out of field").

Not a gap here: a **single pattern** (HNUMPATS = 1, HBPP = 0). jbig2dec decodes one bit plane
where there is none (6.5: hayro's `halftone_single_pattern` differs), but on these files —
no coded grey-scale data after the header — its plane is all 0, the right grid: before this
skip was dropped, all 64 one-pattern files of 1000 (seed 1) were identical with jbig2dec, so
they are compared.
-/

namespace JBIG2.Tests.GeneratedHalftone

open JBIG2 JBIG2.Encode.File JBIG2.Tests.Decode
open JBIG2.Tests.Generated (Gen below irange coin pick genBitmap mutate ofSpec genGenericATs
  genRefineHeader mmrHeader envNat jbig2decAgrees)

/-! ## Items and cases -/

/-- A segment to check on its own (module doc, check 2). -/
inductive Item where
  /-- A pattern dictionary with its patterns. -/
  | dict (hd : PatternDictHeader) (pats : List Spec.Bitmap)
  /-- A halftone region against the dictionary `pd`/`pats`, grid values `vals`, rendering to
  `region`. -/
  | halftone (hd : HalftoneHeader) (pd : PatternDictHeader) (pats : List Spec.Bitmap)
      (vals : List (List Nat)) (region : Spec.Bitmap)
  /-- A generic or refinement region (checked by `Tests.Generated.checkItem`). -/
  | other (it : Generated.Item)

/-- A generated file and what it must decode to. -/
structure Case where
  /-- The file. -/
  file : ByteArray
  /-- The expected pages. -/
  pages : List Spec.Bitmap
  /-- The segments to check on their own. -/
  items : List Item
  /-- Why jbig2dec cannot be compared (empty: it can). -/
  skip : List String

/-- jbig2dec 0.20 gaps (module doc). -/
def defPix : String := "HDEFPIXEL = 1 (jbig2dec fills the region with the byte 0x01)"
/-- See `defPix`. -/
def nyi20 : String := "intermediate halftone region 20 (jbig2dec does not keep it)"
/-- See `defPix`. -/
def wide : String := "HDPW > 128 (jbig2dec refuses: A1 = -HDPW in an int8)"

/-- A pattern dictionary available on a page: segment number, header, patterns. -/
abbrev Dict := Nat × PatternDictHeader × List Spec.Bitmap

/-- The state threaded through page generation. -/
structure St where
  /-- The file so far. -/
  b : Builder := {}
  /-- Segments to check. -/
  items : Array Item := #[]
  /-- jbig2dec skip reasons. -/
  skip : List String := []

/-- Adds a reason to skip jbig2dec (once). -/
def St.noJbig2dec (s : St) (r : String) : St :=
  if s.skip.contains r then s else { s with skip := s.skip ++ [r] }

/-! ## The generator -/

/-- A random pattern dictionary (module doc). -/
def genDict : Gen (PatternDictHeader × List Spec.Bitmap) := do
  let mmr ← coin 1 3
  let template ← if mmr then pure 0 else below 4
  let isWide ← coin 1 16
  let w ← if isWide then pure (129 + (← below 12)) else pure (1 + (← below 8))
  let h := 1 + (← below 8)
  let k ← below 40
  let n ← if k < 4 then pure 1
    else if k < 9 && !isWide then pure (33 + (← below 268))
    else pure (2 + (← below (if isWide then 5 else 15)))
  let pats ← (List.range n).mapM fun _ => genBitmap w h
  return ({ mmr, template, width := w, height := h, grayMax := n - 1 }, pats)

/-- Adds a pattern dictionary segment (retained) on page `pno` (0 = global). -/
def St.addDict (s : St) (pno : Nat) : Gen (St × Dict) := do
  let (hd, pats) ← genDict
  let (no, b) := s.b.add .patternDict pno (Encode.Halftone.patternDictData hd pats)
    (retainSelf := true)
  let s := { s with b, items := s.items.push (.dict hd pats) }
  return (if 128 < hd.width then s.noJbig2dec wide else s, (no, hd, pats))

/-- HTREG as the specification renders the grid `vals` (module doc, check 1). -/
def render (hd : HalftoneHeader) (pd : PatternDictHeader) (pats : List Spec.Bitmap)
    (vals : List (List Nat)) : Spec.Bitmap :=
  let p := Spec.Halftone.Params.ofHeader hd pd
  (Spec.Halftone.renderRows p pats 0 (Encode.Halftone.gridValues p pats.length vals)
    (Spec.Bitmap.new p.width p.height p.defPixel)).getD (Spec.Bitmap.new 0 0 false)

/-- A random halftone region header and grid values for the region `ri` and the dictionary
`pd`/`pats` (module doc). -/
def genHalftone (ri : RegionInfo) (pd : PatternDictHeader) (pats : List Spec.Bitmap) :
    Gen (HalftoneHeader × List (List Nat)) := do
  let mmr ← coin 1 3
  let template ← if mmr then pure 0 else below 4
  let enableSkip ← if mmr then pure false else coin 1 2
  let combOp ← pick [CombOp.or, .and, .xor, .xnor, .replace]
  let defPixel ← coin 1 8
  let gw := 1 + (← below (if 128 < pd.width then 4 else 12))
  let gh := 1 + (← below 12)
  let gx ← irange (-2048) 2048
  let gy ← irange (-2048) 2048
  let (vx, vy) ← if ← coin 1 2 then pure (256 * pd.width, 0)
    else pure (← below (256 * (pd.width + 2) + 1), ← below 1024)
  let hd : HalftoneHeader :=
    { region := ri, flags := { mmr, template, enableSkip, combOp, defPixel },
      gridWidth := gw, gridHeight := gh, gridX := gx, gridY := gy, vecX := vx, vecY := vy }
  let p := Spec.Halftone.Params.ofHeader hd pd
  let vals ← if ← coin 1 2 then
      pure (Encode.Halftone.halftoneOf p pats (← genBitmap ri.width ri.height))
    else (List.range gh).mapM fun _ => (List.range gw).mapM fun _ => below pats.length
  return (hd, vals)

/-- A random region geometry on a `pw × ph` page with operator `op`. -/
def genRegion (pw ph : Nat) (op : CombOp) : Gen RegionInfo := do
  return { width := 1 + (← below 48), height := 1 + (← below 40), x := ← below (pw + 4),
           y := ← below (ph + 4), op }

/-- A random generic region header (MQ templates 0–3, or MMR one time in three). -/
def genGeneric (ri : RegionInfo) : Gen GenericRegionHeader := do
  if ← coin 1 3 then return mmrHeader ri
  let t ← below 4
  let tmpl : Spec.Generic.Template := match t with | 0 => .t0 | 1 => .t1 | 2 => .t2 | _ => .t3
  let ats ← genGenericATs tmpl.nominalAT
  return { region := ri, flags := { mmr := false, template := t, tpgdon := ← coin 1 2,
                                    ext := false }, atPixels := ats }

/-- Generates one page (number `pno`) using the global dictionary `glob`: its segments go into
the builder; returns the expected page. -/
def genPage (s : St) (pno : Nat) (glob : Option Dict) : Gen (St × Spec.Bitmap) := do
  let pw := 1 + (← below 64)
  let ph := 1 + (← below 48)
  let pageDef ← coin 1 3
  let defOp ← pick [CombOp.or, .and, .xor, .xnor]
  let override ← coin 1 2
  let striped ← coin 1 4
  let info : PageInfo :=
    { width := pw, height := ph, xRes := 0, yRes := 0,
      flags := { lossless := false, refinements := true, defaultPixel := pageDef,
                 defaultOp := defOp, auxBuffers := false, opOverride := override },
      striped, maxStripe := if striped then ph else 0 }
  let mut s := s
  let (_, b) := s.b.add .pageInfo pno (pageInfoData info)
  s := { s with b }
  let mut dicts : List Dict := glob.toList
  if glob.isNone || (← coin 1 2) then
    let (s', d) ← s.addDict pno
    s := s'
    dicts := dicts ++ [d]
  let mut page := Spec.Bitmap.new pw ph pageDef
  let n ← irange 1 3
  for _ in [0:n.toNat] do
    let op ← if override then pick [CombOp.or, .and, .xor, .xnor, .replace] else pure defOp
    let ri ← genRegion pw ph op
    if ← coin 1 8 then
      let hd ← genGeneric ri
      let bm ← genBitmap ri.width ri.height
      let (_, b) := s.b.add (← pick [SegmentType.immediateGeneric, .immediateLosslessGeneric])
        pno (genericData hd bm)
      s := { s with b, items := s.items.push (.other (.generic hd bm)) }
      page := Spec.Bitmap.combine page bm ri.x ri.y op
      continue
    let (dno, pd, pats) ← pick dicts
    let (hd, vals) ← genHalftone ri pd pats
    let region := render hd pd pats vals
    let data := Encode.Halftone.halftoneData hd pd pats vals
    s := { s with items := s.items.push (.halftone hd pd pats vals region) }
    if hd.flags.defPixel then s := s.noJbig2dec defPix
    if ← coin 1 8 then
      -- intermediate halftone region (20), refined by 42/43
      let (n20, b) := s.b.add .intermediateHalftone pno data (refs := [dno])
        (retainSelf := true) (retainRefs := [true])
      s := { s with b }
      s := s.noJbig2dec nyi20
      let hr ← genRefineHeader ri
      let nb ← mutate region
      let ty ← pick [SegmentType.immediateRefine, .immediateLosslessRefine]
      let (_, b) := s.b.add ty pno (refineData hr region nb) (refs := [n20])
      s := { s with b, items := s.items.push (.other (.refine hr region nb (← irange (-3) 3)
        (← irange (-3) 3))) }
      page := Spec.Bitmap.combine page nb ri.x ri.y op
    else
      let ty ← pick [SegmentType.immediateHalftone, .immediateLosslessHalftone]
      let (_, b) := s.b.add ty pno data (refs := [dno]) (retainRefs := [true])
      s := { s with b }
      page := Spec.Bitmap.combine page region ri.x ri.y op
  if striped then
    let (_, b) := s.b.add .endOfStripe pno (endOfStripeData (ph - 1))
    s := { s with b }
  let (_, b) := s.b.add .endOfPage pno []
  return ({ s with b }, page)

/-- Generates one file (module doc). -/
def genCase : Gen Case := do
  let nPages := if ← coin 1 4 then 2 else 1
  let mut s : St := {}
  let mut glob : Option Dict := none
  if ← coin 1 3 then
    let (s', d) ← s.addDict 0
    s := s'
    glob := some d
  let mut pages : Array Spec.Bitmap := #[]
  for i in [0:nPages] do
    let (s', p) ← genPage s (i + 1) glob
    s := s'
    pages := pages.push p
  let (_, b) := s.b.add .endOfFile 0 []
  let random ← coin 1 4
  return { file := b.file nPages random, pages := pages.toList, items := s.items.toList,
           skip := s.skip }

/-! ## Checks -/

/-- A short description of a pattern dictionary. -/
def dictDesc (hd : PatternDictHeader) : String :=
  s!"pattern dictionary (MMR {hd.mmr}, template {hd.template}, {hd.width}×{hd.height}, \
    {hd.grayMax + 1} patterns)"

/-- A short description of a halftone region. -/
def htDesc (hd : HalftoneHeader) (pd : PatternDictHeader) : String :=
  let f := hd.flags
  s!"halftone region ({hd.region.width}×{hd.region.height}, MMR {f.mmr}, template \
    {f.template}, skip {f.enableSkip}, HCOMBOP {f.combOp.toNat}, HDEFPIXEL {f.defPixel}, grid \
    {hd.gridWidth}×{hd.gridHeight} at ({hd.gridX}, {hd.gridY}) vector ({hd.vecX}, {hd.vecY}); \
    {dictDesc pd})"

/-- Check 2 on one segment: `none` when it passes, else what failed. -/
def checkItem : Item → Option String
  | .dict hd pats =>
    let p := Spec.PatternDict.Params.ofHeader hd
    let spec := Spec.PatternDict.decode p (Encode.Halftone.encodePatternDict p pats) == some pats
    let fast := match decodePatternDictSegment Limits.default
        (Reader.ofByteArray (pack (Encode.Halftone.patternDictData hd pats))) with
      | .ok d => d.header == hd && d.patterns.toList.map Bitmap.toSpec == pats
      | .error _ => false
    if spec && fast then none else some s!"{dictDesc hd}: spec {spec}, fast {fast}"
  | .halftone hd pd pats vals region =>
    let p := Spec.Halftone.Params.ofHeader hd pd
    let spec := Spec.Halftone.decode p pats (Encode.Halftone.encodeHalftone p pats vals) ==
      some region
    let dict : PatternDictionary := { header := pd, patterns := (pats.map ofSpec).toArray }
    let fast := match decodeHalftoneSegment Limits.default
        (Reader.ofByteArray (pack (Encode.Halftone.halftoneData hd pd pats vals))) dict with
      | .ok (ri, b) => ri == hd.region && b.toSpec == region
      | .error _ => false
    if spec && fast then none else some s!"{htDesc hd pd}: spec {spec}, fast {fast}"
  | .other it => Generated.checkItem it

/-- Check 1: `decodeFile` returns the expected pages. -/
def checkFile (c : Case) : Except String (Array Page) :=
  match decodeFile Limits.default c.file with
  | .error e => .error s!"decodeFile fails: {errorLine e}"
  | .ok pages =>
    if pages.size != c.pages.length then .error s!"{pages.size} pages, {c.pages.length} expected"
    else if (pages.toList.zip c.pages).all (fun (p, e) => p.bitmap.toSpec == e) then .ok pages
    else .error "a page differs from the composed reference page"

/-- A file name `genht-NNNN.jb2`. -/
def fileName (i : Nat) : String :=
  let s := toString i
  "genht-" ++ "".pushn '0' (4 - s.length) ++ s ++ ".jb2"

/-- Coverage counters. -/
structure Stats where
  /-- Pattern dictionaries: arithmetic, MMR. -/
  dictA : Nat := 0
  /-- See `dictA`. -/
  dictM : Nat := 0
  /-- Dictionaries with HDPW > 128, with one pattern, with more than 32 patterns. -/
  wide : Nat := 0
  /-- See `wide`. -/
  single : Nat := 0
  /-- See `wide`. -/
  many : Nat := 0
  /-- Arithmetic dictionaries per HDTEMPLATE 0–3. -/
  dictT : Array Nat := #[0, 0, 0, 0]
  /-- Halftone regions: arithmetic, MMR. -/
  htA : Nat := 0
  /-- See `htA`. -/
  htM : Nat := 0
  /-- Arithmetic regions per HTEMPLATE 0–3. -/
  htT : Array Nat := #[0, 0, 0, 0]
  /-- Regions with HENABLESKIP, with a rotated grid, with HDEFPIXEL = 1. -/
  skip : Nat := 0
  /-- See `skip`. -/
  rotated : Nat := 0
  /-- See `skip`. -/
  defPix : Nat := 0
  /-- Regions per HCOMBOP 0–4. -/
  ops : Array Nat := #[0, 0, 0, 0, 0]
  /-- Generic and refinement regions. -/
  others : Nat := 0

/-- Counts one item. -/
def Stats.add (st : Stats) : Item → Stats
  | .dict hd pats =>
    { st with dictA := st.dictA + (!hd.mmr).toNat, dictM := st.dictM + hd.mmr.toNat,
              wide := st.wide + (decide (128 < hd.width)).toNat,
              single := st.single + (pats.length == 1).toNat,
              many := st.many + (decide (32 < pats.length)).toNat,
              dictT := if hd.mmr then st.dictT else st.dictT.modify hd.template (· + 1) }
  | .halftone hd _ _ _ _ =>
    let f := hd.flags
    { st with htA := st.htA + (!f.mmr).toNat, htM := st.htM + f.mmr.toNat,
              htT := if f.mmr then st.htT else st.htT.modify f.template (· + 1),
              skip := st.skip + f.enableSkip.toNat, rotated := st.rotated + (hd.vecY != 0).toNat,
              defPix := st.defPix + f.defPixel.toNat,
              ops := st.ops.modify f.combOp.toNat (· + 1) }
  | .other _ => { st with others := st.others + 1 }

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let count ← envNat "JBIG2_GENERATED_HALFTONE_CASES" 10
  let seed ← envNat "JBIG2_GENERATED_HALFTONE_SEED" 1
  let dir ← IO.getEnv "JBIG2_GENERATED_HALFTONE_DIR"
  if let some d := dir then IO.FS.createDirAll d
  let tool ← haveJbig2dec
  let mut st : UInt64 := UInt64.ofNat ((seed + 1) * 0x9E3779B97F4A7C15 % 2 ^ 64)
  if st == 0 then st := 1
  let mut f := 0
  let mut stats : Stats := {}
  let mut nSame := 0
  let mut skips : List (String × Nat) := []
  let mut manifest := ""
  for i in [0:count] do
    let (c, st') := genCase.run st
    st := st'
    for it in c.items do
      stats := stats.add it
      if let some why := checkItem it then
        f := f + (← expect s!"generated halftone case {i} (seed {seed}): {why}" false)
    let pages? := checkFile c
    let hash := match pages? with
      | .ok pages => sha1 (rasters pages)
      | .error _ => "error"
    if let .error why := pages? then
      f := f + (← expect s!"generated halftone case {i} (seed {seed}): {why}" false)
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
        f := f + (← expect s!"generated halftone case {i} (seed {seed}): jbig2dec differs" false)
      | none => f := f + (← expect s!"generated halftone case {i}: jbig2dec could not be run" false)
    | [], .error _ => pure ()
  if let some d := dir then
    IO.FS.writeFile (System.FilePath.mk d / "manifest.tsv") manifest
  let jb := if tool then
      s!"jbig2dec: {nSame} identical, skipped {skips.map fun (r, k) => s!"{k} × {r}"}"
    else "jbig2dec not installed, comparison skipped"
  IO.println s!"  generated halftone: {count} files (seed {seed}); pattern dictionaries \
    {stats.dictA} arithmetic (templates {stats.dictT}) + {stats.dictM} MMR ({stats.wide} with \
    HDPW > 128, {stats.single} with one pattern, {stats.many} with > 32 patterns); halftone \
    regions {stats.htA} arithmetic (templates {stats.htT}) + {stats.htM} MMR ({stats.skip} \
    with skip, {stats.rotated} rotated grids, {stats.defPix} HDEFPIXEL = 1, HCOMBOP \
    {stats.ops}); {stats.others} generic/refinement regions; {jb}"
  return f

end JBIG2.Tests.GeneratedHalftone
