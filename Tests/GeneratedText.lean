import JBIG2.Decode
import JBIG2.TextSegment
import JBIG2Spec.CombineEquiv
import JBIG2Encode.File
import JBIG2Encode.SymbolDict
import JBIG2Encode.Text
import Tests.Generated

/-!
# Generated streams: random symbol dictionary and text region files (Plan.md §8; task 5.9)

A seeded random generator writes JBIG2 files made of symbol dictionaries (type 0) and text
regions (types 6, 7) with the reference encoders of tasks 5.5a/5.5b (`JBIG2Encode/Text.lean`,
`JBIG2Encode/SymbolDict.lean`) and the file writer of task 4.8 (`JBIG2Encode/File.lean`), and
checks them three ways. This is the Phase 5 exit's "tested against the spec" evidence (M5)
for the paths C9 does not cover: refinement and aggregate symbols, refined instances,
Huffman coding (standard and user tables, the symbol ID table of 7.4.3.1.7).

1. **Whole file.** `JBIG2.decodeFile` returns exactly the pages the generator composed: a
   page of the default pixel, each text region's `Encode.Text.compose` (the specification's
   own placement step) combined with `Spec.Bitmap.combine` — so the control procedure, the
   store of dictionaries and code tables (global and page-associated), input symbols, the
   Huffman table selection (7.4.2.1.6, 7.4.3.1.6) and the symbol ID table are exercised.
2. **Per segment, spec = fast = encoded.** Every dictionary: `Spec.SymbolDict.decodeArithFresh`
   (or `decodeHuffman` with the selected coded tables) returns the plan's result
   (`Encode.SymbolDict.result`: exported and new symbols, sizes), and the fast
   `decodeSymbolSegment` on the segment data with its referred inputs exports the same symbols
   (`Bitmap.toSpec`). Every text region: `Spec.Text.decodeArithFresh` (or `decodeHuffman`)
   and the fast `decodeTextSegment` both return the composed region (and the region
   information).
3. **jbig2dec** (when `jbig2dec --version` runs): each file without a known jbig2dec 0.20 gap
   is decoded with `jbig2dec -t pbm -o` and compared byte for byte with our pages.

## The generator

Per file 1–2 pages (random access one time in four). Each page (`1…64 × 1…48`, random
default pixel and operator, "operator overridden" one time in two, striped one time in four):

* **Dictionary A** (no inputs; global, page 0, one time in four on page 1): arithmetic or
  Huffman; 1–3 height classes of 1–4 direct symbols (`1…10 × 1…12`; heights increasing, or
  in any order one time in three (arithmetic) / four (Huffman), giving negative HCDH; widths in
  any order with arithmetic coding, increasing with Huffman one time in four out of order);
  SDTEMPLATE 0–3 with nominal or random admissible AT pixels; Huffman: collective bitmaps
  uncompressed or MMR. Export flags random, at least one set.
* **Dictionary B** (one time in two), whose input symbols are the exports of an earlier
  dictionary (A or a global one): SDREFAGG = 1 two times in three — every new symbol is a
  one-instance refinement of an input or earlier symbol (`Coding.refine`, RDX/RDY in
  −2…2, SDRTEMPLATE 0/1, nominal or random refinement AT) or an aggregate of 2–3 instances
  (a `Text.planOf` plan under Table 17's parameters, sometimes with refined instances, its
  bitmap the composition); else direct symbols as A. The export flags range over inputs and
  new symbols (re-export).
* **Text regions** (1–2) placing the symbols of 1–2 of the page's dictionaries (in random
  reference order: SBSYMS is their concatenation): `1…48 × 1…32` at `(0…pw+3, 0…ph+3)`,
  1–8 instances at random positions (clipped), every REFCORNER, TRANSPOSED, SBCOMBOP,
  SBDEFPIXEL, SBDSOFFSET (0 one time in two, else −16…15), LOGSBSTRIPS 0–3; SBREFINE one time
  in two with refined instances (RDW/RDH −1…1, RDX/RDY −2…2, SBRTEMPLATE 0/1); the plan from
  `Encode.Text.planOf`, with the initial DT shifted (STRIPT unchanged).
* **Huffman tables.** Each selector takes a standard table or (one time in three for a
  dictionary, one in six for a text region) a random user table (`Tests.Generated.genUserTable`,
  with HTOOB where the value set needs OOB: SBHUFFDS, SDHUFFDW), written as a code table
  segment (53) and referred in selector order. Stress cases draw AGGINST and refinement
  selectors even without SDREFAGG or SBREFINE. The parallel selector checks use the same
  draws but replace inactive choices by selector zero before writing tables and references
  (7.4.2.1.1, 7.4.3.1.2). Only stress cases go to the optional directory and external tool.
  When a plan's values do not fit the drawn tables, another draw is tried, then standard
  tables only, then wide user tables covering the signed 32-bit domain.
* **Symbol ID table** (7.4.3.1.7): code lengths from a random full binary tree (a degenerate
  one time in eight; lengths ≤ 31), unused symbols sometimes length 0 (no code); coded with
  RUNCODE0–31 literals and, at random when they apply, RUNCODE32 (repeat the previous length
  3–6 times), RUNCODE33 (3–10 zeros), RUNCODE34 (11–138 zeros); the run codes' own lengths
  from another random tree.

A generated dictionary or region the encoders cannot code (an invalid arithmetic plan, or no
table draw codes it) is dropped and counted.

**Not generated:** bitmap coding contexts used/retained (7.4.2.2 steps 3, 7; jbig2dec does
not implement them), intermediate text regions (type 4), dictionaries with more than one
referred dictionary.

## Environment

* `JBIG2_GENERATED_TEXT_CASES` — number of files (default 10); `JBIG2_GENERATED_TEXT_SEED` —
  seed (default 1).
* `JBIG2_GENERATED_TEXT_DIR` — when set, every file is also written there as
  `gentext-NNNN.jb2` with `manifest.tsv` (name, the SHA-1 of our pages as `jbig2dec --hash`
  prints it, `-` or the jbig2dec gap), the format of `scripts/diff-generated.py`.

## jbig2dec 0.20 gaps (skipped, counted per first reason)

Read in jbig2dec 0.20's `jbig2_text.c`, `jbig2_symbol_dict.c`, `jbig2_huffman.c`,
`jbig2_refinement.c` (each confirmed by a failing generated file before the skip was added):

* **Huffman-coded refinement** (`huffRefine`) — a refinement symbol or refined aggregate
  instance in a Huffman dictionary, a refined instance in a Huffman text region: jbig2dec
  decodes the refinement with an MQ decoder started at the beginning of the region data, not
  on the BMSIZE bytes (Gotchas 5.6); when it agrees, it is by accident (about one file in
  four such files did).
* **SBRAT of a Huffman text region** (`huffSbrat`): jbig2dec reads the refinement AT pixels
  only when SBHUFF = 0, so a Huffman region with SBREFINE = 1 and SBRTEMPLATE = 0 is
  misparsed from SBNUMINSTANCES on (`parseTextRegionHeader` reads them whatever SBHUFF is).
* **Aggregates in a Huffman dictionary** (`huffAggregate`): jbig2dec decodes the aggregate's
  text region as a Huffman text region segment, reading a symbol ID table (7.4.3.1.7) from the
  dictionary data instead of the uniform symbol ID codes of a dictionary's aggregates
  (`Spec.SymbolDict.aggTables`).
* **Refined aggregate instance with SDRTEMPLATE = 0** (`aggSdrat`): jbig2dec zeroes the
  aggregate's text region parameters and never copies SDRAT into SBRAT, so the refinement
  stops with "adaptive template pixel is out of field" (A1 = (0, 0)).
* **Symbol ID code longer than 16 bits** (`longCode`): jbig2dec's table builder has a
  2^16-entry lookup table (`LOG_TABLE_SIZE_MAX`) and a negative shift for longer prefixes
  ("ran off the end of the entries table").
* **More than 4 referred-to segments** (`manyRefs`): jbig2dec decodes nothing (Gotchas 5.6).
* **Code table lines ending on a byte boundary** (Gotchas 4.8, `Tests.Generated.tableEnd`);
  generated one time in eight only.
-/

namespace JBIG2.Tests.GeneratedText

open JBIG2 JBIG2.Encode.File JBIG2.Tests.Decode
open JBIG2.Tests.Generated (Gen below irange coin pick shuffle genBitmap mutate ofSpec
  genGenericAT genGenericATs genDepths genUserTable envNat jbig2decAgrees tableEnd)

/-! ## Small helpers -/

/-- `v` as `n` bits, MSB first. -/
def natBits (n v : Nat) : List Bool := (List.range n).reverse.map fun i => v / 2 ^ i % 2 == 1

/-- The generic template of a code 0–3. -/
def templateOf : Nat → Spec.Generic.Template
  | 0 => .t0
  | 1 => .t1
  | 2 => .t2
  | _ => .t3

/-- Refinement AT pixels for SBRTEMPLATE/SDRTEMPLATE `rt`: none for 1; for 0 the nominal
ones half the time, else A1 admissible and A2 anywhere in −8…8. -/
def genRefineATs (rt : Nat) : Gen (List ATPixel) := do
  if rt != 0 then return []
  if ← coin 1 2 then return [⟨-1, -1⟩, ⟨-1, -1⟩]
  let a1 ← genGenericAT
  return [a1, ⟨← irange (-8) 8, ← irange (-8) 8⟩]

/-- Standard table B.`n` as a coded table (B.15 for any other `n`). -/
def stdCoded : Nat → Spec.Huffman.CodedTable
  | 1 => Spec.Huffman.codedB1
  | 2 => Spec.Huffman.codedB2
  | 3 => Spec.Huffman.codedB3
  | 4 => Spec.Huffman.codedB4
  | 5 => Spec.Huffman.codedB5
  | 6 => Spec.Huffman.codedB6
  | 7 => Spec.Huffman.codedB7
  | 8 => Spec.Huffman.codedB8
  | 9 => Spec.Huffman.codedB9
  | 10 => Spec.Huffman.codedB10
  | 11 => Spec.Huffman.codedB11
  | 12 => Spec.Huffman.codedB12
  | 13 => Spec.Huffman.codedB13
  | 14 => Spec.Huffman.codedB14
  | _ => Spec.Huffman.codedB15

/-- The coded table of a user table (B.3). -/
def userCoded (u : UserTable) : Spec.Huffman.CodedTable :=
  (Spec.Huffman.assignCodes u.toTable).getD []

/-- A user table that codes every signed 32-bit integer (and OOB when `oob`): lines `−32…−1`, `0…31`
(2-bit prefixes), lower and upper lines; Kraft sum 1. -/
def wideTable (oob : Bool) : UserTable :=
  { header := { oob, prefixSize := 3, rangeSize := 3, low := -32, high := 32 },
    lines := [(2, 5), (2, 5)], lowerPref := 2, upperPref := if oob then 3 else 2, oobPref := 3 }

/-- The lines of a user table end exactly on a byte boundary (a jbig2dec 0.20 gap,
`Tests.Generated.tableEnd`). -/
def endsOnByte (u : UserTable) : Bool :=
  (serUserLines u.header u.normals u.lowerPref u.upperPref u.oobPref).length % 8 == 0

/-- A random user table with the given HTOOB (lines ending on a byte boundary only one time
in eight) (`wideTable` after a few misses). -/
def genTable (oob : Bool) : Gen UserTable := do
  for _ in [0:16] do
    let u ← genUserTable
    if u.header.oob == oob && (!endsOnByte u || (← coin 1 8)) then return u
  return wideTable oob

/-- A table choice: standard table B.`n` or a user table. -/
inductive Choice where
  /-- Standard table B.`n`. -/
  | std (n : Nat)
  /-- A user table (a code table segment). -/
  | user (u : UserTable)

/-- The coded table of a choice. -/
def Choice.coded : Choice → Spec.Huffman.CodedTable
  | .std n => stdCoded n
  | .user u => userCoded u

/-- The user table of a choice, if any. -/
def Choice.user? : Choice → Option UserTable
  | .std _ => none
  | .user u => some u

/-- One Huffman selector: `(selector code, choice)`. Mode 0: a user table with probability
`1/userDen`, else a random standard one of `stds` (`(code, B number)`); mode 1: standard
only; mode 2: `wideTable`. -/
def sel (mode userDen : Nat) (stds : List (Nat × Nat)) (userCode : Nat) (oob : Bool) :
    Gen (Nat × Choice) := do
  if mode == 2 then return (userCode, .user (wideTable oob))
  if mode == 0 && (← coin 1 userDen) then return (userCode, .user (← genTable oob))
  let (c, n) ← pick stds
  return (c, .std n)

/-! ## Plans -/

/-- Adds `d` to the initial DT and to the first strip's DT: STRIPT = −d · SBSTRIPS before
the first strip and the same value as before after it. `d` is random in −2…2, or (Huffman,
whose DT tables may lack 0 and negatives) the smallest `d ≥ 1` making both ≥ 1, plus 0 or
1. -/
def shiftPlan (huff : Bool) (plan : Encode.Text.Plan) : Gen Encode.Text.Plan := do
  match plan.strips with
  | [] => return plan
  | s0 :: rest =>
    let d ← if huff then do pure (max 1 (1 - s0.dt) + ((← below 2) : Int)) else irange (-2) 2
    return { dt0 := plan.dt0 + d, strips := { s0 with dt := s0.dt + d } :: rest }

/-- Refines an instance one time in three: RDW/RDH in −1…1 (refined sides ≥ 1 unless the
symbol's is 0), RDX/RDY in −2…2, the refined bitmap a mutation of the symbol cut/extended to
the refined size. -/
def refineInst (p : Spec.Text.Params) (i : Encode.Text.Inst) : Gen Encode.Text.Inst := do
  if !(← coin 1 3) then return i
  let sym := Encode.Text.symbolOf p i.id
  let rdw ← irange (-1) 1
  let rdh ← irange (-1) 1
  let rdw := if (sym.width : Int) + rdw < 1 then 0 else rdw
  let rdh := if (sym.height : Int) + rdh < 1 then 0 else rdh
  let w := ((sym.width : Int) + rdw).toNat
  let h := ((sym.height : Int) + rdh).toNat
  let bm ← mutate (Spec.Bitmap.ofFn w h fun x y => sym.get x y)
  let rdx ← irange (-2) 2
  let rdy ← irange (-2) 2
  return { i with refinement := some { rdw, rdh, rdx, rdy, bitmap := bm } }

/-- `refineInst` on every instance. -/
def refinePlan (p : Spec.Text.Params) (plan : Encode.Text.Plan) : Gen Encode.Text.Plan := do
  let strips ← plan.strips.mapM fun sp => do
    return { sp with insts := ← sp.insts.mapM (refineInst p) }
  return { plan with strips }

/-- Whether a plan has a refined instance. -/
def planRefined (plan : Encode.Text.Plan) : Bool :=
  plan.strips.any fun sp => sp.insts.any (·.refinement.isSome)

/-! ## Symbol dictionaries -/

/-- A generated symbol dictionary segment. -/
structure DictGen where
  /-- The data header. -/
  hd : SymbolDictHeader
  /-- The decoding parameters (fitted to the plan). -/
  p : Spec.SymbolDict.Params
  /-- The plan. -/
  plan : Encode.SymbolDict.Plan
  /-- The user tables, in selector order. -/
  users : List UserTable
  /-- The coded tables (Huffman), `none` for arithmetic coding. -/
  tb : Option Spec.SymbolDict.HuffTables
  /-- The coded data after the header. -/
  coded : List UInt8
  /-- A refinement is coded (refinement symbol or refined aggregate instance). -/
  refined : Bool
  /-- Number of aggregate symbols. -/
  aggregates : Nat
  /-- An aggregate symbol has a refined instance. -/
  aggRefined : Bool

/-- The segment data. -/
def DictGen.data (g : DictGen) : List UInt8 := Encode.serSymbolDictHeader g.hd ++ g.coded

/-- The exported symbols. -/
def DictGen.exported (g : DictGen) : List Spec.Bitmap := Encode.SymbolDict.exported g.p g.plan

/-- The heights and widths of the height classes (module doc). -/
def genShape (huff : Bool) : Gen (List (Nat × List Nat)) := do
  let nc ← irange 1 3
  let mut hs : List Nat := []
  for _ in [0:nc.toNat] do
    let h := (← irange 1 12).toNat
    if !hs.contains h then hs := hs ++ [h]
  let anyOrder ← coin 1 (if huff then 4 else 3)
  let hs2 := if anyOrder then hs else hs.mergeSort (· ≤ ·)
  hs2.mapM fun h => do
    let k ← irange 1 4
    let ws ← (List.range k.toNat).mapM fun _ => do return (← irange 1 10).toNat
    let sorted := huff && !(← coin 1 4)
    return (h, if sorted then ws.mergeSort (· ≤ ·) else ws)

/-- An aggregate `w × h` symbol of 2–3 instances of `prior` (module doc): its plan and
bitmap, `none` if the plan is not valid. -/
def genAggregate (p : Spec.SymbolDict.Params) (w h : Nat) (prior : List Spec.Bitmap)
    (huff : Bool) : Gen (Option (Encode.Text.Plan × Spec.Bitmap)) := do
  let n := (← irange 2 3).toNat
  let placed ← (List.range n).mapM fun _ => do
    return (← below prior.length, ← irange (-2) (w : Int), ← irange (-2) (h : Int))
  let tp := Spec.SymbolDict.aggParams p w h n prior
  let plan ← shiftPlan huff (Encode.Text.planOf tp placed)
  let plan ← if ← coin 1 3 then refinePlan tp plan else pure plan
  if plan.valid tp then return some (plan, Encode.Text.compose tp plan) else return none

/-- A new `w × h` symbol over the symbols `prior` (module doc); whether it codes a
refinement; for an aggregate, whether an instance is refined. -/
def genSym (p : Spec.SymbolDict.Params) (w h : Nat) (prior : List Spec.Bitmap) (huff : Bool) :
    Gen (Encode.SymbolDict.Sym × Bool × Option Bool) := do
  if !p.refAgg || prior.isEmpty then
    return ({ bitmap := ← genBitmap w h }, false, none)
  if ← coin 1 2 then
    match ← genAggregate p w h prior huff with
    | some (plan, b) =>
      return ({ bitmap := b, coding := .aggregate plan }, planRefined plan, some (planRefined plan))
    | none => pure ()
  let id ← below prior.length
  let ref := prior.getD id (Spec.Bitmap.new 0 0 false)
  let bm ← mutate (Spec.Bitmap.ofFn w h fun x y => ref.get x y)
  let rdx ← irange (-2) 2
  let rdy ← irange (-2) 2
  return ({ bitmap := bm, coding := .refine id rdx rdy }, true, none)

/-- The tables of a Huffman dictionary (selection order DH, DW, BMSIZE, AGGINST):
`(SDHUFFDH, SDHUFFDW, SDHUFFBMSIZE, SDHUFFAGGINST, user tables, coded tables)`. -/
def genDictTables (mode : Nat) (allowAgg : Bool := true) :
    Gen (Nat × Nat × Bool × Bool × List UserTable × Spec.SymbolDict.HuffTables) := do
  let (dh, cdh) ← sel mode 3 [(0, 4), (1, 5)] 3 false
  let (dw, cdw) ← sel mode 3 [(0, 2), (1, 3)] 3 true
  let (bm, cbm) ← sel mode 3 [(0, 1)] 1 false
  let (ag, cag) ← sel mode 3 [(0, 1)] 1 false
  let (ag, cag) := if allowAgg then (ag, cag) else (0, Choice.std 1)
  return (dh, dw, bm == 1, ag == 1, [cdh, cdw, cbm, cag].filterMap Choice.user?,
    { dh := cdh.coded, dw := cdw.coded, bmSize := cbm.coded, aggInst := cag.coded })

/-- A random dictionary over the input symbols `inputs` (module doc); `none` when it cannot
be coded. SDREFAGG = 1 needs input symbols. -/
def genDict (inputs : List Spec.Bitmap) (huff refAgg : Bool)
    (activeOnly : Bool := false) : Gen (Option DictGen) := do
  let t ← if huff then pure 0 else below 4
  let ats ← if huff then pure [] else genGenericATs (templateOf t).nominalAT
  let rt ← if refAgg then below 2 else pure 0
  let rats ← if refAgg then genRefineATs rt else pure []
  let shape ← genShape huff
  let numNew := (shape.map (·.2.length)).sum
  let p0 : Spec.SymbolDict.Params :=
    { huff, refAgg, template := t, atPixels := ats, rTemplate := rt, rAtPixels := rats,
      inputSymbols := inputs, numNewSyms := numNew, numExSyms := 0 }
  let mut prior := inputs
  let mut classes : Array Encode.SymbolDict.HeightClass := #[]
  let mut refined := false
  let mut aggs := 0
  let mut aggRefined := false
  for (h, ws) in shape do
    let mut syms : Array Encode.SymbolDict.Sym := #[]
    for w in ws do
      let (s, r, a) ← genSym p0 w h prior huff
      syms := syms.push s
      prior := prior ++ [s.bitmap]
      refined := refined || r
      if let some ar := a then
        aggs := aggs + 1
        aggRefined := aggRefined || ar
    classes := classes.push { height := h, syms := syms.toList }
  let total := inputs.length + numNew
  let flags ← (List.range total).mapM fun _ => coin 2 3
  let flags := if flags.any id then flags else flags.set (total - 1) true
  let plan : Encode.SymbolDict.Plan := { classes := classes.toList, exportFlags := flags }
  let p := Encode.SymbolDict.Plan.fit p0 plan
  let hd (dh dw : Nat) (bm ag : Bool) : SymbolDictHeader :=
    { flags := { huff, refAgg, huffDH := dh, huffDW := dw, huffBMSize := bm,
                 huffAggInst := ag, ctxUsed := false, ctxRetained := false, template := t,
                 rTemplate := rt },
      atPixels := ats, refAtPixels := rats, numExSyms := p.numExSyms,
      numNewSyms := p.numNewSyms }
  if !huff then
    if !plan.valid p then return none
    return some { hd := hd 0 0 false false, p, plan, users := [], tb := none,
                  coded := Encode.SymbolDict.encodeArithBytes p plan, refined,
                  aggregates := aggs, aggRefined }
  let mmr ← coin 1 2
  for mode in [0, 0, 0, 1, 2] do
    let (dh, dw, bm, ag, users, tb) ← genDictTables mode (!activeOnly || refAgg)
    match Encode.SymbolDict.encodeHuffmanBytes p tb plan mmr with
    | some coded =>
      return some { hd := hd dh dw bm ag, p, plan, users, tb := some tb, coded, refined,
                    aggregates := aggs, aggRefined }
    | none => pure ()
  return none

/-! ## Text regions -/

/-- A generated text region segment. -/
structure TextGen where
  /-- The data header (fixed part). -/
  hd : TextRegionHeader
  /-- The decoding parameters. -/
  p : Spec.Text.Params
  /-- The plan. -/
  plan : Encode.Text.Plan
  /-- The user tables, in selector order. -/
  users : List UserTable
  /-- The coded tables (Huffman), `none` for arithmetic coding. -/
  tb : Option Spec.Text.HuffTables
  /-- The symbol ID table bytes (Huffman; 7.4.3.1.7). -/
  idTable : List UInt8
  /-- The coded region data. -/
  coded : List UInt8
  /-- Run codes used by the symbol ID table. -/
  runCodes : List Nat
  /-- The longest symbol ID code (Huffman; 0 for arithmetic coding). -/
  maxCodeLen : Nat

/-- The segment data. -/
def TextGen.data (g : TextGen) : List UInt8 :=
  Encode.serTextRegionHeader g.hd ++ g.idTable ++ g.coded

/-- The region the plan composes. -/
def TextGen.expected (g : TextGen) : Spec.Bitmap := Encode.Text.compose g.p g.plan

/-- Symbol ID code lengths for `n` symbols (module doc); symbols not in `used` get length 0
one time in two. -/
def genSymLengths (n : Nat) (used : List Nat) : Gen (List Nat) := do
  if n ≤ 1 then return [(← irange 1 3).toNat]
  let ds ← genDepths n (← coin 1 8)
  let ds ← if ← coin 1 2 then pure (ds.mergeSort (· ≤ ·)) else shuffle ds
  let ds := if ds.any (· > 31) then List.replicate n (Spec.SymbolDict.ceilLog2 n) else ds
  ds.zipIdx.mapM fun (d, i) => do
    if !used.contains i && (← coin 1 2) then return 0 else return d

/-- The number of entries of `a` from index `i` equal to `v`. -/
def runOf (a : Array Nat) (i v : Nat) : Nat := Id.run do
  let mut r := 0
  for j in [i:a.size] do
    if a[j]?.getD 0 == v then r := r + 1 else break
  return r

/-- Codes the symbol ID code lengths as `(RUNCODE, extra bits, extra value)` (Table 32),
using runs at random where they apply (module doc). -/
def runCodes (lens : List Nat) : Gen (List (Nat × Nat × Nat)) := do
  let a := lens.toArray
  let mut i := 0
  let mut out : Array (Nat × Nat × Nat) := #[]
  for _ in [0:a.size] do
    if a.size ≤ i then break
    let l := a[i]?.getD 0
    let rp := if i == 0 then 0 else runOf a i (a[i - 1]?.getD 0)
    let rz := if l == 0 then runOf a i 0 else 0
    if 3 ≤ rp && (← coin 2 3) then
      let c := min rp 6
      out := out.push (32, 2, c - 3)
      i := i + c
    else if 11 ≤ rz && (← coin 2 3) then
      let c := min rz 138
      out := out.push (34, 7, c - 11)
      i := i + c
    else if 3 ≤ rz && (← coin 2 3) then
      let c := min rz 10
      out := out.push (33, 3, c - 3)
      i := i + c
    else
      out := out.push (l, 0, 0)
      i := i + 1
  return out.toList

/-- The bits of a symbol ID table (7.4.3.1.7) for the code lengths `lens`, not padded, and
the run codes used; `none` if a run code has no code (cannot happen). -/
def symIdBits (lens : List Nat) : Gen (Option (List Bool) × List Nat) := do
  let runs ← runCodes lens
  let used := (runs.map (·.1)).eraseDups
  let m := used.length
  let ds ← if m ≤ 1 then do pure [(← irange 1 4).toNat] else shuffle (← genDepths m false)
  let ds := if ds.any (· > 15) then List.replicate m (Spec.SymbolDict.ceilLog2 m) else ds
  let rl := (List.range 35).map fun c => ((used.zip ds).lookup c).getD 0
  let rc := (Spec.Huffman.assignCodes (TextSegment.indexLines rl)).getD []
  let head := (rl.map (natBits 4)).flatten
  let body := runs.mapM fun (c, nb, v) =>
    (Encode.Huffman.encode rc (some (c : Int))).map (· ++ natBits nb v)
  return (body.map fun b => head ++ b.flatten, used)

/-- The tables of a Huffman text region (selection order FS, DS, DT, RDW, RDH, RDX, RDY,
RSIZE) with the symbol codes `symCodes`: the Huffman flags, the user tables, the coded
tables. -/
def genTextTables (mode : Nat) (symCodes : Spec.Huffman.CodedTable)
    (allowRefine : Bool := true) :
    Gen (TextHuffFlags × List UserTable × Spec.Text.HuffTables) := do
  let rd := [(0, 14), (1, 15)]
  let (fs, cfs) ← sel mode 6 [(0, 6), (1, 7)] 3 false
  let (ds, cds) ← sel mode 6 [(0, 8), (1, 9), (2, 10)] 3 true
  let (dt, cdt) ← sel mode 6 [(0, 11), (1, 12), (2, 13)] 3 false
  let (rdw, cw) ← sel mode 6 rd 3 false
  let (rdh, ch) ← sel mode 6 rd 3 false
  let (rdx, cx) ← sel mode 6 rd 3 false
  let (rdy, cy) ← sel mode 6 rd 3 false
  let (rsize, crs) ← sel mode 6 [(0, 1)] 1 false
  if !allowRefine then
    return (⟨fs, ds, dt, 0, 0, 0, 0, 0⟩, [cfs, cds, cdt].filterMap Choice.user?,
      { fs := cfs.coded, ds := cds.coded, dt := cdt.coded, rdw := stdCoded 14, rdh := stdCoded 14,
        rdx := stdCoded 14, rdy := stdCoded 14, rsize := stdCoded 1, symCodes })
  return ({ fs, ds, dt, rdw, rdh, rdx, rdy, rsize },
    [cfs, cds, cdt, cw, ch, cx, cy, crs].filterMap Choice.user?,
    { fs := cfs.coded, ds := cds.coded, dt := cdt.coded, rdw := cw.coded, rdh := ch.coded,
      rdx := cx.coded, rdy := cy.coded, rsize := crs.coded, symCodes })

/-- A random text region placing `symbols` on a `pw × ph` page with operator `op` (module
doc); `none` when it cannot be coded. -/
def genText (symbols : List Spec.Bitmap) (pw ph : Nat) (op : CombOp) (huff : Bool)
    (activeOnly : Bool := false) : Gen (Option TextGen) := do
  let n := symbols.length
  let w := (← irange 1 48).toNat
  let h := (← irange 1 32).toNat
  let ri : RegionInfo := { width := w, height := h, x := ← below (pw + 4), y := ← below (ph + 4), op }
  let refine ← coin 1 2
  let rt ← if refine then below 2 else pure 0
  let rats ← if refine then genRefineATs rt else pure []
  let ds ← if ← coin 1 2 then pure 0 else irange (-16) 15
  let fl : TextFlags :=
    { huff, refine, logStrips := ← below 4, refCorner := ← below 4, transposed := ← coin 1 2,
      combOp := ← pick [CombOp.or, .and, .xor, .xnor], defPixel := ← coin 1 4, dsOffset := ds,
      rTemplate := rt }
  let k := (← irange 1 8).toNat
  let placed ← (List.range k).mapM fun _ => do
    return (← below n, ← irange (-3) (w : Int), ← irange (-3) (h : Int))
  let hd0 : TextRegionHeader :=
    { region := ri, flags := fl, huffFlags := none, refAtPixels := rats, numInstances := k }
  let p := Spec.Text.Params.ofHeader hd0 symbols (Spec.SymbolDict.ceilLog2 n)
  let plan ← shiftPlan huff (Encode.Text.planOf p placed)
  let plan ← if refine then refinePlan p plan else pure plan
  if !plan.valid p then return none
  if !huff then
    return some { hd := hd0, p, plan, users := [], tb := none, idTable := [],
                  coded := Encode.Text.encodeArithBytes p plan, runCodes := [],
                  maxCodeLen := 0 }
  let lens ← genSymLengths n (placed.map (·.1))
  let (idBits, used) ← symIdBits lens
  let some idBits := idBits | return none
  let symCodes := (Spec.Huffman.assignCodes (TextSegment.indexLines lens)).getD []
  for mode in [0, 0, 0, 1, 2] do
    let (hf, users, tb) ← genTextTables mode symCodes (!activeOnly || refine)
    match Encode.Text.encodeHuffman p tb plan with
    | some bits =>
      return some { hd := { hd0 with huffFlags := some hf }, p, plan, users, tb := some tb,
                    idTable := Encode.Mmr.packBits idBits, coded := Encode.Mmr.packBits bits,
                    runCodes := used, maxCodeLen := lens.foldl max 0 }
    | none => pure ()
  return none

/-! ## Files -/

/-- What a referred-to segment provides, at the spec level. -/
inductive RefSpec where
  /-- A symbol dictionary exporting these symbols. -/
  | dict (exported : List Spec.Bitmap)
  /-- A code table segment. -/
  | table (u : UserTable)

/-- A segment to check on its own, with what its referred-to segments provide. -/
inductive Item where
  /-- A symbol dictionary. -/
  | dict (g : DictGen) (refs : List RefSpec)
  /-- A text region. -/
  | text (g : TextGen) (refs : List RefSpec)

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
  /-- Dictionaries or regions the encoders could not code (dropped). -/
  dropped : Nat

/-- Reasons for skipping jbig2dec (module doc). -/
def huffRefine : String :=
  "Huffman-coded refinement (jbig2dec uses the segment's arithmetic state)"
/-- See `huffRefine`. -/
def huffSbrat : String :=
  "Huffman text region with SBREFINE = 1, SBRTEMPLATE = 0 (jbig2dec reads SBRAT only with SBHUFF = 0)"
/-- See `huffRefine`. -/
def huffAggregate : String :=
  "aggregate symbol in a Huffman dictionary (jbig2dec reads a symbol ID table for it)"
/-- See `huffRefine`. -/
def aggSdrat : String :=
  "refined aggregate instance with SDRTEMPLATE = 0 (jbig2dec uses SBRAT = 0, 0, 0, 0)"
/-- See `huffRefine`. -/
def longCode : String :=
  "symbol ID code longer than 16 bits (jbig2dec's table builder runs off its table)"
/-- See `huffRefine`. -/
def manyRefs : String := "more than 4 referred-to segments (jbig2dec decodes nothing)"

/-- The state threaded through generation. -/
structure St where
  /-- The file so far. -/
  b : Builder := {}
  /-- Segments to check. -/
  items : Array Item := #[]
  /-- jbig2dec skip reasons. -/
  skip : List String := []
  /-- Dropped dictionaries/regions. -/
  dropped : Nat := 0
  /-- Global dictionaries: segment number and exported symbols. -/
  globals : List (Nat × List Spec.Bitmap) := []

/-- Adds a reason to skip jbig2dec (once). -/
def St.noJbig2dec (s : St) (r : String) : St :=
  if s.skip.contains r then s else { s with skip := s.skip ++ [r] }

/-- Writes user tables as code table segments of page `pno` (retained); their numbers. -/
def St.addTables (s : St) (pno : Nat) (us : List UserTable) : St × List Nat := Id.run do
  let mut s := s
  let mut nums : Array Nat := #[]
  for u in us do
    let (n, b) := s.b.add .tables pno u.data (retainSelf := true)
    s := { s with b }
    nums := nums.push n
    if endsOnByte u then s := s.noJbig2dec tableEnd
  return (s, nums.toList)

/-- Writes a segment of type `ty` and page `pno` referring to the code tables of `users` (new
segments, written first) and to the dictionaries `dicts`, tables first or last at random;
returns its number and the referred list (spec level, in reference order). -/
def St.addWithRefs (s : St) (ty : SegmentType) (pno : Nat) (data : List UInt8)
    (users : List UserTable) (dicts : List (Nat × List Spec.Bitmap)) (retain : Bool) :
    Gen (Nat × St × List RefSpec) := do
  let (s, tnums) := s.addTables pno users
  let tabs := (tnums.zip users).map fun (n, u) => (n, RefSpec.table u)
  let ds := dicts.map fun (n, ex) => (n, RefSpec.dict ex)
  let tabsFirst ← coin 1 2
  let refs : List (Nat × RefSpec) := if tabsFirst then tabs ++ ds else ds ++ tabs
  let (no, b) := s.b.add ty pno data (refs := refs.map (·.1)) (retainSelf := retain)
    (retainRefs := refs.map fun _ => true)
  let s := { s with b }
  let s := if 4 < refs.length then s.noJbig2dec manyRefs else s
  return (no, s, refs.map (·.2))

/-- Generates and writes a dictionary over the dictionary `input` (if any) on page `pno`;
returns its number and exports. -/
def genDictSeg (s : St) (pno : Nat) (input : Option (Nat × List Spec.Bitmap))
    (activeOnly : Bool := false) : Gen (St × Option (Nat × List Spec.Bitmap)) := do
  let huff ← coin 1 2
  let inputs := (input.map (·.2)).getD []
  let refAgg ← if inputs.isEmpty then pure false else coin 2 3
  match ← genDict inputs huff refAgg activeOnly with
  | none => return ({ s with dropped := s.dropped + 1 }, none)
  | some g =>
    let (no, s, refs) ← s.addWithRefs .symbolDict pno g.data g.users input.toList true
    let s := if huff && g.refined then s.noJbig2dec huffRefine else s
    let s := if huff && g.aggregates != 0 then s.noJbig2dec huffAggregate else s
    let s := if g.aggRefined && g.p.rTemplate == 0 then s.noJbig2dec aggSdrat else s
    return ({ s with items := s.items.push (.dict g refs) }, some (no, g.exported))

/-- Generates one page (number `pno`): its segments go into the state; returns the expected
page. -/
def genPage (s : St) (pno : Nat) (activeOnly : Bool := false) : Gen (St × Spec.Bitmap) := do
  let pw := (← irange 1 64).toNat
  let ph := (← irange 1 48).toNat
  let defPix ← coin 1 4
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
  let mut dicts : List (Nat × List Spec.Bitmap) := s.globals
  -- dictionary A (no inputs), global one time in four on page 1
  let global := pno == 1 && (← coin 1 4)
  let (s', a) ← genDictSeg s (if global then 0 else pno) none activeOnly
  s := s'
  if let some d := a then
    dicts := dicts ++ [d]
    if global then s := { s with globals := s.globals ++ [d] }
  -- dictionary B over an earlier dictionary
  if !dicts.isEmpty && (← coin 1 2) then
    let input ← pick dicts
    let (s', bd) ← genDictSeg s pno (some input) activeOnly
    s := s'
    if let some d := bd then dicts := dicts ++ [d]
  -- text regions
  let nt ← irange 1 2
  for _ in [0:nt.toNat] do
    if dicts.isEmpty then break
    let d1 ← pick dicts
    let chosen ← if 2 ≤ dicts.length && (← coin 1 3) then do
        let d2 ← pick (dicts.filter (·.1 != d1.1))
        pure [d1, d2]
      else pure [d1]
    let symbols := chosen.flatMap (·.2)
    let op ← if override then pick [CombOp.or, .and, .xor, .xnor, .replace] else pure defOp
    let huff ← coin 1 2
    match ← genText symbols pw ph op huff activeOnly with
    | none => s := { s with dropped := s.dropped + 1 }
    | some g =>
      let ty ← pick [SegmentType.immediateText, .immediateLosslessText]
      let (_, s', refs) ← s.addWithRefs ty pno g.data g.users chosen false
      s := s'
      if huff && planRefined g.plan then s := s.noJbig2dec huffRefine
      if huff && g.hd.flags.refine && g.hd.flags.rTemplate == 0 then s := s.noJbig2dec huffSbrat
      if 16 < g.maxCodeLen then s := s.noJbig2dec longCode
      s := { s with items := s.items.push (.text g refs) }
      page := Spec.Bitmap.combine page g.expected g.hd.region.x g.hd.region.y op
  if striped then
    let (_, b) := s.b.add .endOfStripe pno (endOfStripeData (ph - 1))
    s := { s with b }
  let (_, b) := s.b.add .endOfPage pno []
  return ({ s with b }, page)

/-- Generates one file (module doc). -/
def genCaseWith (activeOnly : Bool) : Gen Case := do
  let nPages := if ← coin 1 4 then 2 else 1
  let mut s : St := {}
  let mut pages : Array Spec.Bitmap := #[]
  for i in [0:nPages] do
    let (s', p) ← genPage s (i + 1) activeOnly
    s := s'
    pages := pages.push p
  let (_, b) := s.b.add .endOfFile 0 []
  let random ← coin 1 4
  return { file := b.file nPages random, pages := pages.toList, items := s.items.toList,
           skip := s.skip, dropped := s.dropped }

/-- Original stress generator, including inactive nonzero selectors. -/
def genCase : Gen Case := genCaseWith false

/-! ## Checks -/

/-- The fast decoder's view of the referred segments. -/
def fastRefs (rs : List RefSpec) : List Referred :=
  rs.map fun
    | .dict ex => .dict { symbols := (ex.map ofSpec).toArray, contexts := none }
    | .table u =>
      .table (match Huffman.parseCodeTable Limits.default (Reader.ofByteArray (pack u.data)) with
        | .ok (_, ft, _) => ft
        | .error _ => Huffman.FastTable.ofCoded [])

/-- A short description of a dictionary. -/
def DictGen.desc (g : DictGen) : String :=
  s!"dictionary (huff {g.p.huff}, refagg {g.p.refAgg}, template {g.p.template}, rtemplate \
    {g.p.rTemplate}, {g.p.inputSymbols.length} inputs, {g.p.numNewSyms} new, \
    {g.p.numExSyms} exported, {g.aggregates} aggregates)"

/-- A short description of a text region. -/
def TextGen.desc (g : TextGen) : String :=
  let f := g.hd.flags
  s!"text region (huff {f.huff}, refine {f.refine}, corner {f.refCorner}, transposed \
    {f.transposed}, logstrips {f.logStrips}, dsoffset {f.dsOffset}, {g.p.symbols.length} \
    symbols, {g.hd.numInstances} instances)"

/-- B.2.3 applies to every custom table, including the fallback table. -/
private def exactBounds (refs : List RefSpec) : Bool :=
  refs.all fun
    | .dict _ => true
    | .table u => u.exactHigh

/-- Check 2 on one segment: `none` when it passes, else what failed. -/
def checkItem : Item → Option String
  | .dict g refs =>
    if !exactBounds refs then some "dictionary table violates B.2.3" else
    let ex := g.exported
    let res := Encode.SymbolDict.result g.p g.plan
    let spec := match g.tb with
      | none =>
        match Spec.SymbolDict.decodeArithFresh g.p g.coded with
        | some r => r.exported == ex && r.newSymbols == res.newSymbols && r.sizes == res.sizes
        | none => false
      | some tb =>
        match Spec.SymbolDict.decodeHuffman g.p tb (Spec.MQ.bitsOf g.coded)
            (Spec.MQ.freshContexts (Spec.SymbolDict.refineContextCount g.p)) with
        | some (r, _, _) =>
          r.exported == ex && r.newSymbols == res.newSymbols && r.sizes == res.sizes
        | none => false
    let fast := match decodeSymbolSegment Limits.default (Reader.ofByteArray (pack g.data))
        (fastRefs refs) with
      | .ok d => d.symbols.toList.map Bitmap.toSpec == ex
      | .error _ => false
    if spec && fast then none else some s!"{g.desc}: spec {spec}, fast {fast}"
  | .text g refs =>
    if !exactBounds refs then some "text table violates B.2.3" else
    let exp := g.expected
    let spec := match g.tb with
      | none => Spec.Text.decodeArithFresh g.p g.coded == some exp
      | some tb =>
        match Spec.Text.decodeHuffman g.p tb (Spec.MQ.bitsOf g.coded)
            (Spec.MQ.freshContexts (Spec.Text.refineContextCount g.p)) with
        | some (b, _, _) => b == exp
        | none => false
    let fast := match decodeTextSegment Limits.default (Reader.ofByteArray (pack g.data))
        (fastRefs refs) with
      | .ok (ri, b) => ri == g.hd.region && b.toSpec == exp
      | .error _ => false
    if spec && fast then none else some s!"{g.desc}: spec {spec}, fast {fast}"

/-- Check 1: `decodeFile` returns the expected pages. -/
def checkFile (c : Case) : Except String (Array Page) :=
  match decodeFile Limits.default c.file with
  | .error e => .error s!"decodeFile fails: {errorLine e}"
  | .ok pages =>
    if pages.size != c.pages.length then .error s!"{pages.size} pages, {c.pages.length} expected"
    else if (pages.toList.zip c.pages).all (fun (p, e) => p.bitmap.toSpec == e) then .ok pages
    else .error "a page differs from the composed reference page"

/-- Check 7.4.2.1.6 and 7.4.3.1.6 against the actual referred list. Only slot 1
(DW or DS) requires OOB. The header and assigned codes must agree. -/
private def tableRefsOk (custom : List Bool) (refs : List RefSpec) : Bool :=
  let slots := custom.zipIdx.filterMap fun (used, i) => if used then some i else none
  let users := refs.filterMap fun
    | .table u => some u
    | .dict _ => none
  slots.length == users.length && (slots.zip users).all fun (i, u) =>
    u.fieldsOk && u.chainOk && u.exactHigh && (Spec.Huffman.assignCodes u.toTable).isSome &&
      u.header.oob == (i == 1) && (Encode.Huffman.encode (userCoded u) none).isSome == (i == 1)

/-- Independent selector masks for the active-only branch. -/
private def selectorsOk : Item → Bool
  | .dict g refs =>
    let f := g.hd.flags
    (f.huff || f.encode &&& 0xfc == 0) && (f.refAgg || !f.huffAggInst) &&
      tableRefsOk [f.huffDH == 3, f.huffDW == 3, f.huffBMSize, f.huffAggInst] refs
  | .text g refs =>
    match g.hd.huffFlags with
    | none => !g.hd.flags.huff && tableRefsOk [] refs
    | some f =>
      g.hd.flags.huff && (g.hd.flags.refine || f.encode < 64) &&
        tableRefsOk [f.fs == 3, f.ds == 3, f.dt == 3, f.rdw == 3, f.rdh == 3,
          f.rdx == 3, f.rdy == 3, f.rsize == 1] refs

/-- The two witnesses in docs/audit/huff.md, with the same plans and coded payloads.
Also force the all-custom fallback to exercise all five inactive text selectors. -/
private def selectorSeeds : Bool := Id.run do
  let some d := (genDict [] true false).run' 0 | return false
  let some d' := (genDict [] true false true).run' 0 | return false
  let symbols := [Spec.Bitmap.new 1 1 true]
  let some t := (genText symbols 32 32 .or true).run' 1 | return false
  let some t' := (genText symbols 32 32 .or true true).run' 1 | return false
  let dict := fun (g : DictGen) => Item.dict g (g.users.map RefSpec.table)
  let text := fun (g : TextGen) => Item.text g (.dict symbols :: g.users.map RefSpec.table)
  let (hf, users, _) := (genTextTables 2 [] false).run' 1
  return d.hd.flags.huffAggInst && d.users.length == 4 && d'.users.length == 3 &&
    !t.hd.flags.refine && t.hd.huffFlags.map (·.rdw) == some 3 && t.users.length == 1 &&
    t'.users.isEmpty && d.coded == d'.coded && t.coded == t'.coded && t.idTable == t'.idTable &&
    hf.encode == 63 && users.length == 3 && !selectorsOk (dict d) && !selectorsOk (text t) &&
    selectorsOk (dict d') && selectorsOk (text t') &&
    [dict d, dict d', text t, text t'].all (fun it => (checkItem it).isNone)

/-- Run the selector-conforming twin without advancing the stress generator. -/
private def checkSelectors (seed finalSeed : UInt64) (stress : Case) : Bool := Id.run do
  let (c, nextSeed) := (genCaseWith true).run seed
  unless finalSeed == nextSeed && c.pages == stress.pages && c.dropped == stress.dropped &&
      c.items.length == stress.items.length do return false
  unless c.items.all (fun it => selectorsOk it && (checkItem it).isNone) do return false
  unless (checkFile c).isOk do return false
  let .ok pages := Spec.decodeFile Limits.default c.file | return false
  return pages.toList.map (·.bitmap) == c.pages

/-- A file name `gentext-NNNN.jb2`. -/
def fileName (i : Nat) : String :=
  let s := toString i
  "gentext-" ++ "".pushn '0' (4 - s.length) ++ s ++ ".jb2"

/-- Coverage counters. -/
structure Stats where
  /-- Dictionaries: arithmetic, Huffman. -/
  dictA : Nat := 0
  /-- See `dictA`. -/
  dictH : Nat := 0
  /-- Dictionaries with SDREFAGG = 1 and with input symbols. -/
  refAgg : Nat := 0
  /-- See `refAgg`. -/
  withInputs : Nat := 0
  /-- Aggregate symbols. -/
  aggregates : Nat := 0
  /-- Text regions: arithmetic, Huffman, with refined instances. -/
  textA : Nat := 0
  /-- See `textA`. -/
  textH : Nat := 0
  /-- See `textA`. -/
  textRef : Nat := 0
  /-- User tables. -/
  users : Nat := 0
  /-- Symbol ID tables using RUNCODE32/33/34. -/
  runs : Nat := 0

/-- Counts one item. -/
def Stats.add (st : Stats) : Item → Stats
  | .dict g _ =>
    { st with dictA := st.dictA + (!g.p.huff).toNat, dictH := st.dictH + g.p.huff.toNat,
              refAgg := st.refAgg + g.p.refAgg.toNat,
              withInputs := st.withInputs + (!g.p.inputSymbols.isEmpty).toNat,
              aggregates := st.aggregates + g.aggregates, users := st.users + g.users.length }
  | .text g _ =>
    { st with textA := st.textA + (!g.hd.flags.huff).toNat,
              textH := st.textH + g.hd.flags.huff.toNat,
              textRef := st.textRef + (planRefined g.plan).toNat, users := st.users + g.users.length,
              runs := st.runs + (g.runCodes.any (32 ≤ ·)).toNat }

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let count ← envNat "JBIG2_GENERATED_TEXT_CASES" 10
  let seed ← envNat "JBIG2_GENERATED_TEXT_SEED" 1
  let dir ← IO.getEnv "JBIG2_GENERATED_TEXT_DIR"
  if let some d := dir then IO.FS.createDirAll d
  let tool ← haveJbig2dec
  let mut st : UInt64 := UInt64.ofNat ((seed + 1) * 0x9E3779B97F4A7C15 % 2 ^ 64)
  if st == 0 then st := 1
  let mut f ← expect "generated text selector seeds 0 and 1" selectorSeeds
  let mut stats : Stats := {}
  let mut dropped := 0
  let mut nSame := 0
  let mut skips : List (String × Nat) := []
  let mut manifest := ""
  for i in [0:count] do
    let (c, st') := genCase.run st
    unless checkSelectors st st' c do
      f := f + (← expect s!"generated text case {i} (seed {seed}): active selectors" false)
    st := st'
    dropped := dropped + c.dropped
    for it in c.items do
      stats := stats.add it
      if let some why := checkItem it then
        f := f + (← expect s!"generated text case {i} (seed {seed}): {why}" false)
    let pages? := checkFile c
    let hash := match pages? with
      | .ok pages => sha1 (rasters pages)
      | .error _ => "error"
    if let .error why := pages? then
      f := f + (← expect s!"generated text case {i} (seed {seed}): {why}" false)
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
        f := f + (← expect s!"generated text case {i} (seed {seed}): jbig2dec differs" false)
      | none => f := f + (← expect s!"generated text case {i}: jbig2dec could not be run" false)
    | [], .error _ => pure ()
  if let some d := dir then
    IO.FS.writeFile (System.FilePath.mk d / "manifest.tsv") manifest
  let jb := if tool then
      s!"jbig2dec: {nSame} identical, skipped {skips.map fun (r, k) => s!"{k} × {r}"}"
    else "jbig2dec not installed, comparison skipped"
  IO.println s!"  generated text: {count} files (seed {seed}); dictionaries {stats.dictA} \
    arithmetic + {stats.dictH} Huffman ({stats.withInputs} with inputs, {stats.refAgg} \
    refinement/aggregate, {stats.aggregates} aggregate symbols); text regions {stats.textA} \
    arithmetic + {stats.textH} Huffman ({stats.textRef} with refined instances, {stats.runs} \
    symbol ID tables with run codes); {stats.users} user tables; {dropped} dropped; {jb}"
  return f

end JBIG2.Tests.GeneratedText
