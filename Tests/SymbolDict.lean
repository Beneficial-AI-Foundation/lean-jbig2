import JBIG2.Decode
import JBIG2.SymbolDict
import JBIG2.File
import JBIG2Spec.SymbolDict.Checks
import JBIG2Encode.Huffman
import JBIG2Encode.Mmr
import Tests.Text

/-!
# Tests: fast symbol dictionary decoder = spec (task 5.4)

Plan.md §4 (C9), §5.2, §8; T.88 6.5 (secondary sources only, see `JBIG2Spec/SymbolDict.lean`).

1. **Arithmetic, random data** (`N` cases, `JBIG2_SYMDICT_CASES`, default 120): random
   parameters — SDREFAGG on/off, SDTEMPLATE 0–3 with nominal or random admissible AT pixels
   (sometimes a wrong count: refused), SDRTEMPLATE 0/1 (sometimes 2: refused) with nominal or
   random refinement AT pixels, 0–4 random input symbols, 0–5 new symbols, SDNUMEXSYMS near
   the total — random MQ bytes inside a larger buffer, fresh or random initial contexts in
   the layout of `JBIG2.SymbolDict` (module doc). `SymbolDict.decodeArith` and
   `Spec.SymbolDict.decodeArith` (on the same contexts split into `IntCxs`, `gb`, `gr`) must
   give the same result (`Result.toSpec`: exported, new symbols, sizes), MQ registers and
   pointer, and every context — or both fail. A case is first run with small limits; when a
   symbol exceeds them (`limitExceeded`) it is skipped (the spec would allocate a huge
   bitmap).
2. **Arithmetic, encoded dictionaries** (the encoders of `JBIG2Spec/SymbolDict/Checks.lean`):
   random plans — direct symbols in random height classes (empty classes included), or
   refinements of input/earlier symbols and aggregates of 2–3 instances — with input symbols
   and a random export subset. Fast = spec as in 1, the new symbols are the encoded ones
   (when no aggregate), the exported ones the selected subset; the export indices are
   checked against the plan; then one mutated byte (fast = spec, whatever happens). The
   fixed dictionaries of `Checks.lean` too.
3. **Huffman**: standard tables (DH B.4/B.5, DW B.2/B.3, BMSIZE and AGGINST B.1): random bits
   against `Spec.SymbolDict.decodeHuffman` (result, remaining bits, refinement contexts), and
   encoded plans — collective bitmaps uncompressed or MMR (SDREFAGG = 0), or at most one
   refinement plus aggregates (SDREFAGG = 1) — that must decode back; mutated too.
4. **`decodeRegion`**: limits (new/exported symbols per dictionary, total, symbol side,
   collective size, REFAGGNINST, the dictionary's work Σ w·h against `maxWork`: accepted at
   exactly the work, refused one below), SDHUFF = 1 refused by the arithmetic entry, equality
   with `decodeArith` on fresh contexts.
5. **Corpus** (skipped when `corpus/files` is absent): the five symbol dictionaries of
   `annex-h.jbig2` (segments 0, 2, 9, 16, 17; 17 imports 16's exported symbols), parsed with
   `parseFile`, decoded by `decodeRegion`/`decodeRegionHuffman` and compared with the spec;
   hayro's `malformed_symbol_dictionary_garbage_data.jbig2` (task 6.9) refused by the work
   check (`maxWork` 2²⁶) within 2 s.
-/

namespace JBIG2.Tests.SymbolDict

open JBIG2
open JBIG2.MQ (Dec)
open JBIG2.IntDecode (IAxKind iaidOffset)
open JBIG2.Spec.IntCodeEquiv (IntCxs)
open JBIG2.Tests.Generic (below randBytes randCx randBitmap randAT randATs stateOf regsAgree
  allCxAgree)
open JBIG2.Tests.Text (clog2 flatten isLimit mutate randSymbols randRAT readerOf packBits
  stdCoded)

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL symboldict: {name}"
  return 1

/-- Small limits for screening symbol sizes before running the (limitless) specification. -/
def screenL : Limits :=
  { maxPageSide := 64, maxPageArea := 2048, maxSymbolSide := 64, maxTextInstances := 64 }

/-- Short description for failure reports. -/
def desc (p : SymbolDict.Params) : String :=
  s!"huff={p.huff} refAgg={p.refAgg} t={p.template} ats={p.atPixels.length} " ++
  s!"rt={p.rTemplate} in={p.inputSymbols.size} new={p.numNewSyms} ex={p.numExSyms}"

/-- The spec results agree with the fast ones (`toSpec`). -/
def resultAgrees (r : SymbolDict.Result) (sr : Spec.SymbolDict.Result) : Bool :=
  let t := r.toSpec
  t.exported == sr.exported && t.newSymbols == sr.newSymbols && t.sizes == sr.sizes &&
    r.exportIndices.size == r.exported.size

/-! ## Arithmetic: fast vs spec -/

/-- The spec's integer context lists from the integer part of a packed layout. -/
def specInts (len : Nat) (ints : List Spec.MQ.CxState) : IntCxs :=
  ⟨fun t => (ints.drop t.offset).take 512, (ints.drop iaidOffset).take (2 ^ len)⟩

/-- Outcome of an arithmetic case: `0` agree with a result, `1` both fail, `2` disagree,
`3` skipped (a size over the screening limits). `expected` (new symbols, exported symbols)
is checked when given. -/
def runArith (p : SymbolDict.Params) (data pre cx gb : List UInt8)
    (expected : Option (Option (List Spec.Bitmap) × List Spec.Bitmap)) : Nat :=
  let buf : ByteArray := ⟨(pre ++ data ++ [0x5A, 0xFF]).toArray⟩
  let start := pre.length
  let d0 := Dec.init buf start (start + data.length) ⟨cx.toArray⟩
  let gb0 : ByteArray := ⟨gb.toArray⟩
  let r := SymbolDict.refineContextCount p
  let st := cx.map stateOf
  let spec := fun (_ : Unit) => Spec.SymbolDict.decodeArith p.toSpec (Spec.MQ.initdec data)
    (specInts p.codeLen (st.drop r)) (gb.map stateOf) (st.take r)
  match SymbolDict.decodeArith { p with limits := some screenL } d0 gb0 with
  | .error e => if isLimit e then 3 else
    match spec (), SymbolDict.decodeArith p d0 gb0 with
    | none, .error _ => 1
    | _, _ => 2
  | .ok _ =>
    match SymbolDict.decodeArith p d0 gb0, spec () with
    | .error _, none => 1
    | .ok (res, fs), some (sr, ss) =>
      let exp := match expected with
        | none => true
        | some (nw, ex) => sr.exported == ex && (nw.map (· == sr.newSymbols)).getD true
      if resultAgrees res sr && regsAgree start fs.d ss.mq &&
          allCxAgree fs.d.cx (flatten ss.ints ss.gr) && allCxAgree fs.gb ss.gb && exp
      then 0 else 2
    | _, _ => 2

/-- Random generic AT pixels: nominal most of the time, else random admissible ones (one in
eight with a wrong count). -/
def randGenAT (t : Nat) (s : UInt64) : List ATPixel × UInt64 :=
  let n := if t == 0 then 4 else 1
  let (k, s) := below s 8
  if k < 5 then ((Spec.Generic.Template.nominalAT (JBIG2.Tests.Generic.templ t).2.2), s)
  else if k == 7 then randATs (n + 1) s []
  else randATs n s []

/-- Random dictionary parameters for the arithmetic coder (module doc, item 1). -/
def randParams (s : UInt64) : SymbolDict.Params × UInt64 :=
  let (ra, s) := below s 2
  let (t, s) := below s 8
  let t := if t == 0 then 0 else t % 3 + 1
  let (ats, s) := randGenAT t s
  let (rt, s) := below s 12
  let rt := if rt == 0 then 2 else rt % 2
  let (rats, s) := if rt == 0 then randRAT s else ([], s)
  let (ni, s) := below s 5
  let (ins, s) := randSymbols ni s #[]
  let (nn, s) := below s 6
  let (dx, s) := below s 4
  let total := ni + nn
  let ex := if dx == 0 then total / 2 else if dx == 1 then total + 1 else total
  ({ huff := false, refAgg := ra == 1, template := t, atPixels := ats, rTemplate := rt,
     rAtPixels := rats, inputSymbols := ins, numNewSyms := nn, numExSyms := ex }, s)

/-! ## Encoded plans -/

/-- One coded piece of a dictionary (both coders). -/
inductive Piece where
  /-- An integer (`none` = OOB) of an `IAx` kind. -/
  | int (t : IAxKind) (v : Option Int)
  /-- A symbol ID. -/
  | id (v : Nat)
  /-- A direct-coded symbol (arithmetic). -/
  | gen (gp : Spec.Generic.Params) (b : Spec.Bitmap)
  /-- A refinement region. -/
  | ref (rp : Spec.Refine.Params) (b : Spec.Bitmap)
  /-- A collective bitmap (Huffman), MMR-coded or uncompressed. -/
  | coll (b : Spec.Bitmap) (mmr : Bool)

/-- The arithmetic items of the pieces (`Checks.Item`; collective pieces dropped). -/
def toItems : List Piece → List Spec.SymbolDict.Checks.Item
  | [] => []
  | .int t v :: ps => .int t v :: toItems ps
  | .id v :: ps => .id v :: toItems ps
  | .gen gp b :: ps => .gen gp b :: toItems ps
  | .ref rp b :: ps => .ref rp b :: toItems ps
  | .coll _ _ :: ps => toItems ps

/-- The export runs of a flag list, starting with CUREXFLAG = 0 (`fuel` ≥ 2 · length + 1). -/
def runsOf : Nat → Bool → List Bool → List Nat
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, cur, fs =>
    let k := (fs.takeWhile (· == cur)).length
    k :: runsOf fuel (!cur) (fs.drop k)

/-- A plan: parameters, pieces, the new symbols (when known: no aggregate), the exported
symbols (when known) and their indices. -/
structure Plan where
  /-- The parameters. -/
  p : SymbolDict.Params
  /-- The coded pieces. -/
  pieces : List Piece
  /-- The new symbols, when the plan has no aggregate. -/
  newSyms : Option (List Spec.Bitmap)
  /-- The export flags over SDINSYMS ++ SDNEWSYMS. -/
  flags : List Bool

/-- `n` random flags. -/
def randFlags : Nat → UInt64 → List Bool → List Bool × UInt64
  | 0, s, acc => (acc, s)
  | n + 1, s, acc =>
    let (v, s) := below s 2
    randFlags n s ((v == 1) :: acc)

/-- The aggregate pieces of `m ≥ 2` instances over `avail` symbols (one strip, RI = 0). -/
def aggPieces (m avail : Nat) (s : UInt64) : List Piece × UInt64 := Id.run do
  let mut s := s
  let (dt, s1) := below s 3
  let dt := dt + 1
  let (fs, s2) := below s1 3
  let (id0, s3) := below s2 avail
  s := s3
  let mut ps : List Piece := [.int .iaai (some (m : Int)), .int .iadt (some 1),
    .int .iadt (some (dt : Int)), .int .iafs (some (fs : Int)), .id id0, .int .iari (some 0)]
  for _ in [1:m] do
    let (ds, s1) := below s 4
    let (id, s2) := below s1 avail
    s := s2
    ps := ps ++ [.int .iads (some (ds : Int)), .id id, .int .iari (some 0)]
  return (ps ++ [.int .iads none], s)

/-- A random plan (module doc, items 2 and 3). `huff` selects the coder; with Huffman at most
one refinement. -/
def genPlan (huff : Bool) (s : UInt64) : Plan × UInt64 := Id.run do
  let mut s := s
  let (ra, s1) := below s 2
  let refAgg := ra == 1
  let (t, s2) := below s1 4
  let (rt, s3) := below s2 2
  let (rats, s4) := if rt == 0 then randRAT s3 else ([], s3)
  let (ni, s5) := below s4 4
  let ni := if refAgg then ni + 1 else ni
  let (ins, s6) := randSymbols ni s5 #[]
  let (nn, s7) := below s6 6
  let nn := nn + 1
  s := s7
  let p0 : SymbolDict.Params :=
    { huff, refAgg, template := if huff then 0 else t,
      atPixels := if huff then [] else
        Spec.Generic.Template.nominalAT (JBIG2.Tests.Generic.templ t).2.2,
      rTemplate := rt, rAtPixels := rats, inputSymbols := ins, numNewSyms := nn, numExSyms := 0 }
  let mut pieces : List Piece := []
  let mut syms : Array Spec.Bitmap := ins.map Bitmap.toSpec
  let mut known := true
  -- indices of the symbols whose bitmaps the plan knows (inputs, direct, refined)
  let mut good : Array Nat := (List.range ni).toArray
  let mut decoded := 0
  let mut hc : Nat := 0
  let mut empties := 0
  let mut refs := 0
  for _ in [0:2 * nn + 1] do
    if decoded ≥ nn then break
    let (hh, s1) := below s 6
    let (e, s2) := below s1 8
    s := s2
    let h := if huff then hc + hh % 3 + 1 else if refAgg then hh + 1 else hh
    pieces := pieces ++ [.int .iadh (some ((h : Int) - hc))]
    hc := h
    let (k, s1) := below s (nn - decoded)
    s := s1
    let k := if e == 0 && empties < 2 then 0 else k + 1
    if k == 0 then empties := empties + 1
    let mut prevW : Nat := 0
    let mut cls : List Spec.Bitmap := []
    for _ in [0:k] do
      let (w, s1) := below s 7
      let (dens, s2) := below s1 17
      let (b, s3) := randBitmap w h dens s2
      s := s3
      pieces := pieces ++ [.int .iadw (some ((w : Int) - prevW))]
      prevW := w
      if !refAgg then
        if !huff then
          pieces := pieces ++ [.gen (Spec.SymbolDict.genericParams p0.toSpec w h) b.toSpec]
        cls := cls ++ [b.toSpec]
      else
        let (kind, s1) := below s 3
        s := s1
        if kind == 0 || (huff && refs ≥ 1) then
          let (m, s1) := below s 2
          let (ps, s2) := aggPieces (m + 2) syms.size s1
          s := s2
          pieces := pieces ++ ps
          known := false
          cls := cls ++ [b.toSpec]
        else
          let (gi, s1) := below s good.size
          let id := good.getD gi 0
          let (rdx, s2) := below s1 5
          let (rdy, s3) := below s2 5
          s := s3
          let ref := syms.getD id ⟨0, 0, []⟩
          let rp := Spec.SymbolDict.refineParams p0.toSpec w h ref ((rdx : Int) - 2)
            ((rdy : Int) - 2)
          pieces := pieces ++ [.int .iaai (some 1), .id id, .int .iardx (some ((rdx : Int) - 2)),
            .int .iardy (some ((rdy : Int) - 2)), .ref rp b.toSpec]
          refs := refs + 1
          good := good.push syms.size
          cls := cls ++ [b.toSpec]
      if !(!refAgg && huff) then syms := syms.push (cls.getLast?.getD ⟨0, 0, []⟩)
    pieces := pieces ++ [.int .iadw none]
    if !refAgg && huff then
      let tot := (cls.map (·.width)).foldl (· + ·) 0
      let starts := (cls.map (·.width)).foldl (fun acc w => acc ++ [acc.getLastD 0 + w]) [0]
      let col := Spec.Bitmap.ofFn tot h fun x y => Id.run do
        let mut v := false
        for i in [0:cls.length] do
          let x0 := starts.getD i 0
          let b := cls.getD i ⟨0, 0, []⟩
          if x0 ≤ x && x < x0 + b.width then v := b.get (x - x0) y
        return v
      let (mm, s1) := below s 2
      s := s1
      pieces := pieces ++ [.coll col (mm == 1)]
      syms := syms ++ cls.toArray
    decoded := decoded + k
  let total := ni + nn
  let (flags, s1) := randFlags total s []
  s := s1
  let runs := runsOf (2 * total + 2) false flags
  pieces := pieces ++ runs.map fun r => .int .iaex (some (r : Int))
  let ex := (flags.filter id).length
  let newSyms := if known then some ((syms.toList.drop ni).take nn) else none
  return ({ p := { p0 with numNewSyms := decoded, numExSyms := ex }, pieces, newSyms, flags }, s)

/-- The exported symbols the plan expects (when its new symbols are known). -/
def Plan.exported (pl : Plan) : Option (List Spec.Bitmap) :=
  pl.newSyms.map fun nw =>
    ((pl.p.inputSymbols.toList.map Bitmap.toSpec ++ nw).zip pl.flags).filterMap fun (b, f) =>
      if f then some b else none

/-! ## Huffman -/

/-- Random dictionary tables: DH B.4/B.5, DW B.2/B.3, BMSIZE B.1, AGGINST B.1. -/
def randTables (s : UInt64) : SymbolDict.HuffTables × UInt64 :=
  let (dh, s) := below s 2
  let (dw, s) := below s 2
  let f := fun k => Huffman.FastTable.ofCoded (stdCoded k)
  ({ dh := f (4 + dh), dw := f (2 + dw), bmSize := f 1, aggInst := f 1 }, s)

/-- `v` on `n` raw bits, MSB first. -/
def rawBits (n v : Nat) : List Bool := (List.range n).reverse.map fun i => v / 2 ^ i % 2 == 1

/-- Zero bits up to the next byte boundary after `len` bits. -/
def alignBits (len : Nat) : List Bool := List.replicate ((8 - len % 8) % 8) false

/-- An uncompressed collective bitmap: rows padded to whole bytes. -/
def rowBits (b : Spec.Bitmap) : List Bool :=
  b.rows.flatMap fun r => r ++ List.replicate ((8 - b.width % 8) % 8) false

/-- Huffman bits of a plan (`none` when a value is outside its table). -/
def huffBits (p : SymbolDict.Params) (tb : SymbolDict.HuffTables) :
    List Piece → List Bool → Option (List Bool)
  | [], acc => some acc
  | pc :: rest, acc =>
    let enc := fun (t : Huffman.FastTable) (v : Option Int) => Encode.Huffman.encode t.codes v
    let piece : Option (List Bool) := match pc with
      | .int .iadh v => enc tb.dh v
      | .int .iadw v => enc tb.dw v
      | .int .iaai v => enc tb.aggInst v
      | .int .iaex v => enc SymbolDict.fastB1 v
      | .int .iardx v => enc SymbolDict.fastB15 v
      | .int .iardy v => enc SymbolDict.fastB15 v
      | .int .iadt v => enc SymbolDict.fastB11 v
      | .int .iafs v => enc SymbolDict.fastB6 v
      | .int .iads v => enc SymbolDict.fastB8 v
      | .int .iari v => some (rawBits 1 (v.getD 0).toNat)
      | .int _ _ => none
      | .id v => some (rawBits (max p.codeLen 1) v)
      | .gen _ _ => none
      | .ref rp b =>
        let bytes := Encode.MQ.encodeFresh (Spec.Refine.contextCount rp)
          (Encode.Refine.encode rp b)
        (enc SymbolDict.fastB1 (some (bytes.length : Int))).map fun c =>
          c ++ alignBits (acc.length + c.length) ++ bitsOfList bytes
      | .coll b mmr =>
        let bytes := Encode.Mmr.encodeBytes b false
        if mmr && !bytes.isEmpty then
          (enc tb.bmSize (some (bytes.length : Int))).map fun c =>
            c ++ alignBits (acc.length + c.length) ++ bitsOfList bytes
        else
          (enc tb.bmSize (some 0)).map fun c =>
            c ++ alignBits (acc.length + c.length) ++ rowBits b
    match piece with
    | none => none
    | some bs => huffBits p tb rest (acc ++ bs)

/-- Outcome of a Huffman case (as `runArith`). -/
def runHuff (p : SymbolDict.Params) (tb : SymbolDict.HuffTables) (pre data gr : List UInt8)
    (expected : Option (Option (List Spec.Bitmap) × List Spec.Bitmap)) : Nat :=
  let br := BitReader.ofReader (readerOf pre data) .symbolDict
  let bits := bitsOfList data
  let grs := gr.map stateOf
  match SymbolDict.decodeHuffman { p with limits := some screenL } tb br ⟨gr.toArray⟩ with
  | .error e => if isLimit e then 3 else
    match SymbolDict.decodeHuffman p tb br ⟨gr.toArray⟩,
        Spec.SymbolDict.decodeHuffman p.toSpec tb.toSpec bits grs with
    | .error _, none => 1
    | _, _ => 2
  | .ok _ =>
    match SymbolDict.decodeHuffman p tb br ⟨gr.toArray⟩,
        Spec.SymbolDict.decodeHuffman p.toSpec tb.toSpec bits grs with
    | .error _, none => 1
    | .ok (res, br', gr'), some (sr, rest, sgr) =>
      let exp := match expected with
        | none => true
        | some (nw, ex) => sr.exported == ex && (nw.map (· == sr.newSymbols)).getD true
      if resultAgrees res sr && br'.remBits == rest && allCxAgree gr' sgr && exp then 0 else 2
    | _, _ => 2

/-- Random Huffman parameters (as `randParams`, SDHUFF = 1). -/
def randHuffParams (s : UInt64) : SymbolDict.Params × UInt64 :=
  let (p, s) := randParams s
  ({ p with huff := true, template := 0, atPixels := [] }, s)

/-! ## `decodeRegion` -/

/-- A symbol dictionary header for `p`. -/
def hdrOf (p : SymbolDict.Params) : SymbolDictHeader :=
  { flags := { huff := p.huff, refAgg := p.refAgg, huffDH := 0, huffDW := 0, huffBMSize := false,
               huffAggInst := false, ctxUsed := false, ctxRetained := false,
               template := p.template, rTemplate := p.rTemplate },
    atPixels := p.atPixels, refAtPixels := p.rAtPixels, numExSyms := p.numExSyms,
    numNewSyms := p.numNewSyms }

/-- `decodeRegion`: limits, SDHUFF, equality with `decodeArith`. -/
def regionChecks : IO Nat := do
  let p := { Spec.SymbolDict.Checks.direct with numExSyms := 3 }
  let fp : SymbolDict.Params :=
    { huff := false, refAgg := false, template := 0, atPixels := p.atPixels, rTemplate := 0,
      rAtPixels := [], inputSymbols := #[], numNewSyms := 3, numExSyms := 3 }
  let data := Spec.SymbolDict.Checks.encodeItems 2 (Spec.SymbolDict.Checks.directClasses p ++
    [.int .iaex (some 0), .int .iaex (some 3)])
  let r := readerOf [9, 9] data
  let L := Limits.default
  let mut f := 0
  f := f + (← expect "decodeRegion = decodeArith = Checks"
    (match SymbolDict.decodeRegion L (hdrOf fp) #[] r,
        SymbolDict.decodeArith fp (Dec.ofReader r (SymbolDict.freshContexts fp))
          (SymbolDict.freshGeneric fp) with
     | .ok (a, s), .ok (b, s') =>
       a.toSpec.exported == b.toSpec.exported && s.d.pos == s'.d.pos &&
         a.toSpec.exported == [Spec.SymbolDict.Checks.symA, Spec.SymbolDict.Checks.symB,
           Spec.SymbolDict.Checks.symC] && a.exportIndices == #[0, 1, 2]
     | _, _ => false))
  let lim := fun (res : Except Error (SymbolDict.Result × SymbolDict.ArithState))
      (k : LimitKind) => match res with
    | .error e => e.kind == .limitExceeded k && e.stage == .symbolDict
    | .ok _ => false
  f := f + (← expect "decodeRegion: new symbols per dictionary"
    (lim (SymbolDict.decodeRegion { L with maxSymbolsPerDict := 2 } (hdrOf fp) #[] r)
      .symbolsPerDict))
  f := f + (← expect "decodeRegion: exported symbols per dictionary"
    (lim (SymbolDict.decodeRegion { L with maxSymbolsPerDict := 2 }
      (hdrOf { fp with numNewSyms := 2 }) #[] r) .symbolsPerDict))
  f := f + (← expect "decodeRegion: total symbols"
    (lim (SymbolDict.decodeRegion { L with maxSymbolsTotal := 4 } (hdrOf fp)
      #[Bitmap.alloc 1 1 false, Bitmap.alloc 1 1 false] r) .symbolsTotal))
  f := f + (← expect "decodeRegion: symbol side"
    (lim (SymbolDict.decodeRegion { L with maxSymbolSide := 2 } (hdrOf fp) #[] r) .symbolSide))
  f := f + (← expect "decodeRegion: symbol side 3 accepted"
    (match SymbolDict.decodeRegion { L with maxSymbolSide := 3 } (hdrOf fp) #[] r with
     | .ok _ => true
     | .error _ => false))
  f := f + (← expect "decodeRegion: symbol area"
    (lim (SymbolDict.decodeRegion { L with maxPageArea := 5 } (hdrOf fp) #[] r) .pageArea))
  -- the dictionary's work Σ SYMWIDTH · HCHEIGHT against maxWork (task 6.9): accepted at
  -- exactly the work, refused one below
  let work := match SymbolDict.decodeRegion L (hdrOf fp) #[] r with
    | .ok (a, _) => a.sizes.foldl (fun n wh => n + wh.1 * wh.2) 0
    | .error _ => 0
  f := f + (← expect s!"decodeRegion: work {work} = maxWork accepted"
    (work > 0 && (SymbolDict.decodeRegion { L with maxWork := work } (hdrOf fp) #[] r).toBool))
  f := f + (← expect "decodeRegion: work over maxWork"
    (match SymbolDict.decodeRegion { L with maxWork := work - 1 } (hdrOf fp) #[] r with
     | .error e => e.kind == .limitExceeded .work && e.stage == .symbolDict && e.a == work
     | .ok _ => false))
  f := f + (← expect "decodeRegion: SDHUFF = 1 unsupported here"
    (match SymbolDict.decodeRegion L (hdrOf { fp with huff := true }) #[] r with
     | .error e => e.kind == .unsupported
     | .ok _ => false))
  -- REFAGGNINST 70 over a limit of 64 instances
  let pa : SymbolDict.Params :=
    { fp with refAgg := true, rAtPixels := [⟨-1, -1⟩, ⟨-1, -1⟩],
              inputSymbols := #[Bitmap.alloc 1 1 true], numNewSyms := 1, numExSyms := 1 }
  let da := Spec.SymbolDict.Checks.encodeItems pa.codeLen
    [.int .iadh (some 2), .int .iadw (some 2), .int .iaai (some 70)]
  f := f + (← expect "decodeRegion: REFAGGNINST over maxTextInstances"
    (lim (SymbolDict.decodeRegion { L with maxTextInstances := 64 } (hdrOf pa) pa.inputSymbols
      (readerOf [] da)) .textInstances))
  -- Huffman: a collective bitmap over the area limit (HCDH 3, DW 5, DW 5, OOB with B.4/B.2)
  let tb : SymbolDict.HuffTables :=
    { dh := Huffman.FastTable.ofCoded (stdCoded 4), dw := Huffman.FastTable.ofCoded (stdCoded 2),
      bmSize := SymbolDict.fastB1, aggInst := SymbolDict.fastB1 }
  let ph : SymbolDict.Params :=
    { fp with huff := true, template := 0, atPixels := ([] : List ATPixel), numNewSyms := 2,
              numExSyms := 2 }
  let bits := ((Encode.Huffman.encode tb.dh.codes (some 3)).getD []) ++
    ((Encode.Huffman.encode tb.dw.codes (some 5)).getD []) ++
    ((Encode.Huffman.encode tb.dw.codes (some 0)).getD []) ++
    ((Encode.Huffman.encode tb.dw.codes none).getD []) ++ List.replicate 64 false
  let rh := readerOf [] (packBits bits)
  f := f + (← expect "decodeRegionHuffman: collective area"
    (match SymbolDict.decodeRegionHuffman { L with maxPageArea := 29 } (hdrOf ph) #[] tb rh with
     | .error e => e.kind == .limitExceeded .pageArea && e.stage == .symbolDict
     | .ok _ => false))
  -- the same collective bitmap, 10 wide, wider than maxPageSide 5: only its area is checked
  -- (task 5.6b), so decoding goes on (to the truncated bitmap data); with maxPageSide 4 the
  -- 5 × 3 symbols themselves are refused
  f := f + (← expect "decodeRegionHuffman: collective wider than maxPageSide not refused"
    ((match SymbolDict.decodeRegionHuffman { L with maxPageSide := 5 } (hdrOf ph) #[] tb rh with
      | .error e => e.kind == .truncated
      | .ok _ => false) &&
     (match SymbolDict.decodeRegionHuffman { L with maxPageSide := 4 } (hdrOf ph) #[] tb rh with
      | .error e => e.kind == .limitExceeded .pageSide
      | .ok _ => false)))
  return f

/-! ## Corpus: annex-h.jbig2 -/

/-- The standard tables of a Huffman dictionary's flags (`none` for user tables). -/
def stdTables (fl : SymbolDictFlags) : Option SymbolDict.HuffTables := do
  let f := fun k => Huffman.FastTable.ofCoded (stdCoded k)
  let dh ← match fl.huffDH with | 0 => some (f 4) | 1 => some (f 5) | _ => none
  let dw ← match fl.huffDW with | 0 => some (f 2) | 1 => some (f 3) | _ => none
  if fl.huffBMSize || fl.huffAggInst then none
  else some { dh, dw, bmSize := f 1, aggInst := f 1 }

/-- Decodes every symbol dictionary of annex-h.jbig2 with both decoders. -/
def corpusCheck : IO Nat := do
  let path : System.FilePath := "corpus/files/jbig2dec/annex-h.jbig2"
  if !(← path.pathExists) then
    IO.println "  symboldict: corpus/files absent, annex-h skipped"
    return 0
  let data ← IO.FS.readBinFile path
  let inp : Input := { main := data }
  let .ok pf := parseFile Limits.default data | expect "annex-h: parse" false
  let mut f := 0
  let mut done := 0
  let mut exported : Array (Nat × Array Bitmap) := #[]
  for seg in pf.segments do
    if seg.header.type != SegmentType.symbolDict then continue
    let .ok r := inp.dataReader seg | f := f + (← expect "annex-h: data reader" false)
    let .ok (hdr, r) := parseSymbolDictHeader r
      | f := f + (← expect s!"annex-h {seg.header.number}: header" false)
    let inputs : Array Bitmap := seg.header.referred.foldl (fun acc n =>
      acc ++ ((exported.find? (·.1 == n)).map (·.2)).getD #[]) #[]
    let bytes := (r.data.extract r.pos r.stop).data.toList
    let sp := Spec.SymbolDict.Params.ofHeader hdr (inputs.toList.map Bitmap.toSpec)
    if !hdr.flags.huff then
      match SymbolDict.decodeRegion Limits.default hdr inputs r,
          Spec.SymbolDict.decodeArithFresh sp bytes with
      | .ok (res, _), some sr =>
        f := f + (← expect s!"annex-h {seg.header.number}: arithmetic = spec"
          (resultAgrees res sr))
        exported := exported.push (seg.header.number, res.exported)
        done := done + 1
      | _, _ => f := f + (← expect s!"annex-h {seg.header.number}: arithmetic decode" false)
    else
      match stdTables hdr.flags with
      | none => IO.println s!"  symboldict: annex-h {seg.header.number} uses user tables, skipped"
      | some tb =>
        match SymbolDict.decodeRegionHuffman Limits.default hdr inputs tb r,
            Spec.SymbolDict.decodeHuffman sp tb.toSpec (bitsOfList bytes)
              (Spec.MQ.freshContexts (Spec.SymbolDict.refineContextCount sp)) with
        | .ok (res, br), some (sr, rest, _) =>
          f := f + (← expect s!"annex-h {seg.header.number}: Huffman = spec"
            (resultAgrees res sr && br.remBits == rest))
          exported := exported.push (seg.header.number, res.exported)
          done := done + 1
        | _, _ => f := f + (← expect s!"annex-h {seg.header.number}: Huffman decode" false)
  IO.println s!"  symboldict: annex-h {done} dictionaries decoded, fast = spec \
    (exported: {exported.toList.map fun e => (e.1, e.2.size)})"
  f := f + (← expect "annex-h: five dictionaries" (done == 5))
  return f

/-- Task 6.9: hayro's `malformed_symbol_dictionary_garbage_data.jbig2` (3 KB) declares 2000
new symbols; its garbage MQ data decodes them as one height class of height 4141 and widths
1…2001 (Σ w·h ≈ 8.3·10⁹ pixels, 1.04 GB of symbols) before failing (`malformed`, `b` = 4). That
fits the absolute cap alone (maxWork 2³⁴): ~77 s compiled (jbig2dec: ~22 s). The dictionary's
work check refuses it as soon as the sum passes `maxWork`: with `maxWork` = 2²⁶ it must fail
with `limitExceeded .work` within the time bound. -/
def garbageCheck : IO Nat := do
  let path : System.FilePath := ⟨"corpus/files/hayro-jbig2/hayro-jbig2/tests/streams/" ++
    "malformed_symbol_dictionary_garbage_data.jbig2"⟩
  if !(← path.pathExists) then
    IO.println "  symboldict: corpus/files absent, garbage-data dictionary skipped"
    return 0
  let data ← IO.FS.readBinFile path
  let inp : Input := { main := data }
  let .ok pf := parseFile Limits.default data | expect "garbage data: parse" false
  let some seg := pf.segments.find? (·.header.type == SegmentType.symbolDict)
    | expect "garbage data: a symbol dictionary" false
  let .ok r := inp.dataReader seg | expect "garbage data: data reader" false
  let .ok (hdr, r) := parseSymbolDictHeader r | expect "garbage data: header" false
  let L : Limits := { maxWork := 1 <<< 26 }
  let bound := (Limits.default.forSegment seg.dataLen).maxWork
  let start ← IO.monoMsNow
  let decoded ← IO.lazyPure fun _ => decodeFile Limits.default data
  let elapsed := (← IO.monoMsNow) - start
  IO.println s!"  symboldict: default segment budget {bound}, {elapsed} ms"
  let relative ← expect "default decoder applies segment budget" (match decoded with
    | .error e => e.kind == .limitExceeded .work && e.stage == .symbolDict &&
        e.b == bound && e.a > bound && bound < L.maxWork
    | .ok _ => false)
  let t0 ← IO.monoMsNow
  let res ← IO.lazyPure fun _ => SymbolDict.decodeRegion L hdr #[] r
  let ok := match res with
    | .error e => e.kind == .limitExceeded .work && e.stage == .symbolDict &&
        e.b == 1 <<< 26 && e.a > 1 <<< 26
    | .ok _ => false
  let t1 ← IO.monoMsNow
  IO.println (s!"  symboldict: garbage-data dictionary (SDNUMNEWSYMS {hdr.numNewSyms}) " ++
    s!"refused at maxWork 2^26 in {t1 - t0} ms")
  let got := match res with | .error e => s!"{repr e}" | .ok _ => "ok"
  let mut f := relative + (← expect s!"garbage data: limitExceeded .work at maxWork 2^26 ({got})" ok)
  f := f + (← expect s!"garbage data: refused within 2000 ms ({t1 - t0} ms)" (t1 - t0 < 2000))
  return f

/-! ## Runner -/

/-- A fast bitmap with the pixels of a spec bitmap. -/
def ofSpec (b : Spec.Bitmap) : Bitmap :=
  (List.range b.height).foldl (fun bm y =>
    (List.range b.width).foldl (fun bm x => bm.set x y (b.get x y)) bm)
    (Bitmap.alloc b.width b.height false)

/-- The fast parameters of spec parameters. -/
def ofSpecParams (p : Spec.SymbolDict.Params) : SymbolDict.Params :=
  { huff := p.huff, refAgg := p.refAgg, template := p.template, atPixels := p.atPixels,
    rTemplate := p.rTemplate, rAtPixels := p.rAtPixels,
    inputSymbols := (p.inputSymbols.map ofSpec).toArray, numNewSyms := p.numNewSyms,
    numExSyms := p.numExSyms }

open Spec.SymbolDict.Checks in
/-- The fixed dictionaries of `JBIG2Spec/SymbolDict/Checks.lean` with their export runs and
exported symbols. -/
def checksList : List (Spec.SymbolDict.Params × List Item × List Int × List Spec.Bitmap) :=
  [(direct, directClasses direct, [0, 3], [symA, symB, symC]),
   (withInput, directClasses withInput, [1, 2, 1], [symA, symB]),
   (withInput, directClasses withInput, [0, 1, 2, 1], [bm ["#"], symC]),
   (refAgg, refAggClasses, [2, 2], [symX, symAgg])]

/-- The fixed dictionaries of `JBIG2Spec/SymbolDict/Checks.lean`, fast = spec. -/
def checksCases : IO Nat := do
  let open_ := ofSpecParams
  let cases := checksList
  let mut f := 0
  let mut i := 0
  for (sp, items, runs, ex) in cases do
    let p := open_ sp
    let data := Spec.SymbolDict.Checks.encodeItems p.codeLen
      (items ++ runs.map fun r => .int .iaex (some r))
    let r := runArith p data [] (List.replicate (SymbolDict.contextsSize p) 0)
      (List.replicate (SymbolDict.genericContextCount p) 0) (some (none, ex))
    f := f + (← expect s!"Checks case {i}: {r}" (r == 0 && p.toSpec.inputSymbols ==
      sp.inputSymbols))
    i := i + 1
  return f

/-- Runs the suite. -/
def run : IO Nat := do
  let n := ((← IO.getEnv "JBIG2_SYMDICT_CASES").bind String.toNat?).getD 120
  let mut f := 0
  let mut s : UInt64 := 0x5D1C7
  -- 1. arithmetic, random data
  let t0 ← IO.monoMsNow
  let mut cnt := #[0, 0, 0, 0]
  for i in [0:n] do
    let (p, s1) := randParams s
    let (len, s2) := below s1 100
    let (ff, s3) := below s2 3
    let (data, s4) := randBytes (if ff == 0 then 5 else 0) len s3 []
    let (pre, s5) := randBytes 0 (i % 4) s4 []
    let (rc, s6) := below s5 2
    let size := SymbolDict.contextsSize p
    let gsize := SymbolDict.genericContextCount p
    let (cx, s7) := if rc == 0 then (List.replicate size 0, s6) else randCx size s6 []
    let (gb, s8) := if rc == 0 then (List.replicate gsize 0, s7) else randCx gsize s7 []
    s := s8
    let r := runArith p data pre cx gb none
    cnt := cnt.modify r (· + 1)
    if r == 2 then f := f + (← expect s!"random arithmetic case {i}: {desc p}" false)
  let t1 ← IO.monoMsNow
  IO.println (s!"  symboldict: arithmetic random data {cnt.getD 0 0} agree, {cnt.getD 1 0} " ++
    s!"both fail, {cnt.getD 3 0} skipped (size), {cnt.getD 2 0} differ ({t1 - t0} ms)")
  -- 2. arithmetic, encoded dictionaries
  f := f + (← checksCases)
  let mut enc := #[0, 0, 0, 0]
  let mut mt := #[0, 0, 0, 0]
  let mut kinds := #[0, 0]
  for i in [0:n / 2 + 10] do
    let (pl, s1) := genPlan false s
    let (mi, s2) := below s1 1000
    let (mv, s3) := below s2 256
    s := s3
    let p := pl.p
    let data := Spec.SymbolDict.Checks.encodeItems p.codeLen (toItems pl.pieces)
    let cx := List.replicate (SymbolDict.contextsSize p) 0
    let gb := List.replicate (SymbolDict.genericContextCount p) 0
    if p.refAgg then kinds := kinds.modify 1 (· + 1) else kinds := kinds.modify 0 (· + 1)
    let r := runArith p data [] cx gb ((pl.exported.map fun ex => (pl.newSyms, ex)))
    -- the export indices are the flagged positions
    let idxOk := match SymbolDict.decodeArith p
        (Dec.init ⟨(data ++ [0xFF]).toArray⟩ 0 data.length ⟨cx.toArray⟩) ⟨gb.toArray⟩ with
      | .ok (res, _) => res.exportIndices.toList ==
          ((List.range pl.flags.length).zip pl.flags).filterMap fun (k, b) =>
            if b then some k else none
      | .error _ => false
    enc := enc.modify r (· + 1)
    if r != 0 || !idxOk then
      f := f + (← expect s!"encoded arithmetic case {i}: {desc p} ({r}, {idxOk})" false)
    let rm := runArith p (mutate data mi (UInt8.ofNat mv)) [] cx gb none
    mt := mt.modify rm (· + 1)
    if rm == 2 then f := f + (← expect s!"mutated arithmetic case {i}: {desc p}" false)
  let t2 ← IO.monoMsNow
  IO.println (s!"  symboldict: arithmetic encoded dictionaries {enc.getD 0 0} decode back " ++
    s!"({kinds.getD 0 0} direct, {kinds.getD 1 0} refinement/aggregate); mutated: " ++
    s!"{mt.getD 0 0} agree, {mt.getD 1 0} both fail, {mt.getD 3 0} skipped, " ++
    s!"{mt.getD 2 0} differ ({t2 - t1} ms)")
  -- 3. Huffman: random bits, then encoded plans
  let mut hc := #[0, 0, 0, 0]
  for i in [0:n] do
    let (p, s1) := randHuffParams s
    let (tb, s2) := randTables s1
    let (len, s3) := below s2 60
    let (data, s4) := randBytes 0 len s3 []
    let (pre, s5) := randBytes 0 (i % 3) s4 []
    let (gr, s6) := randCx (SymbolDict.refineContextCount p) s5 []
    s := s6
    let r := runHuff p tb pre data gr none
    hc := hc.modify r (· + 1)
    if r == 2 then f := f + (← expect s!"random Huffman case {i}: {desc p}" false)
  let mut he := #[0, 0, 0, 0]
  let mut hm := #[0, 0, 0, 0]
  let mut hskip := 0
  let mut hk := #[0, 0]
  for i in [0:n / 2 + 10] do
    let (pl, s1) := genPlan true s
    let (tb, s2) := randTables s1
    let (mi, s3) := below s2 1000
    let (mv, s4) := below s3 256
    s := s4
    let p := pl.p
    match huffBits p tb pl.pieces [] with
    | none => hskip := hskip + 1
    | some bits =>
      if p.refAgg then hk := hk.modify 1 (· + 1) else hk := hk.modify 0 (· + 1)
      let gr := List.replicate (SymbolDict.refineContextCount p) 0
      let r := runHuff p tb [] (packBits bits) gr
        ((pl.exported.map fun ex => (pl.newSyms, ex)))
      he := he.modify r (· + 1)
      if r != 0 then f := f + (← expect s!"encoded Huffman case {i}: {desc p} ({r})" false)
      let rm := runHuff p tb [] (mutate (packBits bits) mi (UInt8.ofNat mv)) gr none
      hm := hm.modify rm (· + 1)
      if rm == 2 then f := f + (← expect s!"mutated Huffman case {i}: {desc p}" false)
  let t3 ← IO.monoMsNow
  IO.println (s!"  symboldict: Huffman random bits {hc.getD 0 0} agree, {hc.getD 1 0} both " ++
    s!"fail, {hc.getD 3 0} skipped, {hc.getD 2 0} differ; encoded dictionaries " ++
    s!"{he.getD 0 0} decode back ({hk.getD 0 0} collective, {hk.getD 1 0} " ++
    s!"refinement/aggregate), {hskip} not encodable; mutated: {hm.getD 0 0} agree, " ++
    s!"{hm.getD 1 0} both fail, {hm.getD 3 0} skipped, {hm.getD 2 0} differ ({t3 - t2} ms)")
  -- 4. decodeRegion
  f := f + (← regionChecks)
  -- 5. corpus
  f := f + (← corpusCheck)
  f := f + (← garbageCheck)
  return f

end JBIG2.Tests.SymbolDict
