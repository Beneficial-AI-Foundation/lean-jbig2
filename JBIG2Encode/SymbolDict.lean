import JBIG2Spec.SymbolDict
import JBIG2Encode.Text
import JBIG2Encode.Generic
import JBIG2Encode.Mmr

/-!
# Reference symbol dictionary encoder (T.88 6.5, encoder side)

Plan.md §4 (C9), §5.2 "Symbol dictionaries and text regions", §5.3 (reference encoders: tests
and proofs only). T.88 (08/2018) 6.5.5 (the decoding procedure this encoder inverts), 6.5.6
(HCDH), 6.5.7 (DW), 6.5.8 (direct-coded symbols 6.5.8.1; refinement/aggregate symbols 6.5.8.2,
one instance 6.5.8.2.2, several instances by a nested text region, Table 17), 6.5.9 (height
class collective bitmaps), 6.5.10 (export flags, Annex B.1 for EXRUNLENGTH with SDHUFF = 1),
Annex A (integer procedures), 6.2 (generic regions), 6.3 (refinement), 6.4 via
`JBIG2.Encode.Text` (aggregates). Secondary-source caveat: no T.88 text has been read in this
project; the procedure is the specification's (`JBIG2Spec/SymbolDict.lean`).

## Plans

A dictionary is described by a `Plan`: its height classes (`HeightClass`: HCHEIGHT and the
new symbols of the class, in decoding order) and the export flags over SDINSYMS ++ SDNEWSYMS.
Each new symbol (`Sym`) carries its bitmap and how it is coded (`Coding`): `direct`
(SDREFAGG = 0: a generic region, or a slice of the collective bitmap with SDHUFF = 1),
`refine id rdx rdy` (SDREFAGG = 1, REFAGGNINST = 1: a refinement of symbol `id` of SDINSYMS ++
the new symbols before it) or `aggregate plan` (SDREFAGG = 1, REFAGGNINST ≥ 2: a 5.5a text
region plan over those symbols with the parameters of Table 17, `aggParams`; the symbol's bitmap
must be its composition). HCDH and DW are the differences of consecutive heights and widths
(the first of each from 0); the export flags are coded as run lengths (`exportRuns`,
CUREXFLAG starting at 0, one zero run when SDNUMINSYMS + SDNUMNEWSYMS = 0).

`items` lists the coded values in decoding order (`Item`) for both coders; `result` is what
`Spec.SymbolDict.decode` returns for the plan (exported symbols, new symbols, sizes).
`Plan.valid` is the arithmetic round trip's hypothesis; `Plan.fit` sets SDNUMNEWSYMS and
SDNUMEXSYMS from a plan; `planOf` builds a plan of direct symbols from bitmaps (sorted by
height, then width; grouped into height classes) with chosen export flags.

## The arithmetic context layout

One `(context, decision)` list over **one** combined context index space (every context
evolves on its own, so any disjoint layout codes the same bytes):

* `[0, R)`: refinement contexts, `R = Spec.SymbolDict.refineContextCount p` (0 unless
  SDREFAGG = 1) — refinements and the refined instances of aggregates.
* `R + t.offset + k`, `R + iaidOffset + k`: the integer contexts in `JBIG2.Text`'s layout
  (`IAx` kinds, `IAID` with SBSYMCODELEN = ⌈log₂(SDNUMINSYMS + SDNUMNEWSYMS)⌉), shared by the
  dictionary and its aggregates (`JBIG2.Encode.Text.itemPairs` with base `R`).
* `R + intContextsSize SBSYMCODELEN + k`: generic contexts (`genericBase`), a slice of their
  own (the fast decoder `JBIG2.SymbolDict` keeps them in a separate array).

So the bytes decode with `Spec.SymbolDict.decodeArithFresh` and with the fast
`JBIG2.SymbolDict.decodeArith` (contexts `freshContexts`, `freshGeneric`). The round trip of
the former is `JBIG2.Spec.SymbolDictRoundTrip.symbolDict_roundTrip` (direct symbols) and
`symbolDict_roundTrip_noAggregate` (also one-instance refinements).

## Huffman

`encodeHuffman p tb plan mmr` codes HCDH, DW, REFAGGNINST with the dictionary tables `tb`,
EXRUNLENGTH with B.1, a refinement's ID on max(SBSYMCODELEN, 1) raw bits and RDX/RDY with B.15
and its region as `JBIG2.Encode.Text.huffItem` does (BMSIZE with B.1, alignment, a fresh MQ
encoder with the dictionary's refinement contexts carried from refinement to refinement), an
aggregate as a Huffman text region with `Spec.SymbolDict.aggTables`, and with SDREFAGG = 0 one
collective bitmap per height class: BMSIZE, alignment, then MMR data (`mmr = true`, unless it
is empty) or uncompressed rows padded to bytes (BMSIZE = 0). The result is padded to a byte
boundary; `none` when a value is outside its table.
-/

namespace JBIG2.Encode.SymbolDict

open JBIG2.Spec.SymbolDict (Params genericParams refineParams aggParams selectExported)
open JBIG2.IntDecode (IAxKind iaidOffset intContextsSize)

/-! ## Plans -/

/-- How a new symbol is coded (6.5.8). -/
inductive Coding where
  /-- Direct coding (SDREFAGG = 0). -/
  | direct
  /-- One-instance refinement of symbol `id` with RDX, RDY (SDREFAGG = 1). -/
  | refine (id : Nat) (rdx rdy : Int)
  /-- An aggregate: a text region plan of at least two instances (SDREFAGG = 1). -/
  | aggregate (plan : Text.Plan)
  deriving Repr, Inhabited

/-- A new symbol: its bitmap and its coding. -/
structure Sym where
  /-- The symbol bitmap (`width × HCHEIGHT`). -/
  bitmap : Spec.Bitmap
  /-- How it is coded. -/
  coding : Coding := .direct
  deriving Repr, Inhabited

/-- A height class: HCHEIGHT and its symbols in decoding order. -/
structure HeightClass where
  /-- HCHEIGHT. -/
  height : Nat
  /-- The symbols of the class. -/
  syms : List Sym
  deriving Repr, Inhabited

/-- A dictionary plan: the height classes and the export flags over SDINSYMS ++ SDNEWSYMS. -/
structure Plan where
  /-- The height classes, in decoding order. -/
  classes : List HeightClass
  /-- The export flags. -/
  exportFlags : List Bool
  deriving Repr, Inhabited

/-- The new symbols of some height classes, in order. -/
def classesSymbols (cs : List HeightClass) : List Spec.Bitmap :=
  cs.flatMap fun c => c.syms.map (·.bitmap)

/-- SDNEWSYMS of a plan. -/
def newSymbols (plan : Plan) : List Spec.Bitmap := classesSymbols plan.classes

/-- The (SYMWIDTH, HCHEIGHT) of every new symbol of some height classes. -/
def classesSizes (cs : List HeightClass) : List (Nat × Nat) :=
  cs.flatMap fun c => c.syms.map fun s => (s.bitmap.width, c.height)

/-- The exported symbols of a plan for the input symbols of `p`. -/
def exported (p : Params) (plan : Plan) : List Spec.Bitmap :=
  selectExported (p.inputSymbols ++ newSymbols plan) plan.exportFlags

/-- **What the decoder returns for a plan**: exported symbols, new symbols, sizes. -/
def result (p : Params) (plan : Plan) : Spec.SymbolDict.Result :=
  { exported := exported p plan, newSymbols := newSymbols plan,
    sizes := classesSizes plan.classes }

/-- `p` with SDNUMNEWSYMS and SDNUMEXSYMS taken from the plan. -/
def Plan.fit (p : Params) (plan : Plan) : Params :=
  { p with numNewSyms := (newSymbols plan).length, numExSyms := (exported p plan).length }

/-! ## Coded items -/

/-- One coded value of a dictionary. -/
inductive Item where
  /-- An integer (`none` = OOB) of an `IAx` kind. -/
  | int (t : IAxKind) (v : Option Int)
  /-- A symbol ID (one-instance refinement). -/
  | id (v : Nat)
  /-- A direct-coded `w × h` symbol. -/
  | gen (w h : Nat) (b : Spec.Bitmap)
  /-- A refinement region. -/
  | ref (rp : Spec.Refine.Params) (b : Spec.Bitmap)
  /-- An aggregate: the text region `tp` of the plan `plan`, composing `b`. -/
  | agg (tp : Spec.Text.Params) (plan : Text.Plan) (b : Spec.Bitmap)
  /-- The `w × h` collective bitmap of a height class. -/
  | coll (w h : Nat) (b : Spec.Bitmap)

/-- The empty bitmap (an out-of-range reference). -/
def emptyBitmap : Spec.Bitmap := Spec.Bitmap.new 0 0 false

/-- The bitmap items of a `w × h` symbol over the symbols `syms` decoded before it (6.5.8):
nothing in a collective class; REFAGGNINST and the refinement or the aggregate with
SDREFAGG = 1 (nothing for `direct`: not codable); a generic region otherwise. -/
def symItems (p : Params) (syms : List Spec.Bitmap) (w h : Nat) (s : Sym) : List Item :=
  if p.refAgg then
    match s.coding with
    | .direct => []
    | .refine id rdx rdy =>
      [.int .iaai (some 1), .id id, .int .iardx (some rdx), .int .iardy (some rdy),
        .ref (refineParams p w h (syms.getD id emptyBitmap) rdx rdy) s.bitmap]
    | .aggregate tpl =>
      [.int .iaai (some (Text.count tpl.strips : Int)),
        .agg (aggParams p w h (Text.count tpl.strips) syms) tpl s.bitmap]
  else if p.collective then [] else [.gen w h s.bitmap]

/-- The items of the symbols of a class of height `h`: DW (from the previous width `prevW`),
then the bitmap over `prior` (SDINSYMS ++ the new symbols before it). -/
def symsItems (p : Params) (h : Nat) : List Spec.Bitmap → Int → List Sym → List Item
  | _, _, [] => []
  | prior, prevW, s :: ss =>
    .int .iadw (some ((s.bitmap.width : Int) - prevW)) ::
      (symItems p prior s.bitmap.width h s ++ symsItems p h (prior ++ [s.bitmap]) s.bitmap.width ss)

/-- The symbols of a class side by side: the `TOTWIDTH × h` collective bitmap (6.5.9). -/
def hconcat (h : Nat) (bs : List Spec.Bitmap) : Spec.Bitmap :=
  ⟨(bs.map (·.width)).sum, h, (List.range h).map fun y => bs.flatMap fun b => b.rows.getD y []⟩

/-- The collective bitmap item of a class (SDHUFF = 1, SDREFAGG = 0), else nothing. -/
def collItems (p : Params) (c : HeightClass) : List Item :=
  if p.collective then
    let bs := c.syms.map (·.bitmap)
    [.coll (bs.map (·.width)).sum c.height (hconcat c.height bs)]
  else []

/-- The items of a height class after the height `prevH`: HCDH, the symbols, OOB, and the
collective bitmap. -/
def classItems (p : Params) (prior : List Spec.Bitmap) (prevH : Nat) (c : HeightClass) : List Item :=
  .int .iadh (some ((c.height : Int) - prevH)) ::
    (symsItems p c.height prior 0 c.syms ++ (.int .iadw none :: collItems p c))

/-- The items of some height classes. -/
def classesItems (p : Params) : List Spec.Bitmap → Nat → List HeightClass → List Item
  | _, _, [] => []
  | prior, prevH, c :: cs =>
    classItems p prior prevH c ++ classesItems p (prior ++ c.syms.map (·.bitmap)) c.height cs

/-- Run lengths of the flags `fs` after a run of `n` flags `cur` (6.5.10). -/
def runsAux (cur : Bool) (n : Nat) : List Bool → List Nat
  | [] => [n]
  | f :: fs => if f = cur then runsAux cur (n + 1) fs else n :: runsAux (!cur) 1 fs

/-- EXRUNLENGTH values starting with a run of zeros. Step 2 of 6.5.10
precedes the termination check, so an empty flag list emits one zero. -/
def exportRuns (fs : List Bool) : List Nat := runsAux false 0 fs

/-- **The items of a plan**, in decoding order: the height classes, then the export runs. -/
def items (p : Params) (plan : Plan) : List Item :=
  classesItems p p.inputSymbols 0 plan.classes ++
    (exportRuns plan.exportFlags).map fun r => .int .iaex (some (r : Int))

/-! ## Validity (arithmetic) -/

/-- A well-formed bitmap (`Spec.Bitmap.WF`, decidable). -/
def wf (b : Spec.Bitmap) : Bool := b.rows.length == b.height && b.rows.all (·.length == b.width)

/-- A symbol of a class of height `h` over the symbols `prior` decodes (arithmetic): a
well-formed bitmap of height `h`; with SDREFAGG = 0 direct, with generic parameters
`Spec.Generic.validate` accepts; with SDREFAGG = 1 a refinement of an existing symbol with
codable deltas, an ID below `2^SBSYMCODELEN` and valid refinement parameters, or an aggregate of
at least two instances whose plan is valid and composes the bitmap. -/
def symOk (p : Params) (prior : List Spec.Bitmap) (h : Nat) (s : Sym) : Bool :=
  s.bitmap.height == h && wf s.bitmap &&
  if p.refAgg then
    match s.coding with
    | .direct => false
    | .refine id rdx rdy =>
      decide (id < prior.length) && decide (id < 2 ^ p.codeLen) && Text.intOk rdx &&
        Text.intOk rdy &&
        (Spec.Refine.validate (refineParams p s.bitmap.width h (prior.getD id emptyBitmap) rdx
          rdy)).isSome
    | .aggregate tpl =>
      let tp := aggParams p s.bitmap.width h (Text.count tpl.strips) prior
      decide (2 ≤ Text.count tpl.strips) && Text.intOk (Text.count tpl.strips) &&
        tpl.valid tp && Text.compose tp tpl == s.bitmap
  else
    (match s.coding with | .direct => true | _ => false) &&
      (Spec.Generic.validate (genericParams p s.bitmap.width h)).isSome

/-- The symbols of a class decode: codable DW and `symOk` each. -/
def symsOk (p : Params) (h : Nat) : List Spec.Bitmap → Int → List Sym → Bool
  | _, _, [] => true
  | prior, prevW, s :: ss =>
    Text.intOk ((s.bitmap.width : Int) - prevW) && symOk p prior h s &&
      symsOk p h (prior ++ [s.bitmap]) s.bitmap.width ss

/-- The height classes decode: none empty, codable HCDH, `symsOk`. -/
def classesOk (p : Params) : List Spec.Bitmap → Nat → List HeightClass → Bool
  | _, _, [] => true
  | prior, prevH, c :: cs =>
    !c.syms.isEmpty && Text.intOk ((c.height : Int) - prevH) && symsOk p c.height prior 0 c.syms &&
      classesOk p (prior ++ c.syms.map (·.bitmap)) c.height cs

/-- **A valid plan for the arithmetic coder** (the round trip's hypothesis): SDHUFF = 0,
decodable classes, SDNUMNEWSYMS new symbols, one export flag per symbol of SDINSYMS ++
SDNEWSYMS, codable runs and SDNUMEXSYMS exported symbols. -/
def Plan.valid (p : Params) (plan : Plan) : Bool :=
  !p.huff && classesOk p p.inputSymbols 0 plan.classes &&
    (newSymbols plan).length == p.numNewSyms && plan.exportFlags.length == p.total &&
    (exportRuns plan.exportFlags).all (fun r => Text.intOk r) &&
    (exported p plan).length == p.numExSyms

/-- A symbol that is not an aggregate. -/
def Sym.notAggregate (s : Sym) : Bool :=
  match s.coding with
  | .aggregate _ => false
  | _ => true

/-- A plan without aggregate symbols (direct symbols and one-instance refinements only). -/
def Plan.noAggregate (plan : Plan) : Bool :=
  plan.classes.all fun c => c.syms.all (·.notAggregate)

/-! ## Plans from bitmaps -/

/-- Groups consecutive symbols of the same height. -/
def groupClasses : List (Spec.Bitmap × Bool) → List (Nat × List (Spec.Bitmap × Bool))
  | [] => []
  | a :: rest =>
    match groupClasses rest with
    | (h, g) :: gs =>
      if h = a.1.height then (h, a :: g) :: gs else (a.1.height, [a]) :: (h, g) :: gs
    | [] => [(a.1.height, [a])]

/-- **A plan of direct symbols** from new symbol bitmaps with their export flags, the input
symbols' export flags first: the symbols sorted (stably) by height, then width — so HCDH > 0
after the first class and DW ≥ 0 (as Huffman tables B.2–B.5 need) — and grouped into height
classes. The new symbols of the plan are in that sorted order. -/
def planOf (inputFlags : List Bool) (syms : List (Spec.Bitmap × Bool)) : Plan :=
  let sorted := syms.mergeSort fun a b =>
    a.1.height < b.1.height || (a.1.height == b.1.height && a.1.width ≤ b.1.width)
  { classes := (groupClasses sorted).map fun (h, g) => ⟨h, g.map fun q => { bitmap := q.1 }⟩,
    exportFlags := inputFlags ++ sorted.map (·.2) }

/-- `planOf` exporting every new symbol and no input symbol. -/
def planOfAll (numInputs : Nat) (syms : List Spec.Bitmap) : Plan :=
  planOf (List.replicate numInputs false) (syms.map (·, true))

/-! ## The arithmetic encoder -/

/-- `R`: the refinement contexts at `[0, R)`, the base of the integer contexts. -/
def refineBase (p : Params) : Nat := Spec.SymbolDict.refineContextCount p

/-- The start of the generic contexts in the combined layout. -/
def genericBase (p : Params) : Nat := refineBase p + intContextsSize p.codeLen

/-- The number of contexts of a dictionary in the combined layout (module doc). -/
def contextsSize (p : Params) : Nat := genericBase p + Spec.SymbolDict.genericContextCount p

/-- The `(context, decision)` pairs of one item in the combined layout. -/
def itemPairs (p : Params) : Item → List (Nat × Bool)
  | .int t v => Text.itemPairs (refineBase p) p.codeLen (.int t v)
  | .id v => Text.itemPairs (refineBase p) p.codeLen (.id v)
  | .gen w h b =>
    (Generic.encode (genericParams p w h) b).map fun q => (genericBase p + q.1, q.2)
  | .ref rp b => Refine.encode rp b
  | .agg tp tpl _ => Text.encodeItems (refineBase p) p.codeLen (Text.items tp tpl)
  | .coll _ _ _ => []

/-- **The arithmetic symbol dictionary encoder**: the `(context, decision)` pairs of a plan in
the combined layout (module doc). -/
def encodeArith (p : Params) (plan : Plan) : List (Nat × Bool) :=
  (items p plan).flatMap (itemPairs p)

/-- **The arithmetic symbol dictionary data**: the pairs coded by the reference MQ encoder
from `contextsSize p` fresh contexts, terminated with the T.88 `FLUSH`. -/
def encodeArithBytes (p : Params) (plan : Plan) : List UInt8 :=
  MQ.encodeFresh (contextsSize p) (encodeArith p plan)

/-! ## The Huffman encoder -/

/-- Zero bits from bit position `pos` up to the next byte boundary. -/
def padBits (pos : Nat) : List Bool := List.replicate ((8 - pos % 8) % 8) false

/-- Uncompressed rows, each padded to a whole byte (6.5.9, BMSIZE = 0). -/
def uncompressedBits (b : Spec.Bitmap) : List Bool :=
  b.rows.flatMap fun r => r ++ List.replicate ((8 - b.width % 8) % 8) false

/-- A collective bitmap at bit position `pos`: BMSIZE, alignment, the data (MMR when `mmr`
and the MMR data is not empty, else uncompressed). -/
def collBits (tb : Spec.SymbolDict.HuffTables) (mmr : Bool) (pos : Nat) (b : Spec.Bitmap) :
    Option (List Bool) :=
  let bytes := Mmr.encodeBytes b false
  if mmr && !bytes.isEmpty then
    (Huffman.encode tb.bmSize (some (bytes.length : Int))).map fun c =>
      c ++ padBits (pos + c.length) ++ Spec.MQ.bitsOf bytes
  else
    (Huffman.encode tb.bmSize (some 0)).map fun c =>
      c ++ padBits (pos + c.length) ++ uncompressedBits b

/-- The bits of text region items from position `pos` and refinement contexts `gr`, with the
contexts afterwards. -/
def huffTextItems (tp : Spec.Text.Params) (tb : Spec.Text.HuffTables) :
    Nat → Spec.MQ.Contexts → List Text.Item → Option (List Bool × Spec.MQ.Contexts)
  | _, gr, [] => some ([], gr)
  | pos, gr, it :: rest =>
    match Text.huffItem tp tb pos gr it with
    | none => none
    | some (bs, gr) => (huffTextItems tp tb (pos + bs.length) gr rest).map fun r => (bs ++ r.1, r.2)

/-- The bits of one item at position `pos` with refinement contexts `gr` (module doc). -/
def huffItem (p : Params) (tb : Spec.SymbolDict.HuffTables) (mmr : Bool) (pos : Nat)
    (gr : Spec.MQ.Contexts) : Item → Option (List Bool × Spec.MQ.Contexts)
  | .int t v =>
    let bits := match t with
      | .iadh => Huffman.encode tb.dh v
      | .iadw => Huffman.encode tb.dw v
      | .iaai => Huffman.encode tb.aggInst v
      | .iaex => Huffman.encode Spec.Huffman.codedB1 v
      | .iardx => Huffman.encode Spec.Huffman.codedB15 v
      | .iardy => Huffman.encode Spec.Huffman.codedB15 v
      | _ => none
    bits.map (·, gr)
  | .id v => (Text.rawBits (max p.codeLen 1) (some (v : Int))).map (·, gr)
  | .gen _ _ _ => none
  | .ref rp b => Text.huffItem (aggParams p 0 0 0 []) (Spec.SymbolDict.aggTables p) pos gr (.ref rp b)
  | .agg tp tpl _ => huffTextItems tp (Spec.SymbolDict.aggTables p) pos gr (Text.items tp tpl)
  | .coll _ _ b => (collBits tb mmr pos b).map (·, gr)

/-- The bits of a list of items from position `pos` and contexts `gr`. -/
def huffItems (p : Params) (tb : Spec.SymbolDict.HuffTables) (mmr : Bool) :
    Nat → Spec.MQ.Contexts → List Item → Option (List Bool)
  | _, _, [] => some []
  | pos, gr, it :: rest =>
    match huffItem p tb mmr pos gr it with
    | none => none
    | some (bs, gr) => (huffItems p tb mmr (pos + bs.length) gr rest).map (bs ++ ·)

/-- **The Huffman symbol dictionary encoder**: the bits of a plan with the dictionary tables
`tb` (collective bitmaps MMR-coded when `mmr`), fresh refinement contexts, padded to a byte
boundary; `none` when a value is not codable (module doc). -/
def encodeHuffman (p : Params) (tb : Spec.SymbolDict.HuffTables) (plan : Plan)
    (mmr : Bool := false) : Option (List Bool) :=
  (huffItems p tb mmr 0 (Spec.MQ.freshContexts (Spec.SymbolDict.refineContextCount p))
    (items p plan)).map fun bs => bs ++ padBits bs.length

/-- The Huffman dictionary data as bytes. -/
def encodeHuffmanBytes (p : Params) (tb : Spec.SymbolDict.HuffTables) (plan : Plan)
    (mmr : Bool := false) : Option (List UInt8) :=
  (encodeHuffman p tb plan mmr).map Huffman.encodeBytes

end JBIG2.Encode.SymbolDict
