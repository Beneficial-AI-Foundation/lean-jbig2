import JBIG2.SymbolDict

/-!
# Symbol dictionary segments (Plan.md §3, §5.2 "Symbol dictionaries and text regions"; T.88 7.4.2; task 5.6)

`decodeSymbolSegment L data referred` decodes the data of a symbol dictionary segment
(type 0) into a `SymbolDictionary`: its exported symbols (SDEXSYMS, a shared `Array Bitmap`)
and, when the header's "bitmap coding context retained" bit is 1, the bitmap coding contexts
to retain. `referred` lists what the segment's referred-to segments provide, **in the order
of reference** (7.2.5): the symbols of a symbol dictionary or the lookup table of a code
table segment (`Referred`). The control procedure (`JBIG2/Decode.lean`) builds it from its
store.

## The procedure (7.4.2.2)

1. The data header (7.4.2.1, `parseSymbolDictHeader`, task 1.5).
2. **Huffman table selection (7.4.2.1.6)**, only when SDHUFF = 1: SDHUFFDH (0 → B.4,
   1 → B.5, 3 → user), SDHUFFDW (0 → B.2, 1 → B.3, 3 → user), SDHUFFBMSIZE (0 → B.1,
   1 → user), SDHUFFAGGINST (0 → B.1, 1 → user), in this order; each "user" selector takes
   the **next** referred code table segment in the order of reference (jbig2dec
   `jbig2_find_table` with a running index, SerenityOS, hayro). A selector that wants a
   table when none is left: `malformed`, stage `symbolDict`, `b` = 20, `a` = the index of
   the missing table. The selectors are read whatever SDREFAGG is (as all three sources).
   With SDHUFF = 0 the selector bits are ignored (jbig2dec rejects non-zero SDHUFFDH/DW
   there; SerenityOS and hayro ignore them; the T.88 text was not read).
3. **Input symbols** SDINSYMS (7.4.2.2 step 2): the concatenation of the exported symbols
   of the referred symbol dictionaries, in the order of reference. SDNUMINSYMS is summed in
   `Nat` and checked against `Limits.maxSymbolsTotal` **before** the array of pointers is
   built (`limitExceeded .symbolsTotal`); the bitmaps are shared, never copied. The decoder
   itself (`SymbolDict.checkDict`) then checks SDNUMNEWSYMS, SDNUMEXSYMS against
   `maxSymbolsPerDict`, SDNUMINSYMS + SDNUMNEWSYMS against `maxSymbolsTotal` and the symbol
   code length SBSYMCODELEN = ⌈log₂(SDNUMINSYMS + SDNUMNEWSYMS)⌉ ≤ 63.
4. **Bitmap coding contexts (7.4.2.2 steps 3, 4, 7; E.3.7, E.3.8)**. "Bitmap coding context
   used" (flags bit 8): the generic and refinement region contexts start as those retained
   by the **last referred-to symbol dictionary** (in the order of reference), which must
   have had "retained" set (else `b` = 21) and the same SDHUFF, SDREFAGG, SDTEMPLATE,
   SDRTEMPLATE and AT pixels, direct and refinement (else `b` = 22; SerenityOS checks the
   same list, quoting the text). Otherwise they are fresh. The integer contexts are always
   fresh (step 5). "Retained" (bit 9): the contexts at the end of decoding are kept with the
   dictionary (`SymbolContexts`). jbig2dec does not implement either bit (it stops with
   "NYI"). Either bit with SDHUFF = 1 and SDREFAGG = 0 (no arithmetic-coded bitmap at all)
   is `b` = 23, as SerenityOS.
5. The symbol dictionary decoding procedure (6.5): `SymbolDict.decodeArith` (SDHUFF = 0)
   with the contexts placed in its layout (`JBIG2/SymbolDict.lean` module doc: the generic
   contexts as `gb`, the refinement contexts as the prefix `[0, R)` of the MQ decoder's
   array, the integer contexts fresh after them), or `SymbolDict.decodeHuffman` (SDHUFF = 1,
   the refinement contexts as `gr`).

Retained contexts keep the generic set (SDHUFF = 0) and the refinement set (`[0, R)`, empty
when SDREFAGG = 0); the generic set is unused and carried unchanged when SDREFAGG = 1, as in
the decoder.

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
This follows jbig2dec `jbig2_symbol_dict.c` (`jbig2_symbol_dictionary`), SerenityOS
`JBIG2Loader.cpp` (`decode_symbol_dictionary`, which quotes 7.4.2.2) and hayro-jbig2 at the
commits pinned in `docs/standard.md` §1.2, read only, nothing copied.
-/

namespace JBIG2

/-- The bitmap coding contexts a symbol dictionary retains (7.4.2.2 step 7, E.3.8), with the
parameters a later dictionary using them must repeat (step 3). -/
structure SymbolContexts where
  /-- SDHUFF of the retaining dictionary. -/
  huff : Bool
  /-- SDREFAGG. -/
  refAgg : Bool
  /-- SDTEMPLATE. -/
  template : Nat
  /-- SDRTEMPLATE. -/
  rTemplate : Nat
  /-- SDAT. -/
  atPixels : List ATPixel
  /-- SDRAT. -/
  rAtPixels : List ATPixel
  /-- The generic region contexts (GB_stats; empty with SDHUFF = 1). -/
  gb : ByteArray
  /-- The generic refinement region contexts (GR_stats; empty with SDREFAGG = 0). -/
  gr : ByteArray

/-- A decoded symbol dictionary segment: its exported symbols (shared) and the contexts it
retains, if its "retained" bit is 1. -/
structure SymbolDictionary where
  /-- SDEXSYMS, the exported symbols. -/
  symbols : Array Bitmap
  /-- The retained bitmap coding contexts (`none` when the "retained" bit is 0). -/
  contexts : Option SymbolContexts

/-- The bytes a stored dictionary counts towards `Limits.maxRetainedBytes`: the packed data
of its exported symbols and its retained contexts. A symbol re-exported by a later
dictionary is shared but counted again (an over-estimate, never an under-estimate). -/
def SymbolDictionary.bytes (d : SymbolDictionary) : Nat :=
  d.symbols.foldl (fun n b => n + b.data.size) 0 +
    (match d.contexts with
     | some c => c.gb.size + c.gr.size
     | none => 0)

/-- What a referred-to segment provides to a symbol dictionary or text region segment. -/
inductive Referred where
  /-- A symbol dictionary (type 0). -/
  | dict (d : SymbolDictionary)
  /-- The lookup table of a code table segment (type 53). -/
  | table (ft : Huffman.FastTable)

namespace Referred

/-- The referred symbol dictionaries, in order. -/
def dicts (rs : List Referred) : List SymbolDictionary :=
  rs.filterMap fun | .dict d => some d | .table _ => none

/-- The referred code tables, in order. -/
def tables (rs : List Referred) : List Huffman.FastTable :=
  rs.filterMap fun | .table t => some t | .dict _ => none

/-- The number of symbols of the referred dictionaries, summed in `Nat`. -/
def numSymbols (rs : List Referred) : Nat :=
  (dicts rs).foldl (fun n d => n + d.symbols.size) 0

/-- The concatenation of the referred dictionaries' symbols, in the order of reference
(SDINSYMS, SBSYMS). Only the arrays of pointers are built; the bitmaps are shared. -/
def symbols (rs : List Referred) : Array Bitmap :=
  (dicts rs).foldl (fun acc d => acc ++ d.symbols) #[]

end Referred

/-- Standard table B.`n` (`1 ≤ n ≤ 15`); `malformed` at `offset` for any other `n`
(unreachable from the selectors). -/
def standardTable (stage : Stage) (n offset : Nat) : Except Error Huffman.FastTable :=
  match Huffman.standardFast n with
  | some t => .ok t
  | none => .error (Error.malformed stage offset n 19)

/-- One Huffman table selector: `user` takes the next referred table (`tables[k]`, the index
`k` advances), otherwise standard table B.`std`. A missing user table is `malformed`, `b` =
20, `a` = `k`. -/
def selectTable (stage : Stage) (tables : List Huffman.FastTable) (offset : Nat) (user : Bool)
    (std : Nat) (k : Nat) : Except Error (Huffman.FastTable × Nat) :=
  if user then
    match tables[k]? with
    | some t => .ok (t, k + 1)
    | none => .error (Error.malformed stage offset k 20)
  else do
    let t ← standardTable stage std offset
    pure (t, k)

namespace SymbolSegment

/-- 7.4.2.1.6: the tables of a Huffman dictionary from its flags and the referred tables,
in the order SDHUFFDH, SDHUFFDW, SDHUFFBMSIZE, SDHUFFAGGINST (module doc). -/
def selectTables (fl : SymbolDictFlags) (tables : List Huffman.FastTable) (offset : Nat) :
    Except Error SymbolDict.HuffTables := do
  let sel := selectTable .symbolDict tables offset
  let (dh, k) ← sel (fl.huffDH == 3) (if fl.huffDH == 1 then 5 else 4) 0
  let (dw, k) ← sel (fl.huffDW == 3) (if fl.huffDW == 1 then 3 else 2) k
  let (bmSize, k) ← sel fl.huffBMSize 1 k
  let (aggInst, _) ← sel fl.huffAggInst 1 k
  pure { dh, dw, bmSize, aggInst }

/-- Whether retained contexts were produced with the parameters of header `hd` (7.4.2.2
step 3). -/
def sameParams (c : SymbolContexts) (hd : SymbolDictHeader) : Bool :=
  c.huff == hd.flags.huff && c.refAgg == hd.flags.refAgg && c.template == hd.flags.template &&
    c.rTemplate == hd.flags.rTemplate && c.atPixels == hd.atPixels &&
    c.rAtPixels == hd.refAtPixels

/-- The contexts a dictionary starts from (module doc, step 4): with "used", those retained
by the last referred dictionary (checked); otherwise `none` (fresh). -/
def startContexts (hd : SymbolDictHeader) (dicts : List SymbolDictionary) (offset : Nat) :
    Except Error (Option SymbolContexts) :=
  if !hd.flags.ctxUsed then .ok none
  else
    match dicts.getLast? with
    | some { contexts := some c, .. } =>
      if sameParams c hd then .ok (some c)
      else .error (Error.malformed .symbolDict offset 0 22)
    | some { contexts := none, .. } => .error (Error.malformed .symbolDict offset 1 21)
    | none => .error (Error.malformed .symbolDict offset 0 21)

/-- The contexts to retain, built from the header and the final context arrays. -/
def retained (hd : SymbolDictHeader) (gb gr : ByteArray) : SymbolContexts where
  huff := hd.flags.huff
  refAgg := hd.flags.refAgg
  template := hd.flags.template
  rTemplate := hd.flags.rTemplate
  atPixels := hd.atPixels
  rAtPixels := hd.refAtPixels
  gb := gb
  gr := gr

/-- The arithmetic path (SDHUFF = 0): limits first (`SymbolDict.checkDict`), then
`SymbolDict.decodeArith` with the generic contexts `gb` and the refinement contexts placed
before fresh integer contexts (module doc). Returns the result and the final generic and
refinement contexts. The started contexts must have the sizes of this dictionary's
parameters (`sameParams` guarantees it; otherwise `b` = 22). -/
def decodeArith (L : Limits) (hd : SymbolDictHeader) (inputs : Array Bitmap) (r : Reader)
    (start : Option SymbolContexts) :
    Except Error (SymbolDict.Result × ByteArray × ByteArray) := do
  SymbolDict.checkDict L hd inputs.size r.pos
  let p := SymbolDict.Params.ofHeader hd inputs (some L)
  let R := SymbolDict.refineContextCount p
  let (gb, gr) ← match start with
    | some c =>
      if c.gb.size = SymbolDict.genericContextCount p ∧ c.gr.size = R then pure (c.gb, c.gr)
      else throw (Error.malformed .symbolDict r.pos 1 22)
    | none => pure (SymbolDict.freshGeneric p, MQ.freshContexts R)
  let cx := gr ++ MQ.freshContexts (IntDecode.intContextsSize p.codeLen)
  let (res, st) ← SymbolDict.decodeArith p (MQ.Dec.ofReader r cx) gb
  pure (res, st.gb, st.d.cx.extract 0 R)

/-- The Huffman path (SDHUFF = 1): limits first, the selected tables, the refinement
contexts `gr` (fresh or retained). Returns the result and the final refinement contexts. -/
def decodeHuffman (L : Limits) (hd : SymbolDictHeader) (inputs : Array Bitmap)
    (tb : SymbolDict.HuffTables) (r : Reader) (start : Option SymbolContexts) :
    Except Error (SymbolDict.Result × ByteArray) := do
  SymbolDict.checkDict L hd inputs.size r.pos
  let p := SymbolDict.Params.ofHeader hd inputs (some L)
  let R := SymbolDict.refineContextCount p
  let gr ← match start with
    | some c =>
      if c.gr.size = R then pure c.gr
      else throw (Error.malformed .symbolDict r.pos 1 22)
    | none => pure (MQ.freshContexts R)
  let (res, _, gr') ← SymbolDict.decodeHuffman p tb (BitReader.ofReader r .symbolDict) gr
  pure (res, gr')

end SymbolSegment

/-- **Decodes a symbol dictionary segment** (7.4.2; module doc) from its data `data` and what
its referred-to segments provide, in the order of reference. -/
def decodeSymbolSegment (L : Limits) (data : Reader) (referred : List Referred) :
    Except Error SymbolDictionary := do
  let (hd, r) ← parseSymbolDictHeader data
  let fl := hd.flags
  if fl.huff && !fl.refAgg && (fl.ctxUsed || fl.ctxRetained) then
    throw (Error.malformed .symbolDict data.pos (if fl.ctxUsed then 0 else 1) 23)
  let dicts := Referred.dicts referred
  let n := Referred.numSymbols referred
  L.check .symbolsTotal n .symbolDict r.pos
  let inputs := Referred.symbols referred
  let start ← SymbolSegment.startContexts hd dicts data.pos
  if fl.huff then
    let tb ← SymbolSegment.selectTables fl (Referred.tables referred) data.pos
    let (res, gr) ← SymbolSegment.decodeHuffman L hd inputs tb r start
    pure { symbols := res.exported,
           contexts := if fl.ctxRetained then some (SymbolSegment.retained hd .empty gr)
             else none }
  else
    let (res, gb, gr) ← SymbolSegment.decodeArith L hd inputs r start
    pure { symbols := res.exported,
           contexts := if fl.ctxRetained then some (SymbolSegment.retained hd gb gr) else none }

end JBIG2
