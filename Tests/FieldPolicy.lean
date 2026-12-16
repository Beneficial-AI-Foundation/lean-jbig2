import Tests.Decode
import JBIG2Spec.Decode
import JBIG2Encode.Encode

/-!
# Numeric and conditional field policy (Plan §8, T.88 B.2, 6.4, 6.5, 7.4)

Separate conforming boundary cases from robustness probes. In particular,
a value can fit an encoder's offset field without fitting B.2's signed
domain. A decodable arithmetic text plan can also violate Table 11.

For 8.6h2c, record actual behavior in both option presets. Compare
refinement slice endpoints to the declared size independently of the MQ
lookahead position. The same Huffman refinement reader serves dictionary
one-instance refinement and text.
-/

namespace JBIG2.Tests.FieldPolicy

open Spec.Huffman (CodedTable codedB1 codedB2 codedB15)
private abbrev Bytes := List UInt8

-- B.1 upper starts at 65808. B.15 lower starts at -25. Both use
-- 32-bit offsets. Pin the lead, offset, decoded value and bit count.
private def integer (upper : Bool) (v : Int) (offset : Nat) : Bool := Id.run do
  let cs := if upper then codedB1 else codedB15
  let lead := if upper then [true,true,true] else List.replicate 6 true ++ [false]
  let some bits := Encode.Huffman.encode cs (some v) | return false
  let reader := BitReader.ofByteArray (pack (Encode.Mmr.packBits bits))
  let .ok (x,s) := (Huffman.FastTable.ofCoded cs).decodeNoOOB reader | return false
  return bits == lead ++ Spec.Huffman.codeBits 32 offset && x == v &&
    s.bpos == lead.length + 32 && Spec.Huffman.decode cs bits == some (some v,[])

private def signed : List (String × Bool) :=
  [ ("B.1 signed maximum",integer true 2147483647 (2147483647-65808)),
    ("B.15 signed minimum",integer false (-2147483648) (2147483648-25)),
    ("B.1 above signed maximum",integer true 2147483648 (2147483648-65808)),
    ("B.15 below signed minimum",integer false (-2147483649) (2147483649-25)),
    ("B.1 all offset bits",integer true 4295033103 4294967295),
    ("B.15 all offset bits",integer false (-4294967320) 4294967295),
    ("B.1 offset overflow",(Encode.Huffman.encode codedB1 (some 4295033104)).isNone),
    ("B.15 offset overflow",(Encode.Huffman.encode codedB15 (some (-4294967321))).isNone) ]

private def rp : Refine.Params :=
  {width := 1,height := 1,grTemplate := 1,reference := Bitmap.alloc 1 1 false,atPixels := []}

private def refineTables (cs : CodedTable) : Text.HuffTables :=
  let t := Huffman.FastTable.ofCoded cs
  {fs := t,ds := t,dt := t,rdw := t,rdh := t,rdx := t,rdy := t,rsize := t,symCodes := t}

-- Size codes used here occupy at most one byte. Successful results must
-- advance past exactly the declared number of bytes, preserving the tail.
private def slice (cs : CodedTable) (size : Option Int) (payload : Bytes)
    (want : Except Error Bool) : Bool := Id.run do
  let some bits := Encode.Huffman.encode cs size | return false
  let br := BitReader.ofByteArray (pack (Encode.Mmr.packBits bits ++ payload)) .text
  let tb := refineTables cs
  let n := Refine.contextCount rp
  let a := Text.huffRefine tb rp ⟨br,MQ.freshContexts n⟩
  let b := Spec.Diagnostic.TextHuff.huffRefine tb.toSpec rp.toSpec ⟨br,Spec.MQ.freshContexts n⟩
  match a,b,want with
  | .error e,.error f,.error w => return e == w && f == w
  | .ok (x,s),.ok (y,t),.ok pixel =>
    let stop := 8*(1+(size.getD 0).toNat)
    return bits.length ≤ 8 && x.toSpec == y && y == Spec.Bitmap.new 1 1 pixel &&
      s.br.bpos == stop && t.br.bpos == stop && s.br.stop == br.stop && t.br.stop == br.stop &&
      s.br.data == br.data && t.br.data == br.data && s.gr.size == n && t.gr.length == n
  | _,_,_ => return false

private def slices : List (String × Bool) :=
  let data := Encode.Refine.encodeBytes rp.toSpec (.new 1 1 false)
  let size := (data.length : Int)
  [ ("exact terminated MQ block",slice codedB1 (some size) (data ++ [0x69]) (.ok false)),
    ("extra bytes inside size",slice codedB1 (some (size+2)) (data ++ [0,0x7E,0x69]) (.ok false)),
    ("virtual fill with no physical bytes",slice codedB1 (some 0) [] (.ok true)),
    ("zero size ignores next byte",slice codedB1 (some 0) [0,0] (.ok true)),
    ("one byte without termination",slice codedB1 (some 1) [0,0xFF] (.ok false)),
    ("size larger than available",slice codedB1 (some 2) [0xFF] (.error (.truncated .text 1 2 1))),
    ("negative refinement size",slice codedB15 (some (-1)) [] (.error (.malformed .text 0 0 7))),
    ("OOB refinement size",slice codedB2 none [] (.error (.malformed .text 0 13 1))) ]

private inductive Want where
  | page (b : Spec.Bitmap)
  | malformed (stage : Stage) (a b : Nat)
  | truncated (stage : Stage) (a b : Nat)
  deriving Repr

private abbrev Probe := String × ByteArray × Want

private def probe (label : String) (sd : Bytes) (text : Option Bytes) (want : Want)
    (w : Nat := 1) (h : Nat := 6) : Probe :=
  let first := [Decode.seg 0 .pageInfo 1 (Decode.pageInfo w h),
    Decode.seg 1 .symbolDict 1 sd (retain := Decode.ret true false)]
  let middle := match text with
    | some data => [Decode.seg 2 .immediateLosslessText 1 data (refs := [1])]
    | none => []
  (label,Decode.mkFile (first ++ middle ++ [Decode.seg 3 .endOfPage 1 [],
    Decode.seg 4 .endOfFile 0 []]) 1,want)

private def agrees (data : ByteArray) (want : Want) (opt : DecodeOptions) : Bool :=
  match decodeFile Limits.default data opt,Spec.decodeFile Limits.default data opt,want with
  | .ok a,.ok b,.page img =>
    a.size == 1 && b.size == 1 && (a.all fun p => p.bitmap.toSpec == img) &&
      (b.all fun p => p.bitmap == img)
  | .error e,.error f,.malformed st a b => e == f && e == Error.malformed st e.offset a b
  | .error e,.error f,.truncated st a b => e == f && e == Error.truncated st e.offset a b
  | _,_,_ => false

private def ink := Spec.Bitmap.new 1 1 true
private def paper := Spec.Bitmap.new 1 1 false
private def blank := Want.page (.new 1 6 false)
private def dot (row : Nat) := Want.page (.ofFn 1 6 fun _ y => y == row)
private def region := Encode.textHeader ⟨1,6,0,0,.or⟩
private def dict := Encode.dictionaryData ink

private def arith (hd : TextRegionHeader) (its : List Encode.Text.Item) : Bytes :=
  let p := Spec.Text.Params.ofHeader hd [ink] 0
  Encode.serTextRegionHeader hd ++ Encode.MQ.encodeFresh (Encode.Text.contextsSize p)
    (Encode.Text.encodeItems (Encode.Text.refineBase p) 0 its)

-- STRIPT = (-0 + 1) * 2. The two in-strip positions are y = 2,3.
private def curHeader : TextRegionHeader :=
  {region with flags := {region.flags with logStrips := 1}}

private def curPlan (t : Int) : Encode.Text.Plan :=
  {dt0 := 0,strips := [{dt := 1,insts := [{s := 0,t,id := 0}]}]}

private def curT (t : Option Int) : Bytes :=
  arith curHeader [.int .iadt (some 0),.int .iadt (some 1),.int .iafs (some 0),
    .int .iait t,.id 0,.int .iads none]

private def coordChecks : List (String × Bool) :=
  let p := Spec.Text.Params.ofHeader curHeader [ink] 0
  [ ("IAIT accepts -1 in arithmetic plan", (curPlan (-1)).valid p),
    ("IAIT accepts 2 in arithmetic plan", (curPlan 2).valid p),
    ("raw CURT rejects -1", (Encode.Text.rawBits 1 (some (-1))).isNone),
    ("raw CURT/RI rejects 2", (Encode.Text.rawBits 1 (some 2)).isNone),
    ("raw CURT 7 fits three bits", (Encode.Text.rawBits 3 (some 7)) == some [true,true,true]),
    ("raw CURT 8 exceeds three bits", (Encode.Text.rawBits 3 (some 8)).isNone) ]

-- RI = 0 uses the black source. Any nonzero RI reaches the white
-- refinement in the current arithmetic decoder. RA1 is the only AT
-- constrained to be causal. RA2 is in the separate reference bitmap.
private def riText (ri : Option Int) (a1 : ATPixel := ⟨-1,0⟩)
    (a2 : ATPixel := ⟨0,0⟩) (dw : Int := 0) : Bytes :=
  let hd := {region with flags := {region.flags with refine := true},refAtPixels := [a1,a2]}
  let p := Spec.Text.Params.ofHeader hd [ink] 0
  let tail : List Encode.Text.Item := if ri == some 0 || ri.isNone then [] else
    [.int .iardw (some dw),.int .iardh (some 0),.int .iardx (some 0),.int .iardy (some 0),
     .ref (Spec.Text.refineParams p ink dw 0 0 0) paper]
  arith hd ([.int .iadt (some 1),.int .iadt (some 1),.int .iafs (some 0),.id 0,
    .int .iari ri] ++ tail ++ [.int .iads none])

private def numericFiles : List Probe :=
  [ probe "CURT lower" dict (some (curT (some 0))) (dot 2),
    probe "CURT upper" dict (some (curT (some 1))) (dot 3),
    probe "CURT negative" dict (some (curT (some (-1)))) (dot 1),
    probe "CURT past strip" dict (some (curT (some 2))) (dot 4),
    probe "CURT OOB" dict (some (curT none)) (.malformed .text 7 1),
    probe "RI zero" dict (some (riText (some 0))) (dot 0),
    probe "RI one" dict (some (riText (some 1))) blank,
    probe "RI two" dict (some (riText (some 2))) blank,
    probe "RI negative" dict (some (riText (some (-1)))) blank,
    probe "RI OOB" dict (some (riText none)) (.malformed .text 8 1),
    probe "RA1 unused" dict (some (riText (some 0) ⟨0,0⟩)) (dot 0),
    probe "RA1 active" dict (some (riText (some 1) ⟨0,0⟩)) (.malformed .text 0 4),
    probe "RA2 signed limits" dict (some (riText (some 1) ⟨-1,0⟩ ⟨127,-128⟩)) blank,
    probe "negative refined width" dict (some (riText (some 1) (dw := -2))) (.malformed .text 0 3) ]

-- Supply the explicit zero export run even in an empty dictionary. No
-- symbol bitmap is entered, so the AT probes isolate unused coordinates.
private def emptyDict (hd : SymbolDictHeader) : Bytes :=
  let h := {hd with numExSyms := 0,numNewSyms := 0}
  let p := Spec.SymbolDict.Params.ofHeader h []
  let zero := Encode.SymbolDict.itemPairs p (.int .iaex (some 0))
  Encode.serSymbolDictHeader h ++ Encode.MQ.encodeFresh (Encode.SymbolDict.contextsSize p) zero

private def dictionaryFiles : List Probe :=
  let base := Encode.dictionaryHeader
  let template1 := {base with flags := {base.flags with template := 1},atPixels := [⟨0,0⟩]}
  let ra := {base with flags := {base.flags with refAgg := true},refAtPixels := [⟨0,0⟩,⟨0,0⟩]}
  let legacy := {base with
    flags := {base.flags with template := 0,rTemplate := 1},
    atPixels := [⟨3,-1⟩,⟨-3,-1⟩,⟨2,-2⟩,⟨-2,-2⟩]}
  let active := Encode.serSymbolDictHeader {base with atPixels := [⟨0,0⟩]} ++
    dict.drop base.flags.headerSize
  let arithSelectors := {base.flags with
    huffDH := 3,huffDW := 3,huffBMSize := true,huffAggInst := true}
  let huff (word : Nat) := be16 word ++ Decode.huffDictData.drop 2
  [probe "unused generic AT (0,0)" (emptyDict template1) none blank,
   probe "active generic AT (0,0)" active none (.malformed .symbolDict 3 11),
   probe "unused dictionary RA1" (emptyDict ra) none blank,
   probe "042_22 flags 1000" (emptyDict legacy) none blank,
   probe "arithmetic ignores Huffman selectors" (be16 arithSelectors.encode ++ dict.drop 2)
     (some (curT (some 0))) (dot 2),
   probe "SDTEMPLATE nonzero for Huffman" (huff 0x0401) none blank,
   probe "SDRTEMPLATE without aggregation" (huff 0x1001) none blank,
   probe "AGGINST still consumes a table" (huff 0x0081) none (.malformed .symbolDict 0 20),
   probe "03FD context flags checked first" (huff 0x03FD) none (.malformed .symbolDict 0 23),
   probe "context retained without aggregation" (huff 0x0201) none (.malformed .symbolDict 1 23),
   probe "reserved dictionary selector" (huff 9) none (.malformed .segment 9 2),
   probe "reserved dictionary flag" (huff 0x2001) none (.malformed .segment 0x2001 1)]

-- Replace the two flags words, preserving symbol IDs and the text body.
-- 0001/1540 is the pair from 042_11. Corner 00 is bottom left.
private def textFiles : List Probe :=
  let data := Decode.textData
  let file (name : String) (fl hf : Nat) (want : Want) :=
    probe name Decode.huffDictData
      (some (data.take 17 ++ be16 fl ++ be16 hf ++ data.drop 21)) want 12 6
  let output (fl : Nat) :=
    let hd := {Decode.textHeader with flags := decodeTextFlags fl}
    let p := Spec.Text.Params.ofHeader hd Decode.handSymbols 1
    Want.page (Encode.Text.compose p Decode.textPlan)
  [file "042_11 flags 0001/1540" 1 0x1540 (output 1),
   file "no refinement, nonzero SBRTEMPLATE" 0x8011 0 (output 0x8011),
   file "unused custom RDW still consumes table" 0x11 0x00C0 (.malformed .text 0 20),
   file "unused custom RSIZE still consumes table" 0x11 0x4000 (.malformed .text 0 20),
   file "reserved RDW selector" 0x11 0x0080 (.malformed .segment 0x0080 2),
   file "reserved text Huffman flag" 0x11 0x8000 (.malformed .segment 0x8000 1)]

-- A one-bit CURT (1) and ID (0) followed by a single RI bit.
-- After B.1 RSIZE the reader must align, skip the declared slice
-- and find the strip terminator there. Use a black reference here.
private def huffBody (refined : Bool) (size : Nat) (payload : Bytes) (close := true) : Bytes :=
  let hd := {region with
    flags := {region.flags with huff := true,refine := true,rTemplate := 1,logStrips := 1},
    huffFlags := Decode.textHeader.huffFlags}
  let ids := Encode.Mmr.packBits (Decode.runLengthBits [(1,1)] ++ [false])
  let dt := Spec.Huffman.codedB11
  let start := (Encode.Huffman.encodeSeq [(dt,some 1),(dt,some 1),
    (Spec.Huffman.codedB6,some 0)]).getD [] ++ [true,false,refined]
  let endBits := if close then (Encode.Huffman.encode Spec.Huffman.codedB8 none).getD [] else []
  let body := if refined then
    let delta := (Encode.Huffman.encode Spec.Huffman.codedB14 (some 0)).getD []
    let bytes := (Encode.Huffman.encode codedB1 (some (size : Int))).getD []
    Encode.Mmr.packBits (start ++ delta ++ delta ++ delta ++ delta ++ bytes) ++ payload ++
      Encode.Mmr.packBits endBits
    else Encode.Mmr.packBits (start ++ endBits)
  Encode.serTextRegionHeader hd ++ ids ++ body

private def refinementFiles : List Probe :=
  let coded := Encode.Refine.encodeBytes {rp.toSpec with reference := ink} paper
  [probe "raw RI zero, CURT one" dict (some (huffBody false 0 [])) (dot 1),
   probe "raw RI one, exact size" dict (some (huffBody true coded.length coded)) blank,
   probe "raw RI one, zero size" dict (some (huffBody true 0 [])) (dot 1),
   probe "extra bytes before DS" dict (some (huffBody true (coded.length+2) (coded ++ [0xAA,0x11]))) blank,
   probe "short refinement data" dict (some (huffBody true 2 [0] false)) (.truncated .text 2 1)]

private def probes := numericFiles ++ dictionaryFiles ++ textFiles ++ refinementFiles
private def checks := signed ++ slices ++ coordChecks

/-- Exercise both public file decoders with both option presets. -/
def run : IO Nat := do
  let mut failures := 0
  for (name,ok) in checks do
    unless ok do
      failures := failures+1
      IO.eprintln s!"field policy {name} failed"
  for (name,data,want) in probes do
    for (mode,opt) in [("strict",DecodeOptions.strict),("lenient",DecodeOptions.lenient)] do
      unless agrees data want opt do
        failures := failures+1
        IO.eprintln s!"field policy {name} {mode} expected {repr want} and decoder agreement"
  return failures

end JBIG2.Tests.FieldPolicy
