import Tests.Decode
import JBIG2Spec.Decode

/-!
# User Huffman table selection (Plan §8, T.88 B.2–4, 7.1, 7.4.2.1.6 and 7.4.3.1.6)

Only DW and DS require a usable OOB code. The other ten slots forbid it.
Test the selector order independently of decoding. In complete files, use
a no-OOB DT replacement alongside the original nonconforming sample and
distinguish admitting a table from decoding an unexpected OOB value.

The malformed-input expectations document current behavior for 8.6h2c.
-/

namespace JBIG2.Tests.Selectors

open Encode.File (UserTable sampleTable)
open Spec.Huffman (CodedTable assignCodes)

private abbrev Bytes := List UInt8

/-- Same four normal lines and exact high endpoint as the original
sample, without its out-of-band line. -/
def dtTable : UserTable :=
  { sampleTable with header := {sampleTable.header with oob := false}, oobPref := 0 }

private def codes (u : UserTable) : CodedTable := (assignCodes u.toTable).getD []

private def activeOOB (u : UserTable) : Bool :=
  (Encode.Huffman.encode (codes u) none).isSome

private def valid (u : UserTable) (need : Bool) : Bool :=
  u.chainOk && u.fieldsOk && u.exactHigh && (assignCodes u.toTable).isSome &&
  u.header.oob == need && activeOOB u == need

-- Unique normal values make the order observable even for the four
-- refinement tables, usually all B.14. Only index 1 is DW or DS.
private def tagged (i : Nat) (oob : Bool) : UserTable :=
  { header := {oob, prefixSize := 2, rangeSize := 1, low := i, high := (i : Int) + 1},
    lines := [(2,0)], lowerPref := 2, upperPref := 2, oobPref := if oob then 2 else 0 }

private def tags (n : Nat) : List UserTable :=
  (List.range n).map fun i => tagged i (i == 1)

private def allText : TextHuffFlags :=
  {fs := 3, ds := 3, dt := 3, rdw := 3, rdh := 3, rdx := 3, rdy := 3, rsize := 1}

private def allDict : SymbolDictFlags :=
  {Decode.huffDictFlags with
    refAgg := true, huffDH := 3, huffDW := 3,
    huffBMSize := true, huffAggInst := true}

private def selected (text : Bool) (us : List UserTable) : Bool :=
  let n := if text then 8 else 4
  let cs := us.map codes
  let ts := cs.map Huffman.FastTable.ofCoded
  let want := cs.take n
  let err := Error.malformed (if text then .text else .symbolDict) 73 us.length 20
  if text then
    match TextSegment.selectTables allText ts 73 (Huffman.FastTable.ofCoded []),
        Spec.TextSegment.selectTables allText cs 73 [] with
    | .error e, .error f => us.length < n && e == err && f == err
    | .ok a, .ok b =>
      [a.fs,a.ds,a.dt,a.rdw,a.rdh,a.rdx,a.rdy,a.rsize].map (·.codes) == want &&
      [b.fs,b.ds,b.dt,b.rdw,b.rdh,b.rdx,b.rdy,b.rsize] == want
    | _,_ => false
  else
    match SymbolSegment.selectTables allDict ts 73,
        Spec.SymbolSegment.selectTables allDict cs 73 with
    | .error e, .error f => us.length < n && e == err && f == err
    | .ok a, .ok b =>
      [a.dh,a.dw,a.bmSize,a.aggInst].map (·.codes) == want &&
      [b.dh,b.dw,b.bmSize,b.aggInst] == want
    | _,_ => false

private def selectorChecks (text : Bool) : List (String × Bool) :=
  let n := if text then 8 else 4
  let us := tags n
  let group := if text then "text" else "dictionary"
  let inactive := { tagged 1 true with oobPref := 0 }
  [(s!"{group} valid order", us.zipIdx.all (fun (u,i) => valid u (i == 1)) && selected text us),
   (s!"{group} surplus", selected text (us ++ [tagged 10 false])),
   (s!"{group} inactive OOB", inactive.header.oob && !activeOOB inactive &&
      selected text (us.set 1 inactive))] ++
    (List.range n).flatMap fun i =>
      [(s!"{group} missing slot {i}", selected text (us.take i)),
       (s!"{group} capability mismatch {i}", selected text (us.set i (tagged i (i != 1))))]

-- Start at a nonzero offset so truncation and assignment failures must
-- report absolute positions. Success must leave a sentinel unconsumed.
private def parser (body : Bytes) (want : Except Error UserTable)
    (limit : Nat := 32) : Bool := Id.run do
  let L := { Limits.default with maxHuffmanLines := limit }
  let .ok r := (Reader.ofByteArray (pack ([0xAA,0x55] ++ body)) .huffman).skip 2 | return false
  match Huffman.parseCodeTable L r, Spec.Control.parseTable L r, want with
  | .ok (a,f,z),.ok (b,g),.ok u =>
    return a == u.toTable && b == a && f.codes == codes u && g == f.codes &&
      z.pos == 2 + u.data.length && z.data == r.data && z.stop == r.stop && z.stage == r.stage
  | .error e,.error f,.error w => return e == w && f == w
  | _,_,_ => return false

private def changedLast (xs : Bytes) (bits : UInt8) : Bytes :=
  xs.dropLast ++ [xs.getLast?.getD 0 ||| bits]

private def overlap : UserTable :=
  {dtTable with header := {dtTable.header with high := 30}}

private def emptyRange (hi : Int) : UserTable :=
  {header := {oob := false,prefixSize := 2,rangeSize := 1,low := 1,high := hi},
   lines := [], lowerPref := 1, upperPref := 1}

private def crowded : UserTable :=
  {tagged 0 false with lines := [(1,0)],lowerPref := 1,upperPref := 1}

private def tableChecks : List (String × Bool) :=
  let active := tagged 1 true
  let inactive := {active with oobPref := 0}
  let exact := tagged 0 false
  let read (u : UserTable) := parser (u.data ++ [0xA5]) (.ok u)
  [ ("conforming DT fixture",valid dtTable false && read dtTable),
    ("original OOB table",valid sampleTable true && codes sampleTable == Decode.sampleCoded &&
      read sampleTable),
    ("zero OOB prefix",inactive.header.oob && !activeOOB inactive && read inactive),
    ("equal endpoints",!(emptyRange 1).exactHigh && read (emptyRange 1)),
    ("reversed endpoints",!(emptyRange 0).exactHigh && read (emptyRange 0)),
    ("last line overlaps upper", !overlap.exactHigh && read overlap),
    ("incomplete final normal range", parser {exact with header := {exact.header with high := 2}}.data
      (.error (.truncated .huffman 12))),
    ("oversubscribed prefixes",parser crowded.data (.error (.malformed .huffman 11 53 7))),
    ("truncated OOB prefix",parser active.data.dropLast (.error (.truncated .huffman 12))),
    ("initial fixed lines limit", parser active.data
       (.error (.limitExceeded .huffmanLines .huffman 11 3 2)) 2),
    ("normal line beyond limit",parser exact.data
       (.error (.limitExceeded .huffmanLines .huffman 11 3 2)) 2),
    ("exact normal line limit",parser exact.data (.ok exact) 3),
    ("last consumed bit can change OOB", active.data.length == 11 &&
      parser (changedLast active.data 0x80) (.ok {active with oobPref := 3})) ] ++
    (List.range 128).map fun n =>
      (s!"seven unused low bits {n}",parser (changedLast active.data n.toUInt8 ++ [0x55]) (.ok active))

-- Reuse the two-symbol text plan from Tests.Decode. Only DS and DT
-- are varied. The reference encoder uses the corresponding codes.
private def textStart (ds dt : Bool) : Bytes :=
  let hd := Decode.textHeader dt
  let flags := {allText with
    fs := 0, ds := if ds then 3 else 0, dt := if dt then 3 else 0,
    rdw := 0, rdh := 0, rdx := 0, rdy := 0, rsize := 0}
  Encode.serTextRegionHeader {hd with huffFlags := some flags} ++
    Encode.Mmr.packBits (Decode.runLengthBits [(1,1)] ++ [false,false])

private def userText (ds dt : Option UserTable) : Bytes :=
  let tb : Spec.Text.HuffTables :=
    {fs := Spec.Huffman.codedB6, ds := (ds.map codes).getD Spec.Huffman.codedB8,
     dt := (dt.map codes).getD Spec.Huffman.codedB11, rdw := Spec.Huffman.codedB14,
     rdh := Spec.Huffman.codedB14, rdx := Spec.Huffman.codedB14, rdy := Spec.Huffman.codedB14,
     rsize := Spec.Huffman.codedB1,
     symCodes := (assignCodes [⟨1,0,0,.normal⟩,⟨1,0,1,.normal⟩]).getD []}
  textStart ds.isSome dt.isSome ++ Encode.Mmr.packBits
    ((Encode.Text.encodeHuffman Decode.textParams tb Decode.textPlan).getD [])

-- DH and DW may be selected independently. The raw bytes and export
-- coding are the two symbols used in the text plan.
private def dictStart (dh dw : Bool) : Bytes :=
  let flags := {Decode.huffDictFlags with huffDH := if dh then 3 else 0, huffDW := if dw then 3 else 0}
  Encode.serSymbolDictHeader {flags,atPixels := [],refAtPixels := [],numExSyms := 2,numNewSyms := 2}

private def userDict (dh dw : Option UserTable) : Bytes :=
  let h := (dh.map codes).getD Spec.Huffman.codedB4
  let w := (dw.map codes).getD Spec.Huffman.codedB2
  let head := (Encode.Huffman.encodeSeq [(h,some 3),(w,some 2),(w,some 1),(w,none),
    (Spec.Huffman.codedB1,some 0)]).getD []
  dictStart dh.isSome dw.isSome ++ Encode.Mmr.packBits head ++ [0xD8,0xA8,0x70,0,0x80]

private inductive Result where
  | image (b : Spec.Bitmap)
  | count (n : Nat)
  | error (e : Error)
  deriving DecidableEq, Repr

private def expected := Result.image (Encode.Text.compose Decode.textParams Decode.textPlan)

private def observe : Except Error (Array Spec.Page) → Result
  | .error e => .error e
  | .ok pages =>
    match pages.toList with
    | [p] => .image p.bitmap
    | _ => .count pages.size

private def pair (data : ByteArray) (opt : DecodeOptions) : Result × Result :=
  (observe ((decodeFile Limits.default data opt).map (Array.map Page.toSpec)),
   observe (Spec.decodeFile Limits.default data opt))

private abbrev Probe := String × ByteArray × Result

-- Table numbers start at 0, followed by page information, dictionary,
-- text, EOP, EOF. References can interleave the dictionary with tables.
-- Compute the start of each payload from the short headers independently
-- of the parser, for absolute error expectations.
private def probe (name : String) (tables : List Bytes) (dict : Bytes) (drefs : List Nat)
    (text : Bytes) (refs : List Nat) (want : Nat → Nat → Result := fun _ _ => expected) : Probe :=
  let n := tables.length
  let ts := tables.zipIdx.map fun (b,i) => Decode.seg i .tables 0 b (retain := Decode.ret true false)
  let info := Decode.seg n .pageInfo 1 (Decode.pageInfo 12 6)
  let sd := Decode.seg (n+1) .symbolDict 1 dict (refs := drefs) (retain := Decode.ret true false)
  let tr := Decode.seg (n+2) .immediateLosslessText 1 text (refs := refs)
  let wire := Decode.mkFile (ts ++ [info,sd,tr,Decode.seg (n+3) .endOfPage 1 [],
    Decode.seg (n+4) .endOfFile 0 []]) 1
  let dictPos := 13 + (tables.map fun t => 11+t.length).sum + 30 + 11 + drefs.length
  (name,wire,want dictPos (dictPos + dict.length + 11 + refs.length))

private def files : List Probe :=
  let dt := userText none (some dtTable)
  let ds := userText (some sampleTable) none
  let regular := Decode.textData
  let dict := Decode.huffDictData
  let oob := Encode.Mmr.packBits ((Encode.Huffman.encode Decode.sampleCoded none).getD [])
  [probe "conforming custom DT" [dtTable.data] dict [] dt [0,2],
   probe "DT after dictionary" [dtTable.data] dict [] dt [2,0],
   probe "DT unused final bits" [changedLast dtTable.data 63] dict [] dt [0,2],
   probe "conforming custom DS" [sampleTable.data] dict [] ds [0,2],
   probe "DS and DT, dictionary between" [dtTable.data,sampleTable.data] dict []
     (userText (some sampleTable) (some dtTable)) [1,3,0],
   probe "conforming DH and DW" [sampleTable.data,dtTable.data]
     (userDict (some dtTable) (some sampleTable)) [1,0] regular [3],
   probe "original DT has forbidden OOB" [sampleTable.data] dict [] (Decode.textData true) [0,2],
   probe "DT with inactive OOB" [{sampleTable with oobPref := 0}.data] dict [] dt [0,2],
   probe "DT overshoot" [overlap.data] dict [] dt [0,2],
   probe "DT trailing bytes" [dtTable.data ++ [0xFF,0xAA]] dict [] dt [0,2],
   probe "text surplus" [dtTable.data] dict [] regular [0,2],
   probe "dictionary surplus" [dtTable.data] dict [0] regular [2],
   probe "missing DT" [] dict [] dt [1] (fun _ t => .error (.malformed .text (t+25) 0 20)),
   probe "missing DW" [] (dictStart false true) [] regular [1]
     (fun d _ => .error (.malformed .symbolDict d 0 20)),
   probe "OOB read as DT" [sampleTable.data] dict [] (textStart false true ++ oob) [0,2]
     (fun _ t => .error (.malformed .text (t+43) 4 1)),
   probe "OOB read as DH" [sampleTable.data] (dictStart true false ++ oob) [0] regular [2]
     (fun d _ => .error (.malformed .symbolDict (d+10) 0 1)),
   probe "oversubscribed table" [crowded.data] dict [] dt [0,2]
     (fun _ _ => .error (.malformed .huffman 33 53 7))]

-- Normal/lower/upper have codes 00/01/10. The same payload ends its
-- strip or height class with 11, which stops being a code when the
-- OOB line is omitted or assigned prefix length zero. DS reaches 11
-- after 17 bits and DW after 39 bits, including the 32-bit lower offset.
private def missingOOB : List Probe :=
  let full := tagged 2 true
  let ds := userText (some full) none
  let dw := userDict none (some full)
  [probe "DS active terminator" [full.data] Decode.huffDictData [] ds [0,2],
   probe "DW active terminator" [full.data] dw [0] Decode.textData [2]] ++
    [("absent",tagged 2 false),("inactive",{full with oobPref := 0})].flatMap fun (label,u) =>
      [probe s!"DS {label} terminator" [u.data] Decode.huffDictData [] ds [0,2]
        (fun _ t => .error (.malformed .huffman (t+45))),
       probe s!"DW {label} terminator" [u.data] dw [0] Decode.textData [2]
        (fun d _ => .error (.malformed .huffman (d+14)))]

private def allChecks := tableChecks ++ selectorChecks true ++ selectorChecks false
private def probes := files ++ missingOOB

/-- Parser and selector checks, plus both public decoders under both policies. -/
def run : IO Nat := do
  let mut failures := 0
  for (name,ok) in allChecks do
    unless ok do
      failures := failures+1
      IO.eprintln s!"selectors {name} failed"
  for (name,data,want) in probes do
    for (mode,opt) in [("strict",DecodeOptions.strict),("lenient",DecodeOptions.lenient)] do
      let (fast,spec) := pair data opt
      for (decoder,got) in [("fast",fast),("spec",spec)] do
        if got != want then
          failures := failures+1
          IO.eprintln s!"selectors {name} {mode} {decoder} expected {repr want}, got {repr got}"
  return failures

end JBIG2.Tests.Selectors
