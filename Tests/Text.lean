import JBIG2.Text
import JBIG2Spec.Text.Checks
import JBIG2Encode.Huffman
import Tests.Generic

/-!
# Tests: fast text region decoder = spec (task 5.3)

Plan.md §4 (C9), §5.2, §8; T.88 6.4 (secondary sources only, see `JBIG2Spec/Text.lean`).

1. **Arithmetic, random data** (`N` cases, `JBIG2_TEXT_CASES`, default 150): random
   parameters — SBW × SBH up to 40 × 40, 0–10 instances, LOGSBSTRIPS 0–3, all four corners,
   transposed or not, all five operators, default pixel, SBDSOFFSET −16…15, SBREFINE on/off
   with SBRTEMPLATE 0/1 (sometimes 2: refused), nominal or random admissible refinement AT
   pixels — a random symbol set (1–12 symbols of 0–8 × 0–8 pixels) with SBSYMCODELEN =
   ⌈log₂ SBNUMSYMS⌉, or one more (IDs ≥ SBNUMSYMS: refused) or one less; random MQ data
   bytes inside a larger buffer and fresh or random initial contexts in the layout of
   `JBIG2.Text` (refinement at 0, integers at `R`). `JBIG2.Text.decode` and
   `Spec.Text.decodeArith` (on the same contexts split into `gr` and `IntCxs`) must give the
   same bitmap (`toSpec`), MQ registers and pointer, and contexts — or both fail. A case is
   first run with small refinement limits; when a refined instance exceeds them
   (`limitExceeded`) the case is skipped (the spec would allocate a huge bitmap).
2. **Arithmetic, encoded regions**: a random plan (1–3 strips, random DT/DFS/IDS/CURT,
   symbol IDs, and with SBREFINE = 1 random RI with refined bitmaps of nearby sizes) encoded
   with `JBIG2.Spec.Text.Checks.encodeItems` must decode, by the fast decoder, to what a
   scripted back end gives on the plan, and agree with the spec as in 1.
3. **Huffman**: standard tables (FS B.6/B.7, DS B.8–B.10, DT B.11–B.13, RDx B.14/B.15,
   RSIZE B.1) and a random SBSYMCODES; random bits (as 1, remaining bits and contexts
   compared) and encoded plans (`JBIG2.Encode.Huffman.encode`, at most one refined instance
   whose refinement data is byte-aligned MQ data) against `Spec.Text.decodeHuffman`.
4. **`decodeRegion`**: limits (region size, instances, symbols, code length, refined
   size), SBHUFF = 1 refused by the arithmetic entry, equality with `decodeE`.
-/

namespace JBIG2.Tests.Text

open JBIG2
open JBIG2.MQ (Dec)
open JBIG2.IntDecode (IAxKind iaidOffset)
open JBIG2.Spec.IntCodeEquiv (IntCxs)
open JBIG2.Spec.Text.Checks (Item encodeItems)
open JBIG2.Tests.Generic (splitmix below randBytes randCx randBitmap randAT stateOf regsAgree
  allCxAgree)

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL text: {name}"
  return 1

/-- The thirteen `IAx` kinds in layout order. -/
def allKinds : List IAxKind :=
  [.iadh, .iadw, .iaex, .iaai, .iadt, .iafs, .iads, .iait, .iari, .iardw, .iardh, .iardx, .iardy]

/-- ⌈log₂ n⌉. -/
def clog2 (n : Nat) : Nat := Id.run do
  let mut k := 0
  while 2 ^ k < n && k < 64 do k := k + 1
  return k

/-! ## Random parameters -/

/-- `n` random symbols of 0–8 × 0–8 pixels. -/
def randSymbols : Nat → UInt64 → Array Bitmap → Array Bitmap × UInt64
  | 0, s, acc => (acc, s)
  | n + 1, s, acc =>
    let (w, s) := below s 9
    let (h, s) := below s 9
    let (dens, s) := below s 17
    let (b, s) := randBitmap w h dens s
    randSymbols n s (acc.push b)

/-- Random refinement AT pixels: nominal half of the time, else A1 admissible and A2 anywhere
in −8…8. -/
def randRAT (s : UInt64) : List ATPixel × UInt64 :=
  let (nom, s) := below s 2
  if nom == 0 then ([⟨-1, -1⟩, ⟨-1, -1⟩], s) else
  let (a1, s) := randAT s
  let (x, s) := below s 17
  let (y, s) := below s 17
  ([a1, ⟨(x : Int) - 8, (y : Int) - 8⟩], s)

/-- Random parameters (see the module doc); `maxInst` bounds SBNUMINSTANCES. -/
def randParams (maxInst : Nat) (s : UInt64) : Text.Params × UInt64 :=
  let (w, s) := below s 41
  let (h, s) := below s 41
  let (few, s) := below s 2
  let (n, s) := below s (if few == 0 then 3 else maxInst + 1)
  let (ls, s) := below s 4
  let (c, s) := below s 4
  let (tr, s) := below s 2
  let (op, s) := below s 5
  let (dp, s) := below s 2
  let (ds, s) := below s 32
  let (rf, s) := below s 2
  let (rt, s) := below s 16
  let rt := if rt == 0 then 2 else rt % 2
  let (ats, s) := if rt == 0 then randRAT s else ([], s)
  let (ns, s) := below s 12
  let (syms, s) := randSymbols (ns + 1) s #[]
  let (lv, s) := below s 8
  let k := clog2 (ns + 1)
  let len := if lv == 0 then k + 1 else if lv == 1 then k - 1 else k
  ({ width := w, height := h, numInstances := n, logStrips := ls,
     refCorner := Spec.Text.Corner.ofRefCorner c, transposed := tr == 1,
     combOp := [CombOp.or, .and, .xor, .xnor, .replace].getD op .or, defPixel := dp == 1,
     dsOffset := (ds : Int) - 16, refine := rf == 1, rTemplate := rt, rAtPixels := ats,
     symbols := syms, symCodeLen := len }, s)

/-- Short description for failure reports. -/
def desc (p : Text.Params) : String :=
  s!"{p.width}x{p.height} n={p.numInstances} ls={p.logStrips} {repr p.refCorner} " ++
  s!"tr={p.transposed} ds={p.dsOffset} ref={p.refine} rt={p.rTemplate} " ++
  s!"syms={p.symbols.size} len={p.symCodeLen}"

/-! ## Arithmetic: fast vs spec -/

/-- The spec's context lists from a packed array in the layout of `JBIG2.Text`. -/
def specCxs (p : Text.Params) (cx : List UInt8) : IntCxs × Spec.MQ.Contexts :=
  let r := Text.refineContextCount p
  let st := cx.map stateOf
  let ints := st.drop r
  (⟨fun t => (ints.drop t.offset).take 512, (ints.drop iaidOffset).take (2 ^ p.symCodeLen)⟩,
    st.take r)

/-- The spec's context lists flattened back into the layout. -/
def flatten (c : IntCxs) (gr : Spec.MQ.Contexts) : Spec.MQ.Contexts :=
  gr ++ allKinds.flatMap c.iax ++ c.iaid

/-- Small limits for screening refined sizes. -/
def screenL : Limits := { maxPageSide := 48, maxPageArea := 1024 }

/-- Whether an error is a `limitExceeded`. -/
def isLimit (e : Error) : Bool :=
  match e.kind with
  | .limitExceeded _ => true
  | _ => false

/-- Outcome of an arithmetic case: `0` agree with a bitmap, `1` both fail, `2` disagree,
`3` skipped (refined size over the screening limits). `expected` is checked when given. -/
def runArith (p : Text.Params) (data pre cx : List UInt8) (expected : Option Spec.Bitmap) :
    Nat :=
  let buf : ByteArray := ⟨(pre ++ data ++ [0x5A, 0xFF]).toArray⟩
  let start := pre.length
  let d0 := Dec.init buf start (start + data.length) ⟨cx.toArray⟩
  match Text.decodeE { p with refineLimits := some screenL } d0 with
  | .error e => if isLimit e then 3 else
    match Spec.Text.decodeArith p.toSpec (Spec.MQ.initdec data) (specCxs p cx).1
        (specCxs p cx).2, Text.decode p d0 with
    | none, none => 1
    | _, _ => 2
  | .ok _ =>
    let (ints, gr) := specCxs p cx
    match Text.decode p d0, Spec.Text.decodeArith p.toSpec (Spec.MQ.initdec data) ints gr with
    | none, none => 1
    | some (b, d), some (sb, s, ints', gr') =>
      let exp := match expected with
        | none => true
        | some e => sb == e
      if b.toSpec == sb && regsAgree start d s && allCxAgree d.cx (flatten ints' gr') && exp
      then 0 else 2
    | _, _ => 2

/-! ## Encoded plans -/

/-- `data` with byte `i mod length` replaced by `v` (unchanged when empty). -/
def mutate (data : List UInt8) (i : Nat) (v : UInt8) : List UInt8 :=
  if data.isEmpty then data else data.set (i % data.length) v

/-- Whether a plan refines an instance. -/
def hasRef (items : List Item) : Bool :=
  items.any fun | .ref _ _ => true | _ => false

/-- A scripted back end over the plan's items: values, IDs and refined bitmaps in order. -/
def script : Spec.Text.Source (List Item) where
  int _ s := match s with | .int _ v :: rest => some (v, rest) | _ => none
  symbolId s := match s with | .id v :: rest => some (v, rest) | _ => none
  refine _ s := match s with | .ref _ b :: rest => some (b, rest) | _ => none

/-- A random value in `lo … lo + n − 1`. -/
def randIn (lo : Int) (n : Nat) (s : UInt64) : Int × UInt64 :=
  let (v, s) := below s n
  (lo + v, s)

/-- The items of one instance: S value, CURT (SBSTRIPS > 1), ID, and with SBREFINE = 1 the
refinement flag (refined when `allowRef` and a coin says so) with deltas and a random refined
bitmap. Returns whether it was refined. -/
def genInstance (p : Text.Params) (first allowRef : Bool) (s : UInt64) :
    (List Item × Bool) × UInt64 :=
  let (sv, s) := if first then randIn (-3) 14 s else randIn (-3) 9 s
  let (t, s) := below s p.strips
  let (id, s) := below s p.symbols.size
  let base : List Item :=
    [.int (if first then .iafs else .iads) (some sv)] ++
      (if p.strips == 1 then [] else [.int .iait (some (t : Int))]) ++ [.id id]
  if !p.refine then ((base, false), s) else
  let (coin, s) := below s 2
  if !(allowRef && coin == 1) then ((base ++ [.int .iari (some 0)], false), s) else
  let sym := p.symbols.getD id (Bitmap.alloc 0 0 false)
  let (rdw, s) := randIn (-(min sym.width 2 : Nat)) (min sym.width 2 + 3) s
  let (rdh, s) := randIn (-(min sym.height 2 : Nat)) (min sym.height 2 + 3) s
  let (rdx, s) := randIn (-2) 5 s
  let (rdy, s) := randIn (-2) 5 s
  let rp := Spec.Text.refineParams p.toSpec sym.toSpec rdw rdh rdx rdy
  let (dens, s) := below s 17
  let (b, s) := randBitmap rp.width rp.height dens s
  ((base ++ [.int .iari (some 1), .int .iardw (some rdw), .int .iardh (some rdh),
    .int .iardx (some rdx), .int .iardy (some rdy), .ref rp b.toSpec], true), s)

/-- A random plan for `p` (`p.numInstances ≥ 1` instances in 1–3 strips; DT from `dtLo`;
at most `maxRef` refined instances): its items. -/
def genPlan (p : Text.Params) (dtLo : Int) (maxRef : Nat) (s : UInt64) : List Item × UInt64 :=
  Id.run do
    let mut s := s
    let (dt0, s1) := randIn dtLo 4 s
    s := s1
    let mut items : List Item := [.int .iadt (some dt0)]
    let mut left := p.numInstances
    let mut refs := 0
    for _ in [0:p.numInstances] do
      if left == 0 then break
      let (k, s1) := below s left
      s := s1
      let cnt := if left ≤ 2 then left else k + 1
      let (dt, s1) := randIn dtLo 4 s
      s := s1
      items := items ++ [.int .iadt (some dt)]
      for j in [0:cnt] do
        let ((its, r), s1) := genInstance p (j == 0) (refs < maxRef) s
        s := s1
        if r then refs := refs + 1
        items := items ++ its
      items := items ++ [.int .iads none]
      left := left - cnt
    return (items, s)

/-- An encoded arithmetic case: parameters with valid refinement settings, a plan, its bytes
and the scripted expectation. -/
def genEncoded (s : UInt64) :
    (Text.Params × List UInt8 × Option Spec.Bitmap × Bool) × UInt64 :=
  let (p, s) := randParams 8 s
  let p := { p with numInstances := max p.numInstances 1, rTemplate := p.rTemplate % 2,
                    symCodeLen := clog2 p.symbols.size }
  let (ats, s) := randRAT s
  let p := { p with rAtPixels := if p.rTemplate == 0 then ats else [] }
  let (items, s) := genPlan p (-1) 100 s
  let data := encodeItems p.symCodeLen items
  let exp := (Spec.Text.decode p.toSpec script items).map (·.1)
  ((p, data, exp, hasRef items), s)

/-! ## Huffman -/

/-- The coded standard table B.`n`. -/
def stdCoded (n : Nat) : Spec.Huffman.CodedTable :=
  (Spec.Huffman.assignCodes (Spec.Huffman.standardTables.getD (n - 1) [])).getD []

/-- A random SBSYMCODES for `n` symbols: random code lengths 1–6 when B.3 accepts them,
else all ⌈log₂ n⌉ (at least 1). -/
def randSymCodes (n : Nat) (s : UInt64) : Spec.Huffman.CodedTable × UInt64 := Id.run do
  let mut s := s
  let mut lines : List Spec.Huffman.Line := []
  for i in [0:n] do
    let (l, s1) := below s 6
    s := s1
    lines := lines ++ [⟨l + 1, 0, (i : Int), .normal⟩]
  match Spec.Huffman.assignCodes lines with
  | some cs => return (cs, s)
  | none =>
    let k := max (clog2 n) 1
    return ((Spec.Huffman.assignCodes ((List.range n).map fun (i : Nat) =>
      (⟨k, 0, (i : Int), .normal⟩ : Spec.Huffman.Line))).getD [], s)

/-- Random region tables. -/
def randTables (n : Nat) (s : UInt64) : Text.HuffTables × UInt64 :=
  let (fs, s) := below s 2
  let (ds, s) := below s 3
  let (dt, s) := below s 3
  let (rd, s) := below s 2
  let (sc, s) := randSymCodes n s
  let f := fun k => Huffman.FastTable.ofCoded (stdCoded k)
  ({ fs := f (6 + fs), ds := f (8 + ds), dt := f (11 + dt), rdw := f (14 + rd),
     rdh := f (14 + rd), rdx := f (15 - rd), rdy := f (14 + rd), rsize := f 1,
     symCodes := Huffman.FastTable.ofCoded sc }, s)

/-- A byte reader over `pre ++ data ++ tail`, positioned at `data`, ending after it. -/
def readerOf (pre data : List UInt8) : Reader :=
  let buf : ByteArray := ⟨(pre ++ data ++ [0x77]).toArray⟩
  if h : pre.length + data.length ≤ buf.size then
    { data := buf, pos := pre.length, stop := pre.length + data.length, stop_le := h,
      pos_le := by omega }
  else Reader.ofByteArray buf

/-- Outcome of a Huffman case (as `runArith`). -/
def runHuff (p : Text.Params) (tb : Text.HuffTables) (pre data : List UInt8) (gr : List UInt8)
    (expected : Option Spec.Bitmap) : Nat :=
  let br := BitReader.ofReader (readerOf pre data) .text
  let bits := bitsOfList data
  let grs := gr.map stateOf
  match Text.decodeHuffman { p with refineLimits := some screenL } tb br ⟨gr.toArray⟩ with
  | .error e => if isLimit e then 3 else
    match Text.decodeHuffman p tb br ⟨gr.toArray⟩,
        Spec.Text.decodeHuffman p.toSpec tb.toSpec bits grs with
    | .error _, none => 1
    | _, _ => 2
  | .ok _ =>
    match Text.decodeHuffman p tb br ⟨gr.toArray⟩,
        Spec.Text.decodeHuffman p.toSpec tb.toSpec bits grs with
    | .error _, none => 1
    | .ok (b, br', gr'), some (sb, rest, sgr) =>
      let exp := match expected with
        | none => true
        | some e => sb == e
      if b.toSpec == sb && br'.remBits == rest && allCxAgree gr' sgr && exp then 0 else 2
    | _, _ => 2

/-- Huffman bits of a plan (`none` when a value is outside its table): integers by their
tables, CURT and RI raw, IDs by SBSYMCODES; a refined bitmap as RSIZE, zero bits to the next
byte boundary, then its MQ bytes (fresh refinement contexts). -/
def huffBits (p : Text.Params) (tb : Text.HuffTables) : List Item → List Bool → Option (List Bool)
  | [], acc => some acc
  | it :: rest, acc =>
    let enc := fun (t : Huffman.FastTable) (v : Option Int) => Encode.Huffman.encode t.codes v
    let raw := fun (n : Nat) (v : Nat) => (List.range n).reverse.map fun i => v / 2 ^ i % 2 == 1
    let piece : Option (List Bool) := match it with
      | .int .iadt v => enc tb.dt v
      | .int .iafs v => enc tb.fs v
      | .int .iads v => enc tb.ds v
      | .int .iait v => some (raw p.logStrips (v.getD 0).toNat)
      | .int .iari v => some (raw 1 (v.getD 0).toNat)
      | .int .iardw v => enc tb.rdw v
      | .int .iardh v => enc tb.rdh v
      | .int .iardx v => enc tb.rdx v
      | .int .iardy v => enc tb.rdy v
      | .int _ _ => none
      | .id v => enc tb.symCodes (some (v : Int))
      | .ref rp b =>
        let bytes := Encode.MQ.encodeFresh (Spec.Refine.contextCount rp)
          (Encode.Refine.encode rp b)
        match enc tb.rsize (some (bytes.length : Int)) with
        | none => none
        | some c =>
          let n := (acc.length + c.length) % 8
          some (c ++ List.replicate ((8 - n) % 8) false ++ bitsOfList bytes)
    match piece with
    | none => none
    | some bs => huffBits p tb rest (acc ++ bs)

/-- Packs bits into bytes (zero-padded). -/
def packBits (bits : List Bool) : List UInt8 :=
  let rec go : Nat → List Bool → List UInt8 → List UInt8
    | 0, _, acc => acc.reverse
    | n + 1, bs, acc =>
      if bs.isEmpty then acc.reverse
      else
        let byte := (bs.take 8 ++ List.replicate (8 - (bs.take 8).length) false).foldl
          (fun a b => a * 2 + if b then 1 else 0) 0
        go n (bs.drop 8) (UInt8.ofNat byte :: acc)
  go (bits.length / 8 + 1) bits []

/-! ## `decodeRegion` -/

/-- A text region header for `decodeRegion`. -/
def hdrOf (p : Text.Params) (huff : Bool) : TextRegionHeader :=
  { region := { width := p.width, height := p.height, x := 0, y := 0, op := .or },
    flags := { huff, refine := p.refine, logStrips := p.logStrips,
               refCorner := match p.refCorner with
                 | .bottomLeft => 0 | .topLeft => 1 | .bottomRight => 2 | .topRight => 3,
               transposed := p.transposed, combOp := p.combOp, defPixel := p.defPixel,
               dsOffset := p.dsOffset, rTemplate := p.rTemplate },
    huffFlags := none, refAtPixels := p.rAtPixels, numInstances := p.numInstances }

/-- `decodeRegion`: limits, SBHUFF, equality with `decodeE`. -/
def regionChecks : IO Nat := do
  let syms : Array Bitmap := #[Bitmap.alloc 2 2 true, Bitmap.alloc 3 1 true]
  let p : Text.Params :=
    { width := 8, height := 3, numInstances := 2, logStrips := 0, refCorner := .topLeft,
      transposed := false, combOp := .or, defPixel := false, dsOffset := 1, refine := false,
      rTemplate := 0, rAtPixels := [], symbols := syms, symCodeLen := 1 }
  let items : List Item := [.int .iadt (some 0), .int .iadt (some 0), .int .iafs (some 1), .id 0,
    .int .iads (some 1), .id 1, .int .iads none]
  let data := encodeItems 1 items
  let r := readerOf [1, 2, 3] data
  let L := Limits.default
  let mut f := 0
  f := f + (← expect "decodeRegion = decodeE"
    (match Text.decodeRegion L (hdrOf p false) syms 1 r,
        Text.decodeE p (Dec.ofReader r (Text.freshContexts p)) with
     | .ok (b, d), .ok (b', d') =>
       b.toSpec == b'.toSpec && d.pos == d'.pos && d.c == d'.c &&
         some b.toSpec == (Spec.Text.decode p.toSpec script items).map (·.1)
     | _, _ => false))
  let lim := fun (res : Except Error (Bitmap × Dec)) (k : LimitKind) => match res with
    | .error e => e.kind == .limitExceeded k && e.stage == .text
    | .ok _ => false
  f := f + (← expect "decodeRegion: region side"
    (lim (Text.decodeRegion { L with maxPageSide := 7 } (hdrOf p false) syms 1 r) .pageSide))
  f := f + (← expect "decodeRegion: region area"
    (lim (Text.decodeRegion { L with maxPageArea := 23 } (hdrOf p false) syms 1 r) .pageArea))
  f := f + (← expect "decodeRegion: instances"
    (lim (Text.decodeRegion { L with maxTextInstances := 1 } (hdrOf p false) syms 1 r)
      .textInstances))
  f := f + (← expect "decodeRegion: symbols"
    (lim (Text.decodeRegion { L with maxSymbolsTotal := 1 } (hdrOf p false) syms 1 r)
      .symbolsTotal))
  f := f + (← expect "decodeRegion: code length 64"
    (lim (Text.decodeRegion L (hdrOf p false) syms 64 r) .symbolsTotal))
  f := f + (← expect "decodeRegion: code length 21 over 2^20 symbols"
    (lim (Text.decodeRegion L (hdrOf p false) syms 21 r) .symbolsTotal))
  f := f + (← expect "decodeRegion: code length 20 accepted"
    (match Text.decodeRegion L (hdrOf p false) syms 20 r with
     | .error e => !isLimit e
     | .ok _ => true))
  f := f + (← expect "decodeRegion: SBHUFF = 1 unsupported here"
    (match Text.decodeRegion L (hdrOf p true) syms 1 r with
     | .error e => e.kind == .unsupported
     | .ok _ => false))
  -- a refined instance of width 2 + 100 over a side limit of 64
  let pr := { p with refine := true, numInstances := 1, rAtPixels := [⟨-1, -1⟩, ⟨-1, -1⟩] }
  let itemsR : List Item := [.int .iadt (some 0), .int .iadt (some 0), .int .iafs (some 1), .id 0,
    .int .iari (some 1), .int .iardw (some 100), .int .iardh (some 0), .int .iardx (some 0),
    .int .iardy (some 0)]
  let rr := readerOf [] (encodeItems 1 itemsR)
  f := f + (← expect "decodeRegion: refined size over the limit"
    (lim (Text.decodeRegion { L with maxPageSide := 64 } (hdrOf pr false) syms 1 rr) .pageSide))
  return f

/-! ## Runner -/

/-- Runs the suite. -/
def run : IO Nat := do
  let n := ((← IO.getEnv "JBIG2_TEXT_CASES").bind String.toNat?).getD 150
  let mut f := 0
  let mut s : UInt64 := 0x7E57
  -- 1. arithmetic, random data
  let mut cnt := #[0, 0, 0, 0]
  let t0 ← IO.monoMsNow
  for i in [0:n] do
    let (p, s1) := randParams 10 s
    let (len, s2) := below s1 120
    let (ff, s3) := below s2 3
    let (data, s4) := randBytes (if ff == 0 then 5 else 0) len s3 []
    let (pre, s5) := randBytes 0 (i % 4) s4 []
    let (rc, s6) := below s5 2
    let size := Text.contextsSize p
    let (cx, s7) := if rc == 0 then (List.replicate size 0, s6) else randCx size s6 []
    s := s7
    let r := runArith p data pre cx none
    cnt := cnt.modify r (· + 1)
    if r == 2 then f := f + (← expect s!"random arithmetic case {i}: {desc p}" false)
  let t1 ← IO.monoMsNow
  IO.println (s!"  text: arithmetic random data {cnt.getD 0 0} agree, {cnt.getD 1 0} both " ++
    s!"fail, {cnt.getD 3 0} skipped (refined size), {cnt.getD 2 0} differ ({t1 - t0} ms)")
  -- 2. arithmetic, encoded plans
  let mut enc := #[0, 0, 0, 0]
  let mut mt := #[0, 0, 0, 0]
  let mut refined := 0
  for i in [0:n / 2 + 10] do
    let ((p, data, exp, hr), s1) := genEncoded s
    if hr then refined := refined + 1
    let (mi, s2) := below s1 1000
    let (mv, s3) := below s2 256
    s := s3
    let cx := List.replicate (Text.contextsSize p) 0
    let r := if exp.isSome then runArith p data [] cx exp else 2
    enc := enc.modify r (· + 1)
    if r != 0 then f := f + (← expect s!"encoded arithmetic case {i}: {desc p} ({r})" false)
    -- the same plan with one byte changed: fast = spec, whatever happens
    let rm := runArith p (mutate data mi (UInt8.ofNat mv)) [] cx none
    mt := mt.modify rm (· + 1)
    if rm == 2 then f := f + (← expect s!"mutated arithmetic case {i}: {desc p}" false)
  let t2 ← IO.monoMsNow
  IO.println (s!"  text: arithmetic encoded plans {enc.getD 0 0} decode back " ++
    s!"({refined} with refined instances); mutated: " ++
    s!"{mt.getD 0 0} agree, {mt.getD 1 0} both fail, {mt.getD 3 0} skipped, " ++
    s!"{mt.getD 2 0} differ ({t2 - t1} ms)")
  -- 3. Huffman: random bits, then encoded plans
  let mut hc := #[0, 0, 0, 0]
  for i in [0:n] do
    let (p, s1) := randParams 10 s
    let (tb, s2) := randTables p.symbols.size s1
    let (len, s3) := below s2 60
    let (data, s4) := randBytes 0 len s3 []
    let (pre, s5) := randBytes 0 (i % 3) s4 []
    let (gr, s6) := randCx (Text.refineContextCount p) s5 []
    s := s6
    let r := runHuff p tb pre data gr none
    hc := hc.modify r (· + 1)
    if r == 2 then f := f + (← expect s!"random Huffman case {i}: {desc p}" false)
  let mut he := #[0, 0, 0, 0]
  let mut hskip := 0
  let mut hrefs := 0
  let mut hm := #[0, 0, 0, 0]
  for i in [0:n / 2 + 10] do
    let (p, s1) := randParams 8 s
    let p := { p with numInstances := max p.numInstances 1, rTemplate := p.rTemplate % 2 }
    let (ats, s2) := randRAT s1
    let p := { p with rAtPixels := if p.rTemplate == 0 then ats else [] }
    let (tb, s3) := randTables p.symbols.size s2
    let (items, s4) := genPlan p 1 1 s3
    s := s4
    match huffBits p tb items [] with
    | none => hskip := hskip + 1
    | some bits =>
      let exp := (Spec.Text.decode p.toSpec script items).map (·.1)
      let r := if exp.isSome then
          runHuff p tb [] (packBits bits) (List.replicate (Text.refineContextCount p) 0) exp
        else 2
      he := he.modify r (· + 1)
      if r != 0 then f := f + (← expect s!"encoded Huffman case {i}: {desc p} ({r})" false)
      if hasRef items then hrefs := hrefs + 1
      let (mi, s5) := below s 1000
      let (mv, s6) := below s5 256
      s := s6
      let rm := runHuff p tb [] (mutate (packBits bits) mi (UInt8.ofNat mv))
        (List.replicate (Text.refineContextCount p) 0) none
      hm := hm.modify rm (· + 1)
      if rm == 2 then f := f + (← expect s!"mutated Huffman case {i}: {desc p}" false)
  let t3 ← IO.monoMsNow
  IO.println (s!"  text: Huffman random bits {hc.getD 0 0} agree, {hc.getD 1 0} both fail, " ++
    s!"{hc.getD 3 0} skipped, {hc.getD 2 0} differ; encoded plans {he.getD 0 0} decode " ++
    s!"back ({hrefs} with a refined instance), {hskip} not encodable; mutated: " ++
    s!"{hm.getD 0 0} agree, {hm.getD 1 0} both fail, {hm.getD 3 0} skipped, " ++
    s!"{hm.getD 2 0} differ ({t3 - t2} ms)")
  -- 4. decodeRegion
  f := f + (← regionChecks)
  return f

end JBIG2.Tests.Text
