import JBIG2Encode.Encode
import JBIG2Spec.Decode
import JBIG2Spec.Resources

/-!
# One deterministic decoder mutation (Plan.md §8.8, T.88 7.1 and Annex D)

`scripts/fuzz.sh` selects the input and launches a fresh process for each case.
Always test production decoding at both real presets. Check C11 independently
at a small additional budget on every case, including the complete diagnostic
or every visible pixel and all metadata. Also run C11 at the two real presets
when the small decoder finishes without hitting a limit. This avoids expanding
large bitmaps into the specification's lists of pixels. On short inputs, also
check the S3 trace and its work-plus-allocation cap at the small budget. The
cap uses nested finite maxima over input positions and segment counts, so
its computation is deliberately limited to 160 bytes and 8 segments.
-/

open JBIG2

private structure Sample where
  embedded : Bool
  data : ByteArray
  globals : Option ByteArray := none

-- Local, deterministic generator. No shared random state across cases or shards.
private def draw (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

private def generated (s : UInt64) (symbols : Bool) : IO Sample := do
  let w := 1 + s.toNat % 17
  let h := 1 + (draw s).toNat % 11
  let embedded := s.toNat.testBit 35
  let mut bm := Bitmap.alloc w h false
  for y in [:h] do
    let row := draw (s + y.toUInt64)
    for x in [:w] do
      bm := bm.set x y (row.toNat.testBit x)
  let p : Page :=
    { number := 1, defaultPixel := false, bitmap := bm,
      info := {
        width := w, height := h, xRes := 0, yRes := 0,
        flags := {
          lossless := true, refinements := false, defaultPixel := false,
          defaultOp := .or, auxBuffers := false, opOverride := true },
        striped := false, maxStripe := 0 } }
  let encode := if symbols then Encode.encodeSymbols else Encode.encodeGeneric
  let some data := encode Limits.tight (if embedded then .embedded else .sequential) p
    | throw (IO.userError "reference encoding failed")
  return { embedded, data }

private def source (s : UInt64) : List String → IO Sample
  | ["generic"] => generated s false
  | ["symbols"] => generated s true
  | ["file", path] => do return { embedded := false, data := ← IO.FS.readBinFile path }
  | ["embedded", path] => do return { embedded := true, data := ← IO.FS.readBinFile path }
  | ["embedded", path, g] => do
    return { embedded := true, data := ← IO.FS.readBinFile path,
             globals := some (← IO.FS.readBinFile g) }
  | _ => throw (IO.userError "use scripts/fuzz.sh")

private def mutateBytes (s : UInt64) (a : ByteArray) : String × ByteArray :=
  let i := (draw s).toNat % a.size
  let b := draw (draw s)
  if h : i < a.size then
    let v := a[i]
    match s.toNat % 8 with
    | 0 => ("truncate", a.extract 0 i)
    | 1 => ("insert", (a.extract 0 i).push b.toUInt8 ++ a.extract i a.size)
    | 2 => ("delete", a.extract 0 i ++ a.extract (i + 1 + b.toNat % 8) a.size)
    | 3 => ("invert", a.set i (~~~v))
    | 4 => ("increment", a.set i (v + 1))
    | _ => ("flip", a.set i (v ^^^ (1 <<< (b.toUInt8 % 8))))
  else ("insert", a.push b.toUInt8)

private def mutate (s : UInt64) (c : Sample) : String × Sample :=
  match c.globals with
  | some g =>
    if s.toNat.testBit 37 then
      let (op, bytes) := mutateBytes s g
      ("globals-" ++ op, { c with globals := some bytes })
    else mainData
  | none => mainData
where
  mainData :=
    let (op, bytes) := mutateBytes s c.data
    (op, { c with data := bytes })

private def small : Limits :=
  { Limits.tight with
    maxPageSide := 64, maxPageArea := 512, maxPages := 4,
    maxSegments := 8, maxReferredSegments := 8, maxSymbolsPerDict := 16,
    maxSymbolsTotal := 64, maxSymbolSide := 32, maxTextInstances := 64,
    maxPatterns := 16, maxGridCells := 64, maxHuffmanLines := 64,
    maxRetainedBytes := 2048, maxDecodedBytes := 2048, maxWork := 8192 }

private def fast (c : Sample) (L : Limits) (opt : DecodeOptions) : Except Error (Array Page) :=
  if c.embedded then (decodeEmbedded L c.globals c.data opt).map (fun p => #[p])
  else decodeFile L c.data opt

private def reference (c : Sample) (L : Limits) (opt : DecodeOptions) :
    Except Error (Array Spec.Page) :=
  if c.embedded then (Spec.decodeEmbedded L c.globals c.data opt).map (fun p => #[p])
  else Spec.decodeFile L c.data opt

private def same (a b : Spec.Page) : Bool :=
  a.number == b.number && a.info == b.info && a.defaultPixel == b.defaultPixel &&
    a.bitmap == b.bitmap

private def compareSpec (actual : Except Error (Array Page))
    (expected : Except Error (Array Spec.Page)) : Except String Unit :=
  match actual, expected with
  | .ok pages, .ok want => do
    unless pages.size == want.size do throw "page count differs"
    for (p, q) in pages.zip want do
      unless same p.toSpec q do throw s!"metadata or pixels differ on page {p.number}"
  | .error a, .error b =>
    if a == b then .ok () else .error s!"fast {repr a}, spec {repr b}"
  | .ok _, .error b => .error s!"fast accepted, spec {repr b}"
  | .error a, .ok _ => .error s!"fast {repr a}, spec accepted"

-- Check observable resource invariants independently of the specification.
private def checkBounds (L : Limits) (out : Except Error (Array Page)) : Except String String :=
  match out with
  | .error e =>
    match e.limit? with
    | none => .ok "rejected"
    | some k =>
      -- IAID lengths at the text stage use a strict bound on context count.
      let contexts := k == .symbolsTotal && e.stage == .text && e.b == 2 * L.maxSymbolsTotal
      if (if contexts then e.a ≥ e.b else e.a > e.b) && (contexts || e.b ≤ L.get k) then
        .ok "limited"
      else .error s!"inconsistent limit diagnostic {repr e}"
  | .ok pages => do
    unless pages.size ≤ L.maxPages do throw "page count exceeded"
    let mut total := 0
    for p in pages do
      let b := p.bitmap
      let size := ((b.width + 7) / 8) * b.height
      unless b.width ≤ L.maxPageSide && b.height ≤ L.maxPageSide &&
          b.width * b.height ≤ L.maxPageArea && size == b.data.size &&
          size ≤ L.maxRetainedBytes do throw s!"bitmap bounds exceeded on page {p.number}"
      total := total + size
    unless total ≤ L.maxDecodedBytes do throw "decoded bytes exceeded"
    return "accepted"

-- Replay the executable S3 work and allocation meter even on parser failures.
private def checkTrace (c : Sample) (L : Limits) (opt : DecodeOptions)
    (actual : Except Error (Array Page)) : Except String Unit := do
  let (trace, cap) := if c.embedded then
      ((Resources.meterDecodeEmbedded L c.globals c.data opt).map (fun p => #[p]),
        Resources.embeddedCap L (c.data.size + (c.globals.getD ByteArray.empty).size))
    else (Resources.meterDecodeFile L c.data opt, Resources.fileCap L c.data.size)
  unless trace.work + trace.alloc ≤ cap do throw "S3 trace exceeded budget"
  compareSpec actual (trace.out.map (Array.map Page.toSpec))

private def test (c : Sample) (opt : DecodeOptions) : Except String String := do
  let traced := decide (c.data.size + (c.globals.getD ByteArray.empty).size ≤ 160)
  let mut statuses := if traced then "trace" else "bounds"
  let mut compare := true
  for (tag, L) in [("small", small), ("tight", Limits.tight), ("default", Limits.default)] do
    let out := fast c L opt
    let status ← (checkBounds L out).mapError (fun msg => tag ++ " " ++ msg)
    if compare then
      (compareSpec out (reference c L opt)).mapError (fun msg => tag ++ " C11 " ++ msg)
      if tag == "small" && traced then
        (checkTrace c L opt out).mapError (fun msg => tag ++ " S3 " ++ msg)
    if tag == "small" && status == "limited" then compare := false
    statuses := statuses ++ " " ++ status
  return statuses

/-- Execute a single case. Use scripts/fuzz.sh for seed selection, replay and timing. -/
def main (args : List String) : IO UInt32 := do
  let seed :: idx :: rest := args | throw (IO.userError "use scripts/fuzz.sh")
  let some n := seed.toNat? | throw (IO.userError "expected seed")
  let some i := idx.toNat? | throw (IO.userError "expected index")
  let s := draw (draw n.toUInt64 ^^^ i.toUInt64)
  let src ← source (draw s) rest
  let (op, c) := mutate s src
  let opt := if s.toNat.testBit 33 then DecodeOptions.strict else DecodeOptions.lenient
  let desc := op ++ (if c.embedded then " embedded" else " file") ++
    (if s.toNat.testBit 33 then " strict" else " lenient")
  match test c opt with
  | .ok summary =>
    IO.println (desc ++ " " ++ summary)
    return 0
  | .error msg =>
    IO.eprintln (desc ++ " " ++ msg)
    return 1
