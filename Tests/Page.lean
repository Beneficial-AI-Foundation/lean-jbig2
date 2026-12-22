import JBIG2Spec.Decode
import JBIG2.Page
import JBIG2.GenericSegment
import JBIG2.File
import JBIG2Encode.Generic
import JBIG2Encode.Mmr
import JBIG2Encode.SegmentData

/-!
# Tests: generic region segments and page make-up (task 3.9)

Plan.md §5.2 "Segments and pages", §8; T.88 7.4.6, 7.4.8, 7.4.10, clause 8 (see
`docs/audit/page.md` for the primary-text review and 8.6p1 witnesses).

1. **Hand-built pages**: default pixel 0 and 1 (every pixel, and the padding of `pbm`),
   each combination operator against `CombOp.apply` pixel by pixel, the override rule
   (flag on/off, region operator equal/different, `lenientOp`), regions partly and wholly
   outside, a striped page of unknown height built from stripes and end-of-stripe segments
   (final height = last end row + 1, cropping, every end-of-stripe error, a page finished
   without end of stripe, growth refused by `Limits.tight`).
2. **Generic region segments**: data parts built with the reference encoders
   (`Encode.Generic.encodeBytes`, `Encode.Mmr.encodeBytes`) and `serGenericRegionHeader`,
   with known and unknown length (row count appended, declared height larger), decode back
   to the encoded bitmap; a row count above the height is `malformed`, a missing one
   `truncated`.
3. **Corpus** (skipped when `corpus/files` is absent; run from the repository root): every
   `.jb2`/`.jbig2` of the `jbig2dec`, `artifex-tests`, `serenity` and `hayro-jbig2` groups
   whose segment types are all in {38, 39, 48, 49, 50, 51, 52, 62} (generic-only: the
   types `python3 -I scripts/walk-segments.py --types` reports, decided here from
   `parseFile`'s segments) is decoded by a mini control procedure local to this test (pages
   in stream order; 3.10 writes the real one) and, when `jbig2dec` is installed, its pages
   as PBM files (`P4`, `<w> <h>`, `Bitmap.pbm defaultPixel` per page, concatenated) are
   compared byte for byte with `jbig2dec -t pbm -o`. Every mismatch is printed with its
   reason; the ones on `knownDeviations` (with the reason recorded there) do not fail the
   suite. Result (2026-12-16, jbig2dec 0.20): 82 generic-only streams, 75 bit-identical to
   jbig2dec (incl. the striped unknown-height `042_9`, the unknown-length MMR/MQ streams
   and every combination-operator stream); 4 that jbig2dec cannot decode (extended
   template ×3, `generic_unknown_length_custom_at`) equal jbig2dec's page of a stream
   coding the same image; 3 hayro `lenient_*` streams our strict decoder rejects.
   Interpreted (`#eval`) the corpus part takes 3.5–8.5 min (the nine 1728×2339 `042_*`
   pages); compiled it is fast.
-/

namespace JBIG2.Tests.Page

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL page: {name}"
  return 1

/-- The error of an `Except`, if any. -/
def err? {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

/-- Whether an `Except` failed as `malformed` at stage `page` with detail `b`. -/
def isPageErr {α : Type} (x : Except Error α) (b : Nat) : Bool :=
  match err? x with
  | some e => e.kind == .malformed && e.stage == .page && e.b == b
  | none => false

/-- Whether two bitmaps have the same size and pixels. -/
def same (a b : Bitmap) : Bool :=
  a.width == b.width && a.height == b.height &&
    (List.range a.height).all fun y => (List.range a.width).all fun x => a.get x y == b.get x y

/-- A bitmap from a pixel function. -/
def ofFn (w h : Nat) (f : Nat → Nat → Bool) : Bitmap :=
  (List.range h).foldl (fun b y => (List.range w).foldl (fun b x => b.set x y (f x y)) b)
    (Bitmap.alloc w h false)

/-- A page information record. -/
def mkInfo (w h : Nat) (defPix : Bool := false) (op : CombOp := .or) (override : Bool := true)
    (striped : Bool := false) (maxStripe : Nat := 0) : PageInfo :=
  { width := w, height := h, xRes := 0, yRes := 0,
    flags := { lossless := true, refinements := false, defaultPixel := defPix,
               defaultOp := op, auxBuffers := false, opOverride := override },
    striped, maxStripe }

/-- A region information record. -/
def mkRegion (w h x y : Nat) (op : CombOp) : RegionInfo := { width := w, height := h, x, y, op }

/-! ## 1. Hand-built pages -/

/-- Default pixel 0 and 1: every pixel and every padding bit of the raster. -/
def defaultPixelChecks : IO Nat := do
  let mut f := 0
  for d in [false, true] do
    match PageState.new Limits.default (mkInfo 13 5 d) >>= (·.finish) with
    | .ok b =>
      f := f + (← expect s!"default pixel {d}: pixels"
        (b.width == 13 && b.height == 5 && same b (ofFn 13 5 fun _ _ => d)))
      let ras := b.pbm d
      f := f + (← expect s!"default pixel {d}: raster bytes all {if d then 255 else 0}"
        (ras.size == 10 && ras.data.all (· == (if d then 0xFF else 0))))
    | .error _ => f := f + (← expect s!"default pixel {d}: page" false)
  return f

/-- A full-page OR must discard dirty source padding. A later full-page
OR must keep the pixels set by the first region. -/
def fullPageChecks : IO Nat := do
  let ri := mkRegion 11 2 0 0 .or
  let src := ((Bitmap.alloc 11 2 true).set 0 0 false).set 10 1 false
  let some first := (PageState.new Limits.default (mkInfo 11 2) >>=
      (·.placeRegion ri src)).toOption
    | expect "full page OR placement" false
  let f ← expect "full page OR clears raw padding"
    (first.bitmap.data.data == #[0x7f, 0xe0, 0xff, 0xc0])
  let next := (Bitmap.alloc 11 2 false).set 0 0 true
  let some out := (first.placeRegion ri next >>= (·.finish)).toOption
    | expect "second full page OR placement" false
  return f + (← expect "second full page OR preserves the first image"
    (out.data.data == #[0xff, 0xe0, 0xff, 0xc0]))

/-- A 9×6 page pattern and a 6×4 region pattern for the operator checks. -/
def pagePat (x y : Nat) : Bool := (x + 2 * y) % 3 == 0
/-- See `pagePat`. -/
def regPat (x y : Nat) : Bool := (x * y + x) % 2 == 1

/-- Each operator: a 6×4 region at (2, 1), then a 6×4 region at (6, 4) (partly outside),
against `CombOp.apply` pixel by pixel. -/
def operatorChecks : IO Nat := do
  let mut f := 0
  for op in [CombOp.or, .and, .xor, .xnor, .replace] do
    for d in [false, true] do
      let st0 : PageState :=
        { limits := Limits.default, info := mkInfo 9 6 d .or true,
          bitmap := ofFn 9 6 pagePat }
      let reg := ofFn 6 4 regPat
      match st0.placeRegion (mkRegion 6 4 2 1 op) reg >>= (·.placeRegion (mkRegion 6 4 6 4 op) reg)
          >>= (·.finish) with
      | .ok b =>
        let exp := fun x y =>
          let v1 := if 2 ≤ x ∧ x < 8 ∧ 1 ≤ y ∧ y < 5 then
              CombOp.apply op (pagePat x y) (regPat (x - 2) (y - 1)) else pagePat x y
          if 6 ≤ x ∧ 4 ≤ y then CombOp.apply op v1 (regPat (x - 6) (y - 4)) else v1
        f := f + (← expect s!"operator {repr op} (default pixel {d})" (same b (ofFn 9 6 exp)))
      | .error _ => f := f + (← expect s!"operator {repr op}: placement" false)
  return f

/-- The override rule: flag off and region op ≠ page default → malformed (b = 1) unless
`lenientOp`; equal → accepted; flag on → anything. -/
def overrideChecks : IO Nat := do
  let mut f := 0
  let reg := ofFn 4 4 regPat
  let some st := (PageState.new Limits.default (mkInfo 8 8 false .xor false)).toOption
    | expect "override: page" false
  f := f + (← expect "override off, region XOR = default: accepted"
    ((st.placeRegion (mkRegion 4 4 0 0 .xor) reg).toBool))
  f := f + (← expect "override off, region OR ≠ XOR: malformed b=1"
    (isPageErr (st.placeRegion (mkRegion 4 4 0 0 .or) reg 77) 1))
  f := f + (← expect "override off, region REPLACE: malformed b=1, offset kept"
    (match err? (st.placeRegion (mkRegion 4 4 0 0 .replace) reg 77) with
     | some e => e.offset == 77 && e.a == 4 && e.b == 1
     | none => false))
  f := f + (← expect "override off, lenientOp: accepted with the region's op"
    (match st.placeRegion (mkRegion 4 4 0 0 .replace) (ofFn 4 4 fun _ _ => true) 0 true
        >>= (·.finish) with
     | .ok b => b.get 0 0 && b.get 3 3 && !b.get 4 4
     | .error _ => false))
  let some st1 := (PageState.new Limits.default (mkInfo 8 8 false .xor true)).toOption
    | expect "override: page 2" false
  f := f + (← expect "override on: AND accepted"
    ((st1.placeRegion (mkRegion 4 4 0 0 .and) reg).toBool))
  return f

/-- Regions partly and wholly outside the page: clipped, size unchanged. -/
def outsideChecks : IO Nat := do
  let mut f := 0
  let some st := (PageState.new Limits.default (mkInfo 10 7 false)).toOption
    | expect "outside: page" false
  let blk := ofFn 5 5 fun _ _ => true
  for (x, y) in [(8, 5), (0, 6), (9, 0), (10, 0), (0, 7), (4294967295, 4294967295)] do
    match st.placeRegion (mkRegion 5 5 x y .or) blk >>= (·.finish) with
    | .ok b =>
      f := f + (← expect s!"outside ({x}, {y})"
        (same b (ofFn 10 7 fun i j => x ≤ i ∧ i < x + 5 ∧ y ≤ j ∧ j < y + 5)))
    | .error _ => f := f + (← expect s!"outside ({x}, {y}): placement" false)
  return f

/-- A striped page of unknown height: maximum stripe 4, stripes of 4, 4 and 2 rows. -/
def stripedChecks : IO Nat := do
  let mut f := 0
  let info := mkInfo 11 unknownPageHeight true .or true true 4
  let some st := (PageState.new Limits.default info).toOption | expect "striped: page" false
  f := f + (← expect "striped: starts with 0 rows" (st.bitmap.height == 0))
  let s1 := ofFn 11 4 fun x y => (x + y) % 2 == 0
  let s2 := ofFn 11 4 fun x y => x == y
  let s3 := ofFn 11 2 fun x _ => x % 3 == 0
  let run := st.placeRegion (mkRegion 11 4 0 0 .xor) s1 >>= (·.endOfStripe 3)
    >>= (·.placeRegion (mkRegion 11 4 0 4 .xor) s2) >>= (·.endOfStripe 7)
    >>= (·.placeRegion (mkRegion 11 2 0 8 .xor) s3) >>= (·.endOfStripe 9)
  match run >>= (·.finish) with
  | .ok b =>
    -- default pixel 1, XOR: pixels are inverted region pixels
    let exp := fun x y =>
      !(if y < 4 then s1.get x y else if y < 8 then s2.get x (y - 4) else s3.get x (y - 8))
    f := f + (← expect "striped: 11x10 page from three stripes" (same b (ofFn 11 10 exp)))
  | .error e => f := f + (← expect s!"striped: run ({repr e})" false)
  -- the end row decides the height: an end row below the regions grows, rows past it are cut
  match st.placeRegion (mkRegion 11 4 0 0 .or) s1 >>= (·.endOfStripe 2) >>= (·.finish) with
  | .ok b => f := f + (← expect "striped: cropped to end row 2 + 1"
      (b.height == 3 && same b (ofFn 11 3 fun x y => s1.get x y || true)))
  | .error _ => f := f + (← expect "striped: crop run" false)
  match st.endOfStripe 1 >>= (·.finish) with
  | .ok b => f := f + (← expect "striped: no region, end row 1 → 2 rows of default pixel"
      (same b (ofFn 11 2 fun _ _ => true)))
  | .error _ => f := f + (← expect "striped: empty run" false)
  -- errors
  f := f + (← expect "striped: finish without end of stripe → b=6"
    (isPageErr (st.placeRegion (mkRegion 11 4 0 0 .or) s1 >>= (·.finish)) 6))
  f := f + (← expect "striped: end row not increasing → b=3"
    (isPageErr (st.endOfStripe 3 >>= (·.endOfStripe 3)) 3))
  f := f + (← expect "striped: first stripe longer than the maximum → b=5"
    (isPageErr (st.endOfStripe 5) 5))
  f := f + (← expect "striped: later stripe longer than the maximum → b=5"
    (isPageErr (st.endOfStripe 3 >>= (·.endOfStripe 8)) 5))
  f := f + (← expect "striped: stripes of exactly the maximum accepted"
    ((st.endOfStripe 4 >>= (·.endOfStripe 8)).toBool))
  -- known height, striped
  let some k := (PageState.new Limits.default (mkInfo 11 6 false .or true true 4)).toOption
    | expect "striped: known page" false
  f := f + (← expect "known height: end row inside the page accepted"
    ((k.endOfStripe 3 >>= (·.endOfStripe 5) >>= (·.finish)).toBool))
  f := f + (← expect "known height: end row at the page height → b=4"
    (isPageErr (k.endOfStripe 3 >>= (·.endOfStripe 6)) 4))
  let some n := (PageState.new Limits.default (mkInfo 11 6 false)).toOption
    | expect "striped: unstriped page" false
  f := f + (← expect "end of stripe on an unstriped page → b=2" (isPageErr (n.endOfStripe 3) 2))
  -- growth is checked against the limits
  let some t := (PageState.new Limits.tight
      (mkInfo 2048 unknownPageHeight false .or true true 32767)).toOption
    | expect "striped: tight page" false
  f := f + (← expect "growth past maxPageArea → limitExceeded"
    (match err? (t.placeRegion (mkRegion 1 1 0 4000 .or) (ofFn 1 1 fun _ _ => true)) with
     | some e => e.kind == .limitExceeded .pageArea && e.stage == .page
     | none => false))
  f := f + (← expect "end row past maxPageSide → limitExceeded"
    (match err? (t.endOfStripe 5000) with
     | some e => e.kind == .limitExceeded .pageSide
     | none => false))
  f := f + (← expect "known page larger than the limits → limitExceeded"
    ((err? (PageState.new Limits.tight (mkInfo 5000 5000))).isSome))
  return f

/-! ## 2. Generic region segments -/

/-- A reader over a list of bytes. -/
def rdr (l : List UInt8) : Reader := Reader.ofByteArray (pack l)

/-- Big-endian 32-bit bytes. -/
def be32 (v : Nat) : List UInt8 :=
  [UInt8.ofNat (v / 16777216), UInt8.ofNat (v / 65536), UInt8.ofNat (v / 256), UInt8.ofNat v]

/-- The template-0 nominal AT pixels. -/
def nominalT0 : List ATPixel := [⟨3, -1⟩, ⟨-3, -1⟩, ⟨2, -2⟩, ⟨-2, -2⟩]

/-- Known and unknown length, MQ and MMR, against the encoded bitmap. -/
def segmentChecks : IO Nat := do
  let mut f := 0
  let w := 21
  let h := 9
  let bm := ofFn w h fun x y => (x * 7 + y * 3) % 5 < 2 || x == y
  let mq : Spec.Generic.Params := { width := w, height := h, gbTemplate := 0, atPixels := nominalT0 }
  let mqBytes := Encode.Generic.encodeBytes mq bm.toSpec
  let mmrBytes := Encode.Mmr.encodeBytes bm.toSpec true
  for mmr in [false, true] do
    let flags : GenericFlags := { mmr, template := 0, tpgdon := false, ext := false }
    let ats := if mmr then [] else nominalT0
    let coded := if mmr then mmrBytes ++ [0, 0] else mqBytes
    let hdr (hh : Nat) : List UInt8 :=
      Encode.serGenericRegionHeader { region := mkRegion w hh 3 4 .or, flags, atPixels := ats }
    let tag := if mmr then "MMR" else "MQ"
    let known := if mmr then Encode.Mmr.encodeBytes bm.toSpec false ++ [0, 0] else mqBytes
    match decodeGenericSegment Limits.default (rdr (hdr h ++ known)) false with
    | .ok (ri, b) => f := f + (← expect s!"{tag} known length" (same b bm && ri.x == 3 && ri.y == 4))
    | .error e => f := f + (← expect s!"{tag} known length ({repr e})" false)
    match decodeGenericSegment Limits.default (rdr (hdr 0xFFFFFFFF ++ coded ++ be32 h)) true with
    | .ok (ri, b) => f := f + (← expect s!"{tag} unknown length, height 0xFFFFFFFF"
        (same b bm && ri.height == h))
    | .error e => f := f + (← expect s!"{tag} unknown length ({repr e})" false)
    match decodeGenericSegment Limits.default (rdr (hdr 40 ++ coded ++ be32 h)) true with
    | .ok (ri, b) => f := f + (← expect s!"{tag} unknown length, declared 40, rows {h}"
        (same b bm && ri.height == h))
    | .error e => f := f + (← expect s!"{tag} unknown length 40 ({repr e})" false)
    f := f + (← expect s!"{tag} row count above the height → malformed"
      (match err? (decodeGenericSegment Limits.default (rdr (hdr 5 ++ coded ++ be32 h)) true) with
       | some e => e.kind == .malformed && e.a == h && e.b == 5
       | none => false))
    f := f + (← expect s!"{tag} row count missing → truncated"
      (match err? (decodeGenericSegment Limits.default (rdr (hdr 5 ++ [0, 0, 1])) true) with
       | some e => e.kind == .truncated
       | none => false))
  return f

/-! ## 3. Corpus -/

/-- Segment type codes of a generic-only stream. -/
def genericOnlyTypes : List Nat := [38, 39, 48, 49, 50, 51, 52, 62]

/-- Streams on which we and jbig2dec 0.20 knowingly disagree, with the reason (they do not
fail the suite), and optionally a stream of the same directory that encodes the same page
and that jbig2dec decodes: our page must then equal jbig2dec's page of that stream (the hayro
`generic_*` streams code one 163×109 image, the `*_tpgdon` ones another). -/
def knownDeviations : List (String × String × Option String) :=
  [ ("generic_template0_ext.jbig2", "extended template: jbig2dec refuses it (no oracle)",
      some "generic_template0.jbig2"),
    ("generic_template0_ext_custom_at.jbig2", "extended template: jbig2dec refuses it",
      some "generic_template0.jbig2"),
    ("generic_template0_ext_custom_at_tpgdon.jbig2", "extended template: jbig2dec refuses it",
      some "generic_template0_custom_at_tpgdon.jbig2"),
    ("generic_unknown_length_custom_at.jbig2",
      "jbig2dec mis-measures the unknown length (FF AC inside the AT bytes, Gotchas 1.3)",
      some "generic_template0.jbig2"),
    ("lenient_colour_region.jbig2", "region flag COLEXTFLAG: unsupported (1.4); 7.4 decides",
      none),
    ("lenient_mmr_rows_missing.jbig2", "MMR data ends before the last row: truncated (3.7a); \
      jbig2dec leaves the rows white; 7.4 decides", none),
    ("lenient_reserved_region_flags.jbig2", "reserved region flag bits: malformed (1.4); \
      7.4 decides", none) ]

/-- The mini control procedure: decodes the pages of a generic-only stream in stream order
(page information starts a page, finishing the previous one as jbig2dec does; end of page
and the end of the input finish it). Returns each page's bitmap and default pixel. -/
def decodePages (L : Limits) (d : ByteArray) : Except Error (Array (Bitmap × Bool)) := do
  let pf ← parseFile L d
  let inp : Input := { main := d }
  let mut cur : Option PageState := none
  let mut pages : Array (Bitmap × Bool) := #[]
  for s in pf.segments do
    let r ← inp.dataReader s
    match s.header.type with
    | .pageInfo =>
      if let some st := cur then pages := pages.push (← st.finish s.dataStart, st.defaultPixel)
      let (pi, _) ← parsePageInfo L (r.withStage .page)
      cur := some (← PageState.new L pi s.dataStart)
    | .immediateGeneric | .immediateLosslessGeneric =>
      let some st := cur | throw (Error.malformed .page s.dataStart 0 100)
      let (ri, b) ← decodeGenericSegment L r s.header.dataLength.isNone
      cur := some (← st.placeRegion ri b s.dataStart)
    | .endOfStripe =>
      let some st := cur | throw (Error.malformed .page s.dataStart 0 100)
      let (e, _) ← parseEndOfStripe (r.withStage .page)
      cur := some (← st.endOfStripe e.endRow s.dataStart)
    | .endOfPage =>
      let some st := cur | throw (Error.malformed .page s.dataStart 0 100)
      pages := pages.push (← st.finish s.dataStart, st.defaultPixel)
      cur := none
    | _ => pure ()
  if let some st := cur then pages := pages.push (← st.finish, st.defaultPixel)
  return pages

/-- The pages as `jbig2dec -t pbm -o` writes them: one PBM file per page, concatenated. -/
def pbmFile (pages : Array (Bitmap × Bool)) : ByteArray :=
  pages.foldl (fun acc (b, d) =>
    acc ++ s!"P4\n{b.width} {b.height}\n".toUTF8 ++ b.pbm d) ByteArray.empty

/-- The sizes of the pages in a `jbig2dec -t pbm` output (for mismatch reports). -/
def pbmSizes (d : ByteArray) : String :=
  -- first header only
  let s := String.fromUTF8? (d.extract 0 (min 24 d.size))
  match s with
  | some t => ((t.splitOn "\n").take 2).toString
  | none => "?"

/-- Runs jbig2dec on `p`: `some (exit code, output bytes, stderr)`, `none` when not
installed. -/
def runJbig2dec (p : System.FilePath) : IO (Option (UInt32 × ByteArray × String)) := do
  let (h, tmp) ← IO.FS.createTempFile
  h.flush
  let out ← (some <$> IO.Process.output
      { cmd := "jbig2dec", args := #["-t", "pbm", "-o", tmp.toString, p.toString] })
    <|> pure none
  let res ← match out with
    | some o =>
      if o.exitCode == 255 && o.stderr.isEmpty then pure none
      else pure (some (o.exitCode, ← IO.FS.readBinFile tmp, o.stderr))
    | none => pure none
  try IO.FS.removeFile tmp catch _ => pure ()
  return res

/-- The corpus part (see the module doc). -/
def runCorpus : IO Nat := do
  let root : System.FilePath := "corpus/files"
  if !(← root.pathExists) then
    IO.println "  page: corpus/files absent, corpus part skipped"
    return 0
  let mut f := 0
  let mut nGeneric := 0
  let mut nDecoded := 0
  let mut nCompared := 0
  let mut nMatch := 0
  -- Probe the tool once: a missing command may "run" with a nonzero exit code instead of
  -- throwing (seen on the CI runners), which must not count as jbig2dec failing a stream.
  let probe ← (some <$> IO.Process.output { cmd := "jbig2dec", args := #["--version"] })
    <|> pure none
  let mut haveTool := match probe with
    | some o => o.exitCode == 0
    | none => false
  for g in ["jbig2dec", "artifex-tests", "serenity", "hayro-jbig2"] do
    let dir := root / g
    if !(← dir.pathExists) then continue
    let files ← dir.walkDir
    let files := files.qsort (fun a b => a.toString < b.toString)
    for p in files do
      if p.extension != some "jb2" && p.extension != some "jbig2" then continue
      let d ← IO.FS.readBinFile p
      let .ok pf := parseFile Limits.default d | continue
      if !pf.segments.all (genericOnlyTypes.contains ·.header.type.toCode) then continue
      nGeneric := nGeneric + 1
      let name := p.fileName.getD p.toString
      let known := knownDeviations.find? (·.1 == name)
      let report (why : String) : IO Nat := do
        match known with
        | some (_, r, none) =>
          IO.println s!"    known deviation {name}: {why} ({r})"
          return 0
        | some (_, r, some other) =>
          -- our page must equal jbig2dec's page of the stream coding the same image
          let ours := (decodePages Limits.default d).toOption.map pbmFile
          let ref ← runJbig2dec (p.withFileName other)
          match ours, ref with
          | some mine, some (0, out, _) =>
            if mine == out then
              IO.println s!"    known deviation {name}: {why} ({r}); our page = jbig2dec's {other}"
              return 0
            IO.eprintln s!"  FAIL page: {g}/{name}: {why}; our page ≠ jbig2dec's {other}"
            return 1
          | _, _ =>
            IO.eprintln s!"  FAIL page: {g}/{name}: {why}; no comparison with {other}"
            return 1
        | none =>
          IO.eprintln s!"  FAIL page: {g}/{name}: {why}"
          return 1
      let ours := decodePages Limits.default d
      if ours.toBool then nDecoded := nDecoded + 1
      let ref ← if haveTool then runJbig2dec p else pure none
      match ref with
      | none =>
        haveTool := false
        if let .error e := ours then
          IO.println s!"    {name}: our decoder fails ({repr e.kind}, {repr e.stage}, \
            offset {e.offset}, a {e.a}, b {e.b}); jbig2dec not run"
      | some (code, out, err) =>
        nCompared := nCompared + 1
        let refFails := code != 0 || out.size == 0 || (err.splitOn "FATAL").length > 1
        match ours with
        | .ok pages =>
          let mine := pbmFile pages
          if mine == out then nMatch := nMatch + 1
          else if refFails then
            f := f + (← report s!"we decode {pages.size} page(s), jbig2dec fails")
          else
            let sizes := pages.toList.map fun (b, _) => s!"{b.width}x{b.height}"
            f := f + (← report s!"pages differ: ours {sizes} ({mine.size} bytes), \
              jbig2dec {pbmSizes out} ({out.size} bytes)")
        | .error e =>
          let why := s!"our decoder fails ({repr e.kind}, {repr e.stage}, offset {e.offset}, \
            a {e.a}, b {e.b})"
          if refFails then
            nMatch := nMatch + 1
            IO.println s!"    {name}: both fail: {why}"
          else f := f + (← report s!"{why}; jbig2dec decodes ({out.size} bytes)")
  IO.println s!"  page: corpus {nGeneric} generic-only streams, {nDecoded} decoded by us, \
    {nCompared} compared with jbig2dec, {nMatch} agree (identical pages or both fail)"
  if !haveTool then IO.println "  page: jbig2dec not installed, comparison skipped"
  return f

/-! ## Page references before page growth (T.88 8.2 step 5c) -/

/-- One page-associated segment with no references, or an end-of-file segment. -/
private def pageSeg (i t : Nat) (data : List UInt8) : List UInt8 :=
  be32 i ++ [t.toUInt8, 0, if t = 51 then 0 else 1] ++ be32 data.length ++ data

/-- The two-pixel witness in docs/audit/page.md. Template 1, REPLACE, no prediction.
With reference 11 the two decisions use distinct contexts and give 01. With reference
00 they share context zero and give 00. -/
private def refinementStream (h y : Nat) (pixel : Bool) : List UInt8 :=
  let info := be32 2 ++ be32 h ++ be32 0 ++ be32 0 ++ [if pixel then 6 else 2, 0x80, 1]
  let region := be32 2 ++ be32 1 ++ be32 0 ++ be32 y ++ [4, 1, 0x3F, 0xFF, 0xAC]
  pageSeg 0 48 info ++ pageSeg 1 42 region ++ pageSeg 2 50 (be32 y)

/-- Compare visible pixels and page metadata on each public path. -/
private def refinementChecks : IO Nat := do
  let mut f := 0
  for (mode, opt) in [("strict", DecodeOptions.strict), ("lenient", DecodeOptions.lenient)] do
    for (h, y) in [(1, 0), (unknownPageHeight, 0), (unknownPageHeight, 0xFFFFFFFF)] do
      for pixel in [true, false] do
        let body := refinementStream h y pixel
        let stream := pack body
        let file := pack (fileId ++ [1] ++ be32 1 ++ body ++ pageSeg 3 49 [] ++ pageSeg 4 51 [])
        let check := fun (result : Except Error Spec.Page) => match result with
          | .ok p => y == 0 && p.number == 1 && p.info.height == h && p.defaultPixel == pixel &&
            p.bitmap == ⟨2, 1, [[false, pixel]]⟩
          | .error e => y != 0 && e.kind == .limitExceeded .pageSide && e.stage == .page
        let checkFile := fun (result : Except Error (Array Spec.Page)) => match result with
          | .ok ps => match ps.toList with
            | [p] => check (.ok p)
            | _ => false
          | .error e => check (.error e)
        let tag := s!"refinement {mode} h={h} y={y} default={pixel}"
        f := f + (← expect s!"{tag} file"
          (checkFile ((decodeFile Limits.tight file opt).map (Array.map Page.toSpec))))
        f := f + (← expect s!"{tag} spec file" (checkFile (Spec.decodeFile Limits.tight file opt)))
        f := f + (← expect s!"{tag} embedded"
          (check ((decodeEmbedded Limits.tight none stream opt).map Page.toSpec)))
        f := f + (← expect s!"{tag} spec embedded"
          (check (Spec.decodeEmbedded Limits.tight none stream opt)))
  -- Allocated zeroes must replace the default too. Only three columns are in the page.
  let p := (Bitmap.alloc 4 2 false).set 2 1 true
  let crop := fun (x y : Nat) (fill : Bool) (rows : List (List Bool)) =>
    let ri : RegionInfo := ⟨4, 2, x, y, .replace⟩
    let b := pageArea p ri fill
    let expected : Spec.Bitmap := ⟨4, 2, rows⟩
    b.data.size == 2 && b.toSpec == expected && Spec.pageArea p.toSpec ri fill == expected
  let drawn := [false, true, false, false]
  let blank := [false, false, false, false]
  let clipped := [true, true, true, false]
  f := f + (← expect "crop spans existing and missing rows" (crop 1 1 true [drawn, clipped]))
  f := f + (← expect "crop without default fill" (crop 1 1 false [drawn, blank]))
  f := f + (← expect "crop at maximum y" (crop 1 0xFFFFFFFF true [clipped, clipped]))
  f := f + (← expect "crop beyond page width" (crop 4 0xFFFFFFFF true [blank, blank]))
  return f

/-! ## Page flags, stripe boundaries and ordering (8.6p1) -/

private abbrev ExpectedPage := Except Error (List (List Bool))

/-- The first twelve cases are the wire samples in docs/audit/page.md. Use
the independent 2×1 white MMR row and template-1 refinement from that replay.
Error offsets include the 13-byte file header and short segment headers. -/
private def policyCases (lenient : Bool) : List (String × List UInt8 × Nat × ExpectedPage) :=
  let info := fun (h flags stripe : Nat) =>
    pageSeg 0 48 (be32 2 ++ be32 h ++ be32 0 ++ be32 0 ++ [flags.toUInt8] ++ be16 stripe)
  let eos := fun i row => pageSeg i 50 (be32 row)
  let region := fun (y op : Nat) => be32 2 ++ be32 1 ++ be32 0 ++ be32 y ++ [op.toUInt8]
  let clear := fun i y op => pageSeg i 38 (region y op ++ [1, 0x80])
  let refine := fun op => pageSeg 1 42 (region 0 op ++ [1, 0x3F, 0xFF, 0xAC])
  let aux := fun op =>
    let data := region 0 op ++ [1, 0x80]
    be32 1 ++ [36, 1, 1] ++ be32 data.length ++ data
  let draw := fun op =>
    let data := region 0 op ++ [1, 0x3F, 0xFF, 0xAC]
    be32 2 ++ [42, 0x20, 1, 1] ++ be32 data.length ++ data
  let u := info unknownPageHeight 12 0x8001
  let z := [false, false]
  let o := [true, true]
  let mixed := [false, true]
  let strict := fun (e : Error) row => if lenient then Except.ok [row] else Except.error e
  [("first distance one", u ++ eos 1 1, 2, .ok [o,o]),
   ("early write below", u ++ clear 1 1 1 ++ eos 2 0 ++ eos 3 1, 4, .ok [o,z]),
   ("later write above", u ++ eos 1 0 ++ clear 2 0 1 ++ eos 3 1, 4, .ok [z,o]),
   ("after final stripe", u ++ eos 1 0 ++ clear 2 0 1, 3, .ok [z]),
   ("no refinement permission", info 1 4 0 ++ refine 4, 2, .ok [mixed]),
   ("no auxiliary permission", info 1 2 0 ++ aux 0 ++ draw 0, 3, .ok [z]),
   ("unused intermediate AND", info 1 32 0 ++ aux 1, 2, .ok [z]),
   ("immediate AND", info 1 4 0 ++ clear 1 0 1, 2, strict (.malformed .page 54 1 1) z),
   ("early local comment", pageSeg 0 62 (be32 0x20000000 ++ [0]) ++
      pageSeg 1 48 ((info 1 0 0).drop 11), 2, .ok [z]),
   ("page refinement OR", info 1 6 0 ++ refine 0, 2, strict (.malformed .refine 54 0 2) o),
   ("changed operator", info 1 98 0 ++ aux 1 ++ draw 0, 3, strict (.malformed .refine 85 4 3) z),
   ("permitted auxiliary", info 1 34 0 ++ aux 0 ++ draw 0, 3, .ok [z]),
   ("first distance zero", info unknownPageHeight 12 0x8000 ++ eos 1 0, 2, .ok [o]),
   ("separate stripes", u ++ eos 1 0 ++ clear 2 1 1 ++ eos 3 1, 4, .ok [o,z]),
   ("known striped without marker", info 1 12 0x8001, 1, .ok [o]),
   ("first distance too large", u ++ eos 1 2, 2, .error (.malformed .page 54 2 5)),
   ("later distance too large", u ++ eos 1 0 ++ eos 2 2, 3, .error (.malformed .page 69 2 5)),
   ("repeated end row", u ++ eos 1 0 ++ eos 2 0, 3, .error (.malformed .page 69 0 3)),
   ("unknown without marker", u, 1, .error (.malformed .page 54 0 6)),
   ("unknown unstriped", info unknownPageHeight 0 0, 1, .error (.malformed .page 41 0 1)),
   ("override permitted", info 1 68 0 ++ clear 1 0 1, 2, .ok [z]),
   ("matching intermediate AND", info 1 38 0 ++ aux 1 ++ draw 1, 3,
      strict (.malformed .page 85 1 1) z),
   ("permitted intermediate AND", info 1 102 0 ++ aux 1 ++ draw 1, 3, .ok [z]),
   ("marker on unstriped page", info 1 0 0 ++ eos 1 0, 2, .error (.malformed .page 54 0 2)),
   ("past known height", info 1 0 0x8001 ++ eos 1 1, 2, .error (.malformed .page 54 1 4)),
   ("early region", clear 0 0 0 ++ pageSeg 1 48 ((info 1 0 0).drop 11), 2,
      .error (.malformed .segmentGraph 13 0 1))]

/-- Page information order 1, 3, 2, with ends in reverse order. -/
private def orderedPages : ByteArray :=
  let localSeg := fun (i t p : Nat) (data : List UInt8) =>
    be32 i ++ [t.toUInt8, 0, p.toUInt8] ++ be32 data.length ++ data
  let info := fun i p => localSeg i 48 p (be32 p ++ be32 1 ++ be32 0 ++ be32 0 ++ [0,0,0])
  pack (fileId ++ [1] ++ be32 3 ++ info 0 1 ++ info 1 3 ++ info 2 2 ++
    localSeg 3 49 2 [] ++ localSeg 4 49 3 [] ++ localSeg 5 49 1 [] ++ pageSeg 6 51 [])

/-- Run the flag and ordering witnesses through both public file decoders. -/
private def policyChecks : IO Nat := do
  let mut failures := 0
  for (mode, opt, lenient) in [("strict", DecodeOptions.strict, false),
      ("lenient", DecodeOptions.lenient, true)] do
    let both := fun data =>
      [("fast", (decodeFile Limits.tight data opt).map (Array.map Page.toSpec)),
       ("spec", Spec.decodeFile Limits.tight data opt)]
    for (name, body, n, want) in policyCases lenient do
      let file := pack (fileId ++ [1] ++ be32 1 ++ body ++ pageSeg n 49 [] ++ pageSeg (n+1) 51 [])
      for (path, result) in both file do
        let ok := match result, want with
          | .ok #[p], .ok rows => p.number == 1 && p.bitmap == ⟨2,rows.length,rows⟩
          | .error e, .error expected => e == expected
          | _, _ => false
        failures := failures + (← expect s!"{name} {mode} {path}" ok)
    for (path, result) in both orderedPages do
      let ok := match result with
        | .ok ps => ps.toList.map (·.number) == [1,3,2] &&
            ps.all fun p => p.bitmap == Spec.Bitmap.new p.number 1 false
        | .error _ => false
      failures := failures + (← expect s!"page information order {mode} {path}" ok)
  return failures

/-! ## Suite -/

/-- Runs every check; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  f := f + (← defaultPixelChecks)
  f := f + (← fullPageChecks)
  f := f + (← operatorChecks)
  f := f + (← overrideChecks)
  f := f + (← outsideChecks)
  f := f + (← stripedChecks)
  f := f + (← refinementChecks)
  f := f + (← policyChecks)
  f := f + (← segmentChecks)
  f := f + (← runCorpus)
  return f

end JBIG2.Tests.Page
