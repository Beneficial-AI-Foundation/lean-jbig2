import JBIG2Spec.Decode
import JBIG2Encode.Encode

/-!
# Unit and corpus tests: structure validation (Plan.md §5.2 "Segments and pages"; T.88 7.1, 7.2.4, 7.2.5, 7.3.1, 7.3.2, 7.4.9; task 1.6)

Hand-built segment lists (records, no bytes: `validate` reads only headers, sources, offsets
and the trailing counts) for each rule of `JBIG2/Structure.lean`, valid and violating; clause
numbers from secondary sources (`docs/standard.md` §1). The corpus part (skipped when
`corpus/files` is absent; run from the repository root) parses and validates every
`.jb2`/`.jbig2` file of the `jbig2dec`, `artifex-tests` and `serenity` groups, which must all
validate except the known deviations below; it also checks that hayro-jbig2's structural
`lenient_*` streams are rejected by the rule they break and that its other streams validate.

Embedded fixtures also decode the second copy of a repeated dictionary (7.2.4).

**Known deviations** (strict mode): the 15 T.89 `200-*-stripe.jb2` streams of
`artifex-tests` refer to their pattern dictionary after a halftone region cleared its
retention bit (7.2.4; SerenityOS tolerates this as a "Power JBIG2 quirk"): rule
`deadReference`; they validate with `Options.deadRefs`. The `042_*`/`amb_*` streams give end
of file a page association, tolerated by default (`Options.eofPage`).
-/

namespace JBIG2.Tests.Structure

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL structure: {name}"
  return 1

/-- A segment record: number, type code, page, referred-to numbers, source, whether it
retains itself, retention bits of its references (default all retained). -/
def sg (num type page : Nat) (refs : List Nat := []) (src : Source := .main)
    (keep : Bool := true) (refKeep : List Bool := []) (off : Nat := 0) : Segment :=
  let bits := keep :: (refs.zipIdx.map fun (_, k) => refKeep.getD k true)
  { header := { number := num, type := SegmentType.ofCode type, deferredNonRetain := false,
                pageAssocLong := false, longForm := refs.length > 4,
                retention := bits ++ List.replicate 8 false, referred := refs, page,
                dataLength := some 0 },
    source := src, headerStart := off, dataStart := 0, dataLen := 0 }

/-- A sequential file with the given segments and declared page count. -/
def fileOf (segs : List Segment) (pages : Option Nat := none) (trailing : Nat := 0) :
    ParsedFile :=
  { header := some { organisation := .sequential, extTemplates := false, pageCount := pages },
    segments := segs.toArray, trailing }

/-- An embedded stream (no file header). -/
def embOf (segs : List Segment) : ParsedFile :=
  { header := none, segments := segs.toArray, trailing := 0 }

/-- The rule a validation breaks (`none` when it succeeds). -/
def ruleOf (r : Except Violation Structure) : Option Rule :=
  match r with
  | .ok _ => none
  | .error v => some v.rule

/-- Validates with default limits and the given options; the rule broken, if any. -/
def chk (pf : ParsedFile) (opt : Options := {}) : Option Rule :=
  ruleOf (validateV Limits.default pf opt)

/-- Page information (48) of page `p` with number `n`. -/
def pinfo (n p : Nat) : Segment := sg n 48 p

/-- A one-page sequential file: page information 0, `body`, end of page, end of file. -/
def page1 (body : List Segment) (eopNum : Nat := 90) : ParsedFile :=
  fileOf ([pinfo 0 1] ++ body ++ [sg eopNum 49 1, sg (eopNum + 1) 51 0])

-- The count and two reference bits are 40, 42, 44 or 46 hex.
private def repeatedTargets : IO Nat := do
  let mut f := 0
  for tol in [false,true] do
    let opt : Options := { deadRefs := tol }
    for a in [false,true] do
      for b in [false,true] do
        let name := s!"repeated reference {a}/{b}, tolerance {tol}"
        let body := [sg 7 0 0, sg 8 6 1 [7,7] (keep := false) (refKeep := [a,b])]
        f := f + (← expect name (match validateV Limits.default (page1 body) opt with
          | .ok s => (s.nodes[2]?.map (·.refs)) == some [1,1]
          | .error _ => false))
        let later := page1 (body ++ [sg 9 6 1 [7] (off := 1234)])
        f := f + (← expect s!"{name}, later use" (match validateV Limits.default later opt with
          | .ok _ => tol || (a && b)
          | .error v => !tol && !(a && b) && v == ⟨.deadReference,1234,9,7⟩))
    let body := [sg 7 0 0, sg 9 0 0, sg 10 6 1 [9,7,9] (refKeep := [false,true,true])]
    let later := page1 (body ++ [sg 11 6 1 [7]])
    f := f + (← expect s!"ordered references, tolerance {tol}"
      (match validateV Limits.default later opt with
       | .ok s => (s.nodes[3]?.map (·.refs)) == some [2,1,2]
       | .error _ => false))
    let dead := page1 [sg 7 0 0, sg 9 0 0 (keep := false),
      sg 10 6 1 [7,7,9] (refKeep := [false,true,true])]
    f := f + (← expect s!"dead on entry, tolerance {tol}"
      (match validateV Limits.default dead opt with
       | .ok _ => tol
       | .error v => !tol && v == ⟨.deadReference,0,10,9⟩))
    f := f + (← expect s!"duplicate refinement references, tolerance {tol}"
      (chk (page1 [sg 1 36 1, sg 2 42 1 [1,1]]) opt == some .refCount))
  return f

-- Use symbol ID 1 from two copies of a single-symbol dictionary.
private def repeatedWire : IO Nat := do
  let seg := fun (n : Nat) (kind : UInt8) (fields data : List UInt8) =>
    be32 n ++ [kind] ++ fields ++ [1] ++ be32 data.length ++ data
  let info := seg 0 48 [0] (be32 1 ++ be32 1 ++ be32 0 ++ be32 0 ++ [0,0,0])
  let src : Spec.Bitmap := .new 1 1 true
  let dict := seg 1 0 [1] (Encode.dictionaryData src)
  let hd := Encode.textHeader ⟨1,1,0,0,.or⟩
  let params := Spec.Text.Params.ofHeader hd [src,src] 1
  let plan : Encode.Text.Plan :=
    { dt0 := 1, strips := [{ dt := 1, insts := [{ s := 0, t := 0, id := 1 }] }] }
  let data := Encode.serTextRegionHeader hd ++ Encode.Text.encodeArithBytes params plan
  let later := seg 3 7 [0x20,1] (Encode.textData hd.region src)
  let mut f := 0
  for opt in [DecodeOptions.strict, DecodeOptions.lenient] do
    for flags in [0x40,0x42,0x44,0x46] do
      let body := info ++ dict ++ seg 2 7 [flags,1,1] data
      for again in [false,true] do
        let bytes := pack (body ++ if again then later else [])
        let reject := again && flags != 0x46 && !opt.graph.deadRefs
        let check := fun (out : Except Error Spec.Page) => match out with
          | .ok p => !reject && p.bitmap.rows == [[true]]
          | .error e => reject && e == .malformed .segmentGraph body.length 3 1
        let name := s!"flags {flags}, later {again}, tolerance {opt.graph.deadRefs}"
        f := f + (← expect s!"fast {name}"
          (check ((decodeEmbedded Limits.default none bytes opt).map Page.toSpec)))
        f := f + (← expect s!"spec {name}"
          (check (Spec.decodeEmbedded Limits.default none bytes opt)))
  return f

/-- Valid streams and the structure built for them. -/
def runValid : IO Nat := do
  let mut f := 0
  -- page info, symbol dictionary (page 0), text region referring to it, end of page, end of file
  let pf := page1 [sg 1 0 0, sg 2 6 1 [1]] 3
  match validateV Limits.default pf with
  | .ok s =>
    f := f + (← expect "valid: 5 nodes" (s.nodes.size == 5))
    f := f + (← expect "valid: pages = [0]" (s.pages == #[0]))
    f := f + (← expect "valid: text refs = [1]" ((s.nodes[2]?.map (·.refs)) == some [1]))
    f := f + (← expect "valid: text page info = 0" ((s.nodes[2]?.map (·.pageInfo)) == some (some 0)))
    f := f + (← expect "valid: dict global"
      ((s.nodes[1]?.map (·.assoc)) == some PageAssoc.global))
    f := f + (← expect "valid: text page 1"
      ((s.nodes[2]?.map (·.assoc)) == some (PageAssoc.page 1)))
    f := f + (← expect "valid: segments kept"
      (s.nodes.toList.map (·.number) == [0, 1, 2, 3, 4]))
    if h : 2 < s.nodes.size then
      f := f + (← expect "valid: refsFin" ((s.refsFin 2 h).map Fin.val == [1]))
      f := f + (← expect "valid: depth 1" (s.depth 2 h == 1))
    else f := f + (← expect "valid: index 2" false)
  | .error v => f := f + (← expect s!"valid stream ({repr v.rule})" false)
  -- refinement chains: depth 3 (36 ← 40 ← 40 ← 42)
  let chain := page1 [sg 1 36 1, sg 2 40 1 [1], sg 3 40 1 [2], sg 4 42 1 [3]] 5
  match validateV Limits.default chain with
  | .ok s =>
    if h : 4 < s.nodes.size then
      f := f + (← expect "chain: depth 3" (s.depth 4 h == 3))
    else f := f + (← expect "chain: index 4" false)
  | .error v => f := f + (← expect s!"chain valid ({repr v.rule})" false)
  -- numbers with gaps; 42 with no reference; extension referring to anything
  f := f + (← expect "gaps, 42 alone, extension"
    (chk (page1 [sg 7 0 0, sg 20 42 1, sg 21 62 1 [0, 7, 20]] 30) == none))
  -- symbol dictionary: 4 tables + dictionaries; text: 8 tables
  f := f + (← expect "dict with 4 tables"
    (chk (page1 [sg 1 53 0, sg 2 53 0, sg 3 53 0, sg 4 53 0, sg 5 0 0,
                 sg 6 0 0 [1, 2, 3, 4, 5]] 7) == none))
  f := f + (← expect "text with 8 tables"
    (chk (page1 ((List.range 8).map (fun k => sg (k + 1) 53 0) ++
                 [sg 9 6 1 [1, 2, 3, 4, 5, 6, 7, 8]]) 10) == none))
  -- halftone referring to one pattern dictionary of its page
  f := f + (← expect "halftone" (chk (page1 [sg 1 16 1, sg 2 22 1 [1]] 3) == none))
  -- embedded: globals (page 0) then main; numbers need not increase; no end of page needed
  f := f + (← expect "embedded with globals"
    (chk (embOf [sg 5 0 0 (src := .globals), sg 1 48 1, sg 6 6 1 [5]]) == none))
  -- embedded with an end of page (a PDF "should not", tolerated)
  f := f + (← expect "embedded with end of page"
    (chk (embOf [sg 1 48 1, sg 2 38 1, sg 3 49 1]) == none))
  -- end of file with a page association: tolerated by default, resolves to global
  let eofp := fileOf [pinfo 0 1, sg 1 49 1, sg 2 51 1]
  f := f + (← expect "eof page tolerated" (chk eofp == none))
  f := f + (← expect "eof page strict" (chk eofp { eofPage := false } == some .eofPage))
  match validateV Limits.default eofp with
  | .ok s => f := f + (← expect "eof assoc global"
      ((s.nodes[2]?.map (·.assoc)) == some PageAssoc.global))
  | .error _ => f := f + (← expect "eof page tolerated (2)" false)
  -- two pages, each with its own segments; page count declared
  f := f + (← expect "two pages"
    (chk (fileOf [sg 0 0 0, pinfo 1 1, sg 2 6 1 [0], sg 3 49 1, pinfo 4 2, sg 5 6 2 [0],
                  sg 6 49 2, sg 7 51 0] (some 2)) == none))
  -- a symbol dictionary of a page may precede the page information
  f := f + (← expect "page dict before page info"
    (chk (fileOf [sg 0 0 1, pinfo 1 1, sg 2 6 1 [0], sg 3 49 1]) == none))
  return f

/-- One violating stream per rule. -/
def runRules : IO Nat := do
  let mut f := 0
  let cases : List (String × Option Rule × Option Rule) := [
    ("reserved type", chk (page1 [sg 1 1 1] 2), some .reservedType),
    ("after end of file", chk (embOf [sg 1 51 0 (src := .globals), sg 2 48 1]),
      some .afterEndOfFile),
    ("duplicate number", chk (embOf [sg 1 0 0 (src := .globals), sg 1 48 1]),
      some .duplicateNumber),
    ("out of order", chk (fileOf [pinfo 2 1, sg 1 49 1]), some .outOfOrder),
    ("out of order allowed embedded", chk (embOf [pinfo 2 1, sg 1 38 1]), none),
    ("ref to itself", chk (page1 [sg 1 0 0 [1]] 2), some .refNotSmaller),
    ("ref to larger", chk (page1 [sg 1 0 0 [5]] 6), some .refNotSmaller),
    ("ref missing", chk (page1 [sg 2 0 0 [1]] 3), some .refMissing),
    ("ref to later segment (embedded)", chk (embOf [pinfo 9 1, sg 5 6 1 [3], sg 3 0 0]),
      some .refMissing),
    ("halftone → dict", chk (page1 [sg 1 0 0, sg 2 22 1 [1]] 3), some .refType),
    ("generic → anything", chk (page1 [sg 1 0 0, sg 2 38 1 [1]] 3), some .refType),
    ("pattern dict → dict", chk (page1 [sg 1 0 0, sg 2 16 0 [1]] 3), some .refType),
    ("dict → pattern dict", chk (page1 [sg 1 16 0, sg 2 0 0 [1]] 3), some .refType),
    ("refine → immediate", chk (page1 [sg 1 38 1, sg 2 42 1 [1]] 3), some .refType),
    ("page info → dict", chk (fileOf [sg 0 0 0, sg 1 48 1 [0], sg 2 49 1]), some .refType),
    ("tables → tables", chk (page1 [sg 1 53 0, sg 2 53 0 [1]] 3), some .refType),
    ("text → colour palette", chk (page1 [sg 1 54 0, sg 2 6 1 [1]] 3), some .refColour),
    ("halftone with two", chk (page1 [sg 1 16 1, sg 2 16 1, sg 3 22 1 [1, 2]] 4),
      some .refCount),
    ("halftone with none", chk (page1 [sg 1 22 1] 2), some .refCount),
    ("dict with 5 tables", chk (page1 [sg 1 53 0, sg 2 53 0, sg 3 53 0, sg 4 53 0,
      sg 5 53 0, sg 6 0 0 [1, 2, 3, 4, 5]] 7), some .refCount),
    ("text with 9 tables", chk (page1 ((List.range 9).map (fun k => sg (k + 1) 53 0) ++
      [sg 10 6 1 [1, 2, 3, 4, 5, 6, 7, 8, 9]]) 11), some .refCount),
    ("40 with none", chk (page1 [sg 1 40 1] 2), some .refCount),
    ("42 with two", chk (page1 [sg 1 36 1, sg 2 36 1, sg 3 42 1 [1, 2]] 4), some .refCount),
    ("intermediate reused", chk (page1 [sg 1 36 1, sg 2 42 1 [1], sg 3 43 1 [1]] 4),
      some .intermediateReused),
    ("intermediate + extension", chk (page1 [sg 1 36 1, sg 2 62 1 [1], sg 3 42 1 [1]] 4),
      none),
    ("dead (self)", chk (page1 [sg 1 0 0 (keep := false), sg 2 6 1 [1]] 3),
      some .deadReference),
    ("dead (self) tolerated", chk (page1 [sg 1 0 0 (keep := false), sg 2 6 1 [1]] 3)
      { deadRefs := true }, none),
    ("dead (last ref)", chk (page1 [sg 1 0 0, sg 2 6 1 [1] (refKeep := [false]),
      sg 3 6 1 [1]] 4), some .deadReference),
    ("retained ref", chk (page1 [sg 1 0 0, sg 2 6 1 [1], sg 3 6 1 [1]] 4), none),
    ("region of page 0", chk (page1 [sg 1 38 0] 2), some .pageMissing),
    ("page info of page 0", chk (fileOf [sg 0 48 0]), some .pageMissing),
    ("end of stripe of page 0", chk (page1 [sg 1 50 0] 2), some .pageMissing),
    ("globals of a page", chk (embOf [sg 1 0 1 (src := .globals), pinfo 2 1]),
      some .globalsPage),
    ("page 0 → page 1", chk (page1 [sg 1 0 1, sg 2 0 0 [1]] 3), some .refPage),
    ("page 2 → page 1", chk (fileOf [pinfo 0 1, sg 1 0 1, sg 2 49 1, pinfo 3 2,
      sg 4 6 2 [1], sg 5 49 2]), some .refPage),
    ("region before page info", chk (fileOf [sg 0 38 1, pinfo 1 1, sg 2 49 1]),
      some .noPageInfo),
    ("end of page without page info", chk (fileOf [sg 0 49 1]), some .noPageInfo),
    ("region of another page", chk (page1 [sg 1 38 2] 2), some .noPageInfo),
    ("two page infos", chk (page1 [pinfo 1 1] 2), some .duplicatePageInfo),
    ("after end of page", chk (fileOf [pinfo 0 1, sg 1 49 1, sg 2 38 1]),
      some .afterEndOfPage),
    ("dict after end of page", chk (fileOf [pinfo 0 1, sg 1 49 1, sg 2 0 1]),
      some .afterEndOfPage),
    ("missing end of page", chk (fileOf [pinfo 0 1, sg 1 38 1, sg 2 51 0]),
      some .missingEndOfPage),
    ("missing end of page (embedded ok)", chk (embOf [pinfo 0 1, sg 1 38 1]), none),
    ("page count", chk (fileOf [pinfo 0 1, sg 1 49 1] (some 2)), some .pageCount),
    ("page count ok", chk (fileOf [pinfo 0 1, sg 1 49 1] (some 1)), none),
    ("trailing bytes", chk (fileOf [pinfo 0 1, sg 1 49 1, sg 2 51 0] (trailing := 3)),
      some .trailingBytes),
    ("page limit", ruleOf (validateV { maxPages := 1 }
      (fileOf [pinfo 0 1, sg 1 49 1, pinfo 2 2, sg 3 49 2])), some .pageLimit) ]
  for (name, got, want) in cases do
    f := f + (← expect s!"{name}: got {repr got}" (got == want))
  -- the Error of a violation: stage, kind, offset, numbers
  let bad := page1 [sg 7 0 0 (off := 40), sg 8 22 1 [7] (off := 55)] 9
  match validate Limits.default bad with
  | .error e =>
    f := f + (← expect "error data"
      (e.kind == .malformed && e.stage == .segmentGraph && e.offset == 55 && e.a == 8 &&
        e.b == 7))
  | .ok _ => f := f + (← expect "error data (rejected)" false)
  match validate { maxPages := 1 } (fileOf [pinfo 0 1, sg 1 49 1, pinfo 2 2, sg 3 49 2]) with
  | .error e =>
    f := f + (← expect "page limit error"
      (e.kind == .limitExceeded .pages && e.stage == .segmentGraph && e.a == 2 && e.b == 1))
  | .ok _ => f := f + (← expect "page limit error (rejected)" false)
  match validate Limits.default (page1 [sg 1 54 0, sg 2 6 1 [1]] 3) with
  | .error e => f := f + (← expect "colour unsupported" (e.kind == .unsupported))
  | .ok _ => f := f + (← expect "colour unsupported (rejected)" false)
  return f

/-- Groups of the corpus whose `.jb2`/`.jbig2` files must all validate. -/
def corpusGroups : List String := ["jbig2dec", "artifex-tests", "serenity"]

/-- Known deviations of those groups (file-name suffix, rule): validated with
`deadRefs := true` instead (module doc). -/
def knownDeviations : List (String × Rule) :=
  ["200-10-0", "200-10-45", "200-2-0", "200-20-0", "200-20-45", "200-3-0", "200-3-45",
   "200-4-0", "200-4-45", "200-5-0", "200-5-45", "200-6-0", "200-6-45", "200-8-0",
   "200-8-45"].map fun n => (n ++ "-stripe.jb2", .deadReference)

/-- hayro-jbig2 `lenient_*` streams that parse and break a structure rule. -/
def hayroLenient : List (String × Rule) :=
  [("lenient_end_of_page_of_previous_page", .pageMissing),
   ("lenient_intermediate_page_refinement", .refCount),
   ("lenient_missing_reference", .refMissing),
   ("lenient_page_count_mismatch", .pageCount),
   ("lenient_page_without_end_of_page", .missingEndOfPage),
   ("lenient_refinement_of_immediate_region", .refType),
   ("lenient_reserved_segment_type", .reservedType)]

/-- Validates the corpus groups (skips when `corpus/files` is absent). -/
def runCorpus : IO Nat := do
  let root : System.FilePath := "corpus/files"
  if !(← root.pathExists) then
    IO.println "  structure: corpus/files absent, corpus part skipped"
    return 0
  let mut f := 0
  let mut total := 0
  let mut okCount := 0
  let mut eofStrict := 0
  for g in corpusGroups do
    let dir := root / g
    if !(← dir.pathExists) then continue
    for p in ← dir.walkDir do
      if p.extension != some "jb2" && p.extension != some "jbig2" then continue
      total := total + 1
      let d ← IO.FS.readBinFile p
      match parseFile Limits.default d with
      | .error _ => f := f + (← expect s!"{p} parses" false)
      | .ok pf =>
        if chk pf { eofPage := false } == some .eofPage then eofStrict := eofStrict + 1
        match knownDeviations.find? (fun (n, _) => p.toString.endsWith n) with
        | some (_, r) =>
          f := f + (← expect s!"{p}: known deviation {repr r}"
            (chk pf == some r && chk pf { deadRefs := true } == none))
        | none =>
          match validateV Limits.default pf with
          | .ok _ => okCount := okCount + 1
          | .error v => f := f + (← expect s!"{p} validates ({repr v.rule}, a {v.a}, b {v.b})" false)
  IO.println s!"  structure: corpus {okCount}/{total} files validate strictly, {knownDeviations.length} known deviations, {eofStrict} rely on the end-of-file tolerance"
  let hayro := root / "hayro-jbig2" / "hayro-jbig2" / "tests" / "streams"
  if ← hayro.pathExists then
    let mut hOk := 0
    let mut hTotal := 0
    for p in ← hayro.walkDir do
      if p.extension != some "jbig2" then continue
      let stem := p.fileStem.getD ""
      let d ← IO.FS.readBinFile p
      match parseFile Limits.default d with
      | .error _ => pure ()   -- parse failures are 1.3's business
      | .ok pf =>
        match hayroLenient.find? (·.1 == stem) with
        | some (_, r) => f := f + (← expect s!"hayro {stem} rejected by {repr r}" (chk pf == some r))
        | none =>
          if stem.startsWith "lenient_" then continue
          hTotal := hTotal + 1
          match chk pf with
          | none => hOk := hOk + 1
          | some r => f := f + (← expect s!"hayro {stem} validates ({repr r})" false)
    IO.println s!"  structure: hayro {hOk}/{hTotal} non-lenient streams validate"
  return f

/-- Runs every check of the suite; returns the number of failures. -/
def run : IO Nat := do
  let mut f := 0
  f := f + (← repeatedTargets)
  f := f + (← repeatedWire)
  f := f + (← runValid)
  f := f + (← runRules)
  f := f + (← runCorpus)
  return f

end JBIG2.Tests.Structure
