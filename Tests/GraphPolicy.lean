import JBIG2Spec.Decode
import JBIG2Encode.Encode

/-!
# Graph policy replays (Plan §§4–5, T.88 7.1–7.4, 8.2 and Annex D)

Standalone counterparts of the findings in docs/audit/{syntax,file,profile}.md.
Check both public decoders against individual pixels and exact diagnostics.
For graph failures also check the named rule, since different violations
may produce identical public errors. Tests marked tolerance characterize
recovery on malformed inputs under 6.1.
-/

namespace JBIG2.Tests.GraphPolicy

private abbrev Bytes := List UInt8

-- Include the complete count, retain and reference fields in the fixture.
private def seg (n : Nat) (kind : UInt8) (fields : Bytes) (page : UInt8)
    (data : Bytes) : Bytes :=
  be32 n ++ [kind] ++ fields ++ [page] ++ be32 data.length ++ data

private def file (body : Bytes) (pages : Nat := 1) (org : UInt8 := 1) : Bytes :=
  fileId ++ [org] ++ be32 pages ++ body

private def base := be32 1 ++ be32 1 ++ be32 0 ++ be32 0
private def data := base ++ [0x40, 0, 0]
private def info (n : Nat) (p : UInt8 := 1) := seg n 48 [0] p data
private def eop (n : Nat) (p : UInt8 := 1) := seg n 49 [0] p []
private def eof (n : Nat) (p : UInt8 := 0) := seg n 51 [0] p []
private def comment := be32 0x20000000 ++ [65, 0, 66, 0, 0]
private def dictionary := Encode.dictionaryData (.new 1 1 true)
private def textData := Encode.textData ⟨1, 1, 0, 0, .or⟩ (.new 1 1 true)

private inductive Result where
  | pages (pixels : List (Nat × Bool))
  | failure (e : Error)
  | badSize
  deriving DecidableEq, Repr

private def observe : Except Error (Array Spec.Page) → Result
  | .error e => .failure e
  | .ok ps =>
    match ps.toList.mapM (fun p =>
      match p.bitmap.width, p.bitmap.height, p.bitmap.rows with
      | 1, 1, [[b]] => some (p.number, b)
      | _, _, _ => none) with
    | some pixels => .pages pixels
    | none => .badSize

private def white := Result.pages [(1, false)]
private def black := Result.pages [(1, true)]

private abbrev Case := String × Bytes × Result × Option Rule

private def sample (name : String) (body : Bytes) (expected := white) : Case :=
  (name, file body, expected, none)

private def reject (name : String) (body : Bytes) (rule : Rule) (off a b : Nat) : Case :=
  (name, file body, .failure (.malformed .segmentGraph off a b), some rule)

private def retention (lenient : Bool) : List Case :=
  let deferred := seg 0 0x80 [1] 0 dictionary
  let keep := seg 1 62 [0x22, 0] 0 comment
  let clear := seg 2 62 [0x20, 0] 0 comment
  let chain := deferred ++ keep ++ clear
  let text := seg 4 7 [0x20, 0] 1 textData
  let use := fun before => before ++ info 3 ++ text ++ eop 5
  let dead := fun name before =>
    if lenient then sample name (use before) black
    else reject name (use before) .deadReference (13 + before.length + 30) 4 0
  -- 8.2 step 6 recommends consuming all intermediates. Compare an abandoned
  -- black pixel with immediate placement of the same MMR VL(1), V(0) codes.
  let auxInfo := seg 0 48 [0] 1 (base ++ [0x60, 0, 0])
  let dark := base ++ [0, 1, 0x50]
  let aux := seg 1 36 [1] 1 dark
  [ sample "two attached extensions" (chain ++ info 3 ++ eop 4),
    sample "ordinary dictionary consumer" (use (seg 0 0 [1] 0 dictionary)) black,
    sample "unused retained dictionary" (seg 0 0 [1] 0 dictionary ++ info 1 ++ eop 2),
    sample "immediate black pixel" (info 0 ++ seg 1 38 [0] 1 dark ++ eop 2) black,
    sample "abandoned intermediate" (auxInfo ++ aux ++ eop 2),
    sample "extension alone consumes intermediate"
      (auxInfo ++ aux ++ seg 2 62 [0x20, 1] 1 comment ++ eop 3),
    sample "tolerance deferred without self retention"
      (seg 0 0x80 [0] 0 dictionary ++ info 1 ++ eop 2),
    sample "tolerance deferred without final clear" (deferred ++ keep ++ info 2 ++ eop 3),
    sample "tolerance deferred ordinary consumer" (use deferred) black,
    sample "tolerance interrupted attachment"
      (deferred ++ info 1 ++ clear ++ eop 3),
    dead "use after attached clear" chain,
    dead "use after self release" (seg 0 0 [0] 0 dictionary),
    dead "use after ordinary extension clear" (seg 0 0 [1] 0 dictionary ++ clear),
    reject "missing target even in lenient mode" (use []) .refMissing 43 4 0 ]

private def association : List Case :=
  let localDict := seg 1 0 [1] 1 dictionary
  let first := info 0 ++ localDict
  let text := fun p => seg 3 7 [0x20, 1] p textData
  let early := seg 0 0 [1] 1 dictionary
  let orphan := seg 0 62 [0] 2 comment
  [ sample "same page" (first ++ text 1 ++ eop 4) black,
    sample "tolerance local dictionary before info"
      (early ++ info 1 ++ seg 2 7 [0x20, 0] 1 textData ++ eop 3) black,
    sample "tolerance absent extension page" (orphan ++ info 1 ++ eop 2),
    sample "tolerance first page two" (info 0 2 ++ eop 1 2) (.pages [(2, false)]),
    reject "global info" (info 0 0) .pageMissing 13 0 0,
    reject "global to local" (first ++ seg 2 62 [0x20, 1] 0 comment ++ eop 3)
      .refPage (13 + first.length) 2 1,
    reject "cross page" (first ++ info 2 2 ++ text 2 ++ eop 4 ++ eop 5 2)
      .refPage (13 + first.length + 30) 3 1,
    reject "extension on ended page"
      (info 0 ++ eop 1 ++ seg 2 62 [0] 1 comment) .afterEndOfPage 54 2 1,
    reject "missing page end" (info 0 ++ eof 1) .missingEndOfPage 13 0 1 ]

private def profiles : List Case :=
  let ids := fun (xs : List Nat) => be32 xs.length ++ xs.flatMap be32
  let globalIds := seg 0 52 [1] 0 (ids [1])
  let localIds := fun n xs => seg n 52 [0] 1 (ids xs)
  [ sample "profile superset" (globalIds ++ info 1 ++ localIds 2 [1, 0x01000000] ++ eop 3),
    sample "tolerance profile before info" (globalIds ++ localIds 1 [1] ++ info 2 ++ eop 3),
    sample "tolerance duplicate page profiles"
      (globalIds ++ info 1 ++ localIds 2 [1] ++ localIds 3 [1] ++ eop 4),
    sample "tolerance missing global ID" (globalIds ++ info 1 ++ localIds 2 [2] ++ eop 3),
    reject "profile cannot reference global profile"
      (globalIds ++ info 1 ++ seg 2 52 [0x20, 0] 1 (ids [1]) ++ eop 3) .refType 62 2 0,
    sample "profile count exceeds bounded slice"
      (seg 0 52 [0] 0 (be32 0xffffffff) ++ info 1 ++ eop 2)
      (.failure (.truncated .segment 28 (4 * 0xffffffff) 0)),
    sample "profile extra byte" (seg 0 52 [0] 0 (ids [1] ++ [0]) ++ info 1 ++ eop 2)
      (.failure (.malformed .segment 32 5 4)) ]

private def lengths : List Case :=
  let page := info 0 ++ eop 1
  let one := seg 0 0 [1] 0 dictionary ++ info 1
  let long := be32 0xe0000001
  let refs := (List.range 9).flatMap fun n => seg n 62 [1] 0 comment
  let many := fun pad => refs ++ seg 9 62 (be32 0xe0000009 ++ [2, pad] ++
    (List.range 9).map Nat.toUInt8) 0 comment ++ info 10 ++ eop 11
  -- The MMR V(0) code uses only the high bit. XNOR makes the pixel black.
  let mmr := fun b => info 0 ++ seg 1 38 [0] 1 (base ++ [3, 1, b]) ++ eop 2
  [ sample "final MMR bits zero" (mmr 0x80) black,
    sample "ignore nonzero final MMR bits" (mmr 0xff) black,
    sample "tolerance short spare bits" (seg 0 48 [0x1e] 1 data ++ eop 1),
    sample "tolerance long count zero" (seg 0 48 (be32 0xe0000000 ++ [0]) 1 data ++ eop 1),
    sample "tolerance long count one" (one ++ seg 2 7 (long ++ [0, 0]) 1 textData ++ eop 3) black,
    sample "nine references" (many 1),
    sample "tolerance 7.2.8 example two spare bits" (many 0xfd),
    sample "reserved count five" (be32 0 ++ [48, 0xa0]) (.failure (.malformed .segment 18 5)),
    sample "reserved count six" (be32 0 ++ [48, 0xc0]) (.failure (.malformed .segment 18 6)),
    sample "unknown length type 39" (be32 0 ++ [39, 0, 1] ++ be32 0xffffffff)
      (.failure (.malformed .segment 20 39)),
    sample "known length past end" (be32 0 ++ [48, 0, 1] ++ be32 19 ++ data.take 18)
      (.failure (.truncated .file 24 19 18)),
    sample "extra page info byte" (seg 0 48 [0] 1 (data ++ [0]) ++ eop 1)
      (.failure (.malformed .page 43 1)),
    sample "nonempty EOP" (info 0 ++ seg 1 49 [0] 1 [0])
      (.failure (.malformed .page 54 1)),
    sample "nonempty EOF" (page ++ seg 2 51 [0] 0 [0])
      (.failure (.malformed .segment 65 1)) ]

private def endings : List Case :=
  let page := info 0 ++ eop 1
  let random := (info 0).take 11 ++ eop 1 ++ eof 2 ++ data
  [ sample "sequential without EOF" page,
    sample "sequential with EOF" (page ++ eof 2),
    sample "tolerance EOF page" (page ++ eof 2 1),
    reject "second EOF" (page ++ eof 2 ++ eof 3) .trailingBytes 0 11 0,
    ("random with EOF", file random 1 0, white, none),
    ("random trailing data", file (random ++ [0]) 1 0,
      .failure (.malformed .segmentGraph 0 1 0), some .trailingBytes),
    ("tolerance random physical end without EOF", file [] 0 0, .pages [], none) ]

private def violation (bytes : ByteArray) (opt : Options) : Option Rule :=
  match parseFile Limits.default bytes with
  | .error _ => none
  | .ok pf =>
    match validateV Limits.default pf opt with
    | .error v => some v.rule
    | .ok _ => none

/-- Check wire fixtures under both presets and the separate EOF association switch. -/
def run : IO Nat := do
  let mut failures := 0
  for (mode, lenient, opt) in [("strict", false, DecodeOptions.strict),
      ("lenient", true, DecodeOptions.lenient)] do
    let badEof := pack (file (info 0 ++ eop 1 ++ eof 2 1))
    unless violation badEof { opt.graph with eofPage := false } == some .eofPage do
      IO.eprintln s!"  FAIL graph policy {mode} EOF switch"
      failures := failures + 1
    for (name, body, expected, rule) in
        retention lenient ++ association ++ profiles ++ lengths ++ endings do
      let bytes := pack body
      let actual := violation bytes opt.graph
      unless actual == rule do
        IO.eprintln s!"  FAIL graph policy {mode} {name} expected {repr rule}, got {repr actual}"
        failures := failures + 1
      let fast := (decodeFile Limits.default bytes opt).map (Array.map Page.toSpec)
      let spec := Spec.decodeFile Limits.default bytes opt
      for (api, got) in [("fast", observe fast), ("spec", observe spec)] do
        unless got == expected do
          IO.eprintln s!"  FAIL graph policy {mode} {api} {name} expected {repr expected}, got {repr got}"
          failures := failures + 1
  return failures

end JBIG2.Tests.GraphPolicy
