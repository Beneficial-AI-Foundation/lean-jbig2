import JBIG2Spec.Decode
import JBIG2Encode.Encode

/-!
# Symbol dictionary work thresholds (Plan §§4–5, T.88 6.5.5, 6.5.9–10, 7.4.2)

Exercise the segment decoders on one new symbol and no inputs. The export
total is always positive, including when the header requests zero exports.
Test both sides of the 1024 extra allowances independently of the functions
that define the budgets. See docs/audit/symbol.md for the small B.4 examples.
-/

namespace JBIG2.Tests.DictionaryLimits

private abbrev Bytes := List UInt8

-- Encode the decisions explicitly so empty classes and redundant toggles
-- survive. Each empty class has DH = 0 and goes directly to DW = OOB.
private def arithmetic (empty zeros : Nat) (run : Int) (exports : Nat) : Bytes :=
  let hd := { Encode.dictionaryHeader with numExSyms := exports }
  let p := Spec.SymbolDict.Params.ofHeader hd []
  let items : List Encode.SymbolDict.Item :=
    (List.replicate empty [.int .iadh (some 0), .int .iadw none]).flatten ++
    [.int .iadh (some 1), .int .iadw (some 1), .gen 1 1 (.new 1 1 true), .int .iadw none] ++
    List.replicate zeros (.int .iaex (some 0)) ++ [.int .iaex (some run)]
  Encode.serSymbolDictHeader hd ++ Encode.MQ.encodeFresh (Encode.SymbolDict.contextsSize p)
    (items.flatMap (Encode.SymbolDict.itemPairs p))

-- B.5 DH = 0 (1111110 + FF), B.2 OOB (111111), B.1 BMSIZE = 0
-- (00000), then six alignment zeros and no raw bytes. For the last class
-- DH = 1, DW = 1, OOB, BMSIZE = 0, alignment and one raw black pixel.
private def huffman (empty zeros run exports : Nat) : Bytes :=
  let bits := List.replicate (5 * zeros) false ++
    [false, false, false, run == 2, run == 1]
  be16 5 ++ be32 exports ++ be32 1 ++
    (List.replicate empty [0xfd, 0xff, 0xf8, 0]).flatten ++
    [0x5f, 0x80, 0x80] ++ Encode.Mmr.packBits bits

private inductive Outcome where
  | symbols (xs : List Spec.Bitmap)
  | failure (e : Error)
  deriving DecidableEq, Repr

private def observe : Except Error Spec.SymbolDictionary → Outcome
  | .ok d => .symbols d.symbols
  | .error e => .failure e

private def check (name : String) (bytes : Bytes) (want : Outcome) : IO Nat := do
  let r := Reader.ofByteArray (pack bytes)
  let fast := (decodeSymbolSegment Limits.default r []).map SymbolDictionary.toSpec
  let spec := Spec.decodeSymbolSegment Limits.default r []
  let mut failures := 0
  for (api, got) in [("fast", observe fast), ("spec", observe spec)] do
    unless got == want do
      IO.eprintln s!"  FAIL dictionary limits {name} {api} expected {repr want}, got {repr got}"
      failures := failures + 1
  return failures

private def limit (offset bound : Nat) : Outcome :=
  .failure (.limitExceeded .work .symbolDict offset (bound + 1) bound)

private def badRun (offset : Nat) : Outcome :=
  .failure (.malformed .symbolDict offset 0 9)

private def black (height : Nat) : Outcome := .symbols [.new 1 height true]

private def modeChecks (huff : Bool) : IO Nat := do
  let mode := if huff then "Huffman" else "arithmetic"
  let test := fun (name : String) (empty zeros run exports : Nat) (want : Outcome) =>
    let bytes := if huff then huffman empty zeros run exports
      else arithmetic empty zeros run exports
    check s!"{mode} {name}" bytes want
  let mut failures := 0
  failures := failures + (← test "five zeros" 0 5 1 1 (black 1))
  failures := failures + (← test "two empty classes" 2 1 1 1 (black 1))
  failures := failures + (← test "last allowed empty class" 1025 1 1 1 (black 1))
  failures := failures + (← test "first refused empty class" 1026 1 1 1
    (limit (if huff then 4114 else 23) 1025))
  -- For total 1 the last allowed run is 1028. An even number of
  -- initial toggles leaves the symbol unexported, an odd number exports it.
  failures := failures + (← test "penultimate run" 0 1026 1 0 (.symbols []))
  failures := failures + (← test "last allowed run" 0 1027 1 1 (black 1))
  let last := if huff then 655 else 19
  failures := failures + (← test "first refused run" 0 1028 1 0 (limit last 1028))
  failures := failures + (← test "first refused zero" 0 1029 1 1 (limit last 1028))
  failures := failures + (← test "overshoot on last allowed run" 0 1027 2 1 (badRun last))
  failures := failures + (← test "export count mismatch" 0 4 1 1
    (.failure (.malformed .symbolDict (if huff then 16 else 15) 0 10)))
  return failures

/-- Check the audit payloads, both segment coding modes and signed arithmetic runs. -/
def run : IO Nat := do
  let hd := be16 1 ++ be32 1 ++ be32 1
  let mut failures ← check "B.4 five zeros"
    (hd ++ [0x5f, 0x80, 0x80, 0, 0, 0, 4]) (black 1)
  failures := failures + (← check "B.4 two empty classes"
    (hd ++ [0x7e, 0, 0x7e, 0, 0x5f, 0x80, 0x80, 0x80, 0x80, 0, 0x40]) (black 3))
  failures := failures + (← modeChecks true)
  failures := failures + (← modeChecks false)
  -- B.1 has no negative values. IAEX does.
  failures := failures + (← check "negative after five zeros" (arithmetic 0 5 (-1) 1) (badRun 16))
  failures := failures + (← check "negative on last allowed run"
    (arithmetic 0 1027 (-1) 1) (badRun 20))
  return failures

end JBIG2.Tests.DictionaryLimits
