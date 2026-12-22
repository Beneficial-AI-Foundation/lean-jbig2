import Tests.Recovery
import Tests.Lenient
import Tests.Adversarial
import Tests.Encode
import JBIG2
import JBIG2Spec
import JBIG2Encode
import Tests.Basic
import Tests.Bytes
import Tests.Segment
import Tests.Region
import Tests.File
import Tests.SegmentData
import Tests.Structure
import Tests.SegmentDump
import Tests.Bitmap
import Tests.Combine
import Tests.Generic
import Tests.Huffman
import Tests.Mmr
import Tests.Refine
import Tests.Page
import Tests.Decode
import Tests.Generated
import Tests.Text
import Tests.SymbolDict
import Tests.Halftone
import Tests.GeneratedText
import Tests.MQ
import Tests.IntCode
import Tests.Api
import Tests.AnnexH
import Tests.AnnexK
import Tests.EmbeddedOrder
import Tests.GeneratedHalftone
import Tests.Pdf
import Tests.Padding
import Tests.GraphPolicy
import Tests.Selectors
import Tests.DictionaryLimits
import Tests.FieldPolicy
import Tests.Control
import Tests.Parallel

/-!
# Test runner

Shared registry: test suites are registered in `suites` (the orchestrator adds lines and the
matching imports). Each suite returns its number of failures; the runner exits nonzero when
any suite fails. Run from the repository root: `lake exe tests`.
-/

namespace JBIG2.Tests

/-- A named test suite returning the number of failures. -/
structure Suite where
  /-- Name printed in the report. -/
  name : String
  /-- Runs the suite; the result is the number of failed checks. -/
  run : IO Nat

/-- Registered test suites. -/
def suites : List Suite :=
  [ { name := "smoke", run := return 0 },
    { name := "basic", run := JBIG2.Tests.Basic.run },
    { name := "bytes", run := JBIG2.Tests.Bytes.run },
    { name := "segment", run := JBIG2.Tests.Segment.run },
    { name := "region", run := JBIG2.Tests.Region.run },
    { name := "file", run := JBIG2.Tests.File.run },
    { name := "segmentdata", run := JBIG2.Tests.SegmentData.run },
    { name := "structure", run := JBIG2.Tests.Structure.run },
    { name := "segmentdump", run := JBIG2.Tests.SegmentDump.run },
    { name := "mq", run := JBIG2.Tests.MQ.run },
    { name := "intcode", run := JBIG2.Tests.IntCode.run },
    { name := "bitmap", run := JBIG2.Tests.Bitmap.run },
    { name := "combine", run := JBIG2.Tests.Combine.run },
    { name := "generic", run := JBIG2.Tests.Generic.run },
    { name := "huffman", run := JBIG2.Tests.Huffman.run },
    { name := "mmr", run := JBIG2.Tests.Mmr.run },
    { name := "refine", run := JBIG2.Tests.Refine.run },
    { name := "page", run := JBIG2.Tests.Page.run },
    { name := "decode", run := JBIG2.Tests.Decode.run },
    { name := "generated", run := JBIG2.Tests.Generated.run },
    { name := "text", run := JBIG2.Tests.Text.run },
    { name := "symboldict", run := JBIG2.Tests.SymbolDict.run },
    { name := "halftone", run := JBIG2.Tests.Halftone.run },
    { name := "generated-text", run := JBIG2.Tests.GeneratedText.run },
    { name := "api", run := JBIG2.Tests.Api.run },
    { name := "annexh", run := JBIG2.Tests.AnnexH.run },
    { name := "annexk", run := JBIG2.Tests.AnnexK.run },
    { name := "embedded-order", run := JBIG2.Tests.EmbeddedOrder.run },
    { name := "generated-halftone", run := JBIG2.Tests.GeneratedHalftone.run },
    { name := "pdf", run := JBIG2.Tests.Pdf.run },
    { name := "encode", run := JBIG2.Tests.Encode.run },
    { name := "padding", run := JBIG2.Tests.Padding.run },
    { name := "graphpolicy", run := JBIG2.Tests.GraphPolicy.run },
    { name := "selectors", run := JBIG2.Tests.Selectors.run },
    { name := "dictionary-limits", run := JBIG2.Tests.DictionaryLimits.run },
    { name := "field-policy", run := JBIG2.Tests.FieldPolicy.run },
    { name := "parallel", run := JBIG2.Tests.Parallel.run },
    { name := "lenient", run := JBIG2.Tests.Lenient.run },
    { name := "adversarial", run := JBIG2.Tests.Adversarial.run },
    { name := "recovery", run := JBIG2.Tests.Recovery.run },
    { name := "control", run := JBIG2.Tests.Control.run } ]

end JBIG2.Tests

/-- Runs every registered suite and reports one line per suite. -/
def main : IO UInt32 := do
  let mut failures := 0
  for s in JBIG2.Tests.suites do
    let f ← s.run
    IO.println s!"[{if f == 0 then "PASS" else "FAIL"}] {s.name} ({f} failures)"
    failures := failures + f
  return if failures == 0 then 0 else 1
