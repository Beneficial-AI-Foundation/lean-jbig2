import JBIG2Spec.Diagnostic.Height
import JBIG2Spec.Diagnostic.TextArith
import JBIG2Spec.Diagnostic.TextHuff
import JBIG2Spec.Diagnostic.Rel
import JBIG2Spec.Diagnostic.Text
import JBIG2Spec.Diagnostic.Dict
import JBIG2Spec.Decode.Control
import JBIG2Spec.Decode.Sort
import JBIG2Spec.Decode.Emit
import JBIG2Spec.Decode.Contexts
import JBIG2Spec.Decode.SymbolCodes
import JBIG2Spec.Decode.Tables
import JBIG2Spec.Decode.OrderedMap
import JBIG2Spec.Decode.State
import JBIG2Spec.SymbolDictEquiv.Region
import JBIG2Spec.Decode.Stored
import JBIG2Spec.SymbolDictEquiv.Tables
import JBIG2Spec.SymbolDictEquiv.Huffman
import JBIG2Spec.SymbolDictEquiv.Arithmetic
import JBIG2Spec.SymbolDictEquiv.Loop
import JBIG2Spec.SymbolDictEquiv.Collective
import JBIG2Spec.Decode.Halftone
import JBIG2Spec.SymbolDictEquiv.Symbol
import JBIG2Spec.SymbolDictEquiv.Columns
import JBIG2Spec.Decode.Page
import JBIG2Spec.Decode.Regions
import JBIG2Spec.TextEquiv.HuffRefine
import JBIG2Spec.Equiv
import JBIG2Spec.TextEquiv.Refinement
import JBIG2Spec.TextEquiv.Arithmetic
import JBIG2Spec.TextEquiv.Huffman
import JBIG2Spec.Bitmap
import JBIG2Spec.CombineEquiv
import JBIG2Spec.Generic
import JBIG2Spec.PatternDict
import JBIG2Spec.GrayScale
import JBIG2Spec.Halftone
import JBIG2Spec.Halftone.Checks
import JBIG2Spec.HalftoneRoundTrip
import JBIG2Spec.HalftoneEquiv
import JBIG2Spec.GenericEquiv
import JBIG2Spec.GenericRoundTrip
import JBIG2Spec.Huffman
import JBIG2Spec.HuffmanTables
import JBIG2Spec.HuffmanEquiv
import JBIG2Spec.HuffmanRoundTrip
import JBIG2Spec.MmrTables
import JBIG2Spec.Mmr
import JBIG2Spec.MmrEquiv
import JBIG2Spec.MQ
import JBIG2Spec.MQTable
import JBIG2Spec.MQEquiv
import JBIG2Spec.MQRoundTrip
import JBIG2Spec.Refine
import JBIG2Spec.RefineRoundTrip
import JBIG2Spec.RefineEquiv
import JBIG2Spec.IntCode
import JBIG2Spec.IntCodeRoundTrip
import JBIG2Spec.IntCodeEquiv
import JBIG2Spec.SegmentRoundTrip
import JBIG2Spec.SegmentDataRoundTrip
import JBIG2Spec.Text
import JBIG2Spec.Text.Checks
import JBIG2Spec.TextEquiv
import JBIG2Spec.TextRoundTrip
import JBIG2Spec.SymbolDict
import JBIG2Spec.SymbolDict.Checks
import JBIG2Spec.SymbolDictEquiv
import JBIG2Spec.SymbolDictRoundTrip

/-!
# JBIG2Spec — executable specifications and theorems (umbrella module)

Shared registry: imports every module under `JBIG2Spec/`. Only the orchestrator edits this
file; subagents report the import lines to add. See Plan.md §4, §5.1 and §12.
-/
