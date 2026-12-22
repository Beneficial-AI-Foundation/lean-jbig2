import JBIG2.Recovery
import JBIG2.Lenient
import JBIG2.Parallel
import JBIG2.EmbeddedOrder
import JBIG2.Error
import JBIG2.Limits
import JBIG2.Bytes
import JBIG2.Segment
import JBIG2.Region
import JBIG2.PageInfo
import JBIG2.File
import JBIG2.SegmentData
import JBIG2.Structure
import JBIG2.MQ
import JBIG2.IntDecode
import JBIG2.Bitmap
import JBIG2.Combine
import JBIG2.Generic
import JBIG2.GenericSegment
import JBIG2.Huffman
import JBIG2.Mmr
import JBIG2.Page
import JBIG2.Decode
import JBIG2.Image
import JBIG2.Text
import JBIG2.SymbolDict
import JBIG2.PatternDict
import JBIG2.Halftone
import JBIG2.Refine
import JBIG2.RefineSegment
import JBIG2.SymbolSegment
import JBIG2.TextSegment
import JBIG2.HalftoneSegment

/-!
# JBIG2 — the decoder (umbrella module)

Shared registry: imports every module under `JBIG2/`. Only the orchestrator edits this file;
subagents report the import lines to add. See Plan.md §3 and §12.
-/
