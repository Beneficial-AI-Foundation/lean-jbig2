import JBIG2.Decode

/-!
# Conditional C11 for the control procedure (Plan.md §4, §5.1, T.88 7.1, clause 8, Annex D)

The production entry points are definitionally the pipelines instantiated with the fast
stages. To substitute another implementation, prove equality of the organisation's parser
and each shared stage at its interface (use `funext` for pointwise proofs). This includes
errors and every option, including lenient modes. The hypotheses here still have to be
discharged for concrete specification stages.
-/

namespace JBIG2

/-- The file pipeline specialises to the public decoder by reduction. -/
theorem decodeFile_fast : @decodeFile = @decodeFileWith parseFile Control.fast := rfl

/-- The embedded pipeline specialises to the public decoder by reduction. -/
theorem decodeEmbedded_fast : @decodeEmbedded = @decodeEmbeddedWith parseEmbedded Control.fast := rfl

/-- Individual stage obligations shared by the file and embedded proofs. -/
structure Control.Stages.Agree (a b : Control.Stages) : Prop where
  validate : a.validate = b.validate
  dataReader : a.dataReader = b.dataReader
  parsePageInfo : a.parsePageInfo = b.parsePageInfo
  parseEndOfStripe : a.parseEndOfStripe = b.parseEndOfStripe
  parseEndOfPage : a.parseEndOfPage = b.parseEndOfPage
  parseEndOfFile : a.parseEndOfFile = b.parseEndOfFile
  parseProfiles : a.parseProfiles = b.parseProfiles
  parseExtension : a.parseExtension = b.parseExtension
  parseCodeTable : a.parseCodeTable = b.parseCodeTable
  generic : a.generic = b.generic
  refinement : a.refinement = b.refinement
  symbolDict : a.symbolDict = b.symbolDict
  text : a.text = b.text
  patternDict : a.patternDict = b.patternDict
  halftone : a.halftone = b.halftone
  newPage : a.newPage = b.newPage
  placeRegion : a.placeRegion = b.placeRegion
  endOfStripe : a.endOfStripe = b.endOfStripe
  finish : a.finish = b.finish

private theorem stages_eq {a b : Control.Stages} (h : a.Agree b) : a = b := by
  cases a
  cases b
  cases h
  congr 1 <;> assumption

/-- Conditional C11 for sequential and random-access files, including every error. -/
theorem c11_file_of_stages {parse : Limits → ByteArray → Except Error ParsedFile}
    {stages : Control.Stages} (hp : parseFile = parse) (hs : Control.fast.Agree stages) :
    @decodeFile = @decodeFileWith parse stages := by
  rw [decodeFile_fast, hp, stages_eq hs]

/-- Conditional C11 for embedded streams with or without globals, including every error. -/
theorem c11_embedded_of_stages {parse : Limits → Input → Except Error ParsedFile}
    {stages : Control.Stages} (hp : parseEmbedded = parse) (hs : Control.fast.Agree stages) :
    @decodeEmbedded = @decodeEmbeddedWith parse stages := by
  rw [decodeEmbedded_fast, hp, stages_eq hs]

end JBIG2
