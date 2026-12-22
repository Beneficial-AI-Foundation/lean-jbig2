import JBIG2Spec.Decode
import JBIG2Encode.Encode
import JBIG2Encode.Huffman

/-!
# Padding and malformed MMR rows (Plan §8, T.88 6.2.6, 6.5.9, 7.1)

Section 7.1 requires writers to clear unused final bits and readers to
ignore them. The internal raw-row and EOFB padding probes separately
record the current tolerance of nonzero fill. Malformed row probes also
check the recovery and rejection rules in `docs/audit/mmr.md`.

All expectations use explicit pixels, cursor positions or complete errors.
The public probes run both implementations in both option presets.
-/

namespace JBIG2.Tests.Padding

private abbrev Bytes := List UInt8

private def seg (num : Nat) (kind refs : UInt8) (ids data : Bytes) (unknown := false) : Bytes :=
  be32 num ++ [kind,refs] ++ ids ++ [1] ++
    be32 (if unknown then 0xFFFFFFFF else data.length) ++ data

private def dims (w h : Nat) := be32 w ++ be32 h ++ be32 0 ++ be32 0

private def page (w h : Nat) := seg 0 48 0 [] (dims w h ++ [0x40,0,0])

-- The coded data starts at byte 30 + 11 + 18 = 59. Unknown lengths
-- require EOFB before the separate two-byte delimiter and four-byte count.
private def generic (w h : Nat) (body : Bytes) (unknown := false) : Bytes :=
  let tail := if unknown then [0,0] ++ be32 h else []
  page w h ++ seg 1 38 0 [] (dims w h ++ [0,1] ++ body ++ tail) unknown

private inductive Result where
  | image (b : Spec.Bitmap)
  | failure (e : Error)
  | unexpectedPage
  deriving Repr, DecidableEq

private def observe : Except Error Spec.Page → Result
  | .ok p => if p.number == 1 then .image p.bitmap else .unexpectedPage
  | .error e => .failure e

private def decodePair (data : Bytes) (opt : DecodeOptions) : Result × Result :=
  let bytes := pack data
  (observe ((decodeEmbedded Limits.default none bytes opt).map Page.toSpec),
    observe (Spec.decodeEmbedded Limits.default none bytes opt))

private def white (w h : Nat) := Result.image (.new w h false)
private def black (w h : Nat) := Result.image (.new w h true)

-- B.4 height 2, B.2 width 1 and OOB, B.1 BMSIZE 0. One symbol,
-- two raw rows. The export runs 0,1 take ten bits (00000 00001).
-- Only the last six bits of the entire dictionary are unused under 7.1.
private def glyph : Spec.Bitmap := ⟨1,2,[[true],[false]]⟩

private def rawDict (top bottom tail : UInt8) : Bytes :=
  let head := (Encode.Huffman.encodeSeq [(Spec.Huffman.codedB4,some 2),
    (Spec.Huffman.codedB2,some 1),(Spec.Huffman.codedB2,none),
    (Spec.Huffman.codedB1,some 0)]).getD []
  let dict := [0,1] ++ be32 1 ++ be32 1 ++ Encode.Mmr.packBits head ++ [top,bottom,0,tail]
  page 1 2 ++ seg 1 0 1 [] dict ++
    seg 2 7 0x22 [1] (Encode.textData ⟨1,2,0,0,.or⟩ glyph)

-- V(0), EOFB immediately following the single row bit, then seven pad bits.
private def marker (pad : UInt8) : Bytes := [0x80,0x08,0,0x80+pad]

-- H, white 0, black 64 + 64 + 0. The split makeup sequence spells
-- the same run as the single makeup code for 128.
private def splitMakeup : Bytes :=
  Encode.Mmr.packBits (Encode.Mmr.modeCode .horizontal ++ Encode.Mmr.runCode false 0 ++
    Encode.Mmr.runCode true 64 ++ Encode.Mmr.runCode true 64 ++ Encode.Mmr.runCode true 0)

private def cases : List (String × Bytes × Result) :=
  [ ("canonical raw rows", rawDict 0x80 0 0x40, .image glyph),
    ("nonzero first raw row pad", rawDict 0xFF 0 0x40, .image glyph),
    ("nonzero last raw row pad", rawDict 0x80 0x7F 0x40, .image glyph),
    ("both raw row pads", rawDict 0xFF 0x7F 0x40, .image glyph),
    ("raw first significant bit", rawDict 0 0 0x40, white 1 2),
    ("raw second significant bit", rawDict 0x80 0x80 0x40, black 1 2),
    ("canonical generic without marker", generic 1 1 [0x80], white 1 1),
    ("canonical generic with marker", generic 1 1 (marker 0), white 1 1),
    ("unused bytes after optional marker", generic 1 1 (marker 0 ++ [0xFF]), white 1 1),
    ("required marker", generic 1 1 (marker 0) true, white 1 1),
    ("internal EOFB pad before delimiter", generic 1 1 (marker 127) true, white 1 1),
    ("short required marker", generic 1 1 [0x80] true, .failure (.truncated .mmr 59)),
    ("required EOFB final bit cleared", generic 1 1 [0x80,8,0,0x7F] true,
      .failure (.malformed .mmr 59 6)),
    ("optional marker absent with extra bytes", generic 1 1 [0x80,8,0,0x7F], white 1 1),
    ("truncated H white run", generic 1 1 [0x20], .failure (.truncated .mmr 59)),
    ("wrong required marker", generic 1 1 [0x80,8,1,0x80] true,
      .failure (.malformed .mmr 59 6)),
    ("VR1 beyond right edge", generic 1 1 [0x60], white 1 1),
    ("VL2 before left edge", generic 1 1 [0x08], white 1 1),
    ("H white 0 black 2 overrun", generic 1 1 [0x26,0xB8], black 1 1),
    ("split makeup", generic 128 1 splitMakeup, black 128 1),
    ("invalid mode", generic 1 1 [0,8], .failure (.malformed .mmr 59 1)),
    ("invalid run", generic 1 1 [0x20,0], .failure (.malformed .mmr 59 2)),
    ("extension", generic 1 1 [3,0xC0], .failure (.malformed .mmr 59 3)),
    ("EOFB inside rows", generic 1 2 (marker 0), .failure (.malformed .mmr 59 4)),
    ("truncated row", generic 1 2 [0x80], .failure (.truncated .mmr 59)) ]

-- Three single-pixel patterns require two planes. Pattern 0 is black.
-- Distinguish alignment inside a segment from its unused final bits.
private def halftone (hi lo : Bytes) : Bytes :=
  let pat := [1,1,1] ++ be32 2 ++
    Encode.Mmr.encodeBytes ⟨3,1,[[true,false,false]]⟩ false
  let region := dims 1 1 ++ [0,1] ++ dims 1 1 ++ [1,0,0,0] ++ hi ++ lo
  page 1 1 ++ seg 1 16 1 [] pat ++ seg 2 22 0x22 [1] region

private def planeCases : List (String × Bytes × Result) :=
  let clear := marker 0
  let dark := Encode.Mmr.encodeBytes (.new 1 1 true) true
  [ ("clear planes",halftone clear clear,black 1 1),
    ("fill before second plane",halftone (marker 127) clear,black 1 1),
    ("unused bits after second plane",halftone clear (marker 127),black 1 1),
    ("second plane consumed after fill",halftone (marker 127) dark,white 1 1) ]

-- Exhaust every suffix after the single V(0) and after the optional
-- marker, and after the dictionary export runs. The marker's last bit
-- and the last export bit are significant and stay set.
private def suffixCases : List (String × Bytes × Result) :=
  (List.range 128).flatMap fun n =>
    let pad := UInt8.ofNat n
    [(s!"bare final bits {n}",generic 1 1 [0x80+pad],white 1 1),
     (s!"EOFB final bits {n}",generic 1 1 (marker pad),white 1 1)] ++
      if n < 64 then [(s!"export final bits {n}",rawDict 0x80 0 (0x40+pad),.image glyph)] else []

private def collective (w h : Nat) (mmr : Option Nat) (data : Bytes)
    (want : Except Error (Spec.Bitmap × Nat)) : Bool :=
  let b := BitReader.ofByteArray (pack data) .symbolDict
  let fast := match mmr with
    | none => SymbolDict.uncompressed w h b
    | some n => SymbolDict.mmrCollective w h n b
  let spec := match mmr with
    | none => Spec.Diagnostic.Collective.uncompressed w h b
    | some n => Spec.Diagnostic.Collective.mmrCollective w h n b
  match fast,spec,want with
  | .ok (a,s),.ok (z,t),.ok (img,pos) =>
    a.toSpec == img && z == img && s.bpos == pos && t.bpos == pos &&
    s.stop == b.stop && t.stop == b.stop && s.data == b.data && t.data == b.data &&
    s.stage == b.stage && t.stage == b.stage
  | .error a,.error z,.error e => a == e && z == e
  | _,_,_ => false

-- All seven possible padding widths, and boundary widths crossing
-- from one byte to two. Top row white, second row black. Set only
-- padding in the top row, and leave a sentinel beyond both rows.
private def rawWidth (w : Nat) : Bool :=
  let stride := (w+7)/8
  let fill := UInt8.ofNat (2^(stride*8-w)-1)
  let data := List.replicate (stride-1) (0 : UInt8) ++ [fill] ++
    List.replicate stride 0xFF ++ [0x2A]
  let img : Spec.Bitmap := ⟨w,2,[List.replicate w false,List.replicate w true]⟩
  collective w 2 none data (.ok (img,16*stride))

private def slices : List (String × Bool) :=
  let blank := Spec.Bitmap.new 1 1 false
  [ ("raw short second row",collective 9 2 none [0,0,0] (.error (.truncated .symbolDict 0 4 3))),
    ("MMR one-byte slice",collective 1 1 (some 1) [0xFF,0x2A] (.ok (blank,8))),
    ("MMR marker and nonzero fill",collective 1 1 (some 4) (marker 127 ++ [0x2A])
      (.ok (blank,32))),
    ("MMR trailing bytes inside slice",collective 1 1 (some 5) (marker 0 ++ [0xF0,0x2A])
      (.ok (blank,40))),
    ("MMR byte beyond slice unavailable",collective 1 1 (some 1) [0,0x80]
      (.error (.truncated .mmr 0))),
    ("MMR slice exceeds input",collective 1 1 (some 2) [0x80]
      (.error (.truncated .symbolDict 0 2 1))),
    ("zero width consumes two modes",collective 0 2 (some 1) [0xC0]
      (.ok (.new 0 2 false,8))),
    ("zero width truncated second mode",collective 0 2 (some 1) [0x80]
      (.error (.truncated .mmr 0))) ]

private def fixtures := cases ++ planeCases ++ suffixCases

/-- Count each failing implementation and option separately. -/
def run : IO Nat := do
  let mut failures := 0
  for (label,data,want) in fixtures do
    for (mode,opt) in [("strict",DecodeOptions.strict),("lenient",DecodeOptions.lenient)] do
      let (fast,spec) := decodePair data opt
      for (decoder,got) in [("fast",fast),("spec",spec)] do
        if got != want then
          failures := failures + 1
          IO.eprintln s!"padding {label} {mode} {decoder} expected {repr want}, got {repr got}"
  for (label,ok) in slices do
    unless ok do
      failures := failures + 1
      IO.eprintln s!"padding {label} pixel, cursor or error mismatch"
  for w in [1:17] do
    unless rawWidth w do
      failures := failures + 1
      IO.eprintln s!"padding raw width {w} pixel or cursor mismatch"
  return failures

end JBIG2.Tests.Padding
