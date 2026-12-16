import JBIG2.Bitmap
import JBIG2Spec.Bitmap

/-!
# Unit tests: packed bitmaps, spec bitmaps, combination operators (task 3.1)

Checks `JBIG2/Bitmap.lean` and `JBIG2Spec/Bitmap.lean` (Plan.md §5.1, §5.4; T.88 6.2, 8.2):
allocation under `Limits` (side and area rejection with their errors), stride and buffer
size for widths that are and are not multiples of 8, `get`/`getI`/`set` at the four
corners, just outside and far outside, the abstraction `toSpec` against the spec bitmap on
random pixel writes and random byte writes (padding garbage included), `byteAt` bit by bit
against `get`, the PBM P4 row layout of small bitmaps (padding 0 or the default pixel), and
the combination operators against jbig2dec's byte formulas (`jbig2_image.c`).
-/

namespace JBIG2.Tests.Bitmap

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL bitmap: {name}"
  return 1

/-- The error of an `Except`, if any. -/
def err? {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- The bytes of a `ByteArray` as a list. -/
def bytes (a : ByteArray) : List UInt8 := a.data.toList

/-- One step of a 32-bit linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 1664525 + 1013904223) % 4294967296

/-- Applies `n` pseudo-random pixel writes (coordinates up to two beyond the size) to a
packed and a spec bitmap in parallel. -/
def randomWrites (b : JBIG2.Bitmap) (sb : Spec.Bitmap) (seed : Nat) :
    Nat → JBIG2.Bitmap × Spec.Bitmap × Nat
  | 0 => (b, sb, seed)
  | n + 1 =>
    let s1 := lcg seed
    let s2 := lcg s1
    let s3 := lcg s2
    let x := (s1 / 256) % (b.width + 2)
    let y := (s2 / 256) % (b.height + 2)
    let v := (s3 / 65536) % 3 != 0
    randomWrites (b.set x y v) (sb.set x y v) s3 n

/-- `getI` of both bitmaps agree on the whole bitmap and a border of two pixels. -/
def agreeAround (b : JBIG2.Bitmap) (sb : Spec.Bitmap) : Bool :=
  (List.range (b.height + 4)).all fun y =>
    (List.range (b.width + 4)).all fun x =>
      let xi : Int := (x : Int) - 2
      let yi : Int := (y : Int) - 2
      b.getI xi yi == sb.getI xi yi

/-- Every bit of every `byteAt` (one byte and one row beyond the buffer included) is the
pixel `get` reads. -/
def byteAtAgrees (b : JBIG2.Bitmap) : Bool :=
  (List.range (b.height + 1)).all fun y =>
    (List.range (b.stride + 1)).all fun c =>
      (List.range 8).all fun k => Bitmap.bitAt (b.byteAt y c) k == b.get (8 * c + k) y

/-- Allocation and `Limits`. -/
def runNew : IO Nat := do
  let mut f := 0
  let L := Limits.tight
  f := f + (← expect "side rejected" ((err? (Bitmap.new L 4097 1 false .generic 7)) ==
    some (Error.limitExceeded .pageSide .generic 7 4097 4096)))
  f := f + (← expect "height rejected" ((err? (Bitmap.new L 1 4097 false)) ==
    some (Error.limitExceeded .pageSide .page 0 4097 4096)))
  f := f + (← expect "area rejected" ((err? (Bitmap.new L 4096 1025 true)) ==
    some (Error.limitExceeded .pageArea .page 0 (4096 * 1025) (1 <<< 22))))
  f := f + (← expect "area at limit" ((err? (Bitmap.new L 4096 1024 true)).isNone))
  for w in [0, 1, 7, 8, 9, 13, 16, 17, 31, 33] do
    for h in [0, 1, 5] do
      match Bitmap.new L w h true with
      | .error _ => f := f + (← expect s!"new {w}x{h}" false)
      | .ok b =>
        f := f + (← expect s!"stride {w}" (b.stride == (w + 7) / 8))
        f := f + (← expect s!"size {w}x{h}" (b.data.size == (w + 7) / 8 * h))
        f := f + (← expect s!"spec new {w}x{h}" (b.toSpec == Spec.Bitmap.new w h true))
        f := f + (← expect s!"fill inside {w}x{h}" ((List.range h).all fun y =>
          (List.range w).all fun x => b.get x y))
        f := f + (← expect s!"zero outside {w}x{h}"
          (!b.get w 0 && !b.get 0 h && !b.get (w + 100) (h + 100) && !b.getI (-1) 0 &&
            !b.getI 0 (-1) && !b.getI (-1) (-1)))
  return f

/-- `get`/`set` at the corners, just outside and far outside, widths not multiple of 8. -/
def runBorders : IO Nat := do
  let mut f := 0
  for w in [1, 7, 8, 9, 13, 17] do
    let h := 3
    let b0 := Bitmap.alloc w h false
    let corners := [(0, 0), (w - 1, 0), (0, h - 1), (w - 1, h - 1)]
    for (x, y) in corners do
      let b := b0.set x y true
      f := f + (← expect s!"corner {w} ({x},{y})" (b.get x y && b.getI x y))
      let others := (List.range h).all fun y' => (List.range w).all fun x' =>
        (x' == x && y' == y) || !b.get x' y'
      f := f + (← expect s!"corner {w} ({x},{y}) others" others)
      f := f + (← expect s!"corner {w} ({x},{y}) clear" (!(b.set x y false).get x y))
    for (x, y) in [(w, 0), (0, h), (w + 8, h + 8), (w + 1000, 0)] do
      let b := b0.set x y true
      f := f + (← expect s!"outside write {w} ({x},{y})" (bytes b.data == bytes b0.data))
    let full := Bitmap.alloc w h true
    f := f + (← expect s!"last column {w}" (full.get (w - 1) 1 && !full.get w 1))
  return f

/-- Random writes: the abstraction agrees with the spec bitmap. -/
def runRandom : IO Nat := do
  let mut f := 0
  let mut seed := 12345
  for w in [1, 3, 8, 9, 15, 16, 17, 23, 40, 65] do
    for h in [1, 2, 7] do
      let (b, sb, s') := randomWrites (Bitmap.alloc w h false) (Spec.Bitmap.new w h false) seed
        (w * h * 2 + 5)
      seed := s'
      f := f + (← expect s!"random toSpec {w}x{h}" (b.toSpec == sb))
      f := f + (← expect s!"random getI {w}x{h}" (agreeAround b sb))
      f := f + (← expect s!"random byteAt {w}x{h}" (byteAtAgrees b))
      -- garbage in the padding: byte writes with all bits set
      let mut g := b
      for y in List.range h do
        g := g.setByte y (b.stride - 1) 0xFF
      let expectSpec := Spec.Bitmap.ofFn w h fun x y =>
        if x / 8 = b.stride - 1 then true else b.get x y
      f := f + (← expect s!"setByte toSpec {w}x{h}" (g.toSpec == expectSpec))
      f := f + (← expect s!"setByte byteAt {w}x{h}" (byteAtAgrees g))
      f := f + (← expect s!"pbm = spec pbm {w}x{h}" (bytes (g.pbm) == g.toSpec.pbm))
      f := f + (← expect s!"pbm clean {w}x{h}" (bytes (b.pbm) == sb.pbm))
  return f

/-- PBM P4 row layout: rows of ⌈w/8⌉ bytes, MSB first, 1 = black, padding 0 or `pad`. -/
def runPbm : IO Nat := do
  let mut f := 0
  -- 10 × 3: row 0 pixels 0 and 9, row 1 pixels 1 and 8, row 2 all black
  let b := (List.range 10).foldl (fun b x => b.set x 2 true)
    ((((Bitmap.alloc 10 3 false).set 0 0 true).set 9 0 true |>.set 1 1 true).set 8 1 true)
  f := f + (← expect "pbm 10x3" (bytes b.pbm == [0x80, 0x40, 0x40, 0x80, 0xFF, 0xC0]))
  f := f + (← expect "pbm 10x3 pad" (bytes (b.pbm true) == [0x80, 0x7F, 0x40, 0xBF, 0xFF, 0xFF]))
  f := f + (← expect "spec pbm 10x3" (b.toSpec.pbm == [0x80, 0x40, 0x40, 0x80, 0xFF, 0xC0]))
  let full := Bitmap.alloc 10 2 true
  f := f + (← expect "pbm fill" (bytes full.pbm == [0xFF, 0xC0, 0xFF, 0xC0]))
  f := f + (← expect "pbm fill pad (jbig2dec)" (bytes (full.pbm true) == [0xFF, 0xFF, 0xFF, 0xFF]))
  let w16 := (Bitmap.alloc 16 1 false).set 15 0 true
  f := f + (← expect "pbm 16" (bytes w16.pbm == [0x00, 0x01]))
  f := f + (← expect "pbm empty" (bytes (Bitmap.alloc 0 3 true).pbm == []))
  return f

/-- The combination operators against jbig2dec's byte formulas (`dst |= src`, `&=`, `^=`,
`^= ~src`, `= src`), bit by bit. -/
def runCombOp : IO Nat := do
  let mut f := 0
  let ops : List (CombOp × (UInt8 → UInt8 → UInt8)) :=
    [(.or, fun d s => d ||| s), (.and, fun d s => d &&& s), (.xor, fun d s => d ^^^ s),
     (.xnor, fun d s => d ^^^ (s ^^^ 0xFF)), (.replace, fun _ s => s)]
  for (op, byteOp) in ops do
    let ok := [(0xF0, 0xCC), (0x00, 0xFF), (0xA5, 0x3C)].all fun ((d : UInt8), (s : UInt8)) =>
      (List.range 8).all fun k =>
        Bitmap.bitAt (byteOp d s) k == op.apply (Bitmap.bitAt d k) (Bitmap.bitAt s k)
    f := f + (← expect s!"combop {op.toNat}" ok)
  f := f + (← expect "replace takes src" (CombOp.replace.apply true false == false))
  return f

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  return (← runNew) + (← runBorders) + (← runRandom) + (← runPbm) + (← runCombOp)

end JBIG2.Tests.Bitmap
