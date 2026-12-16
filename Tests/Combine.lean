import JBIG2.Combine
import JBIG2Spec.CombineEquiv

/-!
# Unit tests: byte-level combination of bitmaps (task 3.2)

Checks `JBIG2/Combine.lean` against the per-pixel definition `Spec.Bitmap.combine`
(`JBIG2Spec/CombineEquiv.lean`, C5; Plan.md §4, §6 item 6; T.88 8.2): random destination and
source sizes (widths that are and are not multiples of 8, 1-pixel bitmaps, empty bitmaps),
random contents with garbage in the padding bits, offsets negative, positive, aligned,
unaligned, at the edges and far outside (±2⁴⁰), all five operators. A timing smoke (a
5000 × 6600 page, 1000 placements) is printed, not asserted; `JBIG2_COMBINE_CASES` sets the
number of random cases (default 3000).
-/

namespace JBIG2.Tests.Combine

open JBIG2

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL combine: {name}"
  return 1

/-- One step of a 32-bit linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 1664525 + 1013904223) % 4294967296

/-- Fills every byte of the buffer (padding bits included) with pseudo-random bytes. -/
def fillRandom (b : Bitmap) (seed : Nat) : Bitmap × Nat := Id.run do
  let mut b := b
  let mut s := seed
  for y in [0:b.height] do
    for c in [0:b.stride] do
      s := lcg s
      b := b.setByte y c (s / 65536 % 256).toUInt8
  return (b, s)

/-- A pseudo-random `w × h` bitmap. -/
def randomBitmap (w h seed : Nat) : Bitmap × Nat := fillRandom (Bitmap.alloc w h false) seed

/-- The five operators. -/
def ops : List CombOp := [.or, .and, .xor, .xnor, .replace]

/-- Fast and spec agree on one case (C5), and the size is unchanged. -/
def agrees (dst src : Bitmap) (x y : Int) (op : CombOp) : Bool :=
  let r := dst.combine src x y op
  r.width == dst.width && r.height == dst.height &&
    decide (r.toSpec = Spec.Bitmap.combine dst.toSpec src.toSpec x y op)

/-- Picks an offset for a source of size `sw` in a destination of size `dw`: inside,
overlapping either edge, aligned, just outside, or far outside. -/
def pickOffset (dw sw s : Nat) : Int :=
  let k := s / 65536 % 10
  let v := (s / 256) % (dw + sw + 17)
  match k with
  | 0 => (v : Int) - sw - 8
  | 1 => 8 * ((v : Int) / 8)
  | 2 => -(sw : Int) + 1
  | 3 => (dw : Int) - 1
  | 4 => (1 : Int) <<< 40
  | 5 => -((1 : Int) <<< 40) + (v : Int)
  | 6 => (dw : Int)
  | 7 => -(sw : Int)
  | _ => (v : Int) - sw

/-- Random cases: sizes up to 41 × 13 with a bias towards 0, 1, 7, 8, 9 pixels. -/
def runRandom (cases : Nat) : IO Nat := do
  let mut f := 0
  let mut s := 12345
  let sizes : Array Nat := #[0, 1, 1, 7, 8, 9, 15, 16, 17, 23, 31, 33, 41]
  for n in [0:cases] do
    s := lcg s
    let dw := sizes[s / 256 % sizes.size]?.getD 1
    s := lcg s
    let dh := 1 + s / 256 % 12
    s := lcg s
    let sw := if s / 65536 % 3 == 0 then sizes[s / 256 % sizes.size]?.getD 1 else 1 + s / 256 % 40
    s := lcg s
    let sh := 1 + s / 256 % 12
    let (dst, s1) := randomBitmap dw dh s
    let (src, s2) := randomBitmap sw sh s1
    s := lcg s2
    let x := pickOffset dw sw s
    s := lcg s
    let y := pickOffset dh sh s
    let op := ops[n % 5]?.getD .or
    f := f + (← expect s!"case {n}: {dw}x{dh} <- {sw}x{sh} at ({x}, {y}) op {op.toNat}"
      (agrees dst src x y op))
  return f

/-- Fixed cases: every offset in a window around a small destination, all operators. -/
def runExhaustive : IO Nat := do
  let mut f := 0
  let (dst, s) := randomBitmap 19 5 7
  let (src, _) := randomBitmap 11 3 s
  for xi in [0:36] do
    for yi in [0:10] do
      let x : Int := (xi : Int) - 13
      let y : Int := (yi : Int) - 4
      for op in ops do
        f := f + (← expect s!"exhaustive ({x}, {y}) op {op.toNat}" (agrees dst src x y op))
  -- 1-pixel bitmaps.
  let (p1, s) := randomBitmap 1 1 99
  let (q1, _) := randomBitmap 1 1 s
  for op in ops do
    for x in [-1, 0, 1] do
      f := f + (← expect s!"1x1 op {op.toNat} x {x}" (agrees p1 q1 x 0 op))
  -- Far outside leaves the destination unchanged.
  let big : Int := (1 : Int) <<< 70
  for op in ops do
    f := f + (← expect s!"far op {op.toNat}"
      ((dst.combine src big (-big) op).data == dst.data))
  return f

/-- Forces a value through an opaque closure so the timed work happens inside the clock. -/
@[noinline] def force {α : Type} (f : Unit → α) : α := f ()

/-- Timing smoke: 1000 placements of a 200 × 100 source into a 5000 × 6600 page, unaligned
offsets, the five operators in turn (printed, not asserted). -/
def runTiming : IO Unit := do
  let (src, _) := randomBitmap 200 100 4242
  let t0 ← IO.monoMsNow
  let r := force fun _ => Id.run do
    let mut p := Bitmap.alloc 5000 6600 false
    let mut s := 77
    for n in [0:1000] do
      s := lcg s
      let x : Int := (s / 256 % 5100 : Nat) - 100
      s := lcg s
      let y : Int := (s / 256 % 6700 : Nat) - 100
      p := p.combine src x y (ops[n % 5]?.getD .or)
    return p
  let check := r.rowByte 3000 300
  let t1 ← IO.monoMsNow
  IO.println s!"  combine timing: 1000 placements of 200x100 into 5000x6600 in {t1 - t0} ms (byte {check})"

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let cases := ((← IO.getEnv "JBIG2_COMBINE_CASES").bind String.toNat?).getD 3000
  let mut f := 0
  f := f + (← runRandom cases)
  f := f + (← runExhaustive)
  runTiming
  return f

end JBIG2.Tests.Combine
