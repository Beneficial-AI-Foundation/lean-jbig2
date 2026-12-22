import JBIG2.Huffman
import JBIG2Spec.HuffmanEquiv

/-!
# Unit tests: fast Huffman decoding and user code tables (task 4.6a)

Checks `JBIG2/Huffman.lean` against the bit-by-bit specification `Spec.Huffman.decode`
(T.88 B.4; C4 is proved in `JBIG2Spec/HuffmanEquiv.lean`, this suite checks the same on data):

* all fifteen standard tables (B.5): random streams of codes with random range bits, cut at
  random byte lengths, and random byte streams, decoded step by step by both decoders (value,
  remaining bits, failure);
* user tables (B.2) parsed from hand-built code table data: lower/upper/OOB lines, PREFLEN-0
  range lines, HTLOW ≥ HTHIGH, an incomplete code (invalid code → both fail), B.3 rejection
  (`malformed`), truncated data (`truncated`) and the `maxHuffmanLines` limit
  (`limitExceeded`);
* a hand-built complete table with codes of 1–20 bits (beyond the 12-bit lookup: the slow
  path);
* user tables from the corpus, copied inline: the seven code table segments of SerenityOS
  `bitmap-symbol-symhuffcustom-texthuffcustom.jbig2` (lines checked against its JSON
  description for the first), hayro-jbig2 `huffman_custom_table_htlow_min` (HTLOW = −2³¹)
  and `lenient_table_past_hthigh` (the last normal line passes HTHIGH; accepted, as B.2 reads
  it — hayro's strict mode rejects it), and `huffman_custom_table_long_prefixes` (HTPS = 8,
  prefix lengths 1–255, a complete code; accepted as hayro accepts it since task 4.5b raised
  `Spec.Huffman.maxPrefLen` to 255: lines and codes checked, fast = spec on random streams,
  the slow path with its 255-bit window).

`JBIG2_HUFFMAN_CASES` sets the random streams per table (default 40).
-/

namespace JBIG2.Tests.Huffman

open JBIG2 JBIG2.Huffman JBIG2.Spec.Huffman

/-- Runs one named check, printing a line on failure; returns 1 on failure, 0 on success. -/
def expect (name : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"  FAIL huffman: {name}"
  return 1

/-- One step of a 32-bit linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 1664525 + 1013904223) % 4294967296

/-- Packs bits (MSB first) into bytes, padding the last byte with zeros. -/
def packBits : Nat → List Bool → List UInt8
  | 0, _ => []
  | _, [] => []
  | fuel + 1, bs =>
    let h := bs.take 8
    (bitsToNat 0 (h ++ List.replicate (8 - h.length) false)).toUInt8 :: packBits fuel (bs.drop 8)

/-- A byte array of bits. -/
def bytesOf (bs : List Bool) : ByteArray := pack (packBits bs.length bs)

/-- `n` pseudo-random bits. -/
def randBits (n seed : Nat) : List Bool × Nat := Id.run do
  let mut s := seed
  let mut out : Array Bool := #[]
  for _ in [0:n] do
    s := lcg s
    out := out.push (s / 65536 % 2 == 1)
  return (out.toList, s)

/-- A random stream of `k` codes of `cs`, each followed by random range bits. -/
def randStream (cs : CodedTable) (k seed : Nat) : List Bool × Nat := Id.run do
  let mut s := seed
  let mut out : List Bool := []
  if cs.isEmpty then return ([], s)
  for _ in [0:k] do
    s := lcg s
    let e := cs.getD (s / 256 % cs.length) default
    let r := if e.1.kind == .oob then 0 else e.1.rangeLen
    let (rb, s') := randBits r s
    s := s'
    out := out ++ e.2 ++ rb
  return (out, s)

/-- Decodes step by step with both decoders from the same bytes; `true` when every step
agrees (value and remaining bits) up to the first failure, which must be common. -/
def agreeSteps (ft : FastTable) (data : ByteArray) : Bool :=
  go (8 * data.size + 1) (BitReader.ofByteArray data) (bitsOf data)
where
  /-- The step loop. -/
  go : Nat → BitReader → List Bool → Bool
    | 0, _, _ => true
    | k + 1, b, bits =>
      match decode ft.codes bits, ft.decode b with
      | some (v, rest), .ok (v', b') => v == v' && b'.remBits == rest && go k b' rest
      | none, .error _ => true
      | _, _ => false

/-- Random coded streams (cut at random byte lengths) and random bytes: fast = spec. -/
def checkTable (name : String) (ft : FastTable) (cases seed : Nat) : IO Nat := do
  let mut fails := 0
  let mut s := seed
  for i in [0:cases] do
    s := lcg s
    let (bits, s1) := randStream ft.codes (1 + s / 256 % 12) s
    s := lcg s1
    let full := bytesOf bits
    let cut := if i % 3 == 0 then full.extract 0 (s / 256 % (full.size + 1)) else full
    fails := fails + (← expect s!"{name} coded stream {i}" (agreeSteps ft cut))
    let (rb, s2) := randBits (8 * (s / 256 % 9)) s
    s := s2
    fails := fails + (← expect s!"{name} random bytes {i}" (agreeSteps ft (bytesOf rb)))
  return fails

/-- Code table segment data (B.2) built from its fields. -/
def tableData (oob : Bool) (ps rs : Nat) (low high : Int) (normals : List (Nat × Nat))
    (pl pu po : Nat) : ByteArray :=
  let flags : UInt8 := (oob.toNat + 2 * (ps - 1) + 16 * (rs - 1)).toUInt8
  let bits := (normals.map fun (p, r) => codeBits ps p ++ codeBits rs r).flatten ++
    codeBits ps pl ++ codeBits ps pu ++ (if oob then codeBits ps po else [])
  pack ([flags] ++ beI32 low ++ beI32 high ++ packBits bits.length bits)

/-- Parses code table data with limits `L`. -/
def parseWith (L : Limits) (d : ByteArray) : Except Error (Table × FastTable × Reader) :=
  parseCodeTable L (Reader.ofByteArray d)

/-- The table of a successful parse. -/
def tableOf (L : Limits) (d : ByteArray) : Option Table :=
  match parseWith L d with
  | .ok (t, _, _) => some t
  | .error _ => none

/-- The error kind of a failed parse. -/
def errKind (L : Limits) (d : ByteArray) : Option ErrorKind :=
  match parseWith L d with
  | .ok _ => none
  | .error e => some e.kind

/-- The error of a failed parse. -/
def errOf (L : Limits) (d : ByteArray) : Option Error :=
  match parseWith L d with
  | .ok _ => none
  | .error e => some e

/-- Parse, then run the random fast = spec checks on the lookup table. -/
def checkParsed (name : String) (d : ByteArray) (cases seed : Nat) : IO Nat := do
  match parseWith Limits.default d with
  | .ok (_, ft, _) => checkTable name ft cases seed
  | .error e => expect s!"{name}: parse failed {repr e}" false

/-- SerenityOS `bitmap-symbol-symhuffcustom-texthuffcustom.jbig2`: the data of its seven code
table segments (segments 1–4, 6–8). -/
def serenityTables : List ByteArray := [
  ByteArray.mk #[0x24, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x40, 0x88, 0xD8, 0xB8, 0x50],
  ByteArray.mk #[0x25, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4B, 0x40, 0x88, 0xD8, 0xB8, 0x6C],
  ByteArray.mk #[0x42, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01, 0x10, 0x90, 0x93, 0x81, 0x80],
  ByteArray.mk #[0x42, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01, 0x10, 0x49, 0xC2, 0x41, 0x80],
  ByteArray.mk #[0x34, 0xFF, 0xFF, 0xF8, 0x00, 0x00, 0x00, 0x08, 0x00, 0x93, 0x6A, 0x3C, 0x8A,
    0xB5, 0x93, 0xC5, 0x70, 0xDE, 0x54, 0x9D, 0x80],
  ByteArray.mk #[0x37, 0xFF, 0xFF, 0xFF, 0xF1, 0x00, 0x00, 0x06, 0x86, 0x91, 0x83, 0x90, 0x81,
    0x40, 0x70, 0x50, 0x21, 0x34, 0x60, 0x44, 0x61, 0x56, 0x45, 0x67, 0x57, 0x6A, 0x78, 0x99, 0x20],
  ByteArray.mk #[0x24, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x8D, 0x44, 0x88, 0x60, 0xAA,
    0x9E, 0xB2, 0xF3, 0xBF, 0xBD, 0x1C]
]

/-- hayro-jbig2 `huffman_custom_table_long_prefixes.jbig2`: its code table segment (HTPS 8,
codes longer than the lookup width). -/
def hayroLongPrefixes : ByteArray := ByteArray.mk #[
  0x2E, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x12, 0x02, 0x80, 0x28, 0x0C, 0xFF, 0x80, 0x40,
  0x0A, 0x01, 0x80, 0x38, 0x08, 0x01, 0x20, 0x28, 0x05, 0x80, 0xC0, 0x1A, 0x03, 0x80, 0x78, 0x10,
  0x02, 0x20, 0x48, 0x09, 0x81, 0x40, 0x2A, 0x05, 0x80, 0xB8, 0x18, 0x03, 0x20, 0x68, 0x0D, 0x81,
  0xC0, 0x3A, 0x07, 0x80, 0xF8, 0x20, 0x04, 0x20, 0x88, 0x11, 0x82, 0x40, 0x4A, 0x09, 0x81, 0x38,
  0x28, 0x05, 0x20, 0xA8, 0x15, 0x82, 0xC0, 0x5A, 0x0B, 0x81, 0x78, 0x30, 0x06, 0x20, 0xC8, 0x19,
  0x83, 0x40, 0x6A, 0x0D, 0x81, 0xB8, 0x38, 0x07, 0x20, 0xE8, 0x1D, 0x83, 0xC0, 0x7A, 0x0F, 0x81,
  0xF8, 0x40, 0x08, 0x21, 0x08, 0x21, 0x84, 0x40, 0x8A, 0x11, 0x82, 0x38, 0x48, 0x09, 0x21, 0x28,
  0x25, 0x84, 0xC0, 0x9A, 0x13, 0x82, 0x78, 0x50, 0x0A, 0x21, 0x48, 0x29, 0x85, 0x40, 0xAA, 0x15,
  0x82, 0xB8, 0x58, 0x0B, 0x21, 0x68, 0x2D, 0x85, 0xC0, 0xBA, 0x17, 0x82, 0xF8, 0x60, 0x0C, 0x21,
  0x88, 0x31, 0x86, 0x40, 0xCA, 0x19, 0x83, 0x38, 0x68, 0x0D, 0x21, 0xA8, 0x35, 0x86, 0xC0, 0xDA,
  0x1B, 0x83, 0x78, 0x70, 0x0E, 0x21, 0xC8, 0x39, 0x87, 0x40, 0xEA, 0x1D, 0x83, 0xB8, 0x78, 0x0F,
  0x21, 0xE8, 0x3D, 0x87, 0xC0, 0xFA, 0x1F, 0x83, 0xF8, 0x80, 0x10, 0x22, 0x08, 0x41, 0x88, 0x41,
  0x0A, 0x21, 0x84, 0x38, 0x88, 0x11, 0x22, 0x28, 0x45, 0x88, 0xC1, 0x1A, 0x23, 0x84, 0x78, 0x90,
  0x12, 0x22, 0x48, 0x49, 0x89, 0x41, 0x2A, 0x25, 0x84, 0xB8, 0x98, 0x13, 0x22, 0x68, 0x4D, 0x89,
  0xC1, 0x3A, 0x27, 0x84, 0xF8, 0xA0, 0x14, 0x22, 0x88, 0x51, 0x8A, 0x41, 0x4A, 0x29, 0x85, 0x38,
  0xA8, 0x15, 0x22, 0xA8, 0x55, 0x8A, 0xC1, 0x5A, 0x2B, 0x85, 0x78, 0xB0, 0x16, 0x22, 0xC8, 0x59,
  0x8B, 0x41, 0x6A, 0x2D, 0x85, 0xB8, 0xB8, 0x17, 0x22, 0xE8, 0x5D, 0x8B, 0xC1, 0x7A, 0x2F, 0x85,
  0xF8, 0xC0, 0x18, 0x23, 0x08, 0x61, 0x8C, 0x41, 0x8A, 0x31, 0x86, 0x38, 0xC8, 0x19, 0x23, 0x28,
  0x65, 0x8C, 0xC1, 0x9A, 0x33, 0x86, 0x78, 0xD0, 0x1A, 0x23, 0x48, 0x69, 0x8D, 0x41, 0xAA, 0x35,
  0x86, 0xB8, 0xD8, 0x1B, 0x23, 0x68, 0x6D, 0x8D, 0xC1, 0xBA, 0x37, 0x86, 0xF8, 0xE0, 0x1C, 0x23,
  0x88, 0x71, 0x8E, 0x41, 0xCA, 0x39, 0x87, 0x38, 0xE8, 0x1D, 0x23, 0xA8, 0x75, 0x8E, 0xC1, 0xDA,
  0x3B, 0x87, 0x78, 0xF0, 0x1E, 0x23, 0xC8, 0x79, 0x8F, 0x41, 0xEA, 0x3D, 0x87, 0xB8, 0xF8, 0x1F,
  0x23, 0xE8, 0x7D, 0x8F, 0xC1, 0xFA, 0x3F, 0x87, 0xF8, 0x00]

/-- hayro-jbig2 `huffman_custom_table_htlow_min.jbig2`: HTLOW = −2³¹. -/
def hayroHtlowMin : ByteArray :=
  ByteArray.mk #[0x42, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0xBE, 0x94, 0x80]

/-- hayro-jbig2 `lenient_table_past_hthigh.jbig2`: the last normal line passes HTHIGH. -/
def hayroPastHigh : ByteArray :=
  ByteArray.mk #[0x24, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x28, 0x10]

/-- Tight limits on table lines. -/
def limitsLines (n : Nat) : Limits := { Limits.default with maxHuffmanLines := n }

/-- Runs the suite; returns the number of failures. -/
def run : IO Nat := do
  let cases := ((← IO.getEnv "JBIG2_HUFFMAN_CASES").bind String.toNat?).getD 40
  let mut fails := 0
  -- The sentinel after stop must never contribute to the lookahead.
  let src : BitReader := ⟨ByteArray.mk #[0xF1, 0x2B, 0x87, 0xFF], 0, 3, .huffman,
    by decide, by decide⟩
  for pos in [:25] do
    if let .ok b := src.skipBits pos then
      for width in [:20] do
        fails := fails + (← expect s!"lookahead at {pos}, width {width}"
          (JBIG2.Huffman.peek b width == b.peekBitsPad width))
    else fails := fails + (← expect s!"lookahead cursor at {pos}" false)
  for lens in [[0, 2, 1, 2, 0], [1, 1, 1], [31, 31, 30], [32, 0, 32]] do
    let t : Table := lens.map fun p => ⟨p, 0, 0, .normal⟩
    fails := fails + (← expect s!"index assignment {lens}" (assignIndexCodes t == assignCodes t))
  -- Standard tables.
  fails := fails + (← expect "15 standard tables" (standardFastTables.size == 15))
  for n in [1:16] do
    match standardFast n with
    | some ft =>
      fails := fails + (← expect s!"B.{n} codes" (some ft.codes == assignCodes (standardTables.getD (n - 1) [])))
      fails := fails + (← checkTable s!"B.{n}" ft cases (1000 * n + 7))
    | none => fails := fails + (← expect s!"B.{n} missing" false)
  -- jbig2dec's self-test stream.
  fails := fails + (← expect "self-test E9 CB F4 00"
    (selfTest (ByteArray.mk #[0xE9, 0xCB, 0xF4, 0x00]) == some [some 8, some 5, none, some 8]))
  -- An incomplete code: "11" is no code; both fail.
  let inc := FastTable.ofCoded ((assignCodes [⟨1, 0, 0, .normal⟩, ⟨2, 0, 1, .normal⟩]).getD [])
  fails := fails + (← expect "incomplete code fails" (agreeSteps inc (ByteArray.mk #[0xC0])))
  fails := fails + (← expect "incomplete code errors" ((inc.decode (BitReader.ofByteArray (ByteArray.mk #[0xC0]))).toOption.isNone))
  -- User table with lower, upper and OOB lines: HTPS 3, HTRS 3, HTLOW −5, HTHIGH 11.
  let d1 := tableData true 3 3 (-5) 11 [(2, 2), (3, 1), (2, 3), (3, 1)] 4 4 3
  let t1 : Table := [⟨2, 2, -5, .normal⟩, ⟨3, 1, -1, .normal⟩, ⟨2, 3, 1, .normal⟩,
    ⟨3, 1, 9, .normal⟩, ⟨4, 32, -6, .lower⟩, ⟨4, 32, 11, .upper⟩, ⟨3, 0, 0, .oob⟩]
  fails := fails + (← expect "user table lines" (tableOf Limits.default d1 == some t1))
  fails := fails + (← checkParsed "user table 1" d1 cases 11)
  -- Without OOB, PREFLEN 0 for the lower line (no code).
  let d2 := tableData false 2 4 0 40 [(1, 4), (2, 3), (3, 4)] 0 3 0
  fails := fails + (← expect "user table 2 lines" (tableOf Limits.default d2 ==
    some [⟨1, 4, 0, .normal⟩, ⟨2, 3, 16, .normal⟩, ⟨3, 4, 24, .normal⟩, ⟨0, 32, -1, .lower⟩,
      ⟨3, 32, 40, .upper⟩]))
  fails := fails + (← checkParsed "user table 2" d2 cases 12)
  -- Robustness only. The former writer sample had HTHIGH = 30, so the final
  -- normal line (23…30) and upper line overlapped by one value.
  let overlap := tableData true 3 4 (-5) 30 [(2, 2), (2, 3), (3, 4), (4, 3)] 5 5 4
  fails := fails + (← expect "overlapping upper line" (tableOf Limits.default overlap ==
    some [⟨2, 2, -5, .normal⟩, ⟨2, 3, -1, .normal⟩, ⟨3, 4, 7, .normal⟩,
      ⟨4, 3, 23, .normal⟩, ⟨5, 32, -6, .lower⟩, ⟨5, 32, 30, .upper⟩, ⟨4, 0, 0, .oob⟩]))
  fails := fails + (← checkParsed "B.2.3 overshoot by one" overlap cases 14)
  -- Robustness only. HTLOW ≥ HTHIGH: no normal lines.
  let d3 := tableData false 2 2 5 5 [] 1 1 0
  fails := fails + (← expect "HTLOW = HTHIGH" (tableOf Limits.default d3 ==
    some [⟨1, 32, 4, .lower⟩, ⟨1, 32, 5, .upper⟩]))
  fails := fails + (← checkParsed "HTLOW = HTHIGH" d3 cases 13)
  -- B.3 rejects over-subscribed lengths: malformed (a = 53, b = 7).
  let d4 := tableData false 2 2 0 3 [(1, 0), (1, 0), (1, 0)] 0 0 0
  fails := fails + (← expect "over-subscribed → malformed"
    ((errOf Limits.default d4).map (fun e => (e.kind, e.a, e.b)) == some (.malformed, 53, 7)))
  -- Truncated line data.
  let d5 := (tableData true 3 3 (-5) 11 [(2, 2), (3, 1), (2, 3), (3, 1)] 4 4 3).extract 0 11
  fails := fails + (← expect "truncated" (errKind Limits.default d5 == some .truncated))
  fails := fails + (← expect "truncated header" (errKind Limits.default (d1.extract 0 5) == some .truncated))
  -- Limits: 7 lines need maxHuffmanLines ≥ 7.
  fails := fails + (← expect "limit 7 ok" ((tableOf (limitsLines 7) d1).isSome))
  fails := fails + (← expect "limit 6 → limitExceeded"
    (errKind (limitsLines 6) d1 == some (.limitExceeded .huffmanLines)))
  fails := fails + (← expect "limit 2 with OOB → limitExceeded"
    (errKind (limitsLines 2) d1 == some (.limitExceeded .huffmanLines)))
  fails := fails + (← expect "limit 2 without OOB ok" ((tableOf (limitsLines 2) d3).isSome))
  -- A huge declared range with 1-bit range lengths: stopped by the limit, not by the data.
  let d6 := pack ([(16 * 0 + 2 * 0 : Nat).toUInt8] ++ beI32 0 ++ beI32 2000000000 ++
    List.replicate 64 (0 : UInt8))
  fails := fails + (← expect "huge table → limitExceeded"
    (errKind (limitsLines 100) d6 == some (.limitExceeded .huffmanLines)))
  fails := fails + (← expect "huge table, default limits → truncated"
    (errKind Limits.default d6 == some .truncated))
  -- Corpus tables.
  let mut i := 0
  for d in serenityTables do
    i := i + 1
    fails := fails + (← checkParsed s!"serenity table {i}" d cases (100 + i))
  fails := fails + (← expect "serenity table 1 lines" ((tableOf Limits.default (serenityTables.getD 0 default)) ==
    some [⟨2, 0, 1, .normal⟩, ⟨1, 0, 2, .normal⟩, ⟨4, 3, 3, .normal⟩, ⟨3, 0, 11, .normal⟩,
      ⟨5, 6, 12, .normal⟩, ⟨0, 32, 0, .lower⟩, ⟨5, 32, 76, .upper⟩]))
  -- Prefix lengths up to 255 (HTPS = 8), accepted as hayro accepts them (task 4.5b). The
  -- table: HTLOW = 0, HTHIGH = 274, HTRS = 3; normal lines (2, 4, 0), (1, 2, 16), (3, 1, 20),
  -- (255, 0, 22), then (PREFLEN k, 0, k + 19) for k = 4 … 254; lower line PREFLEN 255,
  -- upper line PREFLEN 0 (no code).
  let longExpected : Table :=
    [⟨2, 4, 0, .normal⟩, ⟨1, 2, 16, .normal⟩, ⟨3, 1, 20, .normal⟩, ⟨255, 0, 22, .normal⟩] ++
    (List.range 251).map (fun i => ⟨i + 4, 0, (i + 23 : Nat), .normal⟩) ++
    [⟨255, 32, -1, .lower⟩, ⟨0, 32, 274, .upper⟩]
  fails := fails + (← expect "long prefixes: lines"
    (tableOf Limits.default hayroLongPrefixes == some longExpected))
  -- B.3 codes: 0, 10, 110, then 1^(k−1)0 for length k = 4 … 254, then 1^254 0 (line
  -- RANGELOW 22) and 1^255 (the lower line).
  let ones (n : Nat) : List Bool := List.replicate n true
  let longCodes : List (Int × List Bool) :=
    [((16 : Int), [false]), ((0 : Int), [true, false]), ((20 : Int), [true, true, false])] ++
    (List.range 251).map (fun i => (((i + 23 : Nat) : Int), ones (i + 3) ++ [false])) ++
    [((22 : Int), ones 254 ++ [false]), ((-1 : Int), ones 255)]
  match parseWith Limits.default hayroLongPrefixes with
  | .ok (_, ft, r) =>
    fails := fails + (← expect "long prefixes: all data consumed" (r.pos == r.stop))
    fails := fails + (← expect "long prefixes: 256 codes, B.3 order and bits"
      ((ft.codes.map (fun (e : Line × List Bool) => (e.1.rangeLow, e.2))).mergeSort
          (fun a b => a.2.length < b.2.length || (a.2.length == b.2.length && decide (a.1 ≤ b.1))) ==
        longCodes.mergeSort
          (fun a b => a.2.length < b.2.length || (a.2.length == b.2.length && decide (a.1 ≤ b.1)))))
    fails := fails + (← expect "long prefixes: prefix code" (decide (PrefixFree ft.codes)))
    fails := fails + (← expect "long prefixes: width 12, longest code 255"
      (ft.width == 12 && ft.codes.all (fun e => e.2.length ≤ 255) &&
        ft.codes.any (fun e => e.2.length == 255)))
    fails := fails + (← checkTable "long prefixes" ft (4 * cases) 204)
    -- Explicit slow-path decodes: 1^254 0 → 22 (no range bits); 1^255 then 32 range bits 5
    -- → −1 − 5 = −6; 1^30 0 (length 31, RANGELOW 50) → 50.
    let dec (bits : List Bool) : Option (Option Int) :=
      match ft.decode (BitReader.ofByteArray (bytesOf bits)) with
      | .ok (v, _) => some v
      | .error _ => none
    let r32 (n : Nat) : List Bool := (List.range 32).reverse.map (fun j => n / 2 ^ j % 2 == 1)
    fails := fails + (← expect "long prefixes: 255-bit code → 22"
      (dec (ones 254 ++ [false]) == some (some 22)))
    fails := fails + (← expect "long prefixes: lower line → -6"
      (dec (ones 255 ++ r32 5) == some (some (-6))))
    fails := fails + (← expect "long prefixes: 31-bit code → 50"
      (dec (ones 30 ++ [false]) == some (some 50)))
    fails := fails + (← expect "long prefixes: lower line, range bits cut → error"
      (dec (ones 255 ++ (r32 5).take 8) == none))
  | .error e => fails := fails + (← expect s!"long prefixes parse {repr e}" false)
  -- Codes of 13–20 bits (beyond the 12-bit lookup): the slow path. Complete code, HTPS 5.
  let dLong := tableData false 5 1 0 22 ((List.range 20).map (fun k => (k + 1, 0)) ++ [(20, 1)]) 0 0 0
  match parseWith Limits.default dLong with
  | .ok (_, ft, _) =>
    fails := fails + (← expect "long codes: width 12, codes > 12 bits"
      (ft.width == 12 && ft.codes.any (fun e => e.2.length > 12)))
    fails := fails + (← checkTable "long codes" ft (4 * cases) 201)
  | .error e => fails := fails + (← expect s!"long codes parse {repr e}" false)
  fails := fails + (← checkParsed "htlow min" hayroHtlowMin cases 202)
  fails := fails + (← expect "htlow min lower line" ((tableOf Limits.default hayroHtlowMin).map
    (fun t => t.any (fun l => l.kind == .lower && l.rangeLow == -2147483649)) == some true))
  fails := fails + (← checkParsed "robustness past hthigh" hayroPastHigh cases 203)
  return fails

end JBIG2.Tests.Huffman
