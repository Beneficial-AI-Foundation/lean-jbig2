import JBIG2.SymbolSegment

/-!
# Text region segments (Plan.md §3, §5.2 "Symbol dictionaries and text regions"; T.88 7.4.3; task 5.6)

`decodeTextSegment L data referred` decodes the data of a text region segment (types 4, 6,
7) into its region information and its bitmap SBREG; the control procedure
(`JBIG2/Decode.lean`) places it on the page (6, 7) or stores it (4). `referred` lists what
the referred-to segments provide, in the order of reference (`Referred`,
`JBIG2/SymbolSegment.lean`).

## The procedure (7.4.3.2)

1. The fixed part of the data header (7.4.3.1.1–7.4.3.1.4, `parseTextRegionHeader`,
   task 1.5); the reader is then at the symbol ID Huffman table (SBHUFF = 1) or at the
   arithmetic-coded data.
2. **Symbols** SBSYMS: the concatenation of the exported symbols of the referred symbol
   dictionaries, in the order of reference (shared bitmaps; only the array of pointers is
   built). SBNUMSYMS is summed in `Nat` and checked against `Limits.maxSymbolsTotal` before
   anything is allocated (`limitExceeded .symbolsTotal`).
3. **SBHUFF = 0**: SBSYMCODELEN = ⌈log₂ SBNUMSYMS⌉ (Table 31; 0 for 0 or 1 symbols, as
   jbig2dec, SerenityOS `ceil_log2`, hayro), checked by `Text.checkCodeLen`, then
   `Text.decodeRegion` (fresh contexts, E.3.7).
4. **SBHUFF = 1**:
   * **Table selection (7.4.3.1.6)**, in this order: SBHUFFFS (0 → B.6, 1 → B.7, 3 → user),
     SBHUFFDS (0–2 → B.8–B.10, 3 → user), SBHUFFDT (0–2 → B.11–B.13, 3 → user),
     SBHUFFRDW, SBHUFFRDH, SBHUFFRDX, SBHUFFRDY (0 → B.14, 1 → B.15, 3 → user), SBHUFFRSIZE
     (0 → B.1, 1 → user); each "user" selector takes the next referred code table segment
     in the order of reference. The refinement selectors are honoured even when SBREFINE = 0
     (jbig2dec, hayro and SerenityOS all select them; `042_11.jb2` sets them so). A missing
     table: `malformed`, stage `text`, `b` = 20, `a` = its index among the user tables.
   * **The symbol ID Huffman table (7.4.3.1.7)**, read MSB first after the fixed header:
     the 35 four-bit prefix lengths of RUNCODE0 … RUNCODE34; their codes by B.3 (a table
     of lines `⟨len, 0, i⟩`, no OOB); then, until SBNUMSYMS lengths are known, a RUNCODE and
     its meaning (Table 32): RUNCODE0–31 one length 0–31; RUNCODE32 the previous length
     repeated 3 + (2 bits) times (an error with no previous length, `b` = 22); RUNCODE33
     3 + (3 bits) zeros; RUNCODE34 11 + (7 bits) zeros. A run that goes **past**
     SBNUMSYMS is `malformed` (`b` = 23, `a` = the excess), as hayro (jbig2dec truncates
     the run with a warning; SerenityOS keeps the extra lengths, which then take part in
     the code assignment). Then the reader skips to a byte boundary and SBSYMCODES is the
     B.3 code of the lines `⟨length i, 0, i⟩` for `i < SBNUMSYMS` (a length 0 gives no
     code). B.3 refusing either code: `b` = 21 (`a` = 0 run codes, 1 symbol codes).
     The loop runs on a fuel of SBNUMSYMS iterations (each adds at least one length).
     SBSYMCODES is a `Huffman.FastTable` (codes longer than 12 bits use its slow path).
   * `Text.decodeRegionHuffman` at the next byte (fresh refinement contexts).

**Source caveat.** No text of T.88 has been read in this project (`docs/standard.md` §1).
This follows jbig2dec `jbig2_text.c` (`jbig2_text_region`, `jbig2_decode_text_region`),
SerenityOS `JBIG2Loader.cpp` (`decode_text_region`, which quotes 7.4.3.1.7 and 7.4.3.2)
and hayro-jbig2 `decode/text.rs` (`select_huffman_tables`,
`decode_symbol_id_huffman_table`) at the commits pinned in `docs/standard.md` §1.2, read
only, nothing copied.
-/

namespace JBIG2

namespace TextSegment

open Spec.Huffman (Line)

/-- 7.4.3.1.6: the eight tables of a Huffman text region from its Huffman flags and the
referred tables (module doc); `symCodes` is filled in later. -/
def selectTables (hf : TextHuffFlags) (tables : List Huffman.FastTable) (offset : Nat)
    (symCodes : Huffman.FastTable) : Except Error Text.HuffTables := do
  let sel := selectTable .text tables offset
  let rd (c : Nat) := if c == 1 then 15 else 14
  let (fs, k) ← sel (hf.fs == 3) (if hf.fs == 1 then 7 else 6) 0
  let (ds, k) ← sel (hf.ds == 3) (8 + hf.ds) k
  let (dt, k) ← sel (hf.dt == 3) (11 + hf.dt) k
  let (rdw, k) ← sel (hf.rdw == 3) (rd hf.rdw) k
  let (rdh, k) ← sel (hf.rdh == 3) (rd hf.rdh) k
  let (rdx, k) ← sel (hf.rdx == 3) (rd hf.rdx) k
  let (rdy, k) ← sel (hf.rdy == 3) (rd hf.rdy) k
  let (rsize, _) ← sel (hf.rsize == 1) 1 k
  pure { fs, ds, dt, rdw, rdh, rdx, rdy, rsize, symCodes }

/-- The lines `⟨len i, 0, i⟩` of a table coding the indices `0 … n−1` with the given prefix
lengths (7.4.3.1.7 steps 2 and 7). -/
def indexLines (lens : List Nat) : List Line :=
  lens.zipIdx.map fun (l, i) => ⟨l, 0, (i : Int), .normal⟩

/-- B.3 over `indexLines lens`, as a lookup table (`malformed`, `b` = 21, `a` = `which`,
when B.3 refuses the lengths). -/
def indexTable (lens : List Nat) (which offset : Nat) : Except Error Huffman.FastTable :=
  match Spec.Huffman.assignCodes (indexLines lens) with
  | some cs => .ok (Huffman.FastTable.ofCoded cs)
  | none => .error (Error.malformed .text offset which 21)

/-- 7.4.3.1.7 step 1: `k` four-bit prefix lengths (accumulated in reverse in `acc`). -/
def readRunLengths : Nat → List Nat → BitReader → Except Error (List Nat × BitReader)
  | 0, acc, br => .ok (acc.reverse, br)
  | k + 1, acc, br =>
    match br.readBits 4 with
    | .ok (v, br) => readRunLengths k (v :: acc) br
    | .error e => .error e

/-- Appends `count` copies of `len` to `acc`, unless that goes past `n` (`malformed`, `b` =
23, `a` = the excess). -/
def pushRun (n : Nat) (acc : Array Nat) (len count offset : Nat) : Except Error (Array Nat) :=
  if acc.size + count ≤ n then .ok (acc ++ Array.replicate count len)
  else .error (Error.malformed .text offset (acc.size + count - n) 23)

/-- 7.4.3.1.7 steps 3–5: the symbol ID code lengths of `n` symbols, decoded with the run-code
table `rt` (Table 32; module doc). Fuel: one iteration per length at least, so `n`
iterations suffice; running out of fuel cannot happen (`malformed`, `b` = 24). -/
def readSymLengths (rt : Huffman.FastTable) (n : Nat) :
    Nat → Array Nat → BitReader → Except Error (Array Nat × BitReader)
  | 0, acc, br =>
    if acc.size < n then .error (Error.malformed .text (br.bpos / 8) acc.size 24)
    else .ok (acc, br)
  | fuel + 1, acc, br =>
    if n ≤ acc.size then .ok (acc, br)
    else
      let off := br.bpos / 8
      match rt.decodeNoOOB br with
      | .error e => .error e
      | .ok (v, br) =>
        let c := v.toNat
        if c < 32 then readSymLengths rt n fuel (acc.push c) br
        else
          let (bits, base) := if c == 32 then (2, 3) else if c == 33 then (3, 3) else (7, 11)
          match br.readBits bits with
          | .error e => .error e
          | .ok (extra, br) =>
            let len : Except Error Nat := if c == 32 then
                match acc.back? with
                | some l => .ok l
                | none => .error (Error.malformed .text off 0 22)
              else .ok 0
            match len with
            | .error e => .error e
            | .ok len =>
              match pushRun n acc len (extra + base) off with
              | .ok acc => readSymLengths rt n fuel acc br
              | .error e => .error e

/-- 7.4.3.1.7: reads the symbol ID Huffman table of a region with `n` symbols at the byte
reader `r`; returns SBSYMCODES and the reader at the next byte boundary (step 6). -/
def readSymbolCodes (n : Nat) (r : Reader) : Except Error (Huffman.FastTable × Reader) := do
  let br := BitReader.ofReader r .text
  let (runLens, br) ← readRunLengths 35 [] br
  let rt ← indexTable runLens 0 r.pos
  let (lens, br) ← readSymLengths rt n n #[] br
  let br := br.alignToByte
  let st ← indexTable lens.toList 1 (br.bpos / 8)
  pure (st, br.toReader .text)

end TextSegment

/-- **Decodes a text region segment** (7.4.3; module doc) from its data `data` and what its
referred-to segments provide, in the order of reference: its region information and
SBREG. -/
def decodeTextSegment (L : Limits) (data : Reader) (referred : List Referred) :
    Except Error (RegionInfo × Bitmap) := do
  let (hd, r) ← parseTextRegionHeader data
  let n := Referred.numSymbols referred
  L.check .symbolsTotal n .text r.pos
  let symbols := Referred.symbols referred
  match hd.huffFlags with
  | none =>
    let (b, _) ← Text.decodeRegion L hd symbols (Spec.SymbolDict.ceilLog2 n) r
    pure (hd.region, b)
  | some hf =>
    Text.checkRegion L hd n r.pos
    let empty := Huffman.FastTable.ofCoded []
    let tb ← TextSegment.selectTables hf (Referred.tables referred) r.pos empty
    let (symCodes, r) ← TextSegment.readSymbolCodes n r
    let (b, _) ← Text.decodeRegionHuffman L hd symbols { tb with symCodes } r
    pure (hd.region, b)

end JBIG2
