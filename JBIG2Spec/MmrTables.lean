/-!
# MMR (T.6) code tables as data (Plan.md §4 C7, §5.2 "MMR"; T.88 6.2.6; ITU-T T.4/T.6)

The codes that T.88 6.2.6 takes from ITU-T T.6 (which takes them from T.4 §4.2), each as
a list of `(code bits, value)` with the first bit transmitted first:

* `modeCodes` — the two-dimensional coding modes (T.4 Table 4, T.6 Table 1): pass `P`
  (`0001`), horizontal `H` (`001`), vertical `V0` (`1`), `VR1`–`VR3` (`011`, `000011`,
  `0000011`), `VL1`–`VL3` (`010`, `000010`, `0000010`), the eight two-dimensional
  extension codes `0000001xxx` (uncompressed mode and the rest; JBIG2 never uses them) and
  `EOL` (`000000000001`, which JBIG2 uses only as the two halves of `EOFB`);
* `whiteTerminating`, `blackTerminating` — run lengths 0–63 (T.4 Table 2);
* `whiteMakeUp`, `blackMakeUp` — run lengths 64, 128, …, 1728 (T.4 Table 3a);
* `extendedMakeUp` — run lengths 1792, 1856, …, 2560, common to both colours (T.4
  Table 3b);
* `whiteCodes`, `blackCodes` — the three run tables of one colour together.

`PrefixFree t` says no code of `t` is a prefix of another; it is proved for the mode table
and for each colour's run table (`modeCodes_prefixFree`, `whiteCodes_prefixFree`,
`blackCodes_prefixFree`, by `decide +kernel`). Hence `lookup` — the first entry whose code
starts the bit list — is unambiguous: `lookup_of_mem` says a code followed by anything
decodes to its own value, which is what the round trip of C7 rests on. The value lists are
pinned too (`whiteTerminating_values`, …), so an encoder can find every run length.

**Sources.** The run-length tables are hayro-ccitt `src/tables.rs` (`WHITE_TERMINATING`,
`WHITE_MAKEUP`, `BLACK_TERMINATING`, `BLACK_MAKEUP`, `COMMON_MAKEUP`; Apache-2.0 OR MIT) at
`LaurenzV/hayro@82b252bc7431a7ba9e196620ae2a278d33e8905d`, transcribed by a script and
checked by that script against jbig2dec's two-level lookup tables (`jbig2_mmr_white_decode`
with 8 first-level bits, `jbig2_mmr_black_decode` with 7) at
`27817ffbb6aa4ba9d3ef4601538c1f83a74de5b9`: every code, followed by zeros, ones or a mixed
tail, decodes there to the same value and length. safe-pdf's CCITT decoder
(`Beneficial-AI-Foundation/safe-pdf@b43a667`, `SafePdf/Quarantine/CCITT.lean`) holds the
same codes as MuPDF lookup tables, not as code lists, so nothing was copied from it here.
The mode codes are those tested by jbig2dec `jbig2_decode_mmr_line` and hayro-ccitt
`decode_mode`. **Caveat:** neither T.4, T.6 nor T.88 was read (see `docs/standard.md` §1);
the table numbers above are the usual ones and should be re-checked against the text.
-/

namespace JBIG2.Spec.Mmr

/-- The `len` low bits of `code`, most significant first: the bit list of a code written
as a binary number of `len` digits. -/
def codeBits : (len code : Nat) → List Bool
  | 0, _ => []
  | len + 1, code => code.testBit len :: codeBits len code

/-- A code table from `(length, code, value)` triples. -/
def mkTable {α : Type} (l : List (Nat × Nat × α)) : List (List Bool × α) :=
  l.map fun (len, code, v) => (codeBits len code, v)

/-! ## Run lengths (T.4 Tables 2, 3a, 3b) -/

/-- White terminating codes: run lengths 0–63. -/
def whiteTerminating : List (List Bool × Nat) := mkTable [
  (8, 0b00110101, 0), (6, 0b000111, 1), (4, 0b0111, 2), (4, 0b1000, 3), (4, 0b1011, 4),
  (4, 0b1100, 5), (4, 0b1110, 6), (4, 0b1111, 7), (5, 0b10011, 8), (5, 0b10100, 9),
  (5, 0b00111, 10), (5, 0b01000, 11), (6, 0b001000, 12), (6, 0b000011, 13), (6, 0b110100, 14),
  (6, 0b110101, 15), (6, 0b101010, 16), (6, 0b101011, 17), (7, 0b0100111, 18),
  (7, 0b0001100, 19), (7, 0b0001000, 20), (7, 0b0010111, 21), (7, 0b0000011, 22),
  (7, 0b0000100, 23), (7, 0b0101000, 24), (7, 0b0101011, 25), (7, 0b0010011, 26),
  (7, 0b0100100, 27), (7, 0b0011000, 28), (8, 0b00000010, 29), (8, 0b00000011, 30),
  (8, 0b00011010, 31), (8, 0b00011011, 32), (8, 0b00010010, 33), (8, 0b00010011, 34),
  (8, 0b00010100, 35), (8, 0b00010101, 36), (8, 0b00010110, 37), (8, 0b00010111, 38),
  (8, 0b00101000, 39), (8, 0b00101001, 40), (8, 0b00101010, 41), (8, 0b00101011, 42),
  (8, 0b00101100, 43), (8, 0b00101101, 44), (8, 0b00000100, 45), (8, 0b00000101, 46),
  (8, 0b00001010, 47), (8, 0b00001011, 48), (8, 0b01010010, 49), (8, 0b01010011, 50),
  (8, 0b01010100, 51), (8, 0b01010101, 52), (8, 0b00100100, 53), (8, 0b00100101, 54),
  (8, 0b01011000, 55), (8, 0b01011001, 56), (8, 0b01011010, 57), (8, 0b01011011, 58),
  (8, 0b01001010, 59), (8, 0b01001011, 60), (8, 0b00110010, 61), (8, 0b00110011, 62),
  (8, 0b00110100, 63)]

/-- White make-up codes: run lengths 64–1728 in steps of 64. -/
def whiteMakeUp : List (List Bool × Nat) := mkTable [
  (5, 0b11011, 64), (5, 0b10010, 128), (6, 0b010111, 192), (7, 0b0110111, 256),
  (8, 0b00110110, 320), (8, 0b00110111, 384), (8, 0b01100100, 448), (8, 0b01100101, 512),
  (8, 0b01101000, 576), (8, 0b01100111, 640), (9, 0b011001100, 704), (9, 0b011001101, 768),
  (9, 0b011010010, 832), (9, 0b011010011, 896), (9, 0b011010100, 960), (9, 0b011010101, 1024),
  (9, 0b011010110, 1088), (9, 0b011010111, 1152), (9, 0b011011000, 1216),
  (9, 0b011011001, 1280), (9, 0b011011010, 1344), (9, 0b011011011, 1408),
  (9, 0b010011000, 1472), (9, 0b010011001, 1536), (9, 0b010011010, 1600), (6, 0b011000, 1664),
  (9, 0b010011011, 1728)]

/-- Black terminating codes: run lengths 0–63. -/
def blackTerminating : List (List Bool × Nat) := mkTable [
  (10, 0b0000110111, 0), (3, 0b010, 1), (2, 0b11, 2), (2, 0b10, 3), (3, 0b011, 4),
  (4, 0b0011, 5), (4, 0b0010, 6), (5, 0b00011, 7), (6, 0b000101, 8), (6, 0b000100, 9),
  (7, 0b0000100, 10), (7, 0b0000101, 11), (7, 0b0000111, 12), (8, 0b00000100, 13),
  (8, 0b00000111, 14), (9, 0b000011000, 15), (10, 0b0000010111, 16), (10, 0b0000011000, 17),
  (10, 0b0000001000, 18), (11, 0b00001100111, 19), (11, 0b00001101000, 20),
  (11, 0b00001101100, 21), (11, 0b00000110111, 22), (11, 0b00000101000, 23),
  (11, 0b00000010111, 24), (11, 0b00000011000, 25), (12, 0b000011001010, 26),
  (12, 0b000011001011, 27), (12, 0b000011001100, 28), (12, 0b000011001101, 29),
  (12, 0b000001101000, 30), (12, 0b000001101001, 31), (12, 0b000001101010, 32),
  (12, 0b000001101011, 33), (12, 0b000011010010, 34), (12, 0b000011010011, 35),
  (12, 0b000011010100, 36), (12, 0b000011010101, 37), (12, 0b000011010110, 38),
  (12, 0b000011010111, 39), (12, 0b000001101100, 40), (12, 0b000001101101, 41),
  (12, 0b000011011010, 42), (12, 0b000011011011, 43), (12, 0b000001010100, 44),
  (12, 0b000001010101, 45), (12, 0b000001010110, 46), (12, 0b000001010111, 47),
  (12, 0b000001100100, 48), (12, 0b000001100101, 49), (12, 0b000001010010, 50),
  (12, 0b000001010011, 51), (12, 0b000000100100, 52), (12, 0b000000110111, 53),
  (12, 0b000000111000, 54), (12, 0b000000100111, 55), (12, 0b000000101000, 56),
  (12, 0b000001011000, 57), (12, 0b000001011001, 58), (12, 0b000000101011, 59),
  (12, 0b000000101100, 60), (12, 0b000001011010, 61), (12, 0b000001100110, 62),
  (12, 0b000001100111, 63)]

/-- Black make-up codes: run lengths 64–1728 in steps of 64. -/
def blackMakeUp : List (List Bool × Nat) := mkTable [
  (10, 0b0000001111, 64), (12, 0b000011001000, 128), (12, 0b000011001001, 192),
  (12, 0b000001011011, 256), (12, 0b000000110011, 320), (12, 0b000000110100, 384),
  (12, 0b000000110101, 448), (13, 0b0000001101100, 512), (13, 0b0000001101101, 576),
  (13, 0b0000001001010, 640), (13, 0b0000001001011, 704), (13, 0b0000001001100, 768),
  (13, 0b0000001001101, 832), (13, 0b0000001110010, 896), (13, 0b0000001110011, 960),
  (13, 0b0000001110100, 1024), (13, 0b0000001110101, 1088), (13, 0b0000001110110, 1152),
  (13, 0b0000001110111, 1216), (13, 0b0000001010010, 1280), (13, 0b0000001010011, 1344),
  (13, 0b0000001010100, 1408), (13, 0b0000001010101, 1472), (13, 0b0000001011010, 1536),
  (13, 0b0000001011011, 1600), (13, 0b0000001100100, 1664), (13, 0b0000001100101, 1728)]

/-- Extended make-up codes, common to both colours: run lengths 1792–2560 in steps of 64. -/
def extendedMakeUp : List (List Bool × Nat) := mkTable [
  (11, 0b00000001000, 1792), (11, 0b00000001100, 1856), (11, 0b00000001101, 1920),
  (12, 0b000000010010, 1984), (12, 0b000000010011, 2048), (12, 0b000000010100, 2112),
  (12, 0b000000010101, 2176), (12, 0b000000010110, 2240), (12, 0b000000010111, 2304),
  (12, 0b000000011100, 2368), (12, 0b000000011101, 2432), (12, 0b000000011110, 2496),
  (12, 0b000000011111, 2560)]

/-- The run-length codes of one colour: terminating, make-up and extended make-up codes. A
run is coded as any number of make-up codes (values ≥ 64) followed by one terminating code
(value < 64); its length is the sum of the values. -/
def whiteCodes : List (List Bool × Nat) := whiteTerminating ++ whiteMakeUp ++ extendedMakeUp

/-- The black run-length codes (see `whiteCodes`). -/
def blackCodes : List (List Bool × Nat) := blackTerminating ++ blackMakeUp ++ extendedMakeUp

/-- The run-length codes of a colour (`true` = black). -/
def runCodes (black : Bool) : List (List Bool × Nat) := if black then blackCodes else whiteCodes

/-! ## Two-dimensional coding modes (T.4 Table 4, T.6 Table 1) -/

/-- A two-dimensional coding mode, or a code that is not one in JBIG2. -/
inductive Mode where
  /-- Pass mode `P`. -/
  | pass
  /-- Horizontal mode `H`: two run lengths follow. -/
  | horizontal
  /-- Vertical mode `V(d)`, `a1 = b1 + d` with `-3 ≤ d ≤ 3` (`VR` for `d > 0`, `VL` for
  `d < 0`). -/
  | vertical (d : Int)
  /-- Two-dimensional extension `0000001xxx` with `xxx = n` (T.4 4.2.2; `n = 7` is the
  uncompressed mode); not allowed in JBIG2. -/
  | extension (n : Nat)
  /-- End of line `000000000001`; JBIG2 has no end-of-line codes and uses it only inside
  `EOFB`. -/
  | eol
  deriving DecidableEq, Repr, Inhabited

/-- The mode codes. -/
def modeCodes : List (List Bool × Mode) := mkTable [
  (4, 0b0001, .pass), (3, 0b001, .horizontal), (1, 0b1, .vertical 0),
  (3, 0b011, .vertical 1), (6, 0b000011, .vertical 2), (7, 0b0000011, .vertical 3),
  (3, 0b010, .vertical (-1)), (6, 0b000010, .vertical (-2)), (7, 0b0000010, .vertical (-3)),
  (10, 0b0000001000, .extension 0), (10, 0b0000001001, .extension 1),
  (10, 0b0000001010, .extension 2), (10, 0b0000001011, .extension 3),
  (10, 0b0000001100, .extension 4), (10, 0b0000001101, .extension 5),
  (10, 0b0000001110, .extension 6), (10, 0b0000001111, .extension 7),
  (12, 0b000000000001, .eol)]

/-- `EOL` (`000000000001`). -/
def eolCode : List Bool := codeBits 12 1

/-- `EOFB`, the end-of-facsimile-block code of T.6 §2.4: two `EOL`s (24 bits,
`0x001001`). -/
def eofbCode : List Bool := eolCode ++ eolCode

/-! ## Prefix-freeness and lookup -/

/-- No code of the table is a prefix of another (in particular no code occurs twice). -/
def PrefixFree {α : Type} (t : List (List Bool × α)) : Prop :=
  t.Pairwise fun a b => ¬ a.1 <+: b.1 ∧ ¬ b.1 <+: a.1

/-- Prefix-freeness is decidable. -/
instance {α : Type} (t : List (List Bool × α)) : Decidable (PrefixFree t) := by
  unfold PrefixFree; infer_instance

/-- The mode table is prefix-free. -/
theorem modeCodes_prefixFree : PrefixFree modeCodes := by decide +kernel

/-- The white run-length table (terminating, make-up, extended make-up) is prefix-free. -/
theorem whiteCodes_prefixFree : PrefixFree whiteCodes := by decide +kernel

/-- The black run-length table (terminating, make-up, extended make-up) is prefix-free. -/
theorem blackCodes_prefixFree : PrefixFree blackCodes := by decide +kernel

/-- Both colours' run tables are prefix-free. -/
theorem runCodes_prefixFree (black : Bool) : PrefixFree (runCodes black) := by
  cases black
  · exact whiteCodes_prefixFree
  · exact blackCodes_prefixFree

/-- The terminating tables code the run lengths 0–63, in order. -/
theorem terminating_values :
    whiteTerminating.map Prod.snd = List.range 64 ∧
      blackTerminating.map Prod.snd = List.range 64 := by decide +kernel

/-- The make-up tables code the run lengths 64·(k+1) for k < 27, in order. -/
theorem makeUp_values :
    whiteMakeUp.map Prod.snd = (List.range 27).map (fun k => 64 * (k + 1)) ∧
      blackMakeUp.map Prod.snd = (List.range 27).map (fun k => 64 * (k + 1)) := by
  decide +kernel

/-- The extended make-up table codes the run lengths 64·(k+28) for k < 13, in order. -/
theorem extendedMakeUp_values :
    extendedMakeUp.map Prod.snd = (List.range 13).map (fun k => 64 * (k + 28)) := by
  decide +kernel

/-- Code lengths: every mode code has 1–12 bits, every run-length code 2–13 bits. -/
theorem code_lengths :
    (modeCodes.all fun e => 1 ≤ e.1.length && e.1.length ≤ 12) = true ∧
      (whiteCodes.all fun e => 2 ≤ e.1.length && e.1.length ≤ 13) = true ∧
      (blackCodes.all fun e => 2 ≤ e.1.length && e.1.length ≤ 13) = true := by
  decide +kernel

/-- The value of the first table entry whose code begins `bits`, and the bits after that
code; `none` when no code matches. -/
def lookup {α : Type} (t : List (List Bool × α)) (bits : List Bool) : Option (α × List Bool) :=
  t.findSome? fun e => if e.1 <+: bits then some (e.2, bits.drop e.1.length) else none

/-- Two prefixes of one list are prefixes of one another. -/
private theorem prefix_of_append {c c' rest : List Bool} (h : c' <+: c ++ rest) :
    c' <+: c ∨ c <+: c' :=
  List.prefix_or_prefix_of_prefix h (List.prefix_append c rest)

/-- **Unambiguous decoding**: in a prefix-free table, a code followed by any bits decodes
to its own value and leaves exactly those bits. -/
theorem lookup_of_mem {α : Type} {t : List (List Bool × α)} (ht : PrefixFree t)
    {c : List Bool} {v : α} (hm : (c, v) ∈ t) (rest : List Bool) :
    lookup t (c ++ rest) = some (v, rest) := by
  induction t with
  | nil => simp at hm
  | cons e t ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp ht
    simp only [lookup, List.findSome?_cons]
    rcases List.mem_cons.mp hm with h | h
    · subst h
      simp
    · have hne := hhead (c, v) h
      have hnp : ¬ e.1 <+: c ++ rest := by
        intro hp
        rcases prefix_of_append hp with h1 | h1
        · exact hne.1 h1
        · exact hne.2 h1
      simp only [hnp, ↓reduceIte]
      exact ih htail h

/-- `EOFB` is not a mode code followed by anything but `EOL` itself: the mode table reads
it as `EOL` followed by `EOL`. -/
theorem lookup_eofb (rest : List Bool) :
    lookup modeCodes (eofbCode ++ rest) = some (.eol, eolCode ++ rest) := by
  have h : ((eolCode, Mode.eol) : List Bool × Mode) ∈ modeCodes := by decide +kernel
  rw [eofbCode, List.append_assoc]
  exact lookup_of_mem modeCodes_prefixFree h _

end JBIG2.Spec.Mmr
