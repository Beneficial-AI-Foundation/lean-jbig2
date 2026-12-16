import JBIG2Spec.Huffman

/-!
# Spec: the fifteen standard Huffman tables (T.88 B.5, Tables B.1–B.15)

Plan.md §4 (C4: "each of the fifteen standard tables is a prefix code"), §5.2. The table
model, B.3 and B.4 are in `JBIG2Spec.Huffman`.

**Secondary sources only** (no T.88 text read; `docs/standard.md` §1). Every line was
cross-checked mechanically between three sources, at the commits pinned in `docs/standard.md`
§1.2: jbig2dec `jbig2_hufftab.c` (lines as `{PREFLEN, RANGELEN, RANGELOW}` with the lower,
upper and OOB lines last), SerenityOS `JBIG2Shared.cpp` (`standard_huffman_table_A … O`, lines
with their codes and a lower-range bit) and hayro-jbig2 `huffman_tables_generated.rs` (the
tables as decoding trees). Result: all 15 tables agree in every line (prefix length, range
length, low value, lower/upper/OOB role) and every code; no discrepancy. Representation
differences, none of which changes a decoded value:

* jbig2dec always lists a lower and an upper range line; where the standard has none it
  writes a dummy with `PREFLEN = 0` (B.1, B.2, B.4, B.11–B.14 lower; B.12, B.14 upper), which
  gets no code. SerenityOS and hayro omit them, and so do we.
* B.12's last line (`73 …`, `PREFLEN 8`, `RANGELEN 32`) is an ordinary line in jbig2dec's
  array (its formal upper line is a `PREFLEN = 0` dummy) and an unmarked line in SerenityOS and
  hayro. We mark it `upper`, like the corresponding lines of B.11 and B.13; normal and upper
  lines decode alike (`RANGELOW + HTOFFSET`).

Lines are in the order of the sources (SerenityOS quotes them in the order of the standard's
tables), which B.3 needs: codes of equal length are assigned in line order.

Checks in this file: for each table, `assignCodes` succeeds with a prefix code
(`tableBn_prefixCode`, by `decide +kernel`); the codes equal those SerenityOS lists
(`#guard`); HTOOB is set exactly for B.2, B.3, B.8, B.9, B.10; and `decode` is checked on every
line of every table (offset bits chosen at random, 0 and 2³² − 1 for the 32-bit lines, and a
truncated offset), against values computed independently from jbig2dec's arrays and
semantics, plus jbig2dec's own self-test stream `E9 CB F4 00` (tables B.4, B.2, B.2, B.1 →
8, 5, OOB, 8).
-/

namespace JBIG2.Spec.Huffman

/-- Table B.1, standard Huffman table A (HTOOB = 0). -/
def tableB1 : Table := [
  ⟨1, 4, 0, .normal⟩,
  ⟨2, 8, 16, .normal⟩,
  ⟨3, 16, 272, .normal⟩,
  ⟨3, 32, 65808, .upper⟩
]

/-- Table B.2, standard Huffman table B (HTOOB = 1). -/
def tableB2 : Table := [
  ⟨1, 0, 0, .normal⟩,
  ⟨2, 0, 1, .normal⟩,
  ⟨3, 0, 2, .normal⟩,
  ⟨4, 3, 3, .normal⟩,
  ⟨5, 6, 11, .normal⟩,
  ⟨6, 32, 75, .upper⟩,
  ⟨6, 0, 0, .oob⟩
]

/-- Table B.3, standard Huffman table C (HTOOB = 1). -/
def tableB3 : Table := [
  ⟨8, 8, (-256), .normal⟩,
  ⟨1, 0, 0, .normal⟩,
  ⟨2, 0, 1, .normal⟩,
  ⟨3, 0, 2, .normal⟩,
  ⟨4, 3, 3, .normal⟩,
  ⟨5, 6, 11, .normal⟩,
  ⟨8, 32, (-257), .lower⟩,
  ⟨7, 32, 75, .upper⟩,
  ⟨6, 0, 0, .oob⟩
]

/-- Table B.4, standard Huffman table D (HTOOB = 0). -/
def tableB4 : Table := [
  ⟨1, 0, 1, .normal⟩,
  ⟨2, 0, 2, .normal⟩,
  ⟨3, 0, 3, .normal⟩,
  ⟨4, 3, 4, .normal⟩,
  ⟨5, 6, 12, .normal⟩,
  ⟨5, 32, 76, .upper⟩
]

/-- Table B.5, standard Huffman table E (HTOOB = 0). -/
def tableB5 : Table := [
  ⟨7, 8, (-255), .normal⟩,
  ⟨1, 0, 1, .normal⟩,
  ⟨2, 0, 2, .normal⟩,
  ⟨3, 0, 3, .normal⟩,
  ⟨4, 3, 4, .normal⟩,
  ⟨5, 6, 12, .normal⟩,
  ⟨7, 32, (-256), .lower⟩,
  ⟨6, 32, 76, .upper⟩
]

/-- Table B.6, standard Huffman table F (HTOOB = 0). -/
def tableB6 : Table := [
  ⟨5, 10, (-2048), .normal⟩,
  ⟨4, 9, (-1024), .normal⟩,
  ⟨4, 8, (-512), .normal⟩,
  ⟨4, 7, (-256), .normal⟩,
  ⟨5, 6, (-128), .normal⟩,
  ⟨5, 5, (-64), .normal⟩,
  ⟨4, 5, (-32), .normal⟩,
  ⟨2, 7, 0, .normal⟩,
  ⟨3, 7, 128, .normal⟩,
  ⟨3, 8, 256, .normal⟩,
  ⟨4, 9, 512, .normal⟩,
  ⟨4, 10, 1024, .normal⟩,
  ⟨6, 32, (-2049), .lower⟩,
  ⟨6, 32, 2048, .upper⟩
]

/-- Table B.7, standard Huffman table G (HTOOB = 0). -/
def tableB7 : Table := [
  ⟨4, 9, (-1024), .normal⟩,
  ⟨3, 8, (-512), .normal⟩,
  ⟨4, 7, (-256), .normal⟩,
  ⟨5, 6, (-128), .normal⟩,
  ⟨5, 5, (-64), .normal⟩,
  ⟨4, 5, (-32), .normal⟩,
  ⟨4, 5, 0, .normal⟩,
  ⟨5, 5, 32, .normal⟩,
  ⟨5, 6, 64, .normal⟩,
  ⟨4, 7, 128, .normal⟩,
  ⟨3, 8, 256, .normal⟩,
  ⟨3, 9, 512, .normal⟩,
  ⟨3, 10, 1024, .normal⟩,
  ⟨5, 32, (-1025), .lower⟩,
  ⟨5, 32, 2048, .upper⟩
]

/-- Table B.8, standard Huffman table H (HTOOB = 1). -/
def tableB8 : Table := [
  ⟨8, 3, (-15), .normal⟩,
  ⟨9, 1, (-7), .normal⟩,
  ⟨8, 1, (-5), .normal⟩,
  ⟨9, 0, (-3), .normal⟩,
  ⟨7, 0, (-2), .normal⟩,
  ⟨4, 0, (-1), .normal⟩,
  ⟨2, 1, 0, .normal⟩,
  ⟨5, 0, 2, .normal⟩,
  ⟨6, 0, 3, .normal⟩,
  ⟨3, 4, 4, .normal⟩,
  ⟨6, 1, 20, .normal⟩,
  ⟨4, 4, 22, .normal⟩,
  ⟨4, 5, 38, .normal⟩,
  ⟨5, 6, 70, .normal⟩,
  ⟨5, 7, 134, .normal⟩,
  ⟨6, 7, 262, .normal⟩,
  ⟨7, 8, 390, .normal⟩,
  ⟨6, 10, 646, .normal⟩,
  ⟨9, 32, (-16), .lower⟩,
  ⟨9, 32, 1670, .upper⟩,
  ⟨2, 0, 0, .oob⟩
]

/-- Table B.9, standard Huffman table I (HTOOB = 1). -/
def tableB9 : Table := [
  ⟨8, 4, (-31), .normal⟩,
  ⟨9, 2, (-15), .normal⟩,
  ⟨8, 2, (-11), .normal⟩,
  ⟨9, 1, (-7), .normal⟩,
  ⟨7, 1, (-5), .normal⟩,
  ⟨4, 1, (-3), .normal⟩,
  ⟨3, 1, (-1), .normal⟩,
  ⟨3, 1, 1, .normal⟩,
  ⟨5, 1, 3, .normal⟩,
  ⟨6, 1, 5, .normal⟩,
  ⟨3, 5, 7, .normal⟩,
  ⟨6, 2, 39, .normal⟩,
  ⟨4, 5, 43, .normal⟩,
  ⟨4, 6, 75, .normal⟩,
  ⟨5, 7, 139, .normal⟩,
  ⟨5, 8, 267, .normal⟩,
  ⟨6, 8, 523, .normal⟩,
  ⟨7, 9, 779, .normal⟩,
  ⟨6, 11, 1291, .normal⟩,
  ⟨9, 32, (-32), .lower⟩,
  ⟨9, 32, 3339, .upper⟩,
  ⟨2, 0, 0, .oob⟩
]

/-- Table B.10, standard Huffman table J (HTOOB = 1). -/
def tableB10 : Table := [
  ⟨7, 4, (-21), .normal⟩,
  ⟨8, 0, (-5), .normal⟩,
  ⟨7, 0, (-4), .normal⟩,
  ⟨5, 0, (-3), .normal⟩,
  ⟨2, 2, (-2), .normal⟩,
  ⟨5, 0, 2, .normal⟩,
  ⟨6, 0, 3, .normal⟩,
  ⟨7, 0, 4, .normal⟩,
  ⟨8, 0, 5, .normal⟩,
  ⟨2, 6, 6, .normal⟩,
  ⟨5, 5, 70, .normal⟩,
  ⟨6, 5, 102, .normal⟩,
  ⟨6, 6, 134, .normal⟩,
  ⟨6, 7, 198, .normal⟩,
  ⟨6, 8, 326, .normal⟩,
  ⟨6, 9, 582, .normal⟩,
  ⟨6, 10, 1094, .normal⟩,
  ⟨7, 11, 2118, .normal⟩,
  ⟨8, 32, (-22), .lower⟩,
  ⟨8, 32, 4166, .upper⟩,
  ⟨2, 0, 0, .oob⟩
]

/-- Table B.11, standard Huffman table K (HTOOB = 0). -/
def tableB11 : Table := [
  ⟨1, 0, 1, .normal⟩,
  ⟨2, 1, 2, .normal⟩,
  ⟨4, 0, 4, .normal⟩,
  ⟨4, 1, 5, .normal⟩,
  ⟨5, 1, 7, .normal⟩,
  ⟨5, 2, 9, .normal⟩,
  ⟨6, 2, 13, .normal⟩,
  ⟨7, 2, 17, .normal⟩,
  ⟨7, 3, 21, .normal⟩,
  ⟨7, 4, 29, .normal⟩,
  ⟨7, 5, 45, .normal⟩,
  ⟨7, 6, 77, .normal⟩,
  ⟨7, 32, 141, .upper⟩
]

/-- Table B.12, standard Huffman table L (HTOOB = 0). -/
def tableB12 : Table := [
  ⟨1, 0, 1, .normal⟩,
  ⟨2, 0, 2, .normal⟩,
  ⟨3, 1, 3, .normal⟩,
  ⟨5, 0, 5, .normal⟩,
  ⟨5, 1, 6, .normal⟩,
  ⟨6, 1, 8, .normal⟩,
  ⟨7, 0, 10, .normal⟩,
  ⟨7, 1, 11, .normal⟩,
  ⟨7, 2, 13, .normal⟩,
  ⟨7, 3, 17, .normal⟩,
  ⟨7, 4, 25, .normal⟩,
  ⟨8, 5, 41, .normal⟩,
  ⟨8, 32, 73, .upper⟩
]

/-- Table B.13, standard Huffman table M (HTOOB = 0). -/
def tableB13 : Table := [
  ⟨1, 0, 1, .normal⟩,
  ⟨3, 0, 2, .normal⟩,
  ⟨4, 0, 3, .normal⟩,
  ⟨5, 0, 4, .normal⟩,
  ⟨4, 1, 5, .normal⟩,
  ⟨3, 3, 7, .normal⟩,
  ⟨6, 1, 15, .normal⟩,
  ⟨6, 2, 17, .normal⟩,
  ⟨6, 3, 21, .normal⟩,
  ⟨6, 4, 29, .normal⟩,
  ⟨6, 5, 45, .normal⟩,
  ⟨7, 6, 77, .normal⟩,
  ⟨7, 32, 141, .upper⟩
]

/-- Table B.14, standard Huffman table N (HTOOB = 0). -/
def tableB14 : Table := [
  ⟨3, 0, (-2), .normal⟩,
  ⟨3, 0, (-1), .normal⟩,
  ⟨1, 0, 0, .normal⟩,
  ⟨3, 0, 1, .normal⟩,
  ⟨3, 0, 2, .normal⟩
]

/-- Table B.15, standard Huffman table O (HTOOB = 0). -/
def tableB15 : Table := [
  ⟨7, 4, (-24), .normal⟩,
  ⟨6, 2, (-8), .normal⟩,
  ⟨5, 1, (-4), .normal⟩,
  ⟨4, 0, (-2), .normal⟩,
  ⟨3, 0, (-1), .normal⟩,
  ⟨1, 0, 0, .normal⟩,
  ⟨3, 0, 1, .normal⟩,
  ⟨4, 0, 2, .normal⟩,
  ⟨5, 1, 3, .normal⟩,
  ⟨6, 2, 5, .normal⟩,
  ⟨7, 4, 9, .normal⟩,
  ⟨7, 32, (-25), .lower⟩,
  ⟨7, 32, 25, .upper⟩
]

/-- The fifteen standard tables, B.1 first. -/
def standardTables : List Table :=
  [tableB1, tableB2, tableB3, tableB4, tableB5, tableB6, tableB7, tableB8, tableB9, tableB10, tableB11, tableB12, tableB13, tableB14, tableB15]

/-- The codes of table B.1 (`[]` if B.3 rejected it, which it does not). -/
def codedB1 : CodedTable := (assignCodes tableB1).getD []

/-- The codes of table B.2 (`[]` if B.3 rejected it, which it does not). -/
def codedB2 : CodedTable := (assignCodes tableB2).getD []

/-- The codes of table B.3 (`[]` if B.3 rejected it, which it does not). -/
def codedB3 : CodedTable := (assignCodes tableB3).getD []

/-- The codes of table B.4 (`[]` if B.3 rejected it, which it does not). -/
def codedB4 : CodedTable := (assignCodes tableB4).getD []

/-- The codes of table B.5 (`[]` if B.3 rejected it, which it does not). -/
def codedB5 : CodedTable := (assignCodes tableB5).getD []

/-- The codes of table B.6 (`[]` if B.3 rejected it, which it does not). -/
def codedB6 : CodedTable := (assignCodes tableB6).getD []

/-- The codes of table B.7 (`[]` if B.3 rejected it, which it does not). -/
def codedB7 : CodedTable := (assignCodes tableB7).getD []

/-- The codes of table B.8 (`[]` if B.3 rejected it, which it does not). -/
def codedB8 : CodedTable := (assignCodes tableB8).getD []

/-- The codes of table B.9 (`[]` if B.3 rejected it, which it does not). -/
def codedB9 : CodedTable := (assignCodes tableB9).getD []

/-- The codes of table B.10 (`[]` if B.3 rejected it, which it does not). -/
def codedB10 : CodedTable := (assignCodes tableB10).getD []

/-- The codes of table B.11 (`[]` if B.3 rejected it, which it does not). -/
def codedB11 : CodedTable := (assignCodes tableB11).getD []

/-- The codes of table B.12 (`[]` if B.3 rejected it, which it does not). -/
def codedB12 : CodedTable := (assignCodes tableB12).getD []

/-- The codes of table B.13 (`[]` if B.3 rejected it, which it does not). -/
def codedB13 : CodedTable := (assignCodes tableB13).getD []

/-- The codes of table B.14 (`[]` if B.3 rejected it, which it does not). -/
def codedB14 : CodedTable := (assignCodes tableB14).getD []

/-- The codes of table B.15 (`[]` if B.3 rejected it, which it does not). -/
def codedB15 : CodedTable := (assignCodes tableB15).getD []

/-! ## Each standard table is a prefix code -/

/-- Table B.1: B.3 accepts it and its codes are prefix-free. -/
theorem tableB1_prefixCode : ∃ cs, assignCodes tableB1 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.2: B.3 accepts it and its codes are prefix-free. -/
theorem tableB2_prefixCode : ∃ cs, assignCodes tableB2 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.3: B.3 accepts it and its codes are prefix-free. -/
theorem tableB3_prefixCode : ∃ cs, assignCodes tableB3 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.4: B.3 accepts it and its codes are prefix-free. -/
theorem tableB4_prefixCode : ∃ cs, assignCodes tableB4 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.5: B.3 accepts it and its codes are prefix-free. -/
theorem tableB5_prefixCode : ∃ cs, assignCodes tableB5 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.6: B.3 accepts it and its codes are prefix-free. -/
theorem tableB6_prefixCode : ∃ cs, assignCodes tableB6 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.7: B.3 accepts it and its codes are prefix-free. -/
theorem tableB7_prefixCode : ∃ cs, assignCodes tableB7 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.8: B.3 accepts it and its codes are prefix-free. -/
theorem tableB8_prefixCode : ∃ cs, assignCodes tableB8 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.9: B.3 accepts it and its codes are prefix-free. -/
theorem tableB9_prefixCode : ∃ cs, assignCodes tableB9 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.10: B.3 accepts it and its codes are prefix-free. -/
theorem tableB10_prefixCode : ∃ cs, assignCodes tableB10 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.11: B.3 accepts it and its codes are prefix-free. -/
theorem tableB11_prefixCode : ∃ cs, assignCodes tableB11 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.12: B.3 accepts it and its codes are prefix-free. -/
theorem tableB12_prefixCode : ∃ cs, assignCodes tableB12 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.13: B.3 accepts it and its codes are prefix-free. -/
theorem tableB13_prefixCode : ∃ cs, assignCodes tableB13 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.14: B.3 accepts it and its codes are prefix-free. -/
theorem tableB14_prefixCode : ∃ cs, assignCodes tableB14 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-- Table B.15: B.3 accepts it and its codes are prefix-free. -/
theorem tableB15_prefixCode : ∃ cs, assignCodes tableB15 = some cs ∧ PrefixFree cs :=
  (isPrefixCode_iff _).mp (by decide +kernel)

/-! ## Checks against the sources -/

-- HTOOB of the standard tables: B.2, B.3, B.8, B.9, B.10.
#guard standardTables.map htoob ==
  [false, true, true, false, false, false, false, true, true, true, false, false, false, false, false]

/-- `(length, value)` of each code, for comparison with SerenityOS's listed codes. -/
def codeNums (cs : CodedTable) : List (Nat × Nat) := cs.map fun e => (e.2.length, bitsToNat 0 e.2)

#guard codeNums codedB1 == [(1, 0), (2, 2), (3, 6), (3, 7)]
#guard codeNums codedB2 == [(1, 0), (2, 2), (3, 6), (4, 14), (5, 30), (6, 62), (6, 63)]
#guard codeNums codedB3 == [(8, 254), (1, 0), (2, 2), (3, 6), (4, 14), (5, 30), (8, 255), (7, 126), (6, 62)]
#guard codeNums codedB4 == [(1, 0), (2, 2), (3, 6), (4, 14), (5, 30), (5, 31)]
#guard codeNums codedB5 == [(7, 126), (1, 0), (2, 2), (3, 6), (4, 14), (5, 30), (7, 127), (6, 62)]
#guard codeNums codedB6 == [(5, 28), (4, 8), (4, 9), (4, 10), (5, 29), (5, 30), (4, 11), (2, 0), (3, 2), (3, 3), (4, 12), (4, 13), (6, 62), (6, 63)]
#guard codeNums codedB7 == [(4, 8), (3, 0), (4, 9), (5, 26), (5, 27), (4, 10), (4, 11), (5, 28), (5, 29), (4, 12), (3, 1), (3, 2), (3, 3), (5, 30), (5, 31)]
#guard codeNums codedB8 == [(8, 252), (9, 508), (8, 253), (9, 509), (7, 124), (4, 10), (2, 0), (5, 26), (6, 58), (3, 4), (6, 59), (4, 11), (4, 12), (5, 27), (5, 28), (6, 60), (7, 125), (6, 61), (9, 510), (9, 511), (2, 1)]
#guard codeNums codedB9 == [(8, 252), (9, 508), (8, 253), (9, 509), (7, 124), (4, 10), (3, 2), (3, 3), (5, 26), (6, 58), (3, 4), (6, 59), (4, 11), (4, 12), (5, 27), (5, 28), (6, 60), (7, 125), (6, 61), (9, 510), (9, 511), (2, 0)]
#guard codeNums codedB10 == [(7, 122), (8, 252), (7, 123), (5, 24), (2, 0), (5, 25), (6, 54), (7, 124), (8, 253), (2, 1), (5, 26), (6, 55), (6, 56), (6, 57), (6, 58), (6, 59), (6, 60), (7, 125), (8, 254), (8, 255), (2, 2)]
#guard codeNums codedB11 == [(1, 0), (2, 2), (4, 12), (4, 13), (5, 28), (5, 29), (6, 60), (7, 122), (7, 123), (7, 124), (7, 125), (7, 126), (7, 127)]
#guard codeNums codedB12 == [(1, 0), (2, 2), (3, 6), (5, 28), (5, 29), (6, 60), (7, 122), (7, 123), (7, 124), (7, 125), (7, 126), (8, 254), (8, 255)]
#guard codeNums codedB13 == [(1, 0), (3, 4), (4, 12), (5, 28), (4, 13), (3, 5), (6, 58), (6, 59), (6, 60), (6, 61), (6, 62), (7, 126), (7, 127)]
#guard codeNums codedB14 == [(3, 4), (3, 5), (1, 0), (3, 6), (3, 7)]
#guard codeNums codedB15 == [(7, 124), (6, 60), (5, 28), (4, 12), (3, 4), (1, 0), (3, 5), (4, 13), (5, 29), (6, 61), (7, 125), (7, 126), (7, 127)]

/-- A bit list from a string of `0`/`1` characters. -/
def bs (s : String) : List Bool := s.toList.map (· == '1')

/-! ### Decoding every line of every table (expected values from jbig2dec's arrays) -/

#guard decode codedB1 (bs "01000101") == some (some (8), bs "101")
#guard decode codedB1 (bs "0000") == none
#guard decode codedB1 (bs "1011010101101") == some (some (229), bs "101")
#guard decode codedB1 (bs "100000000") == none
#guard decode codedB1 (bs "1101111100111011110101") == some (some (64238), bs "101")
#guard decode codedB1 (bs "110000000000000000") == none
#guard decode codedB1 (bs "11100000000000000000000000000000000101") == some (some (65808), bs "101")
#guard decode codedB1 (bs "11111111111111111111111111111111111101") == some (some (4295033103), bs "101")
#guard decode codedB1 (bs "1110000000000000000000000000000000") == none
#guard decode codedB2 (bs "0101") == some (some (0), bs "101")
#guard decode codedB2 (bs "10101") == some (some (1), bs "101")
#guard decode codedB2 (bs "110101") == some (some (2), bs "101")
#guard decode codedB2 (bs "1110100101") == some (some (7), bs "101")
#guard decode codedB2 (bs "111000") == none
#guard decode codedB2 (bs "11110101011101") == some (some (54), bs "101")
#guard decode codedB2 (bs "1111000000") == none
#guard decode codedB2 (bs "11111000000000000000000000000000000000101") == some (some (75), bs "101")
#guard decode codedB2 (bs "11111011111111111111111111111111111111101") == some (some (4294967370), bs "101")
#guard decode codedB2 (bs "1111100000000000000000000000000000000") == none
#guard decode codedB2 (bs "111111101") == some (none, bs "101")
#guard decode codedB3 (bs "1111111011110111101") == some (some (-9), bs "101")
#guard decode codedB3 (bs "111111100000000") == none
#guard decode codedB3 (bs "0101") == some (some (0), bs "101")
#guard decode codedB3 (bs "10101") == some (some (1), bs "101")
#guard decode codedB3 (bs "110101") == some (some (2), bs "101")
#guard decode codedB3 (bs "1110000101") == some (some (3), bs "101")
#guard decode codedB3 (bs "111000") == none
#guard decode codedB3 (bs "11110001110101") == some (some (25), bs "101")
#guard decode codedB3 (bs "1111000000") == none
#guard decode codedB3 (bs "1111111100000000000000000000000000000000101") == some (some (-257), bs "101")
#guard decode codedB3 (bs "1111111111111111111111111111111111111111101") == some (some (-4294967552), bs "101")
#guard decode codedB3 (bs "111111110000000000000000000000000000000") == none
#guard decode codedB3 (bs "111111000000000000000000000000000000000101") == some (some (75), bs "101")
#guard decode codedB3 (bs "111111011111111111111111111111111111111101") == some (some (4294967370), bs "101")
#guard decode codedB3 (bs "11111100000000000000000000000000000000") == none
#guard decode codedB3 (bs "111110101") == some (none, bs "101")
#guard decode codedB4 (bs "0101") == some (some (1), bs "101")
#guard decode codedB4 (bs "10101") == some (some (2), bs "101")
#guard decode codedB4 (bs "110101") == some (some (3), bs "101")
#guard decode codedB4 (bs "1110010101") == some (some (6), bs "101")
#guard decode codedB4 (bs "111000") == none
#guard decode codedB4 (bs "11110011011101") == some (some (39), bs "101")
#guard decode codedB4 (bs "1111000000") == none
#guard decode codedB4 (bs "1111100000000000000000000000000000000101") == some (some (76), bs "101")
#guard decode codedB4 (bs "1111111111111111111111111111111111111101") == some (some (4294967371), bs "101")
#guard decode codedB4 (bs "111110000000000000000000000000000000") == none
#guard decode codedB5 (bs "111111011010000101") == some (some (-47), bs "101")
#guard decode codedB5 (bs "11111100000000") == none
#guard decode codedB5 (bs "0101") == some (some (1), bs "101")
#guard decode codedB5 (bs "10101") == some (some (2), bs "101")
#guard decode codedB5 (bs "110101") == some (some (3), bs "101")
#guard decode codedB5 (bs "1110010101") == some (some (6), bs "101")
#guard decode codedB5 (bs "111000") == none
#guard decode codedB5 (bs "11110000111101") == some (some (19), bs "101")
#guard decode codedB5 (bs "1111000000") == none
#guard decode codedB5 (bs "111111100000000000000000000000000000000101") == some (some (-256), bs "101")
#guard decode codedB5 (bs "111111111111111111111111111111111111111101") == some (some (-4294967551), bs "101")
#guard decode codedB5 (bs "11111110000000000000000000000000000000") == none
#guard decode codedB5 (bs "11111000000000000000000000000000000000101") == some (some (76), bs "101")
#guard decode codedB5 (bs "11111011111111111111111111111111111111101") == some (some (4294967371), bs "101")
#guard decode codedB5 (bs "1111100000000000000000000000000000000") == none
#guard decode codedB6 (bs "111001000000011101") == some (some (-1533), bs "101")
#guard decode codedB6 (bs "11100000000000") == none
#guard decode codedB6 (bs "1000101101101101") == some (some (-659), bs "101")
#guard decode codedB6 (bs "100000000000") == none
#guard decode codedB6 (bs "100110100011101") == some (some (-349), bs "101")
#guard decode codedB6 (bs "10010000000") == none
#guard decode codedB6 (bs "10100011000101") == some (some (-232), bs "101")
#guard decode codedB6 (bs "1010000000") == none
#guard decode codedB6 (bs "11101110100101") == some (some (-76), bs "101")
#guard decode codedB6 (bs "1110100000") == none
#guard decode codedB6 (bs "1111000101101") == some (some (-59), bs "101")
#guard decode codedB6 (bs "111100000") == none
#guard decode codedB6 (bs "101100001101") == some (some (-31), bs "101")
#guard decode codedB6 (bs "10110000") == none
#guard decode codedB6 (bs "001010100101") == some (some (84), bs "101")
#guard decode codedB6 (bs "00000000") == none
#guard decode codedB6 (bs "0101010001101") == some (some (209), bs "101")
#guard decode codedB6 (bs "010000000") == none
#guard decode codedB6 (bs "01111000110101") == some (some (454), bs "101")
#guard decode codedB6 (bs "0110000000") == none
#guard decode codedB6 (bs "1100100000100101") == some (some (772), bs "101")
#guard decode codedB6 (bs "110000000000") == none
#guard decode codedB6 (bs "11010001111010101") == some (some (1146), bs "101")
#guard decode codedB6 (bs "1101000000000") == none
#guard decode codedB6 (bs "11111000000000000000000000000000000000101") == some (some (-2049), bs "101")
#guard decode codedB6 (bs "11111011111111111111111111111111111111101") == some (some (-4294969344), bs "101")
#guard decode codedB6 (bs "1111100000000000000000000000000000000") == none
#guard decode codedB6 (bs "11111100000000000000000000000000000000101") == some (some (2048), bs "101")
#guard decode codedB6 (bs "11111111111111111111111111111111111111101") == some (some (4294969343), bs "101")
#guard decode codedB6 (bs "1111110000000000000000000000000000000") == none
#guard decode codedB7 (bs "1000011111111101") == some (some (-769), bs "101")
#guard decode codedB7 (bs "100000000000") == none
#guard decode codedB7 (bs "00011111111101") == some (some (-257), bs "101")
#guard decode codedB7 (bs "0000000000") == none
#guard decode codedB7 (bs "10011101100101") == some (some (-148), bs "101")
#guard decode codedB7 (bs "1001000000") == none
#guard decode codedB7 (bs "11010100101101") == some (some (-91), bs "101")
#guard decode codedB7 (bs "1101000000") == none
#guard decode codedB7 (bs "1101101101101") == some (some (-51), bs "101")
#guard decode codedB7 (bs "110110000") == none
#guard decode codedB7 (bs "101011010101") == some (some (-6), bs "101")
#guard decode codedB7 (bs "10100000") == none
#guard decode codedB7 (bs "101111000101") == some (some (24), bs "101")
#guard decode codedB7 (bs "10110000") == none
#guard decode codedB7 (bs "1110011000101") == some (some (56), bs "101")
#guard decode codedB7 (bs "111000000") == none
#guard decode codedB7 (bs "11101010010101") == some (some (82), bs "101")
#guard decode codedB7 (bs "1110100000") == none
#guard decode codedB7 (bs "11001110100101") == some (some (244), bs "101")
#guard decode codedB7 (bs "1100000000") == none
#guard decode codedB7 (bs "00100101100101") == some (some (300), bs "101")
#guard decode codedB7 (bs "0010000000") == none
#guard decode codedB7 (bs "010110001001101") == some (some (905), bs "101")
#guard decode codedB7 (bs "01000000000") == none
#guard decode codedB7 (bs "0110001111110101") == some (some (1150), bs "101")
#guard decode codedB7 (bs "011000000000") == none
#guard decode codedB7 (bs "1111000000000000000000000000000000000101") == some (some (-1025), bs "101")
#guard decode codedB7 (bs "1111011111111111111111111111111111111101") == some (some (-4294968320), bs "101")
#guard decode codedB7 (bs "111100000000000000000000000000000000") == none
#guard decode codedB7 (bs "1111100000000000000000000000000000000101") == some (some (2048), bs "101")
#guard decode codedB7 (bs "1111111111111111111111111111111111111101") == some (some (4294969343), bs "101")
#guard decode codedB7 (bs "111110000000000000000000000000000000") == none
#guard decode codedB8 (bs "11111100010101") == some (some (-13), bs "101")
#guard decode codedB8 (bs "1111110000") == none
#guard decode codedB8 (bs "1111111000101") == some (some (-7), bs "101")
#guard decode codedB8 (bs "111111100") == none
#guard decode codedB8 (bs "111111011101") == some (some (-4), bs "101")
#guard decode codedB8 (bs "11111101") == none
#guard decode codedB8 (bs "111111101101") == some (some (-3), bs "101")
#guard decode codedB8 (bs "1111100101") == some (some (-2), bs "101")
#guard decode codedB8 (bs "1010101") == some (some (-1), bs "101")
#guard decode codedB8 (bs "000101") == some (some (0), bs "101")
#guard decode codedB8 (bs "00") == none
#guard decode codedB8 (bs "11010101") == some (some (2), bs "101")
#guard decode codedB8 (bs "111010101") == some (some (3), bs "101")
#guard decode codedB8 (bs "1001100101") == some (some (16), bs "101")
#guard decode codedB8 (bs "100000") == none
#guard decode codedB8 (bs "1110110101") == some (some (20), bs "101")
#guard decode codedB8 (bs "111011") == none
#guard decode codedB8 (bs "10110000101") == some (some (22), bs "101")
#guard decode codedB8 (bs "1011000") == none
#guard decode codedB8 (bs "110010111101") == some (some (61), bs "101")
#guard decode codedB8 (bs "11000000") == none
#guard decode codedB8 (bs "11011100011101") == some (some (105), bs "101")
#guard decode codedB8 (bs "1101100000") == none
#guard decode codedB8 (bs "111001110100101") == some (some (250), bs "101")
#guard decode codedB8 (bs "11100000000") == none
#guard decode codedB8 (bs "1111001110000101") == some (some (374), bs "101")
#guard decode codedB8 (bs "111100000000") == none
#guard decode codedB8 (bs "111110101100110101") == some (some (492), bs "101")
#guard decode codedB8 (bs "11111010000000") == none
#guard decode codedB8 (bs "1111011010100010101") == some (some (1320), bs "101")
#guard decode codedB8 (bs "111101000000000") == none
#guard decode codedB8 (bs "11111111000000000000000000000000000000000101") == some (some (-16), bs "101")
#guard decode codedB8 (bs "11111111011111111111111111111111111111111101") == some (some (-4294967311), bs "101")
#guard decode codedB8 (bs "1111111100000000000000000000000000000000") == none
#guard decode codedB8 (bs "11111111100000000000000000000000000000000101") == some (some (1670), bs "101")
#guard decode codedB8 (bs "11111111111111111111111111111111111111111101") == some (some (4294968965), bs "101")
#guard decode codedB8 (bs "1111111110000000000000000000000000000000") == none
#guard decode codedB8 (bs "01101") == some (none, bs "101")
#guard decode codedB9 (bs "111111000000101") == some (some (-31), bs "101")
#guard decode codedB9 (bs "11111100000") == none
#guard decode codedB9 (bs "11111110010101") == some (some (-13), bs "101")
#guard decode codedB9 (bs "1111111000") == none
#guard decode codedB9 (bs "1111110111101") == some (some (-8), bs "101")
#guard decode codedB9 (bs "111111010") == none
#guard decode codedB9 (bs "1111111010101") == some (some (-7), bs "101")
#guard decode codedB9 (bs "111111101") == none
#guard decode codedB9 (bs "11111000101") == some (some (-5), bs "101")
#guard decode codedB9 (bs "1111100") == none
#guard decode codedB9 (bs "10100101") == some (some (-3), bs "101")
#guard decode codedB9 (bs "1010") == none
#guard decode codedB9 (bs "0100101") == some (some (-1), bs "101")
#guard decode codedB9 (bs "010") == none
#guard decode codedB9 (bs "0110101") == some (some (1), bs "101")
#guard decode codedB9 (bs "011") == none
#guard decode codedB9 (bs "110100101") == some (some (3), bs "101")
#guard decode codedB9 (bs "11010") == none
#guard decode codedB9 (bs "1110100101") == some (some (5), bs "101")
#guard decode codedB9 (bs "111010") == none
#guard decode codedB9 (bs "10011001101") == some (some (32), bs "101")
#guard decode codedB9 (bs "1000000") == none
#guard decode codedB9 (bs "11101101101") == some (some (40), bs "101")
#guard decode codedB9 (bs "1110110") == none
#guard decode codedB9 (bs "101100101101") == some (some (48), bs "101")
#guard decode codedB9 (bs "10110000") == none
#guard decode codedB9 (bs "1100111001101") == some (some (132), bs "101")
#guard decode codedB9 (bs "110000000") == none
#guard decode codedB9 (bs "110111100011101") == some (some (238), bs "101")
#guard decode codedB9 (bs "11011000000") == none
#guard decode codedB9 (bs "1110010001110101") == some (some (409), bs "101")
#guard decode codedB9 (bs "111000000000") == none
#guard decode codedB9 (bs "11110011000011101") == some (some (718), bs "101")
#guard decode codedB9 (bs "1111000000000") == none
#guard decode codedB9 (bs "1111101110011011101") == some (some (1190), bs "101")
#guard decode codedB9 (bs "111110100000000") == none
#guard decode codedB9 (bs "11110111000001000101") == some (some (2835), bs "101")
#guard decode codedB9 (bs "1111010000000000") == none
#guard decode codedB9 (bs "11111111000000000000000000000000000000000101") == some (some (-32), bs "101")
#guard decode codedB9 (bs "11111111011111111111111111111111111111111101") == some (some (-4294967327), bs "101")
#guard decode codedB9 (bs "1111111100000000000000000000000000000000") == none
#guard decode codedB9 (bs "11111111100000000000000000000000000000000101") == some (some (3339), bs "101")
#guard decode codedB9 (bs "11111111111111111111111111111111111111111101") == some (some (4294970634), bs "101")
#guard decode codedB9 (bs "1111111110000000000000000000000000000000") == none
#guard decode codedB9 (bs "00101") == some (none, bs "101")
#guard decode codedB10 (bs "11110101010101") == some (some (-11), bs "101")
#guard decode codedB10 (bs "1111010000") == none
#guard decode codedB10 (bs "11111100101") == some (some (-5), bs "101")
#guard decode codedB10 (bs "1111011101") == some (some (-4), bs "101")
#guard decode codedB10 (bs "11000101") == some (some (-3), bs "101")
#guard decode codedB10 (bs "0010101") == some (some (0), bs "101")
#guard decode codedB10 (bs "000") == none
#guard decode codedB10 (bs "11001101") == some (some (2), bs "101")
#guard decode codedB10 (bs "110110101") == some (some (3), bs "101")
#guard decode codedB10 (bs "1111100101") == some (some (4), bs "101")
#guard decode codedB10 (bs "11111101101") == some (some (5), bs "101")
#guard decode codedB10 (bs "01111000101") == some (some (62), bs "101")
#guard decode codedB10 (bs "0100000") == none
#guard decode codedB10 (bs "1101001101101") == some (some (83), bs "101")
#guard decode codedB10 (bs "110100000") == none
#guard decode codedB10 (bs "11011111001101") == some (some (127), bs "101")
#guard decode codedB10 (bs "1101110000") == none
#guard decode codedB10 (bs "111000000000101") == some (some (134), bs "101")
#guard decode codedB10 (bs "11100000000") == none
#guard decode codedB10 (bs "1110011101001101") == some (some (303), bs "101")
#guard decode codedB10 (bs "111001000000") == none
#guard decode codedB10 (bs "11101000010001101") == some (some (343), bs "101")
#guard decode codedB10 (bs "1110100000000") == none
#guard decode codedB10 (bs "111011111011110101") == some (some (1060), bs "101")
#guard decode codedB10 (bs "11101100000000") == none
#guard decode codedB10 (bs "1111000001110100101") == some (some (1210), bs "101")
#guard decode codedB10 (bs "111100000000000") == none
#guard decode codedB10 (bs "111110101110111010101") == some (some (3072), bs "101")
#guard decode codedB10 (bs "11111010000000000") == none
#guard decode codedB10 (bs "1111111000000000000000000000000000000000101") == some (some (-22), bs "101")
#guard decode codedB10 (bs "1111111011111111111111111111111111111111101") == some (some (-4294967317), bs "101")
#guard decode codedB10 (bs "111111100000000000000000000000000000000") == none
#guard decode codedB10 (bs "1111111100000000000000000000000000000000101") == some (some (4166), bs "101")
#guard decode codedB10 (bs "1111111111111111111111111111111111111111101") == some (some (4294971461), bs "101")
#guard decode codedB10 (bs "111111110000000000000000000000000000000") == none
#guard decode codedB10 (bs "10101") == some (none, bs "101")
#guard decode codedB11 (bs "0101") == some (some (1), bs "101")
#guard decode codedB11 (bs "101101") == some (some (3), bs "101")
#guard decode codedB11 (bs "10") == none
#guard decode codedB11 (bs "1100101") == some (some (4), bs "101")
#guard decode codedB11 (bs "11011101") == some (some (6), bs "101")
#guard decode codedB11 (bs "1101") == none
#guard decode codedB11 (bs "111001101") == some (some (8), bs "101")
#guard decode codedB11 (bs "11100") == none
#guard decode codedB11 (bs "1110111101") == some (some (12), bs "101")
#guard decode codedB11 (bs "111010") == none
#guard decode codedB11 (bs "11110011101") == some (some (16), bs "101")
#guard decode codedB11 (bs "1111000") == none
#guard decode codedB11 (bs "111101000101") == some (some (17), bs "101")
#guard decode codedB11 (bs "11110100") == none
#guard decode codedB11 (bs "1111011110101") == some (some (27), bs "101")
#guard decode codedB11 (bs "111101100") == none
#guard decode codedB11 (bs "11111001110101") == some (some (43), bs "101")
#guard decode codedB11 (bs "1111100000") == none
#guard decode codedB11 (bs "111110111000101") == some (some (69), bs "101")
#guard decode codedB11 (bs "11111010000") == none
#guard decode codedB11 (bs "1111110000101101") == some (some (82), bs "101")
#guard decode codedB11 (bs "111111000000") == none
#guard decode codedB11 (bs "111111100000000000000000000000000000000101") == some (some (141), bs "101")
#guard decode codedB11 (bs "111111111111111111111111111111111111111101") == some (some (4294967436), bs "101")
#guard decode codedB11 (bs "11111110000000000000000000000000000000") == none
#guard decode codedB12 (bs "0101") == some (some (1), bs "101")
#guard decode codedB12 (bs "10101") == some (some (2), bs "101")
#guard decode codedB12 (bs "1101101") == some (some (4), bs "101")
#guard decode codedB12 (bs "110") == none
#guard decode codedB12 (bs "11100101") == some (some (5), bs "101")
#guard decode codedB12 (bs "111010101") == some (some (6), bs "101")
#guard decode codedB12 (bs "11101") == none
#guard decode codedB12 (bs "1111000101") == some (some (8), bs "101")
#guard decode codedB12 (bs "111100") == none
#guard decode codedB12 (bs "1111010101") == some (some (10), bs "101")
#guard decode codedB12 (bs "11110111101") == some (some (12), bs "101")
#guard decode codedB12 (bs "1111011") == none
#guard decode codedB12 (bs "111110010101") == some (some (15), bs "101")
#guard decode codedB12 (bs "11111000") == none
#guard decode codedB12 (bs "1111101001101") == some (some (18), bs "101")
#guard decode codedB12 (bs "111110100") == none
#guard decode codedB12 (bs "11111100100101") == some (some (29), bs "101")
#guard decode codedB12 (bs "1111110000") == none
#guard decode codedB12 (bs "1111111011000101") == some (some (65), bs "101")
#guard decode codedB12 (bs "111111100000") == none
#guard decode codedB12 (bs "1111111100000000000000000000000000000000101") == some (some (73), bs "101")
#guard decode codedB12 (bs "1111111111111111111111111111111111111111101") == some (some (4294967368), bs "101")
#guard decode codedB12 (bs "111111110000000000000000000000000000000") == none
#guard decode codedB13 (bs "0101") == some (some (1), bs "101")
#guard decode codedB13 (bs "100101") == some (some (2), bs "101")
#guard decode codedB13 (bs "1100101") == some (some (3), bs "101")
#guard decode codedB13 (bs "11100101") == some (some (4), bs "101")
#guard decode codedB13 (bs "11010101") == some (some (5), bs "101")
#guard decode codedB13 (bs "1101") == none
#guard decode codedB13 (bs "101110101") == some (some (13), bs "101")
#guard decode codedB13 (bs "10100") == none
#guard decode codedB13 (bs "1110101101") == some (some (16), bs "101")
#guard decode codedB13 (bs "111010") == none
#guard decode codedB13 (bs "11101101101") == some (some (18), bs "101")
#guard decode codedB13 (bs "1110110") == none
#guard decode codedB13 (bs "111100001101") == some (some (22), bs "101")
#guard decode codedB13 (bs "11110000") == none
#guard decode codedB13 (bs "1111011101101") == some (some (42), bs "101")
#guard decode codedB13 (bs "111101000") == none
#guard decode codedB13 (bs "11111000110101") == some (some (51), bs "101")
#guard decode codedB13 (bs "1111100000") == none
#guard decode codedB13 (bs "1111110010001101") == some (some (94), bs "101")
#guard decode codedB13 (bs "111111000000") == none
#guard decode codedB13 (bs "111111100000000000000000000000000000000101") == some (some (141), bs "101")
#guard decode codedB13 (bs "111111111111111111111111111111111111111101") == some (some (4294967436), bs "101")
#guard decode codedB13 (bs "11111110000000000000000000000000000000") == none
#guard decode codedB14 (bs "100101") == some (some (-2), bs "101")
#guard decode codedB14 (bs "101101") == some (some (-1), bs "101")
#guard decode codedB14 (bs "0101") == some (some (0), bs "101")
#guard decode codedB14 (bs "110101") == some (some (1), bs "101")
#guard decode codedB14 (bs "111101") == some (some (2), bs "101")
#guard decode codedB15 (bs "11111000010101") == some (some (-22), bs "101")
#guard decode codedB15 (bs "1111100000") == none
#guard decode codedB15 (bs "11110000101") == some (some (-8), bs "101")
#guard decode codedB15 (bs "1111000") == none
#guard decode codedB15 (bs "111000101") == some (some (-4), bs "101")
#guard decode codedB15 (bs "11100") == none
#guard decode codedB15 (bs "1100101") == some (some (-2), bs "101")
#guard decode codedB15 (bs "100101") == some (some (-1), bs "101")
#guard decode codedB15 (bs "0101") == some (some (0), bs "101")
#guard decode codedB15 (bs "101101") == some (some (1), bs "101")
#guard decode codedB15 (bs "1101101") == some (some (2), bs "101")
#guard decode codedB15 (bs "111011101") == some (some (4), bs "101")
#guard decode codedB15 (bs "11101") == none
#guard decode codedB15 (bs "11110110101") == some (some (7), bs "101")
#guard decode codedB15 (bs "1111010") == none
#guard decode codedB15 (bs "11111010100101") == some (some (13), bs "101")
#guard decode codedB15 (bs "1111101000") == none
#guard decode codedB15 (bs "111111000000000000000000000000000000000101") == some (some (-25), bs "101")
#guard decode codedB15 (bs "111111011111111111111111111111111111111101") == some (some (-4294967320), bs "101")
#guard decode codedB15 (bs "11111100000000000000000000000000000000") == none
#guard decode codedB15 (bs "111111100000000000000000000000000000000101") == some (some (25), bs "101")
#guard decode codedB15 (bs "111111111111111111111111111111111111111101") == some (some (4294967320), bs "101")
#guard decode codedB15 (bs "11111110000000000000000000000000000000") == none

/-- Decodes one value per table in sequence. -/
def decodeSeq : List CodedTable → List Bool → Option (List (Option Int))
  | [], _ => some []
  | t :: ts, bits =>
    match decode t bits with
    | some (v, rest) => (decodeSeq ts rest).map (v :: ·)
    | none => none

-- jbig2dec's self-test (`jbig2_huffman.c`, `TEST`): `E9 CB F4 00` with B.4, B.2, B.2, B.1.
#guard decodeSeq [codedB4, codedB2, codedB2, codedB1]
    (bitsOf (ByteArray.mk #[0xE9, 0xCB, 0xF4, 0x00])) == some [some 8, some 5, none, some 8]

/-! ### Rejections by B.3 -/

-- Over-subscribed lengths (three codes of length 1) are rejected.
#guard assignCodes [⟨1, 0, 0, .normal⟩, ⟨1, 0, 1, .normal⟩, ⟨1, 0, 2, .normal⟩] == none
-- A prefix length above 255 (`maxPrefLen`, the largest 8-bit PREFLEN) is rejected; 33 and
-- 255 are accepted (task 4.5b).
#guard assignCodes [⟨1, 0, 0, .normal⟩, ⟨256, 0, 1, .normal⟩] == none
#guard (assignCodes [⟨1, 0, 0, .normal⟩, ⟨33, 0, 1, .normal⟩]).map (·.map (·.2.length)) == some [1, 33]
#guard (assignCodes [⟨1, 0, 0, .normal⟩, ⟨255, 0, 1, .normal⟩]).map (·.map (·.2.length)) == some [1, 255]
-- Lines with `PREFLEN = 0` get no code.
#guard (assignCodes [⟨0, 32, -1, .lower⟩, ⟨1, 0, 0, .normal⟩, ⟨1, 0, 1, .upper⟩]).map (·.length) == some 2
-- An incomplete code: an unused code is read to the end and fails.
#guard decode ((assignCodes [⟨1, 0, 0, .normal⟩, ⟨2, 0, 1, .normal⟩]).getD []) (bs "1111") == none

end JBIG2.Spec.Huffman
