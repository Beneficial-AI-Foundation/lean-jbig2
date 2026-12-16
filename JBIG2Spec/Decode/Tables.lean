import JBIG2.TextSegment
import JBIG2Spec.SymbolDictEquiv.Huffman

/-!
# Segment Huffman table selection (Plan.md §§4–5 C9 and C11, T.88 7.4.2.1.6,
7.4.3.1.6–7 and Annex B)

The specification selects lists of codes. A standard selector leaves the
reference index unchanged and a custom selector consumes one referred table.
The simulations preserve every error field even for invalid selectors or
missing references. The C9 certificates additionally require valid referred
codes. The text certificate accepts a symbol-ID table supplied after selection.
-/

namespace JBIG2.Spec

open JBIG2.Spec.Huffman (CodedTable)
open HuffmanEquiv (WellCoded)
open JBIG2.Huffman (FastTable)
open SymbolDictEquiv.HuffmanSource (TablesOK)

/-- B.1 through B.15 in selector order. As in the fast lookup, natural-number
subtraction maps index zero to the first entry. The standard selectors use
positive indices. -/
def standardCodes (n : Nat) : Option CodedTable :=
  Huffman.standardTables[n - 1]?.map fun t => (Huffman.assignCodes t).getD []

/-- A missing standard table reports the requested table number. -/
def standardTable (stage : Stage) (n offset : Nat) : Except Error CodedTable :=
  match standardCodes n with
  | some t => .ok t
  | none => .error (Error.malformed stage offset n 19)

/-- Select one table and return the next index in the list of referred codes. -/
def selectTable (stage : Stage) (tables : List CodedTable) (offset : Nat) (user : Bool)
    (std k : Nat) : Except Error (CodedTable × Nat) :=
  if user then
    match tables[k]? with
    | some t => .ok (t, k + 1)
    | none => .error (Error.malformed stage offset k 20)
  else do
    let t ← standardTable stage std offset
    pure (t, k)

/-- The four dictionary selectors in bitstream order (7.4.2.1.6). -/
def SymbolSegment.selectTables (fl : SymbolDictFlags) (tables : List CodedTable) (offset : Nat) :
    Except Error SymbolDict.HuffTables := do
  let sel := selectTable .symbolDict tables offset
  let (dh, k) ← sel (fl.huffDH == 3) (if fl.huffDH == 1 then 5 else 4) 0
  let (dw, k) ← sel (fl.huffDW == 3) (if fl.huffDW == 1 then 3 else 2) k
  let (bmSize, k) ← sel fl.huffBMSize 1 k
  let (aggInst, _) ← sel fl.huffAggInst 1 k
  pure { dh, dw, bmSize, aggInst }

/-- The eight text selectors (7.4.3.1.6), with a separate slot for SBSYMCODES. -/
def TextSegment.selectTables (hf : TextHuffFlags) (tables : List CodedTable) (offset : Nat)
    (symCodes : CodedTable) : Except Error Text.HuffTables := do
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

/-- The fast standard lookup keeps exactly the assigned codes. -/
theorem standardFast_eq (n : Nat) :
    (JBIG2.Huffman.standardFast n).map FastTable.codes = standardCodes n := by
  simp only [JBIG2.Huffman.standardFast, JBIG2.Huffman.standardFastTables, standardCodes,
    List.getElem?_toArray, List.getElem?_map, Option.map_map]
  rfl

/-- All successful standard lookups satisfy C4. -/
theorem standardFast_ok {n : Nat} {t : FastTable} (h : JBIG2.Huffman.standardFast n = some t) :
    WellCoded t.codes := by
  have eq := standardFast_eq n
  rw [h, standardCodes] at eq
  cases hs : Huffman.standardTables[n - 1]? with
  | none => rw [hs] at eq; cases eq
  | some l =>
    rw [hs] at eq
    simp only [Option.map_some, Option.some.injEq] at eq
    rw [eq]
    cases hc : Huffman.assignCodes l with
    | none => simp [WellCoded, Huffman.PrefixFree]
    | some cs => exact HuffmanEquiv.assignCodes_wellCoded hc

/-- Both error cases and the reference index agree for a single selector. -/
theorem selectTable_eq (s : Stage) (ts : List FastTable) (o : Nat) (u : Bool) (n k : Nat) :
    Except.map (fun a => (a.1.codes, a.2)) (JBIG2.selectTable s ts o u n k) =
      selectTable s (ts.map FastTable.codes) o u n k := by
  unfold JBIG2.selectTable selectTable
  split
  · rw [List.getElem?_map]
    cases ts[k]? <;> rfl
  · unfold JBIG2.standardTable standardTable
    rw [← standardFast_eq]
    cases JBIG2.Huffman.standardFast n <;> rfl

/-- Successful selection from well-coded references yields a well-coded table. -/
theorem selectTable_ok {s : Stage} {ts : List FastTable} {o : Nat} {u : Bool} {n k : Nat}
    {r : FastTable × Nat} (h : JBIG2.selectTable s ts o u n k = .ok r)
    (ht : ∀ t ∈ ts, WellCoded t.codes) : WellCoded r.1.codes := by
  unfold JBIG2.selectTable at h
  split at h
  · split at h
    · rename_i t he
      cases h
      exact ht t (List.mem_of_getElem? he)
    · cases h
  · unfold JBIG2.standardTable at h
    split at h
    · rename_i t he
      cases h
      exact standardFast_ok he
    · cases h

-- Thread the unconditional equality and the conditional C9 certificate together.
private def Selection {α β : Type} (ts : List FastTable) (f : α → β) (P : α → Prop)
    (fast : Except Error α) (spec : Except Error β) : Prop :=
  Except.map f fast = spec ∧
    ∀ a, fast = .ok a → (∀ t ∈ ts, WellCoded t.codes) → P a

private theorem step {α β : Type} {ts : List FastTable} {f : α → β} {P : α → Prop}
    {s : Stage} {o : Nat} {u : Bool} {n k : Nat}
    {fast : FastTable × Nat → Except Error α}
    {spec : CodedTable × Nat → Except Error β}
    (cont : ∀ t i, ((∀ v ∈ ts, WellCoded v.codes) → WellCoded t.codes) →
      Selection ts f P (fast (t, i)) (spec (t.codes, i))) :
    Selection ts f P (JBIG2.selectTable s ts o u n k >>= fast)
      (selectTable s (ts.map FastTable.codes) o u n k >>= spec) := by
  rw [← selectTable_eq]
  cases he : JBIG2.selectTable s ts o u n k with
  | error => exact ⟨rfl, fun _ h => by cases h⟩
  | ok r =>
    obtain ⟨t, i⟩ := r
    exact cont t i (selectTable_ok he)

private theorem dict_selection (fl : SymbolDictFlags) (ts : List FastTable) (o : Nat) :
    Selection ts JBIG2.SymbolDict.HuffTables.toSpec
      (fun tb => TablesOK tb ∧ WellCoded tb.bmSize.codes)
      (JBIG2.SymbolSegment.selectTables fl ts o)
      (SymbolSegment.selectTables fl (ts.map FastTable.codes) o) := by
  unfold JBIG2.SymbolSegment.selectTables SymbolSegment.selectTables
  apply step
  intro dh i hdh
  apply step
  intro dw j hdw
  apply step
  intro bm k hbm
  apply step
  intro agg _ hagg
  refine ⟨rfl, ?_⟩
  intro tb he ht
  cases he
  exact ⟨⟨hdh ht, hdw ht, hagg ht⟩, hbm ht⟩

/-- The dictionary selector preserves all four tables or the exact error. -/
theorem SymbolSegment.selectTables_eq (fl : SymbolDictFlags) (ts : List FastTable) (o : Nat) :
    Except.map JBIG2.SymbolDict.HuffTables.toSpec (JBIG2.SymbolSegment.selectTables fl ts o) =
      selectTables fl (ts.map FastTable.codes) o :=
  (dict_selection fl ts o).1

/-- C9 for the dictionary integer calls and the separate BMSIZE call. -/
theorem SymbolSegment.selectTables_ok {fl : SymbolDictFlags} {ts : List FastTable} {o : Nat}
    {tb : JBIG2.SymbolDict.HuffTables}
    (h : JBIG2.SymbolSegment.selectTables fl ts o = .ok tb)
    (ht : ∀ t ∈ ts, WellCoded t.codes) : TablesOK tb ∧ WellCoded tb.bmSize.codes :=
  (dict_selection fl ts o).2 tb h ht

private theorem text_selection (hf : TextHuffFlags) (ts : List FastTable)
    (o : Nat) (slot : FastTable) :
    Selection ts JBIG2.Text.HuffTables.toSpec
      (fun tb => ∀ ids : FastTable, WellCoded ids.codes →
        TextEquiv.RefinedHuffTablesOK { tb with symCodes := ids })
      (JBIG2.TextSegment.selectTables hf ts o slot)
      (TextSegment.selectTables hf (ts.map FastTable.codes) o slot.codes) := by
  unfold JBIG2.TextSegment.selectTables TextSegment.selectTables
  apply step
  intro fs i hfs
  apply step
  intro ds j hds
  apply step
  intro dt k hdt
  apply step
  intro rdw l hw
  apply step
  intro rdh m hh
  apply step
  intro rdx n hx
  apply step
  intro rdy p hy
  apply step
  intro rsize _ hs
  refine ⟨rfl, ?_⟩
  intro tb he ht ids hi
  cases he
  exact ⟨⟨hfs ht, hds ht, hdt ht, hw ht, hh ht, hx ht, hy ht, hi⟩, hs ht⟩

/-- The text selector preserves all eight tables, the ID slot and the exact error. -/
theorem TextSegment.selectTables_eq (hf : TextHuffFlags) (ts : List FastTable)
    (o : Nat) (slot : FastTable) :
    Except.map JBIG2.Text.HuffTables.toSpec (JBIG2.TextSegment.selectTables hf ts o slot) =
      selectTables hf (ts.map FastTable.codes) o slot.codes :=
  (text_selection hf ts o slot).1

/-- Install any well-coded ID table after selecting the other tables. The
placeholder has no validity requirement. The certificate includes RSIZE. -/
theorem TextSegment.selectTables_ok {hf : TextHuffFlags} {ts : List FastTable} {o : Nat}
    {slot : FastTable} {tb : JBIG2.Text.HuffTables}
    (h : JBIG2.TextSegment.selectTables hf ts o slot = .ok tb)
    (ht : ∀ t ∈ ts, WellCoded t.codes) {ids : FastTable} (hi : WellCoded ids.codes) :
    TextEquiv.RefinedHuffTablesOK { tb with symCodes := ids } :=
  (text_selection hf ts o slot).2 tb h ht ids hi

end JBIG2.Spec
