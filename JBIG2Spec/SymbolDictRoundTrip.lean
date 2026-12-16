import JBIG2Encode.SymbolDict
import JBIG2Spec.TextRoundTrip
import JBIG2.SymbolDict

/-!
# C9, inversion: arithmetic symbol dictionaries invert the reference encoder

Plan.md §4 (theorem C9, the round trip "spec decode ∘ encode" of symbol dictionaries), §5.2
"Symbol dictionaries and text regions", §5.3 (reference encoders); T.88 (08/2018) 6.5.5 (the
symbol dictionary decoding procedure), 6.5.10 (export flags), Annex A (integer procedures),
6.2 (generic regions), Annex E (MQ coder). Secondary-source caveat: see the module doc of
`JBIG2Spec/SymbolDict.lean`.

Headline: `symbolDict_roundTrip` — for every dictionary plan valid for the parameters
(`JBIG2.Encode.SymbolDict.Plan.valid`) with SDREFAGG = 0 (direct-coded symbols),
`Spec.SymbolDict.decodeArithFresh p (encodeArithBytes p plan) = some (result p plan)`: the
specification decodes the bytes of the reference encoder (`JBIG2Encode/SymbolDict.lean`) to the
plan's exported symbols, new symbols and sizes — any height classes (HCDH and DW of either
sign), any SDTEMPLATE and SDAT that `Spec.Generic.validate` accepts, input symbols, any export
subset. Beyond the ledger's scope, `symbolDict_roundTrip_noAggregate` also covers SDREFAGG = 1
dictionaries whose symbols are all one-instance refinements (REFAGGNINST = 1).

## Structure (as `TextRoundTrip`)

1. **Item level, any back end** (`decode_items`). If a relation `R : σ → List Item → Prop`
   serves the items (`Serves`: integers, symbol IDs, direct symbols, refinements and aggregates
   each answered with the item's value), then `Spec.SymbolDict.decode` returns `result p plan`
   from a state related to `items p plan ++ rest`, for every non-collective dictionary —
   **refinement and aggregate symbols included** (`symbolBitmap_items`, `classLoop_items`,
   `heightLoop_items`, and `exportLoop_items` for the export runs).
2. **Decision level, arithmetic back end** (`serves_arith`). The relation `Ready p`: every
   item is codable (`ItemOk`: integers in range, IDs below `2^SBSYMCODELEN`, direct symbols and
   one-instance refinements with valid parameters, well formed, of their size) and ONE combined
   context list `C` in the encoder's layout (refinement contexts `[0, R)`, the integers in
   `JBIG2.Text`'s layout at base `R`, the generic contexts at `genericBase p`, each slice
   `TextRoundTrip.SRel`-related to the specification's own list) from which the spec MQ
   decoder returns the decisions of the items. Integers and IDs as in `TextRoundTrip`
   (`run_slice` with C3's `iaxProc_follow`/`iaidProc_follow`), direct symbols by C6's
   decision-level `GenericRoundTrip.decode_encode` on their slice (`generic_encode_lt`),
   refinements by C8's `RefineRoundTrip.decode_encode` on theirs.
3. **C1** (`MQRoundTrip.roundTripFresh`) gives the hypothesis of 2 for `INITDEC` on the
   encoder's bytes from `contextsSize p` fresh contexts (`fresh_layout`).

## Not covered (what is missing for the rest)

* **Aggregate symbols (SDREFAGG = 1, REFAGGNINST ≥ 2), arithmetic**: the item level (1)
  covers them; missing is an aggregate case of `serves_arith`. It needs
  `TextRoundTrip.decode_items`/`serves_arith` with a relation that carries the dictionary's
  remaining decisions after the nested region (the text relation `TextRoundTrip.Ready` speaks
  of text items only, so the continuation — later integers, generic or refinement decisions —
  is lost); a `Ready` over "text items ++ a pair-list tail" would close it. Tested only.
* **Huffman** (`encodeHuffman`, collective bitmaps, B.1 export runs): tested only (`#guard`s).
* **The fast decoder** on the encoder's bytes: tested only (`#guard`s); its equivalence with
  the specification is task 5.8.
-/

namespace JBIG2.Spec.SymbolDictRoundTrip

open JBIG2.Spec.SymbolDict (Params Source Loop emptyClassLimit heightClassFuel exportRunLimit)
open JBIG2.Encode.SymbolDict
open JBIG2.IntDecode (IAxKind iaidOffset intContextsSize)
open JBIG2.Spec.IntCodeEquiv (IntCxs)
open JBIG2.Spec.MQ (State Contexts decodeMany)
open JBIG2.Spec.IntCode (Proc mqStep iaxProc iaidProc)
open JBIG2.Spec.TextRoundTrip (SRel Frame IntLayout run_slice decodeMany_slice)

/-! ## 1. Item level: any back end -/

section Items

variable {σ : Type}

/-- The relation `R` serves the items through `src`: from a state related to `it :: rest`
the source decodes `it`'s value and moves to a state related to `rest` (collective bitmaps
are not served: the item level covers non-collective dictionaries). -/
def Serves (src : Source σ) (R : σ → List Item → Prop) : Prop :=
  (∀ s t v rest, R s (.int t v :: rest) → ∃ s', src.int t s = some (v, s') ∧ R s' rest) ∧
  (∀ s v rest, R s (.id v :: rest) → ∃ s', src.symbolId s = some (v, s') ∧ R s' rest) ∧
  (∀ s w h b rest, R s (.gen w h b :: rest) →
    ∃ s', src.direct w h s = some (b, s') ∧ R s' rest) ∧
  (∀ s rp b rest, R s (.ref rp b :: rest) → ∃ s', src.refine rp s = some (b, s') ∧ R s' rest) ∧
  (∀ s tp tpl b rest, R s (.agg tp tpl b :: rest) →
    ∃ s', src.aggregate tp s = some (b, s') ∧ R s' rest)

/-- A served non-OOB integer through `Source.value`. -/
theorem value_of {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R) {s : σ}
    {t : IAxKind} {v : Int} {rest : List Item} (h : R s (.int t (some v) :: rest)) :
    ∃ s', src.value t s = some (v, s') ∧ R s' rest := by
  obtain ⟨s', h1, h2⟩ := hS.1 s t (some v) rest h
  exact ⟨s', by simp [Source.value, h1], h2⟩

/-- 6.5.8: a served symbol decodes to its bitmap. -/
theorem symbolBitmap_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} (hc : p.collective = false) {syms : List Spec.Bitmap} {w h : Nat} {sym : Sym}
    (hok : symOk p syms h sym = true) {s : σ} {rest : List Item}
    (hR : R s (symItems p syms w h sym ++ rest)) :
    ∃ s', SymbolDict.symbolBitmap p src w h syms s = some (sym.bitmap, s') ∧ R s' rest := by
  unfold SymbolDict.symbolBitmap
  unfold symItems at hR
  cases hp : p.refAgg with
  | false =>
    simp only [hp, hc, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      at hR ⊢
    exact hS.2.2.1 _ _ _ _ _ hR
  | true =>
    simp only [hp, ↓reduceIte] at hR ⊢
    cases hcod : sym.coding with
    | direct => simp [symOk, hp, hcod] at hok
    | refine id rdx rdy =>
      simp only [hcod, List.cons_append, List.nil_append] at hR
      have hid : id < syms.length := by
        simp only [symOk, hp, hcod, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.2.1.1.1.1
      obtain ⟨s1, e1, hR⟩ := value_of hS hR
      obtain ⟨s2, e2, hR⟩ := hS.2.1 _ _ _ hR
      obtain ⟨s3, e3, hR⟩ := value_of hS hR
      obtain ⟨s4, e4, hR⟩ := value_of hS hR
      obtain ⟨s5, e5, hR⟩ := hS.2.2.2.1 _ _ _ _ hR
      refine ⟨s5, ?_, hR⟩
      have hg : syms[id]? = some (syms.getD id emptyBitmap) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid]
      rw [e1]
      simp only [show ¬((1 : Int) ≤ 0) by decide, ↓reduceIte]
      unfold SymbolDict.refineOne
      rw [e2]; simp only
      rw [e3]; simp only
      rw [e4]; simp only
      rw [hg]; simp only
      exact e5
    | aggregate tpl =>
      simp only [hcod, List.cons_append, List.nil_append] at hR
      have h2 : 2 ≤ Encode.Text.count tpl.strips := by
        simp only [symOk, hp, hcod, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.2.1.1.1
      obtain ⟨s1, e1, hR⟩ := value_of hS hR
      obtain ⟨s2, e2, hR⟩ := hS.2.2.2.2 _ _ _ _ _ hR
      refine ⟨s2, ?_, hR⟩
      have n2 : ¬((Encode.Text.count tpl.strips : Int) = 1) := by omega
      have n0 : Encode.Text.count tpl.strips ≠ 0 := by omega
      simp [e1, n2, n0, e2]

/-- 6.5.5 step 4 c: the symbols of a class (each DW, then its bitmap over `prior ++ bs`),
then the closing OOB, are decoded by `classLoop` (`m` ≥ the number of symbols). -/
theorem classLoop_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} (hc : p.collective = false) {h : Nat} {prior : List Spec.Bitmap} :
    ∀ (ss : List Sym) (m : Nat) (symW : Int) (ws : List Nat) (bs : List Spec.Bitmap) (s : σ)
      (rest : List Item), ss.length ≤ m → symsOk p h (prior ++ bs) symW ss = true →
      R s (symsItems p h (prior ++ bs) symW ss ++ .int .iadw none :: rest) →
      ∃ s', SymbolDict.classLoop p src h prior m symW ws bs s =
        some (ws ++ ss.map (·.bitmap.width), bs ++ ss.map (·.bitmap), s') ∧ R s' rest
  | [], m, symW, ws, bs, s, rest, _, _, hR => by
    simp only [symsItems, List.nil_append] at hR
    obtain ⟨s1, e1, hR⟩ := hS.1 _ _ _ _ hR
    refine ⟨s1, ?_, hR⟩
    cases m <;> (unfold SymbolDict.classLoop; rw [e1]; simp)
  | sym :: ss, m, symW, ws, bs, s, rest, hm, hok, hR => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    simp only [symsOk, Bool.and_eq_true] at hok
    obtain ⟨⟨-, hsym⟩, hrest⟩ := hok
    simp only [symsItems, List.cons_append, List.append_assoc] at hR
    obtain ⟨s1, e1, hR⟩ := hS.1 _ _ _ _ hR
    obtain ⟨s2, e2, hR⟩ := symbolBitmap_items hS hc hsym hR
    obtain ⟨s3, e3, hR⟩ := classLoop_items hS hc ss m sym.bitmap.width (ws ++ [sym.bitmap.width])
      (bs ++ [sym.bitmap]) s2 rest (by simp at hm; omega) (by rw [← List.append_assoc]; exact hrest) hR
    refine ⟨s3, ?_, hR⟩
    have hw : symW + ((sym.bitmap.width : Int) - symW) = (sym.bitmap.width : Int) := by omega
    unfold SymbolDict.classLoop
    rw [e1]
    simp only [hw, show ¬((sym.bitmap.width : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    unfold SymbolDict.addSymbol
    simp only [hc, Bool.false_eq_true, ↓reduceIte, e2, Option.map_some]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e3
    rw [e3]
    simp

/-- 6.5.5 step 4: the height classes of a plan (none empty) are decoded by `heightLoop`,
appending their symbols and sizes. -/
theorem heightLoop_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} (hc : p.collective = false) :
    ∀ (cs : List HeightClass) (fuel empties : Nat) (st : Loop) (s : σ) (rest : List Item),
      cs.length < fuel →
      st.sizes.length + (classesSymbols cs).length = p.numNewSyms →
      classesOk p (p.inputSymbols ++ st.newSyms) st.hcHeight cs = true →
      R s (classesItems p (p.inputSymbols ++ st.newSyms) st.hcHeight cs ++ rest) →
      ∃ st' s', SymbolDict.heightLoop p src fuel empties st s = some (st', s') ∧
        st'.newSyms = st.newSyms ++ classesSymbols cs ∧
        st'.sizes = st.sizes ++ classesSizes cs ∧ R s' rest
  | [], fuel, empties, st, s, rest, _, hn, _, hR => by
    simp only [classesSymbols, List.flatMap_nil, List.length_nil, Nat.add_zero] at hn
    refine ⟨st, s, ?_, by simp [classesSymbols], by simp [classesSizes], by simpa [classesItems]
      using hR⟩
    cases fuel <;> (unfold SymbolDict.heightLoop; simp [hn])
  | c :: cs, fuel, empties, st, s, rest, hf, hn, hok, hR => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [classesOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      at hok
    obtain ⟨⟨⟨hne, -⟩, hsyms⟩, hok⟩ := hok
    obtain ⟨sym, ss, hss⟩ : ∃ sym ss, c.syms = sym :: ss := by
      cases e : c.syms with
      | nil => exact absurd e hne
      | cons a l => exact ⟨a, l, rfl⟩
    have hcol : collItems p c = [] := by simp [collItems, hc]
    simp only [classesItems, classItems, hcol, List.cons_append, List.append_assoc] at hR
    obtain ⟨s1, e1, hR⟩ := value_of hS hR
    obtain ⟨s2, e2, hR⟩ := classLoop_items hS hc c.syms (p.numNewSyms - st.sizes.length) 0 [] []
      s1 _ (by simp [classesSymbols, List.length_flatMap] at hn ⊢; omega)
      (by simpa using hsyms) (by simpa using hR)
    obtain ⟨st', s', e3, h1, h2, hR⟩ := heightLoop_items hS hc cs f empties
      (st.addClass c.height (c.syms.map (·.bitmap.width)) (c.syms.map (·.bitmap))) s2 rest
      (by simp at hf; omega)
      (by simp [Loop.addClass, classesSymbols, List.length_flatMap] at hn ⊢; omega)
      (by simpa [Loop.addClass] using hok)
      (by simpa [Loop.addClass] using hR)
    refine ⟨st', s', ?_, by simp [h1, Loop.addClass, classesSymbols],
      by simp [h2, Loop.addClass, classesSizes, Function.comp_def], hR⟩
    have hlt : ¬(p.numNewSyms ≤ st.sizes.length) := by
      simp [classesSymbols, List.length_flatMap, hss] at hn; omega
    have hh : SymbolDict.nextHeight st.hcHeight ((c.height : Int) - st.hcHeight) =
        some c.height := by
      unfold SymbolDict.nextHeight
      rw [show (st.hcHeight : Int) + ((c.height : Int) - st.hcHeight) = c.height by omega]
      simp
    unfold SymbolDict.heightLoop
    simp only [hlt, ↓reduceIte, e1, hh]
    simp only [List.nil_append] at e2
    rw [e2]
    simp only [SymbolDict.finishClass, hc, Bool.false_eq_true, ↓reduceIte, hss, List.map_cons]
    simp only [hss, List.map_cons] at e3
    exact e3

/-- The export items of runs. -/
def runItems (rs : List Nat) : List Item := rs.map fun (r : Nat) => .int .iaex (some (r : Int))

/-- 6.5.10: the runs `runsAux cur n fs` (a run of `n` flags `cur` so far, then `fs`) are
decoded by `exportLoop` into those flags, from EXINDEX `index` with
`index + n + |fs| = total`, `index < total` and enough fuel. -/
theorem exportLoop_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    (total : Nat) : ∀ (fs : List Bool) (cur : Bool) (n index : Nat) (acc : List Bool)
      (fuel : Nat) (s : σ) (rest : List Item),
      index + n + fs.length = total → index < total → fs.length < fuel →
      R s (runItems (runsAux cur n fs) ++ rest) →
      ∃ s', SymbolDict.exportLoop src total fuel index cur acc s =
        some (acc ++ List.replicate n cur ++ fs, s') ∧ R s' rest
  | [], cur, n, index, acc, fuel, s, rest, he, hlt, hf, hR => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [runsAux, runItems, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] at hR
    obtain ⟨s1, e1, hR⟩ := value_of hS hR
    refine ⟨s1, ?_, hR⟩
    simp only [List.length_nil, Nat.add_zero] at he
    unfold SymbolDict.exportLoop
    simp only [show ¬(total ≤ index) by omega, ↓reduceIte, e1, Int.toNat_natCast,
      show ¬((n : Int) < 0 ∨ total < index + n) by omega, List.append_nil]
    cases f <;> (unfold SymbolDict.exportLoop; simp [show total ≤ index + n by omega])
  | g :: fs, cur, n, index, acc, fuel, s, rest, he, hlt, hf, hR => by
    simp only [List.length_cons] at he hf
    by_cases hg : g = cur
    · subst hg
      simp only [runsAux, ↓reduceIte] at hR
      obtain ⟨s', e, hR⟩ := exportLoop_items hS total fs g (n + 1) index acc fuel s rest
        (by omega) hlt (by omega) hR
      refine ⟨s', ?_, hR⟩
      rw [e]
      simp [List.replicate_succ', List.append_assoc]
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp only [runsAux, hg, ↓reduceIte, runItems, List.map_cons, List.cons_append] at hR
      obtain ⟨s1, e1, hR⟩ := value_of hS hR
      obtain ⟨s2, e2, hR⟩ := exportLoop_items hS total fs (!cur) 1 (index + n)
        (acc ++ List.replicate n cur) f s1 rest (by omega) (by omega) (by omega) hR
      refine ⟨s2, ?_, hR⟩
      unfold SymbolDict.exportLoop
      simp only [show ¬(total ≤ index) by omega, ↓reduceIte, e1, Int.toNat_natCast,
        show ¬((n : Int) < 0 ∨ total < index + n) by omega]
      rw [e2]
      have : g = !cur := by cases g <;> cases cur <;> simp_all
      subst this
      simp [List.append_assoc]

/-- Non-empty classes: no more classes than symbols. -/
theorem classes_length_le {p : Params} : ∀ (cs : List HeightClass) (prior : List Spec.Bitmap)
    (prevH : Nat), classesOk p prior prevH cs = true → cs.length ≤ (classesSymbols cs).length
  | [], _, _, _ => by simp
  | c :: cs, prior, prevH, h => by
    simp only [classesOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    have := classes_length_le cs _ _ h.2
    have hne := h.1.1.1
    have : 0 < c.syms.length := List.length_pos_iff.mpr hne
    simp [classesSymbols, List.length_flatMap] at *
    omega

/-- **Item level, the dictionary.** If `R` serves the items through `src`, then for a
non-collective dictionary whose classes are decodable (`classesOk`), with SDNUMNEWSYMS new
symbols, one export flag per symbol and SDNUMEXSYMS exported ones, the procedure 6.5.5 returns
`result p plan` from a state related to the plan's items (followed by anything) — direct,
refinement and aggregate symbols alike. -/
theorem decode_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} {plan : Plan} (hc : p.collective = false)
    (hok : classesOk p p.inputSymbols 0 plan.classes = true)
    (hn : (newSymbols plan).length = p.numNewSyms)
    (hf : plan.exportFlags.length = p.total) (hx : (exported p plan).length = p.numExSyms)
    {s : σ} {rest : List Item} (hR : R s (items p plan ++ rest)) :
    ∃ s', SymbolDict.decode p src s = some (result p plan, s') ∧ R s' rest := by
  simp only [items, List.append_assoc] at hR
  obtain ⟨st', s1, e1, h1, h2, hR⟩ := heightLoop_items hS hc plan.classes
    (heightClassFuel p.numNewSyms) (emptyClassLimit p.numNewSyms) ⟨[], [], 0⟩ s _
    (by have := classes_length_le _ _ _ hok
        simp only [newSymbols] at hn
        unfold heightClassFuel
        omega)
    (by simpa [newSymbols] using hn) (by simpa using hok) (by simpa using hR)
  simp only [List.nil_append] at h1 h2
  have hex : ∃ s2, SymbolDict.exportLoop src p.total (exportRunLimit p.total) 0 false [] s1 =
      some (plan.exportFlags, s2) ∧ R s2 rest := by
    cases hfl : plan.exportFlags with
    | nil =>
      rw [hfl] at hf hR
      refine ⟨s1, ?_, by simpa [exportRuns] using hR⟩
      unfold SymbolDict.exportLoop
      simp [← hf, exportRunLimit]
    | cons g gs =>
      rw [hfl] at hf hR
      obtain ⟨s2, e, hR⟩ := exportLoop_items hS p.total (g :: gs) false 0 0 []
        (exportRunLimit p.total) s1 rest (by simp [← hf]) (by simp [← hf])
        (by simp [← hf, exportRunLimit]; omega)
        (by simpa [exportRuns, runItems] using hR)
      exact ⟨s2, by simpa using e, hR⟩
  obtain ⟨s2, e2, hR⟩ := hex
  refine ⟨s2, ?_, hR⟩
  unfold SymbolDict.decode
  rw [e1]
  simp only
  rw [e2]
  simp only
  have hx' : (SymbolDict.selectExported (p.inputSymbols ++ classesSymbols plan.classes)
      plan.exportFlags).length = p.numExSyms := hx
  simp [SymbolDict.finish, hx', result, h1, h2, exported, newSymbols]

end Items

/-! ## 2. Decision level: the arithmetic back end on one context list -/

/-! ### Generic contexts -/

/-- `Spec.Generic.validate` returns the template's offsets for the AT pixels. -/
theorem generic_validate_offsets {gp : Generic.Params} {t : Generic.Template}
    {offs : List (Int × Int)} (h : Generic.validate gp = some (t, offs)) :
    t.offsets gp.atPixels = some offs := by
  unfold Generic.validate at h
  split at h
  · cases h
  · split at h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨o, ho, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ho
    · cases h

/-- The contexts of one row of the generic encoder are below `2 ^ |offsets|`. -/
theorem generic_pixelPairs_lt (offs : List (Int × Int)) (skip : Option Spec.Bitmap)
    (b : Spec.Bitmap) (y : Nat) : ∀ (n x : Nat),
      ∀ q ∈ Encode.Generic.pixelPairs offs skip b y n x, q.1 < 2 ^ offs.length
  | 0, _, q, hq => by simp [Encode.Generic.pixelPairs] at hq
  | n + 1, x, q, hq => by
    unfold Encode.Generic.pixelPairs at hq
    split at hq
    · exact generic_pixelPairs_lt offs skip b y n (x + 1) q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Generic.contextOf_lt b x y offs
      · exact generic_pixelPairs_lt offs skip b y n (x + 1) q hq

/-- The contexts of the rows of the generic encoder are below the template's count. -/
theorem generic_rowPairs_lt (t : Generic.Template) (offs : List (Int × Int))
    (hl : offs.length = t.bits) (tpgdon : Bool) (skip : Option Spec.Bitmap) (w : Nat)
    (b : Spec.Bitmap) : ∀ (n y : Nat) (ltp : Bool),
      ∀ q ∈ Encode.Generic.rowPairs t offs tpgdon skip w b n y ltp, q.1 < t.contextCount
  | 0, _, _, q, hq => by simp [Encode.Generic.rowPairs] at hq
  | n + 1, y, ltp, q, hq => by
    simp only [Encode.Generic.rowPairs, List.mem_append] at hq
    rcases hq with hq | hq | hq
    · split at hq
      · simp only [List.mem_singleton] at hq
        subst hq
        exact Generic.sltpContext_lt t
      · simp at hq
    · have key : ∀ (c : Bool), q ∈ (if c = true then [] else
          Encode.Generic.pixelPairs offs skip b y w 0) →
          q ∈ Encode.Generic.pixelPairs offs skip b y w 0 := by
        intro c h; cases c <;> simp_all
      have hq' := key _ hq
      have := generic_pixelPairs_lt offs skip b y w 0 q hq'
      rw [hl] at this
      exact this
    · exact generic_rowPairs_lt t offs hl tpgdon skip w b n (y + 1) _ q hq

/-- Every context of the reference generic encoder is below `Spec.Generic.contextCount`. -/
theorem generic_encode_lt (gp : Generic.Params) (b : Spec.Bitmap) :
    ∀ q ∈ Encode.Generic.encode gp b, q.1 < Generic.contextCount gp := by
  intro q hq
  unfold Encode.Generic.encode at hq
  split at hq
  · simp at hq
  · rename_i t offs hv
    simp only [Generic.contextCount, hv]
    exact generic_rowPairs_lt t offs (Generic.offsets_length (generic_validate_offsets hv))
      gp.tpgdon gp.skip gp.width b gp.height 0 false q hq

/-- The generic contexts of a symbol are the dictionary's (independent of the size). -/
theorem generic_contextCount (p : Params) (w h : Nat) :
    Generic.contextCount (SymbolDict.genericParams p w h) = SymbolDict.genericContextCount p :=
  rfl

/-! ### The arithmetic back end serves the items -/

/-- An item the arithmetic back end serves (aggregates and collective bitmaps are not covered
here): a codable integer, a symbol ID below `2^SBSYMCODELEN`, a direct symbol or a refinement
region with valid parameters, well formed, of its size (refinement contexts below `R`). -/
def ItemOk (p : Params) : Item → Prop
  | .int _ v => IntCodeRoundTrip.IAxInRange v
  | .id v => v < 2 ^ p.codeLen
  | .gen w h b => (Generic.validate (SymbolDict.genericParams p w h)).isSome ∧ b.WF ∧
      b.width = w ∧ b.height = h
  | .ref rp b => (Refine.validate rp).isSome ∧ b.WF ∧ b.width = rp.width ∧
      b.height = rp.height ∧ Refine.contextCount rp ≤ refineBase p
  | .agg _ _ _ => False
  | .coll _ _ _ => False

/-- **The decision-level relation.** Every item is served, and some combined list `C` in the
encoder's layout holds the refinement contexts (`[0, R)`), the integer contexts (base `R`) and
the generic contexts (at `genericBase p`), from which the spec MQ decoder returns exactly the
decisions the encoder wrote for the items. -/
def Ready (p : Params) (st : SymbolDict.ArithState) (its : List Item) : Prop :=
  (∀ it ∈ its, ItemOk p it) ∧ ∃ C, SRel C 0 (refineBase p) st.gr ∧
    IntLayout (refineBase p) p.codeLen C st.ints ∧
    SRel C (genericBase p) (SymbolDict.genericContextCount p) st.gb ∧
    (decodeMany st.mq C ((its.flatMap (itemPairs p)).map (·.1))).1 =
      (its.flatMap (itemPairs p)).map (·.2)

private theorem h512 : IntDecode.iaxContexts = 512 := rfl

/-- The integer slices end before the generic contexts. -/
private theorem iaid_end (p : Params) :
    refineBase p + iaidOffset + 2 ^ p.codeLen ≤ genericBase p := by
  simp [genericBase, intContextsSize]; omega

/-- **The arithmetic back end serves the encoder's items** (C3, C6 and C8 at the decision
level on their slices of one context list, one MQ stream). -/
theorem serves_arith (p : Params) : Serves (SymbolDict.arithSource p) (Ready p) := by
  have hie := iaid_end p
  have hgl : genericBase p = refineBase p + intContextsSize p.codeLen := rfl
  have hic : intContextsSize p.codeLen = iaidOffset + 2 ^ p.codeLen := rfl
  generalize hm : 2 ^ p.codeLen = m at hie hic
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st t v rest ⟨hok, C, hg, hl, hgb, hdec⟩
    have hv : IntCodeRoundTrip.IAxInRange v := hok _ (List.mem_cons_self ..)
    simp only [List.flatMap_cons] at hdec
    obtain ⟨h1, h2, -⟩ := GenericRoundTrip.decodeMany_split _ _ _ _ hdec
    have hf := IntCodeRoundTrip.iaxProc_follow v hv
    have hfst : (itemPairs p (.int t v)).map (·.1) =
        ((iaxProc.label (Encode.IntCode.iaxBits v)).map (·.1)).map
          ((refineBase p + t.offset) + ·) := by
      simp [itemPairs, Encode.Text.itemPairs, Encode.IntCode.encodeIAx, List.map_map,
        Function.comp_def]
    have hsnd : (itemPairs p (.int t v)).map (·.2) = Encode.IntCode.iaxBits v := by
      have := IntCodeRoundTrip.label_snd_exact _ _ _ hf
      simpa [itemPairs, Encode.Text.itemPairs, Encode.IntCode.encodeIAx, List.map_map,
        Function.comp_def] using this
    rw [hfst] at h1 h2
    rw [hsnd] at h1
    obtain ⟨L', hrun, hrel, hfr⟩ := run_slice iaxProc 512 (refineBase p + t.offset)
      IntCode.iaxProc_asks _ v hf st.mq C (st.ints.iax t) (hl.1 t) h1
    generalize decodeMany st.mq C (((iaxProc.label (Encode.IntCode.iaxBits v)).map (·.1)).map
      ((refineBase p + t.offset) + ·)) = D at h2 hrun hrel hfr
    have ht := IAxKind.offset_add_le t
    rw [h512] at ht
    refine ⟨{ st with
              mq := D.2.1
              ints := { st.ints with iax := fun u => if u = t then L' else st.ints.iax u } },
      ?_, ?_⟩
    · simp only [SymbolDict.arithSource, IntCodeEquiv.specCall, IntCodeEquiv.spec_decodeIAx_eq,
        hrun]
    · refine ⟨fun it hit => hok it (List.mem_cons_of_mem _ hit), _,
        hg.frame hfr (by omega), ⟨fun u => ?_, ?_⟩, hgb.frame hfr (by omega), h2⟩
      · by_cases e : u = t
        · subst e; simpa using hrel
        · simp only [e, ↓reduceIte]
          refine (hl.1 u).frame hfr ?_
          have := IAxKind.offset_disjoint t u (Ne.symm e)
          rw [h512] at this
          omega
      · refine hl.2.frame hfr ?_
        omega
  · intro st v rest ⟨hok, C, hg, hl, hgb, hdec⟩
    have hv : v < 2 ^ p.codeLen := hok _ (List.mem_cons_self ..)
    simp only [List.flatMap_cons] at hdec
    obtain ⟨h1, h2, -⟩ := GenericRoundTrip.decodeMany_split _ _ _ _ hdec
    have hf := IntCodeRoundTrip.iaidProc_follow p.codeLen v hv
    have hfst : (itemPairs p (.id v)).map (·.1) =
        (((iaidProc p.codeLen).label (Encode.IntCode.iaidBits p.codeLen v)).map (·.1)).map
          ((refineBase p + iaidOffset) + ·) := by
      simp [itemPairs, Encode.Text.itemPairs, Encode.IntCode.encodeIAID, List.map_map,
        Function.comp_def]
    have hsnd : (itemPairs p (.id v)).map (·.2) = Encode.IntCode.iaidBits p.codeLen v := by
      have := IntCodeRoundTrip.label_snd_exact _ _ _ hf
      simpa [itemPairs, Encode.Text.itemPairs, Encode.IntCode.encodeIAID, List.map_map,
        Function.comp_def] using this
    rw [hfst] at h1 h2
    rw [hsnd] at h1
    obtain ⟨L', hrun, hrel, hfr⟩ := run_slice (iaidProc p.codeLen) (2 ^ p.codeLen)
      (refineBase p + iaidOffset) (IntCode.iaidProc_asks p.codeLen) _ v hf st.mq C st.ints.iaid
      hl.2 h1
    generalize decodeMany st.mq C ((((iaidProc p.codeLen).label
      (Encode.IntCode.iaidBits p.codeLen v)).map (·.1)).map ((refineBase p + iaidOffset) + ·)) = D
      at h2 hrun hrel hfr
    refine ⟨{ st with mq := D.2.1, ints := { st.ints with iaid := L' } }, ?_, ?_⟩
    · simp only [SymbolDict.arithSource, IntCodeEquiv.spec_decodeIAID_eq, hrun]
    · refine ⟨fun it hit => hok it (List.mem_cons_of_mem _ hit), _,
        hg.frame hfr (by omega), ⟨fun u => ?_, hrel⟩, hgb.frame hfr (by omega), h2⟩
      refine (hl.1 u).frame hfr ?_
      have := IAxKind.offset_add_le u
      rw [h512] at this
      omega
  · intro st w h b rest ⟨hok, C, hg, hl, hgb, hdec⟩
    obtain ⟨hv, hb, hw, hh⟩ := hok _ (List.mem_cons_self ..)
    simp only [List.flatMap_cons] at hdec
    obtain ⟨h1, h2, -⟩ := GenericRoundTrip.decodeMany_split _ _ _ _ hdec
    have hks : ∀ k ∈ (Encode.Generic.encode (SymbolDict.genericParams p w h) b).map (·.1),
        k < SymbolDict.genericContextCount p := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
      rw [← generic_contextCount p w h]
      exact generic_encode_lt _ b q hq
    have hshift : (itemPairs p (.gen w h b)).map (·.1) =
        ((Encode.Generic.encode (SymbolDict.genericParams p w h) b).map (·.1)).map
          (genericBase p + ·) := by
      simp [itemPairs, List.map_map, Function.comp_def]
    have hsnd : (itemPairs p (.gen w h b)).map (·.2) =
        (Encode.Generic.encode (SymbolDict.genericParams p w h) b).map (·.2) := by
      simp [itemPairs, List.map_map, Function.comp_def]
    rw [hshift] at h1 h2
    rw [hsnd] at h1
    obtain ⟨i1, i2, i3, i4⟩ := decodeMany_slice _ hks st.mq C st.gb hgb
    rw [i1] at h1
    have hd := GenericRoundTrip.decode_encode hv hb hw hh
      (GenericRoundTrip.skipZero_none rfl b) st.mq st.gb h1
    rw [i2] at h2
    refine ⟨{ st with
      mq := (decodeMany st.mq st.gb
        ((Encode.Generic.encode (SymbolDict.genericParams p w h) b).map (·.1))).2.1,
      gb := (decodeMany st.mq st.gb
        ((Encode.Generic.encode (SymbolDict.genericParams p w h) b).map (·.1))).2.2 }, ?_, ?_⟩
    · simp only [SymbolDict.arithSource, hd, Option.map_some]
    · refine ⟨fun it hit => hok it (List.mem_cons_of_mem _ hit), _,
        hg.frame i4 (by omega), ⟨fun u => (hl.1 u).frame i4 ?_, hl.2.frame i4 (by omega)⟩, i3,
        h2⟩
      have := IAxKind.offset_add_le u
      rw [h512] at this
      omega
  · intro st rp b rest ⟨hok, C, hg, hl, hgb, hdec⟩
    obtain ⟨hv, hb, hw, hh, hcc⟩ := hok _ (List.mem_cons_self ..)
    obtain ⟨⟨t, offs⟩, hvt⟩ := Option.isSome_iff_exists.mp hv
    simp only [List.flatMap_cons] at hdec
    obtain ⟨h1, h2, -⟩ := GenericRoundTrip.decodeMany_split _ _ _ _ hdec
    simp only [itemPairs] at h1 h2
    have hks : ∀ k ∈ (Encode.Refine.encode rp b).map (·.1), k < refineBase p := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
      exact Nat.lt_of_lt_of_le (TextRoundTrip.encode_lt hvt b q hq) hcc
    obtain ⟨i1, i2, i3, i4⟩ := decodeMany_slice (off := 0) _ hks st.mq C st.gr hg
    have hz : ((Encode.Refine.encode rp b).map (·.1)).map (0 + ·) =
        (Encode.Refine.encode rp b).map (·.1) := by simp
    rw [hz] at i1 i2 i3 i4
    rw [i1] at h1
    have hd := RefineRoundTrip.decode_encode hv hb hw hh st.mq st.gr h1
    rw [i2] at h2
    refine ⟨{ st with mq := (decodeMany st.mq st.gr ((Encode.Refine.encode rp b).map (·.1))).2.1,
                      gr := (decodeMany st.mq st.gr ((Encode.Refine.encode rp b).map (·.1))).2.2 },
      ?_, ?_⟩
    · simp only [SymbolDict.arithSource, hd, Option.map_some]
    · refine ⟨fun it hit => hok it (List.mem_cons_of_mem _ hit), _, i3,
        ⟨fun u => (hl.1 u).frame i4 (by omega), hl.2.frame i4 (by omega)⟩,
        hgb.frame i4 (by simp [genericBase]), h2⟩
  · intro st tp tpl b rest h
    exact absurd (h.1 _ (List.mem_cons_self ..)) id

/-! ### Fresh contexts -/

/-- Fresh refinement contexts are the slice `[0, R)` of the fresh combined list. -/
theorem fresh_refine (p : Params) :
    SRel (MQ.freshContexts (contextsSize p)) 0 (refineBase p) (MQ.freshContexts (refineBase p)) :=
  ⟨by simp, by simp only [MQ.freshContexts_length, contextsSize, genericBase]; omega,
    fun _ _ => by simp⟩

/-- Fresh integer contexts are in the layout of the fresh combined list. -/
theorem fresh_layout (p : Params) :
    IntLayout (refineBase p) p.codeLen (MQ.freshContexts (contextsSize p))
      (IntCxs.fresh p.codeLen) := by
  refine ⟨fun t => ⟨by simp [IntCxs.fresh], ?_, fun k _ => by simp [IntCxs.fresh]⟩,
    ⟨by simp [IntCxs.fresh], ?_, fun k _ => by simp [IntCxs.fresh]⟩⟩
  · have := IAxKind.offset_add_le t
    rw [h512] at this
    simp only [MQ.freshContexts_length, contextsSize, genericBase, intContextsSize]
    generalize 2 ^ p.codeLen = m
    omega
  · simp only [MQ.freshContexts_length, contextsSize, genericBase, intContextsSize]
    generalize 2 ^ p.codeLen = m
    omega

/-- Fresh generic contexts are the generic slice of the fresh combined list. -/
theorem fresh_generic (p : Params) :
    SRel (MQ.freshContexts (contextsSize p)) (genericBase p)
      (SymbolDict.genericContextCount p) (MQ.freshContexts (SymbolDict.genericContextCount p)) :=
  ⟨by simp, by simp [contextsSize], fun _ _ => by simp⟩

/-! ### Validity -/

/-- `wf` is `Spec.Bitmap.WF`. -/
theorem wf_iff {b : Spec.Bitmap} (h : wf b = true) : b.WF := by
  simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

/-- The refinement contexts of a one-instance refinement fit in the dictionary's `R`. -/
theorem refine_contextCount_le {p : Params} (hr : p.refAgg = true) {w h : Nat}
    {ref : Spec.Bitmap} {rdx rdy : Int}
    (hv : (Refine.validate (SymbolDict.refineParams p w h ref rdx rdy)).isSome = true) :
    Refine.contextCount (SymbolDict.refineParams p w h ref rdx rdy) ≤ refineBase p := by
  obtain ⟨⟨t, offs⟩, hvt⟩ := Option.isSome_iff_exists.mp hv
  have ht := TextRoundTrip.validate_template hvt
  have hg : (SymbolDict.refineParams p w h ref rdx rdy).grTemplate = p.rTemplate := rfl
  rw [hg] at ht
  simp [Refine.contextCount, hvt, refineBase, SymbolDict.refineContextCount, hr, ht]

/-- The items of a valid non-aggregate symbol of a non-collective dictionary are served. -/
theorem symItems_ok {p : Params} (hc : p.collective = false) {prior : List Spec.Bitmap}
    {h : Nat} {sym : Sym} (hok : symOk p prior h sym = true) (hna : sym.notAggregate = true) :
    ∀ it ∈ symItems p prior sym.bitmap.width h sym, ItemOk p it := by
  intro it hit
  cases hr : p.refAgg with
  | false =>
    simp only [symItems, hr, hc, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hit
    subst hit
    simp only [symOk, hr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hh, hwf⟩, -, hval⟩ := hok
    exact ⟨hval, wf_iff hwf, rfl, hh⟩
  | true =>
    cases hcod : sym.coding with
    | direct => simp [symOk, hr, hcod] at hok
    | aggregate tpl => simp [Sym.notAggregate, hcod] at hna
    | refine id rdx rdy =>
      simp only [symOk, hr, hcod, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hok
      obtain ⟨⟨hh, hwf⟩, ⟨⟨⟨-, hid⟩, hx⟩, hy⟩, hval⟩ := hok
      simp only [symItems, hr, hcod, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl
      · exact (TextRoundTrip.intOk_iff 1).mp (by decide)
      · exact hid
      · exact (TextRoundTrip.intOk_iff _).mp hx
      · exact (TextRoundTrip.intOk_iff _).mp hy
      · exact ⟨hval, wf_iff hwf, rfl, hh, refine_contextCount_le hr hval⟩

/-- The symbol items of a valid class without aggregates are served. -/
theorem symsItems_ok {p : Params} (hc : p.collective = false) {h : Nat} :
    ∀ (ss : List Sym) (prior : List Spec.Bitmap) (prevW : Int),
      symsOk p h prior prevW ss = true → (ss.all (·.notAggregate)) = true →
      ∀ it ∈ symsItems p h prior prevW ss, ItemOk p it
  | [], _, _, _, _, it, hit => by simp [symsItems] at hit
  | sym :: ss, prior, prevW, hok, hna, it, hit => by
    simp only [symsOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hw, hsym⟩, hrest⟩ := hok
    simp only [List.all_cons, Bool.and_eq_true] at hna
    simp only [symsItems, List.mem_cons, List.mem_append] at hit
    rcases hit with rfl | hit | hit
    · exact (TextRoundTrip.intOk_iff _).mp hw
    · exact symItems_ok hc hsym hna.1 it hit
    · exact symsItems_ok hc ss _ _ hrest hna.2 it hit

/-- The class items of a valid non-collective dictionary without aggregates are served. -/
theorem classesItems_ok {p : Params} (hc : p.collective = false) :
    ∀ (cs : List HeightClass) (prior : List Spec.Bitmap) (prevH : Nat),
      classesOk p prior prevH cs = true →
      (cs.all fun c => c.syms.all (·.notAggregate)) = true →
      ∀ it ∈ classesItems p prior prevH cs, ItemOk p it
  | [], _, _, _, _, it, hit => by simp [classesItems] at hit
  | c :: cs, prior, prevH, hok, hna, it, hit => by
    simp only [classesOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨-, hh⟩, hsyms⟩, hrest⟩ := hok
    simp only [List.all_cons, Bool.and_eq_true] at hna
    have hcol : collItems p c = [] := by simp [collItems, hc]
    simp only [classesItems, classItems, hcol, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hit
    rcases hit with rfl | (hit | rfl) | hit
    · exact (TextRoundTrip.intOk_iff _).mp hh
    · exact symsItems_ok hc _ _ _ hsyms hna.1 it hit
    · exact trivial
    · exact classesItems_ok hc cs _ _ hrest hna.2 it hit

/-- With SDREFAGG = 0 a valid plan has only direct symbols, hence no aggregate. -/
theorem noAggregate_of_direct {p : Params} (hr : p.refAgg = false) :
    ∀ (cs : List HeightClass) (prior : List Spec.Bitmap) (prevH : Nat),
      classesOk p prior prevH cs = true → (cs.all fun c => c.syms.all (·.notAggregate)) = true
  | [], _, _, _ => rfl
  | c :: cs, prior, prevH, hok => by
    simp only [classesOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨-, -⟩, hsyms⟩, hrest⟩ := hok
    have key : ∀ (ss : List Sym) (prior : List Spec.Bitmap) (prevW : Int),
        symsOk p c.height prior prevW ss = true → (ss.all (·.notAggregate)) = true := by
      intro ss
      induction ss with
      | nil => intros; rfl
      | cons sym ss ih =>
        intro prior prevW h
        simp only [symsOk, Bool.and_eq_true] at h
        simp only [List.all_cons, Bool.and_eq_true]
        refine ⟨?_, ih _ _ h.2⟩
        have hs := h.1.2
        cases hcod : sym.coding <;>
          simp_all [symOk, Sym.notAggregate]
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨key _ _ _ hsyms, noAggregate_of_direct hr cs _ _ hrest⟩

/-! ## The round trip -/

/-- Unpacking `Plan.valid`. -/
theorem valid_iff {p : Params} {plan : Plan} :
    plan.valid p = true ↔ p.huff = false ∧ classesOk p p.inputSymbols 0 plan.classes = true ∧
      (newSymbols plan).length = p.numNewSyms ∧ plan.exportFlags.length = p.total ∧
      (∀ r ∈ exportRuns plan.exportFlags, Encode.Text.intOk r = true) ∧
      (exported p plan).length = p.numExSyms := by
  simp only [Plan.valid, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩; exact ⟨a, b, c, d, e, f⟩
  · rintro ⟨a, b, c, d, e, f⟩; exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩

/-- **Decision level (arithmetic, no aggregates).** For a valid plan without aggregate
symbols (direct symbols, or one-instance refinements with SDREFAGG = 1): if
the spec MQ decoder, from state `s` and a combined context list `C` holding the refinement
contexts `gr` (slice `[0, R)`), the integer contexts `ints` (base `R`) and the generic contexts
`gb` (at `genericBase p`), returns exactly the decisions of `encodeArith p plan`, then
`Spec.SymbolDict.decodeArith` returns the plan's result. -/
theorem decodeArith_encode {p : Params} {plan : Plan} (hv : plan.valid p = true)
    (hna : plan.noAggregate = true) (s : State) (C : Contexts) (ints : IntCxs) (gb gr : Contexts)
    (hg : SRel C 0 (refineBase p) gr) (hl : IntLayout (refineBase p) p.codeLen C ints)
    (hgb : SRel C (genericBase p) (SymbolDict.genericContextCount p) gb)
    (hdec : (decodeMany s C ((encodeArith p plan).map (·.1))).1 =
      (encodeArith p plan).map (·.2)) :
    ∃ st', SymbolDict.decodeArith p s ints gb gr = some (result p plan, st') := by
  obtain ⟨hh, hok, hn, hf, hruns, hx⟩ := valid_iff.mp hv
  have hc : p.collective = false := by simp [Params.collective, hh]
  have hR : Ready p ⟨s, ints, gb, gr⟩ (items p plan ++ []) := by
    rw [List.append_nil]
    refine ⟨?_, C, hg, hl, hgb, hdec⟩
    intro it hit
    simp only [items, List.mem_append, List.mem_map] at hit
    rcases hit with hit | ⟨r, hrm, rfl⟩
    · exact classesItems_ok hc _ _ _ hok hna it hit
    · exact (TextRoundTrip.intOk_iff _).mp (hruns r hrm)
  obtain ⟨st', e, -⟩ := decode_items (serves_arith p) hc hok hn hf hx hR
  refine ⟨st', ?_⟩
  unfold SymbolDict.decodeArith
  simp only [hh, Bool.false_eq_true, ↓reduceIte]
  exact e

/-- **Round trip (arithmetic symbol dictionaries without aggregates).** As
`symbolDict_roundTrip`, for every valid plan without aggregate symbols — with SDREFAGG = 1 its
symbols are one-instance refinements (REFAGGNINST = 1: ID, RDX, RDY, refinement region with
SDRTEMPLATE/SDRAT accepted by `Spec.Refine.validate`) of input or earlier new symbols. -/
theorem symbolDict_roundTrip_noAggregate {p : Params} {plan : Plan} (hv : plan.valid p = true)
    (hna : plan.noAggregate = true) :
    SymbolDict.decodeArithFresh p (encodeArithBytes p plan) = some (result p plan) := by
  have c1 := MQRoundTrip.roundTripFresh (contextsSize p) (encodeArith p plan)
  unfold MQ.decodeFresh at c1
  have hR0 : refineBase p = SymbolDict.refineContextCount p := rfl
  obtain ⟨st', e⟩ := decodeArith_encode hv hna _ _ (IntCxs.fresh p.codeLen)
    (MQ.freshContexts (SymbolDict.genericContextCount p))
    (MQ.freshContexts (SymbolDict.refineContextCount p)) (hR0 ▸ fresh_refine p)
    (fresh_layout p) (fresh_generic p) c1
  unfold SymbolDict.decodeArithFresh encodeArithBytes
  rw [e]
  rfl
/-- **C9, round trip (arithmetic symbol dictionaries, direct symbols).** For every dictionary
plan valid for the parameters `p` with SDREFAGG = 0 (`Plan.valid`: SDHUFF = 0, non-empty
height classes whose HCDH and DW have magnitude ≤ 4436 + 2³² − 1, symbols that are
well-formed bitmaps of their class height with generic parameters (SDTEMPLATE, SDAT) that
`Spec.Generic.validate` accepts, SDNUMNEWSYMS new symbols, one export flag per symbol of
SDINSYMS ++ SDNEWSYMS with codable runs, SDNUMEXSYMS exported) — any input symbols, any export
subset — the specification decoder (`Spec.SymbolDict.decodeArithFresh`: `INITDEC`, every
context reset) decodes the bytes of the reference encoder (`encodeArithBytes`: the plan's
decisions in one combined context layout, T.88 `FLUSH`) to the plan's exported symbols, new
symbols and sizes (`result`). Built from the item-level `decode_items`, the decision-level
C3 and C6 inversions on the slices of one combined context list, and C1
(`roundTripFresh`). -/
theorem symbolDict_roundTrip {p : Params} {plan : Plan} (hv : plan.valid p = true)
    (hr : p.refAgg = false) :
    SymbolDict.decodeArithFresh p (encodeArithBytes p plan) = some (result p plan) :=
  symbolDict_roundTrip_noAggregate hv
    (noAggregate_of_direct hr _ _ _ (valid_iff.mp hv).2.1)

/-! ## Checks

Random plans, encoded and decoded (`#guard`, evaluated at elaboration). Each case draws its
dictionary from a seed: SDREFAGG, SDTEMPLATE 0–3 with the nominal AT pixels, SDRTEMPLATE 0/1
with the nominal refinement AT pixels, 0–3 random input symbols (at least one with
SDREFAGG = 1), 1–3 height classes of 1–3 symbols (random bitmaps; with SDREFAGG = 1 each a
refinement of an input or earlier symbol with RDX, RDY in −1 … 1, or an aggregate of 2–3
instances in one strip over those symbols), random export flags.

* Arithmetic: `encodeArithBytes`, then `Spec.SymbolDict.decodeArithFresh` and the fast
  `JBIG2.SymbolDict.decodeArith` (contexts `freshContexts`, `freshGeneric`) both return
  `result`. Heights and widths in any order (negative HCDH and DW).
* Huffman (SDHUFF = 1; DH B.4 or B.5, DW B.2 or B.3, BMSIZE and AGGINST B.1; heights strictly
  increasing from 1, widths nondecreasing in a class): `encodeHuffman` (collective bitmaps
  uncompressed or MMR with SDREFAGG = 0; refinements sharing the refinement contexts), then
  `Spec.SymbolDict.decodeHuffman` returns `result` and leaves only the padding.
* `planOf`: random bitmaps → a valid plan whose new symbols are the bitmaps sorted by height
  and width, decoded by both coders.
-/

section Checks

/-- The random-number state of the checks. -/
private abbrev G := StateM Nat

/-- A pseudo-random number below `n` (a 64-bit LCG, high bits). -/
private def below (n : Nat) : G Nat :=
  modifyGet fun s =>
    let s' := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    (s' / 2 ^ 33 % max n 1, s')

/-- A pseudo-random integer in `lo … lo + n − 1`. -/
private def irange (lo : Int) (n : Nat) : G Int := do return lo + (← below n)

/-- A random `w × h` bitmap. -/
private def randBm (w h : Nat) : G Spec.Bitmap := do
  let mut rows : List (List Bool) := []
  for _ in [0:h] do
    let mut row : List Bool := []
    for _ in [0:w] do
      row := row ++ [(← below 2) == 1]
    rows := rows ++ [row]
  return ⟨w, h, rows⟩

/-- Random parameters (SDNUMNEWSYMS and SDNUMEXSYMS set later). -/
private def randParams (huff : Bool) : G Params := do
  let refAgg := (← below 2) == 1
  let t ← below 4
  let ats := Generic.Template.nominalAT ([.t0, .t1, .t2, .t3].getD t .t0)
  let rt ← below 2
  let ni := (← below 4) + (if refAgg then 1 else 0)
  let mut ins : List Spec.Bitmap := []
  for _ in [0:ni] do
    ins := ins ++ [← randBm ((← below 4) + 1) ((← below 4) + 1)]
  return { huff, refAgg, template := t, atPixels := ats, rTemplate := rt,
           rAtPixels := if rt == 0 then [⟨-1, -1⟩, ⟨-1, -1⟩] else [], inputSymbols := ins,
           numNewSyms := 0, numExSyms := 0 }

/-- A random aggregate plan of `n` instances (one strip) over `k` symbols. -/
private def randAgg (n k : Nat) : G Encode.Text.Plan := do
  let mut insts : List Encode.Text.Inst := []
  for _ in [0:n] do
    insts := insts ++ [{ s := ← irange 0 3, t := 0, id := ← below k }]
  return { dt0 := 1, strips := [{ dt := 1, insts }] }

/-- A random plan for `p` (module doc of the checks); `ordered` for Huffman. Returns the
parameters with SDNUMNEWSYMS and SDNUMEXSYMS set. -/
private def randPlan (p : Params) (ordered : Bool) : G (Params × Plan) := do
  let nc := (← below 3) + 1
  let mut counts : List Nat := []
  for _ in [0:nc] do
    counts := counts ++ [(← below 3) + 1]
  let p := { p with numNewSyms := counts.sum }
  let mut prior := p.inputSymbols
  let mut classes : List HeightClass := []
  let mut prevH := 0
  for k in counts do
    let dh ← below 3
    let h0 ← below 5
    let h := if ordered then prevH + dh + 1 else h0
    prevH := h
    let mut syms : List Sym := []
    let mut prevW := 0
    for _ in [0:k] do
      let dw ← below 3
      let w0 ← below 6
      let w := if ordered then prevW + dw else w0
      prevW := w
      let sym : Sym ← if !p.refAgg then pure { bitmap := ← randBm w h } else
        if (← below 3) == 0 then do
          let tpl ← randAgg ((← below 2) + 2) prior.length
          let tp := SymbolDict.aggParams p w h (Encode.Text.count tpl.strips) prior
          pure { bitmap := Encode.Text.compose tp tpl, coding := .aggregate tpl }
        else
          pure { bitmap := ← randBm w h,
                 coding := .refine (← below prior.length) (← irange (-1) 3) (← irange (-1) 3) }
      syms := syms ++ [sym]
      prior := prior ++ [sym.bitmap]
    classes := classes ++ [⟨h, syms⟩]
  let mut flags : List Bool := []
  for _ in [0:p.total] do
    flags := flags ++ [(← below 2) == 1]
  let plan : Plan := { classes, exportFlags := flags }
  return (Plan.fit p plan, plan)

/-- Results agree. -/
private def same (a b : SymbolDict.Result) : Bool :=
  a.exported == b.exported && a.newSymbols == b.newSymbols && a.sizes == b.sizes

/-- A fast bitmap with the pixels of a spec bitmap. -/
private def ofSpec (b : Spec.Bitmap) : JBIG2.Bitmap :=
  (List.range b.height).foldl (fun bm y =>
    (List.range b.width).foldl (fun bm x => bm.set x y (b.get x y)) bm)
    (JBIG2.Bitmap.alloc b.width b.height false)

/-- The fast decoder's parameters. -/
private def fastParams (p : Params) : JBIG2.SymbolDict.Params :=
  { huff := p.huff, refAgg := p.refAgg, template := p.template, atPixels := p.atPixels,
    rTemplate := p.rTemplate, rAtPixels := p.rAtPixels,
    inputSymbols := (p.inputSymbols.map ofSpec).toArray, numNewSyms := p.numNewSyms,
    numExSyms := p.numExSyms }

/-- Arithmetic: the plan is valid, and spec and fast decoders give `result`. -/
private def arithOk (p : Params) (plan : Plan) : Bool :=
  let data := encodeArithBytes p plan
  let fp := fastParams p
  let buf : ByteArray := ⟨data.toArray⟩
  let fast := match JBIG2.SymbolDict.decodeArith fp
      (JBIG2.MQ.Dec.init buf 0 buf.size (JBIG2.SymbolDict.freshContexts fp))
      (JBIG2.SymbolDict.freshGeneric fp) with
    | .ok r => some r.1.toSpec
    | .error _ => none
  plan.valid p && ((SymbolDict.decodeArithFresh p data).map (same · (result p plan))).getD false &&
    ((fast.map (same · (result p plan))).getD false)

/-- Huffman: the plan encodes, and the spec decoder gives `result`, leaving the padding. -/
private def huffOk (p : Params) (plan : Plan) (tb : SymbolDict.HuffTables) (mmr : Bool) :
    Bool :=
  match encodeHuffman p tb plan mmr with
  | none => false
  | some bits =>
    match SymbolDict.decodeHuffman p tb bits
        (MQ.freshContexts (SymbolDict.refineContextCount p)) with
    | some (r, rest, _) => same r (result p plan) && rest.length < 8 && bits.length % 8 == 0
    | none => false

/-- The outcome of a random case. -/
private structure Outcome where
  /-- Both round trips hold. -/
  ok : Bool
  /-- Refinement, aggregate, input symbols, a proper export subset (arithmetic plan). -/
  feats : Bool × Bool × Bool × Bool
  /-- The Huffman plan has refinements (more than one) / aggregates; MMR was used. -/
  hfeats : Bool × Bool × Bool

/-- Whether some symbol of the plan is coded so. -/
private def has (plan : Plan) (f : Coding → Bool) : Bool :=
  plan.classes.any fun c => c.syms.any fun s => f s.coding

/-- A refinement coding. -/
private def isRef : Coding → Bool
  | .refine _ _ _ => true
  | _ => false

/-- An aggregate coding. -/
private def isAgg : Coding → Bool
  | .aggregate _ => true
  | _ => false

/-- Case `c`: arithmetic and Huffman round trips of random plans. -/
private def randCase (c : Nat) : Outcome :=
  (do
    let (pa, plan) ← randPlan (← randParams false) false
    let (ph, planH) ← randPlan (← randParams true) true
    let dh ← below 2
    let dw ← below 2
    let mmr := (← below 2) == 1
    let tb : SymbolDict.HuffTables :=
      { dh := if dh == 0 then Huffman.codedB4 else Huffman.codedB5,
        dw := if dw == 0 then Huffman.codedB2 else Huffman.codedB3,
        bmSize := Huffman.codedB1, aggInst := Huffman.codedB1 }
    let nref := planH.classes.foldl (fun n cl => n + (cl.syms.filter (isRef ·.coding)).length) 0
    return { ok := arithOk pa plan && huffOk ph planH tb mmr,
             feats := (has plan isRef, has plan isAgg, !pa.inputSymbols.isEmpty,
               decide (0 < pa.numExSyms ∧ pa.numExSyms < pa.total)),
             hfeats := (decide (1 < nref), has planH isAgg, mmr && !ph.refAgg) }
    : G Outcome).run' ((c + 1) * 0x9E3779B97F4A7C15 % 2 ^ 64)

/-- The random cases. -/
private def cases : List Outcome := (List.range 60).map randCase

-- Every case round-trips (arithmetic: spec and fast; Huffman: spec).
#guard cases.all (·.ok)
-- Refinements, aggregates, input symbols and proper export subsets occurred (arithmetic);
-- several refinements in one Huffman dictionary, Huffman aggregates, MMR collective bitmaps.
#guard (cases.filter (·.feats.1)).length ≥ 10 && (cases.filter (·.feats.2.1)).length ≥ 10 &&
  (cases.filter (·.feats.2.2.1)).length ≥ 10 && (cases.filter (·.feats.2.2.2)).length ≥ 10 &&
  (cases.filter (·.hfeats.1)).length ≥ 5 && (cases.filter (·.hfeats.2.1)).length ≥ 5 &&
  (cases.filter (·.hfeats.2.2)).length ≥ 5

/-- `planOf` case `c`: random bitmaps (exported at random) and input symbols. -/
private def placedCase (c : Nat) : Bool :=
  (do
    let p ← randParams false
    let p := { p with refAgg := false }
    let n := (← below 6) + 1
    let mut syms : List (Spec.Bitmap × Bool) := []
    for _ in [0:n] do
      syms := syms ++ [(← randBm (← below 5) ((← below 4) + 1), (← below 2) == 1)]
    let mut inFlags : List Bool := []
    for _ in [0:p.inputSymbols.length] do
      inFlags := inFlags ++ [(← below 2) == 1]
    let plan := planOf inFlags syms
    let p := Plan.fit p plan
    let sorted := (newSymbols plan).map fun (b : Spec.Bitmap) => (b.height, b.width)
    let ph := { p with huff := true }
    let tb : SymbolDict.HuffTables :=
      ⟨Huffman.codedB4, Huffman.codedB2, Huffman.codedB1, Huffman.codedB1⟩
    return plan.valid p && (newSymbols plan).length == n &&
      (sorted.zip (sorted.drop 1)).all (fun (a, b) => decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2))) &&
      arithOk p plan && huffOk ph plan tb true && huffOk ph plan tb false).run' (c + 101)

-- `planOf`: valid, sorted, round-trips with both coders.
#guard (List.range 30).all placedCase

-- `planOfAll` exports exactly the new symbols.
#guard
  let syms := [Spec.Bitmap.new 2 3 true, Spec.Bitmap.new 1 1 false, Spec.Bitmap.new 3 3 false]
  let plan := planOfAll 2 syms
  plan.exportFlags == [false, false, true, true, true] &&
    plan.classes.map (·.height) == [1, 3]

end Checks

end JBIG2.Spec.SymbolDictRoundTrip
