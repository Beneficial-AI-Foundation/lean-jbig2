import JBIG2Encode.Text
import JBIG2Spec.IntCodeRoundTrip
import JBIG2Spec.GenericRoundTrip
import JBIG2Spec.RefineRoundTrip
import JBIG2.Text

/-!
# C9, inversion: arithmetic text regions invert the reference text region encoder

Plan.md §4 (theorem C9, the round trip "spec decode ∘ encode" of text regions), §5.2
"Symbol dictionaries and text regions", §5.3 (reference encoders); T.88 (08/2018) 6.4.5 (the
text region decoding procedure), Annex A (integer procedures `IAx`, `IAID`), Annex E (MQ coder).
Secondary-source caveat: see the module doc of `JBIG2Spec/Text.lean`.

Headline: `text_roundTrip` — for every plan valid for the parameters
(`JBIG2.Encode.Text.Plan.valid`), with or without refinement,
`Spec.Text.decodeArithFresh p (encodeArithBytes p plan) = some (compose p plan)`: the
specification decodes the bytes of the reference encoder (`JBIG2Encode/Text.lean`) to the
region the plan composes. (The ledger asked for the path without refinement; refined instances
came at little extra cost and are included.)

## Structure (as `GenericRoundTrip`, `IntCodeRoundTrip`)

1. **Item level, any back end** (`decode_items`). The procedure 6.4.5 (`Spec.Text.decode`) is
   written over an abstract `Source σ`. If a relation `R : σ → List Item → Prop` *serves* the
   items (`Serves`: whenever `R s (it :: rest)`, the source called for `it`'s kind returns
   `it`'s value and a state related to `rest`), then from a state related to
   `items p plan ++ rest` the procedure returns `compose p plan` and a state related to `rest`.
   This part covers refined instances too (the `.ref` items), for every corner, transposition,
   operator, SBSTRIPS, SBDSOFFSET.
2. **Decision level, arithmetic back end** (`serves_arith`, `decodeArith_encode`). The
   relation `Ready base len`: every item is codable (`ItemOk`: integers in range, IDs below
   `2^len`, refinement regions with valid parameters, well formed, of the refined size), and
   there is ONE combined context list `C` in the layout of `JBIG2.Text` (`SRel`: the
   refinement contexts are the slice `[0, base)`; `IntLayout`: `IAx` kind `t` at
   `base + t.offset`, `IAID` at `base + iaidOffset`, each slice equal to the specification's
   own list for that procedure) from which the spec MQ decoder returns exactly the decisions
   the encoder wrote for the items. Running a procedure on its own list equals running it on
   its slice of `C` (`decodeMany_slice`, `run_slice`: the spec `DECODE` reads and writes only
   its own context, `IntCodeEquiv.decode_local`), and the other slices are untouched
   (`Frame`), so the whole region is ONE decision stream over ONE context list — the form C1
   covers. Then `run_mqStep_of_follow` with the C3 decision-level inversions
   (`iaxProc_follow`, `iaidProc_follow`) serves integers and IDs, and the C8 decision-level
   `RefineRoundTrip.decode_encode` (any MQ state and contexts) serves refinements, whose
   contexts lie below `Spec.Refine.contextCount` (`encode_lt`) ≤ `R` (`contextCount_le`).
3. **C1** (`MQRoundTrip.roundTripFresh`) gives the hypothesis of 2 for `INITDEC` on the
   encoder's bytes with `contextsSize p` fresh contexts, and fresh contexts are in the layout
   (`layout_fresh`, `refine_fresh`).

## Not covered

* **Huffman** (`encodeHuffman`): tested only (`#guard`s below).
* **The fast decoder** on the encoder's bytes: tested only (`#guard`s below); its
  equivalence with the specification is task 5.7.
-/

namespace JBIG2.Spec.TextRoundTrip

open JBIG2.Spec.Text (Params Source Loop)
open JBIG2.Encode.Text
open JBIG2.IntDecode (IAxKind iaidOffset intContextsSize)
open JBIG2.Spec.IntCodeEquiv (IntCxs)
open JBIG2.Spec.MQ (State Contexts decodeMany)
open JBIG2.Spec.IntCode (Proc mqStep iaxProc iaidProc)

/-! ## 1. Item level: any back end -/

section Items

variable {σ : Type}

/-- The relation `R` serves the items through `src`: from a state related to `it :: rest`
the source decodes `it`'s value (integer, symbol ID or refined bitmap) and moves to a state
related to `rest`. -/
def Serves (src : Source σ) (R : σ → List Item → Prop) : Prop :=
  (∀ s t v rest, R s (.int t v :: rest) → ∃ s', src.int t s = some (v, s') ∧ R s' rest) ∧
  (∀ s v rest, R s (.id v :: rest) → ∃ s', src.symbolId s = some (v, s') ∧ R s' rest) ∧
  (∀ s rp b rest, R s (.ref rp b :: rest) → ∃ s', src.refine rp s = some (b, s') ∧ R s' rest)

/-- A served non-OOB integer through `Source.value`. -/
theorem value_of {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R) {s : σ}
    {t : IAxKind} {v : Int} {rest : List Item} (h : R s (.int t (some v) :: rest)) :
    ∃ s', src.value t s = some (v, s') ∧ R s' rest := by
  obtain ⟨s', h1, h2⟩ := hS.1 s t (some v) rest h
  exact ⟨s', by simp [Source.value, h1], h2⟩

/-- 6.4.11: the instance bitmap of a served instance is `instBitmap`. -/
theorem instanceBitmap_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} {i : Inst} (hid : i.id < p.symbols.length) (hr : refOk p i = true) {s : σ}
    {rest : List Item} (h : R s (refItems p i ++ rest)) :
    ∃ s', Spec.Text.instanceBitmap p src i.id s = some (instBitmap p i, s') ∧ R s' rest := by
  have hsym : p.symbols[i.id]? = some (symbolOf p i.id) := by
    simp [symbolOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hid]
  unfold Spec.Text.instanceBitmap
  rw [hsym]
  cases hp : p.refine with
  | false =>
    cases hi : i.refinement with
    | none =>
      simp only [refItems, hp, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
      exact ⟨s, by simp [instBitmap, hi], h⟩
    | some r => simp [refOk, hi, hp] at hr
  | true =>
    cases hi : i.refinement with
    | none =>
      simp only [refItems, hp, hi, ↓reduceIte, List.cons_append, List.nil_append] at h
      obtain ⟨s1, e1, h⟩ := value_of hS h
      exact ⟨s1, by simp [e1, instBitmap, hi], h⟩
    | some r =>
      simp only [refItems, hp, hi, ↓reduceIte, List.cons_append, List.nil_append] at h
      obtain ⟨s1, e1, h⟩ := value_of hS h
      obtain ⟨s2, e2, h⟩ := value_of hS h
      obtain ⟨s3, e3, h⟩ := value_of hS h
      obtain ⟨s4, e4, h⟩ := value_of hS h
      obtain ⟨s5, e5, h⟩ := value_of hS h
      obtain ⟨s6, e6, h⟩ := hS.2.2 _ _ _ _ h
      simp only [refOk, hi, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hw, hh⟩, -⟩ := hr
      refine ⟨s6, ?_, h⟩
      have hn : ¬((symbolOf p i.id).width + r.rdw < 0 ∨ (symbolOf p i.id).height + r.rdh < 0) := by
        omega
      simp [e1, e2, e3, e4, e5, hn, e6, instBitmap, hi]

/-- Steps 4 c iii – xii: a served instance (CURT, ID, bitmap) is placed by `placeInst`. -/
theorem instanceStep_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} {i : Inst} (hid : i.id < p.symbols.length) (hr : refOk p i = true) (st : Loop)
    {s : σ} {rest : List Item} (h : R s (tailItems p i ++ rest)) :
    ∃ s', Spec.Text.instanceStep p src st s = some (placeInst p st i, s') ∧ R s' rest := by
  unfold Spec.Text.instanceStep Spec.Text.readCurT
  by_cases h1 : p.strips = 1
  · simp only [tailItems, h1, ↓reduceIte, List.nil_append, List.cons_append] at h
    obtain ⟨s1, e1, h⟩ := hS.2.1 _ _ _ h
    obtain ⟨s2, e2, h⟩ := instanceBitmap_items hS hid hr h
    exact ⟨s2, by simp [h1, e1, e2, placeInst, curTOf], h⟩
  · simp only [tailItems, h1, ↓reduceIte, List.cons_append] at h
    obtain ⟨s0, e0, h⟩ := value_of hS h
    obtain ⟨s1, e1, h⟩ := hS.2.1 _ _ _ h
    obtain ⟨s2, e2, h⟩ := instanceBitmap_items hS hid hr h
    exact ⟨s2, by simp [h1, e0, e1, e2, placeInst, curTOf], h⟩

/-- Steps 4 b, 4 c i and the first instance of a strip. -/
theorem startStrip_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} {dt : Int} {i : Inst} (hid : i.id < p.symbols.length) (hr : refOk p i = true)
    (st : Loop) {s : σ} {rest : List Item}
    (h : R s (.int .iadt (some dt) :: .int .iafs (some i.s) :: (tailItems p i ++ rest))) :
    ∃ s', Spec.Text.startStrip p src st s =
      some (placeInst p (stripStart p st dt i.s) i, s') ∧ R s' rest := by
  obtain ⟨s1, e1, h⟩ := value_of hS h
  obtain ⟨s2, e2, h⟩ := value_of hS h
  obtain ⟨s3, e3, h⟩ := instanceStep_items hS hid hr (stripStart p st dt i.s) h
  refine ⟨s3, ?_, h⟩
  unfold Spec.Text.startStrip
  simp only [e1, e2]
  exact e3

/-- The instances after the first of a strip (each: IDS, then the instance). -/
theorem stripLoop_rest {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} : ∀ (is : List Inst),
      (∀ i ∈ is, i.id < p.symbols.length ∧ refOk p i = true) →
      ∀ (m : Nat) (st : Loop) (s : σ) (tail : List Item),
        R s (is.flatMap (instItems p .iads) ++ tail) →
        ∃ s', R s' tail ∧ Spec.Text.stripLoop p src (is.length + m) st s =
          Spec.Text.stripLoop p src m (restInsts p st is) s'
  | [], _, m, st, s, tail, h => ⟨s, by simpa using h, by simp [restInsts]⟩
  | i :: is, hok, m, st, s, tail, h => by
    obtain ⟨hid, hr⟩ := hok i (List.mem_cons_self ..)
    simp only [List.flatMap_cons, instItems, List.cons_append, List.append_assoc] at h
    obtain ⟨s1, e1, h⟩ := hS.1 _ _ _ _ h
    obtain ⟨s2, e2, h⟩ := instanceStep_items hS hid hr
      { st with curS := st.curS + i.s + p.dsOffset } h
    obtain ⟨s3, h3, e3⟩ := stripLoop_rest hS is (fun j hj => hok j (List.mem_cons_of_mem _ hj))
      m _ s2 tail h
    refine ⟨s3, h3, ?_⟩
    have hn : (i :: is).length + m = (is.length + m) + 1 := by simp; omega
    rw [hn, Spec.Text.stripLoop]
    simp only [e1, e2]
    rw [e3]
    rfl

/-- The strips after the current one, from the OOB that closes it. -/
theorem stripLoop_strips {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} : ∀ (sps : List Strip),
      (∀ sp ∈ sps, sp.insts ≠ [] ∧ ∀ i ∈ sp.insts, i.id < p.symbols.length ∧ refOk p i = true) →
      ∀ (st : Loop) (s : σ) (rest : List Item),
        R s (.int .iads none :: (sps.flatMap (stripItems p) ++ rest)) →
        ∃ s', Spec.Text.stripLoop p src (count sps) st s =
          some (sps.foldl (stripStep p) st, s') ∧ R s' rest
  | [], _, st, s, rest, h => by
    obtain ⟨s1, e1, h⟩ := hS.1 _ _ _ _ h
    refine ⟨s1, ?_, by simpa using h⟩
    simp only [count, Spec.Text.stripLoop, e1, List.foldl_nil]
  | sp :: sps, hok, st, s, rest, h => by
    obtain ⟨hne, hinst⟩ := hok sp (List.mem_cons_self ..)
    obtain ⟨i, is, hsp⟩ : ∃ i is, sp.insts = i :: is := by
      cases e : sp.insts with
      | nil => exact absurd e hne
      | cons i is => exact ⟨i, is, rfl⟩
    obtain ⟨hid, hr⟩ := hinst i (by rw [hsp]; exact List.mem_cons_self ..)
    obtain ⟨s1, e1, h⟩ := hS.1 _ _ _ _ h
    simp only [List.flatMap_cons, stripItems, hsp, instItems, List.cons_append,
      List.append_assoc] at h
    obtain ⟨s2, e2, h⟩ := startStrip_items hS hid hr st h
    obtain ⟨s3, h3, e3⟩ := stripLoop_rest hS is
      (fun j hj => hinst j (by rw [hsp]; exact List.mem_cons_of_mem _ hj)) (count sps)
      (placeInst p (stripStart p st sp.dt i.s) i) s2 _ h
    obtain ⟨s4, e4, h4⟩ := stripLoop_strips hS sps
      (fun sp' h' => hok sp' (List.mem_cons_of_mem _ h')) (restInsts p (placeInst p
        (stripStart p st sp.dt i.s) i) is) s3 rest (by simpa using h3)
    refine ⟨s4, ?_, h4⟩
    have hn : count (sp :: sps) = (is.length + count sps) + 1 := by
      simp only [count, hsp, List.length_cons]; omega
    rw [hn, Spec.Text.stripLoop]
    simp only [e1, e2]
    rw [e3, e4]
    simp only [List.foldl_cons, stripStep, hsp]

/-- The validity conditions the item level needs. -/
structure PlanOk (p : Params) (plan : Plan) : Prop where
  /-- SBNUMINSTANCES instances. -/
  count_eq : count plan.strips = p.numInstances
  /-- Every strip has an instance; IDs in range; decodable refinements. -/
  strips_ok : ∀ sp ∈ plan.strips,
    sp.insts ≠ [] ∧ ∀ i ∈ sp.insts, i.id < p.symbols.length ∧ refOk p i = true

/-- **Item level (any back end).** If `R` serves the items through `src`, then from a state
related to the plan's items (followed by anything) the text region decoding procedure returns
the final variables of `compose` and a state related to what follows. -/
theorem decodeLoop_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} {plan : Plan} (hok : PlanOk p plan) {s : σ} {rest : List Item}
    (h : R s (items p plan ++ rest)) :
    ∃ s', Spec.Text.decodeLoop p src s = some (composeLoop p plan, s') ∧ R s' rest := by
  simp only [items, List.cons_append] at h
  obtain ⟨s1, e1, h⟩ := value_of hS h
  unfold Spec.Text.decodeLoop composeLoop
  simp only [e1]
  have hc := hok.count_eq
  cases hst : plan.strips with
  | nil =>
    rw [hst] at hc h
    simp only [count] at hc
    rw [← hc]
    exact ⟨s1, rfl, by simpa using h⟩
  | cons sp sps =>
    rw [hst] at h hc
    have hok' := hok.strips_ok
    rw [hst] at hok'
    obtain ⟨hne, hinst⟩ := hok' sp (List.mem_cons_self ..)
    obtain ⟨i, is, hsp⟩ : ∃ i is, sp.insts = i :: is := by
      cases e : sp.insts with
      | nil => exact absurd e hne
      | cons i is => exact ⟨i, is, rfl⟩
    obtain ⟨hid, hr⟩ := hinst i (by rw [hsp]; exact List.mem_cons_self ..)
    simp only [List.flatMap_cons, stripItems, hsp, instItems, List.cons_append,
      List.append_assoc] at h
    obtain ⟨s2, e2, h⟩ := startStrip_items hS hid hr (Spec.Text.initLoop p plan.dt0) h
    obtain ⟨s3, h3, e3⟩ := stripLoop_rest hS is
      (fun j hj => hinst j (by rw [hsp]; exact List.mem_cons_of_mem _ hj)) (count sps)
      (placeInst p (stripStart p (Spec.Text.initLoop p plan.dt0) sp.dt i.s) i) s2 _ h
    obtain ⟨s4, e4, h4⟩ := stripLoop_strips hS sps
      (fun sp' h' => hok' sp' (List.mem_cons_of_mem _ h')) (restInsts p (placeInst p
        (stripStart p (Spec.Text.initLoop p plan.dt0) sp.dt i.s) i) is) s3 rest
      (by simpa using h3)
    refine ⟨s4, ?_, h4⟩
    have hn : p.numInstances = (is.length + count sps) + 1 := by
      rw [← hc]; simp only [count, hsp, List.length_cons]; omega
    rw [hn]
    simp only [e2]
    rw [e3, e4]
    simp only [List.foldl_cons, stripStep, hsp]

/-- **Item level, the region.** `Spec.Text.decode` returns `compose p plan`. -/
theorem decode_items {src : Source σ} {R : σ → List Item → Prop} (hS : Serves src R)
    {p : Params} {plan : Plan} (hok : PlanOk p plan) {s : σ} {rest : List Item}
    (h : R s (items p plan ++ rest)) :
    ∃ s', Spec.Text.decode p src s = some (compose p plan, s') ∧ R s' rest := by
  obtain ⟨s', e, h'⟩ := decodeLoop_items hS hok h
  exact ⟨s', by simp [Spec.Text.decode, e, compose], h'⟩

end Items

/-! ## 2. Decision level: the arithmetic back end on one context list -/

/-- The spec list `L` of a procedure with `n` contexts is the slice `[off, off + n)` of the
combined list `C`. -/
def SRel (C : Contexts) (off n : Nat) (L : Contexts) : Prop :=
  L.length = n ∧ off + n ≤ C.length ∧ ∀ k, k < n → C.get (off + k) = L.get k

/-- `C'` equals `C` outside the slice `[off, off + n)` and has the same length. -/
def Frame (off n : Nat) (C C' : Contexts) : Prop :=
  C'.length = C.length ∧ ∀ j, (j < off ∨ off + n ≤ j) → C'.get j = C.get j

/-- `Frame` is reflexive. -/
theorem Frame.refl (off n : Nat) (C : Contexts) : Frame off n C C := ⟨rfl, fun _ _ => rfl⟩

/-- `Frame` is transitive. -/
theorem Frame.trans {off n : Nat} {A B C : Contexts} (h1 : Frame off n A B)
    (h2 : Frame off n B C) : Frame off n A C :=
  ⟨h2.1.trans h1.1, fun j hj => (h2.2 j hj).trans (h1.2 j hj)⟩

/-- A slice disjoint from the framed one is kept. -/
theorem SRel.frame {C C' L : Contexts} {off n off' n' : Nat} (h : SRel C off' n' L)
    (hf : Frame off n C C') (hd : off' + n' ≤ off ∨ off + n ≤ off') : SRel C' off' n' L :=
  ⟨h.1, by rw [hf.1]; exact h.2.1, fun k hk => by rw [hf.2 _ (by omega)]; exact h.2.2 k hk⟩

/-- Writing context `k` of the slice and of the spec list keeps them related. -/
theorem SRel.put {C L : Contexts} {off n k : Nat} (h : SRel C off n L) (hk : k < n)
    (st : MQ.CxState) :
    SRel (C.put (off + k) st) off n (L.put k st) ∧ Frame off n C (C.put (off + k) st) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨by simp [h1], by simp; exact h2, fun k' hk' => ?_⟩, ⟨by simp, fun j hj => ?_⟩⟩
  · by_cases e : k' = k
    · subst e
      rw [MQ.Contexts.get_put_self _ _ _ (by omega), MQ.Contexts.get_put_self _ _ _ (by omega)]
    · rw [MQ.Contexts.get_put_ne _ _ _ _ (by omega), MQ.Contexts.get_put_ne _ _ _ _ (Ne.symm e)]
      exact h3 k' hk'
  · exact MQ.Contexts.get_put_ne _ _ _ _ (by omega)

/-- One spec `DECODE` on the slice = on the spec list. -/
theorem decode_slice {C L : Contexts} {off n k : Nat} (h : SRel C off n L) (hk : k < n)
    (s : State) :
    (MQ.decode s C (off + k)).1 = (MQ.decode s L k).1 ∧
      (MQ.decode s C (off + k)).2.1 = (MQ.decode s L k).2.1 ∧
      SRel (MQ.decode s C (off + k)).2.2 off n (MQ.decode s L k).2.2 ∧
      Frame off n C (MQ.decode s C (off + k)).2.2 := by
  rw [IntCodeEquiv.decode_local s C, IntCodeEquiv.decode_local s L, h.2.2 k hk]
  exact ⟨rfl, rfl, (h.put hk _).1, (h.put hk _).2⟩

/-- Many spec `DECODE`s on the slice = on the spec list (contexts below `n`). -/
theorem decodeMany_slice {off n : Nat} : ∀ (ks : List Nat), (∀ k ∈ ks, k < n) →
    ∀ (s : State) (C L : Contexts), SRel C off n L →
      (decodeMany s C (ks.map (off + ·))).1 = (decodeMany s L ks).1 ∧
      (decodeMany s C (ks.map (off + ·))).2.1 = (decodeMany s L ks).2.1 ∧
      SRel (decodeMany s C (ks.map (off + ·))).2.2 off n (decodeMany s L ks).2.2 ∧
      Frame off n C (decodeMany s C (ks.map (off + ·))).2.2
  | [], _, _, C, _, h => ⟨rfl, rfl, h, Frame.refl off n C⟩
  | k :: ks, hk, s, C, L, h => by
    obtain ⟨e1, e2, e3, e4⟩ := decode_slice h (hk k (List.mem_cons_self ..)) s
    simp only [List.map_cons, decodeMany]
    generalize MQ.decode s C (off + k) = A at e1 e2 e3 e4 ⊢
    generalize MQ.decode s L k = B at e1 e2 e3 e4 ⊢
    obtain ⟨dA, sA, CA⟩ := A
    obtain ⟨dB, sB, LB⟩ := B
    simp only at e1 e2 e3 e4 ⊢
    subst e1 e2
    obtain ⟨i1, i2, i3, i4⟩ := decodeMany_slice ks
      (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) sA CA LB e3
    exact ⟨by rw [i1], i2, i3, e4.trans i4⟩

/-- Every context `label` attaches satisfies the procedure's `Asks`. -/
theorem label_asks {α : Type} {Q : Nat → Prop} :
    ∀ (p : Proc α), p.Asks Q → ∀ (ds : List Bool), ∀ q ∈ p.label ds, Q q.1
  | .done _, _, _, q, hq => by simp [Proc.label] at hq
  | .ask _ _, _, [], q, hq => by simp [Proc.label] at hq
  | .ask _ k, h, d :: ds, q, hq => by
    simp only [Proc.label, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h.1
    · exact label_asks (k d) (h.2 d) ds q hq

/-- **A procedure on its slice.** If the MQ decoder, reading the procedure's labelled
contexts shifted to the slice at `off` of `C`, returns the decisions `ds` that the procedure
consumes exactly with result `a`, then running the procedure on its own list `L` returns `a`
with the same MQ state, a list still related to the new slice, and `C` changed only there. -/
theorem run_slice {α : Type} (p : Proc α) (n off : Nat) (hask : p.Asks (· < n))
    (ds : List Bool) (a : α) (hf : p.follow ds = some (a, [])) (s : State) (C L : Contexts)
    (hrel : SRel C off n L)
    (hdec : (decodeMany s C (((p.label ds).map (·.1)).map (off + ·))).1 = ds) :
    ∃ L', p.run mqStep (s, L) =
        (a, ((decodeMany s C (((p.label ds).map (·.1)).map (off + ·))).2.1, L')) ∧
      SRel (decodeMany s C (((p.label ds).map (·.1)).map (off + ·))).2.2 off n L' ∧
      Frame off n C (decodeMany s C (((p.label ds).map (·.1)).map (off + ·))).2.2 := by
  have hks : ∀ k ∈ (p.label ds).map (·.1), k < n := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    exact label_asks p hask ds q hq
  obtain ⟨i1, i2, i3, i4⟩ := decodeMany_slice _ hks s C L hrel
  rw [i1] at hdec
  have hrun := IntCode.run_mqStep_of_follow p ds a hf s L hdec
  refine ⟨_, ?_, i3, i4⟩
  rw [hrun, i2]

/-- The integer contexts `c` (one list per procedure) are the slices of the combined list `C`
in the layout of `JBIG2.Text` with base `base`: `IAx` kind `t` at `base + t.offset` (512),
`IAID` at `base + iaidOffset` (`2^len`). -/
def IntLayout (base len : Nat) (C : Contexts) (c : IntCxs) : Prop :=
  (∀ t : IAxKind, SRel C (base + t.offset) 512 (c.iax t)) ∧
    SRel C (base + iaidOffset) (2 ^ len) c.iaid

/-! ### Refinement contexts -/

/-- `Spec.Refine.validate` accepts only templates that `ofGrTemplate` accepts. -/
theorem validate_template {rp : Spec.Refine.Params} {t : Spec.Refine.Template}
    {offs : Spec.Refine.Offsets} (h : Spec.Refine.validate rp = some (t, offs)) :
    Spec.Refine.Template.ofGrTemplate rp.grTemplate = some t := by
  unfold Spec.Refine.validate at h
  split at h
  · cases h
  · rename_i t' ht
    split at h
    · rcases ho : Spec.Refine.Template.offsets t' rp.atPixels with _ | offs'
      · rw [ho] at h; cases h
      · rw [ho] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ht
    · cases h

/-- The contexts of one row of the refinement encoder are below the template's count. -/
theorem pixelPairs_lt {rp : Spec.Refine.Params} {t : Spec.Refine.Template}
    {offs : Spec.Refine.Offsets} (hv : Spec.Refine.validate rp = some (t, offs)) (ltp : Bool)
    (b : Spec.Bitmap) (y : Nat) :
    ∀ (n x : Nat), ∀ q ∈ Encode.Refine.pixelPairs offs rp.reference rp.refDX rp.refDY ltp b y n x,
      q.1 < t.contextCount
  | 0, _, q, hq => by simp [Encode.Refine.pixelPairs] at hq
  | n + 1, x, q, hq => by
    unfold Encode.Refine.pixelPairs at hq
    split at hq
    · exact pixelPairs_lt hv ltp b y n (x + 1) q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Spec.Refine.contextOf_lt_contextCount hv b x y
      · exact pixelPairs_lt hv ltp b y n (x + 1) q hq

/-- The contexts of the rows of the refinement encoder are below the template's count. -/
theorem rowPairs_lt {rp : Spec.Refine.Params} {t : Spec.Refine.Template}
    {offs : Spec.Refine.Offsets} (hv : Spec.Refine.validate rp = some (t, offs)) (tpgron : Bool)
    (w : Nat) (b : Spec.Bitmap) :
    ∀ (n y : Nat) (ltp : Bool), ∀ q ∈ Encode.Refine.rowPairs t offs rp.reference rp.refDX
      rp.refDY tpgron w b n y ltp, q.1 < t.contextCount
  | 0, _, _, q, hq => by simp [Encode.Refine.rowPairs] at hq
  | n + 1, y, ltp, q, hq => by
    simp only [Encode.Refine.rowPairs, List.mem_append] at hq
    rcases hq with hq | hq | hq
    · split at hq
      · simp only [List.mem_singleton] at hq
        subst hq
        exact Spec.Refine.sltpContext_lt t
      · simp at hq
    · exact pixelPairs_lt hv _ b y w 0 q hq
    · exact rowPairs_lt hv tpgron w b n (y + 1) _ q hq

/-- Every context of the reference refinement encoder is below `Spec.Refine.contextCount`. -/
theorem encode_lt {rp : Spec.Refine.Params} {t : Spec.Refine.Template}
    {offs : Spec.Refine.Offsets} (hv : Spec.Refine.validate rp = some (t, offs))
    (b : Spec.Bitmap) : ∀ q ∈ Encode.Refine.encode rp b, q.1 < Spec.Refine.contextCount rp := by
  intro q hq
  unfold Encode.Refine.encode at hq
  rw [hv] at hq
  simp only [Spec.Refine.contextCount, hv]
  exact rowPairs_lt hv rp.tpgron rp.width b rp.height 0 false q hq

/-- The refinement contexts of an instance fit in the region's `R` (`refineContextCount`). -/
theorem contextCount_le {p : Params} {sym : Spec.Bitmap} {rdw rdh rdx rdy : Int}
    (hr : p.refine = true)
    (hv : (Spec.Refine.validate (Spec.Text.refineParams p sym rdw rdh rdx rdy)).isSome = true) :
    Spec.Refine.contextCount (Spec.Text.refineParams p sym rdw rdh rdx rdy) ≤
      Spec.Text.refineContextCount p := by
  obtain ⟨⟨t, offs⟩, h⟩ := Option.isSome_iff_exists.mp hv
  have ht := validate_template h
  have hg : (Spec.Text.refineParams p sym rdw rdh rdx rdy).grTemplate = p.rTemplate := rfl
  rw [hg] at ht
  simp [Spec.Refine.contextCount, h, Spec.Text.refineContextCount, hr, ht]

/-! ### The arithmetic back end serves the items -/

/-- An item the arithmetic back end serves: a codable integer, a symbol ID below `2^len`, a
refinement region with valid parameters, well formed, of the refinement size, whose contexts
fit below `base` (the slice `[0, base)` of the refinement contexts). -/
def ItemOk (base len : Nat) : Item → Prop
  | .int _ v => IntCodeRoundTrip.IAxInRange v
  | .id v => v < 2 ^ len
  | .ref rp b => (Spec.Refine.validate rp).isSome ∧ b.WF ∧ b.width = rp.width ∧
      b.height = rp.height ∧ Spec.Refine.contextCount rp ≤ base

/-- **The decision-level relation.** Every item is served by the arithmetic back end, and
some combined list `C` in the layout of `JBIG2.Text` holds the refinement contexts (slice
`[0, base)`) and the integer contexts, from which the spec MQ decoder returns exactly the
decisions the encoder wrote for the items. -/
def Ready (base len : Nat) (st : Text.ArithState) (its : List Item) : Prop :=
  (∀ it ∈ its, ItemOk base len it) ∧ ∃ C, SRel C 0 base st.gr ∧ IntLayout base len C st.ints ∧
    (decodeMany st.mq C ((encodeItems base len its).map (·.1))).1 =
      (encodeItems base len its).map (·.2)

private theorem h512 : IntDecode.iaxContexts = 512 := rfl

/-- **The arithmetic back end serves the encoder's items** (C3 and C8 at the decision level
on their slices of one context list, one MQ stream). -/
theorem serves_arith (base len : Nat) :
    Serves (Text.arithSource len) (Ready base len) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st t v rest ⟨hok, C, hg, hl, hdec⟩
    have hv : IntCodeRoundTrip.IAxInRange v := hok _ (List.mem_cons_self ..)
    simp only [encodeItems, List.flatMap_cons] at hdec
    obtain ⟨h1, h2, -⟩ := GenericRoundTrip.decodeMany_split _ _ _ _ hdec
    have hf := IntCodeRoundTrip.iaxProc_follow v hv
    have hfst : (itemPairs base len (.int t v)).map (·.1) =
        ((iaxProc.label (Encode.IntCode.iaxBits v)).map (·.1)).map ((base + t.offset) + ·) := by
      simp [itemPairs, Encode.IntCode.encodeIAx, List.map_map, Function.comp_def]
    have hsnd : (itemPairs base len (.int t v)).map (·.2) = Encode.IntCode.iaxBits v := by
      have := IntCodeRoundTrip.label_snd_exact _ _ _ hf
      simpa [itemPairs, Encode.IntCode.encodeIAx, List.map_map, Function.comp_def] using this
    rw [hfst] at h1 h2
    rw [hsnd] at h1
    obtain ⟨L', hrun, hrel, hfr⟩ := run_slice iaxProc 512 (base + t.offset)
      IntCode.iaxProc_asks _ v hf st.mq C (st.ints.iax t) (hl.1 t) h1
    generalize decodeMany st.mq C (((iaxProc.label (Encode.IntCode.iaxBits v)).map (·.1)).map
      ((base + t.offset) + ·)) = D at h2 hrun hrel hfr
    refine ⟨{ st with
              mq := D.2.1
              ints := { st.ints with iax := fun u => if u = t then L' else st.ints.iax u } },
      ?_, ?_⟩
    · simp only [Text.arithSource, IntCodeEquiv.specCall, IntCodeEquiv.spec_decodeIAx_eq, hrun]
    · refine ⟨fun it hit => hok it (List.mem_cons_of_mem _ hit), _,
        hg.frame hfr (by omega), ⟨fun u => ?_, ?_⟩, h2⟩
      · by_cases e : u = t
        · subst e; simpa using hrel
        · simp only [e, ↓reduceIte]
          refine (hl.1 u).frame hfr ?_
          have := IAxKind.offset_disjoint t u (Ne.symm e)
          rw [h512] at this
          omega
      · refine hl.2.frame hfr ?_
        have := IAxKind.offset_add_le t
        rw [h512] at this
        omega
  · intro st v rest ⟨hok, C, hg, hl, hdec⟩
    have hv : v < 2 ^ len := hok _ (List.mem_cons_self ..)
    simp only [encodeItems, List.flatMap_cons] at hdec
    obtain ⟨h1, h2, -⟩ := GenericRoundTrip.decodeMany_split _ _ _ _ hdec
    have hf := IntCodeRoundTrip.iaidProc_follow len v hv
    have hfst : (itemPairs base len (.id v)).map (·.1) =
        (((iaidProc len).label (Encode.IntCode.iaidBits len v)).map (·.1)).map
          ((base + iaidOffset) + ·) := by
      simp [itemPairs, Encode.IntCode.encodeIAID, List.map_map, Function.comp_def]
    have hsnd : (itemPairs base len (.id v)).map (·.2) = Encode.IntCode.iaidBits len v := by
      have := IntCodeRoundTrip.label_snd_exact _ _ _ hf
      simpa [itemPairs, Encode.IntCode.encodeIAID, List.map_map, Function.comp_def] using this
    rw [hfst] at h1 h2
    rw [hsnd] at h1
    obtain ⟨L', hrun, hrel, hfr⟩ := run_slice (iaidProc len) (2 ^ len) (base + iaidOffset)
      (IntCode.iaidProc_asks len) _ v hf st.mq C st.ints.iaid hl.2 h1
    generalize decodeMany st.mq C ((((iaidProc len).label (Encode.IntCode.iaidBits len v)).map
      (·.1)).map ((base + iaidOffset) + ·)) = D at h2 hrun hrel hfr
    refine ⟨{ st with mq := D.2.1, ints := { st.ints with iaid := L' } }, ?_, ?_⟩
    · simp only [Text.arithSource, IntCodeEquiv.spec_decodeIAID_eq, hrun]
    · refine ⟨fun it hit => hok it (List.mem_cons_of_mem _ hit), _,
        hg.frame hfr (by omega), ⟨fun u => ?_, hrel⟩, h2⟩
      refine (hl.1 u).frame hfr ?_
      have := IAxKind.offset_add_le u
      rw [h512] at this
      omega
  · intro st rp b rest ⟨hok, C, hg, hl, hdec⟩
    obtain ⟨hv, hb, hw, hh, hcc⟩ := hok _ (List.mem_cons_self ..)
    obtain ⟨⟨t, offs⟩, hvt⟩ := Option.isSome_iff_exists.mp hv
    simp only [encodeItems, List.flatMap_cons] at hdec
    obtain ⟨h1, h2, -⟩ := GenericRoundTrip.decodeMany_split _ _ _ _ hdec
    simp only [itemPairs] at h1 h2
    have hks : ∀ k ∈ (Encode.Refine.encode rp b).map (·.1), k < base := by
      intro k hk
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
      exact Nat.lt_of_lt_of_le (encode_lt hvt b q hq) hcc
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
    · simp only [Text.arithSource, hd, Option.map_some]
    · refine ⟨fun it hit => hok it (List.mem_cons_of_mem _ hit), _, i3,
        ⟨fun u => (hl.1 u).frame i4 (by omega), hl.2.frame i4 (by omega)⟩, h2⟩

/-- Fresh contexts are in the layout. -/
theorem layout_fresh (base len : Nat) :
    IntLayout base len (MQ.freshContexts (base + intContextsSize len)) (IntCxs.fresh len) := by
  refine ⟨fun t => ⟨by simp [IntCxs.fresh], ?_, fun k _ => by simp [IntCxs.fresh]⟩,
    ⟨by simp [IntCxs.fresh], ?_, fun k _ => by simp [IntCxs.fresh]⟩⟩
  · have := IAxKind.offset_add_le t
    rw [h512] at this
    simp only [MQ.freshContexts_length, intContextsSize]
    generalize 2 ^ len = m
    omega
  · simp only [MQ.freshContexts_length, intContextsSize]
    generalize 2 ^ len = m
    omega

/-- Fresh refinement contexts are the slice `[0, base)` of fresh combined contexts. -/
theorem refine_fresh (base len : Nat) :
    SRel (MQ.freshContexts (base + intContextsSize len)) 0 base (MQ.freshContexts base) :=
  ⟨by simp, by simp only [MQ.freshContexts_length]; omega, fun _ _ => by simp⟩

/-! ## Validity -/

/-- `intOk` is `IAxInRange`. -/
theorem intOk_iff (v : Int) : intOk v = true ↔ IntCodeRoundTrip.IAxInRange (some v) := by
  simp [intOk, IntCodeRoundTrip.IAxInRange]

/-- Unpacking `Plan.valid`. -/
theorem valid_iff {p : Params} {plan : Plan} :
    plan.valid p = true ↔ intOk plan.dt0 = true ∧ count plan.strips = p.numInstances ∧
      ∀ sp ∈ plan.strips, intOk sp.dt = true ∧ sp.insts ≠ [] ∧
        ∀ i ∈ sp.insts, instOk p i = true := by
  simp only [Plan.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, ne_eq]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨a, b, fun sp h => ⟨(c sp h).1.1, (c sp h).1.2, (c sp h).2⟩⟩
  · rintro ⟨a, b, c⟩
    exact ⟨⟨a, b⟩, fun sp h => ⟨⟨(c sp h).1, (c sp h).2.1⟩, (c sp h).2.2⟩⟩

/-- Unpacking `instOk`. -/
theorem instOk_iff {p : Params} {i : Inst} :
    instOk p i = true ↔ intOk i.s = true ∧ intOk i.t = true ∧ i.id < p.symbols.length ∧
      i.id < 2 ^ p.symCodeLen ∧ refOk p i = true := by
  simp only [instOk, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩; exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩

/-- Unpacking `refOk` for a refined instance. -/
theorem refOk_some {p : Params} {i : Inst} {r : Refinement} (hr : i.refinement = some r)
    (h : refOk p i = true) :
    p.refine = true ∧
      (Spec.Refine.validate (Spec.Text.refineParams p (symbolOf p i.id) r.rdw r.rdh r.rdx
        r.rdy)).isSome = true ∧
      intOk r.rdw = true ∧ intOk r.rdh = true ∧ intOk r.rdx = true ∧ intOk r.rdy = true ∧
      r.bitmap.width = (Spec.Text.refineParams p (symbolOf p i.id) r.rdw r.rdh r.rdx r.rdy).width ∧
      r.bitmap.height =
        (Spec.Text.refineParams p (symbolOf p i.id) r.rdw r.rdh r.rdx r.rdy).height ∧
      r.bitmap.WF := by
  simp only [refOk, hr, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩, l⟩, m⟩⟩ := h
  exact ⟨a, b, c, d, e, f, g, k, l, m⟩

/-- A valid plan meets the item-level conditions. -/
theorem planOk_of_valid {p : Params} {plan : Plan} (hv : plan.valid p = true) :
    PlanOk p plan := by
  obtain ⟨-, hc, hs⟩ := valid_iff.mp hv
  exact ⟨hc, fun sp h => ⟨(hs sp h).2.1, fun i hi =>
    let q := instOk_iff.mp ((hs sp h).2.2 i hi); ⟨q.2.2.1, q.2.2.2.2⟩⟩⟩

/-- Every item of a valid plan is served by the arithmetic back end (refinement contexts at
`[0, refineBase p)`). -/
theorem items_ok {p : Params} {plan : Plan} (hv : plan.valid p = true) :
    ∀ it ∈ items p plan, ItemOk (refineBase p) p.symCodeLen it := by
  obtain ⟨h0, -, hs⟩ := valid_iff.mp hv
  have href : ∀ i : Inst, refOk p i = true →
      ∀ it ∈ refItems p i, ItemOk (refineBase p) p.symCodeLen it := by
    intro i hi it hit
    unfold refItems at hit
    cases hp : p.refine with
    | false => simp [hp] at hit
    | true =>
      cases hri : i.refinement with
      | none =>
        simp only [hp, hri, ↓reduceIte, List.mem_singleton] at hit
        subst hit
        exact (intOk_iff 0).mp (by decide)
      | some r =>
        obtain ⟨-, hval, a, b, c, d, hw, hh, hwf⟩ := refOk_some hri hi
        simp only [hp, hri, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (intOk_iff 1).mp (by decide)
        · exact (intOk_iff _).mp a
        · exact (intOk_iff _).mp b
        · exact (intOk_iff _).mp c
        · exact (intOk_iff _).mp d
        · exact ⟨hval, hwf, hw, hh, contextCount_le hp hval⟩
  have hinst : ∀ (k : IAxKind) (i : Inst), instOk p i = true →
      ∀ it ∈ instItems p k i, ItemOk (refineBase p) p.symCodeLen it := by
    intro k i hi it hit
    obtain ⟨a, b, -, d, e⟩ := instOk_iff.mp hi
    simp only [instItems, tailItems, List.mem_cons, List.mem_append] at hit
    rcases hit with rfl | hit
    · exact (intOk_iff _).mp a
    · rcases hit with hit | hit
      · split at hit
        · simp at hit
        · simp only [List.mem_singleton] at hit
          subst hit
          exact (intOk_iff _).mp b
      · rcases hit with rfl | hit
        · exact d
        · exact href i e it hit
  intro it hit
  simp only [items, List.mem_cons, List.mem_flatMap] at hit
  rcases hit with rfl | ⟨sp, hsp, hit⟩
  · exact (intOk_iff _).mp h0
  · obtain ⟨hdt, -, hi⟩ := hs sp hsp
    simp only [stripItems, List.mem_cons, List.mem_append] at hit
    rcases hit with rfl | hit
    · exact (intOk_iff _).mp hdt
    · rcases hit with hit | hit
      · split at hit
        · simp at hit
        · rename_i i is heq
          simp only [List.mem_append, List.mem_flatMap] at hit
          rcases hit with hit | ⟨j, hj, hit⟩
          · exact hinst _ i (hi i (by rw [heq]; exact List.mem_cons_self ..)) it hit
          · exact hinst _ j (hi j (by rw [heq]; exact List.mem_cons_of_mem _ hj)) it hit
      · have hit' : it = .int .iads none := by simpa using hit
        subst hit'
        exact trivial

/-! ## The round trip -/

/-- **Decision level (arithmetic).** For a valid plan: if the spec MQ decoder, from state `s`
and a combined context list `C` holding the refinement contexts `gr` (slice `[0, R)`,
`R = refineBase p`) and the integer contexts `ints` in the layout of `JBIG2.Text`, returns
exactly the decisions of `encodeArith p plan` for their contexts, then `Spec.Text.decodeArith`
returns the region the plan composes. -/
theorem decodeArith_encode {p : Params} {plan : Plan} (hv : plan.valid p = true)
    (s : State) (C : Contexts) (ints : IntCxs) (gr : Contexts)
    (hg : SRel C 0 (refineBase p) gr) (hl : IntLayout (refineBase p) p.symCodeLen C ints)
    (hdec : (decodeMany s C ((encodeArith p plan).map (·.1))).1 =
      (encodeArith p plan).map (·.2)) :
    ∃ s' ints' gr', Text.decodeArith p s ints gr = some (compose p plan, s', ints', gr') := by
  have hR : Ready (refineBase p) p.symCodeLen ⟨s, ints, gr⟩ (items p plan ++ []) := by
    rw [List.append_nil]
    exact ⟨items_ok hv, C, hg, hl, hdec⟩
  obtain ⟨st', e, -⟩ := decode_items (serves_arith (refineBase p) p.symCodeLen)
    (planOk_of_valid hv) hR
  refine ⟨st'.mq, st'.ints, st'.gr, ?_⟩
  unfold Text.decodeArith
  rw [e]
  rfl

/-- **C9, round trip (arithmetic).** For every text region plan that is valid for the
parameters `p` (`Plan.valid`: SBNUMINSTANCES instances, none in an empty strip, every integer of
magnitude ≤ 4436 + 2³² − 1, symbol IDs below SBNUMSYMS and `2^SBSYMCODELEN`, refined instances
only with SBREFINE = 1, with parameters `Spec.Refine.validate` accepts and a well-formed
refined bitmap of the refined size) — every REFCORNER, TRANSPOSED, SBCOMBOP, SBDEFPIXEL,
SBDSOFFSET and SBSTRIPS, with or without refinement — the specification decoder
(`Spec.Text.decodeArithFresh`: `INITDEC`, every context reset) decodes the bytes of the
reference encoder (`encodeArithBytes`: the plan's decisions in the combined context layout of
`JBIG2.Text`, T.88 `FLUSH`) to the region the plan composes. Built from the item-level
`decode_items`, the decision-level C3 and C8 inversions on the slices of one combined context
list, and C1 (`roundTripFresh`). -/
theorem text_roundTrip {p : Params} {plan : Plan} (hv : plan.valid p = true) :
    Text.decodeArithFresh p (encodeArithBytes p plan) = some (compose p plan) := by
  have c1 := MQRoundTrip.roundTripFresh (contextsSize p) (encodeArith p plan)
  unfold MQ.decodeFresh at c1
  obtain ⟨s', ints', gr', e⟩ := decodeArith_encode hv _ _ (IntCxs.fresh p.symCodeLen)
    (MQ.freshContexts (Text.refineContextCount p)) (refine_fresh _ _) (layout_fresh _ _) c1
  unfold Text.decodeArithFresh encodeArithBytes
  rw [e]
  rfl

/-! ## Checks

Random plans, encoded and decoded (`#guard`, evaluated at elaboration). Each case draws its
parameters from a seed: REFCORNER and TRANSPOSED and SBCOMBOP from the case number (all 8 × 5
combinations), SBDEFPIXEL, SBDSOFFSET (−16 … 15), LOGSBSTRIPS 0 … 2, SBREFINE with
SBRTEMPLATE 0 or 1, 1 … 4 random symbols (SBSYMCODELEN = ⌈log₂ SBNUMSYMS⌉), 1 … 3 strips of
1 … 3 instances, refined instances with random deltas and refined bitmaps.

* Arithmetic: `encodeArithBytes`, then `Spec.Text.decodeArithFresh` and the fast
  `JBIG2.Text.decode` (from `JBIG2.Text.freshContexts`, the same layout) both give `compose`.
* Huffman (standard tables FS B.6, DS B.8, DT B.11, RDW/RDH/RDX/RDY B.14 or B.15, RSIZE B.1,
  SBSYMCODES with ⌈log₂ SBNUMSYMS⌉-bit codes; DT ≥ 1 as B.11 requires): `encodeHuffman`
  padded to a byte boundary, then `Spec.Text.decodeHuffman` (fresh refinement contexts carried
  across refined instances) gives `compose` and leaves only the padding.
* `planOf`: random placed symbols → an ordered, valid plan whose composition is the direct
  combination of the placed symbols (in the plan's order), decoded by both coders.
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

/-- A random `w × h` spec bitmap. -/
private def randBm (w h : Nat) : G Spec.Bitmap := do
  let mut rows : List (List Bool) := []
  for _ in [0:h] do
    let mut row : List Bool := []
    for _ in [0:w] do
      row := row ++ [(← below 2) == 1]
    rows := rows ++ [row]
  return ⟨w, h, rows⟩

/-- ⌈log₂ n⌉. -/
private def clog2 (n : Nat) : Nat := Id.run do
  let mut k := 0
  for _ in [0:64] do
    if 2 ^ k < n then k := k + 1
  return k

/-- Random parameters for case `c` (corner, transposition and operator from `c`); `huff`
keeps SBDSOFFSET small (it does not matter to the coder) and every other field as for the
arithmetic coder. -/
private def randParams (c : Nat) : G Params := do
  let corner := Spec.Text.Corner.ofRefCorner (c % 4)
  let tr := c / 4 % 2 == 1
  let op := [JBIG2.CombOp.or, .and, .xor, .xnor, .replace].getD (c / 8 % 5) .or
  let ns := (← below 4) + 1
  let mut syms : List Spec.Bitmap := []
  for _ in [0:ns] do
    syms := syms ++ [← randBm ((← below 4) + 1) ((← below 4) + 1)]
  let refine := (← below 2) == 1
  let rt ← below 2
  return { width := 10 + (← below 7), height := 8 + (← below 5), numInstances := 0,
           logStrips := ← below 3, refCorner := corner, transposed := tr, combOp := op,
           defPixel := (← below 2) == 1, dsOffset := ← irange (-16) 32, refine,
           rTemplate := rt, rAtPixels := if rt == 0 then [⟨-1, -1⟩, ⟨-1, -1⟩] else [],
           symbols := syms, symCodeLen := clog2 ns }

/-- A random instance (`first`: DFS, else IDS); refined at random when SBREFINE = 1. -/
private def randInst (p : Params) (first : Bool) : G Inst := do
  let s ← if first then irange (-2) 8 else irange (-3) 7
  let t ← below p.strips
  let id ← below p.symbols.length
  if !p.refine || (← below 2) == 0 then return { s, t, id }
  let sym := symbolOf p id
  let rdw ← irange (-(min sym.width 1 : Nat)) 3
  let rdh ← irange (-(min sym.height 1 : Nat)) 3
  let rdx ← irange (-1) 3
  let rdy ← irange (-1) 3
  let b ← randBm ((sym.width : Int) + rdw).toNat ((sym.height : Int) + rdh).toNat
  return { s, t, id, refinement := some { rdw, rdh, rdx, rdy, bitmap := b } }

/-- A random plan of 1 … 3 strips of 1 … 3 instances; DT from `dtLo`. Returns the parameters
with SBNUMINSTANCES set. -/
private def randPlan (p : Params) (dtLo : Int) : G (Params × Plan) := do
  let dt0 ← irange dtLo 3
  let nst := (← below 3) + 1
  let mut strips : List Strip := []
  for _ in [0:nst] do
    let dt ← irange dtLo 3
    let n := (← below 3) + 1
    let mut insts : List Inst := [← randInst p true]
    for _ in [1:n] do
      insts := insts ++ [← randInst p false]
    strips := strips ++ [{ dt, insts }]
  return ({ p with numInstances := count strips }, { dt0, strips })

/-- A fast bitmap with the pixels of a spec bitmap. -/
private def ofSpec (b : Spec.Bitmap) : JBIG2.Bitmap :=
  (List.range b.height).foldl (fun bm y =>
    (List.range b.width).foldl (fun bm x => bm.set x y (b.get x y)) bm)
    (JBIG2.Bitmap.alloc b.width b.height false)

/-- The fast decoder's parameters. -/
private def fastParams (p : Params) : JBIG2.Text.Params :=
  { width := p.width, height := p.height, numInstances := p.numInstances,
    logStrips := p.logStrips, refCorner := p.refCorner, transposed := p.transposed,
    combOp := p.combOp, defPixel := p.defPixel, dsOffset := p.dsOffset, refine := p.refine,
    rTemplate := p.rTemplate, rAtPixels := p.rAtPixels,
    symbols := (p.symbols.map ofSpec).toArray, symCodeLen := p.symCodeLen }

/-- Arithmetic: the plan is valid, and spec and fast decoders give `compose`. -/
private def arithOk (p : Params) (plan : Plan) : Bool :=
  let data := encodeArithBytes p plan
  let fp := fastParams p
  let buf : ByteArray := ⟨data.toArray⟩
  let fast := (JBIG2.Text.decode fp
    (JBIG2.MQ.Dec.init buf 0 buf.size (JBIG2.Text.freshContexts fp))).map (·.1.toSpec)
  plan.valid p && Text.decodeArithFresh p data == some (compose p plan) &&
    fast == some (compose p plan)

/-- The coded standard table B.`n`. -/
private def std (n : Nat) : Huffman.CodedTable :=
  (Huffman.assignCodes (Huffman.standardTables.getD (n - 1) [])).getD []

/-- Standard region tables and SBSYMCODES with `⌈log₂ n⌉`-bit codes (at least 1). -/
private def stdTables (n : Nat) (wide : Bool) : Text.HuffTables :=
  let k := max (clog2 n) 1
  { fs := std 6, ds := std 8, dt := std 11, rdw := std (if wide then 15 else 14),
    rdh := std (if wide then 15 else 14), rdx := std (if wide then 15 else 14),
    rdy := std (if wide then 15 else 14), rsize := std 1,
    symCodes := (Huffman.assignCodes ((List.range n).map fun (i : Nat) =>
      (⟨k, 0, (i : Int), .normal⟩ : Huffman.Line))).getD [] }

/-- Huffman: the plan encodes, and the spec decoder gives `compose` leaving the padding. -/
private def huffOk (p : Params) (plan : Plan) (wide : Bool) : Bool :=
  let tb := stdTables p.symbols.length wide
  match encodeHuffman p tb plan with
  | none => false
  | some bits =>
    let pad := (8 - bits.length % 8) % 8
    match Text.decodeHuffman p tb (bits ++ List.replicate pad false)
        (MQ.freshContexts (Text.refineContextCount p)) with
    | some (b, rest, _) => plan.valid p && b == compose p plan && rest.length == pad
    | none => false

/-- The outcome of a random case. -/
private structure Outcome where
  /-- Both round trips hold. -/
  ok : Bool
  /-- The arithmetic plan refines an instance. -/
  refA : Bool
  /-- The Huffman plan refines an instance. -/
  refH : Bool
  /-- The arithmetic region differs from the blank region. -/
  inked : Bool
  /-- SBDEFPIXEL, LOGSBSTRIPS, SBREFINE, SBRTEMPLATE, the sign of SBDSOFFSET. -/
  fields : Bool × Nat × Bool × Nat × Bool

/-- Case `c` with seed `seed`: arithmetic and Huffman round trips of random plans. -/
private def randCase (seed c : Nat) : Outcome :=
  (do
    let p ← randParams c
    let (pa, plan) ← randPlan p (-1)
    let (ph, planH) ← randPlan p 1
    let wide := (← below 2) == 1
    let hasRef := fun (pl : Plan) => pl.strips.any fun sp => sp.insts.any (·.refinement.isSome)
    return { ok := arithOk pa plan && huffOk ph planH wide, refA := hasRef plan,
             refH := hasRef planH,
             inked := compose pa plan != Spec.Bitmap.new p.width p.height p.defPixel,
             fields := (p.defPixel, p.logStrips, p.refine, p.rTemplate, decide (p.dsOffset < 0)) }
    : G Outcome).run' (seed + c * 7919)

/-- The 40 combinations of REFCORNER, TRANSPOSED and SBCOMBOP, for two seeds. -/
private def cases : List Outcome :=
  (List.range 40).map (randCase 1) ++ (List.range 40).map (randCase 2)

-- Every case round-trips (arithmetic: spec and fast; Huffman: spec).
#guard cases.all (·.ok)
-- Refined instances occurred in both coders; most regions are not blank.
#guard (cases.filter (·.refA)).length ≥ 10 && (cases.filter (·.refH)).length ≥ 10 &&
  (cases.filter (·.inked)).length ≥ 40
-- Every SBDEFPIXEL, LOGSBSTRIPS 0–2, SBREFINE, SBRTEMPLATE and SBDSOFFSET sign occurred.
#guard (cases.map (·.fields.1)).eraseDups.length == 2 &&
  (cases.map (·.fields.2.1)).eraseDups.length == 3 &&
  (cases.map (·.fields.2.2.1)).eraseDups.length == 2 &&
  (cases.map (·.fields.2.2.2.1)).eraseDups.length == 2 &&
  (cases.map (·.fields.2.2.2.2)).eraseDups.length == 2

/-- The direct combination of placed symbols, in the (stable) order `planOf` uses. -/
private def direct (p : Params) (placed : List (Nat × Int × Int)) : Spec.Bitmap :=
  let key := fun (q : Nat × Int × Int) =>
    let sym := symbolOf p q.1
    let (si, ti) := refPoint p.refCorner p.transposed q.2.1 q.2.2 sym.width sym.height
    (ti / (p.strips : Int), si)
  let sorted := placed.mergeSort fun a b =>
    (key a).1 < (key b).1 || ((key a).1 == (key b).1 && (key a).2 ≤ (key b).2)
  sorted.foldl (fun r q => Spec.Bitmap.combine r (symbolOf p q.1) q.2.1 q.2.2 p.combOp)
    (Spec.Bitmap.new p.width p.height p.defPixel)

/-- `planOf` case `c`: random placed symbols (some partly outside the region). -/
private def placedCase (c : Nat) : Bool :=
  (do
    let p ← randParams c
    let p := { p with refine := false }
    let n := (← below 6) + 1
    let mut placed : List (Nat × Int × Int) := []
    for _ in [0:n] do
      placed := placed ++ [(← below p.symbols.length, ← irange (-2) (p.width + 2),
        ← irange (-2) (p.height + 2))]
    let p := { p with numInstances := n }
    let plan := planOf p placed
    return plan.valid p && plan.ordered p && compose p plan == direct p placed &&
      arithOk p plan).run' (c + 101)

-- `planOf`: valid, ordered, composes the placed symbols, and round-trips.
#guard (List.range 40).all placedCase

end Checks

end JBIG2.Spec.TextRoundTrip
