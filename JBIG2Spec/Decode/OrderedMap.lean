module

public import Std.Data.HashMap.Lemmas
import all Std.Data.DHashMap.Raw
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.AdditionalOperations
import all Std.Data.HashMap.Basic
import all Std.Data.HashMap.AdditionalOperations
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.AssocList.Basic
import Std.Data.DHashMap.Internal.WF

/-!
# Order-preserving abstraction of the control maps

Plan.md §§4–5 (C11), T.88 (08/2018) clause 8, end-of-input page emission.
In Lean 4.36 a HashMap.map pass reverses each bucket. Two passes preserve
the entry sequence, including across insertions that resize the map. We need
that stronger statement because the final sort receives the iteration order
of the open pages. These implementation-dependent proofs are local to this file.
-/

namespace JBIG2.OrderedMap

open Std DHashMap.Internal

variable {α β : Type} (f : α → β)

private abbrev Bucket (α : Type) := AssocList Nat (fun _ => α)
private abbrev Buckets (α : Type) := { a : Array (Bucket α) // 0 < a.size }
private abbrev RawMap (α : Type) := Raw₀ Nat (fun _ => α)

private def liftB : Bucket α → Bucket β
  | .nil => .nil
  | .cons k v t => .cons k (f v) (liftB t)

private theorem double (xs : Bucket α) :
    (xs.map (fun _ v => f v)).map (fun _ v => v) = liftB f xs := by
  have go (a b : Bucket β) :
      AssocList.map.go (fun _ (x : β) => x) b (AssocList.map.go (fun _ v => f v) a xs) =
        AssocList.map.go (fun _ v => v)
          (xs.toList.foldr (fun e l => AssocList.cons e.1 (f e.2) l) b) a := by
    induction xs generalizing a with
    | nil => rfl
    | cons k v t ih =>
      simp only [AssocList.map.go, ih, AssocList.toList, List.foldr_cons]
  have fold : xs.toList.foldr (fun e (l : Bucket β) => AssocList.cons e.1 (f e.2) l) .nil =
      liftB f xs := by
    clear go
    induction xs <;> simp [AssocList.toList, liftB, *]
  specialize go .nil .nil
  rw [fold] at go
  exact go

private theorem update (a : Array (Bucket α)) (ha : 0 < a.size) (k : Nat)
    (g : Bucket α → Bucket α) (g' : Bucket β → Bucket β)
    (h : ∀ b, liftB f (g b) = g' (liftB f b)) :
    (updateBucket a ha k g).map (liftB f) =
      updateBucket (a.map (liftB f)) (by simpa using ha) k g' := by
  unfold updateBucket mkIdx
  simp [Array.uset_eq_set, Array.ugetElem_eq_getElem, Array.map_set, h]

private def liftA (a : Buckets α) : Buckets β :=
  ⟨a.1.map (liftB f), by simpa using a.2⟩

private theorem reinsert (a : Buckets α) (k : Nat) (v : α) :
    liftA f (Raw₀.reinsertAux hash a k v) = Raw₀.reinsertAux hash (liftA f a) k (f v) := by
  apply Subtype.ext
  simp only [liftA, Raw₀.reinsertAux_eq]
  exact update f a.1 a.2 k _ _ (fun _ => rfl)

private theorem reinsert_fold (xs : Bucket α) (a : Buckets α) :
    liftA f (xs.foldl (Raw₀.reinsertAux hash) a) =
      (liftB f xs).foldl (Raw₀.reinsertAux hash) (liftA f a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons k v t ih =>
    specialize ih (Raw₀.reinsertAux hash a k v)
    rw [reinsert] at ih
    exact ih

private theorem expand_go (i : Nat) (src : Array (Bucket α)) (a : Buckets α) :
    liftA f (Raw₀.expand.go i src a) =
      Raw₀.expand.go i (src.map (liftB f)) (liftA f a) := by
  -- Use the loop's own decreasing measure. Asking for the private
  -- expand.go.induct here duplicates a generated Std theorem on replay.
  rw [Raw₀.expand.go, Raw₀.expand.go]
  by_cases hi : i < src.size
  · simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map]
    have ih := expand_go (i + 1) (src.set i .nil)
      (src[i].foldl (Raw₀.reinsertAux hash) a)
    simpa only [Array.map_set, liftB, reinsert_fold] using ih
  · simp only [Array.size_map, hi, ↓reduceDIte]
termination_by src.size - i
decreasing_by simp; omega

private theorem expand (a : Buckets α) :
    liftA f (Raw₀.expand a) = Raw₀.expand (liftA f a) := by
  obtain ⟨a, ha⟩ := a
  simp only [Raw₀.expand, liftA, Array.propagateMark_eq, Array.size_map]
  have h := expand_go f 0 a
    ⟨Array.replicate (a.size * 2) .nil, by simp; omega⟩
  simpa only [liftA, Array.map_replicate, liftB] using h

private def liftM (m : RawMap α) : RawMap β :=
  ⟨⟨m.val.size, m.val.buckets.map (liftB f)⟩, by simpa using m.property⟩

private theorem expandIf (m : RawMap α) :
    liftM f m.expandIfNecessary = (liftM f m).expandIfNecessary := by
  obtain ⟨⟨n, a⟩, ha⟩ := m
  have he := expand f ⟨a, ha⟩
  apply Subtype.ext
  simp only [Raw₀.expandIfNecessary, liftM, Array.size_map]
  split
  · rfl
  · exact congrArg (fun d : Buckets β => DHashMap.Raw.mk n d.1) he

private theorem contains (m : RawMap α) (k : Nat) :
    (liftM f m).containsₘ k = m.containsₘ k := by
  have eq (b : Bucket α) : (liftB f b).contains k = b.contains k := by
    induction b <;> simp only [liftB, AssocList.contains, *]
  unfold Raw₀.containsₘ bucket mkIdx liftM
  simp only [Array.size_map, Array.getElem_map, Array.ugetElem_eq_getElem, eq]

private theorem insert (m : RawMap α) (k : Nat) (v : α) :
    liftM f (m.insert k v) = (liftM f m).insert k (f v) := by
  rw [Raw₀.insert_eq_insertₘ, Raw₀.insert_eq_insertₘ, Raw₀.insertₘ, Raw₀.insertₘ, contains]
  split
  · have eq (b : Bucket α) :
        liftB f (b.replace k v) = (liftB f b).replace k (f v) := by
      induction b <;> simp [liftB, AssocList.replace, *]
      split <;> simp_all [liftB]
    apply Subtype.ext
    exact congrArg (DHashMap.Raw.mk m.val.size)
      (update f _ m.property k (AssocList.replace k v) _ eq)
  · rw [expandIf]
    apply congrArg Raw₀.expandIfNecessary
    apply Subtype.ext
    exact congrArg (DHashMap.Raw.mk (m.val.size + 1))
      (update f _ m.property k (AssocList.cons k v) (AssocList.cons k (f v)) (fun _ => rfl))

private theorem erase (m : RawMap α) (k : Nat) :
    liftM f (m.erase k) = (liftM f m).erase k := by
  rw [Raw₀.erase_eq_eraseₘ, Raw₀.erase_eq_eraseₘ, Raw₀.eraseₘ, Raw₀.eraseₘ, contains]
  split
  · have eq (b : Bucket α) : liftB f (b.erase k) = (liftB f b).erase k := by
      induction b <;> simp [liftB, AssocList.erase, *]
      split <;> simp_all [liftB]
    apply Subtype.ext
    exact congrArg (DHashMap.Raw.mk (m.val.size - 1))
      (update f _ m.property k (AssocList.erase k) _ eq)
  · rfl

private theorem filterB (p : Nat → β → Bool) (b a : Bucket α) :
    liftB f (AssocList.filter.go (fun k v => p k (f v)) a b) =
      AssocList.filter.go p (liftB f a) (liftB f b) := by
  induction b generalizing a with
  | nil => rfl
  | cons k v t ih =>
    simp only [AssocList.filter.go, liftB]
    cases p k (f v) <;> exact ih _

private theorem compute (a : Array (Bucket α)) :
    computeSize (a.map (liftB f)) = computeSize a := by
  have eq (b : Bucket α) : (liftB f b).length = b.length := by
    induction b <;> simp_all [liftB]
  unfold computeSize
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  simp only [eq]

private theorem filter (p : Nat → β → Bool) (m : RawMap α) :
    liftM f (m.filter (fun k v => p k (f v))) = (liftM f m).filter p := by
  have eq : AssocList.filter p ∘ liftB f =
      liftB f ∘ AssocList.filter (fun k v => p k (f v)) :=
    funext fun b => (filterB f p b .nil).symm
  obtain ⟨⟨n, a⟩, ha⟩ := m
  apply Subtype.ext
  simp only [Raw₀.filter, liftM, Array.map_map, eq]
  rw [← Array.map_map, compute]

private def raw (m : HashMap Nat α) : RawMap α :=
  ⟨m.inner.inner, DHashMap.Raw.WF.size_buckets_pos _ m.inner.wf⟩

private theorem raw_inj {m n : HashMap Nat α} (h : raw m = raw n) : m = n := by
  obtain ⟨⟨a, _⟩⟩ := m
  obtain ⟨⟨b, _⟩⟩ := n
  have e : a = b := congrArg Subtype.val h
  subst b
  rfl

/-- Map values without changing bucket order. -/
@[expose] public def map (m : HashMap Nat α) : HashMap Nat β :=
  (m.map (fun _ a => f a)).map (fun _ b => b)

private theorem map_raw (m : HashMap Nat α) : raw (map f m) = liftM f (raw m) := by
  apply Subtype.ext
  obtain ⟨⟨⟨n, a⟩, h⟩⟩ := m
  simp only [raw, map, HashMap.map, DHashMap.map, Raw₀.map, liftM, Array.map_map]
  have e : (AssocList.map (fun _ (b : β) => b) ∘
      (AssocList.map (fun _ a => f a) : Bucket α → Bucket β)) = liftB f :=
    funext (double f)
  rw [e]

/-- Abstraction of the initial empty map. -/
public theorem map_empty : map f ∅ = ∅ := by
  apply raw_inj
  rw [map_raw]
  apply Subtype.ext
  simp only [raw, liftM, show (∅ : HashMap Nat α) = HashMap.emptyWithCapacity 8 from rfl,
    show (∅ : HashMap Nat β) = HashMap.emptyWithCapacity 8 from rfl, HashMap.emptyWithCapacity,
    DHashMap.emptyWithCapacity, DHashMap.Raw.emptyWithCapacity, Raw₀.emptyWithCapacity]
  rw [Array.map_replicate]
  rfl

/-- Lookup commutes with the abstraction. -/
public theorem map_get? (m : HashMap Nat α) (k : Nat) :
    (map f m).get? k = (m.get? k).map f := by
  simp [map, HashMap.getElem?_map, Function.comp_def]

/-- Both insertion and replacement preserve the exact abstraction. -/
public theorem map_insert (m : HashMap Nat α) (k : Nat) (v : α) :
    map f (m.insert k v) = (map f m).insert k (f v) := by
  apply raw_inj
  rw [map_raw]
  change liftM f ((raw m).insert k v) = (raw (map f m)).insert k (f v)
  rw [map_raw, insert]

/-- Erasing one key preserves the exact abstraction. -/
public theorem map_erase (m : HashMap Nat α) (k : Nat) :
    map f (m.erase k) = (map f m).erase k := by
  apply raw_inj
  rw [map_raw]
  change liftM f ((raw m).erase k) = (raw (map f m)).erase k
  rw [map_raw, erase]

/-- Filtering on an abstracted field commutes with the abstraction. -/
public theorem map_filter (m : HashMap Nat α) (p : Nat → β → Bool) :
    map f (m.filter (fun k v => p k (f v))) = (map f m).filter p := by
  apply raw_inj
  rw [map_raw]
  change liftM f ((raw m).filter (fun k v => p k (f v))) = (raw (map f m)).filter p
  rw [map_raw, filter]

private theorem list_raw (m : HashMap Nat α) :
    m.toList = (toListModel (raw m).val.buckets).map (fun e => (e.1, e.2)) :=
  Raw.Const.toList_eq_toListModel_map

/-- Entry order, including collisions, is preserved. -/
public theorem map_toList (m : HashMap Nat α) :
    (map f m).toList = m.toList.map (fun e => (e.1, f e.2)) := by
  rw [list_raw, list_raw, map_raw]
  simp only [liftM, toListModel, Array.toList_map, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def]
  congr 1
  funext b
  induction b <;> simp_all [liftB]

/-- The array used for sorting the remaining pages has exactly the same order. -/
public theorem map_toArray (m : HashMap Nat α) :
    (map f m).toArray = m.toArray.map (fun e => (e.1, f e.2)) := by
  apply Array.toList_inj.mp
  simp only [Array.toList_map, HashMap.toList_toArray, map_toList]

end JBIG2.OrderedMap
