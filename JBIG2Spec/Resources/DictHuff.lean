import JBIG2Spec.Resources.DictStep
import JBIG2Spec.Resources.Referred
import JBIG2Spec.Resources.Export

/-!
# Huffman dictionary source resources (T.88 6.5)

Track the remaining input extent in addition to context size, backing data
and segment endpoint. This lets later collective MMR calls use the initial
segment's remaining bytes even after nested text. Attempted table reads and
raw bits use the same meters as standalone text. A refinement charges its
packed request conservatively, including on a failed RSIZE read.
-/

namespace JBIG2.Resources

open SymbolDict
open Huffman (FastTable)
open Text (HuffState)

variable {L : Limits} {p : Params} {tb : HuffTables} {agg : Text.HuffTables}
  {data : ByteArray} {stop size extent : Nat} {s u : HuffState}

/-- Strong enough to reuse a single collective slice budget throughout a
dictionary, even when the input starts in the middle of a larger buffer. -/
def DictHuffInv (data : ByteArray) (stop size extent : Nat) (s : HuffState) : Prop :=
  HuffRetained data stop size s ∧ s.br.stop - s.br.bpos / 8 ≤ extent

theorem dictHuff_init (r : Reader) (gr : ByteArray) :
    DictHuffInv r.data r.stop gr.size (r.stop - r.pos)
      ⟨BitReader.ofReader r .symbolDict,gr⟩ := by
  exact ⟨⟨rfl,rfl,rfl⟩, by simp [BitReader.ofReader]⟩

theorem DictHuffInv.advance (hs : DictHuffInv data stop size extent s)
    (hu : HuffRetained data stop size u) (pos : s.br.bpos ≤ u.br.bpos) :
    DictHuffInv data stop size extent u := by
  have := hs.2
  have h := hs.1.2.1
  have j := hu.2.1
  exact ⟨hu, by omega⟩

theorem DictHuffInv.int (hs : DictHuffInv data stop size extent s)
    {ft : FastTable} (ht : TextTable L ft) {v : Option Int}
    (ok : Text.huffInt ft s = .ok (v,u)) : DictHuffInv data stop size extent u := by
  apply hs.advance ((hs.1.int ht).2 v u ok)
  unfold Text.huffInt at ok
  split at ok
  · rename_i _ _ eq
    cases ok
    exact ((FastBound.decode ht s.br).2.2 _ _ eq).2.2.2.1
  · cases ok

theorem DictHuffInv.read (hs : DictHuffInv data stop size extent s)
    {n v : Nat} {br : BitReader} (ok : s.br.readBits n = .ok (v,br)) :
    DictHuffInv data stop size extent {s with br} := by
  obtain ⟨b,eq,_,pos,d,e,_⟩ :=
    BitReader.readBits_ok (Spec.HuffmanEquiv.readBits_spec ok).1
  rw [ok] at eq
  cases eq
  exact hs.advance ⟨d.trans hs.1.1, e.trans hs.1.2.1, hs.1.2.2⟩
    (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_of_eq pos.symm))

theorem DictHuffInv.raw (hs : DictHuffInv data stop size extent s)
    {n : Nat} {v : Option Int} (ok : Text.rawInt n s = .ok (v,u)) :
    DictHuffInv data stop size extent u := by
  unfold Text.rawInt at ok
  split at ok
  · rename_i _ _ eq
    cases ok
    exact hs.read eq
  · cases ok

theorem DictHuffInv.refine (hs : DictHuffInv data stop size extent s)
    (ht : TextTable L agg.rsize) {rp : Refine.Params} (dims : Dims L rp.width rp.height) :
    (meterHuffRefine agg rp s).work ≤ huffRefineCap L ∧
    DictBitmapPost (DictHuffInv data stop size extent) rp.width rp.height
      (Text.huffRefine agg rp s) := by
  obtain ⟨work, slice, post⟩ := meterHuffRefine_bounds ht dims hs.1
  refine ⟨work, ?_⟩
  intro b u ok
  rw [← meterHuffRefine_eq ht] at ok
  obtain ⟨w,h,kept,a,z,run,endPos⟩ := post b u ok
  obtain ⟨start,le,_⟩ := slice a z run
  exact ⟨w,h,hs.advance kept (by omega)⟩

/-- The nested text source preserves the collective extent budget through
every operation, including raw reads, symbol codes and aligned slices. -/
theorem dictHuff_text {tp : Text.Params} (ht : TextTables L agg) (strips : tp.logStrips ≤ 3)
    (data : ByteArray) (stop size extent : Nat) :
    TextContract L (Text.huffSource tp agg) (DictHuffInv data stop size extent)
      (huffTextCharges tp agg) (huffTextCap L) where
  int t s hs := by
    refine ⟨((huffText_contract ht strips data stop size).int t s hs.1).1, ?_⟩
    intro v u ok
    cases t with
    | iadt => exact hs.int ht.dt ok
    | iafs => exact hs.int ht.fs ok
    | iads => exact hs.int ht.ds ok
    | iait => exact hs.raw (n := tp.logStrips) ok
    | iari => exact hs.raw (n := 1) ok
    | iardw => exact hs.int ht.rdw ok
    | iardh => exact hs.int ht.rdh ok
    | iardx => exact hs.int ht.rdx ok
    | iardy => exact hs.int ht.rdy ok
    | _ => cases ok
  symbolId s hs := by
    obtain ⟨work, post⟩ := (huffText_contract ht strips data stop size).symbolId s hs.1
    refine ⟨work, ?_⟩
    intro id u ok
    apply hs.advance (post id u ok)
    simp only [Text.huffSource] at ok
    split at ok
    · rename_i _ _ eq
      split at ok
      · cases ok
      · cases ok
        exact ((ht.symCodes.decode s.br).2.2 _ _ eq).2.2.2.1
    · cases ok
    · cases ok
  refine rp s hs d := hs.refine ht.rsize d

/-- The only export table is B.1. Its work cap is independent of all the
selected tables and holds for arbitrary initial readers. -/
theorem dictHuff_B1 : FastBound fastB1 22 9 32 :=
  (meteredStandard_eq (List.getElem_mem (l := Spec.Huffman.standardTables)
    (n := 0) (by decide))).2.2

theorem dictHuff_B15 : FastBound fastB15 22 9 32 :=
  (meteredStandard_eq (List.getElem_mem (l := Spec.Huffman.standardTables)
    (n := 14) (by decide))).2.2

def dictHuffCharges (p : Params) (tb : HuffTables) (agg : Text.HuffTables) :
    DictCharges HuffState where
  int t s := match t with
    | .iadh => (meteredDecode tb.dh s.br).1
    | .iadw => (meteredDecode tb.dw s.br).1
    | .iaai => (meteredDecode tb.aggInst s.br).1
    | .iaex => (meteredDecode fastB1 s.br).1
    | .iardx | .iardy => (meteredDecode fastB15 s.br).1
    | _ => 1
  symbolId s := (meteredRead s.br 0 (max p.codeLen 1)).1
  direct _ _ _ := (1,0)
  refine rp s := ((meterHuffRefine agg rp s).work, packed rp.width rp.height)
  aggregate tp s :=
    let m := meterTextLoop tp (Text.huffSource tp agg) (huffTextCharges tp agg) s
    (m.work, m.bytes)

def dictHuffCap (L : Limits) : DictCap where
  int := huffReadBudget (textLines L) 255
  symbolId := 63
  direct := 1
  refine := huffRefineCap L
  aggregate := textRegionWork L (huffTextCap L)

theorem dictHuff_export (p : Params) (tb : HuffTables) (agg : Text.HuffTables)
    (s : HuffState) :
    (dictHuffCharges p tb agg).int .iaex s ≤ huffReadBudget 22 32 :=
  (dictHuff_B1.decode s.br).2.1

theorem DictHuffInv.integer (hs : DictHuffInv data stop size extent s)
    {ft : FastTable} (ht : TextTable L ft) :
    (meteredDecode ft s.br).1 ≤ huffReadBudget (textLines L) 255 ∧
    ∀ v u, Text.huffInt ft s = .ok (v,u) → DictHuffInv data stop size extent u :=
  ⟨(FastBound.decode ht s.br).2.1, fun _ _ ok => hs.int ht ok⟩

/-- The dictionary uses raw IDs of at least one bit. Direct symbol decoding
is an immediate error for this source. Collective bitmaps use the separate
class meter. -/
theorem dictHuff_contract (limits : p.limits = some L) (width : p.codeLen ≤ 63)
    (tables : DictTables L tb) (fixed : TextTables L agg)
    (data : ByteArray) (stop size extent : Nat) :
    DictContract L p (huffSource p tb agg) (DictHuffInv data stop size extent)
      (dictHuffCharges p tb agg) (dictHuffCap L) where
  int t s hs := by
    have b1 : TextTable L fastB1 :=
      dictHuff_B1.weaken (Nat.le_max_left ..) (by decide) (by decide)
    have b15 : TextTable L fastB15 :=
      dictHuff_B15.weaken (Nat.le_max_left ..) (by decide) (by decide)
    cases t with
    | iadh => exact hs.integer tables.dh
    | iadw => exact hs.integer tables.dw
    | iaai => exact hs.integer tables.aggInst
    | iaex =>
      simp only [dictHuffCharges, dictHuffCap, huffSource]
      exact hs.integer b1
    | iardx | iardy =>
      simp only [dictHuffCharges, dictHuffCap, huffSource]
      exact hs.integer b15
    | _ =>
      exact ⟨by change 1 ≤ huffReadBudget (textLines L) 255; unfold huffReadBudget; omega,
        fun _ _ eq => by cases eq⟩
  symbolId s hs := by
    have raw := (meteredRead_eq s.br (max p.codeLen 1)).2
    refine ⟨Nat.le_trans raw (show max p.codeLen 1 ≤ 63 by omega), ?_⟩
    intro id u ok
    simp only [huffSource] at ok
    split at ok
    · rename_i _ _ eq
      cases ok
      exact hs.read eq
    · cases ok
  direct _ _ _ _ _ :=
    ⟨Nat.le_refl _, Nat.zero_le _, fun _ _ eq => by cases eq⟩
  refine _ _ hs dims := by
    obtain ⟨w,post⟩ := hs.refine fixed.rsize dims
    exact ⟨w,Nat.le_refl _,post⟩
  aggregate w h n syms s hs dims count fits := by
    have nested := dictHuff_text (tp := aggParams p w h n syms) fixed
      (show 0 ≤ 3 by decide) data stop size extent
    exact nested.dictAggregate limits hs dims count fits

/-- Directly applicable to the source constructed in `decodeHuffman`.
The checked header supplies both the code length and the aggregate tables.
No assumptions on the length or contents of the remaining reader. -/
theorem dictHuff_checked {hd : SymbolDictHeader} {inputs : Array Bitmap} {off : Nat}
    (checked : checkDict L hd inputs.size off = .ok ()) (tables : DictTables L tb)
    (data : ByteArray) (stop size extent : Nat) :
    let p := Params.ofHeader hd inputs (some L)
    DictContract L p (huffSource p tb (aggTables p)) (DictHuffInv data stop size extent)
      (dictHuffCharges p tb (aggTables p)) (dictHuffCap L) :=
  dictHuff_contract rfl (checkDict_codeFits checked).1 tables
    (TextTables.aggregate checked) data stop size extent

theorem dictHuff_exports (p : Params) (tb : HuffTables) (agg : Text.HuffTables)
    (st : Loop) (s : HuffState) (total : p.total ≤ L.maxSymbolsTotal) :
    let m := meteredExports p (huffSource p tb agg) ((dictHuffCharges p tb agg).int .iaex) st s
    m.calls + m.cost + m.indices + m.lookups + m.selected ≤
      Spec.SymbolDict.exportRunLimit L.maxSymbolsTotal * (1 + huffReadBudget 22 32) +
        3 * L.maxSymbolsTotal ∧ m.indices + m.selected ≤ 2 * L.maxSymbolsTotal :=
  exports_limits L p _ (dictHuff_export p tb agg) st s total

/-- At a class boundary the same invariant carries through the collective
path, including an empty class or a non-collective dictionary. -/
theorem dictHuff_collective (limits : p.limits = some L) (tables : DictTables L tb)
    (agg : Text.HuffTables) (h : Nat) (ws : Array Nat) (syms : Array Bitmap)
    (hs : DictHuffInv data stop size extent s) (cuts : CutSizes L h ws)
    (fits : ∀ b ∈ syms, Fits L b) :
    let m := meterCollectiveClass p tb h ws syms s
    m.out = finishClass p (huffSource p tb agg) h ws syms s ∧
    m.bytes ≤ collectiveClassBytes L ws.size ∧
    m.work ≤ collectiveClassWork L extent (textLines L) 255 ws.size ∧
    ∀ out u, m.out = .ok (out,u) →
      out.size = syms.size + (if p.collective then ws.size else 0) ∧
      (∀ b ∈ out, Fits L b) ∧ DictHuffInv data stop size extent u := by
  obtain ⟨eq,bytes,work,post⟩ :=
    collectiveClass_bound limits tables.bmSize agg h ws syms s hs.2 cuts fits
  refine ⟨eq,bytes,work,?_⟩
  intro out u ok
  obtain ⟨n,f,rem,gr,endpoint,arr⟩ := post out u ok
  exact ⟨n,f,⟨arr.trans hs.1.1,endpoint.trans hs.1.2.1,
    (congrArg ByteArray.size gr).trans hs.1.2.2⟩,rem⟩

end JBIG2.Resources
