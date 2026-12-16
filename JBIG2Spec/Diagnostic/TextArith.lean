import JBIG2Spec.Diagnostic.Text
import JBIG2Spec.TextEquiv.Arithmetic

/-!
# Arithmetic text regions with exact diagnostics

Plan.md §§4–5 (C9, C11), T.88 (08/2018) 6.4, 6.3, Annexes E and A.
Integer, symbol ID and refinement calls share one MQ stream. The segment
start converts its local position to the absolute offset used in errors.
The same source handles aggregate symbols with previously used contexts.
-/

namespace JBIG2.Spec.Diagnostic.TextArith

open JBIG2.MQ (Dec)
open Spec.Text (ArithState)
open IntCodeEquiv (specCall IntCxs)
open TextEquiv.Arithmetic (Layout integer_sim refine_sim contextCount_le layout_init)

/-- Read arithmetic text codes, retaining each independent context list.
An invalid refinement reports its template at the start of that call. -/
def source (start len : Nat) : Text.Source ArithState where
  int t st :=
    let r := specCall len st.mq st.ints (.iax t)
    .ok (r.1, { st with mq := r.2.1, ints := r.2.2 })
  symbolId st :=
    let r := IntCode.decodeIAID len st.mq st.ints.iaid
    .ok (r.1, { st with mq := r.2.1, ints := { st.ints with iaid := r.2.2 } })
  refine rp st :=
    match Refine.decode rp st.mq st.gr with
    | none => .error (Error.malformed .text (start + st.mq.pos) rp.grTemplate 4)
    | some (bm, mq, gr) => .ok (bm, { st with mq, gr })
  offset st := start + st.mq.pos

variable {start base len : Nat} {d : Dec} {st : ArithState}

/-- C8 on the shared refinement prefix, with the complete error on invalid
parameters and all integer slices preserved on success. -/
theorem refine_rel (rp : JBIG2.Refine.Params) (hp : Refine.contextCount rp.toSpec ≤ base)
    (h : Layout start base len d st) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ Layout start base len x.2 y.2)
      ((JBIG2.Text.arithSource base len).refine rp d)
      ((source start len).refine rp.toSpec st) := by
  have he := refine_sim rp hp h
  simp only [JBIG2.Text.arithSource, Spec.Text.arithSource, source] at he ⊢
  generalize JBIG2.Refine.decode rp d = X at he ⊢
  generalize Refine.decode rp.toSpec st.mq st.gr = Y at he ⊢
  rcases X with _ | ⟨bm, d'⟩ <;> rcases Y with _ | ⟨sbm, mq, gr⟩
  · rw [h.regs.sim.pos]
    exact Eq.refl _
  · exact False.elim he
  · exact False.elim he
  · exact he

/-- Each arithmetic operation preserves the layout and the diagnostic offset. -/
theorem source_sim (start : Nat) (p : JBIG2.Text.Params) (hlen : p.symCodeLen ≤ 63) :
    Text.SourceSim p (JBIG2.Text.arithSource (JBIG2.Text.refineContextCount p) p.symCodeLen)
      (source start p.symCodeLen) (Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen) where
  int t _ _ h := (integer_sim start _ _ hlen).int t _ _ h
  symbolId _ _ h := (integer_sim start _ _ hlen).symbolId _ _ h
  refine hr sym dw dh dx dy _ _ h :=
    refine_rel _ (contextCount_le p hr sym dw dh dx dy) h
  offset _ _ h := h.regs.sim.pos

/-- Arithmetic text decoding from a possibly non-fresh stream, including the
integer and refinement contexts shared with a surrounding dictionary. -/
def decode (start : Nat) (p : Spec.Text.Params) (limits : Option Limits) (st : ArithState) :
    Except Error (Bitmap × ArithState) :=
  Text.decode p limits (source start p.symCodeLen) st

/-- Exact agreement for an aggregate or a region started in any related states. -/
theorem decode_sim {p : JBIG2.Text.Params} (hlen : p.symCodeLen ≤ 63)
    (h : Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen d st) :
    Rel (fun x y => x.1.toSpec = y.1 ∧
        Layout start (JBIG2.Text.refineContextCount p) p.symCodeLen x.2 y.2)
      (JBIG2.Text.decodeE p d) (decode start p.toSpec p.refineLimits st) :=
  Text.decodeWith_sim (source_sim start p hlen) h

/-- The arithmetic region entry point checks dispatch, dimensions, counts
and code length before starting the arithmetic decoder with fresh contexts. -/
def decodeRegion (L : Limits) (hdr : TextRegionHeader) (symbols : List Bitmap)
    (len : Nat) (r : Reader) : Except Error (Bitmap × ArithState) := do
  if hdr.flags.huff then throw (Error.unsupported .text r.pos 0 2)
  JBIG2.Text.checkRegion L hdr symbols.length r.pos
  JBIG2.Text.checkCodeLen L len r.pos
  let p := Spec.Text.Params.ofHeader hdr symbols len
  decode r.pos p (some L)
    ⟨MQ.initdec (MQEquiv.segment r.data r.pos r.stop), IntCxs.fresh len,
      MQ.freshContexts (Spec.Text.refineContextCount p)⟩

/-- Complete result of the region call. The code length bound follows from
the region guard, and the layout describes every final MQ context. -/
theorem region_sim (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    (len : Nat) (r : Reader) :
    Rel (fun x y => x.1.toSpec = y.1 ∧ Layout r.pos
      (JBIG2.Text.refineContextCount (JBIG2.Text.Params.ofHeader hdr symbols len (some L)))
      len x.2 y.2)
      (JBIG2.Text.decodeRegion L hdr symbols len r)
      (decodeRegion L hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len r) := by
  unfold JBIG2.Text.decodeRegion decodeRegion
  simp only [List.length_map, Array.length_toList, bind, Except.bind]
  cases hdr.flags.huff with
  | true => exact Eq.refl _
  | false =>
    cases JBIG2.Text.checkRegion L hdr symbols.size r.pos with
    | error => exact Eq.refl _
    | ok =>
      cases hl : JBIG2.Text.checkCodeLen L len r.pos with
      | error => exact Eq.refl _
      | ok u =>
        cases u
        have hlen := ((JBIG2.Text.checkCodeLen_ok_iff L len r.pos).mp hl).1
        exact decode_sim (p := JBIG2.Text.Params.ofHeader hdr symbols len (some L)) hlen
          (layout_init r.data r.pos r.stop _ len)

/-- Segment callers that discard the final coder still see identical pixels
or the complete diagnostic, including the absolute byte offset. -/
theorem region_eq (L : Limits) (hdr : TextRegionHeader) (symbols : Array JBIG2.Bitmap)
    (len : Nat) (r : Reader) :
    (JBIG2.Text.decodeRegion L hdr symbols len r).map (fun x => x.1.toSpec) =
      (decodeRegion L hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len r).map Prod.fst := by
  have h := region_sim L hdr symbols len r
  generalize JBIG2.Text.decodeRegion L hdr symbols len r = X at h ⊢
  generalize decodeRegion L hdr (symbols.toList.map JBIG2.Bitmap.toSpec) len r = Y at h ⊢
  cases X <;> cases Y <;> simp only [Except.map, Rel] at h ⊢
  · rw [h]
  · rw [h.1]

end JBIG2.Spec.Diagnostic.TextArith
