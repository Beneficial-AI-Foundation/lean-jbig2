import JBIG2Spec.SymbolDict
import JBIG2Encode.IntCode
import JBIG2Encode.Generic
import JBIG2Encode.Refine

/-!
# Checks: arithmetic symbol dictionaries built with the reference encoders (T.88 6.5)

Plan.md §4 (C9), §5.2. End-to-end `#guard`s for `JBIG2.Spec.SymbolDict.decodeArithFresh`
(T.88 6.5.5 with the Annex A integer procedures, the 6.2 generic decoder, the 6.3 refinement
decoder and a nested 6.4 text region on one MQ stream). Kept out of `JBIG2Spec/SymbolDict.lean`
so that the specification does not import the reference encoder (as
`JBIG2Spec/Text/Checks.lean`). Secondary-source caveat: see the module doc of
`JBIG2Spec/SymbolDict.lean`.

A dictionary's data is a list of coded *items* (integers per `IAx` kind, symbol IDs, generic
and refinement bitmaps); each item is encoded by the reference encoders
(`JBIG2.Encode.IntCode.encodeIAx`/`encodeIAID`, `JBIG2.Encode.Generic.encode`,
`JBIG2.Encode.Refine.encode`) in its own context range of one combined context list (`IAx`
kind `t` at `t.offset`, `IAID` at `iaidOffset`, the generic contexts after the `2^len` `IAID`
contexts, the refinement contexts after the 65536 generic ones) and the whole pair list is coded
by `JBIG2.Encode.MQ.encodeFresh`. Each context evolves on its own, so one combined list with
disjoint ranges codes exactly what the spec decoder reads with one list per procedure — and the
generic (resp. refinement, integer) contexts carry over from symbol to symbol on both sides.
-/

namespace JBIG2.Spec.SymbolDict.Checks

open JBIG2.Spec (Bitmap)
open JBIG2.IntDecode (IAxKind iaidOffset)

/-- One coded item of a symbol dictionary. -/
inductive Item where
  /-- An integer (`none` = OOB) with an `IAx` procedure. -/
  | int (t : IAxKind) (v : Option Int)
  /-- A symbol ID. -/
  | id (v : Nat)
  /-- A generic region `b` with parameters `gp`. -/
  | gen (gp : Generic.Params) (b : Bitmap)
  /-- A refinement region `b` with parameters `rp`. -/
  | ref (rp : Refine.Params) (b : Bitmap)

/-- The start of the generic contexts in the combined layout. -/
def genOffset (len : Nat) : Nat := iaidOffset + 2 ^ len

/-- The start of the refinement contexts in the combined layout. -/
def refOffset (len : Nat) : Nat := genOffset len + 65536

/-- The `(context, decision)` pairs of an item in the combined layout. -/
def pairsOf (len : Nat) : Item → List (Nat × Bool)
  | .int t v => (Encode.IntCode.encodeIAx v).map fun cd => (t.offset + cd.1, cd.2)
  | .id v => (Encode.IntCode.encodeIAID len v).map fun cd => (iaidOffset + cd.1, cd.2)
  | .gen gp b => (Encode.Generic.encode gp b).map fun cd => (genOffset len + cd.1, cd.2)
  | .ref rp b => (Encode.Refine.encode rp b).map fun cd => (refOffset len + cd.1, cd.2)

/-- The bytes of a sequence of items (fresh contexts, T.88 `FLUSH`). -/
def encodeItems (len : Nat) (items : List Item) : List UInt8 :=
  Encode.MQ.encodeFresh (refOffset len + 8192) (items.flatMap (pairsOf len))

/-- `#` black, `.` white. -/
def bm (rows : List String) : Bitmap :=
  ⟨(rows.headD "").length, rows.length, rows.map fun r => r.toList.map (· == '#')⟩

/-- Three symbols: 2 × 2, 3 × 2 (height class 2) and 1 × 3 (height class 3). -/
def symA : Bitmap := bm ["##", "#."]
/-- See `symA`. -/
def symB : Bitmap := bm ["###", ".#."]
/-- See `symA`. -/
def symC : Bitmap := bm ["#", ".", "#"]

/-- Direct-coded dictionary: SDTEMPLATE 0 with the nominal AT pixels, 3 new symbols. -/
def direct : Params :=
  { huff := false, refAgg := false, template := 0,
    atPixels := [⟨3, -1⟩, ⟨-3, -1⟩, ⟨2, -2⟩, ⟨-2, -2⟩], rTemplate := 0, rAtPixels := [],
    inputSymbols := [], numNewSyms := 3, numExSyms := 3 }

/-- The height classes of `direct`: HCDH 2, DW 2 (A), DW 1 (B), OOB; HCDH 1, DW 1 (C), OOB. -/
def directClasses (p : Params) : List Item :=
  [.int .iadh (some 2), .int .iadw (some 2), .gen (genericParams p 2 2) symA,
   .int .iadw (some 1), .gen (genericParams p 3 2) symB, .int .iadw none,
   .int .iadh (some 1), .int .iadw (some 1), .gen (genericParams p 1 3) symC, .int .iadw none]

/-- The exported symbols of a dictionary whose data is `classes` then the export runs. -/
def run (p : Params) (classes : List Item) (runs : List Int) : Option (List Bitmap) :=
  (decodeArithFresh p (encodeItems p.codeLen
    (classes ++ runs.map fun r => .int .iaex (some r)))).map (·.exported)

-- Two height classes, three symbols, all exported (runs 0, 3).
#guard run direct (directClasses direct) [0, 3] == some [symA, symB, symC]

-- The new symbols and their decoded sizes.
#guard (decodeArithFresh direct (encodeItems direct.codeLen
    (directClasses direct ++ [.int .iaex (some 0), .int .iaex (some 3)]))).map
    (fun r => (r.newSymbols, r.sizes)) ==
  some ([symA, symB, symC], [(2, 2), (3, 2), (1, 3)])

/-- `direct` with one input symbol and two exported symbols. -/
def withInput : Params :=
  { direct with inputSymbols := [bm ["#"]], numExSyms := 2 }

-- Export subsets over SDINSYMS ++ SDNEWSYMS: runs 1, 2, 1 export A and B; runs 0, 1, 2, 1
-- export the input symbol and C.
#guard run withInput (directClasses withInput) [1, 2, 1] == some [symA, symB]
#guard run withInput (directClasses withInput) [0, 1, 2, 1] == some [bm ["#"], symC]

-- Errors: a run past the end; an export count other than SDNUMEXSYMS.
#guard run withInput (directClasses withInput) [1, 4] == none
#guard run withInput (directClasses withInput) [0, 4] == none

-- SDTEMPLATE 2 (one AT pixel, 1024 contexts).
#guard
  let p := { direct with template := 2, atPixels := [⟨2, -1⟩] }
  run p (directClasses p) [0, 3] == some [symA, symB, symC]

/-- Refinement/aggregate dictionary: inputs A (2 × 2) and D (3 × 1), SDRTEMPLATE 0 with the
nominal AT pixels, two new symbols, both exported. -/
def refAgg : Params :=
  { huff := false, refAgg := true, template := 0, atPixels := [], rTemplate := 0,
    rAtPixels := [⟨-1, -1⟩, ⟨-1, -1⟩], inputSymbols := [symA, bm ["###"]], numNewSyms := 2,
    numExSyms := 2 }

/-- The refinement of A with RDX = RDY = 0. -/
def symX : Bitmap := bm ["#.", "##"]

/-- The aggregate: A at (0, 0) and D at (2, 0) in a 5 × 2 region. -/
def symAgg : Bitmap := bm ["#####", "#...."]

/-- One height class of height 2: X (REFAGGNINST 1: ID 0, RDX 0, RDY 0, the refinement), then
the 5-wide aggregate (REFAGGNINST 2: DT₀ 0, DT 0, DFS 0, ID 0, RI 0, IDS 1, ID 1, RI 0, OOB). -/
def refAggClasses : List Item :=
  [.int .iadh (some 2),
   .int .iadw (some 2), .int .iaai (some 1), .id 0, .int .iardx (some 0), .int .iardy (some 0),
   .ref (refineParams refAgg 2 2 symA 0 0) symX,
   .int .iadw (some 3), .int .iaai (some 2),
   .int .iadt (some 0), .int .iadt (some 0), .int .iafs (some 0), .id 0, .int .iari (some 0),
   .int .iads (some 1), .id 1, .int .iari (some 0), .int .iads none,
   .int .iadw none]

-- Refinement and aggregate symbols; runs 2 (inputs not exported), 2.
#guard run refAgg refAggClasses [2, 2] == some [symX, symAgg]

end JBIG2.Spec.SymbolDict.Checks
