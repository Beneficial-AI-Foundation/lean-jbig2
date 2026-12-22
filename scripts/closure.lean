import Lean
import JBIG2

/-!
# Decoder totality audit (Plan §§3–4, S2, T.88 Annex D)

Run after building the libraries, with `lake env lean scripts/closure.lean`.
All checks run during elaboration. See docs/totality.md for scope and trust.
-/

open Lean

namespace DecoderClosure

private def roots := #[``JBIG2.decodeFile, ``JBIG2.decodeEmbedded, ``JBIG2.decodeFileParallel,
  ``JBIG2.decodeFileLenient, ``JBIG2.decodeEmbeddedLenient,
  ``JBIG2.decodeFileRecovering, ``JBIG2.decodeEmbeddedRecovering]

private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

-- Instances for safe optional indexing also package a bang operation. These are
-- individual incoming edges, checked even if the target was previously visited.
private def supportEdges : List (Name × Name) := [
  (`Array.instGetElem?NatLtSize, `Array.get!Internal),
  (`List.instGetElem?NatLtLength, `List.get!Internal),
  (`List.get!Internal, `List.get!Internal._f),
  (`List.get!Internal._f, `panicWithPosWithDecl),
  (`List.instLawfulGetElemNatLtLength, `GetElem?.getElem!),
  (`LawfulGetElem.mk, `GetElem?.getElem!),
  (`LawfulGetElem.mk, `LawfulGetElem.getElem!_def._autoParam),
  (`panicWithPosWithDecl, `panic),
  (`panicWithPosWithDecl, `mkPanicMessageWithDecl),
  (`panic, `panicCore)]

private def forbiddenEdge (src dst : Name) : Bool :=
  let s := dst.toString
  (s.contains "!" || s.contains "panic" || s.contains "Panic") &&
    !supportEdges.contains (src, dst)

-- Regression cases: an already seen primitive cannot be called by a decoder.
#guard forbiddenEdge `JBIG2.decodeFile `GetElem?.getElem!
#guard forbiddenEdge `JBIG2.decodeEmbedded `panicCore
#guard !forbiddenEdge `JBIG2.pageNumbers `GetElem?.getElem?

private def forbiddenName (n : Name) : Bool :=
  [`IO, `EIO, `BaseIO, `Float, `Float32, `FloatArray, `Float32Array,
   `Lean.Order.fix, `Lean.Order.lfp_monotone,
   `outOfBounds, `dbgTrace, `dbgTraceIfShared, `GetElem?.rec].any (·.isPrefixOf n) ||
    n.toString.contains "unsafe" || n.toString.contains "Unsafe"

-- The projection itself is present in the closure of LawfulGetElem. Detect
-- direct kernel projections as well as references to the projection constant.
private def bangProjection (e : Expr) : Bool :=
  (e.find? fun | .proj `GetElem? 2 _ => true | _ => false).isSome

private def dependencies (info : ConstantInfo) : NameSet := Id.run do
  let mut ds := info.getUsedConstantsAsSet
  if let .recInfo v := info then
    for rule in v.rules do
      ds := (ds.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
  return ds

private def owner (env : Environment) (n : Name) : CoreM Name := do
  let some idx := env.getModuleIdxFor? n | throwError "closure: missing import for {n}"
  let some mod := env.header.moduleNames[idx.toNat]? | throwError "closure: missing module for {n}"
  return mod.getRoot

private def toolchainModule (n : Name) : Bool := [`Init, `Std, `Lean].contains n

private def audit : CoreM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  unless roots.size == 7 do throwError "closure: missing root"
  for root in roots do
    let some (.defnInfo _) := kernel.find? root | throwError "closure: expected definition {root}"
    unless (← owner env root) == `JBIG2 do throwError "closure: wrong root module {root}"
    let axs ← collectAxioms root
    unless axs.all (allowedAxioms.contains ·) do
      throwError "closure: {root} depends on {axs}"
    logInfo m!"closure: {root} axioms {axs}"
  let mut queue := roots
  let mut seen := NameSet.ofList roots.toList
  let mut checked : Nat := 0
  let mut project : Nat := 0
  let mut exts : Nat := 0
  let mut impls : Nat := 0
  let mut rewrites : Nat := 0
  -- All roots and dependencies are imported. Each enters the queue at most once.
  for i in [:kernel.constants.map₁.size] do
    let some n := queue[i]? | break
    let some info := kernel.find? n | throwError "closure: unknown declaration {n}"
    let mod ← owner env n
    let localDecl := [`JBIG2, `JBIG2Spec].contains mod
    unless localDecl || toolchainModule mod do
      throwError "closure: unexpected module root {mod} for {n}"
    if localDecl then project := project + 1
    if info.isPartial || info.isUnsafe || forbiddenName n then
      throwError "closure: forbidden declaration {n}"
    if let .axiomInfo _ := info then
      unless allowedAxioms.contains n do throwError "closure: unexpected assumption {n}"
    if let .opaqueInfo _ := info then
      unless [`Lean.opaqueId, `System.Platform.getNumBits, `String.Internal.append].contains n do
        throwError "closure: unexpected opaque {n}"
    if n != `GetElem?.getElem! && (bangProjection info.type ||
        (info.value? true).any bangProjection) then
      throwError "closure: unchecked indexing projection in {n}"
    if localDecl && isNoncomputable env n then
      throwError "closure: noncomputable project declaration {n}"
    if isExtern env n then
      if localDecl then throwError "closure: project extern {n}"
      exts := exts + 1
    if let some r := Compiler.getImplementedBy? env n then
      unless (isCtorIdxCore? env n).isSome && r == .str n "_impl" ||
          (!localDecl && toolchainModule (← owner env r)) do
        throwError "closure: unexpected replacement {n} → {r}"
      impls := impls + 1
    if let some e := (Compiler.CSimp.ext.getState env).map.find? n then
      if localDecl || !toolchainModule (← owner env e.thmName) ||
          !toolchainModule (← owner env e.toDeclName) then
        throwError "closure: unexpected compiler rewrite of {n} via {e.thmName}"
      rewrites := rewrites + 1
    for d in dependencies info do
      if forbiddenEdge n d then throwError "closure: forbidden edge {n} → {d}"
      unless seen.contains d do
        queue := queue.push d
        seen := seen.insert d
    checked := checked + 1
  unless checked == queue.size do throwError "closure: incomplete traversal"
  logInfo m!"closure: OK ({checked} declarations, {project} project, {exts} extern, \
    {impls} implemented_by, {rewrites} csimp)"

set_option maxHeartbeats 8000000 in
run_cmd Elab.Command.liftCoreM audit

end DecoderClosure
