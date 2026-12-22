import JBIG2.Decode

/-!
# Local recovery with diagnostics (Plan.md §4 S5, §7, T.88 6.1, 7.1, 7.2.4, 7.4 and Annex D)

Opt-in decoding follows the strict pipeline in one pass. A recoverable segment
error leaves the open page untouched. This preserves earlier painting as well
as the page's default pixels in the unpainted area. No substitute dictionary,
region or table is installed. Later attempts to use a missing result report
their own errors. Retention releases still apply and a refinement still
consumes its reference. Independent segments continue in the original order.

Only known-length payloads can be skipped. Header framing, graph validation,
page control, unsupported features and resource refusals remain fatal. In
particular, recovery does not provide an alternate reading for draft
one-instance refinements (6.5.8.2.2). A failed refinement/aggregation dictionary
remains fatal. A fatal error returns no partial output.
-/

namespace JBIG2

/-- One skipped payload. The original error offset is relative to its source buffer. -/
structure RecoveryIssue where
  /-- Segment number from the header, including global segments. -/
  segment : Nat
  /-- Page number or zero for a global result. -/
  page : Nat
  /-- Source of the segment in a file or an embedded stream. -/
  source : Source
  /-- Original decoder failure, including all diagnostic fields. -/
  error : Error
  deriving Repr, DecidableEq

/-- A decode and its stream-ordered record of skipped payloads. An empty
record means no recovery was needed. -/
structure Recovered (L : Limits) (α : Type) where
  /-- Decoded output. Inspect the issues before relying on the image. -/
  value : α
  /-- At most one entry for each processed segment. -/
  issues : Array RecoveryIssue := #[]
  /-- Diagnostics respect the caller's segment bound, including globals. -/
  bounded : issues.size ≤ L.maxSegments := by simp

namespace Recovery

open Control

/-- Malformed and truncated payloads can be local failures. A missing or
unreadable dictionary header cannot rule out refinement aggregation. -/
def localFailure (inp : Input) (n : Node) (e : Error) : Bool :=
  n.seg.header.dataLength.isSome &&
  (e.kind == .malformed || e.kind == .truncated) &&
  match inp.dataReader n.seg with
  | .error _ => false
  | .ok r =>
    match n.type with
    | .symbolDict =>
      match parseSymbolDictHeader r with
      | .ok (hd, _) => !hd.flags.refAgg
      | .error _ => false
    | .tables | .patternDict => true
    | t => t.isRegion

/-- Apply releases even when a refinement could not finish using its
intermediate input (7.3.1). Failed segments publish no result. -/
def discard (opt : DecodeOptions) (st : State) (n : Node) : State :=
  let st := match n.type, n.refs with
    | .intermediateRefine, j :: _ | .immediateRefine, j :: _
    | .immediateLosslessRefine, j :: _ => st.release j
    | _, _ => st
  releaseReferred opt st n

/-- The ordinary control step processes each selected node. On a local
error record the failed step, apply releases and use the next segment's
validated range. No search for a resynchronization marker is needed. -/
def walk (L : Limits) (opt : DecodeOptions) (inp : Input) :
    List Node → Nat → State → (issues : Array RecoveryIssue) →
    issues.size ≤ L.maxSegments → Except Error (Recovered L State)
  | [], _, st, issues, h => .ok ⟨st, issues, h⟩
  | n :: rest, i, st, issues, h =>
    if opt.pages.decodes (pageOf n) then
      match Control.step L opt inp st i n with
      | .error e =>
        if localFailure inp n e then
          if room : issues.size + 1 ≤ L.maxSegments then
            let issue : RecoveryIssue := ⟨n.number, pageOf n, n.seg.source, e⟩
            walk L opt inp rest (i + 1) (discard opt st n) (issues.push issue)
              (by rw [Array.size_push]; exact room)
          else .error (.limitExceeded .segments .decode n.seg.headerStart
            (issues.size + 1) L.maxSegments)
        else .error e
      | .ok (.stop st') => .ok ⟨st', issues, h⟩
      | .ok (.cont st') =>
        let next := releaseReferred opt st' n
        match L.check .retainedBytes (next.retained + next.buffered) .page n.seg.dataStart with
        | .error e => .error e
        | .ok _ => walk L opt inp rest (i + 1) next issues h
    else walk L opt inp rest (i + 1) (releaseReferred opt st n) issues h

/-- Finish and order pages using the production control functions. -/
def decodeStructure (L : Limits) (opt : DecodeOptions) (inp : Input) (s : Structure) :
    Except Error (Recovered L (Array Page)) := do
  let out ← walk L opt inp s.nodes.toList 0 {} #[] (Nat.zero_le _)
  let st ← emitAll L out.value 0
  pure ⟨orderPages (pageNumbers s) st.pages, out.issues, out.bounded⟩

end Recovery

/-- Decode a sequential or random-access file with local failure reporting.
Selection and structural checks use strict options. -/
def decodeFileRecovering (L : Limits) (bytes : ByteArray) (pages : PageSelection := .all) :
    Except Error (Recovered L (Array Page)) := do
  let opt := { DecodeOptions.strict with pages }
  let pf ← parseFile L bytes
  let s ← Control.fast.validate L pf opt.graph
  checkSelection s opt.pages
  Recovery.decodeStructure L opt { main := bytes } s

/-- Decode an embedded page with local failure reporting for the main and
optional globals buffers. Strict selection rules apply. -/
def decodeEmbeddedRecovering (L : Limits) (globals : Option ByteArray) (data : ByteArray)
    (pages : PageSelection := .all) : Except Error (Recovered L Page) := do
  let opt := { DecodeOptions.strict with pages }
  let inp : Input := { main := data, globals := globals.getD ByteArray.empty }
  let pf ← parseEmbedded L inp
  let s ← Control.fast.validate L pf.orderEmbedded opt.graph
  let n ← embeddedPage opt s
  let out ← Recovery.decodeStructure L { opt with pages := .only n } inp s
  match out.value.toList with
  | p :: _ => pure ⟨p, out.issues, out.bounded⟩
  | [] => throw (Error.malformed .decode 0 0 1)

end JBIG2
