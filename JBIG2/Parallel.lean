import JBIG2.Decode

/-!
# Parallel page payloads (Plan.md §6.9, T.88 7.1, 7.4.6, clause 8 and Annex D)

The heavy work in an immediate generic segment depends only on the segment bytes and
limits. A second page's payload can therefore run on a pure task while the calling
thread handles the first page. This covers adjacent generic regions on interleaved
pages and the common file layout with end-of-page and page information between them.
Other segments stay sequential. Neither task selection nor a failed lookahead is a
stream validity check.

At most one worker per call is outstanding. Its known-size bitmap is capped at 8 MiB
and must fit the unused retained and decoded budgets at launch. This is transient
scratch space in addition to the sequential decoder's working storage. The original
per-segment limits still guard decoding. Only the stream-order control pass opens,
changes or emits pages, releases references and charges the shared budgets.
`JBIG2Spec/ParallelEquiv.lean` proves equality including the first error.
-/

namespace JBIG2.Parallel

open Control

/-- A segment with a page-independent generic payload (7.4.6). -/
def immediate (n : Node) : Bool :=
  n.type == .immediateGeneric || n.type == .immediateLosslessGeneric

/-- Eligibility of two page payloads. A failed probe or unknown length simply
disables speculation. Width and height refer to the region, not the destination page. -/
def eligible (L : Limits) (opt : DecodeOptions) (inp : Input) (st : State) (a b : Node) : Bool :=
  immediate a && immediate b && pageOf a != 0 && pageOf b != 0 && pageOf a != pageOf b &&
  opt.pages.decodes (pageOf a) && opt.pages.decodes (pageOf b) && b.seg.header.dataLength.isSome &&
  match inp.dataReader b.seg with
  | .error _ => false
  | .ok r =>
    match parseGenericRegionHeader r with
    | .error _ => false
    | .ok (hdr, _) =>
      let w := hdr.region.width
      let h := hdr.region.height
      let size := packedBytes w h
      decide (w ≤ L.maxPageSide ∧ h ≤ L.maxPageSide ∧ w * h ≤ L.maxPageArea ∧
        size ≤ 8388608 ∧ st.retained + st.buffered + size ≤ L.maxRetainedBytes ∧
        st.decoded + st.buffered + size ≤ L.maxDecodedBytes)

/-- Construct the single-use stage record after evaluating the payload. Keeping this
boundary out of line prevents the compiler from moving the decode into the callback. -/
@[noinline] def cached (value : Except Error (RegionInfo × Bitmap)) : Stages :=
  { fast with generic := fun _ _ _ => value }

/-- Prepare the stage record for exactly one node. Control.step still performs its
reader and open-page checks in their usual order before consulting the cached result. -/
def prepare (L : Limits) (inp : Input) (n : Node) : Stages :=
  if immediate n then
    match fast.dataReader inp n.seg with
    | .error _ => fast
    | .ok r => cached (fast.generic (L.forSegment n.seg.dataLen) r n.seg.header.dataLength.isNone)
  else fast

/-- One iteration of Control.walkWith, propagating any earlier stop or error. -/
@[noinline] def advance (L : Limits) (opt : DecodeOptions) (inp : Input)
    (i : Nat) (n : Node) (stages : Stages) : Except Error Next → Except Error Next
  | .ok (.cont st) =>
    if opt.pages.decodes (pageOf n) then
      match Control.step L opt inp st i n stages with
      | .error e => .error e
      | .ok (.stop st') => .ok (.stop st')
      | .ok (.cont st') =>
        let next := releaseReferred opt st' n
        match L.check .retainedBytes (next.retained + next.buffered) .page n.seg.dataStart with
        | .error e => .error e
        | .ok _ => .ok (.cont next)
    else .ok (.cont (releaseReferred opt st n))
  | other => other

/-- Schedule the later segment before running the earlier steps. Always join before
continuing, even if the earlier steps fail. -/
@[noinline] def pair (L : Limits) (opt : DecodeOptions) (inp : Input) (i : Nat) (n : Node)
    (earlier : Unit → Except Error Next) : Except Error Next :=
  let worker := Task.spawn fun _ => prepare L inp n
  let prev := earlier ()
  advance L opt inp i n worker.get prev

/-- Walk validated nodes. Each branch consumes one, two or four nodes and carries
the exact next node index and control state into the tail call. -/
def walk (L : Limits) (opt : DecodeOptions) (inp : Input) :
    List Node → Nat → Except Error Next → Except Error State
  | _, _, .error e => .error e
  | _, _, .ok (.stop st) => .ok st
  | [], _, .ok (.cont st) => .ok st
  | [a], i, .ok (.cont st) => walkWith fast L opt inp [a] i st
  | a :: b :: rest, i, .ok (.cont st) =>
    let init := Except.ok (Next.cont st)
    if eligible L opt inp st a b then
      walk L opt inp rest (i + 2) (pair L opt inp (i + 1) b fun _ =>
        advance L opt inp i a fast init)
    else
      match h : rest with
      | c :: d :: tail =>
        if b.type == .endOfPage && c.type == .pageInfo && eligible L opt inp st a d then
          walk L opt inp tail (i + 4) (pair L opt inp (i + 3) d fun _ =>
            let first := advance L opt inp i a fast init
            let closed := advance L opt inp (i + 1) b fast first
            advance L opt inp (i + 2) c fast closed)
        else walk L opt inp (b :: rest) (i + 1) (advance L opt inp i a fast init)
      | _ => walk L opt inp (b :: rest) (i + 1) (advance L opt inp i a fast init)
termination_by ns _ _ => ns.length
decreasing_by all_goals simp_all <;> omega

/-- Parallel payload walk followed by the standard final page flush and ordering. -/
def decodeStructure (L : Limits) (opt : DecodeOptions) (inp : Input) (s : Structure) :
    Except Error (Array Page) := do
  let st ← walk L opt inp s.nodes.toList 0 (.ok (.cont {}))
  let st ← emitAll L st 0 fast
  pure (orderPages (pageNumbers s) st.pages)

end JBIG2.Parallel

/-- Decode a sequential or random-access file with at most one extra worker for
independent generic regions on different pages. Uses the same limits and options
as `decodeFile`. This is an opt-in entry point. -/
def JBIG2.decodeFileParallel (L : Limits) (bytes : ByteArray) (opt : DecodeOptions := {}) :
    Except Error (Array Page) := do
  let pf ← parseFile L bytes
  let s ← Control.fast.validate L pf opt.graph
  checkSelection s opt.pages
  Parallel.decodeStructure L opt { main := bytes } s
