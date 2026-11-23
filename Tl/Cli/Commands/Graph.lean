/- Dependency and parent writes, graph queries, and cycle evidence. -/
import Tl.Cli.Commands.Shared
import Tl.Kernel.Path

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

private inductive CycleKind
  | blocks | parent | readiness

private def CycleKind.wire : CycleKind → String
  | .blocks => "blocks"
  | .parent => "parent"
  | .readiness => "readiness"

private abbrev CycleMembers := List (List IssueId)

/-- Raw witnesses for both reporting and edge warnings. Keep the probes lazy:
    a write can find a structural witness without computing rollup or the other
    graphs. Read commands already have a rollup and force all three probes. -/
private structure CycleEvidence where
  blocks : Thunk CycleMembers
  parent : Thunk CycleMembers
  readiness : Thunk CycleMembers

private def CycleEvidence.ofGraph (present : List IssueId) (edges : List Edge)
    (readiness : Thunk CycleMembers) : CycleEvidence :=
  { blocks := Thunk.mk fun _ => State.cyclesFastWith present edges .Blocks
    parent := Thunk.mk fun _ => State.cyclesFastWith present edges .Parent
    readiness }

private def View.cycleEvidence (v : View) : CycleEvidence :=
  CycleEvidence.ofGraph v.present v.edges (Thunk.mk fun _ =>
    State.precCyclesFastWith v.rollup v.present v.edges v.pedges v.state)

/-- A readiness witness with the same sorted members as a structural witness
    contributes no additional display row. Edge warnings use the raw evidence. -/
private def CycleEvidence.rows (evidence : CycleEvidence) : List (CycleKind × List IssueId) :=
  let blocks := evidence.blocks.get
  let parents := evidence.parent.get
  let structural := blocks ++ parents
  let readiness := evidence.readiness.get.filter (fun members => !structural.contains members)
  blocks.map (CycleKind.blocks, ·) ++ parents.map (CycleKind.parent, ·) ++
    readiness.map (CycleKind.readiness, ·)

def cmdDepCycles (dirOverride : Option String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let s := v.state
  let evidence := v.cycleEvidence
  let witnesses := evidence.rows
  let rows := witnesses.map fun (kind, issues) =>
    Json.mkObj [("kind", Json.str kind.wire),
                ("issues", Json.arr (issues.map (Json.str ∘ displayId)).toArray)]
  -- the repair verb differs by kind: blocks edges are retracted with
  -- `dep remove`, parent edges with `parent remove`/`parent set`. A witness
  -- contributes the kinds of its *own* cycle relation, not of every present
  -- edge whose endpoints happen to sit inside it — an incidental edge of the
  -- other kind between two members is not part of the reported cycle, and
  -- removing it cannot break that cycle. Structural witnesses carry their
  -- kind by construction (their label); a readiness witness (pure-blocks or
  -- mixed, `precCycles`) contributes a kind only where a *live* ≺-step of
  -- that kind connects two of its members (`liveBlockersSucc` /
  -- `liveChildrenSucc`, probed through the view's hoisted rollup) — every
  -- ≺-step is one of the two kinds and a cyclic ≺-SCC steps inside itself,
  -- so a readiness witness always contributes a kind. The probe runs only
  -- when a readiness row exists; structural-only reports pay nothing.
  let human :=
    if rows.isEmpty then "no cycles"
    else
      let readiness := witnesses.filterMap fun (kind, members) =>
        match kind with | .readiness => some members | _ => none
      let readinessStep (succ : IssueId → List IssueId) : Bool :=
        readiness.any (fun w => w.any (fun i => (succ i).any (fun j => w.contains j)))
      let occursBlocks := !evidence.blocks.get.isEmpty
        || readinessStep (fun i => State.liveSuccE v.rollup v.edges s i)
      let occursParent := !evidence.parent.get.isEmpty
        || readinessStep (fun i =>
            (State.kidsOfEdges v.pedges i).filter
              (fun c => !State.effClosedWith v.rollup s c))
      let hint :=
        match occursBlocks, occursParent with
        | true, false => "break each with `tl dep remove`"
        | false, true => "break each with `tl parent remove` (or move a member with `tl parent set`)"
        | _, _ => "break blocks edges with `tl dep remove` and parent edges with `tl parent remove` (or `tl parent set`)"
      let details := witnesses.map fun (kind, issues) =>
        let members := issues.map fun i =>
          let title := sanitizeSingle ((v.issueData i).title.value.getD "(untitled)")
          s!"  {displayId i}  {title}"
        String.intercalate "\n" (s!"{kind.wire} cycle" :: members)
      String.intercalate "\n" (s!"{witnesses.length} cycle(s) — {hint}" :: details)
  return { data := listPayload "cycles" rows.length rows
           human
           notes }

/-- Number of distinct cycle rows exposed by the graph commands. -/
def View.cycleCount (v : View) : Nat := v.cycleEvidence.rows.length

/-- The diagnostic uses the fold at the transaction's timestamp. For an
    actual edge, endpoints in the same cyclic SCC give a return path for
    that edge (`cycles_same_witness_iff` and `precCycles_same_witness_iff`).
    Readiness reverses blocks edges and excludes closed prerequisites. -/
private def addedEdgeCycleNote (s : State) (edge : Edge) : Option String := do
  let (source, target, kind) := edge
  unless decide (s.edges.Present edge) do none
  let (label, repair, prerequisite) ← match kind with
    | .Blocks => some (CycleKind.blocks, s!"tl dep remove {displayId target} {displayId source}", source)
    | .Parent => some (CycleKind.parent, s!"tl parent remove {displayId target} {displayId source}", target)
    | .Related => none
  let present := s.presentIssues
  let edges := s.presentEdges
  let rollup := Thunk.mk (fun _ => s.effStatusAll)
  let evidence := CycleEvidence.ofGraph present edges (Thunk.mk fun _ =>
    State.precCyclesFastWith rollup.get present edges s.parentEdgesFast s)
  let containing := fun witnesses : CycleMembers =>
    witnesses.find? (fun members => members.contains source && members.contains target)
  let structural := match label with
    | .blocks => evidence.blocks
    | .parent => evidence.parent
    | .readiness => evidence.readiness
  let (reportedKind, members) ←
    if let some members := containing structural.get then
      some (label, members)
    else if State.effClosedWith rollup.get s prerequisite then none
    else (containing evidence.readiness.get).map (fun members => (CycleKind.readiness, members))
  return s!"edge between {displayId source} and {displayId target} closes a {reportedKind.wire} cycle — undo this edge with `{repair}`. Members: {String.intercalate ", " (members.map displayId)}"

private inductive BlocksAction
  | added | removed | noop
  deriving DecidableEq

private def BlocksAction.wire : BlocksAction → String
  | .added => "added"
  | .removed => "removed"
  | .noop => "noop"

/-- The endpoints and action chosen against the locked state. -/
private structure BlocksDecision where
  blocker : IssueId
  dependent : IssueId
  action : BlocksAction

private def BlocksDecision.edge (decision : BlocksDecision) : Edge :=
  (decision.blocker, decision.dependent, .Blocks)

private def BlocksDecision.json (decision : BlocksDecision) : Json :=
  Json.mkObj [("type", Json.str "blocks"), ("from", Json.str (displayId decision.blocker)),
    ("to", Json.str (displayId decision.dependent)), ("status", Json.str decision.action.wire)]

def cmdDepAdd (dirOverride : Option String) (aTok bTok : String) (actor : String) : TlM CmdOut := do
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed, decision) ← transactDeciding (α := BlocksDecision) d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let dependent ← resolveToken s aTok
    let blocker ← resolveToken s bTok
    let decision : BlocksDecision := { blocker, dependent, action := .noop }
    if decide (s.edges.Present decision.edge) then return ([], decision)
    return ([.depAdd decision.edge], { decision with action := .added }))
  let a := displayId decision.dependent
  let b := displayId decision.blocker
  let human :=
    if decision.action == .added then s!"{a} is now blocked by {b}"
    else s!"{a} is already blocked by {b} — nothing to do"
  let cycleNote :=
    if decision.action == .added then
      let post := parsed.foldl (fun s p => Tl.Kernel.apply s p.kernelOp) ctx.loaded.state
      addedEdgeCycleNote post decision.edge
    else none
  return { data := decision.json, human
           notes := freshNotes ++ writeNotes ctx ++ cycleNote.toList
             ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

def cmdDepRemove (dirOverride : Option String) (aTok bTok : String) (actor : String) : TlM CmdOut := do
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, _, decision) ← transactDeciding (α := BlocksDecision) d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let dependent ← resolveToken s aTok
    let blocker ← resolveToken s bTok
    let decision : BlocksDecision := { blocker, dependent, action := .noop }
    let edge := decision.edge
    if !decide (s.edges.Present edge) then return ([], decision)
    return ([.depRemove edge (s.edges.tagsOf edge)], { decision with action := .removed }))
  let a := displayId decision.dependent
  let b := displayId decision.blocker
  let human :=
    if decision.action == .removed then s!"{a} is no longer blocked by {b}"
    else s!"{a} was not blocked by {b} — nothing to do"
  return { data := decision.json, human
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `dep critical` — rank open issues by transitive dependent-count (the proved
    critical-path `weight`, ADR-0004 thm 4): the most-unblocking work first. Only
    issues that block at least one other appear. The weight is computed over the
    hoisted blocks adjacency — the same metric `ready` ranks by. -/
def cmdDepCritical (dirOverride : Option String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let bsrc := v.idx.bsrc  -- already = blocksBySource v.edges (built once in the index)
  let pset := v.idx.presentH
  let n := v.present.length
  let weighted := (v.present.filter (fun i => v.effStatus i == .Open)).filterMap (fun i =>
    let w := State.weightFast bsrc pset n i
    if w == 0 then none else some (i, w))
  let le := fun (a b : IssueId × Nat) =>
    if a.2 != b.2 then decide (b.2 < a.2) else decide (TotalOrd.le a.1 b.1)
  let ranked := weighted.mergeSort le
  let rows := ranked.map (fun (i, w) =>
    Json.mkObj
      [("id", Json.str (displayId i)), ("weight", jnum w),
       ("status", Json.str ((v.effStatus i).wire)),
       ("title", Json.str (sanitizeSingle ((v.issueData i).title.value.getD "")))])
  let data := Json.mkObj [("items", Json.arr rows.toArray), ("count", jnum ranked.length)]
  let human :=
    if ranked.isEmpty then "no open issue blocks another"
    else String.intercalate "\n" (ranked.map (fun (i, w) => s!"  {issueLine v i}  (blocks {w})"))
  return { data, human, notes }

/-- `dep path A B` — a witness `blocks`-edge path from A to B (A transitively
    blocks B), the cycle-breaking aid. Over the proved kernel extractor
    `State.blocksPath` (Tl/Kernel/Path.lean): `found` is true iff B is
    reach+-reachable from A over present blocks edges, and `path` is then a real
    consecutive-edge chain `[A, …, B]` (empty when none). Total on cyclic and
    dangling graphs. JSON `{from,to,path:[ids],found}`; human is an arrow line. -/
def cmdDepPath (dirOverride : Option String) (aTok bTok : String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let a ← MonadExcept.ofExcept (resolveToken v.state aTok)
  let b ← MonadExcept.ofExcept (resolveToken v.state bTok)
  let pathOpt := v.state.blocksPath a b
  let p := pathOpt.getD []
  let data := Json.mkObj
    [("from", Json.str (displayId a)), ("to", Json.str (displayId b)),
     ("path", Json.arr (p.map (Json.str ∘ displayId)).toArray),
     ("found", Json.bool pathOpt.isSome)]
  let human :=
    if pathOpt.isSome then String.intercalate " → " (p.map displayId)
    else s!"no blocks path from {displayId a} to {displayId b}"
  return { data, human, notes }

/-- `dep relate A B` — a symmetric informational link (canonicalized on the
    sorted endpoint pair, since `related` is undirected). Drives nothing (frame
    lemma); filter/display only. -/
def cmdDepRelate (dirOverride : Option String) (aTok bTok : String) (actor : String) : TlM CmdOut := do
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let a ← resolveToken s aTok
    let b ← resolveToken s bTok
    if a == b then .error (.mk' .usage "cannot relate an issue to itself — give two different ids")
    else .ok [.relate (if decide (a ≤ b) then (a, b, EdgeKind.Related) else (b, a, EdgeKind.Related))])
  let _ := parsed
  let s := ctx.loaded.state
  let a ← MonadExcept.ofExcept (resolveToken s aTok)
  let b ← MonadExcept.ofExcept (resolveToken s bTok)
  return { data := Json.mkObj
            [("type", Json.str "related"), ("from", Json.str (displayId a)),
             ("to", Json.str (displayId b)), ("status", Json.str "added")]
           human := s!"{displayId a} and {displayId b} are now related"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `dep unrelate A B` — retract the `related` link. A noop (nothing appended)
    when the pair is not currently related (ADR-0020). -/
def cmdDepUnrelate (dirOverride : Option String) (aTok bTok : String) (actor : String) : TlM CmdOut := do
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let a ← resolveToken s aTok
    let b ← resolveToken s bTok
    let e : Edge := if decide (a ≤ b) then (a, b, EdgeKind.Related) else (b, a, EdgeKind.Related)
    if !decide (s.edges.Present e) then .ok []
    else .ok [.unrelate e (s.edges.tagsOf e)])
  let s := ctx.loaded.state
  let a ← MonadExcept.ofExcept (resolveToken s aTok)
  let b ← MonadExcept.ofExcept (resolveToken s bTok)
  let status := if parsed.isEmpty then "noop" else "removed"
  return { data := Json.mkObj
            [("type", Json.str "related"), ("from", Json.str (displayId a)),
             ("to", Json.str (displayId b)), ("status", Json.str status)]
           human :=
             if parsed.isEmpty then s!"{displayId a} and {displayId b} were not related — nothing to do"
             else s!"{displayId a} and {displayId b} are no longer related"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-! ## parent verbs (reparenting) -/

/-- `tl parent set <child> <parent>`: move `<child>` under `<parent>` (the
    reparent operation). A local courtesy *replace*: it tombstones the
    child's present parent edge(s) other than `<parent>` and adds the new one in
    one transaction, so the child stays single-parented locally (no
    self-inflicted `multiParent`); a concurrent merge can still produce
    multi-parent, which `doctor` reports — never enforced, only reported
    (ADR-0003 §4 / the CRDT rule). Idempotent: a child already solely under
    `<parent>` appends nothing. A direct self-parent is a courtesy refusal;
    longer cycles stay reported by `tl dep cycles`, not rejected (matching
    `dep add`). -/
def cmdParentSet (dirOverride : Option String) (childTok parentTok : String)
    (actor : String) : TlM CmdOut := do
  let (d, replica, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  -- size the stamp budget from a pre-read: at most (present parents to drop) + 1
  -- (the new edge). The build re-derives the exact ops under the lock; a rare
  -- concurrent parent-add to the same child in the window just retries.
  let now ← liftSys (fun e => .mk' .internal s!"clock read failed: {e}") nowMs
  let pre ← readStateCached d false (some now) (replica.map (·.id))
  let budget := match resolveToken pre.state childTok with
    | .ok child => (pre.state.parentsOf child).length + 1
    | .error _ => 1  -- resolution re-runs in the build and surfaces the real error
  let (ctx, parsed) ← transact d (some actor) budget (fun ctx _ => do
    let s := ctx.loaded.state
    let child ← resolveToken s childTok
    let parent ← resolveToken s parentTok
    if parent == child then
      .error (.mk' .usage
        s!"{displayId child} cannot be its own parent — name a different epic in <parent>")
    else
      -- drop every present parent edge of the child except the target, then add
      -- the target if absent (add-wins; the new edge is canonical by stamp)
      let drop := s.presentEdges.filter (fun e =>
        decide (e.2.2 = EdgeKind.Parent ∧ e.2.1 = child) && e.1 != parent)
      let needAdd := !(s.parentsOf child).contains parent
      .ok (drop.map (fun e => .depRemove e (s.edges.tagsOf e))
           ++ (if needAdd then [.depAdd (parent, child, EdgeKind.Parent)] else [])))
  let v := writeNow ctx parsed
  let child ← MonadExcept.ofExcept (resolveToken v.state childTok)
  let parent ← MonadExcept.ofExcept (resolveToken v.state parentTok)
  let replaced := parsed.filterMap (fun p => match p.op with
    | .depRemove (f, _, _) _ => some (displayId f) | _ => none)
  let status := if parsed.isEmpty then "noop" else "set"
  -- the issue object's own `parent` field already reflects the new canonical
  -- parent; `reparent` carries the action metadata
  let data := (issueObj v child).setObjVal! "reparent" (Json.mkObj
    [("status", Json.str status),
     ("replaced", Json.arr (replaced.map Json.str).toArray)])
  let human :=
    if parsed.isEmpty then s!"{displayId child} is already under {displayId parent} — nothing to do"
    else s!"Moved {displayId child} under {displayId parent}"
      ++ (if replaced.isEmpty then "" else s!" (was under {String.intercalate ", " replaced})")
  let added := parsed.findSome? fun p => match p.op with
    | .depAdd edge => some edge
    | _ => none
  let cycleNote := added.bind (addedEdgeCycleNote v.state)
  return { data, human, notes := freshNotes ++ writeNotes ctx ++ cycleNote.toList
    ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `tl parent remove <child> <parent>`: detach `<child>` from `<parent>` —
    retract that one parent edge if present, else a no-op (mirrors
    `dep remove`). To drop a child's only parent is to make it a root. -/
def cmdParentRemove (dirOverride : Option String) (childTok parentTok : String)
    (actor : String) : TlM CmdOut := do
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let child ← resolveToken s childTok
    let parent ← resolveToken s parentTok
    let e : Edge := (parent, child, EdgeKind.Parent)
    if !decide (s.edges.Present e) then .ok []
    else .ok [.depRemove e (s.edges.tagsOf e)])
  let s := ctx.loaded.state
  let child ← MonadExcept.ofExcept (resolveToken s childTok)
  let parent ← MonadExcept.ofExcept (resolveToken s parentTok)
  let v := writeNow ctx parsed
  let status := if parsed.isEmpty then "noop" else "removed"
  let data := (issueObj v child).setObjVal! "reparent" (Json.mkObj
    [("status", Json.str status), ("removed", Json.str (displayId parent))])
  let human :=
    if parsed.isEmpty then s!"{displayId child} was not a child of {displayId parent} — nothing to do"
    else s!"{displayId child} is no longer a child of {displayId parent}"
  return { data, human, notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

end Tl.Cli
