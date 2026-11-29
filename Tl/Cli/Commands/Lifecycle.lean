/- Issue creation, claims, status transitions, and deferral. -/
import Tl.Cli.Commands.Sync
import Tl.Kernel.Claim

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

def cmdCreate (dirOverride : Option String) (title : Title) (priority : Option Nat)
    (description : Option String) (slug : Option Slug) (actor : String)
    (blockedBy blocks parents related : List String) : TlM CmdOut := do
  let edgeCount := blockedBy.length + blocks.length + parents.length + related.length
  let prio : Option (Fin 5) := priority.map (fun p => ⟨min p 4, Nat.lt_succ_of_le (Nat.min_le_right p 4)⟩)
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor)
    (1 + edgeCount) (fun ctx stamps => do
      let some st := stamps.head? | .error (.mk' .internal "no stamp")
      let id := mintIssueId st
      let resolveAll (toks : List String) : Except Tl.Error (List IssueId) :=
        toks.mapM (resolveToken ctx.loaded.state)
      let bby ← resolveAll blockedBy
      let bls ← resolveAll blocks
      let pars ← resolveAll parents
      let rels ← resolveAll related
      let edgeOps : List WireOp :=
        bby.map (fun b => .depAdd (b, id, EdgeKind.Blocks))
        ++ bls.map (fun c => .depAdd (id, c, EdgeKind.Blocks))
        ++ pars.map (fun e => .depAdd (e, id, EdgeKind.Parent))
        ++ rels.map (fun r =>
            .relate (if decide (id ≤ r) then (id, r, EdgeKind.Related)
                     else (r, id, EdgeKind.Related)))
      .ok (WireOp.create id
        { title := some title.value, priority := prio, description := description.map some,
          slug := slug.map (some ∘ Slug.value) }
        :: edgeOps))
  let v := writeNow ctx parsed
  let some newId := parsed.head?.bind (fun p =>
      match p.op with | .create i _ => some i | _ => none)
    | throw (.mk' .internal "create wrote no create record")
  return { data := issueObj v newId
           human := s!"Created {displayId newId}  {sanitizeSingle title.value}"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- After a durable claim, re-derive the echo from the freshly-synced state via
    `reload`; if that reload fails (a transient FS / clock-read error), fall back to
    the post-write `fallback` view with a disclosure note — a durable claim must
    never report failure (an exit-code-branching agent would spuriously retry into a
    second claim). Extracted so the fallback branch is unit-testable without
    injecting a real FS failure. -/
def reloadOrFallback (reload : TlM View) (fallback : View) (i : IssueId) :
    TlM (View × List String) :=
  try (do let vf ← reload; pure (vf, ([] : List String)))
  catch e =>
    pure (fallback, [s!"the claim is recorded but the post-sync reload failed ({e.message}); this echo reflects local state — re-read with `tl show {displayId i}`"])

/-- The `claim` partial-survival explanation: the assignee write held but the
    status write lost. Worded from the ACTUAL winning status so it can never
    contradict itself: when that winner is itself `in_progress` (a concurrent
    equivalent write — e.g. a status-carrying imported or crafted `create`
    outstamping the claim), there is nothing to repair and the line says so,
    instead of the impossible "the issue is in_progress, not in_progress".
    Extracted so each status branch is unit-testable without staging the rare
    concurrent fold that reaches it through the command. -/
def partialClaimMessage (i : IssueId) (actor : String) (st : Status) : String :=
  if st == .InProgress then
    s!"claim of {displayId i} was superseded — {sanitizeSingle actor} still holds the assignee and the issue is already in_progress: this claim's own status write lost to a concurrent equivalent one; no action needed unless `tl log {displayId i}` shows a writer you don't expect"
  else
    s!"claim of {displayId i} was superseded — {sanitizeSingle actor} still holds the assignee, but a concurrent write outstamped the status: the issue is {statusWire st}, not in_progress; run `tl show {displayId i}` to inspect, then reopen or re-claim if the work is still intended"

def cmdClaim (dirOverride : Option String) (tok : String) (actor : String)
    (sync verify steal : Bool) (staleArg : Option String) : TlM CmdOut := do
  -- `--stale` only sets the window for `--steal`; alone it is a usage error so a
  -- typo (`--stale 1h` without `--steal`) never silently does a plain claim.
  if staleArg.isSome && !steal then
    throw (.mk' .usage "--stale sets the staleness window for --steal — pass --steal too, or drop --stale")
  -- freshness preflight (ADR-0001 §5): with --sync/--verify, reconcile against
  -- the remote before the take, so the not-claimable check sees the freshest
  -- reachable state. --verify warns-and-degrades when no remote is configured
  -- (it still checks against the freshest local state, via preWriteRefresh below).
  let preNotes ← if sync || verify then do
      let d0 ← discover dirOverride
      let hasRemote := (← Tl.Sync.resolveRemote d0).isSome
      -- --verify is a gate: a configured-but-unreachable remote fails the claim
      -- (verify-failed) so a take is never made against unverified state; with no
      -- remote it degrades (claiming locally is fine). --sync alone is best-effort:
      -- a reconcile failure degrades with a note, never blocking the take.
      (try
        let (_, _, pn) ← performSync d0
        if verify && !hasRemote then
          pure ("verified against local state only — no remote is configured to fetch from" :: pn)
        else pure pn
       catch e =>
        if verify then
          throw (.mk' .verifyFailed
            s!"could not verify against the remote ({e.message}) — retry when it is reachable, or run `tl claim` without --verify to take against local state")
        else
          pure [s!"claimed against local state — could not reconcile with the remote first ({e.message}); run `tl sync`"])
    else pure []
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  -- the staleness window for --steal: inline --stale wins over tl.staleAfter.
  -- Inline (explicit input) fails fast on a bad value; the config is LENIENT — a
  -- malformed tl.staleAfter never blocks a plain/ready/own claim (only the
  -- take-over-someone-else path needs a window, and it reports the bad config
  -- there). No --steal ⇒ no read, no window.
  let inlineMs : Option Nat ← match staleArg with
    | none => pure none
    | some raw =>
      match Time.parseDurationMs? raw with
      | some w => pure (some w)
      | none => throw (.mk' .usage s!"--stale: '{sanitizeSingle raw}' is not a valid duration — use e.g. 45m, 1h, 24h")
  let cfgRaw ← if steal && staleArg.isNone then Tl.Sync.gitConfig d "tl.staleAfter" else pure none
  let cfgMs : Option Nat := cfgRaw.bind Time.parseDurationMs?
  -- a set-but-unparseable config: surfaced only on the take-over path that needs it
  let cfgBadMsg : Option String := match cfgRaw with
    | some raw => if cfgMs.isNone then
        some s!"git config tl.staleAfter='{sanitizeSingle raw}' is not a valid duration — fix it or pass --stale" else none
    | none => none
  let thresholdMs : Option Nat := inlineMs.orElse (fun _ => cfgMs)
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let i ← resolveToken s tok
    let rm := s.effStatusAll
    let dta := s.issueData i
    let direct := (s.blockersOf i).filter (fun b => !State.blockerDischargedWith rm s b)
    let claimedBy := dta.assignee.value.getD none
    let deferActive := match dta.deferUntilOf with | some t => ctx.now < t | none => false
    -- `--steal` overrides ONLY an existing claim (in_progress + assigned) on an
    -- otherwise-workable item (not epic/deferred/blocked).
    let onlyClaimObstacle := dta.statusOf == .InProgress && claimedBy.isSome
      && !s.isEpic i && !deferActive && direct.isEmpty
    let holder := (claimedBy.map sanitizeSingle).getD "someone"
    let reasons := Json.mkObj <|
      (if dta.statusOf != .Open then [("status", Json.str (statusWire dta.statusOf))] else [])
      ++ (match claimedBy with | some a => [("assignee", Json.str a)] | none => [])
      ++ (if s.isEpic i then [("isEpic", Json.bool true)] else [])
      ++ (match dta.deferUntilOf with
          | some t => if ctx.now < t then [("deferUntil", Json.str (Time.isoOfEpochMs t))] else []
          | none => [])
      ++ (if direct.isEmpty then [] else
          [("blockedBy", Json.arr (direct.map (Lean.Json.str ∘ displayId)).toArray)])
    let notClaimable : String → Tl.Error := fun msg =>
      { code := .notClaimable, message := msg,
        context := [("id", .str (displayId i)), ("reasons", reasons)] }
    -- the verdict for taking over someone else's claim: a stale-claim courtesy
    -- guard, never merge-enforced (ADR-0013) — concurrent steals reconcile by LWW
    -- and the loser reads "superseded".
    let stealVerdict : Except Tl.Error (List WireOp) :=
      match thresholdMs with
      | none => .error (.mk' .usage <| cfgBadMsg.getD
          s!"{displayId i} is claimed by {holder}; --steal needs a staleness window — pass --stale <duration> (e.g. 1h) or set `git config tl.staleAfter`")
      | some w =>
        match (provenanceOf ctx.loaded.ops i).claimedAt (ctx.loaded.state.issueData i) with
        | none => .error (notClaimable
            s!"{displayId i} is claimed by {holder} but carries no claim timestamp to age — claim something from `tl ready`")
        | some claimedHlc =>
          let deadline := claimStaleDeadlineMs claimedHlc w
          if ctx.now > deadline then .ok [.claim i actor]  -- stale: take it over
          else .error (notClaimable
            s!"{displayId i} is claimed by {holder} and not stale yet (~{max 1 ((deadline - ctx.now + 59999) / 60000)}m until the window elapses) — retry later, --steal with a shorter --stale, or claim something from `tl ready`")
    if State.isReadyWith rm s ctx.now i then .ok [.claim i actor]
    else if steal && onlyClaimObstacle && claimedBy == some actor then .ok [.claim i actor]
    else if steal && onlyClaimObstacle then stealVerdict
    else .error (notClaimable
      s!"{displayId i} is not claimable — run `tl why {displayId i}`, or claim something from `tl ready`"))
  let v := writeNow ctx parsed
  let some (i, claimStamp) := parsed.head?.bind (fun p =>
      match p.op with | .claim ci _ => some (ci, p.stamp) | _ => none)
    | throw (.mk' .internal "claim wrote no claim record")
  let auto ← Tl.Sync.autoSyncLocal d ctx.replica
  -- publish-around-claim (ADR-0001 §5): with --sync, push the take to the remote
  -- right away (after it is in the local ref), closing the cross-clone race
  -- window. Best-effort — the take is already recorded locally, so a publish
  -- failure degrades with a note rather than failing the (successful) claim.
  let postNotes ← if sync then
      (try (do let (_, _, pn) ← performSync d; pure pn)
       catch e => pure [s!"the take is recorded but could not be published to the remote ({e.message}) — run `tl sync`"])
    else pure []
  -- with --sync, the post-push reconcile may have pulled a competing claim, so
  -- re-derive the outcome from the freshly-reconciled state (re-fold) — the echo
  -- then reflects a sibling that won the race. The race can't be fully closed
  -- (distributed), but the report is as fresh as the post-push fetch. Without
  -- --sync, the just-written state is the freshest we have.
  let (vFinal, reloadNotes) ←
    if sync then reloadOrFallback (loadView dirOverride) v i else pure (v, ([] : List String))
  let dFinal := vFinal.state.issueData i
  let current := dFinal.assignee.value.getD none
  -- the outcome derives from BOTH registers (kernel `claimWonB`): the claim
  -- holds only while status and assignee both carry its exact stamped writes.
  -- The assignee alone would misreport a concurrent close — which outstamps
  -- `status` but never writes `assignee` — as a win on a closed issue.
  let won := claimWonB dFinal claimStamp actor
  -- the partial survival (assignee kept, status lost): still `superseded` on
  -- the wire (the outcome enum stays binary), but the human line explains it
  let partialWin := claimPartialB dFinal claimStamp actor
  -- the echo stays binary won/superseded, but spelled through the same
  -- `ClaimOutcome.wire` boundary as `show` so the surfaces cannot drift
  let echoOutcome : ClaimOutcome := if won then .won else .superseded
  let data := (issueObj vFinal i).setObjVal! "claim" (Json.mkObj
    [("outcome", Json.str echoOutcome.wire),
     ("currentAssignee", current.elim Json.null (Json.str ∘ sanitizeSingle))])
  -- a takeover: --steal won an item that was *in progress* under a different
  -- holder (read from ctx.loaded, the pre-fold state). Gating on the pre-state
  -- being InProgress keeps the disclosure honest — a plain claim of a ready
  -- (open) item that merely retained a stale assignee is "Claimed", not "Took
  -- over … stale", since no staleness test ran on the ready path.
  let priorHolder := (ctx.loaded.state.issueData i).assignee.value.getD none
  let tookOver := steal && won && priorHolder.isSome && priorHolder != some actor
    && (ctx.loaded.state.issueData i).statusOf == .InProgress
  -- mirror cmdClose: a folded foreign op can outstamp the fresh claim inside the
  -- skew window, so the human line must disclose supersession — not assume "Claimed"
  let human :=
    if tookOver then s!"Took over {displayId i} from {(priorHolder.map sanitizeSingle).getD "—"} as {sanitizeSingle actor} (its claim was stale)"
    else if won then s!"Claimed {displayId i} as {sanitizeSingle actor}"
    else if partialWin then partialClaimMessage i actor dFinal.statusOf
    else s!"claim of {displayId i} was superseded by a later concurrent write — it is now assigned to {current.elim "no one" sanitizeSingle}; rerun if still intended"
  return { data, human
           notes := preNotes ++ freshNotes ++ writeNotes ctx ++ auto ++ postNotes ++ reloadNotes }

def cmdClose (dirOverride : Option String) (tok : String) (asStr : String)
    (ofTok : Option String) (actor : String) : TlM CmdOut := do
  let some res := resolutionOfWire? asStr
    | throw (.mk' .usage s!"--as must be done|cancelled|duplicate (got '{asStr}')")
  -- a mode-scoped flag is usage-checked against its mode: --of names the
  -- duplicate's canonical issue and means nothing for done/cancelled
  if ofTok.isSome && res != .Duplicate then
    throw (.mk' .usage "--of names the canonical issue of a duplicate — it only pairs with --as duplicate")
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 2 (fun ctx _ => do
    let s := ctx.loaded.state
    let i ← resolveToken s tok
    let target ← ofTok.mapM (resolveToken s)
    if target == some i then
      .error { code := .notCloseable
               message := s!"{displayId i} cannot be its own duplicate — name the canonical issue in --of, or close --as cancelled"
               context := [("id", .str (displayId i)),
                           ("reasons", Json.mkObj [("selfDuplicate", Json.bool true)])] }
    else if res == .Done && s.isEpic i then
      let rm := s.effStatusAll
      let openKids := (s.presentChildren i).filter (fun c => !State.effClosedWith rm s c)
      -- an epic is `done` by child rollup (ADR-0003), never closed `--as done`; word
      -- the refusal differently once all children are closed (open: 0 would read as a
      -- contradiction — "becomes done when its children close" but they already have)
      let msg :=
        if openKids.isEmpty then
          s!"{displayId i} is an epic and is already done via child rollup — no explicit close needed (`--as cancelled` is the only manual terminal)"
        else
          s!"{displayId i} is an epic — it becomes done when its children close (open: {openKids.length}); `--as cancelled` is the manual terminal"
      .error { code := .notCloseable
               message := msg
               context := [("id", .str (displayId i)),
                           ("reasons", Json.mkObj
                             [("isEpic", Json.bool true),
                              ("openChildren", Json.arr (openKids.map (Lean.Json.str ∘ displayId)).toArray)])] }
    else
      let dta := s.issueData i
      let sameTarget := match target with
        | none => true
        | some t => duplicateOf s i == some t
      if dta.statusOf.closed && dta.closeResolution.value.getD none == some res && sameTarget then
        .ok []  -- idempotent re-close (ADR-0008): appends nothing
      else
        .ok ([WireOp.close i res] ++ (match res, target with
          | .Duplicate, some t => [WireOp.metaSet i "duplicate-of" (some t)]
          | _, _ => []))
  )
  let v := writeNow ctx parsed
  -- the echo target: re-resolve against the post view (parsed may be empty)
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  -- compute the echo from the POST-fold state, not the assumed result: a
  -- concurrent later-stamped foreign claim/reopen can outrank this close in
  -- LWW, so the issue may not actually be closed. `unblocked` is the proved
  -- freed set over the post state, and the message reports what really held.
  let dPost := v.state.issueData i
  let actuallyClosed := dPost.statusOf.closed
  -- the outcome is VALUE-based (mirrors the claim task): the close *won* only
  -- when the issue is terminal AND the winning `closeResolution` is the one
  -- this close requested — and, for `--as duplicate`, the winning duplicate-of
  -- points where we asked. A concurrent foreign close with a DIFFERENT
  -- resolution (or a different duplicate target) that outstamps this write
  -- leaves the issue closed but not as requested: `superseded`, disclosed
  -- honestly rather than a "Closed as <losing-resolution>" lie. (Terminality
  -- alone — the old check — could not tell the two apart.)
  let resWinner := dPost.closeResolution.value.getD none
  let echoTarget := ofTok.bind (fun t => (resolveToken v.state t).toOption)
  let dupTargetOk := match res, echoTarget with
    | .Duplicate, some t => duplicateOf v.state i == some t
    | _, _ => true
  let resWon := actuallyClosed && resWinner == some res && dupTargetOk
  -- `unblocks` is the ready-diff `ready (withClosed s i) \ ready s`, so it is
  -- computed on the PRE-state (where i is still open — on the post-state the
  -- diff is empty). It is the PROVED freed set (ADR-0004 thm 10) and is gated
  -- on TERMINALITY alone: *any* terminal status discharges blockers regardless
  -- of which resolution or duplicate-of target won the LWW. Decoupled from the
  -- outcome gate on purpose — a superseded-but-terminal close (a concurrent
  -- write took a *different* resolution/target) still genuinely freed its
  -- dependents, so it honestly reports both `outcome: superseded` AND the freed
  -- set. Only a close that lost terminality entirely (a foreign reopen outran
  -- it) frees nothing.
  let freed := if actuallyClosed then (State.unblocksFast ctx.loaded.state ctx.now i).map (Json.str ∘ displayId)
               else []
  let closeOutcome : CloseOutcome := if resWon then .won else .superseded
  -- the `close` block mirrors claim's `{outcome, currentAssignee}`: the typed
  -- outcome plus the resolution that actually holds (null when not terminal),
  -- so an agent branches on the outcome and reads the winning resolution
  -- without re-deriving it. Additive field (ADR-0008 §additive-only).
  let closeBlock := Json.mkObj
    [("outcome", Json.str closeOutcome.wire),
     ("resolution", resWinner.elim Json.null (fun r => Json.str (resolutionWire r)))]
  let data := ((issueObj v i).setObjVal! "unblocked" (Json.arr freed.toArray)).setObjVal! "close" closeBlock
  let human :=
    if parsed.isEmpty then s!"{displayId i} already closed as {asStr} — nothing to do"
    else if !actuallyClosed then
      s!"close of {displayId i} was superseded by a later concurrent write — it is {statusWire dPost.statusOf}; rerun if still intended"
    else if resWon then s!"Closed {displayId i} as {asStr}" ++
      (if freed.isEmpty then "" else s!" (unblocked {freed.length})")
    else if resWinner == some res && res == .Duplicate then
      -- same resolution, different canonical: a concurrent duplicate close won
      -- the duplicate-of target. Word it in terms of the target, not the
      -- (identical) resolution, so it never reads "duplicate, not duplicate".
      let winDup := (duplicateOf v.state i).elim "another issue" displayId
      let reqDup := echoTarget.elim asStr displayId
      s!"close of {displayId i} was superseded by a later concurrent write — it is a duplicate of {winDup}, not of {reqDup}; rerun if still intended"
    else
      -- terminal, but not as this close asked: a concurrent close won the
      -- resolution register. Name what actually holds.
      let heldAs := match resWinner with
        | some r => resolutionWire r
        | none => statusWire dPost.statusOf
      s!"close of {displayId i} was superseded by a later concurrent write — it is closed as {heldAs}, not {asStr}; rerun if still intended"
  return { data, human, notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- Reject retired note flags before dispatch can request stdin. The command
    repeats this guard for callers that bypass argument dispatch. -/
def validateUpdateNotes (notes appendNotes : Option String) : Except Tl.Error Unit := do
  if notes.isSome then
    throw (.mk' .usage
      "--notes is retired: notes are an append-only journal — append an entry with `tl note add <id> <text>`; a correction is a new note, and `tl note remove <id> <note-id>` deletes one")
  if appendNotes.isSome then
    throw (.mk' .usage
      "--append-notes is retired: `tl note add <id> <text>` appends an immutable entry with no lost-update race — concurrent appends are all retained")

/-- `tl update` writes the mutable scalar fields. The notes scalar is retired
    (ADR-0027): notes are an append-only journal of immutable entries, so
    `--notes` (replace) and `--append-notes` (a non-atomic read-modify-write
    that dropped a racing writer's line wholesale) are gone — each fails with a
    usage error that teaches the replacement, `tl note add`. -/
def cmdUpdate (dirOverride : Option String) (tok : String)
    (title : Option Title) (description notes appendNotes : Option String) (slug : Option Slug)
    (priority : Option Nat) (actor : String) : TlM CmdOut := do
  MonadExcept.ofExcept (validateUpdateNotes notes appendNotes)
  if title.isNone && description.isNone && slug.isNone && priority.isNone then
    throw (.mk' .usage
      "update needs at least one of --title, --priority, --description, --slug (notes moved to `tl note add`)")
  let prio : Option (Fin 5) := priority.map (fun p => ⟨min p 4, Nat.lt_succ_of_le (Nat.min_le_right p 4)⟩)
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let i ← resolveToken ctx.loaded.state tok
    .ok [.update i { title := title.map Title.value, priority := prio,
                     description := description.map some, slug := slug.map (some ∘ Slug.value) }])
  let v := writeNow ctx parsed
  let some i := parsed.head?.bind (fun p =>
      match p.op with | .update ui _ => some ui | _ => none)
    | throw (.mk' .internal "update wrote no record")
  return { data := issueObj v i, human := s!"Updated {displayId i}"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `tl reopen <id>`: a terminal issue back to `open`, clearing both
    `closeResolution` and the `assignee` as part of the closed→open transition
    (ADR-0008's reopen delta + ADR-0013: the prior claim ended with the close).
    Idempotent on *value equality* — a no-op only when the issue already equals
    reopen's whole target (open, no resolution, no assignee), mirroring the
    re-close guard. This is deliberately not narrowed to `status == open`:
    `status` and `assignee` are independent LWW registers, so a merge can
    materialize an open-but-assigned issue that no reopen produced — e.g. a
    `claim` (which writes `status:=in_progress` and `assignee` at one stamp)
    stamped *below* a later status write (a `create`/`reopen` under clock skew, or
    a crafted segment) loses the status LWW (→ `open`) but keeps the assignee LWW.
    No write-time guard can forbid that merge (CLAUDE.md §2). Firing reopen on it
    restores the claim-only invariant — the only CLI path back to open+unassigned. -/
def cmdReopen (dirOverride : Option String) (tok : String) (actor : String) : TlM CmdOut := do
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let i ← resolveToken ctx.loaded.state tok
    let dta := ctx.loaded.state.issueData i
    if dta.statusOf == .Open && (dta.closeResolution.value.getD none).isNone
        && (dta.assignee.value.getD none).isNone then .ok []
    else .ok [.reopen i])
  let v := writeNow ctx parsed
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  let storedStatus := (v.issueData i).statusOf
  let effectiveStatus := v.effStatus i
  let won := storedStatus == .Open
  let outcome := Json.mkObj [("outcome", Json.str (if won then "won" else "superseded")),
    ("status", Json.str effectiveStatus.wire)]
  let human :=
    if !won then
      s!"reopen of {displayId i} was superseded — the issue is {effectiveStatus.wire}; inspect it with `tl show {displayId i}`"
    else if effectiveStatus == .Done then
      let lead := if parsed.isEmpty then s!"{displayId i}" else s!"Reopened {displayId i}, which"
      s!"{lead} is done via child rollup. Reopen or add a child to reopen the epic."
    else if parsed.isEmpty then s!"{displayId i} is already open"
    else s!"Reopened {displayId i}"
  return { data := (issueObj v i).setObjVal! "reopen" outcome, human,
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- Where a `defer` lands: an absolute instant (`--until`, resolved before the
    lock) or a delay applied to the under-lock `now` (`--for`, so the deferral
    is measured from the same clock the stamp is minted against). -/
private inductive DeferTarget where
  | abs (ms : Nat)
  | after (durMs : Nat)

private def deferUntilHelp (got : String) : Tl.Error :=
  .mk' .usage
    s!"--until wants a date (YYYY-MM-DD, local start-of-day) or a timestamp with an explicit offset (e.g. 2026-07-01T09:00:00Z or …+02:00) — got '{got}'; for a relative delay use --for (e.g. --for 36h)"

/-- `tl defer <id> --until <date|timestamp>` / `--for <duration>`: set the
    `deferUntil` instant so `ready` excludes the issue until the time passes,
    then auto-resurfaces it (ADR-0010). Exactly one of `--until`/`--for`. A
    re-defer to the identical instant appends nothing (idempotent on value,
    mirroring re-close/reopen). The deferral is a field on an otherwise-open
    issue — no status guard (a merge could not honor one anyway, CLAUDE.md §2). -/
def cmdDefer (dirOverride : Option String) (tok : String)
    (untilArg forArg : Option String) (actor : String) : TlM CmdOut := do
  let target ← match untilArg, forArg with
    | some _, some _ =>
      throw (.mk' .usage "defer takes one of --until <date> or --for <duration>, not both")
    | none, none =>
      throw (.mk' .usage "defer needs --until <date> or --for <duration> (e.g. --until 2026-07-01, --for 36h)")
    | some u, none =>
      -- an offset-bearing timestamp carries its own zone — resolve it without
      -- touching the system tz; only a bare date needs the injected local offset
      if let some ms := Time.parseOffsetDateTime? u then
        pure (DeferTarget.abs ms)
      else do
        let some (year, month, day) := Time.parseCivilDate? u | throw (deferUntilHelp u)
        let off ← liftSys (fun e => .mk' .internal s!"timezone read failed: {e}")
          (localOffsetMinutes year month day)
        pure (DeferTarget.abs (Time.startOfDayUtcMs off year month day))
    | none, some f => do
      match Time.parseDurationMs? f with
      | some 0 => throw (.mk' .usage s!"--for needs a positive duration, not zero (got '{f}')")
      | some ms => pure (DeferTarget.after ms)
      | none => throw (.mk' .usage s!"--for wants a duration like 36h, 7d, or 90m (got '{f}')")
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let i ← resolveToken ctx.loaded.state tok
    let untilMs := match target with
      | .abs ms => ms
      | .after durMs => ctx.now + durMs
    -- reject an instant beyond the canonical wire range (`--for` can overflow):
    -- rendering a 5-digit year would make the next read refuse our own segment
    -- as malformed (Time.maxRenderableInstantMs)
    if untilMs > Time.maxRenderableInstantMs then
      .error (.mk' .usage "defer time is beyond the representable range (year 9999) — use a smaller --for duration or an absolute --until")
    -- idempotent: an LWW re-write of the same instant changes nothing
    else if (ctx.loaded.state.issueData i).deferUntilOf == some untilMs then .ok []
    else .ok [.defer i untilMs])
  let v := writeNow ctx parsed
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  let untilIso := (v.issueData i).deferUntilOf.map Time.isoOfEpochMs |>.getD "—"
  -- a deferUntil at or before now defers nothing (the ready conjunct holds
  -- vacuously); say so loudly rather than let a past `--until` look effective
  let elapsedNote : List String := match (v.issueData i).deferUntilOf with
    | some t => if t ≤ v.now then
        [s!"deferUntil {untilIso} is already past — {displayId i} is not deferred (still workable); use a future time or --for"]
      else []
    | none => []
  return { data := issueObj v i
           human := if parsed.isEmpty then s!"{displayId i} is already deferred until {untilIso}"
                    else s!"Deferred {displayId i} until {untilIso}"
           notes := freshNotes ++ writeNotes ctx ++ elapsedNote ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `tl undefer <id>`: clear the `deferUntil`, making the issue workable now
    (ADR-0010). Idempotent — a no-op (and an honest "is not deferred") when no
    deferral is set, mirroring `reopen`'s already-open path. -/
def cmdUndefer (dirOverride : Option String) (tok : String) (actor : String) : TlM CmdOut := do
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let i ← resolveToken ctx.loaded.state tok
    match (ctx.loaded.state.issueData i).deferUntilOf with
    | none => .ok []
    | some _ => .ok [.undefer i])
  let v := writeNow ctx parsed
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  return { data := issueObj v i
           human := if parsed.isEmpty then s!"{displayId i} is not deferred"
                    else s!"Undeferred {displayId i}"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

end Tl.Cli
