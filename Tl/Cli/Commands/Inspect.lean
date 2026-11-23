/- Issue details, readiness explanations, and the operation feed. -/
import Tl.Cli.Commands.Shared
import Tl.Kernel.Claim

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

/-- The `show` claim verdict: surfaces this replica's latest own claim on the
    issue as `(outcome, currentAssignee)` — one derivation behind both the
    JSON claim block and the human `claim:` line (parity). Decoupled from
    staleness (ADR-0013, amended) — your own claim provenance is shown
    regardless of age; the stale *window* is a `doctor` concern
    (`tl.staleAfter`), not a display gate here. `outcome`:
    - `won` — the actor's CURRENT claim holds: both registers carry one
      coherent winning claim by this actor (the kernel `claimWonB`, evaluated
      at the winning assignee stamp) — so a re-claim by the same actor from
      another replica still reads won after convergence, while the assignee
      register alone would misreport a concurrent close (which outstamps
      `status` but never writes `assignee`). The winner is at least the
      surfaced claim's own folded write, so its stamp is at/after the claim's
      and `claimWonB` pins its value — neither needs a separate check.
    - `ended` — not won, and this replica's own claim ran its course by the
      claimant's own successor write, with no lost race hidden underneath.
      Three conditions, all evaluated only on the not-won path:
      (a) *no contest* — no `status`/`assignee` write on this issue that the
      claimant did not author is stamped above the surfaced own claim. The
      contested ops are those whose delta touches either register — `create`
      (status seed), `claim`/steal (both), `close` (status), `reopen` (both,
      incl. the assignee clear); not `update`/`defer`/`meta`/edge/label. A
      register winner cannot represent contest history — a claimant's own later
      close or reopen buries the foreign write's stamp, whether that write was a
      foreign claim OR a foreign close/reopen — so the op log is scanned
      directly. (b) the winning *status* write is the claimant's own; (c) the
      *assignee* winner is the claimant's value or a clear the claimant authored
      (a reopen). All three read authorship through the single `opAuthoredByOwn`
      predicate below, so the contest test (a) is exactly its negation.
    - `superseded` — otherwise: a write the claimant did not make (or cannot be
      proven to have made) took either register, or a foreign status/assignee
      write raced and was later buried — the lost race stays visible under a
      burying close, a burying reopen, and an unattributable successor alike.
    `show`-only surface: the `claim` verb's own echo stays binary
    won/superseded (the ratified wire contract).

    Authorship for this classifier is the envelope `actor` ONLY: an actor-less
    op is *not* attributable — two parties can share a replica-id (the
    documented footgun, ADR-0013), so the replica is not proof of authorship —
    and `ended` asserts "your own successor write, no contention", which must
    never rest on unprovable authorship. So the unattributable cases (an
    actor-less op, or an origin absent under compaction) resolve toward
    `superseded` ("inspect"), never toward a false `ended`. -/
def opAuthoredByOwn (actor : String) (p : ParsedOp) : Bool := p.actor == some actor

/-- Did the claimant author the op whose stamp is `t`, among `ops`? Envelope
    actor only (`opAuthoredByOwn`); an absent origin (compaction) is likewise
    unattributable ⇒ `false`. -/
def stampAuthoredByOwn (ops : List ParsedOp) (actor : String) (t : Stamp) : Bool :=
  match ops.find? (fun p => decide (p.stamp = t)) with
  | some p => opAuthoredByOwn actor p
  | none => false

def claimVerdict (v : View) (i : IssueId) : Option (ClaimOutcome × Option String) := do
  let own ← v.replica
  let ownVal ← own.toNat?
  let claims := v.loaded.ops.filterMap (fun p =>
    match p.op with
    | .claim ci actor => if ci == i && p.stamp.replica == ownVal then some (p.stamp, actor) else none
    | _ => none)
  -- latest own claim by the full stamp order (the cross-op comparison rule,
  -- Tl/Cli/Project.lean §provenance). NB: like the contest scan below, this
  -- surfaces the own claim only by its physical presence in `v.loaded.ops` —
  -- once `tl compact` can trim ops, dropping it drops the whole claim block, so
  -- the own claim must survive compaction too (ADR-0008 open point (c)).
  let (ownClaimStamp, actor) ← claims.foldl (fun acc c =>
    match acc with
    | none => some c
    | some m => some (if Tl.Crdt.TotalOrd.le m.1 c.1 then c else m)) none
  let d := v.state.issueData i
  let current := d.assignee.value.getD none
  let won := match d.assignee with
    | some (t, _) => claimWonB d t actor
    | none => false
  let outcome : ClaimOutcome :=
    if won then .won
    else
      -- contention analysis — reached only when NOT won (the common path
      -- returns immediately, so the scans below never run on it).
      -- A register winner cannot carry contest history: a claimant's own later
      -- close/reopen buries a *foreign* status/assignee write, so scan the op
      -- log directly for one above the surfaced own claim the claimant did not
      -- author — exactly `!opAuthoredByOwn` (the authorship predicate negated).
      -- The registers a claim needs are `status` and `assignee`; the ops that
      -- write either are `create` (status seed), `claim`/steal (both), `close`
      -- (status), and `reopen` (both, incl. the assignee clear) — NOT
      -- update/defer/meta/edge/label. Matching all of them (not just `claim`)
      -- catches a foreign close or reopen that superseded the claim and was
      -- then buried under the claimant's own later reopen/close.
      --
      -- NB: this hand-enumerates the "writes status or assignee" op set whose
      -- source of truth is `WireOp.toOp` + `stripLifecycle` (Tl/Format/Codec.lean).
      -- If a new op writes `status` or `assignee` there, add its constructor
      -- here, or a foreign one of it will silently escape the contest scan and
      -- mask a lost race (mirrors the `updatedAtStamp` NB, Tl/Kernel/State.lean).
      --
      -- NB (compaction, deferred — ADR-0008 open point (c)): this scan sees the
      -- race-masking foreign op only by its physical presence in `v.loaded.ops`.
      -- Once `tl compact` can trim ops, dropping a dominated foreign
      -- status/assignee write (any of the create/claim/close/reopen enumerated
      -- above) while a later burying own reopen/close survives would flip this
      -- `superseded` to a false `ended`. The frontier must retain such an op, or
      -- this scan must gain a materialized contest backstop that survives
      -- compaction; ADR-0008 open point (c) pins the required shape. Not
      -- reachable today (compaction unshipped).
      let contested := v.loaded.ops.any (fun p =>
        let touchesThis := match p.op with
          | .create ci _ | .claim ci _ | .close ci _ | .reopen ci => ci == i
          | _ => false
        touchesThis && decide (Tl.Crdt.TotalOrd.lt ownClaimStamp p.stamp)
          && !opAuthoredByOwn actor p)
      let statusOwn := match d.status with
        | some (t, _) => stampAuthoredByOwn v.loaded.ops actor t
        | none => false
      let assigneeHeld := match d.assignee with
        | some (_, some a) => a == actor
        | some (t, none) => stampAuthoredByOwn v.loaded.ops actor t
        | none => false
      if !contested && statusOwn && assigneeHeld then .ended else .superseded
  some (outcome, current)

def cmdShow (dirOverride : Option String) (tok : String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  let base := issueObj v i
  let verdict := claimVerdict v i
  let data := match verdict with
    | some (outcome, current) => base.setObjVal! "claim" (Json.mkObj
        [("outcome", Json.str outcome.wire),
         ("currentAssignee", current.elim Json.null (Json.str ∘ sanitizeSingle))])
    | none => base
  let r : Style → String := fun st => styledShow st v i (verdict.map (·.1))
  return { data, human := r Style.plain, render := some r, notes }

/-- Render and serialize one loaded explanation; the I/O wrapper owns resolution
    and refresh disclosures. -/
def whyFromView (v : View) (i : IssueId) : CmdOut := Id.run do
  let s := v.state
  let d := v.issueData i
  if v.ready i then
    return { data := Json.mkObj [("id", Json.str (displayId i)), ("ready", Json.bool true)]
             human := s!"{displayId i} is ready" }
  -- fuel = |presentIssues|; reuse the view's hoisted scan (one present pass, not redone here)
  let trans := State.whyFastH v.idx.btgt v.idx.presentH v.idx.rollupH s v.present.length i
  let direct := hashSetOf (State.liveSuccB v.idx.btgt v.idx.presentH v.idx.rollupH s i)
  let outgoing := State.whyLinksH v.idx.btgt v.idx.pbk v.idx.presentH v.idx.rollupH s
  let work := State.whyWork outgoing v.present.length i
  -- Materialize each reached adjacency once for JSON and human rendering.
  let graph := work.foldl (fun g x => g.insert x (outgoing x))
    (∅ : Std.HashMap IssueId (List WhyLink))
  let links := fun x => graph[x]?.getD []
  let nodeRows := work.map fun x =>
    let xd := v.issueData x
    Json.mkObj <|
      [("id", Json.str (displayId x)),
       ("title", Json.str (sanitizeSingle (xd.title.value.getD ""))),
       ("status", Json.str (statusWire xd.statusOf)),
       ("effectiveStatus", Json.str ((v.effStatus x).wire)),
       ("displayStatus", Json.str (displayState v x).word),
       ("priority", Json.num xd.priorityOf.val), ("isEpic", Json.bool (v.isEpic x))]
      ++ (match xd.deferUntilOf with
          | some t => if v.now < t then [("deferUntil", Json.str (Time.isoOfEpochMs t))] else []
          | none => [])
  let edgeRows := work.flatMap fun x => (links x).map fun link =>
    Json.mkObj [("from", Json.str (displayId x)), ("to", Json.str (displayId link.target)),
      ("kind", Json.str (whyKindWire link.kind))]
  let explanation := Json.mkObj [("nodes", Json.arr nodeRows.toArray),
    ("edges", Json.arr edgeRows.toArray)]
  let rows := trans.map (fun b =>
    let bd := v.issueData b
    Json.mkObj <|
      [("id", Json.str (displayId b)),
       ("status", Json.str (statusWire bd.statusOf)),
       ("effectiveStatus", Json.str ((v.effStatus b).wire)),
       ("direct", Json.bool (direct.contains b))]
      ++ (match bd.title.value with
          | some t => [("title", Json.str (sanitizeSingle t))]
          | none => []))
  let data := Json.mkObj <|
    [("id", Json.str (displayId i)), ("ready", Json.bool false),
     ("status", Json.str (statusWire d.statusOf)),
     ("isEpic", Json.bool (v.isEpic i)), ("explanation", explanation)]
    ++ (if rows.isEmpty then [] else [("blockedBy", Json.arr rows.toArray)])
    ++ (match d.deferUntilOf with
        | some t => if v.now < t then [("deferUntil", Json.str (Time.isoOfEpochMs t))] else []
        | none => [])
  let r : Style → String := fun st => styledWhy st v i work links
  return { data, human := r Style.plain, render := some r }

def cmdWhy (dirOverride : Option String) (tok : String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  return { whyFromView v i with notes }

/-- `unblocks <id>` — the downward mirror of `why`: the issues that would
    become ready if `<id>` closed (the proved ready-diff `unblocksFast`,
    ADR-0004 thm 10). A dependent still pinned by another blocker is not freed
    and so does not appear. -/
def cmdUnblocks (dirOverride : Option String) (tok : String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  let s := v.state
  let freed := State.unblocksFast s v.now i
  let rows := freed.map (fun b =>
    let bd := s.issueData b
    Json.mkObj <|
      [("id", Json.str (displayId b)),
       ("status", Json.str (statusWire bd.statusOf)),
       ("effectiveStatus", Json.str ((v.effStatus b).wire))]
      ++ (match bd.title.value with
          | some t => [("title", Json.str (sanitizeSingle t))]
          | none => []))
  let data := Json.mkObj
    [("id", Json.str (displayId i)),
     ("freed", Json.arr rows.toArray),
     ("count", jnum freed.length)]
  let r : Style → String := fun st => styledUnblocks st v i freed
  return { data, human := r Style.plain, render := some r, notes }

/-- The issue ids an op touches (for `tl log`'s per-issue filter and the
    entry's `targets`): the subject for scalar/meta/label ops, both endpoints
    for edge ops. -/
private def opTargets : WireOp → List IssueId
  | .create id _ | .update id _ | .claim id _ | .close id _ | .reopen id
  | .defer id _ | .undefer id | .metaSet id _ _
  | .labelAdd id _ | .labelRemove id _ _
  | .noteAdd id _ _ | .noteRemove id _ _ => [id]
  | .depAdd (f, t, _) | .relate (f, t, _)
  | .depRemove (f, t, _) _ | .unrelate (f, t, _) _ => [f, t]

/-- A resumable change-feed cursor (ADR-0025): for each replica (decoded id) the
    highest `(HLC, nonce)` already delivered. The log's intra-replica order is
    `(HLC, nonce)` — two ops can share an HLC and are separated by the nonce
    (ADR-0007) — so the cursor tracks both. An op is emitted iff its `(HLC, nonce)`
    exceeds its replica's threshold. A scalar high-water mark drops a late op below
    another replica's max; a per-replica HLC-only frontier drops a same-HLC tie;
    this drops neither. -/
private abbrev LogCursor := AMap Nat (Nat × Nat)

/-- A replica's threshold, or `none` when it was never delivered. An absent
    threshold is below everything — including a `(0, 0)` stamp — so an empty cursor
    is the full history, not "everything strictly above `(0, 0)`". -/
private def cursorThreshold (c : LogCursor) (replica : Nat) : Option (Nat × Nat) :=
  c.find replica

/-- An op's `(HLC, nonce)` is strictly after a threshold (lexicographic); an
    absent threshold (`none`) is below everything. -/
private def stampAfter (hlc nonce : Nat) (thr : Option (Nat × Nat)) : Bool :=
  match thr with
  | none => true
  | some (th, tn) => Nat.blt th hlc || (th == hlc && Nat.blt tn nonce)

/-- The greater of `(hlc, nonce)` and a threshold. -/
private def maxStamp (hlc nonce : Nat) (thr : Option (Nat × Nat)) : Nat × Nat :=
  if stampAfter hlc nonce thr then (hlc, nonce) else thr.getD (hlc, nonce)

/-- Fold ops into a cursor, keeping the per-replica maximum `(HLC, nonce)`. -/
private def advanceCursor (base : LogCursor) (ops : List ParsedOp) : LogCursor :=
  ops.foldl (fun m p =>
    m.insert p.stamp.replica (maxStamp p.stamp.hlc p.stamp.nonce (cursorThreshold m p.stamp.replica))) base

/-- An op's `(HLC, nonce)` is strictly before a threshold (lexicographic); an
    absent threshold (`none`) is *above* everything — the dual of `stampAfter`.
    For `--until` (backward) a replica with no recorded edge is unconstrained, so
    all of its ops are candidates, exactly as an empty cursor is full history. -/
private def stampBefore (hlc nonce : Nat) (thr : Option (Nat × Nat)) : Bool :=
  match thr with
  | none => true
  | some (th, tn) => Nat.blt hlc th || (hlc == th && Nat.blt nonce tn)

/-- The lesser of `(hlc, nonce)` and a threshold. -/
private def minStamp (hlc nonce : Nat) (thr : Option (Nat × Nat)) : Nat × Nat :=
  if stampBefore hlc nonce thr then (hlc, nonce) else thr.getD (hlc, nonce)

/-- Fold ops into a cursor, keeping the per-replica *minimum* `(HLC, nonce)` — the
    frontier just below the oldest delivered op (`min` is order-independent, so the
    page list may be in either sort order). Emitting `(hlc, nonce) < this` (per
    replica) yields the ops older than the page's oldest delivered op, and a replica
    absent from the page (unconstrained, `none`) keeps all its ops as candidates.
    In a newest-first page (plain / `--until`) the page is a top-suffix of the total
    order, so "older than the oldest delivered" is exactly the not-yet-shown
    remainder — backward paging is gap-free. In an oldest-first `--since` page the
    delivered slice is a bottom-prefix of the delta, so this edge points below the
    feed's oldest op (into pre-feed history); the *forward* remainder of a `--since`
    feed is reached by `cursor.since`, not this edge. The dual of `advanceCursor`. -/
private def retreatCursor (base : LogCursor) (ops : List ParsedOp) : LogCursor :=
  ops.foldl (fun m p =>
    m.insert p.stamp.replica (minStamp p.stamp.hlc p.stamp.nonce (cursorThreshold m p.stamp.replica))) base

/-- Serialize a cursor as comma-joined `<replica>:<hlc>:<nonce>` triples, the
    replica in its canonical 13-char Crockford form, sorted by replica
    (`AMap.toList`). -/
private def renderCursor (c : LogCursor) : String :=
  String.intercalate "," (c.toList.map (fun (r, hn) => s!"{toCrockford r 13}:{hn.1}:{hn.2}"))

/-- Parse a `--since`/`--until` cursor (`edge` is the flag/object field name,
    `"since"` or `"until"`): comma-joined `<replica>:<hlc>:<nonce>` triples (the
    matching edge of a prior `tl log`'s `cursor` object). A trimmed-empty token is
    the empty cursor (full history); anything else is validated as strictly as the
    wire decoder (`decodeStamp`) — an empty/extra `:`-segment, a stray comma, a
    non-canonical or `≥ 2^64` replica, an hlc `≥ 2^64` or nonce `≥ 2^128`, or a
    non-numeric hlc/nonce is a usage error that names the expected shape, never a
    silent full dump. -/
private def parseCursor (edge : String) (s : String) : Except Tl.Error LogCursor := do
  let t := s.trimAscii.toString
  if t.isEmpty then return AMap.empty
  let mut c : LogCursor := AMap.empty
  for piece in t.splitOn "," do
    match piece.splitOn ":" with
    | [rid, hstr, nstr] =>
      let ridT := rid.trimAscii.toString
      match ofCrockford? ridT, hstr.trimAscii.toString.toNat?, nstr.trimAscii.toString.toNat? with
      | some r, some h, some n =>
        -- mirror `decodeStamp`: a canonical 13-char Crockford replica below 2^64,
        -- the hlc below 2^64, the nonce below 2^128
        let okReplica := ridT.length == 13 && toCrockford r 13 == ridT && decide (r < 2 ^ 64)
        let okStamp := decide (h < 2 ^ 64) && decide (n < 2 ^ 128)
        if okReplica && okStamp then
          -- a self-produced cursor has one triple per replica (`renderCursor`),
          -- but a hand-edited one may repeat a replica; collapse to the most
          -- conservative bound — the tightest that never over-emits: the maximum
          -- for a lower bound (`since`), the minimum for an upper bound (`until`).
          let folded := if edge == "until" then minStamp h n (cursorThreshold c r)
                        else maxStamp h n (cursorThreshold c r)
          c := c.insert r folded
        else if !okReplica then
          throw (.mk' .usage
            s!"--{edge}: '{ridT}' is not a canonical 13-char replica id below 2^64 — pass the `cursor.{edge}` from a prior `tl log --json`")
        else
          throw (.mk' .usage
            s!"--{edge}: '{piece}' has an out-of-range hlc or nonce (hlc < 2^64, nonce < 2^128) — pass the `cursor.{edge}` from a prior `tl log --json`")
      | _, _, _ => throw (.mk' .usage
          s!"--{edge}: bad cursor segment '{piece}' (expected <replica>:<hlc>:<nonce>) — pass the `cursor.{edge}` from a prior `tl log --json`")
    | _ => throw (.mk' .usage
        s!"--{edge}: bad cursor segment '{piece}' (expected <replica>:<hlc>:<nonce>) — pass the `cursor.{edge}` from a prior `tl log --json`")
  return c

/-- A resolved `--since`/`--until` bound: either the exact per-replica version
    vector (`cursor`, the resumable machine form) or a wall-clock instant in ms
    (`timeMs`, the best-effort human form — compared against an op's HLC physical
    component). ADR-0025: the cursor is exact/resumable, a time is skew-sensitive. -/
private inductive LogBound where
  | cursor (c : LogCursor)
  | timeMs (ms : Nat)

private def boundFormHelp (edge got : String) : Tl.Error :=
  .mk' .usage
    s!"--{edge}: '{got}' is not a recognized bound — use a duration ago (1h, 7d), a date (2026-06-20), a timestamp (…Z or ±HH:MM), `all` (from the start), or the `cursor.{edge}` from a prior `tl log --json`"

/-- Resolve a `--since`/`--until` value by shape (ADR-0025 shared time grammar):
    empty or `all` ⇒ unbounded (the empty cursor); a duration ⇒ that long *ago*
    (`now − dur`, shared with `defer`, ADR-0010); a date ⇒ local start-of-day; a
    timestamp with an offset ⇒ that instant; otherwise a version-vector cursor
    (its own strict validation). A cursor-shaped token routes to the cursor parser
    for its detailed errors; anything else teaches the full set of forms. The
    date/timestamp resolution is exactly `defer`'s `parseUntilInstant?` — not a
    second parser. -/
private def parseLogBound (edge : String) (now : Nat) (offset : Int) (raw : String) :
    Except Tl.Error LogBound :=
  let t := raw.trimAscii.toString
  if t.isEmpty || t.toLower == "all" then .ok (.cursor AMap.empty)
  else match Time.parseDurationMs? t with
    -- a duration is "ago"; an over-large `--since` ago saturates `now - ms` to the
    -- epoch — "since before any op" = full history — and the dual over-large
    -- `--until` floors to 0 and matches nothing. Both are the intended limit.
    | some ms => .ok (.timeMs (now - ms))
    | none => match Time.parseUntilInstant? offset t with
      | some inst => .ok (.timeMs inst)
      | none =>
        -- route to the cursor parser only for a cursor-shaped token: a version
        -- vector is `:`-separated and never contains '-' (Crockford), whereas a
        -- malformed date/timestamp does — so the latter gets the form help, not a
        -- misleading "bad cursor segment" (review).
        if t.contains ':' && !t.contains '-' then LogBound.cursor <$> parseCursor edge t
        else .error (boundFormHelp edge t)

/-- `tl log [<id>] [--since <cursor>] [--until <cursor>]`: an HLC-ordered
    projection over the op log (ADR-0008), optionally filtered to ops touching one
    issue. Without bounds it lists newest-first (capped by `--limit`). `--since` is
    a resumable forward change-feed — every op after the lower cursor, oldest-first,
    exactly-once. `--until` browses history backward — every op before the upper
    cursor, newest-first, best-effort (a still-merging log can gain an op below a
    page already passed, ADR-0025). Given both, the bounds compose into a window.
    Every response carries a dual-edge `cursor` object `{ since, until }` (field
    names match the flags) so each page is self-navigating: pass `cursor.since` to
    `--since` to continue forward, `cursor.until` to `--until` to page older. The
    cursor is scoped to the `<id>` filter it was produced under: resume with the
    same filter.

    Each bound also accepts a *time* instead of a cursor (ADR-0025): a duration
    ago (`1h`, `7d`), a date (`2026-06-20`, local start-of-day), a timestamp
    (`…Z`/`±HH:MM`), or `all` (from the start). A time bound is best-effort over
    the op's HLC physical-ms component (skew-sensitive), inclusive on both edges
    — `--since` keeps ops at/after it, `--until` ops at/before it; the resumable
    `cursor` is still emitted from the delivered page. `--last N` is a count tail
    (the newest N, newest-first) and is mutually exclusive with `--limit`. -/
def cmdLog (dirOverride : Option String) (idTok : Option String) (limit : Nat)
    (lastN : Option Nat) (since untilC : Option String) (skipBad : Bool) : TlM CmdOut := do
  let sinceGiven := since.isSome
  let untilGiven := untilC.isSome
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let offsetFor (arg : Option String) : TlM Int := do
    match arg.bind (fun s => Time.parseCivilDate? s.trimAscii.toString) with
    | some (year, month, day) =>
      liftSys (fun e => .mk' .internal s!"timezone read failed: {e}") (localOffsetMinutes year month day)
    | none => pure 0
  let sinceBound ← MonadExcept.ofExcept (parseLogBound "since" v.now (← offsetFor since) (since.getD ""))
  let untilBound ← MonadExcept.ofExcept (parseLogBound "until" v.now (← offsetFor untilC) (untilC.getD ""))
  let visible ← match idTok with
    | none => pure v.loaded.ops
    | some tok =>
      let i ← MonadExcept.ofExcept (resolveToken v.state tok)
      pure (v.loaded.ops.filter (fun p => (opTargets p.op).contains i))
  -- `--since` keeps ops after its lower bound, `--until` before its upper bound;
  -- together a window. A cursor bound is per-replica (HLC, nonce) (exact); a time
  -- bound compares the op's wall-clock instant — the HLC physical component
  -- (ADR-0007 packing), computed once per op — inclusive. Absent flag = no bound.
  let okSince (p : ParsedOp) (phys : Nat) : Bool := match sinceBound with
    | .cursor c => stampAfter p.stamp.hlc p.stamp.nonce (cursorThreshold c p.stamp.replica)
    | .timeMs t => decide (t ≤ phys)
  let okUntil (p : ParsedOp) (phys : Nat) : Bool := match untilBound with
    | .cursor c => stampBefore p.stamp.hlc p.stamp.nonce (cursorThreshold c p.stamp.replica)
    | .timeMs t => decide (phys ≤ t)
  let matching := visible.filter (fun p =>
    let phys := p.stamp.hlc / 2 ^ 16
    (!sinceGiven || okSince p phys) && (!untilGiven || okUntil p phys))
  -- `--since` (no `--last`) is a forward feed (oldest-first); plain log, `--until`,
  -- and any `--last` tail read newest-first. Both use the full stamp order
  -- (deterministic on equal HLCs).
  let newestFirst := lastN.isSome || !sinceGiven
  let ordered :=
    if newestFirst then matching.mergeSort (fun a b => decide (Tl.Crdt.TotalOrd.le b.stamp a.stamp))
    else matching.mergeSort (fun a b => decide (Tl.Crdt.TotalOrd.le a.stamp b.stamp))
  let effLimit := lastN.getD limit
  let capped := if effLimit == 0 then ordered else ordered.take effLimit
  -- Resume-forward (since) edge: in since-mode the lower cursor raised by the
  -- delivered (capped) page, so a paged resume never skips/replays; otherwise the
  -- full frontier of the visible log (a point to tail from the newest). Resume-back
  -- (until) edge: the per-replica minimum of the delivered page — the frontier just
  -- below the oldest delivered op — so `--until` pages strictly older. Both edges
  -- always bracket the *delivered* page, so no op is lost: in a `--since` feed the
  -- forward remainder is reached by `cursor.since` (the until edge then points into
  -- pre-feed history, and a one-op page makes the two edges coincide — expected,
  -- not a skip; see `cliLogUntilTests` (windowed forward + limit)).
  -- a time bound has no input version-vector base. For `--since` seed the base
  -- with the frontier of the ops BELOW the since-time (the history the time filter
  -- skipped), so resuming the returned `cursor.since` continues from the query
  -- point instead of replaying that already-skipped history (review). A time-based
  -- `--until` is best-effort backward browsing (ADR-0025), so its base stays empty
  -- (its resume-back edge is the delivered page's min frontier).
  let sinceBase := match sinceBound with
    | .cursor c => c
    | .timeMs t => advanceCursor AMap.empty (visible.filter (fun p => p.stamp.hlc / 2 ^ 16 < t))
  let untilBase := match untilBound with | .cursor c => c | .timeMs _ => AMap.empty
  let sinceEdge := if sinceGiven then advanceCursor sinceBase capped else advanceCursor AMap.empty visible
  -- accumulate from the input upper bound, not from empty: a replica bounded by a
  -- prior backward page must stay bounded, or paging further back re-delivers its
  -- already-seen ops (a replica absent from this page would otherwise reset to
  -- unconstrained). The dual of `advanceCursor sinceBase` for the forward feed.
  let untilEdge := retreatCursor untilBase capped
  let entry (p : ParsedOp) : Json :=
    Json.mkObj
      [("timestamp", Json.str (hlcIso p.stamp.hlc)),
       ("op", Json.str p.op.wire),
       ("actor", p.actor.elim Json.null (Json.str ∘ sanitizeSingle)),
       ("targets", Json.arr ((opTargets p.op).map (Json.str ∘ displayId)).toArray)]
  -- the human line shows each target's current title (ADR-0025): read through the
  -- O(1) indexed view (ADR-0024 `View.issueData`, not an O(N) per-op find),
  -- sanitized (attacker-controllable, ADR-0014) and truncated. A dangling or
  -- untitled target falls back to the bare id. The `--json` entry above stays
  -- id-keyed with no title (a deliberate human/json divergence, ADR-0025): the
  -- feed is an immutable op stream, the title is mutable state derived from the id.
  let titleSuffix (i : IssueId) : String :=
    match (v.issueData i).title.value with
    | none => ""
    | some raw =>
      let s := sanitizeSingle raw
      -- a title that sanitizes to nothing (all control/zero-width bytes) renders as
      -- the bare id too, not a dangling trailing space
      if s.isEmpty then ""
      else " " ++ (if s.length > 48 then String.ofList (s.toList.take 48) ++ "…" else s)
  let line (p : ParsedOp) : String :=
    -- actor is attacker-controllable (ADR-0014 T1) — sanitize for the human terminal,
    -- mirroring the `--json` arm above (titles/labels/meta all wrap it too)
    s!"{hlcIso p.stamp.hlc}  {p.op.wire}  {(p.actor.elim "—" sanitizeSingle)}  " ++
      String.intercalate ", " ((opTargets p.op).map (fun t => displayId t ++ titleSuffix t))
  let sinceStr := renderCursor sinceEdge
  let untilStr := renderCursor untilEdge
  -- newest-first pages (plain/`--until`/`--last`) overflow into "older"; the
  -- forward feed (`--since` without `--last`) overflows into "more".
  let overflowMore := if newestFirst then "older" else "more"
  let limitHint := if lastN.isSome then "raise --last" else "--limit 0 for all"
  let body :=
    if matching.isEmpty then "no ops"
    else String.intercalate "\n" (capped.map line)
      ++ (if capped.length < matching.length then
            s!"\n… {matching.length - capped.length} {overflowMore} ({limitHint})" else "")
  let cursorParts := (if sinceStr.isEmpty then [] else [s!"since={sinceStr}"])
                   ++ (if untilStr.isEmpty then [] else [s!"until={untilStr}"])
  return { data := Json.mkObj [("count", jnum matching.length),
                               ("entries", Json.arr (capped.map entry).toArray),
                               ("cursor", Json.mkObj [("since", Json.str sinceStr),
                                                      ("until", Json.str untilStr)])]
           human := body ++ (if cursorParts.isEmpty then ""
                             else "\ncursor: " ++ String.intercalate " " cursorParts)
           notes }

end Tl.Cli
