/- Aggregate statistics and local health checks. -/
import Tl.Cli.Commands.Graph
import Tl.Cli.Commands.Sync

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

def cmdStats (dirOverride : Option String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let s := v.state
  let issues := v.present
  let byEff (st : EffectiveStatus) : Nat := (issues.filter (fun i => v.effStatus i == st)).length
  let ready := (State.readyFast v.rollup s v.now).length
  let blocked := (issues.filter v.blocked).length
  let deferred := (issues.filter v.deferred).length
  let cycles := v.cycleCount
  -- count effective status (rollup-aware): a rolled-up epic counts as done,
  -- exactly as `list`/the glyphs render it — never the raw stored field, which
  -- would report a finished epic as still "open" and disagree with `list`
  -- (ADR-0020 §stats). `open` is split into epics vs tasks so a
  -- stored-open-but-rolled-up epic is never miscounted as workable.
  let openIssues := issues.filter (fun i => v.effStatus i == .Open)
  let openN := openIssues.length
  let openEpics := (openIssues.filter v.isEpic).length
  let openTasks := openN - openEpics
  let inProg := byEff .InProgress
  let doneN := byEff .Done
  let cancelledN := byEff .Cancelled
  let data := Json.mkObj
    [("total", jnum issues.length),
     ("open", jnum openN), ("openEpics", jnum openEpics), ("openTasks", jnum openTasks),
     ("inProgress", jnum inProg), ("done", jnum doneN), ("cancelled", jnum cancelledN),
     ("ready", jnum ready), ("blocked", jnum blocked),
     ("deferred", jnum deferred), ("cycles", jnum cycles)]
  let plural := fun (n : Nat) (w : String) => toString n ++ " " ++ w ++ (if n == 1 then "" else "s")
  let openBreak := plural openEpics "epic" ++ " · " ++ plural openTasks "task"
  -- a small labelled block (§5); §7: green marks the workable (ready) count, so
  -- the open row renders neutral and the derived ready count takes green
  let r : Style → String := fun st =>
    let c (ds : DState) (n : Nat) : String := st.paint ds.colorCode s!"{ds.word} {n}"
    s!"{issues.length} issues\n"
      ++ "  " ++ String.intercalate " · " [s!"open {openN} ({openBreak})", c .inProgress inProg, c .done doneN, c .cancelled cancelledN] ++ "\n"
      ++ "  " ++ String.intercalate " · "
           [st.paint DState.ready.colorCode s!"ready {ready}", c .blocked blocked, c .deferred deferred,
            (if cycles > 0 then st.paint "31" s!"cycles {cycles}" else s!"cycles {cycles}")]
  return { data, human := r Style.plain, render := some r, notes }

/-- The `doctor` git-version check row from a parsed `git --version` (ADR-0006):
    `ok` at/above the floor (git ≥ 2.29), `warn` below it or when git is unreadable.
    Always a warn, never a failure (doctor reports, does not fail — ADR-0008). Pure,
    so the below-floor branch is unit-testable without an actually-old git. -/
def gitVersionRow (v : Option (Nat × Nat)) : Json × Bool :=
  match v with
  | none =>
    (Json.mkObj [("name", Json.str "gitVersion"), ("status", Json.str "warn"),
      ("message", Json.str "could not read `git --version` — git ≥ 2.29 is a runtime prerequisite for the refs/tl/log transport; ensure git is on PATH")], false)
  | some (mj, mn) =>
    let ok := Tl.Sync.gitMeetsFloor (mj, mn)
    (Json.mkObj <|
      [("name", Json.str "gitVersion"), ("status", Json.str (if ok then "ok" else "warn")),
       ("version", Json.str s!"{mj}.{mn}")]
      ++ (if ok then [] else
          [("message", Json.str s!"git {mj}.{mn} is below the required floor git ≥ 2.29 — tl's git plumbing may fail cryptically; upgrade git")]), false)

/-- A remote whose *effective* push URL (after `url.*.insteadOf` /
    `pushInsteadOf`) differs from its configured push target — one visible face
    of the ADR-0012 `HOME` residual: a URL rewrite in a git config `tl` cannot
    scrub without breaking credentials still redirects the push. -/
structure RemoteRewrite where
  remote : String
  configured : String
  effective : String

/-- A push-destination config key whose effective value is supplied by the
    global scope (`~/.gitconfig`) rather than repo-local config — the *other*
    face of the `HOME` residual: not a URL rewrite but the remote *selection*
    or its URL injected wholesale (`tl.remote`, `remote.<n>.url`,
    `remote.<n>.pushurl`). A hostile `HOME` redirects the push through these
    with no rewrite at all, so a rewrite-only check reports `ok` while the log
    goes elsewhere. `value` is the effective (global) value. -/
structure ExternalPushConfig where
  key : String
  value : String

/-- The doctor `gitRouting` row (pure core, branch-testable): the split-brain
    report comparing filesystem discovery with git's classification.
    `routingVars` are the scrubbed (ADR-0012) variables found inherited;
    `stateRoot` / `toplevel` arrive canonicalized (realpath) by the caller;
    `rewrite` is set when the resolved remote's effective push URL differs from
    its configured target; `external` lists push-destination keys sourced from
    the global scope. Every condition warns and teaches — none fails health.
    Routing-vars and the toplevel mismatch are informational (tl's own
    subprocesses scrub the routing environment, and a state directory below its
    repository's toplevel still shares through that repository's ref); the
    rewrite and the external-config list are the two faces of the carried
    residual — the push really does go elsewhere, and disclosure is the whole
    mitigation. -/
def gitRoutingRow (routingVars : List String) (stateRoot : String)
    (toplevel : Option String) (rewrite : Option RemoteRewrite)
    (external : List ExternalPushConfig) (urlError : Option String := none) : Json × Bool :=
  let mismatch := toplevel.elim false (· != stateRoot)
  let msgs :=
    (if routingVars.isEmpty then [] else
      [s!"inherited git routing environment ({String.intercalate ", " routingVars}) — tl ignores it and operates on the repository found by filesystem discovery, but plain `git` in this shell binds elsewhere; unset the variable(s) to align them"])
    ++ (if mismatch then
      [s!"the state directory ({stateRoot}) is not at the repository toplevel ({toplevel.getD ""}) — sharing binds that repository's refs/tl/log; this is expected under an explicit --dir, otherwise move the state directory to the toplevel"]
    else [])
    ++ (match rewrite with
        | some r =>
          [s!"remote '{r.remote}' push URL is rewritten from {r.configured} to {r.effective} by a url.*.insteadOf/pushInsteadOf rule — `tl sync` pushes to the rewritten URL; this is expected if you force a transport for the same repository (e.g. https→ssh), so verify {r.effective} is the intended repository — a rewrite in a git config tl cannot scrub (a relocated or hostile HOME) could otherwise redirect your task log"]
        | none => [])
    ++ (if external.isEmpty then [] else
        [s!"your push destination is set by global git config (~/.gitconfig), not this repository: {String.intercalate ", " (external.map (fun e => s!"{e.key}={e.value}"))} — `tl sync` follows it; if you did not configure this, an inherited or hostile HOME is redirecting your task log (tl cannot scrub HOME without breaking credentials — set these keys in the repo, or run under a HOME you control)"])
    ++ urlError.toList.map (fun message => s!"could not check effective push URLs: {message}")
  (Json.mkObj <|
    [("name", Json.str "gitRouting"),
     ("status", Json.str (if msgs.isEmpty then "ok" else "warn")),
     ("routingVars", Json.arr (routingVars.map Json.str).toArray),
     ("stateRoot", Json.str stateRoot),
     ("repoToplevel", toplevel.elim Json.null Json.str),
     ("remoteRewrite", match rewrite with
        | some r => Json.mkObj [("remote", Json.str r.remote),
                                ("configured", Json.str r.configured),
                                ("effective", Json.str r.effective)]
        | none => Json.null),
     ("externalPushConfig", Json.arr (external.map (fun e =>
        Json.mkObj [("key", Json.str e.key), ("value", Json.str e.value)])).toArray)]
    ++ (if msgs.isEmpty then [] else
        [("message", Json.str (String.intercalate "; " msgs))]), false)

def cmdDoctor (dirOverride : Option String) (sync : Bool) : TlM CmdOut := do
  let d ← discover dirOverride
  -- --sync reconciles first; best-effort (doctor never fails — ADR-0008): keep
  -- the remote leg's result to report what reconciling did, or the error to
  -- disclose if it failed.
  let (synced, syncErr, syncNotes) ← if sync then
      (try (do let (_, r, pn) ← performSync d; pure (some r, none, pn))
       catch e => pure (none, some e.message, ([] : List String)))
    else pure (none, none, [])
  -- doctor reports damage instead of failing on it (ADR-0008 exemption)
  let replicaRow ← try
      match ← loadReplica d with
      | some r => pure (Json.mkObj [("name", Json.str "replica"), ("status", Json.str "ok"),
                                    ("replica", Json.str r.id)], false)
      | none => pure (Json.mkObj [("name", Json.str "replica"), ("status", Json.str "warn"),
                                  ("message", Json.str "no replica id yet — one mints on the first write")], false)
    catch e =>
      pure (Json.mkObj [("name", Json.str "replica"), ("status", Json.str "fail"),
                        ("message", Json.str e.message)], true)
  let clockRow ← try
      let _ ← loadClock d
      pure (Json.mkObj [("name", Json.str "clock"), ("status", Json.str "ok")], false)
    catch e =>
      pure (Json.mkObj [("name", Json.str "clock"), ("status", Json.str "fail"),
                        ("message", Json.str e.message)], true)
  let own ← try loadReplica d catch _ => pure none
  let now ← liftSys (fun e => .mk' .internal s!"{e}") nowMs
  -- doctor reports store damage instead of dying on it (the exemption); the
  -- skew check runs here too, so deferred foreign ops surface as clockSkew.
  -- It reads through the fold cache but never persists it (persist := false):
  -- doctor stays a pure diagnostic, mutating nothing — not even a cache.
  let (loaded, loadFail) ← try
      pure (← readStateCached d false (some now) (own.map (·.id)) (persist := false), none)
    catch e =>
      pure (materialize [] false (some now) (own.map (·.id)), some e)
  let v : View := View.ofLoaded d loaded now own
  let logRows := loaded.refused.map (fun r =>
    let isOwn := own.any (·.id == r.replicaId)
    let repair := r.error.context.lookup "repairCommand"
    (Json.mkObj <| [("name", Json.str "log"),
                 ("status", Json.str (if isOwn then "fail" else "warn")),
                 ("message", Json.str s!"segment {r.replicaId}.jsonl refused: {r.error.message}"),
                 ("segment", Json.str r.replicaId)] ++ (repair.map ("repairCommand", ·)).toList, isOwn))
  let logOk := match loadFail with
    | some e =>
      [(Json.mkObj [("name", Json.str "log"), ("status", Json.str "fail"),
                    ("message", Json.str e.message)], true)]
    | none =>
      if loaded.refused.isEmpty then
        [(Json.mkObj [("name", Json.str "log"), ("status", Json.str "ok")], false)]
      else logRows
  -- graph diagnostics (incl. duplicate-of hygiene, ADR-0008) — all over the
  -- view's pre-hoisted present/edges, so doctor scans the OR-Set views once,
  -- once for all graph checks
  let cyc := v.cycleCount
  -- parents of a present `i` over the hoisted parent-edge view (`pedges` already
  -- filters child-present, and `i` is the child) — avoids re-deriving presentEdges
  -- per issue (the O(N·E) doctor scan)
  -- parents of `i` via the parent-by-child bucket (was an O(E) `v.pedges` filter
  -- per present issue — the O(N·E) doctor scan); the count is order-independent
  let multi := (v.present.filter (fun i => (v.parents i).length > 1)).length
  let dangling := (v.edges.filter (fun (f, t, k) =>
    (k == EdgeKind.Blocks || k == EdgeKind.Parent)
      && (!v.has f || !v.has t))).length
  let dupIssues := (v.present.filter (fun i =>
    match v.duplicateOf i with
    | some t => !v.has t || (v.duplicateOf t).isSome
    | none => false)).length
  let graphBad := decide (cyc > 0)
  let graphRow := (Json.mkObj <|
    [("name", Json.str "graph"),
     ("status", Json.str (if graphBad then "fail"
                          else if multi + dangling + dupIssues > 0 then "warn" else "ok")),
     ("cycles", jnum cyc), ("multiParent", jnum multi),
     ("danglingEdges", jnum dangling), ("duplicateOfIssues", jnum dupIssues)] ++
     (if graphBad then [("message", Json.str s!"{cyc} dependency cycle(s) — run tl dep cycles to inspect them")] else []), graphBad)
  -- stale claims: the window is the `tl.staleAfter` git config (a compact
  -- duration like 1h / 45m / 24h) — there is no hardcoded default (ADR-0013,
  -- amended). Unset ⇒ no stale verdict at all, so the row is omitted; set but
  -- unparseable ⇒ a row that teaches the format. A claim is stale when its
  -- issue is still InProgress and the claim is older than the window.
  let staleRows : List (Json × Bool) ← try
    let staleCfg ← Tl.Sync.gitConfig d "tl.staleAfter"
    pure (match staleCfg with
      | none => []
      | some raw =>
        match Time.parseDurationMs? raw with
        | none =>
          [(Json.mkObj
             [("name", Json.str "staleClaims"), ("status", Json.str "warn"),
              ("message", Json.str s!"git config tl.staleAfter='{sanitizeSingle raw}' is not a valid duration — set e.g. 1h, 45m, or 24h")], false)]
        | some w =>
          let stale := v.present.filter (fun i =>
            (v.issueData i).statusOf == .InProgress
              && match (v.provFor i).claimedAt (v.issueData i) with
                 | some h => now > claimStaleDeadlineMs h w
                 | none => false)
          [(Json.mkObj <|
             [("name", Json.str "staleClaims"),
              ("status", Json.str (if stale.isEmpty then "ok" else "warn")),
              ("window", Json.str raw),
              ("count", jnum stale.length)]
             ++ (if stale.isEmpty then [] else
                 [("ids", Json.arr (stale.map (Lean.Json.str ∘ displayId)).toArray),
                  -- the next-step the signal otherwise dead-ends on (ADR-0013)
                  ("message", Json.str s!"{stale.length} claim(s) stale past {raw} — take one over with `tl claim <id> --steal`, or check with the holder")]), false)])
  catch e =>
    pure [(Json.mkObj [("name", Json.str "staleClaims"), ("status", Json.str "warn"),
      ("message", Json.str s!"could not check stale claims: {sanitizeSingle e.message}")], false)]
  -- clock skew (ADR-0007): foreign ops dated beyond the window are deferred
  -- (held back) until wall-clock catches up — never fatal (convergent and
  -- self-healing). The lead is over both accepted and deferred ops (a deferred
  -- op is absent from maxHlc, so reading maxHlc alone would understate a
  -- far-ahead peer). Warn when an op is deferred OR a clock leads `now` by more
  -- than the (much smaller) warn threshold — so a notably-ahead-but-folded
  -- clock (e.g. a 9h TZ misconfig, within the 24h window) is still flagged.
  let leadMs := (max loaded.maxHlc loaded.maxDeferredHlc) / 2 ^ 16 - now  -- Nat sub: 0 if behind now
  let notablyAhead := leadMs > skewWarnMs
  let skewSegs := (loaded.deferred.map (·.1)).eraseDups
  let skewRow := (Json.mkObj <|
    [("name", Json.str "clockSkew"),
     ("status", Json.str (if !loaded.deferred.isEmpty || notablyAhead then "warn" else "ok")),
     ("deferredOps", jnum loaded.deferred.length),
     ("clockLeadMs", jnum leadMs)]
    ++ (if skewSegs.isEmpty then [] else
        [("segments", Json.arr (skewSegs.map Json.str).toArray)]), false)
  -- sync posture (ADR-0011 §2): local only — no remote contact unless `--sync`
  -- just ran a `tl sync`. upstream/lastSync/ahead from git config + the marker;
  -- the live behind-count is `doctor --sync`'s job (sync then read).
  let syncRow ← try
    let posture ← syncPostureOf d
    -- No `behind` field: it cannot be observed without a fetch, and a --sync
    -- reconcile converges it to 0 — so it would only ever be null/0, never a real
    -- count. Report `ahead` (local unsynced ops) + lastSync always, and what a
    -- --sync reconcile did (reconciled/pushed/pulled) when it ran.
    let warnSync := posture.upstream.isSome &&
      (syncErr.isSome || (synced.isNone && (posture.lastSyncMs.isNone || posture.ahead > 0)))
    let syncMsg :=
      match posture.upstream with
      | none => "no remote configured — sharing is local/stealth only"
      | some name =>
        match syncErr with
        | some err => s!"tried to reconcile with '{name}' but it failed ({err}) — showing local posture; run `tl sync`"
        | none =>
          match synced with
          | some r =>
            if !r.ran then s!"reconciled locally; remote '{name}' not configured for this branch"
            else s!"reconciled with '{name}': " ++ (if r.pushed then "pushed" else "nothing to push")
                   ++ (if r.pulled then ", pulled remote changes" else "")
          | none =>
            match posture.lastSyncMs with
            | none => s!"remote '{name}' configured but never synced — run `tl sync`"
            | some ms =>
              if posture.ahead > 0 then s!"{posture.ahead} local op(s) not yet synced — run `tl sync`"
              else s!"up to date as of the last sync ({Time.isoOfEpochMs ms})"
    pure (Json.mkObj <|
      [("name", Json.str "sync"),
       ("status", Json.str (if warnSync then "warn" else "ok")),
       ("upstream", posture.upstream.elim Json.null Json.str),
       ("lastSync", posture.lastSyncMs.elim Json.null (fun ms => Json.str (Time.isoOfEpochMs ms))),
       ("ahead", jnum posture.ahead)]
      ++ (match synced with
          | some r => [("reconciled", Json.bool true), ("pushed", Json.bool r.pushed),
                       ("pulled", Json.bool r.pulled)]
          | none => [])
      ++ [("message", Json.str syncMsg)], false)
  catch e =>
    pure (Json.mkObj [("name", Json.str "sync"), ("status", Json.str "warn"),
      ("message", Json.str s!"could not check sync posture: {sanitizeSingle e.message}")], false)
  -- Inspect the current pinned tip. An interrupted refresh can leave the
  -- previous marker intact, even though that marker's lines are all on disk.
  let refMarkRow ← try
      let marker ← loadRefMark d
      let current ← if ← isStealth d then pure none
        else if ← Tl.Sync.inGitRepo d then Tl.Sync.refTip d
        else pure none
      match current.orElse (fun _ => marker) with
      | none => pure (Json.mkObj [("name", Json.str "refMark"), ("status", Json.str "ok")], false)
      | some mark =>
        let refSegs ← Tl.Sync.readRefAt d mark
        let (diskSegs, _) ← readSegments d
        let diskIndex := diskSegs.foldl (fun index segment =>
          index.insert segment.replicaId segment.bytes) ({} : Std.HashMap String ByteArray)
        let stale := refSegs.filter (fun rs =>
          let bytes := diskIndex[rs.replicaId]?.getD .empty
          bytes != rs.bytes &&
            !(Tl.Sync.recoveryDelta (completeLines bytes) (completeLines rs.bytes)).isEmpty)
        pure (Json.mkObj
          [("name", Json.str "refMark"),
           ("status", Json.str (if stale.isEmpty then "ok" else "warn")),
           ("staleSegments", jnum stale.length),
           ("message", Json.str (if stale.isEmpty then "on-disk segments contain the inspected ref lines"
             else if own.isNone then Tl.Sync.incompleteRefreshMessage
             else s!"{stale.length} on-disk segment(s) lack lines from the inspected ref — run `tl sync --local` to re-materialize"))], false)
    catch e =>
      pure (Json.mkObj [("name", Json.str "refMark"), ("status", Json.str "warn"),
                        ("message", Json.str s!"could not check the refresh marker: {e.message}")], false)
  -- git runtime floor (ADR-0006): a teaching warn below 2.29, so an older git
  -- surfaces here rather than failing the plumbing cryptically later. doctor
  -- reports, never fails (ADR-0008) — any read error folds to the warn row, like
  -- the sibling shell-touching rows.
  let gitVer ← (try liftSys (fun e => .mk' .internal s!"{e}") Tl.Sync.gitVersion
                catch _ => pure none)
  let gitVerRow := gitVersionRow gitVer
  -- split-brain report (ADR-0012/ADR-0014 T7): inherited routing variables and
  -- the filesystem-discovery vs git-classification comparison, canonicalized
  -- so a symlinked temp/state path doesn't read as a false mismatch. Like the
  -- sibling shell-touching rows, any read error folds into a warn row.
  let routingRow ← try
      -- only the repository-rerouting vars are worth surfacing here (see
      -- repoRoutingVars): a benign inherited XDG_CONFIG_HOME is not a
      -- split-repository condition and must not be nagged about
      let present ← liftSys (fun e => .mk' .internal s!"{e}")
        (Tl.Sync.repoRoutingVars.filterM (fun v => return (← IO.getEnv v).isSome))
      let canon := fun (p : String) => do
        match ← (IO.FS.realPath p).toBaseIO with
        | .ok r => pure r.toString
        | .error _ => pure p
      let stateRoot ← liftSys (fun e => .mk' .internal s!"{e}")
        (canon (if d.base.isEmpty then "." else d.base))
      let top ← Tl.Sync.gitToplevel d
      let top ← liftSys (fun e => .mk' .internal s!"{e}") (top.mapM canon)
      -- the carried residual, made visible: a url.*.insteadOf /
      -- url.*.pushInsteadOf rewrite living in a config tl cannot scrub (a
      -- relocated HOME) silently redirects the push. `remote get-url --push`
      -- resolves the actual push target (applying both rewrite forms) without
      -- touching the network, so this stays on doctor's local-only path
      -- (ADR-0011 §2). The baseline is the *raw* push target — a deliberate
      -- `remote.<n>.pushurl` (else `.url`), read without rewrites — so a
      -- legitimately configured distinct push URL is not a false positive;
      -- only an insteadOf-style rewrite moves the resolved URL off it.
      -- also disclose the other face of the residual: the remote *selection*
      -- or its URL injected wholesale from ~/.gitconfig (tl.remote /
      -- remote.<n>.url / .pushurl), which redirects the push with no URL
      -- rewrite at all — a rewrite-only check would report ok.
      let (rewrite, external, urlError) ← (do
        match ← Tl.Sync.resolveRemote d with
        | none => pure (none, [], none)
        | some remote =>
          -- rewrite: compare EVERY raw push target against what git resolves
          -- it to (both lists in config order; git pushes to every pushurl, so
          -- a rewrite of a non-first push URL is invisible to a single-URL
          -- read). The first raw target that resolves to a different URL is the
          -- disclosed redirect.
          let allPushurl ← Tl.Sync.gitConfigAll d s!"remote.{remote}.pushurl"
          let hasPushurl := !allPushurl.isEmpty
          let rawPush ← if hasPushurl then pure allPushurl
                        else Tl.Sync.gitConfigAll d s!"remote.{remote}.url"
          -- Git versions that cannot expand a remote defined only in the
          -- global scope can still provide its configuration origin below.
          let (rewrite, urlError) ← try
            let effPush ← Tl.Sync.effectivePushUrls d remote
            let rewrite := (rawPush.zip effPush).find? (fun p => p.1 != p.2)
              |>.map (fun p => ({ remote, configured := p.1, effective := p.2 } : RemoteRewrite))
            pure (rewrite, none)
          catch e => pure (none, some (sanitizeSingle e.message))
          -- external: push-destination keys sourced from the global scope,
          -- mirroring resolveRemote's chain — the winning selector (tl.remote,
          -- else branch.<current>.remote; a literal "origin" has no config to
          -- inject), then the selected remote's push targets (every global
          -- pushurl value is an extra push target regardless of a local one;
          -- else the url when no pushurl is set). Built from small pre-sized
          -- lists (no repeated `++ [x]`).
          let globalOf := fun (key : String) => do
            if ← Tl.Sync.configFromGlobal d key then
              pure [({ key, value := (← Tl.Sync.gitConfigScopedAll d "--global" key).head?.getD "" }
                      : ExternalPushConfig)]
            else pure ([] : List ExternalPushConfig)
          let selectorExt ← (do
            if (← Tl.Sync.gitConfig d "tl.remote").isSome then globalOf "tl.remote"
            else match ← Tl.Sync.currentBranch d with
              | some b => globalOf s!"branch.{b}.remote"
              | none => pure [])
          let pushurlExt := (← Tl.Sync.gitConfigScopedAll d "--global" s!"remote.{remote}.pushurl").map
            (fun v => ({ key := s!"remote.{remote}.pushurl", value := v } : ExternalPushConfig))
          let urlExt ← if hasPushurl then pure [] else globalOf s!"remote.{remote}.url"
          pure (rewrite, selectorExt ++ pushurlExt ++ urlExt, urlError))
      pure (gitRoutingRow present stateRoot top rewrite external urlError)
    catch e =>
      pure (Json.mkObj [("name", Json.str "gitRouting"), ("status", Json.str "warn"),
                        ("message", Json.str s!"could not check git routing: {e.message}")], false)
  let rows := [replicaRow, clockRow] ++ logOk ++ [graphRow] ++ staleRows ++ [skewRow, syncRow, refMarkRow, routingRow, gitVerRow]
  let healthy := rows.all (fun (_, failed) => !failed)
  let data := Json.mkObj
    [("healthy", Json.bool healthy),
     ("checks", Json.arr (rows.map (·.1)).toArray)]
  let details := rows.filterMap fun (row, _) => do
    let field := fun key => ((row.getObjVal? key).bind (·.getStr?)).toOption
    let status ← field "status"
    guard (status != "ok")
    let name ← field "name"
    let message := (field "message").getD s!"run tl doctor --json for {name} details"
    let shown := sanitizeSingle message
    let command := (field "repairCommand").filter (fun cmd => !shown.contains cmd)
    return String.intercalate "\n" (s!"{status} {name}: {shown}" :: command.toList)
  let summary := (if healthy then "healthy" else "PROBLEMS FOUND") ++
    s!" — {rows.length} checks ({(rows.filter (·.2)).length} failing)"
  return { data, human := String.intercalate "\n" (summary :: details), notes := syncNotes }

end Tl.Cli
