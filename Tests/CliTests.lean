/-
`Tests.CliTests` — the CLI contract (ADR-0008 §`--json`, ADR-0020 shapes).

In-process rows drive `runVerb` — the same code path the binary runs —
against `--dir` temp states: per-verb payload fields, the guard refusals
with their pinned context, idempotent re-close, the dep-ack tri-state
(added/removed/noop), resolution (prefix, alias normalization, ambiguity,
slug-vs-id), doctor's checks, and the usage errors. Spawned-binary rows
cover what only a process boundary shows: stdout envelope bytes, exit
codes, `TL_DIR`, and `GIT_CEILING_DIRECTORIES`. The review-driven rows
(`--skip-bad` wiring, trailing-slash `--dir`, uppercase `TL-` tokens,
'='-bearing flag values, partial-init completion, render sanitization in
payloads, write-path refusal disclosures, the superseded claim outcome,
doctor surviving store damage) each pin a fixed contract bug.
-/
import Tl.Cli.Main
import Tests.Harness

namespace Tl.Tests

open Tl.Cli
open Tl.Store
open Tl.Kernel
open Tl.Format
open Lean (Json)

private def jGet (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
private def jStr (j : Json) (k : String) : Option String :=
  (jGet j k).bind (fun v => v.getStr?.toOption)
private def jBool (j : Json) (k : String) : Option Bool :=
  (jGet j k).bind (fun v => v.getBool?.toOption)
private def jNat (j : Json) (k : String) : Option Nat :=
  (jGet j k).bind (fun v => v.getNat?.toOption)
private def jArr (j : Json) (k : String) : List Json :=
  ((jGet j k).bind (fun v => v.getArr?.toOption)).map (·.toList) |>.getD []
/-- Like `jArr`, but keeps the decode result as an `Option`: `some cs` only when
    `k` is present AND its value decodes as a JSON array. Unlike `jArr` (which
    collapses a missing key, `null`, `{}`, or `""` all to `[]`), this lets a test
    tell a genuine empty array `[]` apart from an absent or wrongly-typed value. -/
private def jArr? (j : Json) (k : String) : Option (List Json) :=
  ((jGet j k).bind (fun v => v.getArr?.toOption)).map (·.toList)
/-- A string field of a nested object: `jSub j "cursor" "since"` reads
    `j.cursor.since` (the dual-edge `tl log` cursor, ADR-0025). -/
private def jSub (j : Json) (k sub : String) : Option String :=
  (jGet j k).bind (fun c => jStr c sub)

/-- Top-level member names of a JSON object, key-ascending (the canonical
    member order); `[]` for non-objects. Backs the exact-key-set shape pins:
    a field-presence predicate cannot catch an accidentally added or renamed
    payload field, `jKeys` equality can. -/
private def jKeys (j : Json) : List String :=
  match j with
  | .obj kvs => (kvs.toArray.map (·.1)).toList
  | _ => []

private def run' (args : List String) : IO (Except Tl.Error CmdOut) :=
  (runVerb args).run

private def parsedListFacetTests : List Outcome :=
  match parseListFacets ["frontend"] ["me"] ["open"] ["2"] (some "1h") with
  | .error error => [{
      name := "parsed list facets retain their accepted raw values"
      passed := false
      msg := error.message }]
  | .ok parsed =>
    [ checkEq "parsed list facets retain labels" parsed.labels ["frontend"],
      checkEq "parsed list facets retain assignees" parsed.assignees ["me"],
      checkEq "parsed list facets retain status spellings" parsed.statusArgs ["open"],
      checkEq "parsed list facets retain priority spellings" parsed.priorityArgs ["2"],
      checkEq "parsed list facets retain the stale spelling" parsed.staleArg (some "1h"),
      checkEq "parsed list facets pair status spellings with parsed statuses"
        parsed.statuses [.Open],
      checkEq "parsed list facets pair priority spellings with parsed priorities"
        parsed.priorities [2],
      checkEq "parsed list facets pair stale spelling with its duration"
        parsed.staleWindow (some 3600000) ]

private def expectData (name : String) (args : List String) (f : Json → Bool)
    (detail : Json → String := fun j => j.compress) : IO Outcome := do
  match ← run' args with
  | .ok out =>
    if f out.data then return { name, passed := true }
    else return { name, passed := false, msg := detail out.data }
  | .error e => return { name, passed := false, msg := s!"{e.code.wire}: {e.message}" }

private def expectErr (name : String) (args : List String) (code : Tl.ErrorCode)
    (ctxCheck : Tl.Error → Bool := fun _ => true) : IO Outcome := do
  match ← run' args with
  | .error e =>
    if e.code = code && ctxCheck e then return { name, passed := true }
    else return { name, passed := false, msg := s!"got {e.code.wire} ({e.message})" }
  | .ok out => return { name, passed := false, msg := s!"succeeded: {out.data.compress}" }

/-- A fresh initialized project; returns the `--dir` argument value. -/
private def freshDir : IO String := do
  let root ← IO.FS.createTempDir
  let target := (root / ".tl").toString
  let _ ← run' ["init", "--dir", target]
  return target

/-- Create an issue and return its bare id. -/
private def mkIssue (dir : String) (title : String) (extra : List String := []) : IO String := do
  match ← run' (["create", title, "--dir", dir, "--actor", "tester"] ++ extra) with
  | .ok out => return ((jStr out.data "id").getD "").drop 3 |>.toString
  | .error e => throw (IO.userError s!"create failed: {e.message}")

def cliBasicTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- version
  o := o ++ [← expectData "version payload" ["version"]
    (fun j => jStr j "version" == some "0.2.0" && jNat j "logFormat" == some 3)]
  -- licenses (ADR-0006): the embedded notice is byte-equal to the repo-root
  -- THIRD-PARTY-LICENSES file (the source of truth — a drifted regeneration
  -- fails here), human output IS the notice (human/json parity), the
  -- --licenses spelling dispatches, and positionals are refused
  let onDisk ← IO.FS.readFile "THIRD-PARTY-LICENSES"
  o := o ++
    [check "embedded thirdPartyLicenses matches THIRD-PARTY-LICENSES on disk"
       (thirdPartyLicenses == onDisk)
       s!"embedded {thirdPartyLicenses.length} bytes, file {onDisk.length} bytes — regenerate Tl/Cli/Licenses.lean from the file",
     check "the notice names the GMP/LGPLv3 obligation and libuv"
       ((thirdPartyLicenses.splitOn "GNU LESSER GENERAL PUBLIC LICENSE").length > 1
        && (thirdPartyLicenses.splitOn "libuv").length > 1) ""]
  -- drift test: the notice must attest the project's CURRENT pins. A
  -- lean-toolchain or lake-manifest.json bump fails here until the notice is
  -- regenerated (`lake env lean --run scripts/GenLicenses.lean`)
  let toolchainVer := ((← IO.FS.readFile "lean-toolchain").trimAscii.toString.splitOn ":").getLast!
  o := o ++ [check "the notice names the pinned toolchain version"
    ((thirdPartyLicenses.splitOn toolchainVer).length > 1)
    s!"lean-toolchain pins {toolchainVer} — regenerate the notice"]
  o := o ++ [match Json.parse (← IO.FS.readFile "lake-manifest.json") with
    | .ok m =>
      let revs := (jArr m "packages").filterMap (fun p => jStr p "rev")
      let missing := revs.filter (fun r => (thirdPartyLicenses.splitOn r).length ≤ 1)
      check "the notice carries every lake-manifest.json package rev"
        (!revs.isEmpty && missing.isEmpty)
        s!"manifest revs missing from the notice: {missing} — regenerate it"
    | .error e => { name := "the notice carries every manifest rev", passed := false,
                    msg := s!"lake-manifest.json did not parse: {e}" }]
  -- license-compatibility gate: every manifest package's LICENSE file must
  -- classify to the allowlist below (permissive, Apache-2.0-compatible,
  -- binary-embeddable with a notice). Adding a package under any other
  -- license — copyleft, unknown, or missing — fails here; extending the
  -- allowlist is a deliberate ADR-0006 edit, not a side effect of `lake update`
  match Json.parse (← IO.FS.readFile "lake-manifest.json") with
  | .ok m =>
    let names := (jArr m "packages").filterMap (fun p => jStr p "name")
    let mut bad : List String := []
    for n in names do
      let licPath := System.FilePath.mk ".lake" / "packages" / n / "LICENSE"
      let text ← try IO.FS.readFile licPath catch _ => pure ""
      -- allowlist, anchored to the head of the file (a license names itself
      -- up top; a mere mention further down must not classify the file)
      let head := String.intercalate "\n" ((text.splitOn "\n").take 40)
      let isApache := (head.splitOn "Apache License").length > 1
        && (head.splitOn "Version 2.0").length > 1
      let isMit := (head.splitOn "MIT License").length > 1
        || (head.splitOn "Permission is hereby granted, free of charge").length > 1
      -- belt for dual/mixed grants: the shared all-caps title substring of the
      -- whole GPL family (GPL, LGPL, AGPL — "GNU [LESSER|AFFERO] GENERAL
      -- PUBLIC LICENSE") anywhere in the file forces a human decision even if
      -- the head classified as permissive
      let gplFamily := (text.splitOn "GENERAL PUBLIC LICENSE").length > 1
      if !(isApache || isMit) || gplFamily then bad := bad ++ [n]
    o := o ++ [check "every manifest package license is on the permissive allowlist (Apache-2.0/MIT)"
      (!names.isEmpty && bad.isEmpty)
      s!"packages with a missing/copyleft/unclassified LICENSE: {bad} — an incompatible license needs an ADR-0006 decision, not a silent dep add"]
  | .error e =>
    o := o ++ [{ name := "manifest license allowlist", passed := false,
                 msg := s!"lake-manifest.json did not parse: {e}" }]
  o := o ++ [← expectData "licenses payload carries the notice text" ["licenses"]
    (fun j => jStr j "text" == some thirdPartyLicenses) (fun _ => "text ≠ embedded notice")]
  o := o ++ [match ← run' ["licenses"] with
    | .ok out => check "licenses human output is the notice (final newline deferred to println)"
        (out.human ++ "\n" == thirdPartyLicenses) ""
    | .error e => { name := "licenses human output", passed := false, msg := e.message }]
  o := o ++ [← expectData "--licenses dispatches like licenses" ["--licenses"]
    (fun j => jStr j "text" == some thirdPartyLicenses) (fun _ => "text ≠ embedded notice")]
  o := o ++ [← expectErr "licenses refuses positionals" ["licenses", "extra"] .usage]
  -- init: created, file contents, idempotent rerun
  let root ← IO.FS.createTempDir
  let target := (root / ".tl").toString
  o := o ++ [← expectData "init creates" ["init", "--dir", target]
    (fun j => jBool j "created" == some true && (jStr j "replica").isSome)]
  let replicaFile ← IO.FS.readFile (root / ".tl" / "local" / "replica")
  let gitignore ← IO.FS.readFile (root / ".tl" / ".gitignore")
  o := o ++
    [check "init minted a valid replica" (Tl.Clock.Replica.mk replicaFile.trimAscii.toString).valid,
     check "init wrote the * self-ignore" (gitignore == "*\n"),
     ← expectData "init is idempotent" ["init", "--dir", target]
       (fun j => jBool j "created" == some false)]
  -- discovery (ADR-0011 §3): init writes the gitignored primer and suggests
  -- the committed pointer without editing the user's agent file
  let root3 ← IO.FS.createTempDir
  IO.FS.writeFile (root3 / "AGENTS.md") "# proj\n"
  let initRes ← run' ["init", "--dir", (root3 / ".tl").toString]
  o := o ++
    [(match initRes with
      | .ok out => check "init suggests the discovery pointer in its notes"
          (out.notes.contains discoveryPointer && out.notes.any (·.contains "AGENTS.md"))
          (String.intercalate "|" out.notes)
      | .error e => { name := "init suggests the discovery pointer", passed := false, msg := e.message }),
     check "init wrote the .tl/README.md primer"
       ((← IO.FS.readFile (root3 / ".tl" / "README.md")).startsWith "# tl"),
     check "init left a pre-existing AGENTS.md untouched"
       ((← IO.FS.readFile (root3 / "AGENTS.md")) == "# proj\n")]
  -- create echo (ADR-0020): display id, defaults, provenance, dependencies
  let dir ← freshDir
  o := o ++ [← expectData "create echoes the full issue"
    ["create", "Design the AST", "--dir", dir, "-p", "0", "--actor", "carol"]
    (fun j =>
      ((jStr j "id").getD "").startsWith "tl-"
      && jStr j "status" == some "open" && jStr j "effectiveStatus" == some "open"
      && jNat j "priority" == some 0 && jBool j "ready" == some true
      && jBool j "isEpic" == some false
      && ((jGet j "provenance").bind (fun p => jStr p "createdBy")) == some "carol"
      && (jStr j "createdAt").isSome && (jStr j "updatedAt").isSome)]
  -- default priority is 2
  o := o ++ [← expectData "create defaults priority 2" ["create", "x", "--dir", dir, "--actor", "t"]
    (fun j => jNat j "priority" == some 2)]
  -- sync progress notice (stderr-only, sanitized before it bypasses Main's chokepoint)
  o := o ++
    [check "remoteSyncNotice names the resolved remote"
       (remoteSyncNotice "origin" == "syncing with remote 'origin'…"),
     check "the surfaced sync notice strips control/ANSI bytes from the remote name"
       (sanitizeSingle (remoteSyncNotice "ev\x1b[31mil") == "syncing with remote 'evil'…")]
  return o

def cliWorkLoopTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let blocker ← mkIssue dir "Design the AST" ["-p", "0"]
  let blocked ← mkIssue dir "Write the parser" ["--blocked-by", "tl-" ++ blocker]
  -- ready: ranked, the blocked issue excluded; count/items; limit
  o := o ++
    [← expectData "ready lists only workable items" ["ready", "--dir", dir]
      (fun j => jNat j "count" == some 1
        && (jArr j "items").all (fun r => jStr r "id" == some ("tl-" ++ blocker))),
     ← expectData "create with inline edge shows dependencies"
       ["show", "tl-" ++ blocked, "--dir", dir]
       (fun j => (jArr j "dependencies").length == 1
         && jBool j "blocked" == some true && jBool j "ready" == some false),
     ← expectData "list counts all, capped items" ["list", "--dir", dir, "--limit", "1"]
       (fun j => jNat j "count" == some 2 && (jArr j "items").length == 1),
     ← expectData "--limit 0 means all" ["list", "--dir", dir, "--limit", "0"]
       (fun j => (jArr j "items").length == 2)]
  -- why: transitive blockers with direct flag
  o := o ++ [← expectData "why names the blocker" ["why", "tl-" ++ blocked, "--dir", dir]
    (fun j => jBool j "ready" == some false
      && (jArr j "blockedBy").all (fun r =>
            jStr r "id" == some ("tl-" ++ blocker) && jBool r "direct" == some true))]
  -- unblocks: the downward mirror — closing the blocker frees the blocked issue
  o := o ++ [← expectData "unblocks names the freed dependent" ["unblocks", "tl-" ++ blocker, "--dir", dir]
    (fun j => jNat j "count" == some 1
      && (jArr j "freed").all (fun r => jStr r "id" == some ("tl-" ++ blocked))),
   ← expectData "unblocks of a leaf frees nothing" ["unblocks", "tl-" ++ blocked, "--dir", dir]
    (fun j => jNat j "count" == some 0 && (jArr j "freed").length == 0)]
  -- dep critical: the blocker outranks the leaf (weight = transitive dependents)
  o := o ++ [← expectData "dep critical ranks the blocker first" ["dep", "critical", "--dir", dir]
    (fun j => jNat j "count" == some 1
      && ((jArr j "items").head?.bind (fun r => jStr r "id")) == some ("tl-" ++ blocker))]
  -- dep relate / unrelate: a symmetric link, visible in dependencies, retractable
  o := o ++ [← expectData "dep relate links two issues"
      ["dep", "relate", "tl-" ++ blocker, "tl-" ++ blocked, "--dir", dir, "--actor", "t"]
    (fun j => jStr j "status" == some "added"),
   ← expectData "the related edge shows in dependencies" ["show", "tl-" ++ blocker, "--dir", dir]
    (fun j => (jArr j "dependencies").any (fun e => jStr e "type" == some "related")),
   ← expectData "dep unrelate retracts it"
      ["dep", "unrelate", "tl-" ++ blocker, "tl-" ++ blocked, "--dir", dir, "--actor", "t"]
    (fun j => jStr j "status" == some "removed"),
   ← expectData "the related edge is gone" ["show", "tl-" ++ blocker, "--dir", dir]
    (fun j => !((jArr j "dependencies").any (fun e => jStr e "type" == some "related")))]
  -- claim refusals: not-ready target, with blockedBy reasons
  o := o ++ [← expectErr "claim of a blocked issue is not-claimable"
    ["claim", "tl-" ++ blocked, "--dir", dir, "--actor", "carol"] .notClaimable
    (fun e => e.context.any (fun (k, v) =>
      k == "reasons" && ((jGet v "blockedBy").isSome)))]
  -- claim the ready one: outcome won, assignee set
  o := o ++ [← expectData "claim wins and echoes the claim block"
    ["claim", "tl-" ++ blocker, "--dir", dir, "--actor", "carol"]
    (fun j => jStr j "assignee" == some "carol" && jStr j "status" == some "in_progress"
      && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "won")]
  -- show now carries the recent-claim block
  o := o ++ [← expectData "show carries the recent claim block"
    ["show", "tl-" ++ blocker, "--dir", dir]
    (fun j => ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "won")]
  -- already-claimed target refuses with assignee reason
  o := o ++ [← expectErr "claim of an in-progress issue is not-claimable"
    ["claim", "tl-" ++ blocker, "--dir", dir, "--actor", "dana"] .notClaimable
    (fun e => e.context.any (fun (k, v) =>
      k == "reasons" && ((jGet v "assignee").isSome || (jGet v "status").isSome)))]
  -- close: unblocked carries the freed dependent
  o := o ++ [← expectData "close frees the dependent (unblocked)"
    ["close", "tl-" ++ blocker, "--dir", dir, "--as", "done", "--actor", "carol"]
    (fun j => jStr j "closeResolution" == some "done" && (jStr j "closedAt").isSome
      && (jArr j "unblocked").any (fun x => x.getStr?.toOption == some ("tl-" ++ blocked)))]
  -- idempotent re-close: succeeds, empty unblocked, still closed
  o := o ++ [← expectData "re-close with the same resolution is a no-op"
    ["close", "tl-" ++ blocker, "--dir", dir, "--as", "done", "--actor", "carol"]
    (fun j => jStr j "status" == some "done" && (jArr j "unblocked").isEmpty)]
  -- different resolution is a plain rewrite
  o := o ++ [← expectData "re-close with a different resolution rewrites"
    ["close", "tl-" ++ blocker, "--dir", dir, "--as", "cancelled", "--actor", "carol"]
    (fun j => jStr j "closeResolution" == some "cancelled" && jStr j "status" == some "cancelled")]
  -- update echo
  o := o ++
    [← expectData "update rewrites the title"
      ["update", "tl-" ++ blocked, "--dir", dir, "--title", "Parser v2", "--actor", "t"]
      (fun j => jStr j "title" == some "Parser v2"),
     ← expectErr "update without flags is usage"
       ["update", "tl-" ++ blocked, "--dir", dir] .usage]
  -- the notes scalar is retired (ADR-0027): each old flag is a usage error
  -- that teaches `tl note add`
  o := o ++
    [← expectErr "--notes is a retired-flag usage error"
       ["update", "tl-" ++ blocked, "--dir", dir, "--notes", "reset", "--actor", "t"] .usage,
     ← expectErr "--append-notes is a retired-flag usage error"
       ["update", "tl-" ++ blocked, "--dir", dir, "--append-notes", "x", "--actor", "t"] .usage]
  return o

def cliCloseGuardTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let epic ← mkIssue dir "The epic"
  let child ← mkIssue dir "The child" ["--parent", "tl-" ++ epic]
  -- epic --as done refused with openChildren context
  o := o ++ [← expectErr "epic close --as done is not-closeable"
    ["close", "tl-" ++ epic, "--dir", dir, "--as", "done", "--actor", "t"] .notCloseable
    (fun e => e.context.any (fun (k, v) =>
      k == "reasons" && (jGet v "openChildren").isSome))]
  -- --as cancelled is allowed on an epic
  o := o ++ [← expectData "epic close --as cancelled is allowed"
    ["close", "tl-" ++ epic, "--dir", dir, "--as", "cancelled", "--actor", "t"]
    (fun j => jStr j "status" == some "cancelled")]
  -- all-children-closed epic: --as done is still refused (rollup-only, ADR-0003),
  -- but the message must not read the contradictory "open: 0" — it teaches
  -- already-done-via-rollup, and openChildren is the empty array
  let epic2 ← mkIssue dir "Rolled-up epic"
  let child2 ← mkIssue dir "Last child" ["--parent", "tl-" ++ epic2]
  let _ ← run' ["close", "tl-" ++ child2, "--dir", dir, "--as", "done", "--actor", "t"]
  o := o ++
    [← expectErr "epic close --as done with all children closed teaches rollup (not 'open: 0')"
      ["close", "tl-" ++ epic2, "--dir", dir, "--as", "done", "--actor", "t"] .notCloseable
      (fun e => (e.message.splitOn "already done via child rollup").length > 1
        && (e.message.splitOn "open:").length == 1)]
  -- duplicate: stored canonical target renders in display form
  let canonical ← mkIssue dir "The canonical"
  let dupe ← mkIssue dir "The dupe"
  o := o ++
    [← expectErr "self-duplicate is not-closeable"
      ["close", "tl-" ++ dupe, "--dir", dir, "--as", "duplicate", "--of", "tl-" ++ dupe,
       "--actor", "t"] .notCloseable
      (fun e => e.context.any (fun (k, v) =>
        k == "reasons" && (jGet v "selfDuplicate").isSome)),
     ← expectData "close --as duplicate records the canonical target"
       ["close", "tl-" ++ dupe, "--dir", dir, "--as", "duplicate", "--of", "tl-" ++ canonical,
        "--actor", "t"]
       (fun j => jStr j "status" == some "cancelled"
         && jStr j "closeResolution" == some "duplicate"
         && ((jGet j "meta").bind (fun m => jStr m "duplicate-of")) == some ("tl-" ++ canonical)),
     ← expectData "duplicate re-close with the same target is a no-op"
       ["close", "tl-" ++ dupe, "--dir", dir, "--as", "duplicate", "--of", "tl-" ++ canonical,
        "--actor", "t"]
       (fun j => jStr j "closeResolution" == some "duplicate"),
     -- deliberately allowed (the pinned `close --as duplicate [--of <id>]`
     -- surface): a targetless duplicate closes as cancelled/duplicate and
     -- records no duplicate-of meta — not an oversight
     ← (do
       let loner ← mkIssue dir "Targetless dupe"
       expectData "targetless --as duplicate is allowed (pinned contract)"
         ["close", "tl-" ++ loner, "--dir", dir, "--as", "duplicate", "--actor", "t"]
         (fun j => jStr j "status" == some "cancelled"
           && jStr j "closeResolution" == some "duplicate"
           && ((jGet j "meta").bind (fun m => jStr m "duplicate-of")).isNone)),
     ← expectData "child close completes the epic by rollup"
       (["close", "tl-" ++ child, "--dir", dir, "--as", "done", "--actor", "t"])
       (fun j => jStr j "status" == some "done")]
  -- the cancelled epic stays cancelled (manual-cancel precedence)
  o := o ++ [← expectData "manual epic cancel takes precedence over rollup"
    ["show", "tl-" ++ epic, "--dir", dir]
    (fun j => jStr j "effectiveStatus" == some "cancelled")]
  return o

private def expectCycleRows (dir kind : String) (members : List (String × String)) :
    IO Outcome := do
  let name := s!"{kind} cycle shows the same members in human and JSON output"
  match ← run' ["dep", "cycles", "--dir", dir] with
  | .error e => return check name false e.message
  | .ok out =>
    let ids := members.map fun (id, _) => "tl-" ++ id
    let cycles := jArr out.data "cycles"
    let matchingCycle := cycles.any fun c =>
      jStr c "kind" == some kind &&
      let actual := (jArr c "issues").filterMap (·.getStr?.toOption)
      actual.length == ids.length && ids.all actual.contains
    let lines := out.human.splitOn "\n"
    return check name (matchingCycle && lines.contains s!"{kind} cycle" &&
      members.all (fun (id, title) => lines.contains s!"  tl-{id}  {title}")) out.human

def cliCycleEvidenceTests : IO (List Outcome) := do
  let dir ← freshDir
  let a := "tl-" ++ (← mkIssue dir "Alpha")
  let b := "tl-" ++ (← mkIssue dir "Beta")
  let args := ["--dir", dir, "--actor", "test"]
  let _ ← run' (["parent", "set", a, b] ++ args)
  let _ ← run' (["parent", "set", b, a] ++ args)
  let added ← run' (["dep", "add", a, b] ++ args)
  let sorted := [(a, "Alpha"), (b, "Beta")].mergeSort (fun (l, _) (r, _) => decide (l ≤ r))
  let members := sorted.map (·.1)
  let expectedNote :=
    s!"edge between {b} and {a} closes a readiness cycle — undo this edge with `tl dep remove {a} {b}`. Members: {String.intercalate ", " members}"
  let expectedHuman := String.intercalate "\n" <|
    "1 cycle(s) — break each with `tl parent remove` (or move a member with `tl parent set`)" ::
    "parent cycle" :: sorted.map (fun (id, title) => s!"  {id}  {title}")
  let expectedRows := [Json.mkObj
    [("kind", Json.str "parent"), ("issues", Json.arr (members.map Json.str).toArray)]]
  let cycles ← run' ["dep", "cycles", "--dir", dir]
  return [
    (match added with
      | .error e => check "new blocks edge in a parent SCC still warns" false e.message
      | .ok out => checkEq "new blocks edge in a parent SCC still warns" out.notes [expectedNote]),
    (match cycles with
      | .error e => check "cycle report suppresses only the duplicate readiness row" false e.message
      | .ok out => check "cycle report suppresses only the duplicate readiness row"
        (jNat out.data "count" == some 1 && jArr out.data "cycles" == expectedRows &&
          out.human == expectedHuman) (out.data.compress ++ "\n" ++ out.human)),
    ← expectData "stats counts the parent witness once" ["stats", "--dir", dir]
      (fun j => jNat j "cycles" == some 1),
    ← expectData "doctor counts the parent witness once" ["doctor", "--dir", dir]
      (fun j => (jArr j "checks").any (fun row =>
        jStr row "name" == some "graph" && jStr row "status" == some "fail" &&
        jNat row "cycles" == some 1))]

private def cliCycleWriteTests : IO (List Outcome) := do
  let dir ← freshDir
  let a ← mkIssue dir "first"
  let b ← mkIssue dir "second"
  let c ← mkIssue dir "unrelated"
  let first := "tl-" ++ a
  let second := "tl-" ++ b
  let third := "tl-" ++ c
  let edge (verb sub source target : String) := run' [verb, sub, source, target, "--dir", dir, "--actor", "t"]
  let checkWrite (name kind repair : String) (result : Except Tl.Error CmdOut) :=
    match result with
    | .error e => check name false e.message
    | .ok out =>
      check name (out.notes.any fun note => note.contains s!"closes a {kind} cycle" &&
        note.contains repair && note.contains first && note.contains second)
        (String.intercalate "\n" out.notes)
  let checkQuiet (name expected : String) (result : Except Tl.Error CmdOut) :=
    match result with
    | .error e => check name false e.message
    | .ok out => check name (jStr out.data "status" == some expected && out.notes.isEmpty)
      (out.data.compress ++ String.intercalate "\n" out.notes)
  let noCycle ← edge "dep" "add" first second
  let cycle ← edge "dep" "add" second first
  let before ← run' ["log", "--since", "all", "--dir", dir]
  let retry ← edge "dep" "add" second first
  let after ← run' ["log", "--since", "all", "--dir", dir]
  let nearby ← edge "dep" "add" third first
  let self ← edge "dep" "add" third third
  let selfCheck := match self with
    | .error e => check "self block warns and remains added" false e.message
    | .ok out => check "self block warns and remains added"
      (jStr out.data "status" == some "added" &&
        out.notes.any (fun n => n.contains "closes a blocks cycle" &&
          n.contains s!"tl dep remove {third} {third}")) out.human
  let _ ← edge "parent" "set" first second
  let parent ← edge "parent" "set" second first
  let mixDir ← freshDir
  let epic ← mkIssue mixDir "epic"
  let child ← mkIssue mixDir "child" ["--parent", "tl-" ++ epic]
  let mixed ← run' ["dep", "add", "tl-" ++ child, "tl-" ++ epic, "--dir", mixDir, "--actor", "t"]
  let count (out : Except Tl.Error CmdOut) := out.toOption.bind (jNat ·.data "count")
  return [
    checkQuiet "ordinary blocks edge has no cycle warning" "added" noCycle,
    checkWrite "blocks cycle warns with exact repair order" "blocks" s!"tl dep remove {second} {first}" cycle,
    checkQuiet "retrying a cyclic edge reports noop without another warning" "noop" retry,
    check "retrying dep add appends no operation" ((count before).isSome && count before == count after),
    checkQuiet "an edge touching a cyclic SCC without a return path has no warning" "added" nearby,
    selfCheck,
    checkWrite "parent cycle warns with exact repair order" "parent" s!"tl parent remove {second} {first}" parent,
    match mixed with
      | .error e => check "mixed deadlock warns" false e.message
      | .ok out => check "mixed deadlock warns" (out.notes.any (fun n =>
          n.contains "closes a readiness cycle" && n.contains s!"tl dep remove tl-{child} tl-{epic}"))
          out.human]

def cliDepTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let a ← mkIssue dir "A"
  let b ← mkIssue dir "B"
  o := o ++
    [← expectData "dep add acks the edge"
      ["dep", "add", "tl-" ++ a, "tl-" ++ b, "--dir", dir, "--actor", "t"]
      (fun j => jStr j "type" == some "blocks" && jStr j "from" == some ("tl-" ++ b)
        && jStr j "to" == some ("tl-" ++ a) && jStr j "status" == some "added"),
     ← expectData "dep remove acks removal"
      ["dep", "remove", "tl-" ++ a, "tl-" ++ b, "--dir", dir, "--actor", "t"]
      (fun j => jStr j "status" == some "removed"),
     ← expectData "second dep remove is a disclosed noop"
      ["dep", "remove", "tl-" ++ a, "tl-" ++ b, "--dir", dir, "--actor", "t"]
      (fun j => jStr j "status" == some "noop")]
  -- the `no cycles` branch (rows.isEmpty): an acyclic graph with a *live* edge
  -- (the ack is asserted, so this is not a trivially empty graph) reports
  -- count 0 with `cycles` decoding as a genuine empty array, and the human is
  -- the bare `no cycles` — no repair hint, so neither the `dep` nor the
  -- `parent` verb is named. The has-cycles hint arms below cover the non-empty
  -- branch. Asserting `jArr?` (not `jArr`) keeps the empty check from passing
  -- vacuously: `jArr` collapses a missing/renamed key or a wrongly-typed value
  -- (`null`/`{}`/`""`) to `[]`, whereas `some [] = jArr?` pins present-and-empty.
  let ndir ← freshDir
  let na ← mkIssue ndir "NA"
  let nb ← mkIssue ndir "NB"
  o := o ++
    [← expectData "acyclic fixture: dep add establishes one live edge"
      ["dep", "add", "tl-" ++ na, "tl-" ++ nb, "--dir", ndir, "--actor", "t"]
      (fun j => jStr j "status" == some "added"),
     ← expectData "dep cycles reports count 0 with no rows on an acyclic graph"
      ["dep", "cycles", "--dir", ndir]
      (fun j => jNat j "count" == some 0
        && (match jArr? j "cycles" with | some cs => cs.isEmpty | none => false)),
     ← (match ← run' ["dep", "cycles", "--dir", ndir] with
       | .ok out => pure (check "dep cycles `no cycles` human names no repair verb"
           (out.human == "no cycles") out.human)
       | .error e => pure { name := "dep cycles no-cycles human", passed := false,
                            msg := e.message })]
  let self ← mkIssue ndir "Self\nloop"
  let _ ← run' ["dep", "add", "tl-" ++ self, "tl-" ++ self, "--dir", ndir, "--actor", "t"]
  o := o ++ [← expectCycleRows ndir "blocks" [(self, sanitizeSingle "Self\nloop")]]
  -- a cycle: A blocked by B, B blocked by A
  let _ ← run' ["dep", "add", "tl-" ++ a, "tl-" ++ b, "--dir", dir, "--actor", "t"]
  let _ ← run' ["dep", "add", "tl-" ++ b, "tl-" ++ a, "--dir", dir, "--actor", "t"]
  o := o ++
    [← expectData "dep cycles reports the SCC witness" ["dep", "cycles", "--dir", dir]
      (fun j => jNat j "count" == some 1
        && (jArr j "cycles").all (fun c =>
             jStr c "kind" == some "blocks" && (jArr c "issues").length == 2)),
     ← expectData "doctor fails the graph check on a cycle" ["doctor", "--dir", dir]
      (fun j => jBool j "healthy" == some false
        && (jArr j "checks").any (fun c =>
             jStr c "name" == some "graph" && jStr c "status" == some "fail"
               && jNat c "cycles" == some 1 && (jStr c "message").any (·.contains "tl dep cycles"))),
     ← expectData "neither cycle member is ready" ["ready", "--dir", dir]
      (fun j => jNat j "count" == some 0)]
  o := o ++ [← expectCycleRows dir "blocks" [(a, "A"), (b, "B")]]
  -- the human repair hint is kind-aware. Blocks-only witnesses teach
  -- `dep remove` and must not mention the parent verbs
  o := o ++ [← (match ← run' ["dep", "cycles", "--dir", dir] with
    | .ok out => pure (check "dep cycles hint for a blocks cycle teaches dep remove only"
        ((out.human.splitOn "tl dep remove").length > 1
          && (out.human.splitOn "tl parent").length == 1) out.human)
    | .error e => pure { name := "dep cycles hint (blocks)", passed := false, msg := e.message })]
  -- an incidental parent edge between the two blocks-cycle members is not
  -- part of any reported cycle (removing it cannot break one): the report
  -- stays a single blocks row and the hint must not name the parent verbs
  let _ ← run' ["parent", "set", "tl-" ++ a, "tl-" ++ b, "--dir", dir, "--actor", "t"]
  o := o ++
    [← expectData "an incidental parent edge adds no cycle row"
      ["dep", "cycles", "--dir", dir]
      (fun j => jNat j "count" == some 1
        && (jArr j "cycles").all (fun c => jStr c "kind" == some "blocks")),
     ← (match ← run' ["dep", "cycles", "--dir", dir] with
       | .ok out => pure (check
           "dep cycles hint ignores an incidental parent edge in a blocks witness"
           ((out.human.splitOn "tl dep remove").length > 1
             && (out.human.splitOn "tl parent").length == 1) out.human)
       | .error e => pure { name := "dep cycles hint (incidental parent)",
                            passed := false, msg := e.message })]
  -- parent-kind witness: a 2-cycle in the parent graph (`parent set` refuses
  -- only the direct self-parent; longer cycles are reported, not rejected)
  let pdir ← freshDir
  let p1 ← mkIssue pdir "P1"
  let p2 ← mkIssue pdir "P2"
  let _ ← run' ["parent", "set", "tl-" ++ p1, "tl-" ++ p2, "--dir", pdir, "--actor", "t"]
  let _ ← run' ["parent", "set", "tl-" ++ p2, "tl-" ++ p1, "--dir", pdir, "--actor", "t"]
  o := o ++
    [← expectData "dep cycles reports a parent-kind witness" ["dep", "cycles", "--dir", pdir]
      (fun j => jNat j "count" == some 1
        && (jArr j "cycles").all (fun c =>
             jStr c "kind" == some "parent" && (jArr c "issues").length == 2)),
     ← (match ← run' ["dep", "cycles", "--dir", pdir] with
       | .ok out => pure (check "dep cycles hint for a parent cycle teaches parent remove/set only"
           ((out.human.splitOn "tl parent remove").length > 1
             && (out.human.splitOn "tl parent set").length > 1
             && (out.human.splitOn "tl dep remove").length == 1) out.human)
       | .error e => pure { name := "dep cycles hint (parent)", passed := false, msg := e.message })]
  o := o ++ [← expectCycleRows pdir "parent" [(p1, "P1"), (p2, "P2")]]
  -- a blocks cycle beside the parent cycle: the hint teaches both verbs
  let p3 ← mkIssue pdir "P3"
  let p4 ← mkIssue pdir "P4"
  let _ ← run' ["dep", "add", "tl-" ++ p3, "tl-" ++ p4, "--dir", pdir, "--actor", "t"]
  let _ ← run' ["dep", "add", "tl-" ++ p4, "tl-" ++ p3, "--dir", pdir, "--actor", "t"]
  o := o ++ [← (match ← run' ["dep", "cycles", "--dir", pdir] with
    | .ok out => pure (check "dep cycles hint for mixed kinds teaches both verbs"
        ((out.human.splitOn "tl dep remove").length > 1
          && (out.human.splitOn "tl parent remove").length > 1) out.human)
    | .error e => pure { name := "dep cycles hint (mixed)", passed := false, msg := e.message })]
  -- a mixed-kind readiness deadlock (the epic rollup-waits on its child over
  -- a parent edge; the child is blocked by the epic over a blocks edge):
  -- both kinds occur inside the witness, so the hint teaches both verbs
  let rdir ← freshDir
  let re ← mkIssue rdir "R epic"
  let rc ← mkIssue rdir "R child" ["--parent", "tl-" ++ re]
  let _ ← run' ["dep", "add", "tl-" ++ rc, "tl-" ++ re, "--dir", rdir, "--actor", "t"]
  o := o ++
    [← expectData "dep cycles reports the readiness deadlock witness"
      ["dep", "cycles", "--dir", rdir]
      (fun j => jNat j "count" == some 1
        && (jArr j "cycles").all (fun c => jStr c "kind" == some "readiness")),
     ← (match ← run' ["dep", "cycles", "--dir", rdir] with
       | .ok out => pure (check "dep cycles hint for a mixed readiness deadlock teaches both verbs"
           ((out.human.splitOn "tl dep remove").length > 1
             && (out.human.splitOn "tl parent remove").length > 1) out.human)
       | .error e => pure { name := "dep cycles hint (readiness)", passed := false, msg := e.message })]
  o := o ++ [← expectCycleRows rdir "readiness" [(re, "R epic"), (rc, "R child")]]
  -- a readiness witness is not always mixed-kind (`precCycles`: pure-blocks or
  -- mixed): blocks 2-cycles A↔B and B↔C with C closed leave one structural
  -- witness {A,B,C} but a pure-blocks precedence cycle {A,B} — a distinct node
  -- set that survives the readiness dedup filter. With zero parent edges in
  -- the state, the hint must not name the parent verbs
  let sdir ← freshDir
  let sa ← mkIssue sdir "SA"
  let sb ← mkIssue sdir "SB"
  let sc ← mkIssue sdir "SC"
  let _ ← run' ["dep", "add", "tl-" ++ sa, "tl-" ++ sb, "--dir", sdir, "--actor", "t"]
  let _ ← run' ["dep", "add", "tl-" ++ sb, "tl-" ++ sa, "--dir", sdir, "--actor", "t"]
  let _ ← run' ["dep", "add", "tl-" ++ sb, "tl-" ++ sc, "--dir", sdir, "--actor", "t"]
  let _ ← run' ["dep", "add", "tl-" ++ sc, "tl-" ++ sb, "--dir", sdir, "--actor", "t"]
  let _ ← run' ["close", "tl-" ++ sc, "--dir", sdir, "--as", "cancelled", "--actor", "t"]
  o := o ++
    [← expectData "a pure-blocks readiness witness survives the dedup filter"
      ["dep", "cycles", "--dir", sdir]
      (fun j => (jArr j "cycles").any (fun c => jStr c "kind" == some "readiness")
        && (jArr j "cycles").any (fun c => jStr c "kind" == some "blocks")
        && !(jArr j "cycles").any (fun c => jStr c "kind" == some "parent")),
     ← (match ← run' ["dep", "cycles", "--dir", sdir] with
       | .ok out => pure (check "dep cycles hint for a pure-blocks readiness witness teaches dep remove only"
           ((out.human.splitOn "tl dep remove").length > 1
             && (out.human.splitOn "tl parent").length == 1) out.human)
       | .error e => pure { name := "dep cycles hint (pure-blocks readiness)", passed := false, msg := e.message })]
  -- dep path (over the proved blocksPath extractor): a chain c blocks d blocks e
  -- (`dep add X Y` makes Y block X, so add d⊣c and e⊣d)
  let c ← mkIssue dir "C"
  let dd ← mkIssue dir "D"
  let e ← mkIssue dir "E"
  let _ ← run' ["dep", "add", "tl-" ++ dd, "tl-" ++ c, "--dir", dir, "--actor", "t"]
  let _ ← run' ["dep", "add", "tl-" ++ e, "tl-" ++ dd, "--dir", dir, "--actor", "t"]
  o := o ++
    [← expectData "dep path finds the transitive blocks chain"
      ["dep", "path", "tl-" ++ c, "tl-" ++ e, "--dir", dir]
      (fun j => jBool j "found" == some true
        && jStr j "from" == some ("tl-" ++ c) && jStr j "to" == some ("tl-" ++ e)
        && (jArr j "path").map (·.getStr?.toOption)
             == [some ("tl-" ++ c), some ("tl-" ++ dd), some ("tl-" ++ e)]),
     ← expectData "dep path reports no path in the reverse direction"
      ["dep", "path", "tl-" ++ e, "tl-" ++ c, "--dir", dir]
      (fun j => jBool j "found" == some false && (jArr j "path").isEmpty),
     ← expectData "dep path A A is empty when A is on no cycle"
      ["dep", "path", "tl-" ++ c, "tl-" ++ c, "--dir", dir]
      (fun j => jBool j "found" == some false),
     -- total on a cyclic graph: the a↔b blocks cycle built above still terminates
     ← expectData "dep path terminates and finds a path inside a blocks cycle"
      ["dep", "path", "tl-" ++ a, "tl-" ++ b, "--dir", dir]
      (fun j => jBool j "found" == some true && !(jArr j "path").isEmpty),
     -- wrong arity is a usage error (the new dep path dispatch branch)
     ← expectErr "dep path with one positional is usage"
      ["dep", "path", "tl-" ++ c, "--dir", dir] .usage]
  -- why renders the human blocker tree over the production liveBlockers accessor
  -- (the JSON tests don't read the rendered human; this covers that branch).
  -- why e: its blocker d, with d's blocker c nested under it (e⊣d⊣c).
  let whyOut ← run' ["why", "tl-" ++ e, "--dir", dir]
  o := o ++ [(match whyOut with
    | .ok out =>
      let h := (out.render.map (· Style.plain)).getD out.human
      -- styledLine renders the short id (tl- + first 4 chars); the tree nests c
      -- (d's blocker) under d (e's direct blocker) with the ascii last-connector
      check "why renders the nested blocker tree (production render path)"
        ((h.splitOn "\\-- ").length != 1
          && (h.splitOn ("tl-" ++ dd.take 4)).length != 1
          && (h.splitOn ("tl-" ++ c.take 4)).length != 1) h
    | .error er => { name := "why renders the nested blocker tree", passed := false, msg := er.message })]
  return o

/-- Reparenting (ADR-0003 §4): `parent set` is a courtesy replace (move under a
    new parent, dropping the old), `parent remove` detaches; multi-parent stays
    reported by `doctor`, never enforced, and a local `set` collapses it. -/
def cliReparentTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let e1 ← mkIssue dir "epic one"
  let e2 ← mkIssue dir "epic two"
  let t ← mkIssue dir "a task"
  -- move a root under an epic: canonical parent reflects it, status set, nothing replaced
  o := o ++ [← expectData "parent set moves a root under an epic"
    ["parent", "set", "tl-" ++ t, "tl-" ++ e1, "--dir", dir, "--actor", "t"]
    (fun j => jStr j "parent" == some ("tl-" ++ e1)
      && ((jGet j "reparent").bind (fun c => jStr c "status")) == some "set"
      && ((jGet j "reparent").map (fun c => (jArr c "replaced").isEmpty)) == some true)]
  -- reparent to a second epic replaces the first (replaced lists the old parent)
  o := o ++ [← expectData "parent set replaces the current parent"
    ["parent", "set", "tl-" ++ t, "tl-" ++ e2, "--dir", dir, "--actor", "t"]
    (fun j => jStr j "parent" == some ("tl-" ++ e2)
      && ((jGet j "reparent").bind (fun c => jStr c "status")) == some "set"
      && ((jGet j "reparent").map (fun c => (jArr c "replaced").any
            (fun x => x.getStr?.toOption == some ("tl-" ++ e1)))) == some true)]
  -- idempotent: already under e2 → noop, appends nothing
  o := o ++ [← expectData "parent set to the current parent is a noop"
    ["parent", "set", "tl-" ++ t, "tl-" ++ e2, "--dir", dir, "--actor", "t"]
    (fun j => ((jGet j "reparent").bind (fun c => jStr c "status")) == some "noop")]
  -- self-parent is a courtesy usage refusal
  o := o ++ [← expectErr "a task cannot be its own parent"
    ["parent", "set", "tl-" ++ t, "tl-" ++ t, "--dir", dir, "--actor", "t"] .usage]
  -- detach: parent remove drops the edge; the child becomes a root (no parent)
  o := o ++ [← expectData "parent remove detaches the child (now a root)"
    ["parent", "remove", "tl-" ++ t, "tl-" ++ e2, "--dir", dir, "--actor", "t"]
    (fun j => ((jGet j "reparent").bind (fun c => jStr c "status")) == some "removed"
      && (jGet j "parent").isNone)]
  o := o ++ [← expectData "a second parent remove is a disclosed noop"
    ["parent", "remove", "tl-" ++ t, "tl-" ++ e2, "--dir", dir, "--actor", "t"]
    (fun j => ((jGet j "reparent").bind (fun c => jStr c "status")) == some "noop")]
  -- multi-parent: a child born under two epics is reported by doctor (never
  -- rejected); a local `parent set` collapses it to a single parent
  let m ← freshDir
  let me1 ← mkIssue m "M epic one"
  let me2 ← mkIssue m "M epic two"
  let kid ← match ← run' ["create", "multi kid", "--dir", m, "--actor", "t",
                          "--parent", "tl-" ++ me1, "--parent", "tl-" ++ me2] with
    | .ok out => pure ((jStr out.data "id").getD "")
    | .error e => throw (IO.userError s!"create failed: {e.message}")
  o := o ++ [← expectData "doctor reports a born multi-parent" ["doctor", "--dir", m]
    (fun j => (jArr j "checks").any (fun c =>
      jStr c "name" == some "graph" && jNat c "multiParent" == some 1))]
  let _ ← run' ["parent", "set", kid, "tl-" ++ me1, "--dir", m, "--actor", "t"]
  o := o ++ [← expectData "parent set collapses the multi-parent" ["doctor", "--dir", m]
    (fun j => (jArr j "checks").any (fun c =>
      jStr c "name" == some "graph" && jNat c "multiParent" == some 0))]
  return o

def cliResolutionTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let a ← mkIssue dir "Target"
  -- prefix + alias/case normalization (o→0, i/l→1, case-fold)
  let prefix6 := (a.take 6).toString
  let aliased := String.ofList (prefix6.toList.map (fun c =>
    if c == '0' then 'O' else if c == '1' then 'l' else c.toUpper))
  o := o ++
    [← expectData "id prefix resolves" ["show", "tl-" ++ prefix6, "--dir", dir]
      (fun j => jStr j "id" == some ("tl-" ++ a)),
     ← expectData "aliased/uppercase id resolves" ["show", "tl-" ++ aliased, "--dir", dir]
      (fun j => jStr j "id" == some ("tl-" ++ a)),
     ← expectErr "unknown id is not-found" ["show", "tl-zzzzzzzzzzzzzzzz", "--dir", dir]
       .notFound,
     ← expectErr "a bare token is a slug, never an id" ["show", a, "--dir", dir] .notFound,
     ← expectErr "missing project is no-project" ["ready", "--dir", "/tmp/definitely-not-a-tl"]
       .noProject]
  -- ambiguity (pure resolver — crafted ids; CLI ids are random hashes)
  let st : Tl.Crdt.Stamp := ⟨1, 1, 1⟩
  let s := Tl.Kernel.fold
    [Tl.Kernel.Op.create "aaaaaaaaaaaaaaa0" st {},
     Tl.Kernel.Op.create "aaaaaaaaaaaaaaa1" { st with nonce := 2 } {}]
  o := o ++
    [check "shared prefix is ambiguous-id"
      (match resolveToken s "tl-aaaa" with
       | .error e => e.code == .ambiguousId
           && e.context.any (fun (k, v) => k == "candidates" && (v.getArr?.toOption.any (·.size == 2)))
       | .ok _ => false),
     check "the full id still resolves despite the shared prefix"
      (match resolveToken s "tl-aaaaaaaaaaaaaaa0" with
       | .ok i => i == "aaaaaaaaaaaaaaa0"
       | .error _ => false)]
  return o

def cliUsageTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  o := o ++
    [← expectErr "unknown command is usage, naming `tl help` once" ["frobnicate"] .usage
       (fun e => e.message ==
         "unknown command 'frobnicate' — run `tl help` for the command list"),
     ← expectErr "unknown flag is usage" ["ready", "--dir", dir, "--bogus"] .usage,
     ← expectErr "close without --as is usage" ["close", "tl-x", "--dir", dir] .usage,
     ← expectErr "close with a bad --as is usage"
       ["close", "tl-x", "--dir", dir, "--as", "wontfix"] .usage,
     ← expectErr "bad --limit is usage" ["ready", "--dir", dir, "--limit", "many"] .usage,
     ← expectErr "out-of-range -p is usage" ["create", "x", "--dir", dir, "-p", "9"] .usage,
     ← expectErr "missing flag value is usage" ["ready", "--dir"] .usage,
     -- the provenance flag is --actor (ADR-0013 actor/assignee split); the old --assignee
     -- spelling is dropped (reserved for the future assignee read filter) and now
     -- rejects as an unknown flag — a deliberate pre-1.0 breaking change.
     ← expectErr "the dropped --assignee provenance flag is now an unknown flag (usage)"
       ["create", "x", "--dir", dir, "--assignee", "carol"] .usage]
  -- --actor records provenance (the rename's positive half)
  o := o ++ [← expectData "the --actor flag records the provenance actor"
      ["create", "actored", "--dir", dir, "--actor", "grace"]
      (fun j => (jGet j "provenance").bind (fun p => jStr p "createdBy") == some "grace")]
  return o

/-- Spawned-binary rows: stdout envelope bytes, exit codes, env discovery. -/
def cliBinaryTests : IO (List Outcome) := do
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  unless ← exe.pathExists do
    return [{ name := "binary present", passed := false,
              msg := "run `lake build` first: .lake/build/bin/tl missing" }]
  let mut o : List Outcome := []
  let spawn (args : List String) (env : List (String × Option String) := [])
      (cwd : Option System.FilePath := none) : IO IO.Process.Output :=
    IO.Process.output { cmd := exe.toString, args := args.toArray,
                        env := env.toArray, cwd }
  -- exact envelope bytes + exit code on stdout. The `build` object is spliced
  -- from this binary's own stamp rather than written out literally: its digest
  -- changes whenever `lake-manifest.json` does, and pinning it here would turn
  -- an ordinary dependency bump into a byte-comparison failure in a row that
  -- is about envelope shape and key order, not about the pins themselves
  -- (`Tests/ReleaseTests.lean` owns the drift guard on those).
  let out ← spawn ["version", "--json"]
  let expectedVersion :=
    "{\"schemaVersion\":3,\"ok\":true,\"data\":{\"build\":"
      ++ (Tl.Cli.buildProvenanceJson Tl.Build.current).compress
      ++ ",\"logFormat\":3,\"version\":\"0.2.0\"}}\n"
  o := o ++
    [check "version --json envelope bytes" (out.stdout == expectedVersion)
      s!"got {out.stdout}want {expectedVersion}",
     check "version exits 0" (out.exitCode == 0)]
  -- The human rendering is two lines: the product line, then the build line —
  -- so a human sees the same provenance the --json consumer branches on.
  let outHuman ← spawn ["version"]
  o := o ++
    [check "version human output carries the product and build lines"
      (outHuman.stdout ==
        s!"tl {Tl.Cli.productVersion} (log format v{Tl.Format.supportedVersion})\n"
          ++ Tl.Cli.buildProvenanceHuman Tl.Build.current ++ "\n")
      outHuman.stdout,
     check "version (human) exits 0" (outHuman.exitCode == 0)]
  -- A positional is a usage error, not a silently-ignored argument.
  let versionExtra ← spawn ["version", "extra", "--json"]
  o := o ++
    [check "version rejects a positional argument"
      (versionExtra.stdout.startsWith "{\"schemaVersion\":3,\"ok\":false,\"error\":{\"code\":\"usage\"")
      versionExtra.stdout,
     check "version with a positional exits 2" (versionExtra.exitCode == 2)]
  -- `tl licenses` stdout is byte-equal to the repo THIRD-PARTY-LICENSES file
  -- (the human string omits the final newline; println restores it)
  let lic ← spawn ["licenses"]
  o := o ++
    [check "licenses stdout is byte-equal to THIRD-PARTY-LICENSES"
      (lic.stdout == (← IO.FS.readFile "THIRD-PARTY-LICENSES"))
      s!"stdout {lic.stdout.length} bytes vs file",
     check "licenses exits 0" (lic.exitCode == 0)]
  -- usage error honors --json anywhere in argv: envelope on stdout, exit 2
  let bad ← spawn ["frobnicate", "--json"]
  o := o ++
    [check "usage error emits the error envelope on stdout"
      (bad.stdout.startsWith "{\"schemaVersion\":3,\"ok\":false,\"error\":{\"code\":\"usage\"")
      bad.stdout,
     check "usage exits 2" (bad.exitCode == 2)]
  -- ADR-0005/0014: a bounds-refusal --json context sanitizes the untrusted
  -- record id. This is the first nested context object carrying import-file
  -- content, so `sanitizeJson` must recurse into objects (not pass them
  -- through); exercised only across the process boundary (the sanitizer runs in
  -- `Main.run`, not `runVerb`). A right-to-left override (U+202E, ≥ 0x20 so the
  -- JSON printer emits it raw) must be stripped from the context record id.
  let bidi : Char := Char.ofNat 0x202E
  let impRoot ← IO.FS.createTempDir
  let impRec := (Json.mkObj [("id", Json.str ("X" ++ String.singleton bidi ++ "Y")),
    ("title", Json.str (String.ofList (List.replicate 1100 'x')))]).compress
  IO.FS.writeFile (impRoot / "in.jsonl") (impRec ++ "\n")
  let imp ← spawn ["import", (impRoot / "in.jsonl").toString,
    "--dir", (impRoot / ".tl").toString, "--json"]
  o := o ++ [check "import bounds-refusal --json strips control bytes from the record id in context (ADR-0014)"
    (imp.exitCode == 6 && (imp.stdout.splitOn (String.singleton bidi)).length == 1)
    s!"raw bidi override leaked into the envelope, or wrong exit: exit {imp.exitCode}, stdout {imp.stdout}"]
  -- no-project exit 3
  let root ← IO.FS.createTempDir
  let np ← spawn ["ready", "--json"] [] (some root)
  o := o ++ [check "no-project exits 3" (np.exitCode == 3) np.stdout]
  -- TL_DIR (the env path unit tests cannot reach)
  let target := (root / "state").toString
  let _ ← spawn ["init", "--dir", target]
  let viaEnv ← spawn ["list", "--json"] [("TL_DIR", some target)] (some root)
  o := o ++ [check "TL_DIR binds the state dir" (viaEnv.exitCode == 0) viaEnv.stdout]
  -- GIT_CEILING_DIRECTORIES stops the walk
  IO.FS.createDirAll (root / "proj" / "sub")
  let _ ← spawn ["init", "--dir", (root / "proj" / ".tl").toString]
  let found ← spawn ["list", "--json"] [("TL_DIR", none)] (some (root / "proj" / "sub"))
  -- ceilings compare textually (as in git): pass the resolved path, since the
  -- child's cwd canonicalizes /var → /private/var on macOS
  let realProj ← IO.FS.realPath (root / "proj")
  let ceiled ← spawn ["list", "--json"]
    [("TL_DIR", none), ("GIT_CEILING_DIRECTORIES", some realProj.toString)]
    (some (root / "proj" / "sub"))
  o := o ++
    [check "discovery from a subdir finds the project" (found.exitCode == 0) found.stdout,
     check "a ceiling directory stops discovery" (ceiled.exitCode == 3) ceiled.stdout]
  -- the ADR-0013 actor read runs in the --dir target repo (`git -C`), not the
  -- process cwd: from repoA, a create targeting repoB records repoB's user.email.
  -- TL_ACTOR is unset so the chain falls through to the git-config read.
  let gitIn (dir : System.FilePath) (args : List String) : IO Unit := do
    let _ ← IO.Process.output { cmd := "git", args := (["-C", dir.toString] ++ args).toArray }
    pure ()
  let repoA ← IO.FS.createTempDir
  let repoB ← IO.FS.createTempDir
  gitIn repoA ["init", "-q"]; gitIn repoA ["config", "user.email", "cwd@example.test"]
  gitIn repoB ["init", "-q"]; gitIn repoB ["config", "user.email", "target@example.test"]
  let bTl := (repoB / ".tl").toString
  let _ ← spawn ["init", "--dir", bTl] [("TL_ACTOR", none)] (some repoA)
  let _ ← spawn ["create", "task", "--dir", bTl] [("TL_ACTOR", none)] (some repoA)
  let emptyEnv ← spawn ["create", "empty-env-probe", "--dir", bTl, "--json"]
    [("TL_ACTOR", some "")] (some repoA)
  let emptyFlag ← spawn ["create", "empty-flag-probe", "--actor", "", "--dir", bTl, "--json"]
    [("TL_ACTOR", some "valid")] (some repoA)
  let rejected (answer : IO.Process.Output) (source : String) :=
    let error := (Json.parse answer.stdout).toOption.bind (jGet · "error")
    answer.exitCode == 2 && error.any (fun e => jStr e "code" == some "usage" &&
      (jStr e "message").any (·.contains (source ++ " is empty")))
  o := o ++ [check "empty TL_ACTOR refuses create even with a Git identity" (rejected emptyEnv "TL_ACTOR"),
    check "empty --actor refuses create even with an environment identity" (rejected emptyFlag "--actor")]
  let logged ← spawn ["log", "--dir", bTl, "--json"] [("TL_ACTOR", none)] (some repoA)
  o := o ++ [
    check "actor reads the --dir target repo's user.email (git -C), not the cwd repo's"
      ((logged.stdout.splitOn "target@example.test").length > 1
        && (logged.stdout.splitOn "cwd@example.test").length == 1)
      logged.stdout]
  -- `note add <id> -` reads the entry text from stdin (finding 5). Drive real
  -- stdin through a shell redirect (`< file` closes at EOF reliably); the read
  -- is `liftSys`-wrapped, so an IO failure stays inside the JSON envelope. The
  -- empty-stdin case (`< /dev/null`) exercises the wrapped read returning "" →
  -- the usage error a missing body raises (the deterministic failure a user
  -- hits; a genuine read error is structurally the same liftSys path as create).
  let sroot ← IO.FS.createTempDir
  let sdir := (sroot / ".tl").toString
  let _ ← spawn ["init", "--dir", sdir]
  let createOut ← spawn ["create", "Note host", "--dir", sdir, "--actor", "t", "--json"]
  let hostId := match (Json.parse createOut.stdout).toOption.bind (fun j =>
      (j.getObjVal? "data").toOption.bind (fun d => jStr d "id")) with
    | some i => i | none => ""
  -- body WITH a trailing newline: the read must trim exactly it (finding 3),
  -- so the stored text has no trailing "\n"
  let bodyFile := sroot / "body.txt"
  IO.FS.writeFile bodyFile "progress from stdin\n"
  let shq (s : String) : String := "'" ++ s ++ "'"
  let noteAt (redirect : String) : IO IO.Process.Output := IO.Process.output { cmd := "sh", args := #["-c",
    s!"{shq exe.toString} note add {shq hostId} - --dir {shq sdir} --actor t --json < {redirect}"] }
  let addOk ← noteAt (shq bodyFile.toString)
  let addEmpty ← noteAt "/dev/null"
  -- a genuine stdin READ failure (reading a directory → EISDIR): the
  -- `liftSys`-wrapped read turns it into an `internal` error INSIDE the JSON
  -- envelope. Without the wrap (the pre-fix bare `readToEnd`) the IO error
  -- escapes the Tl.Error/envelope discipline — this row is what distinguishes
  -- the fix.
  let adir := sroot / "adir"
  IO.FS.createDirAll adir
  let addFail ← noteAt (shq adir.toString)
  let listOut ← spawn ["note", "list", hostId, "--dir", sdir, "--json"]
  o := o ++ [
    check "note add - reads the body from stdin and trims the trailing newline (success)"
      (addOk.exitCode == 0
        && (match (Json.parse addOk.stdout).toOption.bind (fun j =>
              (j.getObjVal? "data").toOption.bind (fun d =>
                (d.getObjVal? "note").toOption.bind (fun n => jStr n "text"))) with
            | some t => t == "progress from stdin" | none => false))
      addOk.stdout,
    check "note add - with empty stdin is a usage error inside the envelope (exit 2)"
      (addEmpty.exitCode == 2
        && addEmpty.stdout.startsWith "{\"schemaVersion\":3,\"ok\":false,\"error\":{\"code\":\"usage\"")
      addEmpty.stdout,
    check "note add - a stdin read failure stays inside the JSON envelope (liftSys, internal, exit 1)"
      (addFail.exitCode == 1
        && addFail.stdout.startsWith "{\"schemaVersion\":3,\"ok\":false,\"error\":{\"code\":\"internal\"")
      addFail.stdout,
    check "note add - stdin body is materialized (note list shows it)"
      ((listOut.stdout.splitOn "progress from stdin").length > 1) listOut.stdout]
  return o

private def partialCloneRows (tmp a aBare contact : System.FilePath) (anchorId : String)
    (offlineEnv : List (String × Option String))
    (spawn : List String → List (String × Option String) → Option System.FilePath → IO IO.Process.Output)
    (git : System.FilePath → List String → IO Unit)
    (gitOut : System.FilePath → List String → IO IO.Process.Output) : IO (List Outcome) := do
  let mut o := []
  -- A future producer's entry must survive a merge even in a blobless clone.
  git a ["read-tree", "refs/tl/log"]
  IO.FS.writeFile (a / "future") "opaque"
  git a ["add", "future"]
  let tree ← gitOut a ["write-tree"]
  let commit ← gitOut a ["-c", "user.name=test", "-c", "user.email=test@example.org",
    "commit-tree", tree.stdout.trimAscii.toString, "-p", "refs/tl/log", "-m", "future entry"]
  git a ["push", "origin", commit.stdout.trimAscii.toString ++ ":refs/tl/log"]
  git aBare ["config", "uploadpack.allowFilter", "true"]
  for prefetch in [false, true] do
    let client := tmp / s!"partial-{prefetch}"
    git tmp ["init", "-q", client.toString]
    let initialized ← spawn ["init"] [] (some client)
    let pending ← spawn ["create", "force a merge", "--json"] [] (some client)
    git client ["remote", "add", "origin", "file://" ++ aBare.toString]
    git client ["config", "remote.origin.promisor", "true"]
    git client ["config", "remote.origin.partialclonefilter", "blob:none"]
    if prefetch then
      git client ["fetch", "--filter=blob:none", "origin", "refs/tl/log:refs/tl/log"]
      let offline ← spawn ["sync", "--local", "--json"] offlineEnv (some client)
      o := o ++ [check "local sync refuses to hydrate missing promised blobs"
        (offline.exitCode == 1 && offline.stdout.contains "\"code\":\"internal\"" &&
          !(← contact.pathExists)) offline.stdout]
    let online ← spawn ["sync", "--json"] [] (some client)
    let shown ← spawn ["show", anchorId, "--json"] [] (some client)
    let carried ← gitOut client ["show", "refs/tl/log:future"]
    o := o ++ [check s!"full sync hydrates promised blobs (existing local ref: {prefetch})"
      (initialized.exitCode == 0 && pending.exitCode == 0 && online.exitCode == 0 &&
        shown.exitCode == 0 && carried.exitCode == 0 && carried.stdout == "opaque" &&
        shown.stdout.contains "publication recovery anchor") s!"{online.stdout}\n{shown.stdout}"]
  return o

/-- The ADR-0012 environment scrub, end to end against the compiled binary:
    for each routing / config-injection class an inherited hostile variable
    must neither redirect any git subprocess off the filesystem-discovered
    repository nor break tl (a bogus value is simply ignored). The victim
    repositories double as canaries — after every row they must still have
    no `refs/tl/log`. `syncEnvScrubTests` holds the control row proving git
    *does* honor this routing when unscrubbed. Also covers the onboarding
    shapes: a non-git state under a routing env stays repo-less, `git init`
    around existing state then syncs, un-stealthing lands in the discovered
    repo, and a ceiling stops init placement. -/
private def gitEnvMatrixRows (exe : System.FilePath) : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- every spawn unsets TL_DIR (cwd discovery is under test) and pins a
  -- neutral actor so no git identity leaks into the throwaway logs
  let spawn (args : List String) (env : List (String × Option String) := [])
      (cwd : Option System.FilePath := none) : IO IO.Process.Output :=
    IO.Process.output { cmd := exe.toString, args := args.toArray,
                        env := ([("TL_DIR", none), ("TL_ACTOR", some "tester")] ++ env).toArray,
                        cwd }
  let gitOut (dir : System.FilePath) (args : List String) : IO IO.Process.Output :=
    IO.Process.output { cmd := "git", args := (["-C", dir.toString] ++ args).toArray }
  -- fixture git calls THROW on failure: silently discarding them let a
  -- developer's global config (a `commit.gpgsign` with no usable key, a
  -- `core.hooksPath`) fail the seed commit, which cascaded into a worktree
  -- that was never created and a crash reading its replica — far from the
  -- cause. The caller turns a throw into one clear failing row.
  let git (dir : System.FilePath) (args : List String) : IO Unit := do
    let out ← gitOut dir args
    unless out.exitCode == 0 do
      throw (IO.userError
        s!"fixture `git {String.intercalate " " args}` in {dir} exited {out.exitCode}: {out.stderr.trimAscii}")
  let hasTlRef (dir : System.FilePath) : IO Bool := do
    pure ((← gitOut dir ["rev-parse", "--verify", "--quiet", "refs/tl/log"]).exitCode == 0)
  let tmp ← IO.FS.createTempDir
  -- the working repo A (one seed commit so worktrees can attach) and victim B
  let a := tmp / "a"
  let b := tmp / "b"
  IO.FS.createDirAll a
  IO.FS.createDirAll b
  git tmp ["init", "-q", a.toString]
  git tmp ["init", "-q", b.toString]
  IO.FS.writeFile (a / "f.txt") "seed\n"
  git a ["add", "f.txt"]
  -- the fixture commit is hermetic: signing off and hooks skipped, so the
  -- suite does not depend on the developer's global git configuration
  git a ["-c", "commit.gpgsign=false", "-c", "user.email=ci@example.test",
         "-c", "user.name=ci", "commit", "-q", "--no-verify", "-m", "seed"]
  let _ ← spawn ["init"] [] (some a)
  let _ ← spawn ["create", "probe task"] [] (some a)
  -- Recover a fresh linked worktree without a remote or a prior task ID.
  -- Use a separate repository so publishing and initializing a sibling cannot
  -- change the routing matrix's initial ref or repo-wide auto-sync config.
  let onboarding := tmp / "onboarding"
  git tmp ["init", "-q", onboarding.toString]
  git onboarding ["-c", "commit.gpgsign=false", "-c", "user.email=ci@example.test",
    "-c", "user.name=ci", "commit", "--allow-empty", "-q", "--no-verify", "-m", "seed"]
  let sourceInit ← spawn ["init", "--json"] [] (some onboarding)
  let sourceCreate ← spawn ["create", "onboarding probe", "--json"] [] (some onboarding)
  let published ← spawn ["sync", "--local", "--json"] [] (some onboarding)
  let original ← spawn ["ready", "--json"] [] (some onboarding)
  let remotes ← gitOut onboarding ["remote"]
  let freshWorktree := tmp / "onboarding-sibling"
  git onboarding ["worktree", "add", freshWorktree.toString]
  let missingProject ← spawn ["ready", "--json"] [] (some freshWorktree)
  let missingJson := (Json.parse missingProject.stdout).toOption.getD Json.null
  let hint := (jSub missingJson "error" "message").getD ""
  let absentAfterReady := !(← (freshWorktree / ".tl").pathExists)
  let initialized ← spawn ["init", "--json"] [] (some freshWorktree)
  let recovered ← spawn ["ready", "--json"] [] (some freshWorktree)
  let ids (out : IO.Process.Output) : List String :=
    let json := (Json.parse out.stdout).toOption.getD Json.null
    let data := (jGet json "data").getD Json.null
    if jBool json "ok" == some true && jNat data "count" == some 1 then
      (jArr data "items").filterMap (fun j => jStr j "id")
    else []
  o := o ++ [
    check "fresh linked worktree returns no-project and teaches local recovery"
      (missingProject.exitCode == 3 && jSub missingJson "error" "code" == some "no-project" &&
        hint.contains "run `tl init` at the project root and retry" &&
        hint.contains "without a remote" && absentAfterReady) missingProject.stdout,
    check "initialization recovers original ready task IDs without a remote"
      (sourceInit.exitCode == 0 && sourceCreate.exitCode == 0 &&
        remotes.exitCode == 0 && remotes.stdout.trimAscii.isEmpty &&
        published.exitCode == 0 && original.exitCode == 0 && initialized.exitCode == 0 &&
        recovered.exitCode == 0 && (ids original).length == 1 && ids recovered == ids original)
      s!"{published.stdout}\n{original.stdout}\n{initialized.stdout}\n{recovered.stdout}"]
  let bGitDir := (b / ".git").toString
  -- (1) repository routing: GIT_DIR must not publish A's data into B
  let s1 ← spawn ["sync", "--json"] [("GIT_DIR", some bGitDir)] (some a)
  o := o ++
    [check "sync under GIT_DIR succeeds against the discovered repo" (s1.exitCode == 0) s1.stdout,
     check "sync under GIT_DIR wrote refs/tl/log in A" (← hasTlRef a),
     check "sync under GIT_DIR left victim B untouched" (!(← hasTlRef b))]
  -- (2) hook-style inherited environment (git exports GIT_DIR/GIT_WORK_TREE/
  --     GIT_INDEX_FILE into hooks): same invariant
  let s2 ← spawn ["sync", "--json"]
    [("GIT_DIR", some bGitDir), ("GIT_WORK_TREE", some b.toString),
     ("GIT_INDEX_FILE", some (b / ".git" / "index").toString)] (some a)
  o := o ++
    [check "sync under a hook-style env succeeds" (s2.exitCode == 0) s2.stdout,
     check "hook-style env left victim B untouched" (!(← hasTlRef b))]
  -- (3) a bogus routing value is scrubbed, not tripped over — unscrubbed,
  --     rev-parse fails, tl classifies A as no-repo, and the local leg does
  --     not run (`list` would merely degrade, so `sync`'s leg report is the
  --     discriminating observation)
  let s3 ← spawn ["sync", "--json"] [("GIT_DIR", some "/nonexistent/nowhere")] (some a)
  o := o ++ [check "a bogus GIT_DIR is ignored (the local leg still runs)"
    (s3.exitCode == 0 && (s3.stdout.splitOn "\"ran\":true").length > 1) s3.stdout]
  -- (4) object-store routing: new objects written under a hostile
  --     GIT_OBJECT_DIRECTORY must land in A (readable there with a clean env)
  let _ ← spawn ["create", "second probe"] [] (some a)
  let s4 ← spawn ["sync", "--json"]
    [("GIT_OBJECT_DIRECTORY", some (b / ".git" / "objects").toString)] (some a)
  let readBack ← gitOut a ["ls-tree", "refs/tl/log"]
  o := o ++
    [check "sync under GIT_OBJECT_DIRECTORY succeeds" (s4.exitCode == 0) s4.stdout,
     check "ref objects are readable in A with a clean env"
       (readBack.exitCode == 0 && readBack.stdout != "") readBack.stderr]
  -- remote-leg rows: origin = bare A-remote; bare B-remote is the decoy
  let aBare := tmp / "a-remote.git"
  let bBare := tmp / "b-remote.git"
  git tmp ["init", "--bare", "-q", aBare.toString]
  git tmp ["init", "--bare", "-q", bBare.toString]
  git a ["remote", "add", "origin", aBare.toString]
  git a ["config", "protocol.file.allow", "always"]
  -- (5) namespace routing: GIT_NAMESPACE takes effect in the *receive* end
  --     of a push (local plumbing ignores it), so the canary is the bare
  --     remote — the ref must arrive as the real refs/tl/log, not under
  --     refs/namespaces/hostile/
  let s5 ← spawn ["sync", "--json"] [("GIT_NAMESPACE", some "hostile")] (some a)
  let shadow ← gitOut aBare ["rev-parse", "--verify", "--quiet", "refs/namespaces/hostile/refs/tl/log"]
  o := o ++
    [check "sync under GIT_NAMESPACE succeeds" (s5.exitCode == 0) s5.stdout,
     check "no namespaced shadow ref reached the remote" (shadow.exitCode != 0) shadow.stdout,
     check "the real refs/tl/log reached the remote" (← hasTlRef aBare)]
  -- (6) env config injection: rewriting remote.origin.url must not take
  --     (origin's ref deleted first, so its reappearance is the canary)
  git aBare ["update-ref", "-d", "refs/tl/log"]
  let s6 ← spawn ["sync", "--json"]
    [("GIT_CONFIG_COUNT", some "1"),
     ("GIT_CONFIG_KEY_0", some "remote.origin.url"),
     ("GIT_CONFIG_VALUE_0", some bBare.toString)] (some a)
  o := o ++
    [check "sync under GIT_CONFIG_COUNT injection succeeds" (s6.exitCode == 0) s6.stdout,
     check "the push landed on the real origin" (← hasTlRef aBare),
     check "the injected decoy remote got nothing" (!(← hasTlRef bBare))]
  -- (7) config-file redirection: a GIT_CONFIG_GLOBAL with url.insteadOf
  --     rewriting origin toward the decoy must not take
  git aBare ["update-ref", "-d", "refs/tl/log"]
  let crafted := tmp / "crafted-global.gitconfig"
  IO.FS.writeFile crafted
    ("[url \"" ++ bBare.toString ++ "\"]\n\tinsteadOf = " ++ aBare.toString ++ "\n")
  let s7 ← spawn ["sync", "--json"] [("GIT_CONFIG_GLOBAL", some crafted.toString)] (some a)
  o := o ++
    [check "sync under a crafted GIT_CONFIG_GLOBAL succeeds" (s7.exitCode == 0) s7.stdout,
     check "the insteadOf rewrite did not take (origin repopulated)" (← hasTlRef aBare),
     check "the insteadOf decoy got nothing" (!(← hasTlRef bBare))]
  -- (7b) the same insteadOf redirect by its other spelling: XDG_CONFIG_HOME
  --      relocates the *global config file itself* (<XDG>/git/config), so
  --      scrubbing GIT_CONFIG_GLOBAL without it closes nothing — unscrubbed,
  --      `tl sync` reports ok/pushed/origin while the ref lands in the decoy
  git aBare ["update-ref", "-d", "refs/tl/log"]
  let xdg := tmp / "xdg"
  IO.FS.createDirAll (xdg / "git")
  IO.FS.writeFile (xdg / "git" / "config")
    ("[url \"" ++ bBare.toString ++ "\"]\n\tinsteadOf = " ++ aBare.toString ++ "\n")
  let s7b ← spawn ["sync", "--json"] [("XDG_CONFIG_HOME", some xdg.toString)] (some a)
  o := o ++
    [check "sync under a crafted XDG_CONFIG_HOME succeeds" (s7b.exitCode == 0) s7b.stdout,
     check "the XDG insteadOf rewrite did not take (origin repopulated)" (← hasTlRef aBare),
     check "the XDG insteadOf decoy got nothing" (!(← hasTlRef bBare))]
  -- (8) the git -c internal channel: a garbage GIT_CONFIG_PARAMETERS would
  --     fail every git call if it reached one
  let s8 ← spawn ["sync", "--json"] [("GIT_CONFIG_PARAMETERS", some "complete garbage")] (some a)
  o := o ++ [check "garbage GIT_CONFIG_PARAMETERS is ignored" (s8.exitCode == 0) s8.stdout]
  -- (9) the legacy GIT_CONFIG file redirect targets exactly the `git config`
  --     builtin — the shape of every tl config read (tl.remote here would
  --     become a phantom remote and the push would stop reaching origin)
  git aBare ["update-ref", "-d", "refs/tl/log"]
  let craftedTl := tmp / "crafted-tl.gitconfig"
  IO.FS.writeFile craftedTl "[tl]\n\tremote = phantom\n"
  let s9 ← spawn ["sync", "--json"] [("GIT_CONFIG", some craftedTl.toString)] (some a)
  o := o ++
    [check "sync under a crafted GIT_CONFIG succeeds" (s9.exitCode == 0) s9.stdout,
     check "the phantom tl.remote did not take (origin repopulated)" (← hasTlRef aBare)]
  -- (10) linked worktree with a bogus GIT_COMMON_DIR: the shared-ref transport
  --      must keep working off the real common dir
  let w := tmp / "w"
  -- No `-q`: `worktree add` does not accept it at the ADR-0006 runtime floor,
  -- where git answers `unknown switch 'q'` and takes the fixture — and every
  -- row built on it — down with it. `gitOut` captures stdout and stderr and the
  -- caller reads them only on failure, so the flag bought nothing here anyway.
  git a ["worktree", "add", w.toString]
  let _ ← spawn ["init"] [] (some w)
  let _ ← spawn ["create", "worktree probe"] [] (some w)
  let s10 ← spawn ["sync", "--json"] [("GIT_COMMON_DIR", some "/nonexistent/common")] (some w)
  let wReplica := (← IO.FS.readFile (w / ".tl" / "local" / "replica")).trimAscii.toString
  let shared ← gitOut a ["ls-tree", "refs/tl/log"]
  o := o ++
    [check "worktree sync under a bogus GIT_COMMON_DIR succeeds" (s10.exitCode == 0) s10.stdout,
     check "the worktree's segment reached the shared ref"
       ((shared.stdout.splitOn (wReplica ++ ".jsonl")).length > 1) shared.stdout]
  -- (11) onboarding: non-git state under GIT_DIR stays repo-less (no
  --      adoption of the env-routed repo as a sharing target) …
  let plain := tmp / "plain"
  IO.FS.createDirAll plain
  let _ ← spawn ["init"] [] (some plain)
  let _ ← spawn ["create", "plain probe"] [] (some plain)
  let s11 ← spawn ["sync", "--json"] [("GIT_DIR", some bGitDir)] (some plain)
  o := o ++
    [check "non-git state under GIT_DIR syncs as repo-less (remote null)"
       (s11.exitCode == 0 && (s11.stdout.splitOn "\"remote\":null").length > 1) s11.stdout,
     check "non-git state under GIT_DIR left victim B untouched" (!(← hasTlRef b))]
  let localOnly ← spawn ["sync", "--local", "--json"] [] (some plain)
  let noTracker ← spawn ["sync", "--local", "--json"] [] (some b)
  o := o ++
    [check "local sync outside Git reports that neither leg ran"
       (localOnly.exitCode == 0 && localOnly.stdout.contains "\"local\":{\"ran\":false}" &&
         localOnly.stdout.contains "\"remote\":null") localOnly.stdout,
     check "local sync without a tracker returns no-project"
       (noTracker.exitCode == 3 && noTracker.stdout.contains "\"code\":\"no-project\"") noTracker.stdout]
  -- … and `git init` around the same state later just starts sharing
  -- (ADR-0001 §4: no migration)
  git tmp ["init", "-q", plain.toString]
  let plainBare := tmp / "plain-remote.git"
  git tmp ["init", "--bare", "-q", plainBare.toString]
  git plain ["remote", "add", "origin", plainBare.toString]
  git plain ["config", "protocol.file.allow", "always"]
  let s11b ← spawn ["sync", "--json"] [] (some plain)
  o := o ++
    [check "git init around existing state then sync pushes" (s11b.exitCode == 0) s11b.stdout,
     check "the late-added remote received the log" (← hasTlRef plainBare)]
  -- (12) un-stealthing under a routing env: the refspec-free snapshot must
  --      land in the filesystem-discovered repo (ADR-0001 §7)
  let st := tmp / "st"
  IO.FS.createDirAll st
  git tmp ["init", "-q", st.toString]
  let _ ← spawn ["init", "--stealth"] [] (some st)
  let _ ← spawn ["create", "stealth probe"] [] (some st)
  let s12 ← spawn ["sync", "--json"] [("GIT_DIR", some bGitDir)] (some st)
  o := o ++ [check "stealth sync fails closed (stealth-mode) even under GIT_DIR"
    (s12.exitCode == 12) s12.stdout]
  let stealthLocal ← spawn ["sync", "--local", "--json"] [] (some st)
  o := o ++ [check "local sync in stealth refuses to publish"
    (stealthLocal.exitCode == 12 && stealthLocal.stdout.contains "\"code\":\"stealth-mode\"" &&
      !(← hasTlRef st)) stealthLocal.stdout]
  IO.FS.removeFile (st / ".tl" / "local" / "stealth")
  let s12b ← spawn ["sync", "--json"] [("GIT_DIR", some bGitDir)] (some st)
  o := o ++
    [check "un-stealthed sync under GIT_DIR succeeds" (s12b.exitCode == 0) s12b.stdout,
     check "the un-stealth snapshot landed in the discovered repo" (← hasTlRef st),
     check "the un-stealth snapshot did not leak into victim B" (!(← hasTlRef b))]
  -- (13) a ceiling stops init placement: state lands at the cwd, not the
  --      repo toplevel above the ceiling
  let proj := tmp / "proj"
  IO.FS.createDirAll (proj / "sub")
  git tmp ["init", "-q", proj.toString]
  let realProj ← IO.FS.realPath proj
  let s13 ← spawn ["init", "--json"]
    [("GIT_CEILING_DIRECTORIES", some realProj.toString)] (some (proj / "sub"))
  o := o ++
    [check "a ceiling stops init placement (exit 0)" (s13.exitCode == 0) s13.stdout,
     check "init placed state at the cwd below the ceiling"
       ((← (proj / "sub" / ".tl").isDir) && !(← (proj / ".tl").pathExists)),
     check "init disclosed the ceiling stop"
       ((s13.stdout.splitOn "GIT_CEILING_DIRECTORIES").length > 1) s13.stdout]
  -- (13b) ceilings bound the ascent only (git semantics): the starting
  --       directory is always examined — a cwd that is itself listed still
  --       binds its own .tl (discovery) and still finds its own .git (init)
  let ownProj := tmp / "own"
  IO.FS.createDirAll ownProj
  git tmp ["init", "-q", ownProj.toString]
  let realOwn ← IO.FS.realPath ownProj
  let s13b ← spawn ["init", "--json"]
    [("GIT_CEILING_DIRECTORIES", some realOwn.toString)] (some ownProj)
  o := o ++
    [check "a ceiling at the cwd itself does not hide the cwd's repo"
       (s13b.exitCode == 0 && (← (ownProj / ".tl").isDir)
         && (s13b.stdout.splitOn "GIT_CEILING_DIRECTORIES").length == 1) s13b.stdout]
  let s13c ← spawn ["list", "--json"]
    [("GIT_CEILING_DIRECTORIES", some realOwn.toString)] (some ownProj)
  o := o ++
    [check "a ceiling at the cwd itself does not hide the cwd's .tl"
       (s13c.exitCode == 0) s13c.stdout]
  -- (14) doctor discloses the inherited routing env without failing health
  let s14 ← spawn ["doctor", "--json"] [("GIT_DIR", some bGitDir)] (some a)
  o := o ++ [check "doctor under GIT_DIR: healthy, gitRouting warns, names the var"
    (s14.exitCode == 0 && (s14.stdout.splitOn "\"healthy\":true").length > 1
      && (s14.stdout.splitOn "\"gitRouting\"").length > 1
      && (s14.stdout.splitOn "GIT_DIR").length > 1) s14.stdout]
  -- (14b) an inherited *config-relocation* var (GIT_CONFIG_COUNT) is scrubbed
  --       but must NOT surface in routingVars: production filters to
  --       repoRoutingVars, and a benign inherited config var is not a
  --       split-repository condition
  let s14c ← spawn ["doctor", "--json"] [("GIT_CONFIG_COUNT", some "0")] (some a)
  o := o ++ [check "doctor: an inherited config var is not surfaced in routingVars"
    (s14c.exitCode == 0 && (s14c.stdout.splitOn "\"routingVars\":[]").length > 1
      && (s14c.stdout.splitOn "GIT_CONFIG_COUNT").length == 1) s14c.stdout]
  -- (15) the actor fallback reads the discovered repo's user.email, not the
  --      env-routed repo's (ADR-0013 chain, unset TL_ACTOR)
  let x := tmp / "x"
  let y := tmp / "y"
  IO.FS.createDirAll x
  IO.FS.createDirAll y
  git tmp ["init", "-q", x.toString]
  git tmp ["init", "-q", y.toString]
  git x ["config", "user.email", "discovered@example.test"]
  git y ["config", "user.email", "routed@example.test"]
  let _ ← spawn ["init"] [] (some x)
  let _ ← spawn ["create", "actor probe"] [("TL_ACTOR", none), ("GIT_DIR", some (y / ".git").toString)] (some x)
  let logged ← spawn ["log", "--json"] [] (some x)
  o := o ++ [check "the actor fallback ignores GIT_DIR (reads the discovered repo)"
    ((logged.stdout.splitOn "discovered@example.test").length > 1
      && (logged.stdout.splitOn "routed@example.test").length == 1) logged.stdout]
  git x ["config", "user.email", ""]
  let hostTools := tmp / "actor-tools"
  IO.FS.createDirAll hostTools
  let hostname := hostTools / "hostname"
  IO.FS.writeFile hostname "#!/bin/sh\n[ -z \"$TL_TEST_HOST_FAIL\" ] || exit 1\nprintf 'fixture-host\\n'\n"
  let mode ← IO.Process.output {cmd := "chmod", args := #["0700", hostname.toString]}
  unless mode.exitCode == 0 do throw (IO.userError "could not prepare the hostname fixture")
  let inheritedPath := (← IO.getEnv "PATH").getD ""
  for hostUnavailable in [false, true] do
    let result ← spawn ["create", "actor hostname probe", "--json"]
      [("TL_ACTOR", none), ("USER", some "fixture-user"),
       ("PATH", some (hostTools.toString ++ ":" ++ inheritedPath)),
       ("TL_TEST_HOST_FAIL", if hostUnavailable then some "1" else none)] (some x)
    let actor := (Json.parse result.stdout).toOption.bind (fun json =>
      (jGet json "data").bind (fun data => (jGet data "provenance").bind (jStr · "createdBy")))
    let expected := if hostUnavailable then "fixture-user@localhost" else "fixture-user@fixture-host"
    o := o ++ [check s!"actor uses the bounded hostname fallback (unavailable={hostUnavailable})"
      (result.exitCode == 0 && actor == some expected) result.stdout]
  -- (16) the CARRIED RESIDUAL, pinned honestly (ADR-0012 Consequences /
  --      ADR-0014 T7): HOME cannot be scrubbed — it locates ~/.gitconfig,
  --      ~/.git-credentials and ~/.ssh, so unsetting it would break every
  --      authenticated remote. A HOME pointed at a directory the user does
  --      not control therefore CAN still inject a url.*.insteadOf rewrite and
  --      redirect the push, with no control of PATH or the git binary. tl does
  --      not prevent that. It discloses it: doctor reports the rewrite. Both
  --      halves are pinned here — if a future change closes the redirect, the
  --      first row fails and this comment (and the ADRs) must be revisited.
  let h := tmp / "h"
  let hReal := tmp / "h-real.git"
  let hDecoy := tmp / "h-decoy.git"
  IO.FS.createDirAll h
  git tmp ["init", "-q", h.toString]
  git tmp ["init", "--bare", "-q", hReal.toString]
  git tmp ["init", "--bare", "-q", hDecoy.toString]
  git h ["remote", "add", "origin", hReal.toString]
  git h ["config", "protocol.file.allow", "always"]
  let _ ← spawn ["init"] [] (some h)
  let _ ← spawn ["create", "residual probe"] [] (some h)
  let fakeHome := tmp / "fake-home"
  IO.FS.createDirAll fakeHome
  IO.FS.writeFile (fakeHome / ".gitconfig")
    ("[url \"" ++ hDecoy.toString ++ "\"]\n\tinsteadOf = " ++ hReal.toString ++ "\n")
  let s16 ← spawn ["sync", "--json"] [("HOME", some fakeHome.toString)] (some h)
  o := o ++
    [check "residual: a hostile HOME still redirects the push (tl does not prevent it)"
       (s16.exitCode == 0 && (← hasTlRef hDecoy) && !(← hasTlRef hReal)) s16.stdout]
  let s16b ← spawn ["doctor", "--json"] [("HOME", some fakeHome.toString)] (some h)
  o := o ++
    [check "residual: doctor discloses the insteadOf rewrite (warn, still healthy)"
       (s16b.exitCode == 0 && (s16b.stdout.splitOn "\"healthy\":true").length > 1
         && (s16b.stdout.splitOn "\"remoteRewrite\"").length > 1
         && (s16b.stdout.splitOn "insteadOf").length > 1) s16b.stdout]
  -- pushInsteadOf redirects the PUSH only, and the fetch-URL resolver misses
  -- it — the push target resolver (`remote get-url --push`) must catch it, or
  -- a push silently goes to the decoy with no disclosure. Reset BOTH bares
  -- first (the insteadOf row above already pushed to hDecoy) so `hasTlRef
  -- hDecoy` genuinely reflects THIS push, not a stale one.
  git hDecoy ["update-ref", "-d", "refs/tl/log"]
  git hReal ["update-ref", "-d", "refs/tl/log"]
  let pushHome := tmp / "push-home"
  IO.FS.createDirAll pushHome
  IO.FS.writeFile (pushHome / ".gitconfig")
    ("[url \"" ++ hDecoy.toString ++ "\"]\n\tpushInsteadOf = " ++ hReal.toString ++ "\n")
  let s16p ← spawn ["sync", "--json"] [("HOME", some pushHome.toString)] (some h)
  let s16pd ← spawn ["doctor", "--json"] [("HOME", some pushHome.toString)] (some h)
  o := o ++
    [check "residual: a pushInsteadOf rewrite redirects the push"
       (s16p.exitCode == 0 && (← hasTlRef hDecoy) && !(← hasTlRef hReal)) s16p.stdout,
     check "residual: doctor discloses a pushInsteadOf rewrite (push-URL resolver)"
       (s16pd.exitCode == 0 && (s16pd.stdout.splitOn "\"remoteRewrite\"").length > 1
         && (s16pd.stdout.splitOn hDecoy.toString).length > 1) s16pd.stdout]
  -- and with an ordinary HOME the same repo reports no rewrite
  let s16c ← spawn ["doctor", "--json"] [] (some h)
  o := o ++
    [check "no rewrite in an ordinary environment: remoteRewrite is null"
       (s16c.exitCode == 0 && (s16c.stdout.splitOn "\"remoteRewrite\":null").length > 1) s16c.stdout]
  -- a DELIBERATE distinct push URL (remote.origin.pushurl) is not a rewrite —
  -- the baseline is that raw push target, so doctor must not false-positive
  let pu := tmp / "pushurl"
  IO.FS.createDirAll pu
  git tmp ["init", "-q", pu.toString]
  git pu ["remote", "add", "origin", "https://fetch.example.test/x.git"]
  git pu ["config", "protocol.file.allow", "always"]
  git pu ["remote", "set-url", "--push", "origin", "ssh://push.example.test/x.git"]
  let _ ← spawn ["init"] [] (some pu)
  let s16u ← spawn ["doctor", "--json"] [] (some pu)
  o := o ++
    [check "a deliberate pushurl is not reported as a rewrite"
       (s16u.exitCode == 0 && (s16u.stdout.splitOn "\"remoteRewrite\":null").length > 1) s16u.stdout]
  -- (17) the direct-injection residual: tl.remote + remote.<n>.url supplied
  --      entirely by a hostile ~/.gitconfig, NO url rewrite. The push follows
  --      the injected remote to the decoy; a rewrite-only check reports ok, so
  --      the scope-origin check must catch it.
  let g := tmp / "grepo"
  let gReal := tmp / "g-real.git"
  let gDecoy := tmp / "g-decoy.git"
  IO.FS.createDirAll g
  git tmp ["init", "-q", g.toString]
  git tmp ["init", "--bare", "-q", gReal.toString]
  git tmp ["init", "--bare", "-q", gDecoy.toString]
  git g ["remote", "add", "origin", gReal.toString]
  git g ["config", "protocol.file.allow", "always"]
  let _ ← spawn ["init"] [] (some g)
  let _ ← spawn ["create", "inject probe"] [] (some g)
  let gHome := tmp / "g-home"
  IO.FS.createDirAll gHome
  IO.FS.writeFile (gHome / ".gitconfig")
    ("[tl]\n\tremote = evil\n[remote \"evil\"]\n\turl = " ++ gDecoy.toString ++ "\n")
  let s17 ← spawn ["sync", "--json"] [("HOME", some gHome.toString)] (some g)
  let s17d ← spawn ["doctor", "--json"] [("HOME", some gHome.toString)] (some g)
  o := o ++
    [check "residual: injected tl.remote redirects the push to the decoy"
       (s17.exitCode == 0 && (← hasTlRef gDecoy) && !(← hasTlRef gReal)) s17.stdout,
     check "residual: doctor discloses injected tl.remote (scope-origin check)"
       (s17d.exitCode == 0 && (s17d.stdout.splitOn "\"externalPushConfig\"").length > 1
         && (s17d.stdout.splitOn "tl.remote").length > 1
         && (s17d.stdout.splitOn "~/.gitconfig").length > 1) s17d.stdout]
  -- and a deliberate REPO-LOCAL tl.remote is not flagged (local overrides global)
  git g ["config", "tl.remote", "origin"]
  let s17b ← spawn ["doctor", "--json"] [] (some g)
  o := o ++
    [check "a repo-local tl.remote is not flagged as external"
       (s17b.exitCode == 0 && (s17b.stdout.splitOn "\"externalPushConfig\":[]").length > 1) s17b.stdout]
  -- (18) a multi-valued pushurl: git pushes to EVERY configured pushurl, so a
  --      global decoy pushurl added ALONGSIDE a legit local one is a real extra
  --      push target — a last-value origin check would miss it (local wins the
  --      single read), so the get-all check must flag the global value even
  --      though a local pushurl exists.
  let mv := tmp / "multi"
  let mvReal := tmp / "mv-real.git"
  let mvDecoy := tmp / "mv-decoy.git"
  IO.FS.createDirAll mv
  git tmp ["init", "-q", mv.toString]
  git tmp ["init", "--bare", "-q", mvReal.toString]
  git tmp ["init", "--bare", "-q", mvDecoy.toString]
  git mv ["remote", "add", "origin", mvReal.toString]
  git mv ["config", "protocol.file.allow", "always"]
  git mv ["config", "remote.origin.pushurl", mvReal.toString]  -- a legit local pushurl
  let _ ← spawn ["init"] [] (some mv)
  let mvHome := tmp / "mv-home"
  IO.FS.createDirAll mvHome
  IO.FS.writeFile (mvHome / ".gitconfig") "[include]\n path = destinations\n"
  IO.FS.writeFile (mvHome / "destinations")
    ("[remote \"origin\"]\n\tpushurl = " ++ mvDecoy.toString ++ "\n")
  let s18 ← spawn ["doctor", "--json"] [("HOME", some mvHome.toString)] (some mv)
  o := o ++
    [check "a global pushurl added beside a local one is flagged (multi-valued)"
       (s18.exitCode == 0 && (s18.stdout.splitOn "\"externalPushConfig\"").length > 1
         && (s18.stdout.splitOn mvDecoy.toString).length > 1) s18.stdout]
  -- (18b) a rewrite of a NON-FIRST local pushurl: git pushes to every one, so
  --       a HOME insteadOf that only moves the middle target is invisible to a
  --       single-URL resolver — the all-URLs comparison must catch it, and it
  --       must NOT false-positive when multiple local pushurls are legit.
  let mid := tmp / "midrewrite"
  let midReal := tmp / "mid-real.git"
  let midOther := tmp / "mid-other.git"
  let midDecoy := tmp / "mid-decoy.git"
  IO.FS.createDirAll mid
  git tmp ["init", "-q", mid.toString]
  git tmp ["init", "--bare", "-q", midReal.toString]
  git tmp ["init", "--bare", "-q", midOther.toString]
  git tmp ["init", "--bare", "-q", midDecoy.toString]
  git mid ["remote", "add", "origin", midReal.toString]
  git mid ["config", "--add", "remote.origin.pushurl", midReal.toString]
  git mid ["config", "--add", "remote.origin.pushurl", midOther.toString]  -- the middle, to be rewritten
  git mid ["config", "--add", "remote.origin.pushurl", midReal.toString]
  let _ ← spawn ["init"] [] (some mid)
  -- first, an ordinary env: multiple legit local pushurls must not warn
  let s18c ← spawn ["doctor", "--json"] [] (some mid)
  o := o ++
    [check "multiple legit local pushurls do not false-positive as a rewrite"
       (s18c.exitCode == 0 && (s18c.stdout.splitOn "\"remoteRewrite\":null").length > 1) s18c.stdout]
  let midHome := tmp / "mid-home"
  IO.FS.createDirAll midHome
  IO.FS.writeFile (midHome / ".gitconfig")
    ("[url \"" ++ midDecoy.toString ++ "\"]\n\tinsteadOf = " ++ midOther.toString ++ "\n")
  let s18d ← spawn ["doctor", "--json"] [("HOME", some midHome.toString)] (some mid)
  o := o ++
    [check "a rewrite of a non-first pushurl is disclosed (all-URLs comparison)"
       (s18d.exitCode == 0 && (s18d.stdout.splitOn "\"remoteRewrite\"").length > 1
         && (s18d.stdout.splitOn midDecoy.toString).length > 1) s18d.stdout]
  -- A rewrite may resolve to a relative path spelled like its remote name.
  IO.FS.createDirAll (mid / "origin")
  git mid ["config", "url.origin.insteadOf", midOther.toString]
  let sameName ← spawn ["doctor", "--json"] [] (some mid)
  let rewrite := (Json.parse sameName.stdout).toOption.bind fun result => do
    let row ← (jArr ((jGet result "data").getD .null) "checks").find?
      (fun c => jStr c "name" == some "gitRouting")
    jGet row "remoteRewrite"
  o := o ++ [check "doctor keeps a rewritten push URL equal to the remote name"
    (sameName.exitCode == 0 && rewrite.any (fun info =>
      jStr info "remote" == some "origin" &&
      jStr info "configured" == some midOther.toString &&
      jStr info "effective" == some "origin")) sameName.stdout]
  -- (19) the branch.<current>.remote selector injected from global (tl.remote
  --      unset) redirects the remote choice — the selector chain must check it
  let br := tmp / "branchsel"
  let brDecoy := tmp / "br-decoy.git"
  IO.FS.createDirAll br
  git tmp ["init", "-q", br.toString]
  git tmp ["init", "--bare", "-q", brDecoy.toString]
  git br ["remote", "add", "origin", (tmp / "br-real.git").toString]
  git br ["config", "protocol.file.allow", "always"]
  -- a commit so there is a current branch to key branch.<b>.remote on
  IO.FS.writeFile (br / "f") "x\n"
  git br ["add", "f"]
  git br ["-c", "commit.gpgsign=false", "-c", "user.email=ci@x.test", "-c", "user.name=ci",
          "commit", "-q", "--no-verify", "-m", "seed"]
  let curBranch := ((← IO.Process.output { cmd := "git", args := #["-C", br.toString, "symbolic-ref", "--short", "HEAD"] }).stdout).trimAscii
  let _ ← spawn ["init"] [] (some br)
  let brHome := tmp / "br-home"
  IO.FS.createDirAll brHome
  IO.FS.writeFile (brHome / ".gitconfig")
    (s!"[branch \"{curBranch}\"]\n\tremote = decoy\n[remote \"decoy\"]\n\turl = " ++ brDecoy.toString ++ "\n")
  let s19 ← spawn ["doctor", "--json"] [("HOME", some brHome.toString)] (some br)
  o := o ++
    [check "an injected branch.<current>.remote selector is flagged"
       (s19.exitCode == 0 && (s19.stdout.splitOn s!"branch.{curBranch}.remote").length > 1) s19.stdout]
  -- Inject failures at the Git subprocess boundary in the actual CLI.
  -- Commands outside each armed case are delegated to real Git.
  let shim := tmp / "git-read-shim"
  IO.FS.createDirAll shim
  IO.FS.writeFile (shim / "git") r#"#!/bin/sh
if [ "$1" = "-C" ]; then
  if [ -n "$TL_TEST_REMOTE_CONTACT" ] &&
     { [ "$GIT_NO_LAZY_FETCH" != 1 ] || [ "${GIT_ALLOW_PROTOCOL-unset}" != "" ]; }; then
    printf 'unsafe environment for %s\n' "$3" >> "$TL_TEST_REMOTE_CONTACT"
  fi
  if [ "$3 $4 $5" = "$TL_TEST_FAIL_READ" ]; then
    if [ "$TL_TEST_READ_STATUS" = "one" ]; then
      printf 'fixture Git read failed\rsecond line\n' >&2
      exit 1
    fi
    if [ "$TL_TEST_READ_STATUS" = "timeout" ]; then sleep 2; fi
    echo "fixture Git read failed" >&2
    exit 2
  fi
  case "$3" in
    hash-object|mktree|commit-tree|update-ref)
      if [ "$3" = "$TL_TEST_DENY_WRITE" ]; then
        printf 'error: %s\nfatal: Git write failed\n' "$TL_TEST_WRITE_ERROR" >&2
        exit 128
      fi ;;
    ls-remote|fetch|push|remote)
      if [ -n "$TL_TEST_REMOTE_CONTACT" ]; then
        printf '%s\n' "$3" >> "$TL_TEST_REMOTE_CONTACT"
        exit 128
      fi ;;
  esac
  if [ "$3" = "push" ] && [ "$TL_TEST_FAIL_PUSH" = "1" ]; then
    printf 'To fixture\n!\tfixture:refs/tl/log\t[remote rejected] (hook declined)\n'
    printf '%s\n' 'remote: first diagnostic' 'error: second diagnostic' >&2
    exit 1
  fi
  case "$3 $4 $5" in
    'config --get tl.remote'|'config --get tl.gitRemoteTimeoutMs')
      if [ -n "$TL_TEST_REMOTE_CONTACT" ]; then
        printf '%s\n' "$5" >> "$TL_TEST_REMOTE_CONTACT"
        exit 128
      fi ;;
  esac
fi
exec "$TL_TEST_REAL_GIT" "$@"
"#
  let mode ← IO.Process.output {cmd := "chmod", args := #["0700", (shim / "git").toString]}
  let realGit ← IO.Process.output {cmd := "sh", args := #["-c", "command -v git"]}
  unless mode.exitCode == 0 && realGit.exitCode == 0 do
    throw (IO.userError "could not prepare the Git read fixture")
  git br ["config", "tl.gitTimeoutMs", "500"]
  let path := (← IO.getEnv "PATH").getD ""
  for status in ["error", "timeout"] do
    let overrides (read : String) :=
      [("PATH", some (shim.toString ++ ":" ++ path)),
       ("TL_TEST_REAL_GIT", some realGit.stdout.trimAscii.toString),
       ("TL_TEST_FAIL_READ", some read), ("TL_TEST_READ_STATUS", some status)]
    let evidence := if status == "timeout" then "exit 124" else "fixture Git read failed"
    let sync ← spawn ["sync", "--json"] (overrides "config --get remote.origin.url") (some br)
    o := o ++ [check s!"sync fails on an unreadable configured remote ({status})"
      (sync.exitCode == 1 && sync.stdout.contains evidence &&
        !(sync.stdout.contains "no-upstream")) sync.stdout]
    for read in ["config --get-all remote.origin.pushurl", "remote get-url --push"] do
      let doctor ← spawn ["doctor", "--json"] (overrides read) (some br)
      let row := (Json.parse doctor.stdout).toOption.bind (fun result =>
        (jArr ((jGet result "data").getD .null) "checks").find? (fun c =>
          jStr c "name" == some "gitRouting"))
      o := o ++ [check s!"doctor warns when {read} fails ({status})"
        (doctor.exitCode == 0 && row.any (fun c => jStr c "status" == some "warn" &&
          (jStr c "message").any (·.contains evidence))) doctor.stdout]
  git a ["config", "tl.autosync", "true"]
  let anchor ← spawn ["create", "publication recovery anchor", "--json"] [] (some a)
  let data (out : IO.Process.Output) :=
    ((Json.parse out.stdout).toOption.bind (fun j => jGet j "data")).getD .null
  let some anchorId := jStr (data anchor) "id"
    | throw (IO.userError s!"could not create recovery fixture: {anchor.stderr}")
  let baseline ← spawn ["sync", "--json"] [] (some a)
  unless baseline.exitCode == 0 do
    throw (IO.userError s!"could not sync recovery fixture: {baseline.stdout}")
  let marker := a / ".tl" / "local" / "last-sync"
  let lastSync ← IO.FS.readFile marker
  let remoteTip ← gitOut aBare ["rev-parse", "--verify", "refs/tl/log"]
  let contact := tmp / "remote-contact"
  let offlineEnv := [("PATH", some (shim.toString ++ ":" ++ path)),
    ("TL_TEST_REAL_GIT", some realGit.stdout.trimAscii.toString),
    ("TL_TEST_REMOTE_CONTACT", some contact.toString)]
  let failures := [("hash-object", "Operation not permitted", true),
    ("hash-object", "Permission denied", true), ("update-ref", "Read-only file system", true),
    ("mktree", "insufficient permission for adding an object to repository database .git/objects", true),
    ("commit-tree", "unable to write object: Permission denied.", true),
    ("hash-object", "fixture object writer failed", false),
    ("update-ref", "Permission denied by project policy", false)]
  for ((op, failure, permission), index) in failures.zipIdx do
    let human := index == 1
    let body := s!"saved note {index}"
    let denied ← spawn (["note", "add", anchorId, body] ++ if human then [] else ["--json"])
      (offlineEnv ++ [("TL_TEST_DENY_WRITE", some op), ("TL_TEST_WRITE_ERROR", some failure)]) (some a)
    let localNotes ← spawn ["note", "list", anchorId, "--json"] [] (some a)
    let siblingNotes ← spawn ["note", "list", anchorId, "--json"] [] (some w)
    let notice := if human then denied.stderr else denied.stdout
    let saved := notice.contains "The write is saved locally" &&
      notice.contains "the Git directory is not writable in this context"
    o := o ++ [check s!"auto-sync discloses a durable, unpublished note ({failure})"
      (denied.exitCode == 0 && (human || denied.stdout.contains "\"ok\":true") &&
        (saved == permission) &&
        denied.stderr.contains "`tl sync --local`" && notice.contains "`tl sync --local`" &&
        notice.contains s!"error: {failure} | fatal: Git write failed" &&
        localNotes.exitCode == 0 && localNotes.stdout.contains body &&
        siblingNotes.exitCode == 0 && !siblingNotes.stdout.contains body)
      s!"{denied.stdout}\n{denied.stderr}\n{localNotes.stdout}\n{siblingNotes.stdout}"]
  let longFailure := String.ofList (List.replicate 1500 'x') ++ ": Permission denied"
  let verbose ← spawn ["note", "add", anchorId, "long diagnostic", "--json"]
    (offlineEnv ++ [("TL_TEST_DENY_WRITE", some "hash-object"), ("TL_TEST_WRITE_ERROR", some longFailure)]) (some a)
  o := o ++ [check "a truncated diagnostic retains publication recovery instructions"
    (verbose.exitCode == 0 && [verbose.stdout, verbose.stderr].all fun msg =>
      msg.contains "The write is saved locally" && msg.contains "`tl sync --local`") verbose.stderr]
  let recovery ← spawn ["sync", "--local", "--json"] offlineEnv (some a)
  let localLeg := (jGet (data recovery) "local").getD .null
  let remoteLeg := (jGet (data recovery) "remote").getD .null
  let visible ← spawn ["note", "list", anchorId, "--json"] [] (some w)
  let humanSync ← spawn ["sync", "--local"] offlineEnv (some a)
  let after ← gitOut aBare ["rev-parse", "--verify", "refs/tl/log"]
  o := o ++
    [check "local sync publishes pending notes and the sibling can read them"
       (recovery.exitCode == 0 && jBool localLeg "published" == some true &&
         visible.exitCode == 0 && (List.range failures.length).all
           (fun index => visible.stdout.contains s!"saved note {index}")) s!"{recovery.stdout}\n{visible.stdout}",
     check "local sync reports deliberate remote skip without resolving or contacting the remote"
       (jBool remoteLeg "ran" == some false && jStr remoteLeg "reason" == some "local-only" &&
         humanSync.exitCode == 0 && humanSync.stdout.contains "shared locally only" &&
         recovery.stderr.isEmpty && !(← contact.pathExists)) s!"{recovery.stdout}\n{recovery.stderr}\n{humanSync.stdout}",
     check "local sync preserves the remote ref and the last remote-sync marker"
       (remoteTip.exitCode == 0 && after.exitCode == 0 && remoteTip.stdout == after.stdout &&
         (← IO.FS.readFile marker) == lastSync)]
  let pushFailure ← spawn ["sync", "--json"]
    (offlineEnv.filter (fun (key, _) => key != "TL_TEST_REMOTE_CONTACT") ++ [("TL_TEST_FAIL_PUSH", some "1")])
    (some a)
  o := o ++ [check "remote push failure separates porcelain status and diagnostic lines"
    (pushFailure.exitCode == 1 &&
      pushFailure.stdout.contains "(hook declined) | remote: first diagnostic | error: second diagnostic")
    pushFailure.stdout]
  let shimEnv := offlineEnv.filter (fun (key, _) => key != "TL_TEST_REMOTE_CONTACT")
  for read in ["config --get tl.gitTimeoutMs", "config --get tl.gitRemoteTimeoutMs",
               "config --get tl.remote", "symbolic-ref --short -q", "rev-parse --verify --quiet"] do
    let failed ← spawn ["sync", "--json"]
      (shimEnv ++ [("TL_TEST_FAIL_READ", some read), ("TL_TEST_READ_STATUS", some "one")]) (some a)
    o := o ++ [check s!"exit one with a diagnostic is a failed read for {read}"
      (failed.exitCode == 1 && failed.stdout.contains "fixture Git read failed | second line") failed.stdout]
  git a ["config", "tl.gitRemoteTimeoutMs", "bad"]
  let localRun ← spawn ["sync", "--local", "--json"] [] (some a)
  o := o ++ [check "remote timeout settings do not block local sync" (localRun.exitCode == 0) localRun.stdout]
  for (args, expected) in [(["sync"], 1), (["ready", "--sync"], 0), (["doctor", "--sync"], 0)] do
    let result ← spawn (args ++ ["--json"]) [] (some a)
    o := o ++ [check s!"{args} preserves JSON on invalid remote timeout"
      (result.exitCode == expected && (Json.parse result.stdout).isOk &&
        (result.stdout ++ result.stderr).contains "invalid tl.gitRemoteTimeoutMs") result.stdout]
  let claim ← spawn ["claim", anchorId, "--verify", "--json"] [] (some a)
  o := o ++ [check "claim refuses unverified state on invalid remote timeout"
    (claim.exitCode == 17 && claim.stdout.contains "\"code\":\"verify-failed\"" &&
      claim.stdout.contains "invalid tl.gitRemoteTimeoutMs") claim.stdout]
  git a ["config", "--unset", "tl.gitRemoteTimeoutMs"]
  return o ++ (← partialCloneRows tmp a aBare contact anchorId offlineEnv (fun args env cwd => spawn args env cwd) git gitOut)

/-- Spawned-binary hostile-environment matrix. Fixture git calls throw, so a
    setup failure (a global `commit.gpgsign` with no usable key, a
    `core.hooksPath`) surfaces as one clear row instead of crashing the suite
    far from its cause. -/
def cliGitEnvTests : IO (List Outcome) := do
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  unless ← exe.pathExists do
    return [{ name := "binary present", passed := false,
              msg := "run `lake build` first: .lake/build/bin/tl missing" }]
  match ← (gitEnvMatrixRows exe).toBaseIO with
  | .ok rows => return rows
  | .error e =>
    return [{ name := "git-env hostile-environment matrix", passed := false,
              msg := s!"fixture setup failed: {e}" }]

/-- A canonical line for a crafted segment with an explicit HLC and an
    *optional* envelope actor. The stamp's replica is the segment stem's
    decoded value — the decode-side owner check (segments are per-replica
    authored, ADR-0001) refuses anything else. `actor := none` exercises the
    ADR-0008 lenient actor-less decode; the OWN replica stem crafts an own op
    at a controlled stamp (deterministic ordering without wall-clock races). -/
private def craftLine (op : WireOp) (hlc : Nat) (stem : String) (actor : Option String)
    (nonce : Nat := 1) : String :=
  renderLine { v := op.recordVersion, op,
               stamp := ⟨hlc, (ofCrockford? stem).getD 0, nonce⟩, actor }

/-- A canonical line carrying an envelope actor — the `actor := some _`
    specialization of `craftLine`. -/
private def foreignLine (op : WireOp) (hlc : Nat) (stem : String) (actor : String)
    (nonce : Nat := 1) : String :=
  craftLine op hlc stem (some actor) nonce

/-- This replica's own id string (the segment stem for crafted own ops). `dir`
    is the `.tl` state dir. -/
private def ownReplicaStem (dir : String) : IO String := do
  let s ← IO.FS.readFile (System.FilePath.mk dir / "local" / "replica")
  return s.trimAscii.toString

/-- Set up a claim-outcome scenario deterministically (finding [5]): a fresh
    project, its own replica stem, and the two crafted segments written at
    explicit HLCs — own ops in the own segment, foreign ops in `2zzz…`. `ownf`
    / `foreignf` receive an HLC-stamp closure `h k = (now + k) << 16` and the
    own stem, and return the lines (already `\n`-joined). Returns the `.tl`
    dir and the own stem. -/
private def craftScenario (_name : String)
    (ownf : (Nat → Nat) → String → String)
    (foreignf : (Nat → Nat) → String → String := fun _ _ => "") : IO (String × String) := do
  let dir ← freshDir
  let stem ← ownReplicaStem dir
  IO.FS.createDirAll (System.FilePath.mk dir / "log")
  let base ← nowMs
  let h : Nat → Nat := fun k => (base + k) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dir / "log" / (stem ++ ".jsonl")) (ownf h stem)
  let foreign := foreignf h stem
  if !foreign.isEmpty then
    IO.FS.writeFile (System.FilePath.mk dir / "log" / "2zzzzzzzzzzzz.jsonl") foreign
  return (dir, stem)

def cliReviewTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- sanitization reaches the payloads (ADR-0014)
  let dir ← freshDir
  let esc := String.singleton (Char.ofNat 0x1b)
  let zwsp := String.singleton (Char.ofNat 0x200B)
  o := o ++
    [← expectData "create echo sanitizes the title"
      ["create", "Red " ++ esc ++ "[31mtext" ++ zwsp ++ "!", "--dir", dir, "--actor", "t"]
      (fun j => jStr j "title" == some "Red text!")]
  -- `tl log` human output sanitizes the (attacker-controllable, ADR-0014 T1) actor
  -- field: a foreign op whose actor carries an OSC title-set escape must not reach a
  -- terminal raw (the human render must match the --json arm, which already wraps it).
  let dirLog ← freshDir
  let _ ← mkIssue dirLog "Mine"
  let evilActor := esc ++ "]0;pwn" ++ String.singleton (Char.ofNat 0x07)
  IO.FS.writeFile (System.FilePath.mk dirLog / "log" / "1zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbccccdddd" { title := some "F" }) 50 "1zzzzzzzzzzzz" evilActor ++ "\n")
  let logRes ← run' ["log", "--dir", dirLog]
  o := o ++ [match logRes with
    | .ok out =>
      check "tl log human output strips the actor field's escape bytes (ADR-0014)"
        (!((out.render.map (· Style.plain)).getD out.human).contains (Char.ofNat 0x1b))
        ((out.render.map (· Style.plain)).getD out.human)
    | .error e =>
      { name := "tl log over a seeded escape-actor segment succeeds", passed := false,
        msg := e.message }]
  -- claim --sync post-reload fallback (reloadOrFallback): a throwing reload yields
  -- the fallback view + a disclosure note (never a thrown error — a durable claim
  -- must not report failure); a succeeding reload yields the reloaded view, no note.
  -- Two views with distinct issue counts (fallback=1, reload=2) prove which is used.
  let dFb ← freshDir; let _ ← mkIssue dFb "fallback-only"
  let dRe ← freshDir; let _ ← mkIssue dRe "r1"; let _ ← mkIssue dRe "r2"
  let rFb ← (loadView (some dFb)).run
  let rRe ← (loadView (some dRe)).run
  match rFb, rRe with
  | .ok vFb, .ok vRe =>
    let onThrow ← (reloadOrFallback (throw (.mk' .internal "boom")) vFb "tl-x").run
    let onOk ← (reloadOrFallback (pure vRe) vFb "tl-x").run
    o := o ++ [
      check "reloadOrFallback: a throwing reload returns the fallback view + a disclosure note"
        (match onThrow with
         | .ok (vf, notes) => vf.present.length == 1
             && notes.any (fun n => (n.splitOn "reload failed").length > 1)
         | .error _ => false) "threw instead of falling back",
      check "reloadOrFallback: a succeeding reload returns the reloaded view, no note"
        (match onOk with
         | .ok (vf, notes) => vf.present.length == 2 && notes.isEmpty
         | .error _ => false) "did not return the reloaded view"]
  | _, _ => o := o ++ [check "reloadOrFallback setup: both views load" false "loadView failed"]
  -- '=' in flag values, both spellings
  let a ← mkIssue dir "EqTarget"
  o := o ++
    [← expectData "--title=a=b keeps the embedded '='"
      ["update", "tl-" ++ a, "--dir", dir, "--title=a=b", "--actor", "t"]
      (fun j => jStr j "title" == some "a=b"),
     ← expectData "--title a=b keeps the embedded '=' (two-token form)"
      ["update", "tl-" ++ a, "--dir", dir, "--title", "x=y", "--actor", "t"]
      (fun j => jStr j "title" == some "x=y")]
  -- uppercase TL- discriminates as an id
  let upper := "TL-" ++ String.ofList (a.toList.map Char.toUpper)
  o := o ++
    [← expectData "uppercase TL- token resolves as an id" ["show", upper, "--dir", dir]
      (fun j => jStr j "id" == some ("tl-" ++ a))]
  -- why omits blockedBy when blockers are not the reason (an epic)
  let epic ← mkIssue dir "Epic"
  let _ ← mkIssue dir "Child" ["--parent", "tl-" ++ epic]
  o := o ++
    [← expectData "why omits an empty blockedBy (omit-empty)"
      ["why", "tl-" ++ epic, "--dir", dir]
      (fun j => jBool j "ready" == some false && jBool j "isEpic" == some true
        && (jGet j "blockedBy").isNone)]
  -- trailing-slash --dir binds the same state
  o := o ++
    [← expectData "trailing-slash --dir binds the same state"
      ["list", "--dir", dir ++ "/", "--limit", "0"]
      (fun j => (jNat j "count").getD 0 ≥ 3)]
  -- partial init: an empty .tl is completed, a file in the way teaches
  let root2 ← IO.FS.createTempDir
  IO.FS.createDirAll (root2 / ".tl")
  o := o ++
    [← expectData "init completes a partial (empty) .tl"
      ["init", "--dir", (root2 / ".tl").toString]
      (fun j => jBool j "created" == some true)]
  let root3 ← IO.FS.createTempDir
  IO.FS.writeFile (root3 / ".tl") "not a dir"
  o := o ++
    [← expectErr "init over a file named .tl teaches the fix"
      ["init", "--dir", (root3 / ".tl").toString] .usage]
  -- a hostile foreign segment: skip-bad folds around it; writes disclose it
  let dir2 ← freshDir
  let _ ← mkIssue dir2 "Mine"
  let foreignOk := foreignLine (.create "aaaabbbbccccdddd" { title := some "Foreign" }) 99 "1zzzzzzzzzzzz" "eve"
  IO.FS.writeFile (System.FilePath.mk dir2 / "log" / "1zzzzzzzzzzzz.jsonl")
    (foreignOk ++ "
GARBAGE
")
  o := o ++
    [← expectData "bare read folds around the refused foreign segment"
      ["list", "--dir", dir2, "--limit", "0"]
      (fun j => jNat j "count" == some 1),
     ← expectData "--skip-bad folds the foreign segment's good lines"
      ["list", "--dir", dir2, "--limit", "0", "--skip-bad"]
      (fun j => jNat j "count" == some 2)]
  -- write verbs disclose the refusal on stderr (CmdOut.notes)
  let wres ← run' ["create", "another", "--dir", dir2, "--actor", "t"]
  o := o ++ [match wres with
    | .ok out =>
      check "write verbs disclose the foreign refusal"
        ((out.notes.any (fun n => (n.splitOn "refused").length > 1)))
        (String.intercalate "|" out.notes)
    | .error e =>
      { name := "write verbs disclose the foreign refusal", passed := false,
        msg := e.message }]
  -- own-segment damage: bare read fails, --skip-bad succeeds with disclosure
  let ownSeg := System.FilePath.mk dir2 / "log"
  let segs ← ownSeg.readDir
  for ent in segs do
    unless ent.fileName == "1zzzzzzzzzzzz.jsonl" do
      let prev ← IO.FS.readFile ent.path
      IO.FS.writeFile ent.path ("BROKEN LINE
" ++ prev)
  o := o ++
    [← expectErr "own-segment damage fails the bare read" ["list", "--dir", dir2]
       .malformedLine,
     ← expectData "--skip-bad reads through own-segment damage"
       ["list", "--dir", dir2, "--limit", "0", "--skip-bad"]
       (fun j => (jNat j "count").getD 0 ≥ 2)]
  -- superseded claim: a foreign claim at a later HLC wins LWW
  let dir3 ← freshDir
  let target ← mkIssue dir3 "Contested"
  let _ ← run' ["claim", "tl-" ++ target, "--dir", dir3, "--actor", "carol"]
  -- a sibling's concurrent claim, later than ours but within the skew window
  -- (ADR-0007: a far-future HLC would be deferred, not treated as "later")
  let laterHlc := ((← nowMs) + 60000) * 2 ^ 16
  let foreignClaim := foreignLine (.claim target "eve") laterHlc "2zzzzzzzzzzzz" "eve"
  IO.FS.writeFile (System.FilePath.mk dir3 / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignClaim ++ "
")
  o := o ++
    [← expectData "a later foreign claim supersedes (replica-relative signal)"
      ["show", "tl-" ++ target, "--dir", dir3]
      (fun j => jStr j "assignee" == some "eve"
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- the claim command itself discloses supersession in its human line (parity
  -- with close): a higher-stamped foreign reopen clears the assignee and sets
  -- the issue Open (so it is ready), and that reopen outranks the fresh local
  -- claim on both the status and assignee LWW — current ≠ actor, so "Claimed …"
  -- would be a lie (ADR-0013: reopen clears assignee)
  let dir3b ← freshDir
  let tgt2 ← mkIssue dir3b "Reassigned"
  let base ← nowMs
  let seg := foreignLine (.claim tgt2 "eve") ((base + 20000) * 2 ^ 16) "2zzzzzzzzzzzz" "eve" 1 ++ "\n"
          ++ foreignLine (.reopen tgt2) ((base + 40000) * 2 ^ 16) "2zzzzzzzzzzzz" "eve" 2 ++ "\n"
  IO.FS.writeFile (System.FilePath.mk dir3b / "log" / "2zzzzzzzzzzzz.jsonl") seg
  match ← run' ["claim", "tl-" ++ tgt2, "--dir", dir3b, "--actor", "carol"] with
  | .error e => o := o ++ [check "superseded claim is reachable via the command" false s!"unexpected: {e.message}"]
  | .ok out =>
    let outc := (jGet out.data "claim").bind (fun c => jStr c "outcome")
    o := o ++
      [check "claim command reports superseded in JSON" (outc == some "superseded") s!"outcome={outc}",
       check "claim command discloses supersession in the human line"
         ((out.human.splitOn "superseded").length == 2) out.human]
  -- a foreign close outstamping the claim: the assignee register alone still
  -- reads carol (a close never writes assignee), but the claim did NOT hold —
  -- the status register was lost to the close, so the outcome derives from
  -- BOTH registers and reads superseded on the (truthfully done) issue
  let dirFC ← freshDir
  let tgtFC ← mkIssue dirFC "ClosedUnderTheClaim"
  let _ ← run' ["claim", "tl-" ++ tgtFC, "--dir", dirFC, "--actor", "carol"]
  let closeHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dirFC / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.close tgtFC .Done) closeHlc "2zzzzzzzzzzzz" "eve" ++ "\n")
  o := o ++ [← expectData "a foreign close outstamping the claim supersedes it (both-register outcome)"
      ["show", "tl-" ++ tgtFC, "--dir", dirFC]
      (fun j => jStr j "status" == some "done"
        && jStr j "assignee" == some "carol"
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- the partial win through the claim command itself: a foreign `create` dated
  -- ahead (within the skew window) seeds status=(high stamp, open), so the
  -- issue is claimable, but the fresh claim's lower-stamped status write loses
  -- while its assignee write survives — assignee-only would read "won"; the
  -- both-register outcome is superseded, and the human line explains the
  -- partial survival instead of a bare verdict
  let dirPW ← freshDir
  -- a local write first, so the persisted HLC is seeded at wall-clock now and
  -- the upcoming claim does NOT reseed from (and outstamp) the foreign segment
  let _ ← mkIssue dirPW "WarmTheClock"
  let pwId := "aaaabbbbccccff00"
  let pwHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dirPW / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create pwId { title := some "SeededAhead" }) pwHlc "2zzzzzzzzzzzz" "eve" ++ "\n")
  match ← run' ["claim", "tl-" ++ pwId, "--dir", dirPW, "--actor", "carol"] with
  | .error e => o := o ++ [check "partial claim win is reachable via the command" false s!"unexpected: {e.message}"]
  | .ok out =>
    let outc := (jGet out.data "claim").bind (fun c => jStr c "outcome")
    o := o ++
      [check "partial claim win reports superseded in JSON (binary wire outcome)"
         (outc == some "superseded") s!"outcome={outc}",
       check "partial claim win keeps the truthful issue payload (open + assigned)"
         (jStr out.data "status" == some "open" && jStr out.data "assignee" == some "carol")
         out.data.compress,
       check "partial claim win's human line explains the split, not a bare verdict"
         ((out.human.splitOn "still holds the assignee").length == 2
          && (out.human.splitOn "superseded").length == 2) out.human]
  -- the show claim block agrees on the partial case (same both-register derivation)
  o := o ++ [← expectData "show's claim block reads the partial win as superseded"
      ["show", "tl-" ++ pwId, "--dir", dirPW]
      (fun j => ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- a claim ended by this replica's OWN later close is history, not a lost
  -- race: show's block reads "ended" (never "superseded" — every normally
  -- completed task would read like a contest), with the factual payload
  -- (done + still-assigned) alongside
  let dirSC ← freshDir
  let tgtSC ← mkIssue dirSC "ClaimedThenSelfClosed"
  let _ ← run' ["claim", "tl-" ++ tgtSC, "--dir", dirSC, "--actor", "carol"]
  let _ ← run' ["close", "tl-" ++ tgtSC, "--dir", dirSC, "--as", "done", "--actor", "carol"]
  o := o ++ [← expectData "own close after own claim reads ended, not superseded"
      ["show", "tl-" ++ tgtSC, "--dir", dirSC]
      (fun j => jStr j "status" == some "done"
        && jStr j "assignee" == some "carol"
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "ended")]
  match ← run' ["show", "tl-" ++ tgtSC, "--dir", dirSC] with
  | .error e => o := o ++ [check "show human after own close stays non-contest" false e.message]
  | .ok out => o := o ++
      [check "show human discloses the claim outcome (human/JSON parity): 'claim: ended'"
        ((out.human.splitOn "claim: ended").length == 2) out.human,
       check "show human after own close stays non-contest (no 'superseded' wording)"
        ((out.human.splitOn "superseded").length == 1) out.human]
  -- ... and the same reading after this replica's own reopen (the other own
  -- status-writing successor): the old claim is over, not out-raced
  let _ ← run' ["reopen", "tl-" ++ tgtSC, "--dir", dirSC, "--actor", "carol"]
  o := o ++ [← expectData "own reopen after own claim also reads ended"
      ["show", "tl-" ++ tgtSC, "--dir", dirSC]
      (fun j => jStr j "status" == some "open"
        && (jGet j "assignee").isNone
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "ended")]
  -- The masking cases and the cross-replica cells are built from CRAFTED
  -- segments at explicit HLCs (deterministic ordering, no wall-clock sleeps),
  -- via `craftScenario`: own ops in the own replica's segment, foreign ops in
  -- `2zzz…`. Authorship for the classifier is the envelope actor ONLY — an
  -- actor-less op is not attributable (the shared-replica footgun), so it
  -- resolves toward `superseded`. A register winner cannot carry contest
  -- history, so the classifier scans the op log directly for a burying claim
  -- the claimant did not author.
  --
  -- Cell 3 — contested + own CLOSE: carol claims, dave's foreign claim
  -- outstamps it, then carol's own close outstamps dave. The close is the
  -- winning status write, but dave's claim (above the surfaced own claim)
  -- means the race was lost — superseded, not masked as ended.
  let id3 := "aaaabbbbcccc0003"
  let (dirC3, _) ← craftScenario "c3"
    (fun h stem => craftLine (.create id3 { title := some "LostThenSelfClosed" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id3 "carol") (h 2000) stem (some "carol") 2 ++ "\n"
     ++ craftLine (.close id3 .Done) (h 4000) stem (some "carol") 3 ++ "\n")
    (fun h _ => foreignLine (.claim id3 "dave") (h 3000) "2zzzzzzzzzzzz" "dave" ++ "\n")
  o := o ++ [← expectData "contested + own close is not masked (superseded, not ended)"
      ["show", "tl-" ++ id3, "--dir", dirC3]
      (fun j => jStr j "status" == some "done"
        && jStr j "assignee" == some "dave"
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- Cell 3b — an ACTOR-LESS foreign claim outstamps the own claim, then the
  -- claimant's own reopen clears the assignee. The clear-arm and status-arm
  -- both pass (own reopen), so the ONLY thing that flips this to superseded is
  -- the contest scan's actor-less arm: an unattributable claim above the own
  -- claim contests (`!opAuthoredByOwn`, actor absent ⇒ not own ⇒ contests). If
  -- that arm regressed to treating actor-less as own, this would read ended.
  let id3b := "aaaabbbbccc0003b"
  let (dirC3b, _) ← craftScenario "c3b"
    (fun h stem => craftLine (.create id3b { title := some "ActorlessContest" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id3b "carol") (h 2000) stem (some "carol") 2 ++ "\n"
     ++ craftLine (.reopen id3b) (h 4000) stem (some "carol") 3 ++ "\n")
    (fun h _ => craftLine (.claim id3b "eve") (h 3000) "2zzzzzzzzzzzz" none 1 ++ "\n")
  o := o ++ [← expectData "an actor-less foreign claim above the own claim contests (superseded)"
      ["show", "tl-" ++ id3b, "--dir", dirC3b]
      (fun j => jStr j "status" == some "open"
        && (jGet j "assignee").isNone
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- Cell 4 (the variant a close-based fix could not catch) — contested + own
  -- REOPEN: the reopen clears the assignee at a higher OWN stamp, so the
  -- clear-arm would fire and mask the lost race. The contest scan closes it:
  -- dave's claim is still above the surfaced own claim → superseded.
  let id4 := "aaaabbbbcccc0004"
  let (dirC4, _) ← craftScenario "c4"
    (fun h stem => craftLine (.create id4 { title := some "LostThenSelfReopened" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id4 "carol") (h 2000) stem (some "carol") 2 ++ "\n"
     ++ craftLine (.reopen id4) (h 4000) stem (some "carol") 3 ++ "\n")
    (fun h _ => foreignLine (.claim id4 "dave") (h 3000) "2zzzzzzzzzzzz" "dave" ++ "\n")
  o := o ++ [← expectData "contested + own reopen (assignee cleared by own) still superseded"
      ["show", "tl-" ++ id4, "--dir", dirC4]
      (fun j => jStr j "status" == some "open"
        && (jGet j "assignee").isNone
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- Cell 4b (the masking variant the claim-only contest scan missed) — a
  -- foreign CLOSE, not a foreign claim, buried under the claimant's own reopen:
  -- t1 carol claim, t2 dave close (foreign, status→done), t3 carol reopen
  -- (status→open + assignee clear, both carol-authored). After t3 both winning
  -- registers are carol's, and NO foreign *claim* exists above the own claim —
  -- so the old scan (claim ops only) read `ended`, masking dave's close. The
  -- extended scan matches any foreign status/assignee write (close included)
  -- above the own claim → superseded.
  let id4b := "aaaabbbbccc0004b"
  let (dirC4b, _) ← craftScenario "c4b"
    (fun h stem => craftLine (.create id4b { title := some "LostToCloseThenReopened" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id4b "carol") (h 2000) stem (some "carol") 2 ++ "\n"
     ++ craftLine (.reopen id4b) (h 4000) stem (some "carol") 3 ++ "\n")
    (fun h _ => foreignLine (.close id4b .Done) (h 3000) "2zzzzzzzzzzzz" "dave" ++ "\n")
  o := o ++ [← expectData "a foreign close buried under the claimant's own reopen still reads superseded"
      ["show", "tl-" ++ id4b, "--dir", dirC4b]
      (fun j => jStr j "status" == some "open"
        && (jGet j "assignee").isNone
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- Cell 4c (the twin, isolating the `.reopen` contest arm) — a foreign REOPEN
  -- buried under the claimant's own reopen: t1 carol claim, t2 dave (foreign)
  -- reopen, t3 carol reopen. After t3 the status winner and the assignee clear
  -- are both carol's, and there is NO foreign claim OR close above the own
  -- claim — only dave's foreign *reopen*. So ONLY the `.reopen` arm flags the
  -- contest; drop `.reopen` from the match and this masks back to `ended`.
  let id4c := "aaaabbbbccc0004c"
  let (dirC4c, _) ← craftScenario "c4c"
    (fun h stem => craftLine (.create id4c { title := some "LostToReopenThenReopened" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id4c "carol") (h 2000) stem (some "carol") 2 ++ "\n"
     ++ craftLine (.reopen id4c) (h 4000) stem (some "carol") 3 ++ "\n")
    (fun h _ => foreignLine (.reopen id4c) (h 3000) "2zzzzzzzzzzzz" "dave" ++ "\n")
  o := o ++ [← expectData "a foreign reopen buried under the claimant's own reopen still reads superseded"
      ["show", "tl-" ++ id4c, "--dir", dirC4c]
      (fun j => jStr j "status" == some "open"
        && (jGet j "assignee").isNone
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- Cell 5 — foreign reopen-clear: a foreign reopen clears the assignee at a
  -- higher stamp. The clear-arm asks who authored it: dave, not carol → the
  -- assignee is not held → superseded.
  let id5 := "aaaabbbbcccc0005"
  let (dirC5, _) ← craftScenario "c5"
    (fun h stem => craftLine (.create id5 { title := some "ForeignReopenClear" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id5 "carol") (h 2000) stem (some "carol") 2 ++ "\n")
    (fun h _ => foreignLine (.reopen id5) (h 3000) "2zzzzzzzzzzzz" "dave" ++ "\n")
  o := o ++ [← expectData "foreign reopen-clear of the assignee reads superseded"
      ["show", "tl-" ++ id5, "--dir", dirC5]
      (fun j => jStr j "status" == some "open"
        && (jGet j "assignee").isNone
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- shared replica, two actors: alice claims, bob closes with --actor bob.
  -- The winning status write is this replica's — but not the CLAIMANT's: the
  -- envelope actor distinguishes them (provenance), so alice's view reads
  -- superseded, not "her own" history.
  let dirSH ← freshDir
  let tgtSH ← mkIssue dirSH "SharedReplica"
  let _ ← run' ["claim", "tl-" ++ tgtSH, "--dir", dirSH, "--actor", "alice"]
  let _ ← run' ["close", "tl-" ++ tgtSH, "--dir", dirSH, "--as", "done", "--actor", "bob"]
  o := o ++ [← expectData "another actor's close on the same replica reads superseded, not ended"
      ["show", "tl-" ++ tgtSH, "--dir", dirSH]
      (fun j => jStr j "status" == some "done"
        && jStr j "assignee" == some "alice"
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- Cell 7 — actor-less OWN close: the close carries no envelope actor (the
  -- ADR-0008 lenient decode reads none), so it is NOT attributable to the
  -- claimant. Authorship is the envelope actor only (replica is not proof —
  -- the shared-replica footgun), so `ended` cannot be granted → superseded,
  -- the honest "we can't prove it was you; inspect" reading. Cells 1/2 (own
  -- close/reopen that DO carry the actor, the TL_ACTOR convention) stay ended.
  let id7 := "aaaabbbbcccc0007"
  let (dirC7, _) ← craftScenario "c7"
    (fun h stem => craftLine (.create id7 { title := some "ActorlessOwnClose" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id7 "carol") (h 2000) stem (some "carol") 2 ++ "\n"
     ++ craftLine (.close id7 .Done) (h 3000) stem none 3 ++ "\n")
  o := o ++ [← expectData "an actor-less own close is not attributable ⇒ superseded (not ended)"
      ["show", "tl-" ++ id7, "--dir", dirC7]
      (fun j => jStr j "status" == some "done"
        && jStr j "assignee" == some "carol"
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "superseded")]
  -- Cell 8 — cross-replica same-actor re-claim: carol claims on this replica,
  -- then reopens and re-claims from replica B (a foreign segment, same actor).
  -- After convergence her current claim holds both registers at one stamp →
  -- won (a same-actor re-claim is never a foreign contest).
  let id8 := "aaaabbbbcccc0008"
  let (dirC8, _) ← craftScenario "c8"
    (fun h stem => craftLine (.create id8 { title := some "ReclaimedElsewhere" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id8 "carol") (h 2000) stem (some "carol") 2 ++ "\n")
    (fun h _ => foreignLine (.reopen id8) (h 3000) "2zzzzzzzzzzzz" "carol" 1 ++ "\n"
     ++ foreignLine (.claim id8 "carol") (h 4000) "2zzzzzzzzzzzz" "carol" 2 ++ "\n")
  o := o ++ [← expectData "the same actor's cross-replica re-claim still reads won"
      ["show", "tl-" ++ id8, "--dir", dirC8]
      (fun j => jStr j "assignee" == some "carol"
        && jStr j "status" == some "in_progress"
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "won")]
  -- Cell 8b — the claimant's own close over that same-actor re-claim: the
  -- re-claim (same actor) is not a foreign contest, so the ended reading holds
  -- across replicas.
  let id8b := "aaaabbbbccc0008b"
  let (dirC8b, _) ← craftScenario "c8b"
    (fun h stem => craftLine (.create id8b { title := some "ReclaimedThenSelfClosed" }) (h 1000) stem (some "carol") 1 ++ "\n"
     ++ craftLine (.claim id8b "carol") (h 2000) stem (some "carol") 2 ++ "\n"
     ++ craftLine (.close id8b .Done) (h 5000) stem (some "carol") 3 ++ "\n")
    (fun h _ => foreignLine (.reopen id8b) (h 3000) "2zzzzzzzzzzzz" "carol" 1 ++ "\n"
     ++ foreignLine (.claim id8b "carol") (h 4000) "2zzzzzzzzzzzz" "carol" 2 ++ "\n")
  o := o ++ [← expectData "own close over the same actor's re-claim reads ended"
      ["show", "tl-" ++ id8b, "--dir", dirC8b]
      (fun j => jStr j "status" == some "done"
        && ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "ended")]
  -- nil case (parity, both directions): an issue with NO own claim history
  -- renders neither a JSON claim block nor a human `claim:` line.
  let dirNil ← freshDir
  let tgtNil ← mkIssue dirNil "NeverClaimed"
  o := o ++ [← expectData "no claim history ⇒ no JSON claim block"
      ["show", "tl-" ++ tgtNil, "--dir", dirNil]
      (fun j => (jGet j "claim").isNone)]
  match ← run' ["show", "tl-" ++ tgtNil, "--dir", dirNil] with
  | .error e => o := o ++ [check "no claim history ⇒ no human claim line" false e.message]
  | .ok out => o := o ++
      [check "no claim history ⇒ no human 'claim:' line"
        ((out.human.splitOn "claim:").length == 1) out.human]
  -- authorship helper (unit): the envelope-actor-ONLY model. Present with the
  -- claimant's actor ⇒ own; present but actor-LESS ⇒ NOT own even on the own
  -- replica (unattributable — the shared-replica footgun, not the replica-id);
  -- present with a foreign actor ⇒ not own; absent origin (compaction) ⇒ not
  -- own. The replica field of the stamp is deliberately not consulted.
  let mkOpU : Nat → Nat → Nat → Option String → ParsedOp := fun hlc rep nonce actor =>
    { v := supportedVersion, op := .close "aaaabbbbccccdddd" .Done, stamp := ⟨hlc, rep, nonce⟩, actor }
  let ownU := 7
  let opsU := [mkOpU 100 ownU 1 (some "carol"), mkOpU 200 ownU 2 none, mkOpU 300 5 3 (some "dave")]
  o := o ++
    [check "authorship: present with the claimant's actor ⇒ own"
      (stampAuthoredByOwn opsU "carol" ⟨100, ownU, 1⟩ == true) "",
     check "authorship: present but actor-less (even on own replica) ⇒ NOT own"
      (stampAuthoredByOwn opsU "carol" ⟨200, ownU, 2⟩ == false) "",
     check "authorship: present with a foreign actor ⇒ not own"
      (stampAuthoredByOwn opsU "carol" ⟨300, 5, 3⟩ == false) "",
     check "authorship: absent origin (compaction) ⇒ conservatively not own"
      (stampAuthoredByOwn opsU "carol" ⟨999, ownU, 9⟩ == false) "",
     check "opAuthoredByOwn: envelope actor matches ⇒ own"
      (opAuthoredByOwn "carol" (mkOpU 1 ownU 1 (some "carol")) == true) "",
     check "opAuthoredByOwn: actor-less op ⇒ not own"
      (opAuthoredByOwn "carol" (mkOpU 1 ownU 1 none) == false) ""]
  -- exhaustive enum pin: across the scenario dirs above, the outcome value
  -- set is exactly {won, ended, superseded} — a fourth value or a typo'd
  -- branch cannot ship silently.
  let mut outcomes : List String := []
  for (d, t) in [(dirSC, tgtSC), (dirC3, id3), (dirC7, id7), (dirC8, id8)] do
    match ← run' ["show", "tl-" ++ t, "--dir", d] with
    | .ok out => outcomes := outcomes ++ ((jGet out.data "claim").bind (fun c => jStr c "outcome")).toList
    | .error _ => pure ()
  let allowed := ["won", "ended", "superseded"]
  o := o ++ [check "claim outcome enum is exactly {won, ended, superseded}"
    (outcomes.length == 4 && outcomes.all allowed.contains && allowed.all outcomes.contains)
    (String.intercalate "," outcomes)]
  -- partialClaimMessage rows (unit — reaching the rarer status winners through
  -- the command needs a mid-command concurrent fold): every status wording is
  -- self-consistent; the in_progress winner never yields the contradictory
  -- "in_progress, not in_progress" and drops the reopen/re-claim remedy
  for st in [Status.Open, Status.InProgress, Status.Done, Status.Cancelled] do
    let msg := partialClaimMessage "aaaabbbbccccdd77" "carol" st
    let base := (msg.splitOn "superseded").length == 2
      && (msg.splitOn "still holds the assignee").length == 2
    let shaped :=
      if st == Status.InProgress then
        (msg.splitOn "not in_progress").length == 1
          && (msg.splitOn "already in_progress").length == 2
      else
        (msg.splitOn s!"{statusWire st}, not in_progress").length == 2
    o := o ++ [check s!"partial-claim wording is self-consistent for status {statusWire st}"
      (base && shaped) msg]
  -- reopen clears the assignee (ADR-0013): a claimed-then-reopened issue is Open
  -- AND unassigned (the prior claim ended with the close the reopen reverses).
  -- omit-empty ⇒ the assignee field is absent once cleared.
  let dirRC ← freshDir
  let tgtRC ← mkIssue dirRC "ClaimedThenReopened"
  let baseRC ← nowMs
  let segRC := foreignLine (.claim tgtRC "frank") ((baseRC + 20000) * 2 ^ 16) "2zzzzzzzzzzzz" "frank" 1 ++ "\n"
            ++ foreignLine (.reopen tgtRC) ((baseRC + 40000) * 2 ^ 16) "2zzzzzzzzzzzz" "frank" 2 ++ "\n"
  IO.FS.writeFile (System.FilePath.mk dirRC / "log" / "2zzzzzzzzzzzz.jsonl") segRC
  o := o ++ [← expectData "reopen clears the assignee: a reopened claimed issue is Open and unassigned"
      ["show", "tl-" ++ tgtRC, "--dir", dirRC, "--json"]
      (fun j => jStr j "status" == some "open" && (jGet j "assignee").isNone)]
  -- open+assigned IS reachable by an LWW race (NOT "unreachable by construction"):
  -- `status` and `assignee` are independent registers, so a `claim` stamped BELOW
  -- its `create` (clock skew / a crafted segment) loses the status LWW (the higher
  -- create wins status=open) but wins the assignee LWW. The value-equality reopen
  -- guard is genuinely needed: it fires on this open-but-assigned state (not a
  -- no-op) and restores open+unassigned.
  let dirLww ← freshDir
  IO.FS.createDirAll (System.FilePath.mk dirLww / "log")
  let lwwId := "aaaabbbbcccceeee"
  IO.FS.writeFile (System.FilePath.mk dirLww / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create lwwId { title := some "skewed" }) 4000 "2zzzzzzzzzzzz" "eve" 2 ++ "\n"
     ++ foreignLine (.claim lwwId "alice") 2000 "2zzzzzzzzzzzz" "eve" 1 ++ "\n")
  o := o ++ [← expectData "open+assigned is reachable by an LWW race (claim stamped below create)"
      ["show", "tl-" ++ lwwId, "--dir", dirLww, "--json"]
      (fun j => jStr j "status" == some "open" && jStr j "assignee" == some "alice")]
  let _ ← run' ["reopen", "tl-" ++ lwwId, "--dir", dirLww, "--actor", "dev"]
  o := o ++ [← expectData "reopen (value-equality guard) restores open+unassigned from the LWW open+assigned"
      ["show", "tl-" ++ lwwId, "--dir", dirLww, "--json"]
      (fun j => jStr j "status" == some "open" && (jGet j "assignee").isNone)]
  -- doctor survives store damage as a failing check
  let dir4 ← freshDir
  let _ ← mkIssue dir4 "Healthy"
  let log4 := System.FilePath.mk dir4 / "log"
  let segs4 ← log4.readDir
  for ent in segs4 do
    IO.FS.removeFile ent.path
    let out ← IO.Process.output { cmd := "ln", args := #["-s", "/nonexistent", ent.path.toString] }
    unless out.exitCode == 0 do throw (IO.userError "ln failed")
  o := o ++
    [← expectData "doctor reports a symlinked segment as a failing check"
      ["doctor", "--dir", dir4]
      (fun j => jBool j "healthy" == some false
        && (jArr j "checks").any (fun c =>
             jStr c "name" == some "log" && jStr c "status" == some "fail"))]
  return o

/-- The ADR-0017 §8 description precedence on `create`. The stdin leg needs
    a real process boundary (a pipe), so those rows spawn the binary via
    `sh -c`. -/
def cliDescriptionTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  o := o ++
    [← expectData "create --description sets the body"
      ["create", "Titled", "--dir", dir, "--actor", "t",
       "--description", "line one\nline two"]
      (fun j => jStr j "description" == some "line one\nline two"),
     -- a trailing `-` and `--description <text>` name two body sources: a usage
     -- conflict, caught before any IO (so it never reaches stdin)
     ← expectErr "a trailing - with --description <text> is a usage conflict"
       ["create", "X", "--dir", dir, "--actor", "t", "--description", "text", "-"] .usage]
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  unless ← exe.pathExists do
    return o ++ [{ name := "binary present for stdin rows", passed := false,
                   msg := "run `lake build` first" }]
  let sh (script : String) : IO IO.Process.Output :=
    IO.Process.output { cmd := "sh", args := #["-c", script] }
  let q (s : String) : String := "'" ++ s ++ "'"
  let hasDesc (out body : String) : Bool := (out.splitOn s!"\"description\":\"{body}\"").length == 2
  let noDesc (out : String) : Bool := (out.splitOn "\"description\"").length == 1
  -- ADR-0017 §8: without the `-` sentinel, stdin is not
  -- read — the body stays absent even with data on the pipe. The regression
  -- guard for the hang: an unrequested stdin is never consumed.
  let nodash ← sh s!"printf 'from\nstdin' | {q exe.toString} create NoDash --dir {q dir} --actor t --json"
  o := o ++ [check "no sentinel: piped stdin is NOT read (body absent)" (noDesc nodash.stdout) nodash.stdout]
  -- `--description -` reads the body from stdin
  let viaFlag ← sh s!"printf 'from\nstdin' | {q exe.toString} create ViaFlag --dir {q dir} --actor t --description - --json"
  o := o ++ [check "--description - reads the body from stdin" (hasDesc viaFlag.stdout "from\\nstdin") viaFlag.stdout]
  -- a trailing `-` reads the body from stdin (same request as --description -)
  let viaDash ← sh s!"printf 'from\nstdin' | {q exe.toString} create ViaDash --dir {q dir} --actor t --json -"
  o := o ++ [check "a trailing - reads the body from stdin" (hasDesc viaDash.stdout "from\\nstdin") viaDash.stdout]
  -- `--description <text>` is the literal body; stdin is left untouched
  let lit ← sh s!"printf 'ignored' | {q exe.toString} create Lit --dir {q dir} --actor t --description flagged --json"
  o := o ++ [check "--description <text> is the body; stdin untouched" (hasDesc lit.stdout "flagged") lit.stdout]
  -- `-` with empty stdin leaves the description absent
  let emptyDash ← sh s!": | {q exe.toString} create EmptyDash --dir {q dir} --actor t --json -"
  o := o ++ [check "- with empty stdin leaves the body absent" (noDesc emptyDash.stdout) emptyDash.stdout]
  -- the hang guard: a held-open, non-EOF stdin without `-` must not block — tl
  -- returns promptly without reading it. On a regression it would block until
  -- the 5s holder closes the write end; the timing bound catches that.
  let fifo := s!"{dir}-holdpipe"
  let t0 ← IO.monoMsNow
  let held ← sh s!"mkfifo {q fifo}; sleep 5 > {q fifo} 2>/dev/null & {q exe.toString} create Held --dir {q dir} --actor t --json < {q fifo}; rm -f {q fifo}"
  let elapsed := (← IO.monoMsNow) - t0
  o := o ++
    [check s!"held-open non-EOF stdin without - does not block ({elapsed}ms)"
      (held.exitCode == 0 && noDesc held.stdout && elapsed < 3000)
      s!"exit={held.exitCode} elapsed={elapsed}ms out={held.stdout}"]
  return o

/-- Description replacement through the public binary, including failure before
    any combined-field write and explicit input with an inherited open pipe. -/
def cliUpdateDescriptionTests : IO (List Outcome) := do
  let dir ← freshDir
  let id := "tl-" ++ (← mkIssue dir "Original" ["--description", "original body"])
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  let scratch ← IO.FS.createTempDir
  try
    let q (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"
    let base := [exe.toString, "update", id, "--dir", dir, "--actor", "tester"]
    let command (flags : List String) := String.intercalate " " ((base ++ flags).map q)
    let sh (script : String) := IO.Process.output { cmd := "sh", args := #["-c", script] }
    let input := scratch / "input"
    let invoke (flags : List String) (source : System.FilePath) :=
      sh s!"{command flags} < {q source.toString}"
    let showData : IO Json := do
      match ← run' ["show", id, "--dir", dir] with
      | .ok out => pure out.data
      | .error e => throw (IO.userError e.message)
    let logBytes : IO (Array (String × ByteArray)) := do
      let entries ← (System.FilePath.mk dir / "log").readDir
      entries.mapM fun entry => do
        return (entry.fileName, ← IO.FS.readBinFile entry.path)
    let mut rows : List Outcome := []
    for json in [true, false] do
      let mode := if json then ["--json"] else ["--plain"]
      for (name, body, expected) in [
          ("multiline Unicode", "first λ\nsecond ✓\n", "first λ\nsecond ✓"),
          ("no final newline", "body", "body"),
          ("two final newlines", "body\n\n", "body\n"),
          ("empty clears", "", ""),
          ("newline clears", "\n", ""),
          ("whitespace preserved", " \t\n", " \t"),
          ("literal dash via stdin", "-", "-")] do
        let _ ← run' ["update", id, "--dir", dir, "--description", "old value"]
        IO.FS.writeFile input body
        let result ← if name == "multiline Unicode" then
            sh s!"cat {q input.toString} | {command (["--description", "-"] ++ mode)}"
          else invoke (["--description", "-"] ++ mode) input
        let after ← showData
        rows := rows ++ [
          checkEq s!"update stdin {name} (json={json}): exit" result.exitCode 0,
          checkEq s!"update stdin {name} (json={json}): stored body"
            (jStr after "description") (some expected),
          check s!"update stdin {name} (json={json}): output"
            (if json then
              ((Json.parse result.stdout).toOption.bind (fun j => jGet j "data") |>.bind
                (fun j => jStr j "description")) == some expected
             else result.stdout.contains "Updated") result.stdout]
      -- Directory input fails on read; invalid UTF-8 fails after bytes arrive.
      IO.FS.writeBinFile input ("partial body".toUTF8 ++ ByteArray.mk #[255])
      for (name, source) in [("read failure", scratch), ("invalid UTF-8", input)] do
        let before ← showData
        let beforeLog ← logBytes
        let result ← invoke (["--description", "-", "--title", "must not change",
          "--priority", "0", "--slug", "must-not-change"] ++ mode) source
        let after ← showData
        let diagnostic := if json then
          ((Json.parse result.stdout).toOption.bind (fun j => jGet j "error"))
        else none
        rows := rows ++ [
          checkEq s!"update stdin {name} (json={json}): error exit" result.exitCode 1,
          check s!"update stdin {name} (json={json}): error and remedy"
            (if json then diagnostic.any (fun e => jStr e "code" == some "internal" &&
              (jStr e "message").any (·.contains "supply readable text"))
             else result.stderr.contains "supply readable text") (result.stdout ++ result.stderr),
          checkEq s!"update stdin {name} (json={json}): all fields and timestamps unchanged"
            after.compress before.compress,
          check s!"update stdin {name} (json={json}): no log write"
            ((← logBytes) == beforeLog)]
    -- These requests must finish before the writer closes the pipe. A bounded
    -- fallback records expiration, so a regression fails instead of hanging.
    for (name, flags, expectedCode, expectedBody) in [
        ("literal", ["--description", "literal\nbody\n"], 0, "literal\nbody\n"),
        ("other field", ["--title", "Changed"], 0, "literal\nbody\n"),
        ("retired notes", ["--description", "-", "--notes", "old"], 2, "literal\nbody\n"),
        ("retired append", ["--description", "-", "--append-notes", "old"], 2, "literal\nbody\n"),
        ("invalid priority", ["--description", "-", "--priority", "bad"], 2, "literal\nbody\n")] do
      let fifo := scratch / "fifo"
      let release := scratch / "release"
      let expired := scratch / "expired"
      for path in [release, expired] do
        if ← path.pathExists then IO.FS.removeFile path
      let result ← sh s!"mkfifo {q fifo.toString}\n\
        (i=0; while [ ! -f {q release.toString} ]; do\n\
        i=$((i + 1)); if [ \"$i\" -ge 500 ]; then touch {q expired.toString}; break; fi\n\
        sleep 0.01; done) > {q fifo.toString} 2>/dev/null &\n\
        holder=$!\n{command (flags ++ ["--json"])} < {q fifo.toString}\n\
        result=$?\ntouch {q release.toString}\nwait \"$holder\"\n\
        rm -f {q fifo.toString}\nexit \"$result\""
      rows := rows ++ [
        checkEq s!"update {name}: status before stdin EOF" result.exitCode expectedCode,
        check s!"update {name}: finishes without requesting stdin" (!(← expired.pathExists)),
        checkEq s!"update {name}: description" (jStr (← showData) "description") (some expectedBody)]
    return rows
  finally IO.FS.removeDirAll scratch

/-- The consistency batch: stamp-ordered provenance ties, mode-scoped
    `--of`, segment-owner validation, junk stems, hardened enumeration. (The
    ownership *refusal* itself needs a second uid and stays untestable here;
    its mechanism rides every open via the shim walk.) -/
def cliConsistencyTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  -- --of is mode-scoped: only --as duplicate
  let x ← mkIssue dir "OfGuard"
  o := o ++ [← expectErr "--of without --as duplicate is usage"
    ["close", "tl-" ++ x, "--dir", dir, "--as", "done", "--of", "tl-" ++ x] .usage]
  -- same-HLC cross-replica lifecycle ties: the projection must agree with
  -- the LWW state in both directions (the bare-hlc comparison bug class)
  let a ← mkIssue dir "TieA"
  let b ← mkIssue dir "TieB"
  let c ← mkIssue dir "ClaimWins"
  let d ← mkIssue dir "NonClaimStatusWins"
  -- later than the local creates, within the skew window (ADR-0007)
  let h := ((← nowMs) + 60000) * 2 ^ 16
  let log := System.FilePath.mk dir / "log"
  IO.FS.writeFile (log / "1zzzzzzzzzzzz.jsonl")
    (foreignLine (.close a .Done) h "1zzzzzzzzzzzz" "eve" 1 ++ "\n"
      ++ foreignLine (.reopen b) h "1zzzzzzzzzzzz" "eve" 2 ++ "\n"
      ++ foreignLine (.close c .Done) h "1zzzzzzzzzzzz" "eve" 3 ++ "\n"
      ++ foreignLine (.claim d "eve") h "1zzzzzzzzzzzz" "eve" 4 ++ "\n")
  IO.FS.writeFile (log / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.reopen a) h "2zzzzzzzzzzzz" "mallory" 1 ++ "\n"
      ++ foreignLine (.close b .Done) h "2zzzzzzzzzzzz" "mallory" 2 ++ "\n"
      ++ foreignLine (.claim c "mallory") h "2zzzzzzzzzzzz" "mallory" 3 ++ "\n"
      ++ foreignLine (.create d { status := some .InProgress }) h "2zzzzzzzzzzzz" "mallory" 4 ++ "\n")
  o := o ++
    [← expectData "same-hlc reopen wins by stamp order: open, no closedAt"
      ["show", "tl-" ++ a, "--dir", dir]
      (fun j => jStr j "status" == some "open" && (jStr j "closedAt").isNone),
     ← expectData "same-hlc close wins by stamp order: done, closedAt present"
      ["show", "tl-" ++ b, "--dir", dir]
      (fun j => jStr j "status" == some "done" && (jStr j "closedAt").isSome),
     ← expectData "a merged claim supersedes the earlier close timestamp"
      ["show", "tl-" ++ c, "--dir", dir]
      (fun j => jStr j "status" == some "in_progress" && (jStr j "closedAt").isNone
        && (jStr j "claimedAt").isSome),
     ← expectData "a winning in-progress create clears the earlier claim timestamp"
      ["show", "tl-" ++ d, "--dir", dir]
      (fun j => jStr j "status" == some "in_progress" && (jStr j "claimedAt").isNone)]
  -- a record stamped by another replica refuses its segment
  let dir2 ← freshDir
  let _ ← mkIssue dir2 "Mine"
  IO.FS.writeFile (System.FilePath.mk dir2 / "log" / "1zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbccccdddd" { title := some "smuggled" }) 99
       "2zzzzzzzzzzzz" "eve" ++ "\n")
  o := o ++
    [← expectData "a mis-assembled segment (wrong stamp replica) is refused"
      ["list", "--dir", dir2, "--limit", "0"]
      (fun j => jNat j "count" == some 1)]
  -- junk .jsonl stems are disclosed and never folded
  IO.FS.writeFile (System.FilePath.mk dir2 / "log" / "not-a-replica.jsonl") "GARBAGE\n"
  let junkRes ← run' ["list", "--dir", dir2, "--limit", "0"]
  o := o ++ [match junkRes with
    | .ok out =>
      check "junk .jsonl stem is disclosed, not folded"
        (out.notes.any (fun n => (n.splitOn "not a replica segment").length > 1))
        (String.intercalate "|" out.notes)
    | .error e =>
      { name := "junk .jsonl stem is disclosed, not folded", passed := false,
        msg := e.message }]
  -- a symlinked log/ refuses the listing (not just the later per-file opens)
  let dir3 ← freshDir
  let _ ← mkIssue dir3 "X"
  let realLog ← IO.FS.createTempDir
  IO.FS.removeDirAll (System.FilePath.mk dir3 / "log")
  let ln ← IO.Process.output
    { cmd := "ln", args := #["-s", realLog.toString, dir3 ++ "/log"] }
  o := o ++
    [check "ln -s for the log-dir fixture" (ln.exitCode == 0) ln.stderr,
     ← expectErr "a symlinked log/ refuses the listing" ["list", "--dir", dir3]
       .unsafePath]
  return o

/-- The xhigh-review batch: clock monotonicity vs a stale/zeroed clock,
    init not zeroing an existing clock, strict argv, TL_DIR-init, ceiling
    realpath, error-message sanitization, and the meta-key collision. -/
def cliReviewBatchTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let esc := String.singleton (Char.ofNat 0x1b)
  -- (1) a stale present clock is floored by the own-segment max: craft an own
  -- segment with a high HLC, set the clock file far below it, then a write
  -- must mint above the own max (no own-replica LWW regression).
  let dir ← freshDir
  -- the project's own replica id, so the crafted segment counts as own
  let realReplica := (← IO.FS.readFile (System.FilePath.mk dir / "local" / "replica")).trimAscii.toString
  let high := 0x0000700000000000
  IO.FS.createDirAll (System.FilePath.mk dir / "log")
  IO.FS.writeFile (System.FilePath.mk dir / "log" / (realReplica ++ ".jsonl"))
    (foreignLine (.create "aaaabbbbccccdddd" { title := some "old" }) high realReplica "t" ++ "\n")
  IO.FS.writeFile (System.FilePath.mk dir / "local" / "clock") "0000000000000001\n"
  o := o ++
    [← expectData "a stale clock is floored by the own-segment max (no regression)"
      ["create", "new", "--dir", dir, "--actor", "t"]
      (fun j => ((jStr j "createdAt").isSome))]
  -- read it back: the new create's stamp must exceed the old high HLC, i.e.
  -- the issue materializes (folded above) — verify via list count = 2
  o := o ++
    [← expectData "the stale-clock write folded (monotonic over own segment)"
      ["list", "--dir", dir, "--limit", "0"]
      (fun j => jNat j "count" == some 2)]
  -- (2) init must not zero an existing clock on partial-init completion
  let dir2 ← freshDir
  IO.FS.writeFile (System.FilePath.mk dir2 / "local" / "clock") "0000700000000abc\n"
  IO.FS.removeFile (System.FilePath.mk dir2 / "local" / "replica")
  let _ ← run' ["init", "--dir", dir2]
  let clockAfter := (← IO.FS.readFile (System.FilePath.mk dir2 / "local" / "clock")).trimAscii.toString
  o := o ++
    [check "init completes a partial .tl without zeroing an existing clock"
      (clockAfter == "0000700000000abc") clockAfter]
  -- (3) strict argv — surplus positionals and duplicate single-value flags
  let dir3 ← freshDir
  let x ← mkIssue dir3 "Strict"
  o := o ++
    [← expectErr "surplus positional is usage" ["close", "tl-" ++ x, "extra", "--dir", dir3, "--as", "done"] .usage,
     ← expectErr "ready with a positional is usage" ["ready", "extra", "--dir", dir3] .usage,
     ← expectErr "duplicate single-value flag is usage"
       ["update", "tl-" ++ x, "--dir", dir3, "--title", "a", "--title", "b"] .usage,
     ← expectData "create's repeatable edge flags are NOT rejected"
       ["create", "child", "--dir", dir3, "--blocked-by", "tl-" ++ x, "--blocked-by", "tl-" ++ x, "--actor", "t"]
       (fun j => (jArr j "dependencies").length ≥ 1)]
  -- (7) meta-key collision: two keys differing only in a control char both
  -- survive the --json projection (no silent mkObj collapse)
  let dir4 ← freshDir
  let m ← mkIssue dir4 "Meta"
  let k1 := "k" ++ String.singleton (Char.ofNat 1)
  let k2 := "k" ++ String.singleton (Char.ofNat 2)
  let realReplica4 := (← IO.FS.readFile (System.FilePath.mk dir4 / "local" / "replica")).trimAscii.toString
  let metaSeg := System.FilePath.mk dir4 / "log" / (realReplica4 ++ ".jsonl")
  -- append the two metaSet ops to the own segment (mkIssue already wrote the
  -- create there — overwriting would delete the issue)
  let prev ← IO.FS.readFile metaSeg
  IO.FS.writeFile metaSeg
    (prev ++ foreignLine (.metaSet m k1 (some "v1")) 0x100 realReplica4 "t" 3 ++ "\n"
      ++ foreignLine (.metaSet m k2 (some "v2")) 0x101 realReplica4 "t" 4 ++ "\n")
  o := o ++
    [← (do
       -- the own segment now has the meta ops; show --json must keep both keys
       match ← run' ["show", "tl-" ++ m, "--dir", dir4] with
       | .ok out =>
         let metaCount := match jGet out.data "meta" with
           | some (Json.obj kvs) => kvs.toArray.size
           | _ => 0
         pure (check "two control-char meta keys both survive the projection"
           (metaCount == 2) s!"meta member count {metaCount}")
       | .error e => pure { name := "meta keys both survive", passed := false, msg := e.message })]
  -- (#12) a close that loses LWW to a later foreign write echoes
  -- consistently: status not closed and unblocked empty (no "Closed" lie)
  let dir5 ← freshDir
  let blkr ← mkIssue dir5 "blocker"
  let _ ← mkIssue dir5 "dependent" ["--blocked-by", "tl-" ++ blkr]
  -- a foreign segment reopens the blocker at a far-future stamp
  let realReplica5 := (← IO.FS.readFile (System.FilePath.mk dir5 / "local" / "replica")).trimAscii.toString
  let _ := realReplica5
  -- the reopen is later than the local close, within the skew window (ADR-0007)
  let reopenHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dir5 / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create blkr { title := some "blocker" }) 0x10 "2zzzzzzzzzzzz" "eve" 1 ++ "\n"
      ++ foreignLine (.reopen blkr) reopenHlc "2zzzzzzzzzzzz" "eve" 2 ++ "\n")
  o := o ++
    [← expectData "a superseded close echoes consistently (not closed, nothing freed)"
      ["close", "tl-" ++ blkr, "--dir", dir5, "--as", "done", "--actor", "t"]
      (fun j => jStr j "status" != some "done" && (jArr j "unblocked").isEmpty
        && (jGet j "close").bind (fun c => jStr c "outcome") == some "superseded")]
  -- the human line for the not-closed supersession also carries the outcome
  match ← run' ["close", "tl-" ++ blkr, "--dir", dir5, "--as", "done", "--actor", "t"] with
  | .error e => o := o ++ [check "not-closed superseded close reachable" false e.message]
  | .ok out => o := o ++
      [check "not-closed superseded close discloses supersession in the human line"
        ((out.human.splitOn "superseded").length == 2) out.human]
  -- close-side mirror of the claim work: a foreign close with a DIFFERENT
  -- resolution outstamps the local write. The issue IS terminal, so the old
  -- terminality-only check printed "Closed … as done" with the LOSING
  -- resolution. Value-based outcome: it is closed as CANCELLED (the winner),
  -- so `won` would be a lie — human discloses supersession, JSON close.outcome
  -- is superseded and close.resolution names the winner (parity).
  let dirCR ← freshDir
  let tgtCR ← mkIssue dirCR "ContestedResolution"
  let crHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dirCR / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.close tgtCR .Cancelled) crHlc "2zzzzzzzzzzzz" "eve" ++ "\n")
  match ← run' ["close", "tl-" ++ tgtCR, "--dir", dirCR, "--as", "done", "--actor", "t"] with
  | .error e => o := o ++ [check "different-resolution superseded close reachable" false s!"unexpected: {e.message}"]
  | .ok out =>
    let outc := (jGet out.data "close").bind (fun c => jStr c "outcome")
    let heldRes := (jGet out.data "close").bind (fun c => jStr c "resolution")
    o := o ++
      [check "different-resolution close is terminal (the write did land)"
        (jStr out.data "status" == some "cancelled") out.data.compress,
       check "different-resolution close reports superseded in JSON (value-based, not terminality)"
        (outc == some "superseded") s!"outcome={outc}",
       check "close.resolution names the winner (cancelled), not the requested (done)"
        (heldRes == some "cancelled") s!"resolution={heldRes}",
       check "top-level closeResolution agrees with the close block (no self-contradiction)"
        (jStr out.data "closeResolution" == some "cancelled") out.data.compress,
       check "different-resolution close discloses supersession in the human line"
        ((out.human.splitOn "superseded").length == 2
         && (out.human.splitOn "closed as cancelled").length == 2) out.human]
  -- a clean close (no contention) still reports won with the requested resolution
  let dirCW ← freshDir
  let tgtCW ← mkIssue dirCW "CleanClose"
  o := o ++ [← expectData "a clean close reports won with the requested resolution"
      ["close", "tl-" ++ tgtCW, "--dir", dirCW, "--as", "cancelled", "--actor", "t"]
      (fun j => jStr j "status" == some "cancelled"
        && (jGet j "close").bind (fun c => jStr c "outcome") == some "won"
        && (jGet j "close").bind (fun c => jStr c "resolution") == some "cancelled")]
  for (dir, id, expected, status) in [(dirCR, tgtCR, "superseded", "cancelled"),
      (dirCW, tgtCW, "won", "open")] do
    match ← run' ["reopen", "tl-" ++ id, "--dir", dir] with
    | .error e => o := o ++ [check "reopen returned an outcome" false e.message]
    | .ok out =>
      let block := jGet out.data "reopen"
      o := o ++ [check s!"reopen reports {expected} and the folded status"
        (block.bind (jStr · "outcome") == some expected && block.bind (jStr · "status") == some status
          && jStr out.data "status" == some status
          && (if expected == "won" then out.human.startsWith "Reopened"
              else out.human.contains "superseded" && out.human.contains status)) out.data.compress]
  -- --as duplicate, same resolution but a DIFFERENT canonical won: the
  -- resolution register matches (duplicate), so only the duplicate-target
  -- check flips this to superseded. The human line names the TARGET (never
  -- "duplicate, not duplicate"), and close.outcome is superseded.
  let dirDup ← freshDir
  let tgtDup ← mkIssue dirDup "DupContested"
  let can1 ← mkIssue dirDup "Canonical1"
  let can2 ← mkIssue dirDup "Canonical2"
  let dupHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dirDup / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.close tgtDup .Duplicate) dupHlc "2zzzzzzzzzzzz" "eve" 1 ++ "\n"
     ++ foreignLine (.metaSet tgtDup "duplicate-of" (some can2)) (dupHlc + 1) "2zzzzzzzzzzzz" "eve" 2 ++ "\n")
  match ← run' ["close", "tl-" ++ tgtDup, "--dir", dirDup, "--as", "duplicate", "--of", "tl-" ++ can1, "--actor", "t"] with
  | .error e => o := o ++ [check "duplicate-target-mismatch close reachable" false s!"unexpected: {e.message}"]
  | .ok out =>
    let outc := (jGet out.data "close").bind (fun c => jStr c "outcome")
    o := o ++
      [check "duplicate-target mismatch reports superseded (target check, not resolution)"
        (outc == some "superseded") s!"outcome={outc}",
       check "duplicate-target mismatch human line names the target, not 'duplicate, not duplicate'"
        ((out.human.splitOn "duplicate, not duplicate").length == 1
         && (out.human.splitOn "is a duplicate of").length == 2) out.human]
  -- the outcome gate (resWon) and the freed-set gate (terminality) are
  -- DECOUPLED: a superseded-but-TERMINAL close still genuinely frees its
  -- dependents. Scenario: Yd blocked-by td (both open, Yd else ready); a
  -- concurrent foreign `metaSet duplicate-of canB` wins the duplicate-of
  -- register at a higher HLC, but does NOT close td (td is open in the
  -- pre-state). The LOCAL `close --as duplicate --of canA` is what makes td
  -- terminal — so Yd is genuinely newly freed — while the winning duplicate-of
  -- is canB ≠ canA ⇒ outcome superseded. The close must report BOTH:
  -- outcome superseded AND unblocked = [Yd]. (Gating freed on resWon hides Yd.)
  let dirDec ← freshDir
  let td ← mkIssue dirDec "DecoupleTarget"
  let canA ← mkIssue dirDec "DecoupleCanonA"
  let canB ← mkIssue dirDec "DecoupleCanonB"
  let yd ← mkIssue dirDec "DecoupleDependent" ["--blocked-by", "tl-" ++ td]
  -- a foreign metaSet (NOT a close) wins the duplicate-of register — td stays
  -- open in the pre-state, so the local close is what discharges Yd
  let decHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dirDec / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.metaSet td "duplicate-of" (some canB)) decHlc "2zzzzzzzzzzzz" "eve" 1 ++ "\n")
  match ← run' ["close", "tl-" ++ td, "--dir", dirDec, "--as", "duplicate", "--of", "tl-" ++ canA, "--actor", "t"] with
  | .error e => o := o ++ [check "decoupled superseded-terminal close reachable" false s!"unexpected: {e.message}"]
  | .ok out =>
    let outc := (jGet out.data "close").bind (fun c => jStr c "outcome")
    let unb := (jArr out.data "unblocked").filterMap (fun x => match x with | Json.str s => some s | _ => none)
    o := o ++
      [check "superseded-terminal close still reports superseded (target lost)"
        (outc == some "superseded") s!"outcome={outc}",
       check "superseded-terminal close is genuinely terminal"
        (jStr out.data "status" == some "cancelled") out.data.compress,
       check "superseded-terminal close STILL reports the proved freed set (unblocked=[Yd])"
        (unb == ["tl-" ++ yd]) s!"unblocked={unb}"]
  -- and the freed set is empty only when terminality is LOST (foreign reopen):
  -- Ye blocked-by te; local close te; a foreign reopon outstamps it → te open
  -- again, nothing freed, outcome superseded.
  let dirLost ← freshDir
  let te ← mkIssue dirLost "LostTerminalTarget"
  let ye ← mkIssue dirLost "LostTerminalDependent" ["--blocked-by", "tl-" ++ te]
  let _ := ye
  let lostHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dirLost / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.reopen te) lostHlc "2zzzzzzzzzzzz" "eve" 1 ++ "\n")
  o := o ++ [← expectData "a close that LOST terminality (foreign reopen) frees nothing"
      ["close", "tl-" ++ te, "--dir", dirLost, "--as", "done", "--actor", "t"]
      (fun j => jStr j "status" == some "open"
        && (jArr j "unblocked").isEmpty
        && (jGet j "close").bind (fun c => jStr c "outcome") == some "superseded")]
  -- spawn rows: TL_DIR-init, ceiling realpath, error sanitization
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  unless ← exe.pathExists do return o
  let spawn (args : List String) (env : List (String × Option String) := [])
      (cwd : Option System.FilePath := none) : IO IO.Process.Output :=
    IO.Process.output { cmd := exe.toString, args := args.toArray, env := env.toArray, cwd }
  -- (4) TL_DIR is honored by init (the init+work-loop pair binds one dir)
  let root ← IO.FS.createTempDir
  let envState := (root / "state").toString
  let i1 ← spawn ["init", "--json"] [("TL_DIR", some envState)]
  let c1 ← spawn ["create", "x", "--json"] [("TL_DIR", some envState)]
  o := o ++
    [check "TL_DIR tl init initializes the env dir" (i1.exitCode == 0) i1.stdout,
     check "the following create binds the SAME TL_DIR dir" (c1.exitCode == 0) c1.stdout]
  -- (5) a logical (un-realpath'd) ceiling still stops discovery (macOS /var
  -- vs /private/var; the realpath canonicalization matches them)
  IO.FS.createDirAll (root / "proj" / "sub")
  let _ ← spawn ["init", "--dir", (root / "proj" / ".tl").toString]
  let ceiled ← spawn ["list", "--json"]
    [("TL_DIR", none), ("GIT_CEILING_DIRECTORIES", some (root / "proj").toString)]
    (some (root / "proj" / "sub"))
  o := o ++
    [check "a logical ceiling entry still stops discovery (realpath-matched)"
      (ceiled.exitCode == 3) ceiled.stdout]
  -- (6) a refused segment's error message is ANSI-stripped before surfacing
  let sdir ← spawn ["init", "--json"]
  let _ := sdir
  let sandbox ← IO.FS.createTempDir
  let _ ← spawn ["init", "--dir", (sandbox / ".tl").toString]
  let sreplica := (← IO.FS.readFile (sandbox / ".tl" / "local" / "replica")).trimAscii.toString
  -- own-segment damage carrying an ANSI escape in a malformed line
  IO.FS.createDirAll (sandbox / ".tl" / "log")
  IO.FS.writeFile (sandbox / ".tl" / "log" / (sreplica ++ ".jsonl"))
    ("GARBAGE " ++ esc ++ "[31mhostile\n")
  let refused ← spawn ["list", "--json", "--dir", (sandbox / ".tl").toString]
  o := o ++
    [check "the refused-segment error envelope is ANSI-stripped on stdout"
      (refused.exitCode == 7 && (refused.stdout.splitOn esc).length == 1)
      refused.stdout]
  return o

/-- The free read/lifecycle verbs added in the agent-surface batch:
    reopen, stats, log. -/
private def cliReopenRollupTests : IO (List Outcome) := do
  let dir ← freshDir
  let epic ← mkIssue dir "completed epic"
  let child ← mkIssue dir "closed child" ["--parent", "tl-" ++ epic]
  let close (id status : String) := run' ["close", "tl-" ++ id, "--as", status, "--dir", dir]
  let reopen (id : String) := run' ["reopen", "tl-" ++ id, "--dir", dir]
  let logCount (id : String) := do
    let result ← run' ["log", "tl-" ++ id, "--since", "all", "--dir", dir]
    return result.toOption.bind (jNat ·.data "count")
  let checkReopen (name : String) (result : Except Tl.Error CmdOut)
      (stored effective hint : String) (logDelta : Bool) :=
    match result with
    | .error e => check name false e.message
    | .ok out =>
      check name (jSub out.data "reopen" "outcome" == some "won" &&
        jSub out.data "reopen" "status" == some effective &&
        jStr out.data "status" == some stored && jStr out.data "effectiveStatus" == some effective &&
        out.human.contains hint && logDelta) out.human
  let _ ← close child "done"
  let before ← logCount epic
  let derived ← reopen epic
  let after ← logCount epic
  let _ ← close epic "cancelled"
  let restored ← reopen epic
  let reopenedChild ← reopen child
  return [
    checkReopen "reopening a rollup-done epic explains the no-op" derived "open" "done"
      "Reopen or add a child" (before.isSome && after == before),
    checkReopen "reopening a cancelled epic clears cancellation but preserves rollup" restored
      "open" "done" "done via child rollup" true,
    checkReopen "reopening a closed task reports open" reopenedChild "open" "open" "Reopened" true,
    ← expectData "reopening the child reopens the epic by rollup" ["show", "tl-" ++ epic, "--dir", dir]
      (fun j => jStr j "effectiveStatus" == some "open")]

def cliFreeVerbTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let a ← mkIssue dir "Task A" ["-p", "1"]
  let b ← mkIssue dir "Task B" ["--blocked-by", "tl-" ++ a]
  -- reopen: a closed issue returns to open and clears the resolution
  let _ ← run' ["close", "tl-" ++ a, "--dir", dir, "--as", "done", "--actor", "t"]
  o := o ++
    [← expectData "reopen returns a closed issue to open, clearing resolution"
      ["reopen", "tl-" ++ a, "--dir", dir, "--actor", "t"]
      (fun j => jStr j "status" == some "open" && (jStr j "closeResolution").isNone),
     -- idempotent: reopening an already-open issue is a disclosed no-op
     ← expectData "reopen of an already-open issue is a no-op"
       ["reopen", "tl-" ++ a, "--dir", dir, "--actor", "t"]
       (fun j => jStr j "status" == some "open")]
  -- stats: the pinned counts
  o := o ++
    [← expectData "stats counts by state + ready/blocked/cycles"
      ["stats", "--dir", dir]
      (fun j => jNat j "total" == some 2 && jNat j "open" == some 2
        && jNat j "ready" == some 1 && jNat j "blocked" == some 1
        && jNat j "cycles" == some 0)]
  -- §7: green marks the workable (ready) count, not the stored-open count
  -- (which includes the blocked issue). Assert the colored render directly.
  let escSeq := String.singleton (Char.ofNat 0x1b)
  match ← run' ["stats", "--dir", dir] with
  | .error e => o := o ++ [check "stats colored render reachable" false e.message]
  | .ok out =>
    let colored := match out.render with | some f => f ⟨.on, .ascii⟩ | none => ""
    o := o ++
      [check "stats paints the ready count green (§7 workable)"
        ((colored.splitOn (escSeq ++ "[32mready ")).length == 2) colored,
       check "stats leaves the stored-open count neutral (not green)"
        ((colored.splitOn (escSeq ++ "[32mopen ")).length == 1) colored]
  -- stats counts effective status and splits open into epics vs tasks: a
  -- rolled-up epic (stored open, all children closed) counts as done, not open,
  -- matching `list` (ADR-0020 §stats).
  let dir2 ← freshDir
  let p ← mkIssue dir2 "Epic P" []
  let c ← mkIssue dir2 "Child C" ["--parent", "tl-" ++ p]
  let _ ← mkIssue dir2 "Task T" []
  o := o ++
    [← expectData "stats: open splits into epics vs tasks (effective status)"
      ["stats", "--dir", dir2]
      (fun j => jNat j "total" == some 3 && jNat j "open" == some 3
        && jNat j "openEpics" == some 1 && jNat j "openTasks" == some 2)]
  let _ ← run' ["close", "tl-" ++ c, "--dir", dir2, "--as", "done", "--actor", "t"]
  o := o ++
    [← expectData "stats: a rolled-up epic counts as done, not open (effective, not stored)"
      ["stats", "--dir", dir2]
      (fun j => jNat j "open" == some 1 && jNat j "openEpics" == some 0
        && jNat j "openTasks" == some 1 && jNat j "done" == some 2)]
  -- slug: create/update set the display handle, which resolves like an id
  let dirS ← freshDir
  let sId ← mkIssue dirS "Sluggable" ["--slug", "my-slug"]
  o := o ++
    [← expectData "create --slug sets the slug" ["show", "tl-" ++ sId, "--dir", dirS]
      (fun j => jStr j "slug" == some "my-slug"),
     ← expectData "the slug resolves like an id" ["show", "my-slug", "--dir", dirS]
      (fun j => jStr j "id" == some ("tl-" ++ sId)),
     ← expectData "update --slug replaces it"
        ["update", "tl-" ++ sId, "--slug", "new-slug", "--dir", dirS, "--actor", "t"]
      (fun j => jStr j "slug" == some "new-slug")]
  -- meta: the opaque side-channel — set/get/list/clear round-trip
  let dirMeta ← freshDir
  let mId ← mkIssue dirMeta "Has meta" []
  o := o ++
    [← expectData "meta set writes a key"
        ["meta", "set", "tl-" ++ mId, "ext:jira", "PROJ-1", "--dir", dirMeta, "--actor", "t"]
      (fun j => jStr j "status" == some "set" && jStr j "value" == some "PROJ-1"),
     ← expectData "meta get reads it back" ["meta", "get", "tl-" ++ mId, "ext:jira", "--dir", dirMeta]
      (fun j => jStr j "value" == some "PROJ-1"),
     ← expectData "meta list counts the issue's keys" ["meta", "list", "tl-" ++ mId, "--dir", dirMeta]
      (fun j => jNat j "count" == some 1),
     ← expectData "meta clear retracts it"
        ["meta", "clear", "tl-" ++ mId, "ext:jira", "--dir", dirMeta, "--actor", "t"]
      (fun j => jStr j "status" == some "cleared"),
     ← expectData "meta get after clear is null" ["meta", "get", "tl-" ++ mId, "ext:jira", "--dir", dirMeta]
      (fun j => (jStr j "value").isNone)]
  -- CLI conveniences: -v/--version and -h aliases; did-you-mean on a typo
  o := o ++
    [← expectData "--version is a version alias" ["--version"] (fun _ => true),
     ← expectData "-v is a version alias" ["-v"] (fun _ => true),
     ← expectData "-h is a help alias" ["-h"] (fun j => (jArr j "commands").length > 0),
     ← expectErr "an unknown command suggests the closest" ["creat", "x"] .usage
       (fun e => e.message ==
         "unknown command 'creat' — did you mean: create? — see `tl help`")]
  -- list defaults to open-only; --all includes closed
  let _ ← run' ["close", "tl-" ++ b, "--dir", dir, "--as", "done", "--actor", "t"]
  o := o ++
    [← expectData "list hides closed issues by default"
       ["list", "--dir", dir, "--limit", "0"]
       (fun j => (jArr j "items").all (fun r => jStr r "id" != some ("tl-" ++ b))),
     ← expectData "list --all includes closed issues"
       ["list", "--all", "--dir", dir, "--limit", "0"]
       (fun j => (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ b)))]
  -- log: newest-first entries, the per-issue filter, the targets array
  o := o ++
    [← expectData "log lists ops newest-first with targets"
      ["log", "--dir", dir, "--limit", "0"]
      (fun j => (jNat j "count").getD 0 ≥ 4
        && (match (jArr j "entries").head? with
            | some e => (jStr e "op").isSome && (jArr e "targets").length ≥ 1
                && (jStr e "timestamp").isSome
            | none => false)),
     ← expectData "log <id> filters to ops touching that issue"
       ["log", "tl-" ++ b, "--dir", dir, "--limit", "0"]
       (fun j =>
         -- B's create + the depAdd that touches B (the close/reopen were on A)
         (jArr j "entries").all (fun e =>
           (jArr e "targets").any (fun t => t.getStr?.toOption == some ("tl-" ++ b))))]
  return o

/-- The ADR-0017 rich human rendering: glyphs, per-token color, the show
    detail view, the footer/legend, and the independent color/glyph/plain
    surfaces. Drives each cmd's `render` closure with explicit styles (the
    in-process path), plus a spawned color/plain check (the flag/TTY
    resolution path). -/
def cliRenderTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let esc := Char.ofNat 27
  let dir ← freshDir
  let a ← mkIssue dir "Render me" ["-p", "0"]
  -- ready: one-line format styled vs plain
  match ← run' ["ready", "--dir", dir] with
  | .ok out =>
    let colored := (out.render.map (· ⟨.on, .unicode⟩)).getD ""
    let plain := (out.render.map (· Style.plain)).getD out.human
    o := o ++
      [check "ready emits ANSI under color=on" (colored.contains esc) "no ESC",
       check "ready is ANSI-free under plain" (!plain.contains esc) plain,
       check "ready uses a unicode glyph under glyphs=unicode" (colored.contains '○') colored,
       check "ready uses an ascii glyph under plain" (plain.contains 'o') plain,
       check "ready footer carries summary + legend"
         (((plain.splitOn "Ready:").length > 1) && ((plain.splitOn "in_progress").length > 1)) plain]
  | .error e => o := o ++ [{ name := "ready render", passed := false, msg := e.message }]
  -- show: the detail view (multi-line, status word, relationships), not the one-liner
  let b ← mkIssue dir "Blocked one" ["--blocked-by", "tl-" ++ a, "--description", "the body here"]
  match ← run' ["show", "tl-" ++ b, "--dir", dir] with
  | .ok out =>
    let plain := (out.render.map (· Style.plain)).getD out.human
    o := o ++
      [check "show detail is multi-line (a detail view, not the one-liner)"
         ((plain.splitOn "\n").length > 2) plain,
       check "show detail renders the DESCRIPTION fence"
         ((plain.splitOn "DESCRIPTION").length > 1) plain,
       check "show detail lists the blocker relationship"
         ((plain.splitOn "DEPENDS ON").length > 1) plain]
  | .error e => o := o ++ [{ name := "show render", passed := false, msg := e.message }]
  -- list renders the hierarchy tree by default (ADR-0017 §2); --flat opts into
  -- one-line rows; --json stays the flat items array either way
  let dirT ← freshDir
  let epic ← mkIssue dirT "An epic"
  let _ ← mkIssue dirT "A child" ["--parent", "tl-" ++ epic]
  let _ ← mkIssue dirT "An orphan"
  match ← run' ["list", "--dir", dirT, "--limit", "0"] with
  | .ok out =>
    let plain := (out.render.map (· Style.plain)).getD out.human
    o := o ++
      [check "default list marks the epic" ((plain.splitOn "[epic]").length > 1) plain,
       check "default list indents the child with a connector"
         ((plain.splitOn "\\-- ").length > 1 || (plain.splitOn "+-- ").length > 1) plain,
       check "the child line sits below its epic line"
         (((plain.splitOn "An epic").head?.getD "").length < ((plain.splitOn "A child").head?.getD "").length) plain]
  | .error e => o := o ++ [{ name := "list default tree", passed := false, msg := e.message }]
  match ← run' ["list", "--flat", "--dir", dirT, "--limit", "0"] with
  | .ok out =>
    let plain := (out.render.map (· Style.plain)).getD out.human
    o := o ++
      [check "list --flat has no tree connectors"
         ((plain.splitOn "\\-- ").length == 1 && (plain.splitOn "+-- ").length == 1) plain,
       check "list --flat still shows every visible issue"
         (((plain.splitOn "A child").length > 1) && ((plain.splitOn "An orphan").length > 1)) plain]
  | .error e => o := o ++ [{ name := "list --flat", passed := false, msg := e.message }]
  o := o ++
    [← expectData "default list --json keeps the flat items array"
       ["list", "--dir", dirT, "--limit", "0"]
       (fun j => (jArr j "items").length == 3
         && (jArr j "items").all (fun r => (jStr r "id").isSome))]
  -- spawned: the flag/TTY resolution path (--color=always vs --plain)
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  if ← exe.pathExists then
    let spawn (args : List String) : IO String := do
      let out ← IO.Process.output { cmd := exe.toString, args := args.toArray }
      pure out.stdout
    let always ← spawn ["ready", "--dir", dir, "--color=always"]
    let plainOut ← spawn ["ready", "--dir", dir, "--plain"]
    o := o ++
      [check "--color=always emits ANSI on stdout" (always.contains esc) "no ESC",
       check "--plain emits no ANSI on stdout" (!plainOut.contains esc) plainOut]
  return o

/-- Read-time refresh end-to-end (ADR-0016 §3): two state dirs sharing one
    repo's `refs/tl/log` (the worktree model). A creates + syncs; B *only
    reads* and still sees A's task — no explicit `tl sync` on B's side. -/
def cliReadRefreshTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let root ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] } : IO _)
  let aDir := (root / ".tl").toString
  let bDir := (root / ".tlB").toString
  let _ ← run' ["init", "--dir", aDir]
  let _ ← run' ["init", "--dir", bDir]
  let aId ← match ← run' ["create", "shared via read-refresh", "--dir", aDir, "--actor", "a"] with
    | .ok out => pure ((jStr out.data "id").getD "")
    | .error e => throw (IO.userError s!"create failed: {e.message}")
  let _ ← run' ["sync", "--dir", aDir]  -- A publishes; B never syncs
  o := o ++ [← expectData "a read absorbs a sibling's published task without an explicit sync"
    ["list", "--dir", bDir, "--json"]
    (fun j => jNat j "count" == some 1 && (jArr j "items").any (fun it => jStr it "id" == some aId))]
  -- the refresh left A's segment + the ref-mark in B's own state dir
  o := o ++ [check "B's read materialized A's segment into its own .tl/log"
      ((← (root / ".tlB" / "log").readDir).size == 1),
    check "B's read wrote the ref-mark"
      (← (root / ".tlB" / "local" / "ref-mark").pathExists)]
  -- a second read with the ref unmoved still works (the unchanged-skip path)
  o := o ++ [← expectData "a second read with nothing new still sees the task"
    ["list", "--dir", bDir, "--json"] (fun j => jNat j "count" == some 1)]
  return o

/-- An orphaned segment can contain local operations missing from its ref
    copy. Refresh after a sibling publishes must preserve them for the next sync. -/
def cliOrphanRefreshTests : IO (List Outcome) := do
  let root ← IO.FS.createTempDir
  let gitC (args : List String) : IO _ :=
    IO.Process.output { cmd := "git", args := #["-C", root.toString] ++ args.toArray }
  let _ ← gitC ["init", "-q"]
  let _ ← gitC ["config", "tl.autosync", "false"]
  let a := (root / ".tl").toString
  let b := (root / ".tlB").toString
  let _ ← run' ["init", "--dir", a]
  let _ ← run' ["init", "--dir", b]
  let _ ← run' ["create", "Published under old replica", "--dir", a, "--actor", "a"]
  let _ ← run' ["sync", "--dir", a]
  let privateTitle := "Unpublished under old replica"
  let _ ← run' ["create", privateTitle, "--dir", a, "--actor", "a"]
  let replicaFile := root / ".tl" / "local" / "replica"
  let oldReplica := (← IO.FS.readFile replicaFile).trimAscii.toString
  let path := s!"{oldReplica}.jsonl"
  let oldRef ← gitC ["show", s!"refs/tl/log:{path}"]
  IO.FS.removeFile replicaFile
  let _ ← run' ["create", "Created under new replica", "--dir", a, "--actor", "a"]
  let _ ← run' ["create", "Published by sibling", "--dir", b, "--actor", "b"]
  let _ ← run' ["sync", "--dir", b]
  let refreshed ← expectData "read refresh sees sibling work and retains the unpublished orphan operation"
    ["list", "--dir", a, "--json"]
    (fun data => jNat data "count" == some 4 &&
      (jArr data "items").any (fun item => jStr item "title" == some privateTitle))
  let disk ← IO.FS.readFile (root / ".tl" / "log" / path)
  let refOnly ← gitC ["show", s!"refs/tl/log:{path}"]
  let doctor ← expectData "doctor accepts an orphan segment with extra local lines"
    ["doctor", "--dir", a, "--json"]
    (fun data => (jArr data "checks").any (fun row =>
      jStr row "name" == some "refMark" && jStr row "status" == some "ok"))
  let _ ← run' ["sync", "--dir", a]
  let recovered ← gitC ["show", s!"refs/tl/log:{path}"]
  return [check "the orphan operation was absent from the ref throughout read refresh"
      (oldRef.exitCode == 0 && refOnly.exitCode == 0 &&
        !oldRef.stdout.contains privateTitle && !refOnly.stdout.contains privateTitle),
    refreshed,
    check "read refresh kept the orphan operation on disk" (disk.contains privateTitle),
    doctor,
    check "explicit sync publishes the retained orphan operation"
      (recovered.exitCode == 0 && recovered.stdout.contains privateTitle) recovered.stderr]

/-- Degraded-refresh disclosure (ADR-0008 loud-not-silent × ADR-0016 §3): when a
    read-time refresh cannot run (here, B's log dir is read-only so the foreign
    materialize fails), the read still serves — a moment stale — and discloses
    the degrade as a note, rather than silently serving the stale view. Root
    bypasses directory permissions, so the degrade branch is asserted only for a
    non-root user; the always-true invariant (the read succeeds) holds for both. -/
def cliDegradedRefreshTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let root ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] } : IO _)
  let aDir := (root / ".tl").toString
  let bDir := (root / ".tlB").toString
  let _ ← run' ["init", "--dir", aDir]
  let _ ← run' ["init", "--dir", bDir]
  let _ ← run' ["create", "first task", "--dir", aDir, "--actor", "a"]
  let _ ← run' ["sync", "--dir", aDir]
  -- B reads once: this materializes A's segment, creating B's log dir + ref-mark.
  let _ ← run' ["list", "--dir", bDir, "--json"]
  -- the ref moves again; now B's mark trails the tip, so B's next read must
  -- materialize — but with B's log dir read-only the writeback fails and the
  -- refresh degrades (read the ref, can't write the segment).
  let _ ← run' ["create", "second task", "--dir", aDir, "--actor", "a"]
  let _ ← run' ["sync", "--dir", aDir]
  let uid ← (IO.Process.output { cmd := "id", args := #["-u"] } : IO _)
  let isRoot := uid.stdout.trimAscii.toString == "0"
  let bLog := (root / ".tlB" / "log").toString
  let _ ← (IO.Process.output { cmd := "chmod", args := #["0500", bLog] } : IO _)
  let listed ← run' ["list", "--dir", bDir, "--json"]
  o := o ++ [(match listed with
    | .ok out => check "a read whose refresh cannot run succeeds and discloses the degrade"
        (if isRoot then true
         else out.notes.any (fun n => (n.splitOn "moment-stale").length > 1))
        ("notes=" ++ String.intercalate "|" out.notes)
    | .error e => { name := "degraded read succeeds", passed := false,
                    msg := s!"read failed with {e.code.wire}: {e.message}" })]
  let _ ← (IO.Process.output { cmd := "chmod", args := #["0700", bLog] } : IO _)
  return o

/-- Auto-sync (ADR-0021): the post-`transact` hook publishes a write into the
    shared `refs/tl/log` when `tl.autosync` is on, so a worktree sibling sees it
    with no explicit `tl sync`; off by default; best-effort (a publish failure
    is disclosed, never fails the write); a no-op outside a git repo. -/
def cliAutoSyncTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let root ← IO.FS.createTempDir
  let gitC (args : List String) : IO _ :=
    IO.Process.output { cmd := "git", args := #["-C", root.toString] ++ args.toArray }
  let _ ← gitC ["init", "-q"]
  let aDir := (root / ".tl").toString
  let bDir := (root / ".tlB").toString
  let _ ← run' ["init", "--dir", aDir]
  let _ ← run' ["init", "--dir", bDir]
  -- (a) auto-sync unset (default off in a main worktree): A's write is not
  -- published, so a sibling that only reads sees nothing.
  let _ ← run' ["create", "off by default", "--dir", aDir, "--actor", "a"]
  o := o ++ [← expectData "auto-sync off: a sibling does not see an unpublished write"
    ["list", "--dir", bDir, "--json"] (fun j => jNat j "count" == some 0)]
  -- (b) auto-sync on: the next write auto-publishes; B sees it with no `tl sync`.
  let _ ← gitC ["config", "tl.autosync", "true"]
  let onId ← match ← run' ["create", "on, auto-published", "--dir", aDir, "--actor", "a"] with
    | .ok out => pure ((jStr out.data "id").getD "")
    | .error e => throw (IO.userError s!"create failed: {e.message}")
  o := o ++ [← expectData "auto-sync on: a sibling sees the write with no explicit sync"
    ["list", "--dir", bDir, "--json"]
    (fun j => (jArr j "items").any (fun it => jStr it "id" == some onId))]
  -- The pre-write refresh sees no identity here. The transaction mints the
  -- identity that the very first post-transaction publish must use.
  let replicaFile := root / ".tl" / "local" / "replica"
  let oldReplica ← IO.FS.readFile replicaFile
  IO.FS.removeFile replicaFile
  let remintedTitle := "first write after replica re-mint"
  let remintedId ← match ← run' ["create", remintedTitle, "--dir", aDir, "--actor", "a"] with
    | .ok out => pure ((jStr out.data "id").getD "")
    | .error e => throw (IO.userError s!"create after re-mint failed: {e.message}")
  let newReplica ← IO.FS.readFile replicaFile
  let published ← gitC ["show", s!"refs/tl/log:{newReplica.trimAscii.toString}.jsonl"]
  o := o ++ [check "auto-sync publishes the first write under the re-minted replica"
    (oldReplica != newReplica && published.exitCode == 0 && published.stdout.contains remintedTitle)
    published.stderr,
    ← expectData "a sibling immediately sees the first write after a re-mint"
      ["list", "--dir", bDir, "--json"]
      (fun j => (jArr j "items").any (fun it => jStr it "id" == some remintedId))]
  -- Unreadable publication configuration fails after the append. Its
  -- decode error must follow the same best-effort disclosure contract.
  let gitConfigFile := root / ".git" / "config"
  let configBytes ← IO.FS.readBinFile gitConfigFile
  IO.FS.writeBinFile gitConfigFile
    (configBytes ++ "\n[tl]\n\tautosync = ".toUTF8 ++ ByteArray.mk #[255, 10])
  let invalidConfig ← try run' ["create", "write with invalid auto-sync config", "--dir", aDir, "--actor", "a"]
    finally IO.FS.writeBinFile gitConfigFile configBytes
  o := o ++ [match invalidConfig with
    | .ok out => check "invalid auto-sync configuration discloses a skipped publish after a successful write"
        ((jStr out.data "id").isSome
          && out.notes.any (fun note => note.contains "auto-sync skipped" && note.contains "non-UTF-8"))
        s!"notes={out.notes}"
    | .error e => { name := "write outlives invalid auto-sync configuration", passed := false, msg := e.message }]
  -- The Git object store is read-only while the local append remains writable.
  -- Root bypasses chmod, so only assert durability there.
  let uid ← (IO.Process.output { cmd := "id", args := #["-u"] } : IO _)
  let isRoot := uid.stdout.trimAscii.toString == "0"
  let objects := root / ".git" / "objects"
  let setObjectMode (mode : String) : IO Unit := do
    let out ← IO.Process.output { cmd := "chmod", args := #["-R", mode, objects.toString] }
    unless out.exitCode == 0 do throw (IO.userError out.stderr)
  setObjectMode "0500"
  let res ← try
    run' ["create", "write outlives a failed publish", "--dir", aDir, "--actor", "a"]
    finally setObjectMode "0700"
  o := o ++ [(match res with
    | .ok out => check "a write succeeds and discloses when auto-sync's publish fails"
        ((jStr out.data "id").isSome
         && (isRoot || out.notes.any (fun n => n.contains "The write is saved locally" &&
           n.contains "the Git directory is not writable" && n.contains "`tl sync --local`")))
        ("notes=" ++ String.intercalate "|" out.notes)
    | .error e => { name := "write outlives a failed publish", passed := false,
                    msg := s!"write failed: {e.code.wire}: {e.message}" })]
  o := o ++ [← expectData "local sync succeeds when the object store becomes writable again"
    ["sync", "--local", "--dir", aDir] (fun j =>
      jBool ((jGet j "local").getD .null) "ran" == some true),
    ← expectData "a sibling sees the durable write after Git write access is restored"
      ["list", "--dir", bDir, "--json"] (fun j =>
        (jArr j "items").any (fun it => jStr it "title" == some "write outlives a failed publish"))]
  -- (d) no-git degrade: a write in a non-repo dir succeeds with no auto-sync
  -- note (syncLocal is a silent no-op when there is no shared ref).
  let solo ← IO.FS.createTempDir
  let _ ← run' ["init", "--dir", (solo / ".tl").toString]
  o := o ++ [(match ← run' ["create", "no repo here", "--dir", (solo / ".tl").toString] with
    | .ok out => check "a write outside a git repo succeeds with no auto-sync note"
        ((jStr out.data "id").isSome && !out.notes.any (fun n => (n.splitOn "auto-sync").length > 1))
        ("notes=" ++ String.intercalate "|" out.notes)
    | .error e => { name := "non-repo write succeeds", passed := false, msg := e.message })]
  return o

/-- Pre-transact absorb (ADR-0016 write-path freshness): a directed write by id refreshes
    from the shared ref before its guards run, so it finds a task that exists
    only on a sibling's published segment — closing the stale-directed-write gap
    (without it, this `close` by id would fail not-found). -/
def cliPreWriteAbsorbTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let root ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] } : IO _)
  let aDir := (root / ".tl").toString
  let bDir := (root / ".tlB").toString
  let _ ← run' ["init", "--dir", aDir]
  let _ ← run' ["init", "--dir", bDir]
  let aId ← match ← run' ["create", "made by A", "--dir", aDir, "--actor", "a"] with
    | .ok out => pure ((jStr out.data "id").getD "")
    | .error e => throw (IO.userError s!"create failed: {e.message}")
  let _ ← run' ["sync", "--dir", aDir]  -- A publishes; B has never read or synced
  let closed ← run' ["close", aId, "--as", "done", "--dir", bDir]
  o := o ++ [(match closed with
    | .ok _ => check "a directed write absorbs the shared ref before its guards (finds a sibling-only task)"
        true ""
    | .error e => { name := "pre-transact absorb finds a sibling-only task", passed := false,
                    msg := s!"close by id failed: {e.code.wire}: {e.message}" })]
  o := o ++ [← expectData "the directed close took effect against the absorbed state"
    ["show", aId, "--dir", bDir, "--json"] (fun j => jStr j "effectiveStatus" == some "done")]
  return o

/-- Read-time refresh × the refused-segment policy (ADR-0008 × ADR-0016 §3):
    refresh now routinely materializes sibling segments, so a single corrupt
    sibling segment must be disclosed, not fail a worktree whose own state is
    fine/empty — the all-refused throw only fires with no own replica to anchor
    a partial read. -/
def cliRefreshRefusalTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let root ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] } : IO _)
  let bDir := (root / ".tl").toString
  let _ ← run' ["init", "--dir", bDir]  -- B: own replica minted, no own segment
  -- a sibling publishes a corrupt segment into the shared ref
  let badRid := (Tl.Clock.Replica.ofNat 13).id
  let dB : Tl.Store.Dirs := { base := root.toString, tlRel := ".tl" }
  let _ ← (Tl.Sync.writeRef dB [⟨badRid, "this is not json\n".toUTF8⟩] [] none).run
  -- B reads: refresh materializes the corrupt sibling, and the read discloses
  -- the foreign refusal and succeeds (exit 0) rather than failing the command
  let listed ← run' ["list", "--dir", bDir, "--json"]
  o := o ++ [(match listed with
    | .ok out => check "an all-foreign-refused read discloses and succeeds (does not fail)"
        (jNat out.data "count" == some 0 && out.notes.any (fun n => (n.splitOn "refused").length > 1))
        (out.data.compress ++ " notes=" ++ String.intercalate "|" out.notes)
    | .error e => { name := "all-foreign-refused read succeeds", passed := false, msg := s!"read failed with {e.code.wire}: {e.message}" })]
  return o

/-- Clock-skew surfacing (ADR-0007): a far-future foreign op is deferred — a
    read discloses it (held-back note) and `doctor`'s clockSkew check warns. -/
def cliDoctorSkewTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let beyond := ((← nowMs) + 2 * skewWindowMs) * 2 ^ 16  -- well past the 1h window
  IO.FS.createDirAll (System.FilePath.mk dir / "log")
  IO.FS.writeFile (System.FilePath.mk dir / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbccccdddd" { title := some "from the future" })
       beyond "2zzzzzzzzzzzz" "eve" ++ "\n")
  -- a read folds nothing (the future op is deferred) and discloses it
  let listed ← run' ["list", "--dir", dir, "--json"]
  o := o ++ [(match listed with
    | .ok out => check "a read defers the future op (count 0) and discloses it"
        (jNat out.data "count" == some 0
          && out.notes.any (fun n => (n.splitOn "held back").length > 1))
        (out.data.compress ++ " notes=" ++ String.intercalate "|" out.notes)
    | .error e => { name := "read discloses deferred op", passed := false, msg := e.message })]
  -- doctor's clockSkew check warns, naming the deferred count, and reports the
  -- real lead (over deferred ops too — maxHlc alone would understate it)
  o := o ++ [← expectData "doctor warns on clock skew with the real ahead-of-now lead"
    ["doctor", "--json", "--dir", dir]
    (fun j => (jArr j "checks").any (fun c =>
      jStr c "name" == some "clockSkew" && jStr c "status" == some "warn"
        && (jNat c "deferredOps").getD 0 ≥ 1
        && (jNat c "clockLeadMs").getD 0 ≥ skewWindowMs))]
  -- a write against the deferred foreign op discloses it too (not only reads)
  let wrote ← run' ["create", "local work", "--dir", dir, "--actor", "t"]
  o := o ++ [(match wrote with
    | .ok out => check "a write whose guard fold dropped a deferred op discloses it"
        (out.notes.any (fun n => (n.splitOn "held back").length > 1))
        (String.intercalate "|" out.notes)
    | .error e => { name := "write discloses deferred", passed := false, msg := e.message })]
  -- a clock notably ahead but within the 24h window: its op folds (count 1, not
  -- deferred) yet doctor still warns — the warn threshold is decoupled from the
  -- deferral window, so a 9h-style TZ misconfig is flagged (not silent)
  let dir2 ← freshDir
  let ahead := ((← nowMs) + 2 * skewWarnMs) * 2 ^ 16  -- ~2h ahead: > warn, < window
  IO.FS.createDirAll (System.FilePath.mk dir2 / "log")
  IO.FS.writeFile (System.FilePath.mk dir2 / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "bbbbccccddddeeee" { title := some "ahead but folded" })
       ahead "2zzzzzzzzzzzz" "eve" ++ "\n")
  o := o ++ [← expectData "a folded-but-notably-ahead clock still warns (not deferred)"
    ["doctor", "--json", "--dir", dir2]
    (fun j => (jArr j "checks").any (fun c =>
      jStr c "name" == some "clockSkew" && jStr c "status" == some "warn"
        && (jNat c "deferredOps").getD 1 == 0
        && (jNat c "clockLeadMs").getD 0 > skewWarnMs))]
  o := o ++ [← expectData "the notably-ahead op folds (it is not hidden)"
    ["list", "--dir", dir2, "--json"] (fun j => jNat j "count" == some 1)]
  return o

/-- The notes journal CLI surface (ADR-0027): add echo, oldest-first list,
    show parity, prefix removal with the honesty disclosure, `--all`
    placeholders, canonical-tag fallback, collision refusal, not-found. -/
def cliNoteTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let a ← mkIssue dir "Journal host"
  o := o ++ [← expectData "note add echoes {id, note{id,tag,time,actor,text}, status:added}"
      ["note", "add", "tl-" ++ a, "first finding", "--dir", dir, "--actor", "ann"]
    (fun j => jStr j "status" == some "added"
      && ((jGet j "note").bind (fun n => jStr n "text")) == some "first finding"
      && ((jGet j "note").bind (fun n => jStr n "actor")) == some "ann"
      && ((jGet j "note").bind (fun n => jStr n "id")).any (fun h => h.length == 16)
      && ((jGet j "note").bind (fun n => jStr n "tag")).any (fun t => (t.splitOn ".").length == 3))]
  let _ ← run' ["note", "add", "tl-" ++ a, "second finding", "--dir", dir, "--actor", "bob"]
  let handle ← do
    match ← run' ["note", "list", "tl-" ++ a, "--dir", dir] with
    | .ok out => pure (((jArr out.data "notes").head?.bind (fun n => jStr n "id")).getD "")
    | .error _ => pure ""
  o := o ++ [← expectData "note list is oldest-first with a count"
      ["note", "list", "tl-" ++ a, "--dir", dir]
    (fun j => jNat j "count" == some 2
      && (jArr j "notes").map (fun n => jStr n "text")
           == [some "first finding", some "second finding"]),
    ← expectData "show --json notes is the same entry array (parity)"
      ["show", "tl-" ++ a, "--dir", dir] (fun j => (jArr j "notes").length == 2)]
  o := o ++ [← expectData "note remove by handle prefix carries the honesty disclosure"
      ["note", "remove", "tl-" ++ a, (handle.take 6).toString, "--dir", dir, "--actor", "ann"]
    (fun j => jStr j "status" == some "removed"
      && (jStr j "disclosure").any (fun d => (d.splitOn "log history").length > 1))]
  o := o ++ [← expectData "note list hides the removed entry"
      ["note", "list", "tl-" ++ a, "--dir", dir] (fun j => jNat j "count" == some 1),
    ← expectData "note list --all shows the removed placeholder, text hidden"
      ["note", "list", "tl-" ++ a, "--all", "--dir", dir]
    (fun j => jNat j "count" == some 2
      && (jArr j "notes").any (fun n =>
           jBool n "removed" == some true && (jGet n "text").isNone))]
  let tag ← do
    match ← run' ["note", "list", "tl-" ++ a, "--all", "--dir", dir] with
    | .ok out => pure (((((jArr out.data "notes").filter
        (fun n => jBool n "removed" == some true)).head?).bind
          (fun n => jStr n "tag")).getD "")
    | .error _ => pure ""
  o := o ++ [← expectData "a full canonical tag is accepted as <note-id> (noop on a removed entry)"
      ["note", "remove", "tl-" ++ a, tag, "--dir", dir, "--actor", "ann"]
    (fun j => jStr j "status" == some "noop"),
    -- shape consistency (finding [2]): the noop's `note` field is the resolved
    -- 16-char handle — the SAME shape a successful removal returns — never the
    -- raw canonical tag or the typed token
    ← expectData "note remove noop carries the 16-char handle, matching a successful removal's shape"
      ["note", "remove", "tl-" ++ a, tag, "--dir", dir, "--actor", "ann"]
    (fun j => jStr j "status" == some "noop"
      && (jStr j "note").any (fun n => n.length == 16 && (n.splitOn ".").length == 1)
      && jStr j "note" == some handle),
    ← expectErr "an unknown note id is not-found with teaching"
      ["note", "remove", "tl-" ++ a, "zzzzzzzz", "--dir", dir, "--actor", "t"] .notFound,
    -- a well-formed canonical tag (parses to a stamp) that names no entry in
    -- this journal is not-found, not a codec error (finding 5)
    ← expectErr "a valid canonical tag absent from the journal is not-found"
      ["note", "remove", "tl-" ++ a, tagOfStamp ⟨99999999, 7, 424242⟩, "--dir", dir, "--actor", "t"]
      .notFound,
    -- a mistyped canonical-tag token (2 dots, not a valid stamp) is a CLI usage
    -- error that teaches note list — NOT the wire codec's malformed-line code
    -- with its "repair / --skip-bad" advice (finding [1])
    ← expectErr "a mistyped canonical-tag token is a teaching usage error, not a codec malformed-line"
      ["note", "remove", "tl-" ++ a, "aa.bb.cc", "--dir", dir, "--actor", "t"] .usage
      (fun e => (e.message.splitOn "note list").length > 1
        && (e.message.splitOn "repair").length == 1
        && (e.message.splitOn "skip-bad").length == 1),
    ← expectErr "note add without text is usage"
      ["note", "add", "tl-" ++ a, "", "--dir", dir, "--actor", "t"] .usage]
  -- ambiguous <note-id> refusal + canonical-tag fallback. A *full-handle*
  -- collision is now unrepresentable (each handle mints from its own unique
  -- stamp, ADR-0027 finding 1), but a handle *prefix* can still match several
  -- entries. Adding 35 valid notes forces a shared first character by pigeonhole
  -- over the 32-symbol Crockford handle alphabet, so a 1-char <note-id> is
  -- deterministically ambiguous.
  let dir3 ← freshDir
  let b ← mkIssue dir3 "Collision host"
  for k in [0:35] do
    let _ ← run' ["note", "add", "tl-" ++ b, s!"n{k}", "--dir", dir3, "--actor", "t"]
  let entries ← match ← run' ["note", "list", "tl-" ++ b, "--all", "--dir", dir3] with
    | .ok out => pure ((jArr out.data "notes").filterMap (fun n =>
        (jStr n "id").bind (fun h => (jStr n "tag").map (fun t => (h, t)))))
    | .error _ => pure []
  let handles := entries.map (·.1)
  -- a first char shared by ≥ 2 handles (guaranteed to exist)
  let sharedChar : Option Char := (handles.filterMap (fun h => h.toList.head?)).find?
    (fun c => (handles.filter (fun h => h.startsWith (String.singleton c))).length ≥ 2)
  let ambig := String.singleton (sharedChar.getD '0')
  -- the canonical tag of one entry whose handle starts with that char
  let collidingTag := (entries.find? (fun (h, _) => h.startsWith ambig)).map (·.2) |>.getD ""
  o := o ++ [← expectErr "an ambiguous handle prefix is refused (usage) listing the canonical tags"
      ["note", "remove", "tl-" ++ b, ambig, "--dir", dir3, "--actor", "t"] .usage
      (fun e => (e.message.splitOn "ambiguous").length > 1
        && (e.message.splitOn ".").length ≥ 3),  -- the message lists canonical tags (dotted)
    ← expectData "the canonical tag disambiguates the ambiguous prefix"
      ["note", "remove", "tl-" ++ b, collidingTag, "--dir", dir3, "--actor", "t"]
    (fun j => jStr j "status" == some "removed")]
  return o

/-- Labels (ADR-0002 OR-Set): add (idempotent), remove (noop when absent),
    the `label list` vocabulary, and the `tl list --label` facet (conjunctive across
    repeats). -/

def cliLabelTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let a ← mkIssue dir "alpha"
  let b ← mkIssue dir "beta"
  o := o ++ [← expectData "label add echoes added"
    ["label", "add", "tl-" ++ a, "feature", "--dir", dir]
    (fun j => jStr j "status" == some "added" && jStr j "label" == some "feature")]
  o := o ++ [← expectData "label add is idempotent (noop on a present label)"
    ["label", "add", "tl-" ++ a, "feature", "--dir", dir] (fun j => jStr j "status" == some "noop")]
  o := o ++ [← expectErr "an empty label is a usage error"
    ["label", "add", "tl-" ++ a, "", "--dir", dir] .usage]
  o := o ++ [← expectData "show reflects the label"
    ["show", "tl-" ++ a, "--dir", dir]
    (fun j => (jArr j "labels").any (fun l => l.getStr?.toOption == some "feature"))]
  let _ ← run' ["label", "add", "tl-" ++ a, "parser", "--dir", dir]
  let _ ← run' ["label", "add", "tl-" ++ b, "feature", "--dir", dir]
  o := o ++ [← expectData "label list is the vocabulary with issue counts"
    ["label", "list", "--dir", dir]
    (fun j => jNat j "count" == some 2
      && (jArr j "labels").any (fun r => jStr r "label" == some "feature" && jNat r "count" == some 2)
      && (jArr j "labels").any (fun r => jStr r "label" == some "parser" && jNat r "count" == some 1))]
  o := o ++ [← expectData "list --label filters to carriers"
    ["list", "--label", "feature", "--dir", dir, "--json"] (fun j => jNat j "count" == some 2)]
  o := o ++ [← expectData "list --label is AND across repeats"
    ["list", "--label", "feature", "--label", "parser", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1 && (jArr j "items").any (fun it => jStr it "id" == some ("tl-" ++ a)))]
  o := o ++ [← expectData "label remove echoes removed"
    ["label", "remove", "tl-" ++ a, "parser", "--dir", dir] (fun j => jStr j "status" == some "removed")]
  o := o ++ [← expectData "label remove is a noop when the label is absent"
    ["label", "remove", "tl-" ++ a, "parser", "--dir", dir] (fun j => jStr j "status" == some "noop")]
  o := o ++ [← expectErr "label remove rejects an empty label (parity with add)"
    ["label", "remove", "tl-" ++ a, "", "--dir", dir] .usage]
  return o

/-- The tree render on a multi-parent diamond stays linear (the old walk
    re-walked the shared subtree under every parent — exponential on chained
    diamonds, reachable from one `create --parent --parent`): the shared node
    expands once, later encounters render the already-shown marker. -/
def cliTreeDiamondTests : IO (List Outcome) := do
  let dir ← freshDir
  -- distinctive titles, not ids: human rows now render short ids (whose length
  -- depends on prefix collisions), so count the stable title token instead — it
  -- renders on both the first expansion and the shared-node "(shown above)" line.
  let a ← mkIssue dir "Anode"
  let b ← mkIssue dir "Bnode" ["--parent", "tl-" ++ a]
  let c ← mkIssue dir "Cnode" ["--parent", "tl-" ++ a]
  let d ← mkIssue dir "Dnode" ["--parent", "tl-" ++ b, "--parent", "tl-" ++ c]
  let _e ← mkIssue dir "Enode" ["--parent", "tl-" ++ d]
  match ← run' ["list", "--dir", dir] with
  | .ok out =>
    let h := out.human
    let count (needle : String) : Nat := (h.splitOn needle).length - 1
    return [
      check "the shared diamond node renders under both parents" (count "Dnode" == 2)
        s!"Dnode appearances: {count "Dnode"} in:\n{h}",
      check "the shared node's subtree expands exactly once" (count "Enode" == 1)
        s!"Enode appearances: {count "Enode"} in:\n{h}",
      check "the second encounter carries the already-shown marker"
        (count "(shown above)" == 1) h]
  | .error err => return [{ name := "tree diamond render", passed := false, msg := err.message }]

/-- Tree-skeleton coloring (ADR-0017 §7): the vertical-continuation prefix
    (`│`/`|`) ahead of a nested node is part of the skeleton and must be painted
    the same dim `2` as the connectors — an un-painted bar renders in the
    terminal default (brighter) and stands out. Regression for the bare-bar bug:
    a non-last branch (`B`) with a child (`sub`) gives `sub` a `|   `
    continuation, which must come through painted when color is on. -/
def cliTreePrefixDimTests : IO (List Outcome) := do
  let dir ← freshDir
  let a ← mkIssue dir "A"
  let b ← mkIssue dir "B" ["--parent", "tl-" ++ a]
  let c ← mkIssue dir "C" ["--parent", "tl-" ++ a]
  -- nest under both siblings: whichever renders non-last yields a `|   `
  -- continuation, independent of the sibling ordering
  let _ ← mkIssue dir "subB" ["--parent", "tl-" ++ b]
  let _ ← mkIssue dir "subC" ["--parent", "tl-" ++ c]
  match ← run' ["list", "--dir", dir] with
  | .ok out =>
    let esc := String.singleton (Char.ofNat 27)
    let s := (out.render.map (fun f => f (⟨.on, .ascii⟩ : Style))).getD ""
    let lines := s.splitOn "\n"
    return [
      -- the scenario must actually produce a `|` continuation (not vacuous)
      check "the tree has a painted vertical continuation"
        ((s.splitOn (esc ++ "[2m|")).length > 1) s,
      -- and with color on, no skeleton line is a bare (unpainted, brighter) bar
      check "no continuation prefix is a bare bright bar — all dim-painted"
        (lines.all (fun l => !l.startsWith "|")) s]
  | .error err => return [{ name := "tree prefix dim", passed := false, msg := err.message }]

/-- The hoisted edge views feeding issueObj/doctor agree with the spec helpers
    they replaced (the lingering non-hoisted scans): a multi-parent child's
    `show --json` still reports a canonical `parent` (issueObj via
    `canonicalParentE`), and `doctor` still counts exactly the one multi-parent
    issue (the graph row over the hoisted `pedges`, not a per-issue `parentsOf`
    rescan). -/
def cliHoistedHelperTests : IO (List Outcome) := do
  let dir ← freshDir
  let a ← mkIssue dir "A"
  let b ← mkIssue dir "B" ["--parent", "tl-" ++ a]
  let c ← mkIssue dir "C" ["--parent", "tl-" ++ a]
  let d ← mkIssue dir "D" ["--parent", "tl-" ++ b, "--parent", "tl-" ++ c]
  return [
    ← expectData "show reports a canonical parent for a multi-parent child"
      ["show", "tl-" ++ d, "--dir", dir]
      (fun j => jStr j "parent" == some ("tl-" ++ b) || jStr j "parent" == some ("tl-" ++ c)),
    ← expectData "doctor counts exactly the one multi-parent issue (hoisted parent view)"
      ["doctor", "--dir", dir]
      (fun j => (jArr j "checks").any (fun ch =>
         jStr ch "name" == some "graph" && jNat ch "multiParent" == some 1))]

/-- The batched provenance map agrees with the per-id scan on every issue —
    including same-target ops interleaved out of order (the sort-grouped
    build must preserve within-target order, like the scan's walk). -/
def provenanceAgreementTests : List Outcome :=
  let stem := "0123456789abc"
  let rv := (ofCrockford? stem).getD 0
  let mk (idx : Nat) (op : WireOp) : ParsedOp :=
    { v := op.recordVersion, op, stamp := ⟨1000000 + idx * 7, rv, 500 + idx⟩,
      actor := some s!"a{idx % 3}" }
  let ids := ["a000000000000000", "b000000000000000", "c000000000000000"]
  let pick (k : Nat) : IssueId := ids.getD (k % 3) ""
  let ops := (List.range 40).map (fun k =>
    let i := pick k
    match k % 9 with
    | 0 => mk k (.create i { title := some s!"t{k}" })
    | 1 => mk k (.update i { description := some (some s!"d{k}") })
    | 2 => mk k (.claim i s!"who{k}")
    | 3 => mk k (.close i .Done)
    | 4 => mk k (.reopen i)
    | 5 => mk k (.defer i (2000000 + k))
    | 6 => mk k (.undefer i)
    -- non-provenance verbs must be inert in both forms
    | 7 => mk k (.labelAdd i "x")
    | _ => mk k (.depAdd (i, pick (k + 1), EdgeKind.Blocks)))
  let m := provenanceMap ops
  let s := ops.foldl (fun st p => Tl.Kernel.apply st p.kernelOp) State.empty
  ids.map (fun i =>
    let a := provOf m i
    let b := provenanceOf ops i
    check s!"provenance map ≡ per-id scan for {i}"
      (a.createdAt == b.createdAt
        && a.lastClaim == b.lastClaim
        && a.createdBy == b.createdBy && a.createdReplica == b.createdReplica
        -- cmdList sorts on Prov.createdAt instead of the O(N) createdAtOf find;
        -- for a present issue they must coincide (both = the min create-tag HLC)
        && (!s.presentIssues.contains i || a.createdAt == some (s.createdAtOf i))))

/-- Tree rendering on graphs the CLI cannot create but a merge can (ADR-0003:
    cycles are reported, tolerated at read): a parent cycle renders the "↺"
    marker — distinct from the diamond's already-shown marker — and a root
    re-encountered inside an earlier root's subtree is marked, not re-walked.
    Built directly over a folded kernel state (no store). -/
def treeCycleRenderTests : List Outcome :=
  let stA := (⟨10, 7, 1⟩ : Tl.Crdt.Stamp)
  let stB := (⟨11, 7, 2⟩ : Tl.Crdt.Stamp)
  let stE1 := (⟨12, 7, 3⟩ : Tl.Crdt.Stamp)
  let stE2 := (⟨13, 7, 4⟩ : Tl.Crdt.Stamp)
  let a := "a000000000000000"
  let b := "b000000000000000"
  let mkView (s : State) : View :=
    View.ofLoaded ⟨"", ".tl"⟩
      { state := s, ops := [], refused := [], skipped := [], deferred := [],
        maxHlc := 0, maxDeferredHlc := 0, warnings := [], segmentCount := 0 }
      0 none
  -- a 2-cycle: a parent-of b, b parent-of a
  let sCyc := Tl.Kernel.fold [
    Op.create a stA { title := some "A" }, Op.create b stB { title := some "B" },
    Op.edgeAdd (a, b, .Parent) stE1, Op.edgeAdd (b, a, .Parent) stE2]
  let vCyc := mkView sCyc
  let cycOut := String.intercalate "\n" (treeForest Style.plain vCyc [a] (fun _ => true) vCyc.kids)
  -- a shared root: r1 and r2 both roots, r2 also a child of r1
  let r1 := "c000000000000000"
  let r2 := "d000000000000000"
  let sShared := Tl.Kernel.fold [
    Op.create r1 stA { title := some "R1" }, Op.create r2 stB { title := some "R2" },
    Op.edgeAdd (r1, r2, .Parent) stE1]
  let vShared := mkView sShared
  let sharedOut := String.intercalate "\n" (treeForest Style.plain vShared [r1, r2] (fun _ => true) vShared.kids)
  -- the same renderer over the blocks-blocker accessor (`why`'s direction): a
  -- transitive blocker nests under its direct blocker. Chain a → b → c (a blocks
  -- b, b blocks c); `why c`'s roots are c's blockers ([b]), b's blockers ([a]).
  let c := "e000000000000000"
  let stC := (⟨14, 7, 5⟩ : Tl.Crdt.Stamp)
  let stEc1 := (⟨15, 7, 6⟩ : Tl.Crdt.Stamp)
  let stEc2 := (⟨16, 7, 7⟩ : Tl.Crdt.Stamp)
  let sChain := Tl.Kernel.fold [
    Op.create a stA { title := some "A" }, Op.create b stB { title := some "B" },
    Op.create c stC { title := some "C" },
    Op.edgeAdd (a, b, .Blocks) stEc1, Op.edgeAdd (b, c, .Blocks) stEc2]
  let vChain := mkView sChain
  let chainOut := String.intercalate "\n"
    (treeForest Style.plain vChain (vChain.blockers c) (fun _ => true) vChain.blockers)
  [ check "a parent cycle renders the ↺ marker, not the diamond marker"
      (((cycOut.splitOn "↺").length - 1 ≥ 1) && !(cycOut.splitOn "(shown above)").length.blt 0) cycOut,
    check "the cycle marker is distinct from the already-shown marker"
      (!((cycOut.splitOn "(shown above)").length - 1 ≥ 1)) cycOut,
    check "a root already shown in an earlier subtree renders one marked line"
      (((sharedOut.splitOn "(shown above)").length - 1 == 1)
        && ((sharedOut.splitOn "R2").length - 1 == 2)) sharedOut,
    check "the blocker tree nests a transitive blocker under its direct blocker"
      ((chainOut.splitOn "\\-- ").length - 1 == 1) chainOut,
    check "the blocker tree shows both the direct and the transitive blocker"
      (((chainOut.splitOn "A").length - 1 ≥ 1) && ((chainOut.splitOn "B").length - 1 ≥ 1)) chainOut ]

/-- Human relationship rows over merge-reachable states. These assertions test
    rendering, using the existing kernel functions only to construct fixtures. -/
def showRelationshipTests : List Outcome := Id.run do
  let root := "a000000000000000"
  let parent := "b000000000000000"
  let prerequisite := "c000000000000000"
  let dependent := "d000000000000000"
  let doneChild := "e000000000000000"
  let cancelled := "f000000000000000"
  let nested := "g000000000000000"
  let grandchild := "h000000000000000"
  let openChild := "j000000000000000"
  let related := "k000000000000000"
  let missing := "m000000000000000"
  let later := "n000000000000000"
  let stamp (n : Nat) : Tl.Crdt.Stamp := ⟨n, 7, n⟩
  let mkView (s : State) : View :=
    View.ofLoaded ⟨"", ".tl"⟩
      { state := s, ops := [], refused := [], skipped := [], deferred := [],
        maxHlc := 0, maxDeferredHlc := 0, warnings := [], segmentCount := 0 }
      0 none
  let s := Tl.Kernel.fold [
    Op.create root (stamp 1) { title := some "Current work", status := some .InProgress },
    Op.create parent (stamp 2) { title := some "Planning", priority := some (1 : Fin 5) },
    Op.create prerequisite (stamp 3) { title := some "Finished prerequisite", status := some .Done, priority := some (0 : Fin 5) },
    Op.create dependent (stamp 4) { title := some "Waiting consumer", priority := some (3 : Fin 5) },
    Op.create doneChild (stamp 5) { title := some "Finished child", status := some .Done },
    Op.create cancelled (stamp 6) { title := some "Retired child", status := some .Cancelled },
    Op.create nested (stamp 7) { title := some "Nested work" },
    Op.create grandchild (stamp 8) { title := some "Nested result", status := some .Done },
    Op.create openChild (stamp 9) { title := some "Remaining child" },
    Op.create related (stamp 10) { title := some ("Linked\nFORGED" ++ String.singleton (Char.ofNat 27) ++ "[31m") },
    Op.create later (stamp 11) { title := some "Scheduled consumer", deferUntil := some (some 1000), priority := some (4 : Fin 5) },
    Op.edgeAdd (parent, root, .Parent) (stamp 12),
    Op.edgeAdd (prerequisite, root, .Blocks) (stamp 13),
    Op.edgeAdd (missing, root, .Blocks) (stamp 14),
    Op.edgeAdd (root, dependent, .Blocks) (stamp 15),
    Op.edgeAdd (root, later, .Blocks) (stamp 16),
    Op.edgeAdd (root, related, .Related) (stamp 17),
    Op.edgeAdd (root, doneChild, .Parent) (stamp 18),
    Op.edgeAdd (root, cancelled, .Parent) (stamp 19),
    Op.edgeAdd (root, nested, .Parent) (stamp 20),
    Op.edgeAdd (nested, grandchild, .Parent) (stamp 21),
    Op.edgeAdd (root, openChild, .Parent) (stamp 22)]
  let v := mkView s
  let plain := styledShow Style.plain v root
  let unicode := styledShow ⟨.off, .unicode⟩ v root
  let colored := styledShow ⟨.on, .unicode⟩ v root
  let coloredAscii := styledShow ⟨.on, .ascii⟩ v root
  let blockText (text label : String) :=
    let suffix := ((text.splitOn (label ++ "\n")).drop 1).headD ""
    (suffix.splitOn "\n\n").headD ""
  let containsLine (text fragment : String) := (text.splitOn "\n").any (·.contains fragment)
  let missingLine := "? " ++ displayId missing ++ " [missing task]"
  let empty := styledShow Style.plain (mkView (Tl.Kernel.fold [
    Op.create root (stamp 1) { title := some "Isolated" }])) root
  let missingParent := styledShow Style.plain (mkView (Tl.Kernel.apply s
    (Op.edgeAdd (missing, root, .Parent) (stamp 30)))) root
  let cycle := styledShow Style.plain (mkView (Tl.Kernel.apply s
    (Op.edgeAdd (nested, root, .Parent) (stamp 31)))) root
  let shared := styledShow Style.plain (mkView (Tl.Kernel.apply s
    (Op.edgeAdd (openChild, grandchild, .Parent) (stamp 32)))) root
  let allClosed := styledShow Style.plain (mkView (Tl.Kernel.apply s
    (Op.setFields openChild (stamp 33) { status := some .Done }))) root
  let noneClosed := styledShow Style.plain (mkView (Tl.Kernel.fold [
    Op.create root (stamp 1) { title := some "Parent" },
    Op.create openChild (stamp 2) { title := some "Child" },
    Op.edgeAdd (root, openChild, .Parent) (stamp 3)])) root
  let mut rows := [
    check "parent row has short ID, priority, epic marker, title and status"
      (containsLine (blockText plain "PARENT") (v.shortId parent ++ " P1 [epic] Planning [open]")) plain,
    check "closed prerequisites retain a complete row under DEPENDS ON"
      (plain.contains "DEPENDS ON" && containsLine (blockText plain "DEPENDS ON")
        (v.shortId prerequisite ++ " P0 Finished prerequisite [done]")) plain,
    check "dependent rows expose derived blocked status"
      (containsLine (blockText plain "BLOCKS") (v.shortId dependent ++ " P3 Waiting consumer [blocked]")) plain,
    check "deferred dependents show their status and priority"
      (containsLine (blockText plain "BLOCKS") (v.shortId later ++ " P4 Scheduled consumer") && plain.contains "[deferred]") plain,
    check "nested epic rows expose effective done status"
      (containsLine (blockText plain "CHILDREN") (v.shortId nested ++ " P2 [epic] Nested work [done]")) plain,
    check "open child rows expose open status"
      (containsLine plain "Remaining child [open]") plain,
    check "cancelled child rows expose cancelled status"
      (containsLine plain "Retired child [cancelled]") plain,
    check "child summary counts effective closed direct children only"
      (plain.contains "3/4 direct children closed (75%)") plain,
    check "all-closed children have a complete summary"
      (allClosed.contains "4/4 direct children closed (100%)") allClosed,
    check "no closed children have a zero summary"
      (noneClosed.contains "0/1 direct children closed (0%)") noneClosed,
    check "missing prerequisite does not invent status or priority"
      ((plain.splitOn "\n").any (fun line => line == "  -> " ++ missingLine)) plain,
    check "missing canonical parent is explicitly identified"
      ((missingParent.splitOn "\n").any (fun line => line == "  ^ " ++ missingLine)) missingParent,
    check "related titles cannot inject a new output row or ANSI"
      (plain.contains "RELATED" && plain.contains "Linked" && !plain.contains "\nFORGED"
        && !plain.contains (Char.ofNat 27)) plain,
    check "plain relationship arrows and child connectors are ASCII"
      (plain.contains "  ^ " && plain.contains "  -> " && plain.contains "  <- "
        && plain.contains "  <-> " && !plain.contains '↑' && !plain.contains '→'
        && !plain.contains '←' && !plain.contains '↔' && !plain.contains '└') plain,
    check "Unicode relationships use arrows and retain status words"
      (unicode.contains '↑' && unicode.contains '→' && unicode.contains '←'
        && unicode.contains '↔' && unicode.contains '✓' && unicode.contains "[done]"
        && !unicode.contains (Char.ofNat 27)) unicode,
    check "colored relationships include ANSI and title metadata"
      (colored.contains (Char.ofNat 27) && colored.contains "Finished prerequisite") colored,
    check "show children terminate a cycle with a plain marker"
      (cycle.contains "(cycle)" && !cycle.contains '↺') cycle,
    check "show children mark a shared descendant without rewalking it"
      (shared.contains "(shown above)") shared,
    check "ASCII glyphs and color can be selected independently"
      (coloredAscii.contains (Char.ofNat 27) && coloredAscii.contains "-> "
        && !coloredAscii.contains '↑' && !coloredAscii.contains '→') coloredAscii,
    check "Unicode show uses its cycle marker"
      ((styledShow ⟨.off, .unicode⟩ (mkView (Tl.Kernel.apply s
        (Op.edgeAdd (nested, root, .Parent) (stamp 31)))) root).contains '↺'),
    check "Unicode show marks a shared child"
      ((styledShow ⟨.off, .unicode⟩ (mkView (Tl.Kernel.apply s
        (Op.edgeAdd (openChild, grandchild, .Parent) (stamp 32)))) root).contains '⧉'),
    checkEq "relationship sections have a stable reading order"
      ((plain.splitOn "\n").filter (fun line =>
        ["PARENT", "DEPENDS ON", "CHILDREN", "BLOCKS", "RELATED"].contains line))
      ["PARENT", "DEPENDS ON", "CHILDREN", "BLOCKS", "RELATED"]]
  for label in ["PARENT", "DEPENDS ON", "CHILDREN", "BLOCKS", "RELATED", "direct children closed"] do
    rows := rows ++ [check s!"show omits empty {label} section" (!empty.contains label) empty]
  return rows

/-- The public command carries human relationship rows while JSON retains the
    existing full-ID relationship fields. -/
def cliShowRelationshipTests : IO (List Outcome) := do
  let dir ← freshDir
  let parent ← mkIssue dir "Planning group" ["-p", "1"]
  let prerequisite ← mkIssue dir "Prepare inputs" ["-p", "0"]
  let root ← mkIssue dir "Perform work" ["--parent", "tl-" ++ parent,
    "--blocked-by", "tl-" ++ prerequisite]
  let _ ← run' ["close", "tl-" ++ prerequisite, "--dir", dir, "--as", "done", "--actor", "tester"]
  let dependent ← mkIssue dir "Consume output" ["--blocked-by", "tl-" ++ root, "-p", "3"]
  let child ← mkIssue dir "Small step" ["--parent", "tl-" ++ root]
  let related ← mkIssue dir "Companion work" ["--related", "tl-" ++ root, "-p", "4"]
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  let invoke (flags : Array String) := IO.Process.output {
    cmd := exe.toString, args := #["show", "tl-" ++ root, "--dir", dir] ++ flags }
  let plain ← invoke #["--plain"]
  let unicode ← invoke #["--color=never", "--glyphs=unicode"]
  let colored ← invoke #["--color=always", "--glyphs=unicode"]
  let machine ← invoke #["--json", "--color=always", "--glyphs=unicode"]
  let data := (Json.parse machine.stdout).toOption.bind (fun j => jGet j "data")
  let edges := data.map (fun j => jArr j "dependencies") |>.getD []
  let hasEdge (source target kind : String) := edges.any (fun e =>
    jStr e "from" == some ("tl-" ++ source) && jStr e "to" == some ("tl-" ++ target)
      && jStr e "type" == some kind)
  return [
    check "public plain show lists titled relationships"
      (plain.exitCode == 0 && plain.stdout.contains "Planning group [open]"
        && plain.stdout.contains "Prepare inputs [done]" && plain.stdout.contains "Consume output [blocked]"
        && plain.stdout.contains "Small step [open]" && plain.stdout.contains "Companion work [open]") plain.stdout,
    check "public show includes the direct-child summary"
      (plain.stdout.contains "0/1 direct children closed (0%)") plain.stdout,
    check "public plain show is ANSI-free" (!plain.stdout.contains (Char.ofNat 27)) plain.stdout,
    check "public Unicode show supports arrows without ANSI"
      (unicode.exitCode == 0 && unicode.stdout.contains '↑' && unicode.stdout.contains '→'
        && !unicode.stdout.contains (Char.ofNat 27)) unicode.stdout,
    check "public colored show uses color"
      (colored.exitCode == 0 && colored.stdout.contains (Char.ofNat 27)) colored.stdout,
    check "JSON show remains undecorated" (machine.exitCode == 0 && !machine.stdout.contains (Char.ofNat 27)) machine.stdout,
    checkEq "JSON parent remains a full ID" (data.bind (fun j => jStr j "parent")) (some ("tl-" ++ parent)),
    check "JSON retains closed prerequisite edges with full IDs" (hasEdge prerequisite root "blocks"),
    check "JSON retains dependent edges with full IDs" (hasEdge root dependent "blocks"),
    check "JSON retains child edges with full IDs" (hasEdge root child "parent"),
    check "JSON retains related edges with full IDs"
      (hasEdge root related "related" || hasEdge related root "related"),
    check "JSON relationship entries retain the exact edge schema"
      (edges.length == 5 && edges.all (fun e => jKeys e == ["from", "to", "type"]))]


/-- Explanation serialization and rendering over merge-reachable fixtures.
    Kernel membership and label semantics are proved in Kernel.Why; these
    assertions cover the shell's field projection, wording and tree markers. -/
def whyExplanationTests : List Outcome := Id.run do
  let root := "a000000000000000"
  let child := "b000000000000000"
  let prerequisite := "c000000000000000"
  let nested := "d000000000000000"
  let leaf := "e000000000000000"
  let closed := "f000000000000000"
  let cancelled := "g000000000000000"
  let ignored := "h000000000000000"
  let missing := "j000000000000000"
  let stamp (n : Nat) : Tl.Crdt.Stamp := ⟨n, 7, n⟩
  let mkView (s : State) : View :=
    View.ofLoaded ⟨"", ".tl"⟩
      { state := s, ops := [], refused := [], skipped := [], deferred := [],
        maxHlc := 0, maxDeferredHlc := 0, warnings := [], segmentCount := 0 }
      100 none
  let base := Tl.Kernel.fold [
    Op.create root (stamp 1) { title := some "Release group" },
    Op.create child (stamp 2) { title := some "Blocked child", priority := some (1 : Fin 5) },
    Op.create prerequisite (stamp 3) { title := some "Dependency epic", priority := some (0 : Fin 5) },
    Op.create nested (stamp 4) { title := some "Nested group" },
    Op.create leaf (stamp 5) { title := some ("Leaf\nFORGED" ++ String.singleton (Char.ofNat 27)), status := some .InProgress },
    Op.create closed (stamp 6) { title := some "Finished", status := some .Done },
    Op.create cancelled (stamp 7) { title := some "Abandoned", status := some .Cancelled },
    Op.create ignored (stamp 8) { title := some "Work under cancellation" },
    Op.edgeAdd (root, child, .Parent) (stamp 9),
    Op.edgeAdd (root, nested, .Parent) (stamp 10),
    Op.edgeAdd (nested, leaf, .Parent) (stamp 11),
    Op.edgeAdd (prerequisite, leaf, .Parent) (stamp 12),
    Op.edgeAdd (prerequisite, child, .Blocks) (stamp 13),
    Op.edgeAdd (root, closed, .Parent) (stamp 14),
    Op.edgeAdd (root, cancelled, .Parent) (stamp 15),
    Op.edgeAdd (cancelled, ignored, .Parent) (stamp 16),
    Op.edgeAdd (missing, child, .Blocks) (stamp 17),
    Op.edgeAdd (root, missing, .Parent) (stamp 18)]
  let output (s : State) (i : IssueId) := whyFromView (mkView s) i
  let render (s : State) (i : IssueId) (style : Style := Style.plain) :=
    let out := output s i
    (out.render.map (· style)).getD out.human
  let explanation (out : CmdOut) := (jGet out.data "explanation").getD Json.null
  let nodes (out : CmdOut) := jArr (explanation out) "nodes"
  let edges (out : CmdOut) := jArr (explanation out) "edges"
  let ids (out : CmdOut) := (nodes out).filterMap (fun n => jStr n "id")
  let hasEdge (out : CmdOut) (source target kind : String) := (edges out).any (fun e =>
    jStr e "from" == some (displayId source) && jStr e "to" == some (displayId target)
      && jStr e "kind" == some kind)
  let out := output base root
  let plain := render base root
  let unicode := render base root ⟨.off, .unicode⟩
  let colored := render base root ⟨.on, .unicode⟩
  let asciiColor := render base root ⟨.on, .ascii⟩
  let mixed := Tl.Kernel.apply base (Op.edgeAdd (root, leaf, .Blocks) (stamp 20))
  let parentCycle := Tl.Kernel.apply base (Op.edgeAdd (leaf, root, .Parent) (stamp 21))
  let depCycle := Tl.Kernel.apply base (Op.edgeAdd (child, prerequisite, .Blocks) (stamp 22))
  let dual := Tl.Kernel.apply base (Op.edgeAdd (child, root, .Blocks) (stamp 23))
  let done := Tl.Kernel.apply base (Op.setFields leaf (stamp 24) { status := some .Done })
  let allDone := Tl.Kernel.apply done (Op.setFields child (stamp 25) { status := some .Done })
  let deferred := Tl.Kernel.apply base (Op.setFields child (stamp 26) { deferUntil := some (some 1000) })
  let expired := Tl.Kernel.apply base (Op.setFields child (stamp 27) { deferUntil := some (some 50) })
  let terminalDeps := Tl.Kernel.apply base (Op.edgeAdd (child, closed, .Blocks) (stamp 28))
  let rootLink := Tl.Kernel.apply base (Op.edgeAdd (prerequisite, root, .Blocks) (stamp 29))
  let rootDeferred := Tl.Kernel.apply base (Op.setFields root (stamp 30) { deferUntil := some (some 1000) })
  let selfCycle := Tl.Kernel.apply base (Op.edgeAdd (root, root, .Parent) (stamp 31))
  let deep := Tl.Kernel.apply base (Op.edgeAdd (ignored, prerequisite, .Blocks) (stamp 32))
  let sharedDual := Tl.Kernel.apply base (Op.edgeAdd (leaf, nested, .Blocks) (stamp 34))
  let progressDeferred := Tl.Kernel.apply base (Op.setFields leaf (stamp 33) { deferUntil := some (some 1000) })
  let mut rows := [
    check "epic why keeps dependency-only blockedBy absent" ((jGet out.data "blockedBy").isNone),
    checkEq "explanation object has nodes and edges" (jKeys (explanation out)) ["edges", "nodes"],
    check "explanation edge schema is typed and exact"
      ((edges out).all (fun e => jKeys e == ["from", "kind", "to"])),
    check "parent explanation includes child, dependency epic, nested work and leaf"
      ([root, child, prerequisite, nested, leaf].all (fun x => (ids out).contains (displayId x))),
    check "closed, cancelled and missing endpoints do not produce rows"
      ([closed, cancelled, ignored, missing].all (fun x => !(ids out).contains (displayId x))),
    check "root child link is labelled" (hasEdge out root child "unfinished-child"),
    check "nested epic child link is labelled" (hasEdge out nested leaf "unfinished-child"),
    check "dependency epic reached from child has labelled prerequisite edge"
      (hasEdge out child prerequisite "depends-on"),
    check "dependency epic expands unfinished work" (hasEdge out prerequisite leaf "unfinished-child"),
    checkEq "shared work serializes once" ((ids out).filter (· == displayId leaf)).length 1,
    check "node projection includes priority, stored and effective/display statuses"
      ((nodes out).any (fun n => jStr n "id" == some (displayId child)
        && jNat n "priority" == some 1 && jStr n "status" == some "open"
        && jStr n "effectiveStatus" == some "open" && jStr n "displayStatus" == some "blocked"
        && jBool n "isEpic" == some false)),
    check "plain epic why explains unfinished children"
      (plain.contains "unfinished epic" && !plain.contains "unfinished child: "
        && !plain.contains "depends on: " && plain.contains "Blocked child [blocked]"
        && plain.contains "Dependency epic [open]" && plain.contains "[in_progress]") plain,
    check "plain why marks shared work" (plain.contains "(shown above)") plain,
    check "plain why sanitizes hostile titles" (!plain.contains "\nFORGED" && !plain.contains (Char.ofNat 27)) plain,
    check "JSON why sanitizes hostile titles"
      ((nodes out).all (fun n => (jStr n "title").all (fun t => !t.contains '\n' && !t.contains (Char.ofNat 27)))),
    check "Unicode why has tree and shared markers without color"
      (unicode.contains '└' && unicode.contains '⧉' && !unicode.contains (Char.ofNat 27)) unicode,
    check "why color is independent of glyphs"
      (colored.contains (Char.ofNat 27) && asciiColor.contains (Char.ofNat 27)
        && !asciiColor.contains '└'),
    check "both edge meanings survive for the same endpoints"
      (hasEdge (output dual root) root child "unfinished-child"
        && hasEdge (output dual root) root child "depends-on"),
    check "legacy child blocker rows retain exact schema and direct flags"
      (let oldRows := jArr (output deep child).data "blockedBy"
       oldRows.length == 2 && oldRows.all (fun n =>
         jKeys n == ["direct", "effectiveStatus", "id", "status", "title"])
         && oldRows.any (fun n => jStr n "id" == some (displayId prerequisite) && jBool n "direct" == some true)
         && oldRows.any (fun n => jStr n "id" == some (displayId ignored) && jBool n "direct" == some false)),
    check "epic explanation follows a multi-hop dependency chain beneath its child"
      (hasEdge (output deep root) prerequisite ignored "depends-on"
        && (render deep root).contains "Work under cancellation"),
    check "dual-labelled child has one JSON node and one human row"
      (((ids (output dual root)).filter (· == displayId child)).length == 1
        && ((render dual root).splitOn "Blocked child").length == 2
        && !(render dual root).contains "depends on:"),
    check "dual-labelled child renders once in Unicode and color modes"
      ([Style.mk .off .unicode, Style.mk .on .unicode, Style.mk .on .ascii].all (fun st =>
        let text := render dual root st
        (text.splitOn "Blocked child").length == 2
          && !text.contains "depends on:" && !text.contains "unfinished child:")),

    check "in-progress root retains its future deadline explanation"
      ((render progressDeferred leaf).contains "is in progress"
        && (render progressDeferred leaf).contains "Deferred until"),
    check "already-shared target has one row under its next parent"
      (let text := render sharedDual root
       (text.splitOn "Leaf").length == 3
         && (text.splitOn "\n").any (fun line =>
           line.contains "Leaf" && line.contains "(shown above)")),
    check "completed epic gives its actual completion reason"
      ((render allDone root).contains "is complete; all children are closed"),
    check "completed epic explanation contains only its root"
      ((ids (output allDone root)) == [displayId root] && (edges (output allDone root)).isEmpty),
    check "cancelled epic gives cancellation reason and no child tree"
      ((render base cancelled).contains "is cancelled" && !(render base cancelled).contains "Work under cancellation"),
    check "cancelled epic JSON retains only the root" (ids (output base cancelled) == [displayId cancelled]),
    check "done task with historical blockers explains done"
      ((render terminalDeps closed).contains "is done" && !(render terminalDeps closed).contains "Blocked child"),
    check "legacy blockedBy remains unchanged for a closed root with dependencies"
      (!(jArr (output terminalDeps closed).data "blockedBy").isEmpty
        && (edges (output terminalDeps closed)).isEmpty),
    check "in-progress task gets concrete reason" ((render base leaf).contains "is in progress"),
    check "blocked task gets concrete reason" ((render base child).contains "is blocked"),
    check "deferred task gets reason and deadline"
      ((render deferred child).contains "is deferred" && (render deferred child).contains "Deferred until"),
    check "deferred node carries a machine-readable deadline"
      ((nodes (output deferred root)).any (fun n => jStr n "id" == some (displayId child)
        && jStr n "displayStatus" == some "deferred" && (jStr n "deferUntil").isSome)),
    check "expired defer is omitted from reason and node"
      (!(render expired child).contains "Deferred until"
        && (nodes (output expired child)).all (fun n => (jGet n "deferUntil").isNone)),
    check "epic defer and child completion reasons are both shown"
      ((render rootDeferred root).contains "unfinished epic" && (render rootDeferred root).contains "Deferred until"),
    check "epic direct dependencies stay separately labelled"
      (hasEdge (output rootLink root) root prerequisite "depends-on"
        && hasEdge (output rootLink root) root child "unfinished-child"),
    check "ready response retains minimal schema"
      (jKeys (output base ignored).data == ["id", "ready"]
        && (render base ignored).contains "is ready"),
    check "closed prerequisite stops expansion when its epic rolls up"
      (!(ids (output done child)).contains (displayId prerequisite))]
  for (name, s, query) in [("mixed", mixed, root), ("parent", parentCycle, root),
      ("dependency", depCycle, child), ("self", selfCycle, root)] do
    let ascii := render s query
    let uni := render s query ⟨.off, .unicode⟩
    rows := rows ++ [
      check s!"{name} cycle has an ASCII marker" (ascii.contains "(cycle)" && !ascii.contains '↺') ascii,
      check s!"{name} cycle has a Unicode marker" (uni.contains '↺') uni,
      checkEq s!"{name} cycle serializes root once"
        ((ids (output s query)).filter (· == displayId query)).length 1]
  return rows

/-- End-to-end graph output, flag handling and root errors through the binary. -/
def cliWhyExplanationTests : IO (List Outcome) := do
  let dir ← freshDir
  let epic ← mkIssue dir "Delivery epic"
  let blocker ← mkIssue dir "Prepare dependency" ["-p", "0"]
  let child ← mkIssue dir "Implement child" ["--parent", "tl-" ++ epic,
    "--blocked-by", "tl-" ++ blocker]
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  let invoke (args : Array String) := IO.Process.output {
    cmd := exe.toString, args := #["why", "tl-" ++ epic, "--dir", dir] ++ args }
  let plain ← invoke #["--plain"]
  let unicode ← invoke #["--color=never", "--glyphs=unicode"]
  let colored ← invoke #["--color=always", "--glyphs=ascii"]
  let machine ← invoke #["--json", "--color=always", "--glyphs=unicode"]
  let data := (Json.parse machine.stdout).toOption.bind (fun j => jGet j "data")
  let exp := data.bind (fun j => jGet j "explanation")
  let edges := exp.map (fun j => jArr j "edges") |>.getD []
  let mut rows := [
    check "public epic why shows child and its dependency"
      (plain.exitCode == 0 && !plain.stdout.contains "unfinished child: "
        && plain.stdout.contains "Implement child" && !plain.stdout.contains "depends on: "
        && plain.stdout.contains "Prepare dependency") plain.stdout,
    check "public plain why is ANSI-free" (!plain.stdout.contains (Char.ofNat 27)),
    check "public Unicode why" (unicode.exitCode == 0 && unicode.stdout.contains '└'
      && !unicode.stdout.contains (Char.ofNat 27)),
    check "public colored ASCII why" (colored.exitCode == 0 && colored.stdout.contains (Char.ofNat 27)
      && !colored.stdout.contains '└'),
    check "public JSON why is undecorated" (machine.exitCode == 0 && !machine.stdout.contains (Char.ofNat 27)),
    check "public JSON preserves blockedBy omission" (data.any (fun j => (jGet j "blockedBy").isNone)),
    check "public JSON describes both typed edges with full IDs"
      (edges.length == 2 && edges.any (fun e => jStr e "from" == some (displayId epic)
          && jStr e "to" == some (displayId child) && jStr e "kind" == some "unfinished-child")
        && edges.any (fun e => jStr e "from" == some (displayId child)
          && jStr e "to" == some (displayId blocker) && jStr e "kind" == some "depends-on"))]
  rows := rows ++ [← expectErr "why missing root retains not-found"
    ["why", "not-a-known-slug", "--dir", dir] .notFound,
    ← expectErr "why missing argument retains usage" ["why", "--dir", dir] .usage]
  return rows

/-- Unblocks uses the shared task style through the public binary, while its
    JSON and ready-difference membership remain independent of decoration. -/
def cliUnblocksStyleTests : IO (List Outcome) := do
  let dir ← freshDir
  let hub ← mkIssue dir "Prepare interface"
  let esc := String.singleton (Char.ofNat 27)
  let first ← mkIssue dir ("Implement parser\n" ++ esc ++ "[31murgent")
    ["-p", "0", "--blocked-by", "tl-" ++ hub]
  let second ← mkIssue dir "Write examples" ["-p", "3", "--blocked-by", "tl-" ++ hub]
  let _ ← mkIssue dir "Later integration" ["--blocked-by", "tl-" ++ first]
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  let invoke (id : String) (args : Array String) := IO.Process.output {
    cmd := exe.toString, args := #["unblocks", "tl-" ++ id, "--dir", dir] ++ args }
  let plain ← invoke hub #["--plain"]
  let unicode ← invoke hub #["--color=never", "--glyphs=unicode"]
  let colored ← invoke hub #["--color=always", "--glyphs=unicode"]
  let asciiColor ← invoke hub #["--color=always", "--glyphs=ascii"]
  let noColor ← IO.Process.output {
    cmd := exe.toString,
    args := #["unblocks", "tl-" ++ hub, "--dir", dir, "--glyphs=unicode"],
    env := #[("NO_COLOR", some "1")] }
  let machine ← invoke hub #["--json", "--color=always", "--glyphs=unicode"]
  let machinePlain ← invoke hub #["--json", "--plain"]
  let empty ← invoke second #["--color=always", "--glyphs=unicode"]
  let v ← (loadView (some dir)).run
  let fallbackOk := match v with
    | .ok view => styledUnblocks Style.plain view hub [first, second]
        |>.contains " [blocked]"
    | .error _ => false
  let mut rows := [
    check "unblocks plain rows carry glyph priority and current status"
      (plain.exitCode == 0 && plain.stdout.contains "  ! "
        && plain.stdout.contains " P0 " && plain.stdout.contains " P3 Write examples [blocked]"
        && !plain.stdout.contains (Char.ofNat 27)) plain.stdout,
    check "unblocks Unicode without color uses blocked glyph"
      (unicode.exitCode == 0 && unicode.stdout.contains "  ● "
        && !unicode.stdout.contains (Char.ofNat 27)) unicode.stdout,
    check "unblocks colors status and priority with the shared palette"
      (colored.exitCode == 0 && colored.stdout.contains (esc ++ "[31m●")
        && colored.stdout.contains (esc ++ "[1;31mP0")
        && colored.stdout.contains (esc ++ "[2mP3")
        && colored.stdout.contains (esc ++ "[2m [blocked]")) colored.stdout,
    check "unblocks color and ASCII are independent"
      (asciiColor.exitCode == 0 && asciiColor.stdout.contains (esc ++ "[31m!")
        && !asciiColor.stdout.contains '●') asciiColor.stdout,
    check "unblocks honors NO_COLOR"
      (noColor.exitCode == 0 && noColor.stdout.contains '●'
        && !noColor.stdout.contains (Char.ofNat 27)) noColor.stdout,
    check "unblocks retains full queried ID and short row IDs"
      (plain.stdout.contains (displayId hub) && !plain.stdout.contains (displayId first)
        && !plain.stdout.contains (displayId second)) plain.stdout,
    check "unblocks sanitizes titles to one terminal line"
      (plain.stdout.contains "Implement parser" && plain.stdout.contains "urgent"
        && (plain.stdout.splitOn "\n").length == 4) plain.stdout,
    check "unblocks excludes dependents that would remain blocked"
      (!plain.stdout.contains "Later integration") plain.stdout,
    check "unblocks styling leaves JSON identical"
      (machine.exitCode == 0 && machinePlain.exitCode == 0
        && machine.stdout == machinePlain.stdout && !machine.stdout.contains (Char.ofNat 27)),
    check "unblocks empty result retains its explanation"
      (empty.exitCode == 0 && empty.stdout ==
        s!"closing {displayId second} would free nothing right now (no dependent becomes ready)\n") empty.stdout,
    check "unblocks plain fallback uses shared status rows" fallbackOk]
  rows := rows ++ [← expectErr "unblocks missing root retains not-found"
    ["unblocks", "not-a-known-slug", "--dir", dir] .notFound,
    ← expectErr "unblocks missing argument retains usage" ["unblocks", "--dir", dir] .usage]
  return rows

/-- The canonical-parent LWW tie-break: with two surviving parent edges the
    display parent is the one whose greatest add-tag is LWW-greater — on both
    the spec form and the hoisted-view form. -/
def canonicalParentTieTests : List Outcome :=
  let pOld := "e000000000000000"
  let pNew := "f000000000000000"
  let child := "g000000000000000"
  let s := Tl.Kernel.fold [
    Op.create pOld ⟨10, 7, 1⟩ { title := some "old" },
    Op.create pNew ⟨11, 7, 2⟩ { title := some "new" },
    Op.create child ⟨12, 7, 3⟩ { title := some "kid" },
    Op.edgeAdd (pOld, child, .Parent) ⟨20, 7, 4⟩,
    Op.edgeAdd (pNew, child, .Parent) ⟨21, 7, 5⟩]
  let v : View :=
    View.ofLoaded ⟨"", ".tl"⟩
      { state := s, ops := [], refused := [], skipped := [], deferred := [],
        maxHlc := 0, maxDeferredHlc := 0, warnings := [], segmentCount := 0 }
      0 none
  -- a parent edge to an absent child (dangling): parentEdges drops it, so the
  -- fast presence-filter must too
  let sDangling := Tl.Kernel.fold [
    Op.create pOld ⟨10, 7, 1⟩ { title := some "p" },
    Op.edgeAdd (pOld, child, .Parent) ⟨20, 7, 4⟩,
    Op.edgeAdd (pOld, "h000000000000000", .Parent) ⟨21, 7, 5⟩]  -- child & h absent
  -- the tag-universe fix (ADR-0003 §4 "surviving"): pA's p→kid edge is present
  -- only via its low live tag `low` (a concurrent re-add at `high` was later
  -- removed, observing only `high`); pB's edge is present at `mid`, with
  -- low < mid < high. Ranking by the *live* max makes pB (mid) win; ranking by
  -- all observed tags would pick pA (its tombstoned high) — the bug this fixes.
  let pA := "e000000000000000"
  let pB := "f000000000000000"
  let kid := "d000000000000000"
  let low := (⟨20, 7, 4⟩ : Tl.Crdt.Stamp)
  let mid := (⟨25, 7, 6⟩ : Tl.Crdt.Stamp)
  let high := (⟨30, 7, 9⟩ : Tl.Crdt.Stamp)
  let sBug := Tl.Kernel.fold [
    Op.create pA ⟨10, 7, 1⟩ { title := some "A" },
    Op.create pB ⟨11, 7, 2⟩ { title := some "B" },
    Op.create kid ⟨12, 7, 3⟩ { title := some "kid" },
    Op.edgeAdd (pA, kid, .Parent) low,
    Op.edgeAdd (pA, kid, .Parent) high,                      -- concurrent same-edge re-add
    Op.edgeRemove (pA, kid, .Parent) (Tl.Crdt.FinSet.singleton high),  -- observed only `high`
    Op.edgeAdd (pB, kid, .Parent) mid]
  let vBug : View :=
    View.ofLoaded ⟨"", ".tl"⟩
      { state := sBug, ops := [], refused := [], skipped := [], deferred := [],
        maxHlc := 0, maxDeferredHlc := 0, warnings := [], segmentCount := 0 }
      0 none
  -- an explicit parentId tie-break: two surviving parent edges with the *same*
  -- max live tag (identical stamps — a collision the join tolerates). The pick
  -- is the greater parentId ("f…" > "e…"), deterministic regardless of
  -- enumeration order — replacing the old later-enumerated-wins accident.
  let sameTag := (⟨40, 7, 1⟩ : Tl.Crdt.Stamp)
  let sTie := Tl.Kernel.fold [
    Op.create pA ⟨10, 7, 1⟩ { title := some "A" },
    Op.create pB ⟨11, 7, 2⟩ { title := some "B" },
    Op.create kid ⟨12, 7, 3⟩ { title := some "kid" },
    Op.edgeAdd (pA, kid, .Parent) sameTag,
    Op.edgeAdd (pB, kid, .Parent) sameTag]
  [ check "canonicalParent picks the LWW-greatest surviving parent edge"
      (s.canonicalParent child == some pNew),
    check "canonicalParentE agrees with the spec form"
      (canonicalParentE v child == s.canonicalParent child),
    check "canonicalParent ranks by the live tag, not a tombstoned higher one"
      (sBug.canonicalParent kid == some pB),
    check "the low-surviving-tag edge is still present (add-wins over the observed remove)"
      (decide (sBug.edges.Present (pA, kid, .Parent))),
    check "canonicalParentE agrees on the live-tag ranking"
      (canonicalParentE vBug kid == sBug.canonicalParent kid),
    check "equal live tags break to the greater parent id, not enumeration order"
      (sTie.canonicalParent kid == some pB),
    -- the loadView optimization: parentEdgesFast = State.parentEdges (same list),
    -- so v.pedges stays exactly the spec list every kernel function expects
    check "parentEdgesFast = parentEdges (present children)"
      (s.parentEdgesFast == s.parentEdges),
    check "parentEdgesFast = parentEdges (drops dangling-child edges)"
      (sDangling.parentEdgesFast == sDangling.parentEdges
        && sDangling.parentEdges.isEmpty) ]

/-- The indexed-view row accessors (ADR-0024) equal — pointwise, on every present
    issue — the spec accessors they replace, over a folded state exercising an
    epic, a done child, a blocked issue, a deferred issue, a multi-parent child,
    and a `duplicate-of`. The per-issue bridges are proved in the kernel
    (`issueDataH_eq`/`isReadyFastH_eq`/`blocksByTarget_eq`/…); this is the
    shell-tier pin that the CLI's `View` helpers compose them faithfully (the
    per-row Θ(N²)/Θ(N·E) → O(N) routing of `issueRow`/`issueObj`/`styledLine`/
    `list`/`stats`/`doctor`). -/
def rowAccessorAgreementTests : List Outcome :=
  let st (n : Nat) : Tl.Crdt.Stamp := ⟨n, 7, n⟩
  let a := "a000000000000000"; let b := "b000000000000000"; let c := "c000000000000000"
  let d := "d000000000000000"; let e := "e000000000000000"; let f := "f000000000000000"
  let g := "g000000000000000"; let h := "h000000000000000"
  let now := 1000000
  let s := Tl.Kernel.fold [
    Op.create a (st 1) { title := some "epic A" },
    Op.create b (st 2) { title := some "B" },
    Op.create c (st 3) { title := some "C" },
    Op.create d (st 4) { title := some "D" },
    Op.create e (st 5) { title := some "E" },
    Op.create f (st 6) { title := some "F" },
    Op.create g (st 7) { title := some "epic G" },
    Op.create h (st 8) { title := some "H" },
    Op.edgeAdd (a, b, .Parent) (st 9),
    Op.edgeAdd (a, c, .Parent) (st 10),
    Op.edgeAdd (a, f, .Parent) (st 11),
    Op.edgeAdd (g, f, .Parent) (st 12),       -- f is multi-parent (a and g)
    Op.edgeAdd (b, d, .Blocks) (st 13),       -- b blocks d (b open ⇒ d blocked)
    Op.setFields c (st 14) { status := some .Done },
    Op.setFields e (st 15) { deferUntil := some (some 2000000) },  -- 2000000 > now ⇒ deferred
    Op.metaSet h (st 16) "duplicate-of" (some a)]
  let rollup := s.effStatusAll
  let edges := s.presentEdges
  let pedges := s.parentEdges
  -- Nonempty provenance exercises hashed lookups on both present and absent entries.
  let ops : List ParsedOp :=
    [{ v := 1, op := .create a {}, stamp := ⟨100, 7, 5⟩, actor := some "alice" },
     { v := 1, op := .create d {}, stamp := ⟨150, 8, 9⟩, actor := some "bob" },
     { v := 1, op := .claim d "bob", stamp := ⟨400, 8, 10⟩, actor := some "bob" }]
  let v := View.ofLoaded ⟨"", ".tl"⟩
    { state := s, ops, refused := [], skipped := [], deferred := [],
      maxHlc := 0, maxDeferredHlc := 0, warnings := [], segmentCount := 0 }
    now none
  s.presentIssues.map (fun i =>
    let dh := v.issueData i
    let ds := s.issueData i
    let pa := v.provFor i
    let pb := provenanceOf ops i
    check s!"row accessors ≡ spec for {i}"
      (  (dh.statusOf == ds.statusOf)
      && (dh.priorityOf == ds.priorityOf)
      && (dh.deferUntilOf == ds.deferUntilOf)
      && (dh.title.value == ds.title.value)
      && ((v.effStatus i).value == State.effStatusWith rollup s i)
      && (v.effClosed i == State.effClosedWith rollup s i)
      && (v.isEpic i == !(State.kidsOfEdges pedges i).isEmpty)
      && (v.kids i == State.kidsOfEdges pedges i)
      && (v.ready i == State.isReadyFast rollup edges pedges s now i)
      && (v.blocked i == blockedOf rollup edges s i)
      && (v.deferred i == deferredOf s now i)
      && (v.blockers i == State.blockersOfE edges i)
      && (v.dependents i == State.dependentsOfE edges i)
      && (v.has i == decide (s.hasIssue i))
      && (v.duplicateOf i == duplicateOf s i)
      && (canonicalParentE v i == s.canonicalParent i)
      && (pa.createdAt == pb.createdAt
          && pa.lastClaim == pb.lastClaim
          && pa.createdBy == pb.createdBy && pa.createdReplica == pb.createdReplica)))

/-- `readyRanked` and `View.ofLoaded` over a folded state, in-process: the two
    production definitions the read-facet theorems (`Tl/Cli/Commands/Lists.lean`) are
    stated about, exercised on the *compiled* code the way the kernel property
    tests exercise the compiled kernel — the theorems are the evidence for the
    algebra, this is the regression net that compilation preserved it and that
    the constructor's fields are what the bridges say. `cliReadyFacetTests`
    covers the same ground through the binary (flag parsing, echo, JSON). -/
def readyRankedTests : List Outcome :=
  let st (n : Nat) : Tl.Crdt.Stamp := ⟨n, 7, n⟩
  let a := "a000000000000000"; let b := "b000000000000000"; let c := "c000000000000000"
  let now := 1000000
  let s := Tl.Kernel.fold [
    Op.create a (st 1) { title := some "A", priority := some (0 : Fin 5) },
    Op.create b (st 2) { title := some "B", priority := some (2 : Fin 5) },
    Op.create c (st 3) { title := some "C", priority := some (1 : Fin 5) },
    Op.labelAdd a "x" (st 4),
    Op.labelAdd b "x" (st 5)]
  let loaded : Loaded :=
    { state := s, ops := [], refused := [], skipped := [], deferred := [],
      maxHlc := 0, maxDeferredHlc := 0, warnings := [], segmentCount := 0 }
  let v := View.ofLoaded ⟨"", ".tl"⟩ loaded now none
  let queue := State.readyFast v.rollup v.state v.now
  let labelled := readyRanked v [labelFacet v ["x"]]
  let labelledAssigned := readyRanked v [labelFacet v ["x"], assigneeFacet v ["ann"]]
  let bothLabels := readyRanked v [labelFacet v ["x", "y"]]
  [ check "View.ofLoaded hoists its own state's rollup/present/data"
      (v.present == s.presentIssues
        && s.presentIssues.all (fun i =>
             (v.effStatus i).value == State.effStatusWith s.effStatusAll s i
             && (v.issueData i).statusOf == (s.issueData i).statusOf
             && (v.issueData i).priorityOf == (s.issueData i).priorityOf
             && (v.issueData i).labels.presentElements == (s.issueData i).labels.presentElements))
      s!"{v.present}",
    -- no facet in play ⇒ the ranked queue verbatim (not a reordered or
    -- deduplicated copy), which is `applyFacets_eq_self_of_inactive` compiled
    check "readyRanked with no active facet is the ranked queue verbatim"
      (readyRanked v [] == queue
        && readyRanked v [labelFacet v [], assigneeFacet v []] == queue)
      s!"{queue}",
    -- filters to the carriers, in the queue's own order (p0 before p2)
    check "readyRanked --label keeps carriers in ranked order"
      (labelled == [a, b]) s!"{labelled}",
    -- and never adds a row the unfiltered queue did not have
    check "readyRanked --label cannot widen the queue"
      (labelled.all queue.contains && labelled.length ≤ queue.length) s!"{labelled}",
    -- different facets AND: an unassigned carrier fails the assignee facet
    check "readyRanked composes the two shared facets with AND"
      (labelledAssigned.isEmpty
        && readyRanked v [labelFacet v ["x"], assigneeFacet v []] == [a, b])
      s!"{labelledAssigned}",
    -- both repeats of --label must match (AND within the facet)
    check "readyRanked --label repeats are AND" bothLabels.isEmpty s!"{bothLabels}",
    -- the cap `cmdReady` renders from: 0 means uncapped, and an over-large or
    -- exact limit is the whole queue rather than a truncation
    check "readyPage 0 is the uncapped queue"
      (readyPage queue 0 == queue) s!"{readyPage queue 0}",
    check "readyPage caps to the ranked head"
      (readyPage queue 1 == [a] && readyPage queue 2 == [a, c]) s!"{readyPage queue 2}",
    check "readyPage past the end is the whole queue"
      (readyPage queue queue.length == queue && readyPage queue 99 == queue)
      s!"{readyPage queue 99}" ]

/-- The default `--limit` is 50 (was 10) for `ready` and `list`: 11 plain issues
    — all open, unblocked, top-level — must all show with no explicit flag. Under
    the old default of 10 the items array would cap at 10; the literal 50 lives in
    `Tl/Cli/Main.lean`. `count` always reports the true total. -/
def cliDefaultLimitTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  for k in [0:11] do
    let _ ← mkIssue dir s!"issue {k}"
  o := o ++ [← expectData "ready default limit shows all 11 (>10)" ["ready", "--dir", dir]
    (fun j => jNat j "count" == some 11 && (jArr j "items").length == 11)]
  o := o ++ [← expectData "list default limit shows all 11 (>10)" ["list", "--dir", dir]
    (fun j => jNat j "count" == some 11 && (jArr j "items").length == 11)]
  -- the tree view caps rendered rows, not roots: one epic + 6 children is 7 rows
  -- under a single root, so `--limit 3` shows 3 rows + a truncation footer — not
  -- the whole subtree (which the old root-capping would have rendered in full).
  let dirT ← freshDir
  let epic ← mkIssue dirT "Epic root"
  for k in [0:6] do
    let _ ← mkIssue dirT s!"kid {k}" ["--parent", "tl-" ++ epic]
  match ← run' ["list", "--dir", dirT, "--limit", "3"] with
  | .ok out =>
    let plain := (out.render.map (· Style.plain)).getD out.human
    o := o ++
      [check "tree --limit caps rows and discloses truncation"
         ((plain.splitOn "Showing 3 of 7").length > 1) plain,
       check "tree --limit renders exactly the capped rows (epic + 2 kids)"
         ((plain.splitOn "kid ").length == 3) plain]
  | .error e => o := o ++ [{ name := "tree limit rows", passed := false, msg := e.message }]
  return o

/-- Short display ids (ADR-0017/0018): human one-line rows render `tl-` + the
    shortest prefix unambiguous over the present set (floor `shortIdFloor`), JSON
    keeps the full id, and a rendered short id resolves as a command argument. -/
def cliShortIdTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- the pure prefix-length algorithm: floor honored, collisions extend, and
  -- every emitted prefix is unique over the set (so it resolves)
  let ids := ["aaaa0zzz", "aaaa1zzz", "bcde0000"]
  let lens := shortIdLens ids
  let prefixOf := fun (i : IssueId) => String.ofList (i.toList.take ((lens[i]?).getD i.length))
  o := o ++
    [check "shortIdLens floors a lone-prefix id at shortIdFloor"
       ((lens["bcde0000"]?).getD 0 == shortIdFloor) s!"got {(lens["bcde0000"]?).getD 0}",
     check "shortIdLens extends past the floor on a shared prefix"
       ((lens["aaaa0zzz"]?).getD 0 == 5 && (lens["aaaa1zzz"]?).getD 0 == 5)
       s!"a0={(lens["aaaa0zzz"]?).getD 0} a1={(lens["aaaa1zzz"]?).getD 0}",
     check "every shortIdLens prefix is unambiguous over the set"
       (ids.all (fun i => (ids.filter (·.startsWith (prefixOf i))).length == 1)) "a prefix matched >1 id"]
  -- a single-issue repo: the human row drops the full id for the floor-length
  -- prefix, and that prefix resolves back to the full id
  let dir ← freshDir
  let a ← mkIssue dir "Solo issue"
  let floorPref := "tl-" ++ String.ofList (a.toList.take shortIdFloor)
  match ← run' ["list", "--dir", dir] with
  | .ok out =>
    let plain := (out.render.map (· Style.plain)).getD out.human
    o := o ++
      [check "human list omits the full id (shortened)" ((plain.splitOn ("tl-" ++ a)).length == 1) plain,
       check "human list shows the floor-length prefix" ((plain.splitOn floorPref).length > 1) plain]
  | .error e => o := o ++ [{ name := "short id list render", passed := false, msg := e.message }]
  o := o ++ [← expectData "a rendered short id resolves as a command arg"
    ["show", floorPref, "--dir", dir] (fun j => jStr j "id" == some ("tl-" ++ a))]
  o := o ++ [← expectData "--json keeps the full id" ["list", "--dir", dir]
    (fun j => (jArr j "items").any (fun it => jStr it "id" == some ("tl-" ++ a)))]
  return o

/-- Sync posture (ADR-0011 §2): `doctor` owns a local-only sync row (upstream /
    lastSync / ahead, no remote contact), and `ready` shows a staleness advisory
    when behind/never-synced. `--sync` (= sync-then-run) reconciles first and
    suppresses the advisory. No remote is contacted except by an explicit sync. -/
def cliSyncPostureTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let syncRow := fun (out : CmdOut) => (jArr out.data "checks").find? (fun c => jStr c "name" == some "sync")
  -- (1) outside a git repo / no remote: doctor sync row = no-upstream, ready clean
  let dir ← freshDir
  let _ ← mkIssue dir "Solo task"
  match ← run' ["doctor", "--dir", dir] with
  | .ok out =>
    o := o ++
      [check "doctor has a sync row" (syncRow out).isSome "no sync row",
       check "no remote ⇒ upstream null" ((syncRow out).bind (fun c => jGet c "upstream") == some Json.null)
         (toString ((syncRow out).map (·.compress)))]
  | .error e => o := o ++ [{ name := "doctor sync row (no remote)", passed := false, msg := e.message }]
  o := o ++ [← expectData "ready: no advisory without a remote" ["ready", "--dir", dir]
    (fun j => jGet j "staleness" == some Json.null)]
  -- (2) a git repo with a bare remote, never synced
  let root ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] }
  let tldir := (root / ".tl").toString
  let _ ← run' ["init", "--dir", tldir]
  let bare ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", bare.toString, "init", "-q", "--bare"] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "remote", "add", "origin", bare.toString] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "config", "protocol.file.allow", "always"] }
  let _ ← run' ["create", "Remote task", "--dir", tldir, "--actor", "t"]
  match ← run' ["doctor", "--dir", tldir] with
  | .ok out =>
    o := o ++
      [check "doctor: upstream resolves to origin" ((syncRow out).bind (jStr · "upstream") == some "origin")
         (toString ((syncRow out).map (·.compress))),
       check "doctor: never-synced warns" ((syncRow out).bind (jStr · "status") == some "warn") "",
       check "doctor: lastSync null before any sync" ((syncRow out).bind (fun c => jGet c "lastSync") == some Json.null) ""]
  | .error e => o := o ++ [{ name := "doctor sync row (remote)", passed := false, msg := e.message }]
  o := o ++ [← expectData "ready: never-synced advisory" ["ready", "--dir", tldir]
    (fun j => match jStr j "staleness" with | some s => (s.splitOn "never synced").length > 1 | none => false)]
  -- (3) after a sync: lastSync recorded, ahead 0, doctor ok, ready clean.
  -- A recording sink pins the progress-notice wiring (`syncProgressSink`):
  -- the sync fires it exactly once with the resolved remote name.
  let fired ← IO.mkRef ([] : List String)
  syncProgressSink.set (fun rm => fired.modify (· ++ [rm]))
  let _ ← run' ["sync", "--dir", tldir]
  o := o ++ [check "sync fires the progress sink once with the resolved remote"
    ((← fired.get) == ["origin"]) (String.intercalate "," (← fired.get))]
  -- a local-only sync (no git repo ⇒ no remote resolves) must not fire the sink
  fired.set []
  let _ ← run' ["sync", "--dir", dir]
  o := o ++ [check "a local-only sync does not fire the progress sink"
    ((← fired.get).isEmpty) (String.intercalate "," (← fired.get))]
  syncProgressSink.set (fun _ => pure ())  -- restore the suite's silent sink
  match ← run' ["doctor", "--dir", tldir] with
  | .ok out =>
    o := o ++
      [check "doctor: lastSync set after sync" ((syncRow out).bind (jStr · "lastSync")).isSome "",
       check "doctor: ahead 0 right after sync" ((syncRow out).bind (jNat · "ahead") == some 0) out.data.compress,
       check "doctor: ok after sync" ((syncRow out).bind (jStr · "status") == some "ok") ""]
  | .error e => o := o ++ [{ name := "doctor sync row (post-sync)", passed := false, msg := e.message }]
  o := o ++ [← expectData "ready: advisory cleared after sync" ["ready", "--dir", tldir]
    (fun j => jGet j "staleness" == some Json.null)]
  -- (3b) a local write after sync ⇒ segment-based ahead > 0 (the main-repo fix:
  -- writes don't advance refs/tl/log, so a commit-count would read a false 0)
  let _ ← mkIssue tldir "Written after sync"
  match ← run' ["doctor", "--dir", tldir] with
  | .ok out =>
    o := o ++
      [check "doctor: ahead counts unsynced local ops" (((syncRow out).bind (jNat · "ahead")).getD 0 > 0) out.data.compress,
       check "doctor: warns on unsynced ops" ((syncRow out).bind (jStr · "status") == some "warn") "",
       check "doctor: no degenerate behind field" ((syncRow out).bind (fun c => jGet c "behind")).isNone ""]
  | .error e => o := o ++ [{ name := "doctor ahead>0", passed := false, msg := e.message }]
  o := o ++ [← expectData "ready: unsynced-ops advisory" ["ready", "--dir", tldir]
    (fun j => match jStr j "staleness" with | some s => (s.splitOn "local change").length > 1 | none => false)]
  -- (4) stale-by-time: re-sync (ahead→0), then age the marker keeping the real
  -- tip, so the time branch (not the ahead branch) drives the advisory
  let _ ← run' ["sync", "--dir", tldir]
  let tipOut ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "rev-parse", "refs/tl/log"] }
  IO.FS.writeFile (root / ".tl" / "local" / "last-sync") s!"1000 {tipOut.stdout.trimAscii.toString}\n"
  o := o ++ [← expectData "ready: stale-by-time advisory" ["ready", "--dir", tldir]
    (fun j => match jStr j "staleness" with | some s => (s.splitOn "ago").length > 1 | none => false)]
  -- (5) --sync reconciles first: advisory suppressed, doctor reports the reconcile
  o := o ++ [← expectData "ready --sync suppresses the advisory" ["ready", "--dir", tldir, "--sync"]
    (fun j => jGet j "staleness" == some Json.null)]
  match ← run' ["doctor", "--dir", tldir, "--sync"] with
  | .ok out =>
    o := o ++
      [check "doctor --sync refreshes lastSync" ((syncRow out).bind (jStr · "lastSync")).isSome "",
       check "doctor --sync reports the reconcile result" ((syncRow out).bind (jBool · "reconciled") == some true) out.data.compress,
       check "doctor --sync names the reconcile" (((((syncRow out).bind (jStr · "message")).getD "").splitOn "reconciled").length > 1) ""]
  | .error e => o := o ++ [{ name := "doctor --sync", passed := false, msg := e.message }]
  return o

/-- claim freshness (ADR-0001 §5): `--sync` reconciles around the take (fetch,
    claim, push), `--verify` re-checks against the freshest reachable state first
    (warn-and-degrade with no remote). Both keep the not-claimable guard. -/
def cliClaimSyncTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- git repo + bare remote + a ready issue
  let root ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] }
  let tldir := (root / ".tl").toString
  let _ ← run' ["init", "--dir", tldir]
  let bare ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", bare.toString, "init", "-q", "--bare"] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "remote", "add", "origin", bare.toString] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "config", "protocol.file.allow", "always"] }
  let a ← mkIssue tldir "Claimable"
  match ← run' ["claim", "tl-" ++ a, "--dir", tldir, "--sync", "--actor", "ann"] with
  | .ok out =>
    o := o ++ [check "claim --sync wins the take"
                 ((jGet out.data "claim").bind (jStr · "outcome") == some "won") out.data.compress]
  | .error e => o := o ++ [{ name := "claim --sync", passed := false, msg := e.message }]
  let ls ← IO.Process.output { cmd := "git", args := #["-c", "protocol.file.allow=always", "ls-remote", bare.toString, "refs/tl/log"] }
  o := o ++ [check "claim --sync published to the remote" (!ls.stdout.trimAscii.isEmpty) ls.stdout]
  -- --verify with no remote: succeeds and warns it degraded to local
  let dir ← freshDir
  let b ← mkIssue dir "Local claimable"
  match ← run' ["claim", "tl-" ++ b, "--dir", dir, "--verify", "--actor", "ann"] with
  | .ok out =>
    o := o ++
      [check "claim --verify succeeds with no remote"
         ((jGet out.data "claim").bind (jStr · "outcome") == some "won") out.data.compress,
       check "claim --verify warns it could not verify against a remote"
         (out.notes.any (fun n => (n.splitOn "verified against local state only").length > 1)) (toString out.notes)]
  | .error e => o := o ++ [{ name := "claim --verify (no remote)", passed := false, msg := e.message }]
  -- the not-claimable guard still holds through the sync path
  let c ← mkIssue dir "a blocker"
  let blk ← mkIssue dir "blocked one" ["--blocked-by", "tl-" ++ c]
  o := o ++ [← expectErr "claim --sync still refuses a non-ready item"
    ["claim", "tl-" ++ blk, "--dir", dir, "--sync", "--actor", "ann"] .notClaimable]
  return o

/-- Two clones over a bare remote: a sync that pulls a new replica from the
    remote reports it in `absorbed` (the post-remote second local leg), and
    `doctor`'s refMark check warns when a materialized foreign segment is deleted
    on disk while the ref-mark stays put. -/
def cliSyncTwoCloneTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let refMarkRow := fun (out : CmdOut) => (jArr out.data "checks").find? (fun c => jStr c "name" == some "refMark")
  let mkClone : IO String := do
    let root ← IO.FS.createTempDir
    let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] }
    pure root.toString
  let bare ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", bare.toString, "init", "-q", "--bare"] }
  -- clone A: create an issue and push it
  let rootA ← mkClone
  let tlA := rootA ++ "/.tl"
  let _ ← run' ["init", "--dir", tlA]
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootA, "remote", "add", "origin", bare.toString] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootA, "config", "protocol.file.allow", "always"] }
  let _ ← mkIssue tlA "Before the interrupted append"
  let #[segment] ← (System.FilePath.mk tlA / "log").readDir
    | throw (IO.userError "expected one own segment")
  let bytes ← IO.FS.readBinFile segment.path
  IO.FS.writeBinFile segment.path (bytes ++ "{".toUTF8)
  let recoveredId ← mkIssue tlA "From clone A"
  o := o ++ [← expectData "create after interruption is visible on an ordinary read"
    ["show", "tl-" ++ recoveredId, "--dir", tlA] (fun j => jStr j "title" == some "From clone A")]
  let _ ← mkIssue tlA "After recovery"
  let _ ← run' ["sync", "--dir", tlA]
  -- clone B: a sync pulls A's replica from the remote
  let rootB ← mkClone
  let tlB := rootB ++ "/.tl"
  let _ ← run' ["init", "--dir", tlB]
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootB, "remote", "add", "origin", bare.toString] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootB, "config", "protocol.file.allow", "always"] }
  let mut absorbedRep := ""
  match ← run' ["sync", "--dir", tlB] with
  | .ok out =>
    let absorbed := jArr ((jGet out.data "local").getD Json.null) "absorbed"
    absorbedRep := (absorbed.head?.bind (·.getStr?.toOption)).getD ""
    o := o ++ [check "sync reports a remote-pulled replica in absorbed (not [])" (!absorbed.isEmpty) out.data.compress]
  | .error e => o := o ++ [{ name := "B sync absorb", passed := false, msg := e.message }]
  o := o ++ [← expectData "peer reads the issue written immediately after interruption"
    ["show", "tl-" ++ recoveredId, "--dir", tlB] (fun j => jStr j "title" == some "From clone A")]
  -- doctor refMark: ok while disk matches, warn after the foreign segment is deleted
  match ← run' ["doctor", "--dir", tlB] with
  | .ok out => o := o ++ [check "doctor refMark ok when on-disk matches the marker"
      ((refMarkRow out).bind (jStr · "status") == some "ok") out.data.compress]
  | .error e => o := o ++ [{ name := "refMark ok", passed := false, msg := e.message }]
  if absorbedRep != "" then
    IO.FS.removeFile (rootB ++ "/.tl/log/" ++ absorbedRep ++ ".jsonl")
    match ← run' ["doctor", "--dir", tlB] with
    | .ok out => o := o ++ [check "doctor refMark warns when a marked foreign segment is gone on disk"
        ((refMarkRow out).bind (jStr · "status") == some "warn") out.data.compress]
    | .error e => o := o ++ [{ name := "refMark warn", passed := false, msg := e.message }]
    o := o ++ [← expectData "explicit sync restores the missing foreign replica"
      ["sync", "--dir", tlB] (fun j =>
        (jArr ((jGet j "local").getD Json.null) "absorbed").contains (.str absorbedRep)),
      ← expectData "ordinary read sees the restored issue" ["show", "tl-" ++ recoveredId, "--dir", tlB]
        (fun j => jStr j "title" == some "From clone A")]
    match ← run' ["doctor", "--dir", tlB] with
    | .ok out => o := o ++ [check "doctor confirms the prescribed sync repaired the segment"
        ((refMarkRow out).bind (jStr · "status") == some "ok") out.data.compress]
    | .error e => o := o ++ [{ name := "doctor after repair", passed := false, msg := e.message }]
    let restorePath := System.FilePath.mk tlB / "log" / (absorbedRep ++ ".jsonl")
    let markerPath := System.FilePath.mk tlB / "local" / "ref-mark"
    IO.FS.writeBinFile restorePath bytes
    IO.FS.removeFile (System.FilePath.mk tlB / "local" / "replica")
    IO.FS.removeFile markerPath
    match ← run' ["list", "--dir", tlB] with
    | .ok out => o := o ++ [check "an incomplete restore discloses the missing identity and withholds the marker"
        (out.notes.any (·.contains "tl init") && jNat out.data "count" == some 1 &&
          !(← markerPath.pathExists) && (← IO.FS.readBinFile restorePath) == bytes) out.data.compress]
    | .error e => o := o ++ [check "read after partial restore" false e.message]
    match ← run' ["sync", "--dir", tlB] with
    | .ok out => o := o ++ [check "explicit sync also discloses an incomplete restore"
        (out.notes.any (·.contains "tl init") && !(← markerPath.pathExists)) out.human]
    | .error e => o := o ++ [check "sync after partial restore" false e.message]
    match ← run' ["doctor", "--dir", tlB] with
    | .ok out => o := o ++ [check "doctor prescribes identity recovery before sync"
        ((refMarkRow out >>= (jStr · "message")).any (·.contains "tl init")) out.human]
    | .error e => o := o ++ [check "doctor after partial restore" false e.message]
    let _ ← run' ["init", "--dir", tlB]
    let _ ← run' ["sync", "--dir", tlB]
    o := o ++ [← expectData "repair restores all three shared tasks"
      ["list", "--dir", tlB] (fun j => jNat j "count" == some 3),
      ← expectData "doctor accepts repaired replica and marker"
      ["doctor", "--dir", tlB] (fun j => jBool j "healthy" == some true &&
        (jArr j "checks").any (fun row => jStr row "name" == some "refMark" && jStr row "status" == some "ok"))]
    let raw : ByteArray := ⟨#[255, 13]⟩
    IO.FS.writeBinFile segment.path ((← IO.FS.readBinFile segment.path) ++ joinLines [raw])
    let foreignPath := System.FilePath.mk tlB / "log" / (absorbedRep ++ ".jsonl")
    let fingerprint := fun (b : ByteArray) => Tl.Hash.Sha256.toHex (Tl.Hash.Sha256.digest b)
    let args := fun r n h => ["quarantine", r, n, h, "--dir", tlB]
    let sync := fun dir => expectData "sync carries original bytes and decisions" ["sync", "--dir", dir] (fun _ => true)
    o := o ++ [← sync tlA, ← sync tlB]
    let lines := completeLines (← IO.FS.readBinFile foreignPath)
    let n := toString (lines.idxOf raw + 1)
    let digest := fingerprint raw
    let invocation := "tl quarantine " ++ absorbedRep ++ " " ++ n ++ " " ++ digest
    for dir in [tlA, tlB] do
      match ← run' ["doctor", "--dir", dir] with
      | .error e => o := o ++ [check "doctor can diagnose a refused segment" false e.message]
      | .ok out =>
        let disk ← IO.FS.readBinFile (System.FilePath.mk dir / "log" / (absorbedRep ++ ".jsonl"))
        let cmd := "tl quarantine " ++ absorbedRep ++ " " ++ toString ((completeLines disk).idxOf raw + 1) ++ " " ++ digest
        o := o ++ [check "human doctor shows the exact command for own and foreign refusals"
          (out.human.contains cmd) out.human]
    let usage := fun a => expectErr "malformed quarantine arguments" a .usage
    o := o ++ [← expectData "doctor gives the exact repair invocation" ["doctor", "--dir", tlB]
        (fun j => j.compress.contains invocation),
      ← usage ["quarantine", "--dir", tlB], ← usage (args absorbedRep "zero" digest),
      ← usage (args absorbedRep "0" digest), ← usage (args "?" n digest),
      ← usage (args absorbedRep n "?"),
      ← expectErr "absent line" (args absorbedRep "999999" digest) .notFound,
      ← expectErr "stale digest" (args absorbedRep n (fingerprint .empty)) .staleLine]
    let some valid := lines.find? (fun l => (decodeOwnedLine absorbedRep l).isOk)
      | throw (IO.userError "two-clone quarantine fixture requires a valid operation")
    let reason := fun (tag : String) (e : Tl.Error) => e.context.lookup "reason" == some (.str tag)
    o := o ++ [← expectErr "valid operation cannot be quarantined"
      (args absorbedRep (toString (lines.idxOf valid + 1)) (fingerprint valid)) .notQuarantinable (reason "valid-operation")]
    o := o ++ [← expectData "foreign operator records explicit quarantine" (args absorbedRep n digest)
        (fun j => jStr j "outcome" == some "recorded")]
    let repaired := completeLines (← IO.FS.readBinFile foreignPath)
    o := o ++ [← expectData "recording identical damage is idempotent"
        (args absorbedRep (toString (repaired.idxOf raw + 1)) digest)
        (fun j => jStr j "outcome" == some "already-recorded"), ← sync tlB, ← sync tlA]
    for dir in [tlA, tlB] do
      let disk := completeLines (← IO.FS.readBinFile (System.FilePath.mk dir / "log" / (absorbedRep ++ ".jsonl")))
      o := o ++ [check "both replicas retain the exact damage and the v3 decision"
          (disk.contains raw && (quarantineIndex absorbedRep disk).contains raw.data) "",
        ← expectData "ordinary reads recover after a peer records quarantine"
          ["show", "tl-" ++ recoveredId, "--dir", dir] (fun j => jStr j "title" == some "From clone A")]
    let created ← mkIssue tlA "Owner can write after quarantine"
    o := o ++ [← expectData "new owner operation materializes"
      ["show", "tl-" ++ created, "--dir", tlA] (fun j => jStr j "title" == some "Owner can write after quarantine")]
    let marker := fun b => (quarantineRecord absorbedRep b none).render.toUTF8
    let result := decodeSegment ⟨absorbedRep, joinLines [valid, marker valid]⟩
    o := o ++ [check "a marker targeting a valid operation cannot hide it" (result.ops.length == 1) ""]
    let some text := String.fromUTF8? valid | throw (IO.userError "expected UTF-8 operation")
    let typo := (text.replace "\"op\":\"create\"" "\"op\":\"creat\"").toUTF8
    unless typo != valid do throw (IO.userError "expected create fixture")
    let future := "{\"v\":4,\"op\":\"new-kind\"}".toUTF8
    let result := decodeSegment ⟨absorbedRep, joinLines [future, marker future]⟩
    o := o ++ [check "future version remains refused with a matching marker" result.refusal.isSome ""]
    let prior ← IO.FS.readBinFile foreignPath
    let first := (completeLines prior).length + 1
    let large := (text.replace "\"op\":\"create\"" (s!"\"op\":\"{String.ofList (List.replicate 1500 'x')}\"")).toUTF8
    IO.FS.writeBinFile foreignPath (prior ++ joinLines [large])
    match ← run' ["doctor", "--dir", tlB] with
    | .ok out => o := o ++ [check "a long damaged op name cannot truncate the human repair command"
        (out.human.contains s!"tl quarantine {absorbedRep} {first} {fingerprint large}") out.human]
    | .error e => o := o ++ [check "doctor examines long damaged operation" false e.message]

    let select := fun idx line => args absorbedRep (toString (first + idx)) (fingerprint line)
    IO.FS.writeBinFile foreignPath (prior ++ joinLines [marker raw, future, typo])
    o := o ++ [← expectErr "marker is protected" (select 0 (marker raw)) .notQuarantinable (reason "quarantine-marker"),
      ← expectErr "future version requires upgrade" (select 1 future) .unknownVersion,
      ← expectData "misspelled operation at a supported version is repairable" (select 2 typo)
        (fun j => jStr j "outcome" == some "recorded")]
    let decoded := decodeSegment ⟨absorbedRep, joinLines [typo, raw, marker typo, marker raw, valid]⟩
    o := o ++ [check "two exclusions yield one segment disclosure and retain healthy ops"
      (decoded.refusal.isNone && decoded.ops.length == 1 && decoded.warnings.length == 1 &&
        decoded.warnings.any (·.contains "2 malformed line(s)")) ""]
    let template := quarantineRecord absorbedRep raw none
    for invalidRecord in [{template with replica := "different"}, {template with v := 2},
        {template with hlc := "1"}, {template with nonce := "1"}, {template with op := "other"},
        {template with fields := []}, {template with fields := [("bytes", .null)]},
        {template with fields := [("bytes", .arr #[.str "255"])]},
        {template with fields := [("bytes", .arr #[Lean.toJson 256])]},
        {template with fields := [("bytes", .arr #[Lean.toJson 10])]}] do
      o := o ++ [check "invalid quarantine envelope or target is never indexed"
        (quarantineTarget? absorbedRep invalidRecord.render.toUTF8).isNone ""]
  return o

/-- An unreachable (configured-but-broken) remote: read `--sync` degrades and
    never fails, `doctor --sync` never fails, `claim --sync` records the take and
    discloses, but `claim --verify` fails with `verify-failed` (the strict gate). -/
def cliSyncDegradeTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let syncRow := fun (out : CmdOut) => (jArr out.data "checks").find? (fun c => jStr c "name" == some "sync")
  let root ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] }
  let dir := (root / ".tl").toString
  let _ ← run' ["init", "--dir", dir]
  -- a configured remote whose URL is not a git repo ⇒ fetch/push error (not a hang)
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "remote", "add", "origin", "/no/such/tl/remote"] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "config", "protocol.file.allow", "always"] }
  let _ ← mkIssue dir "Workable"
  match ← run' ["ready", "--dir", dir, "--sync"] with
  | .ok out => o := o ++
      [check "ready --sync degrades (no failure) on an unreachable remote"
         (out.notes.any (fun n => (n.splitOn "could not reconcile").length > 1)) (toString out.notes),
       check "ready --sync still reports staleness when the sync failed"
         (jStr out.data "staleness").isSome out.data.compress]
  | .error e => o := o ++ [{ name := "ready --sync degrade", passed := false, msg := s!"failed instead of degrading: {e.message}" }]
  match ← run' ["doctor", "--dir", dir, "--sync"] with
  | .ok out => o := o ++
      [check "doctor --sync never fails on an unreachable remote" ((syncRow out).isSome) "",
       check "doctor --sync warns + discloses the reconcile failure"
         ((syncRow out).bind (jStr · "status") == some "warn"
          && ((((syncRow out).bind (jStr · "message")).getD "").splitOn "failed").length > 1) out.data.compress]
  | .error e => o := o ++ [{ name := "doctor --sync degrade", passed := false, msg := s!"failed: {e.message}" }]
  let vid ← mkIssue dir "verify target"
  o := o ++ [← expectErr "claim --verify fails verify-failed on an unreachable remote"
    ["claim", "tl-" ++ vid, "--dir", dir, "--verify", "--actor", "t"] .verifyFailed]
  let sid ← mkIssue dir "sync target"
  match ← run' ["claim", "tl-" ++ sid, "--dir", dir, "--sync", "--actor", "t"] with
  | .ok out => o := o ++
      [check "claim --sync still records the take on an unreachable remote"
         ((jGet out.data "claim").bind (jStr · "outcome") == some "won") out.data.compress,
       check "claim --sync discloses the reconcile/publish failure"
         (out.notes.any (fun n => (n.splitOn "could not").length > 1)) (toString out.notes)]
  | .error e => o := o ++ [{ name := "claim --sync degrade", passed := false, msg := s!"failed instead of degrading: {e.message}" }]
  return o

/-- A push rejected (a pre-receive hook) after the local CAS advanced the ref
    self-heals — the failed sync left the local ref ahead, and a later sync (hook
    removed) recovers and converges the remote. Plus: a remote-leg timeout
    surfaces as a clear error, never misclassified as a push-rejected race. -/
def cliSyncRecoveryTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let bare ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", bare.toString, "init", "-q", "--bare"] }
  let hook := (bare / "hooks" / "pre-receive").toString
  IO.FS.writeFile hook "#!/bin/sh\nexit 1\n"
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", hook] }
  -- pin the receiving repo's hooks dir in its own config: a developer's global
  -- `core.hooksPath` would otherwise send receive-pack elsewhere, the decline
  -- would never fire, and the rejection this row exists to test would not happen
  let hooksDir := (bare / "hooks").toString
  let _ ← IO.Process.output { cmd := "git", args := #["-C", bare.toString, "config", "core.hooksPath", hooksDir] }
  let root ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] }
  let dir := (root / ".tl").toString
  let _ ← run' ["init", "--dir", dir]
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "remote", "add", "origin", bare.toString] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "config", "protocol.file.allow", "always"] }
  let _ ← mkIssue dir "Recover me"
  match ← run' ["sync", "--dir", dir] with
  | .error _ =>
    let lt ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "rev-parse", "refs/tl/log"] }
    o := o ++ [check "a hook-rejected push fails the sync but the local ref still advanced"
      (!lt.stdout.trimAscii.isEmpty) lt.stdout]
  | .ok out => o := o ++ [{ name := "hook-rejected sync should fail", passed := false, msg := out.data.compress }]
  IO.FS.removeFile hook
  match ← run' ["sync", "--dir", dir] with
  | .ok _ =>
    let ls ← IO.Process.output { cmd := "git", args := #["-c", "protocol.file.allow=always", "ls-remote", bare.toString, "refs/tl/log"] }
    o := o ++ [check "the next sync recovers and converges the remote" (!ls.stdout.trimAscii.isEmpty) ls.stdout]
  | .error e => o := o ++ [{ name := "sync recovery", passed := false, msg := e.message }]
  -- G-adjacent: a remote timeout surfaces as a clear error, not a misclassified
  -- race. A fresh repo with the 1ms remote timeout set before its first git call
  -- (the timeout is memoized per repo per process — fine for the one-shot CLI).
  let root2 ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root2.toString, "init", "-q"] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root2.toString, "config", "tl.gitRemoteTimeoutMs", "1"] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root2.toString, "remote", "add", "origin", bare.toString] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", root2.toString, "config", "protocol.file.allow", "always"] }
  let dir2 := (root2 / ".tl").toString
  let _ ← run' ["init", "--dir", dir2]
  let _ ← mkIssue dir2 "timeout target"
  match ← run' ["sync", "--dir", dir2] with
  | .error e => o := o ++ [check "a remote timeout is a clear error, not a misclassified race"
      (e.code != .pushRejected) s!"got {e.code.wire}: {e.message}"]
  | .ok _ => o := o ++ [{ name := "remote timeout should error", passed := false, msg := "succeeded under a 1ms remote timeout" }]
  return o

/-- Posture must not falsely report "clean": (A) sync an empty repo with a remote
    then create a task — the unsynced op shows as ahead>0 / a staleness advisory;
    (B) a local-only sync (no remote) does not record lastSync, so after a remote
    is added the view reads "never synced", not clean. -/
def cliSyncFalseCleanTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let syncRow := fun (out : CmdOut) => (jArr out.data "checks").find? (fun c => jStr c "name" == some "sync")
  let bare ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", bare.toString, "init", "-q", "--bare"] }
  -- (A) sync an empty repo (with a remote), then create the first task
  let rootA ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootA.toString, "init", "-q"] }
  let dirA := (rootA / ".tl").toString
  let _ ← run' ["init", "--dir", dirA]
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootA.toString, "remote", "add", "origin", bare.toString] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootA.toString, "config", "protocol.file.allow", "always"] }
  let _ ← run' ["sync", "--dir", dirA]
  let _ ← mkIssue dirA "First task after an empty sync"
  match ← run' ["doctor", "--dir", dirA] with
  | .ok out => o := o ++
      [check "empty-sync-then-create: ahead counts the unsynced op"
         (((syncRow out).bind (jNat · "ahead")).getD 0 > 0) out.data.compress,
       check "empty-sync-then-create: the row warns (not falsely ok)"
         ((syncRow out).bind (jStr · "status") == some "warn") ""]
  | .error e => o := o ++ [{ name := "false-clean A doctor", passed := false, msg := e.message }]
  o := o ++ [← expectData "empty-sync-then-create: ready advises staleness" ["ready", "--dir", dirA]
    (fun j => (jStr j "staleness").isSome)]
  -- (B) a local-only sync (no remote), then a remote is added
  let rootB ← IO.FS.createTempDir
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootB.toString, "init", "-q"] }
  let dirB := (rootB / ".tl").toString
  let _ ← run' ["init", "--dir", dirB]
  let _ ← mkIssue dirB "Task before any remote"
  let _ ← run' ["sync", "--dir", dirB]
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootB.toString, "remote", "add", "origin", bare.toString] }
  let _ ← IO.Process.output { cmd := "git", args := #["-C", rootB.toString, "config", "protocol.file.allow", "always"] }
  match ← run' ["doctor", "--dir", dirB] with
  | .ok out => o := o ++ [check "local-only sync then add-remote: the row is not falsely ok"
      ((syncRow out).bind (jStr · "status") == some "warn") out.data.compress]
  | .error e => o := o ++ [{ name := "false-clean B doctor", passed := false, msg := e.message }]
  o := o ++ [← expectData "local-only sync then add-remote: ready advises 'never synced'" ["ready", "--dir", dirB]
    (fun j => match jStr j "staleness" with | some s => (s.splitOn "never synced").length > 1 | none => false)]
  return o

/-- The doctor `gitRouting` split-brain row (ADR-0012 / ADR-0014 T7): the
    pure-core branches (ok / inherited-vars warn / toplevel-mismatch warn /
    both / non-repo ok — none fails health), and the end-to-end row against
    real repos in both the aligned and the `--dir`-into-a-subdir shapes. The
    inherited-variable condition itself needs a process boundary and lives
    with the spawned-binary rows (`cliGitEnvTests`). -/
def cliDoctorRoutingTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- pure-core branches
  let rw : RemoteRewrite :=
    { remote := "origin", configured := "/real.git", effective := "/decoy.git" }
  let ext : List ExternalPushConfig :=
    [{ key := "tl.remote", value := "evil" }, { key := "remote.evil.url", value := "/decoy.git" }]
  let okRow := gitRoutingRow [] "/repo" (some "/repo") none []
  -- use only repo-rerouting vars, as production does (cmdDoctor filters to
  -- repoRoutingVars) — passing a config-relocation var here would test a state
  -- production cannot construct and mask the routingVars/repoRoutingVars split
  let varsRow := gitRoutingRow ["GIT_DIR", "GIT_WORK_TREE"] "/repo" (some "/repo") none []
  let misRow := gitRoutingRow [] "/repo/sub" (some "/repo") none []
  let bothRow := gitRoutingRow ["GIT_DIR"] "/repo/sub" (some "/repo") none []
  let noRepoRow := gitRoutingRow [] "/somewhere" none none []
  let rwRow := gitRoutingRow [] "/repo" (some "/repo") (some rw) []
  let extRow := gitRoutingRow [] "/repo" (some "/repo") none ext
  let status := fun (r : Json × Bool) => (jStr r.1 "status").getD "?"
  let msg := fun (r : Json × Bool) => (jStr r.1 "message").getD ""
  let nullAt := fun (j : Json) (k : String) =>
    match jGet j k with | some .null => true | _ => false
  o := o ++
    [check "gitRouting: aligned repo is ok" (status okRow == "ok") (msg okRow),
     check "gitRouting: inherited repo-routing vars warn and name themselves"
       (status varsRow == "warn" && (msg varsRow |>.splitOn "GIT_WORK_TREE").length > 1
         && (msg varsRow |>.splitOn "tl ignores it").length > 1) (msg varsRow),
     check "gitRouting: toplevel mismatch warns and teaches placement"
       (status misRow == "warn" && (msg misRow |>.splitOn "toplevel").length > 1) (msg misRow),
     check "gitRouting: both conditions compose into one message"
       (status bothRow == "warn" && (msg bothRow |>.splitOn "tl ignores it").length > 1
         && (msg bothRow |>.splitOn "toplevel").length > 1) (msg bothRow),
     check "gitRouting: outside a repo is ok (null toplevel)"
       (status noRepoRow == "ok" && nullAt noRepoRow.1 "repoToplevel") "",
     -- the carried residual (ADR-0012 / ADR-0014 T7): an insteadOf rewrite
     -- really does redirect the push, so the row must name both URLs
     check "gitRouting: an insteadOf remote rewrite warns and names both URLs"
       (status rwRow == "warn" && (msg rwRow |>.splitOn "/real.git").length > 1
         && (msg rwRow |>.splitOn "/decoy.git").length > 1
         && (msg rwRow |>.splitOn "insteadOf").length > 1) (msg rwRow),
     check "gitRouting: no rewrite reports remoteRewrite null"
       (nullAt okRow.1 "remoteRewrite") "",
     -- the direct-injection face: push-destination keys sourced from global
     check "gitRouting: global-sourced push config warns and names the keys"
       (status extRow == "warn" && (msg extRow |>.splitOn "tl.remote=evil").length > 1
         && (msg extRow |>.splitOn "~/.gitconfig").length > 1) (msg extRow),
     check "gitRouting: no external config reports an empty externalPushConfig"
       ((jArr okRow.1 "externalPushConfig").isEmpty) "",
     check "gitRouting: no branch fails health"
       (!okRow.2 && !varsRow.2 && !misRow.2 && !bothRow.2 && !noRepoRow.2
         && !rwRow.2 && !extRow.2) ""]
  -- end-to-end: aligned (init at a repo toplevel) → ok with the real toplevel
  let findCheck (data : Json) (nm : String) : Option Json :=
    (jArr data "checks").find? (fun c => jStr c "name" == some nm)
  let root ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] } : IO _)
  let dir := (root / ".tl").toString
  let _ ← run' ["init", "--dir", dir]
  let realRoot ← IO.FS.realPath root
  o := o ++ [← expectData "doctor gitRouting: aligned repo reports ok"
    ["doctor", "--json", "--dir", dir]
    (fun j => (findCheck j "gitRouting").any (fun c =>
      jStr c "status" == some "ok" && jStr c "repoToplevel" == some realRoot.toString))]
  -- end-to-end: state dir in a repo subdir → warn (split placement disclosed)
  IO.FS.createDirAll (root / "sub")
  let subDir := (root / "sub" / ".tl").toString
  let _ ← run' ["init", "--dir", subDir]
  o := o ++ [← expectData "doctor gitRouting: subdir state warns on the toplevel mismatch"
    ["doctor", "--json", "--dir", subDir]
    (fun j => (findCheck j "gitRouting").any (fun c =>
      jStr c "status" == some "warn" && jBool j "healthy" == some true))]
  -- the mismatch message names the actual state directory, not a hard-coded
  -- `.tl` (custom-named --dir): "move .tl to the toplevel" would misdirect
  o := o ++ [← expectData "doctor gitRouting: mismatch message names the real state dir, not `.tl`"
    ["doctor", "--json", "--dir", subDir]
    (fun j => (findCheck j "gitRouting").any (fun c =>
      match jStr c "message" with
      | some m => (m.splitOn "state directory").length > 1 && (m.splitOn "move .tl").length == 1
      | none => false))]
  -- end-to-end: non-git state → ok, null toplevel
  let plain ← freshDir
  o := o ++ [← expectData "doctor gitRouting: non-git state is ok with null toplevel"
    ["doctor", "--json", "--dir", plain]
    (fun j => (findCheck j "gitRouting").any (fun c =>
      jStr c "status" == some "ok" && nullAt c "repoToplevel"))]
  return o

/-- `doctor`'s staleClaims check is driven entirely by the `tl.staleAfter` git
    config (a compact duration) — there is no hardcoded default. Unset ⇒ the row
    is omitted; a set window flags in-progress claims older than it; an
    unparseable value teaches the format. -/
def cliDoctorStaleTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let findCheck (data : Json) (nm : String) : Option Json :=
    (jArr data "checks").find? (fun c => jStr c "name" == some nm)
  -- (1) unset ⇒ no staleClaims row at all (freshDir is not a git repo, so the
  --     config is unset) — the headline of removing the hardcoded default
  let bare ← freshDir
  let _ ← mkIssue bare "open work"
  o := o ++ [← expectData "doctor omits staleClaims when tl.staleAfter is unset"
    ["doctor", "--json", "--dir", bare]
    (fun j => (findCheck j "staleClaims").isNone)]
  -- a git-backed project so `tl.staleAfter` is readable; inject a foreign
  -- create+claim both ~2h in the past (the claim must out-stamp its own create
  -- to leave the issue InProgress, so both are dated old)
  let root ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] } : IO _)
  let dir := (root / ".tl").toString
  let _ ← run' ["init", "--dir", dir]
  IO.FS.createDirAll (System.FilePath.mk dir / "log")
  let base := (← nowMs) - 2 * 3600 * 1000   -- 2h ago, in ms
  let issueId := "aaaabbbbccccdddd"
  IO.FS.writeFile (System.FilePath.mk dir / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create issueId { title := some "claimed long ago" }) (base * 2 ^ 16) "2zzzzzzzzzzzz" "eve" 1 ++ "\n"
     ++ foreignLine (.claim issueId "eve") ((base + 1000) * 2 ^ 16) "2zzzzzzzzzzzz" "eve" 2 ++ "\n")
  -- (2) window 1h ⇒ the 2h-old claim is stale; row carries window + count + ids and
  --     an actionable next-step naming `claim --steal` (ADR-0013; the signal no
  --     longer dead-ends)
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "config", "tl.staleAfter", "1h"] } : IO _)
  o := o ++ [← expectData "doctor flags a claim older than tl.staleAfter, naming the window and the --steal fix"
    ["doctor", "--json", "--dir", dir]
    (fun j => match findCheck j "staleClaims" with
      | some c => jStr c "status" == some "warn" && jNat c "count" == some 1
          && jStr c "window" == some "1h"
          && (jArr c "ids").any (fun x => x.getStr?.toOption == some ("tl-" ++ issueId))
          && (((jStr c "message").getD "").splitOn "--steal").length == 2
      | none => false)]
  -- (3) window 3h ⇒ the same 2h-old claim is within the window (ok, count 0)
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "config", "tl.staleAfter", "3h"] } : IO _)
  o := o ++ [← expectData "a claim younger than the window is not stale"
    ["doctor", "--json", "--dir", dir]
    (fun j => match findCheck j "staleClaims" with
      | some c => jStr c "status" == some "ok" && jNat c "count" == some 0
      | none => false)]
  -- (4) an unparseable tl.staleAfter ⇒ a row that teaches the format
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "config", "tl.staleAfter", "soon"] } : IO _)
  o := o ++ [← expectData "an invalid tl.staleAfter yields a teaching row"
    ["doctor", "--json", "--dir", dir]
    (fun j => match findCheck j "staleClaims" with
      | some c => jStr c "status" == some "warn"
          && (((jStr c "message").getD "").splitOn "valid duration").length == 2
      | none => false)]
  return o

/-- `tl claim <id> --steal` (ADR-0013): take over an already-claimed item only
    when its claim is stale (an inline `--stale <dur>` or `tl.staleAfter`, no
    default). A local courtesy guard, never merge-enforced. Covers: the usage
    guards (no window / --stale without --steal / bad duration), not-stale-yet,
    the takeover (won + reassigned + the "Took over … from" human line), the
    config-supplied window, and --steal as a plain claim on a ready / own item. -/
def cliClaimStealTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- a git-backed project with three issues each created + claimed by eve ~2h ago
  -- (the claim out-stamps its create so the issue is InProgress, and stale)
  let root ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] } : IO _)
  let dir := (root / ".tl").toString
  let _ ← run' ["init", "--dir", dir]
  IO.FS.createDirAll (System.FilePath.mk dir / "log")
  let base := (← nowMs) - 2 * 3600 * 1000   -- 2h ago, in ms
  let mkStale (iid : String) (n1 n2 : Nat) : String :=
    foreignLine (.create iid { title := some "stale work" }) (base * 2 ^ 16) "2zzzzzzzzzzzz" "eve" n1 ++ "\n"
    ++ foreignLine (.claim iid "eve") ((base + 1000) * 2 ^ 16) "2zzzzzzzzzzzz" "eve" n2 ++ "\n"
  let issA := "aaaabbbbcccc0001"
  let issB := "aaaabbbbcccc0002"
  let issC := "aaaabbbbcccc0003"
  IO.FS.writeFile (System.FilePath.mk dir / "log" / "2zzzzzzzzzzzz.jsonl")
    (mkStale issA 1 2 ++ mkStale issB 3 4 ++ mkStale issC 5 6)
  -- (tl.staleAfter is unset for the usage/not-stale cases below)
  -- (a) --steal with no window at all (no --stale, no config) is usage
  o := o ++ [← expectErr "claim --steal without any staleness window is usage"
      ["claim", "tl-" ++ issB, "--dir", dir, "--steal", "--actor", "bob"] .usage
      (fun e => (e.message.splitOn "staleness window").length == 2)]
  -- (b) --stale without --steal is usage (a typo never silently plain-claims)
  o := o ++ [← expectErr "claim --stale without --steal is usage"
      ["claim", "tl-" ++ issB, "--dir", dir, "--stale", "1h", "--actor", "bob"] .usage]
  -- (c) --steal --stale <unparseable> is usage
  o := o ++ [← expectErr "claim --steal --stale with a bad duration is usage"
      ["claim", "tl-" ++ issB, "--dir", dir, "--steal", "--stale", "later", "--actor", "bob"] .usage]
  -- (d) --steal --stale 3h: the 2h-old claim is within the window ⇒ not-claimable
  o := o ++ [← expectErr "claim --steal --stale 3h on a 2h-old claim is not-claimable (not stale yet)"
      ["claim", "tl-" ++ issB, "--dir", dir, "--steal", "--stale", "3h", "--actor", "bob"] .notClaimable
      (fun e => (e.message.splitOn "not stale yet").length == 2)]
  -- (e) --steal --stale 1h: the 2h-old claim IS stale ⇒ takeover (won + reassigned)
  o := o ++ [← expectData "claim --steal --stale 1h takes over a stale claim (won, reassigned)"
      ["claim", "tl-" ++ issA, "--dir", dir, "--steal", "--stale", "1h", "--actor", "bob"]
      (fun j => ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "won"
        && ((jGet j "claim").bind (fun c => jStr c "currentAssignee")) == some "bob")]
  -- the human line discloses the takeover and the prior holder
  o := o ++ [← (do match ← run' ["claim", "tl-" ++ issC, "--dir", dir, "--steal", "--stale", "1h", "--actor", "carol"] with
    | .ok out => pure (check "claim --steal human line says 'Took over … from eve'"
        ((out.human.splitOn "Took over").length == 2 && (out.human.splitOn "from eve").length == 2) out.human)
    | .error e => pure { name := "steal human line", passed := false, msg := e.message })]
  -- (f) the tl.staleAfter config supplies the window when --stale is absent (issB
  --     is still eve's untouched 2h-old claim — the (a)-(d) cases all errored)
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root.toString, "config", "tl.staleAfter", "1h"] } : IO _)
  o := o ++ [← expectData "claim --steal uses the tl.staleAfter window when --stale is omitted"
      ["claim", "tl-" ++ issB, "--dir", dir, "--steal", "--actor", "dave"]
      (fun j => ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "won"
        && ((jGet j "claim").bind (fun c => jStr c "currentAssignee")) == some "dave")]
  -- (g) --steal on an unclaimed (ready) item is just a plain claim — no window read
  let fresh ← freshDir
  let r1 ← mkIssue fresh "ready one"
  o := o ++ [← expectData "claim --steal on an unclaimed ready item just claims it (won)"
      ["claim", "tl-" ++ r1, "--dir", fresh, "--steal", "--actor", "bob"]
      (fun j => ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "won")]
  -- (h) --steal on your OWN in-progress item re-claims it (no window needed)
  let r2 ← mkIssue fresh "own one"
  let _ ← run' ["claim", "tl-" ++ r2, "--dir", fresh, "--actor", "alice"]
  o := o ++ [← expectData "claim --steal on your own in-progress item re-claims it (won, no window)"
      ["claim", "tl-" ++ r2, "--dir", fresh, "--steal", "--actor", "alice"]
      (fun j => ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "won")]
  -- (i) a plain claim (no --steal) of a READY item that merely retains a stale
  -- assignee (open + assignee, reachable via claim→close→reopen) must say
  -- "Claimed", never a false "Took over … stale" — no staleness test ran here
  let fresh2 ← freshDir
  let ra ← mkIssue fresh2 "retained-assignee"
  let _ ← run' ["claim", "tl-" ++ ra, "--dir", fresh2, "--actor", "alice"]
  let _ ← run' ["close", "tl-" ++ ra, "--dir", fresh2, "--as", "done", "--actor", "alice"]
  let _ ← run' ["reopen", "tl-" ++ ra, "--dir", fresh2, "--actor", "alice"]
  o := o ++ [← (do match ← run' ["claim", "tl-" ++ ra, "--dir", fresh2, "--actor", "bob"] with
    | .ok out => pure (check "a plain claim of a ready open+assigned item says Claimed, not a false takeover"
        ((out.human.splitOn "Claimed").length == 2 && (out.human.splitOn "Took over").length == 1) out.human)
    | .error e => pure { name := "no false takeover", passed := false, msg := e.message })]
  -- (j) a malformed tl.staleAfter must NOT block --steal on a ready item (no window
  -- is needed there); only the take-over path reports the bad config
  let root2 ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root2.toString, "init", "-q"] } : IO _)
  let dir2 := (root2 / ".tl").toString
  let _ ← run' ["init", "--dir", dir2]
  IO.FS.createDirAll (System.FilePath.mk dir2 / "log")
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", root2.toString, "config", "tl.staleAfter", "whenever"] } : IO _)
  let rb ← mkIssue dir2 "ready under a bad config"
  o := o ++ [← expectData "a malformed tl.staleAfter does not block --steal on a ready item"
      ["claim", "tl-" ++ rb, "--dir", dir2, "--steal", "--actor", "bob"]
      (fun j => ((jGet j "claim").bind (fun c => jStr c "outcome")) == some "won")]
  -- (k) but taking over a stale claim with a malformed config reports it (teaches)
  let base2 := (← nowMs) - 2 * 3600 * 1000
  IO.FS.writeFile (System.FilePath.mk dir2 / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbcccc9999" { title := some "stale" }) (base2 * 2 ^ 16) "2zzzzzzzzzzzz" "eve" 1 ++ "\n"
     ++ foreignLine (.claim "aaaabbbbcccc9999" "eve") ((base2 + 1000) * 2 ^ 16) "2zzzzzzzzzzzz" "eve" 2 ++ "\n")
  o := o ++ [← expectErr "--steal over a stale claim with a malformed tl.staleAfter reports the bad config"
      ["claim", "tl-aaaabbbbcccc9999", "--dir", dir2, "--steal", "--actor", "bob"] .usage
      (fun e => (e.message.splitOn "not a valid duration").length == 2)]
  return o

/-- `tl list --stale <duration>` (ADR-0011): a mandatory-window read
    facet showing only stale claims (in-progress, claimed longer ago than the
    window), via the same `claimStaleDeadlineMs` as doctor / claim --steal. No
    default; a bad value is usage; open and freshly-claimed items are excluded. -/
def cliListStaleTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  -- an open (unclaimed) item and a freshly-claimed (not stale) item
  let _open ← mkIssue dir "open work"
  let freshId ← mkIssue dir "fresh claim"
  let _ ← run' ["claim", "tl-" ++ freshId, "--dir", dir, "--actor", "alice"]
  -- a foreign claim ~2h ago (the claim out-stamps its create ⇒ InProgress + stale)
  let base := (← nowMs) - 2 * 3600 * 1000
  let staleId := "aaaabbbbcccc7777"
  IO.FS.writeFile (System.FilePath.mk dir / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create staleId { title := some "claimed long ago" }) (base * 2 ^ 16) "2zzzzzzzzzzzz" "eve" 1 ++ "\n"
     ++ foreignLine (.claim staleId "eve") ((base + 1000) * 2 ^ 16) "2zzzzzzzzzzzz" "eve" 2 ++ "\n")
  -- (1) --stale 1h ⇒ only the 2h-old claim (open + fresh-claim excluded)
  o := o ++ [← expectData "list --stale 1h shows only the stale claim"
      ["list", "--stale", "1h", "--json", "--dir", dir]
      (fun j => jNat j "count" == some 1 && (jArr j "items").length == 1
        && ((jArr j "items").head?.bind (fun e => jStr e "id")) == some ("tl-" ++ staleId))]
  o := o ++ [← (do match ← run' ["list", "--stale", "1h", "--dir", dir] with
    | .ok out => pure (check "one stale claim uses the singular footer"
        (out.human.contains "1 stale claim (") out.human)
    | .error e => pure (check "one stale claim uses the singular footer" false e.message))]
  -- (2) --stale 3h ⇒ the 2h-old claim is within the window ⇒ nothing stale
  o := o ++ [← expectData "list --stale 3h shows nothing (the claim is younger than the window)"
      ["list", "--stale", "3h", "--json", "--dir", dir]
      (fun j => jNat j "count" == some 0)]
  -- (3) a bad --stale value is a usage error (no default, no silent full list)
  o := o ++ [← expectErr "list --stale with a bad duration is usage"
      ["list", "--stale", "soon", "--dir", dir] .usage
      (fun e => (e.message.splitOn "valid duration").length == 2)]
  -- (4) plain list (no --stale) shows all open work (open + both claims)
  o := o ++ [← expectData "plain list shows all open work, not just stale"
      ["list", "--json", "--dir", dir]
      (fun j => jNat j "count" == some 3)]
  -- (5) a stale-claimed EPIC that rolled up to done (raw in_progress, all children
  -- closed) must still appear under --stale — that lingering claim is exactly what
  -- to surface, doctor lists it (raw status, no effClosed gate), and --all must not
  -- change the stale set. Regression for the effClosed-gate bypass.
  let epicId := "aaaabbbbcccc8888"
  let kidId := "aaaabbbbcccc8889"
  IO.FS.writeFile (System.FilePath.mk dir / "log" / "3zzzzzzzzzzzz.jsonl")
    (foreignLine (.create epicId { title := some "epic claimed long ago" }) (base * 2 ^ 16) "3zzzzzzzzzzzz" "eve" 1 ++ "\n"
     ++ foreignLine (.claim epicId "eve") ((base + 1000) * 2 ^ 16) "3zzzzzzzzzzzz" "eve" 2 ++ "\n"
     ++ foreignLine (.create kidId { title := some "kid" }) ((base + 2000) * 2 ^ 16) "3zzzzzzzzzzzz" "eve" 3 ++ "\n"
     ++ foreignLine (.depAdd (epicId, kidId, EdgeKind.Parent)) ((base + 3000) * 2 ^ 16) "3zzzzzzzzzzzz" "eve" 4 ++ "\n"
     ++ foreignLine (.close kidId CloseResolution.Done) ((base + 4000) * 2 ^ 16) "3zzzzzzzzzzzz" "eve" 5 ++ "\n")
  let staleHasEpic (allFlag : Bool) : IO Bool := do
    match ← run' (["list", "--stale", "1h", "--json", "--dir", dir] ++ (if allFlag then ["--all"] else [])) with
    | .ok out => pure ((jArr out.data "items").any (fun e => jStr e "id" == some ("tl-" ++ epicId)))
    | .error _ => pure false
  o := o ++
    [check "list --stale surfaces a rolled-up-done epic with a stale claim (mirrors doctor, no effClosed gate)"
       (← staleHasEpic false) "the stale epic is missing under --stale",
     check "list --stale --all gives the same stale set (the epic is present either way)"
       (← staleHasEpic true) "the stale epic is missing under --stale --all"]
  -- (human) the stale render is non-empty and carries the stale-claim summary
  o := o ++ [← (do match ← run' ["list", "--stale", "1h", "--dir", dir] with
    | .ok out => pure (check "list --stale human render shows the stale-claim summary, not 'no issues'"
        ((out.human.splitOn "2 stale claims (").length ≥ 2 && (out.human.splitOn "no issues").length == 1) out.human)
    | .error e => pure { name := "stale human render", passed := false, msg := e.message })]
  return o

/-- The git runtime-floor check (ADR-0006): the `git --version` parser, the floor
    comparison, the doctor row builder (incl. the below-floor warn — pure, so it is
    covered without an actually-old git), and the doctor/init integration on the
    live git (≥ 2.29 ⇒ ok / no note). -/
def cliGitFloorTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- (1) parseGitVersion: canonical X.Y.Z, a build suffix, two-component, garbage
  o := o ++
    [check "parseGitVersion: canonical X.Y.Z" (Tl.Sync.parseGitVersion "git version 2.29.0" == some (2, 29)) "",
     check "parseGitVersion: Apple build suffix" (Tl.Sync.parseGitVersion "git version 2.39.3 (Apple Git-145)" == some (2, 39)) "",
     check "parseGitVersion: two-component X.Y" (Tl.Sync.parseGitVersion "git version 2.9" == some (2, 9)) "",
     check "parseGitVersion: trailing newline tolerated" (Tl.Sync.parseGitVersion "git version 2.37.2\n" == some (2, 37)) "",
     check "parseGitVersion: windows suffix X.Y.Z.windows.N" (Tl.Sync.parseGitVersion "git version 2.45.2.windows.1" == some (2, 45)) "",
     check "parseGitVersion: a banner line before the version is scanned past" (Tl.Sync.parseGitVersion "warning: setlocale\ngit version 2.40.0" == some (2, 40)) "",
     check "parseGitVersion: non-git output → none" (Tl.Sync.parseGitVersion "not a git line" == none) "",
     check "parseGitVersion: missing minor → none" (Tl.Sync.parseGitVersion "git version 2" == none) ""]
  -- (2) gitMeetsFloor: at, below, above the 2.29 floor (major and minor)
  o := o ++
    [check "gitMeetsFloor: exactly 2.29 meets" (Tl.Sync.gitMeetsFloor (2, 29) == true) "",
     check "gitMeetsFloor: 2.28 is below" (Tl.Sync.gitMeetsFloor (2, 28) == false) "",
     check "gitMeetsFloor: 2.39 is above" (Tl.Sync.gitMeetsFloor (2, 39) == true) "",
     check "gitMeetsFloor: 1.99 (older major) is below" (Tl.Sync.gitMeetsFloor (1, 99) == false) "",
     check "gitMeetsFloor: 3.0 (newer major) is above" (Tl.Sync.gitMeetsFloor (3, 0) == true) ""]
  -- (3) gitVersionRow: below-floor warns + teaches; at-floor ok; unreadable warns;
  --     never fails doctor (warn, not fail — ADR-0008)
  let rowStatus (v : Option (Nat × Nat)) : Option String := jStr (gitVersionRow v).1 "status"
  let rowSaysFloor (v : Option (Nat × Nat)) : Bool := (((jStr (gitVersionRow v).1 "message").getD "").splitOn "2.29").length ≥ 2
  o := o ++
    [check "gitVersionRow: below floor → warn + teaching message"
       (rowStatus (some (2, 28)) == some "warn" && rowSaysFloor (some (2, 28))) "",
     check "gitVersionRow: at floor → ok" (rowStatus (some (2, 29)) == some "ok") "",
     check "gitVersionRow: unreadable git (none) → warn + message"
       (rowStatus none == some "warn" && rowSaysFloor none) "",
     check "gitVersionRow: never fails doctor (warn, not fail)"
       ((gitVersionRow (some (2, 28))).2 == false && (gitVersionRow none).2 == false) ""]
  -- (4) doctor integration: the gitVersion row is present and ok on the live git
  let dir ← freshDir
  let _ ← mkIssue dir "x"
  o := o ++ [← expectData "doctor reports a gitVersion check, ok on the live (≥2.29) git"
      ["doctor", "--json", "--dir", dir]
      (fun j => match (jArr j "checks").find? (fun c => jStr c "name" == some "gitVersion") with
        | some c => jStr c "status" == some "ok" && (jStr c "version").isSome
        | none => false)]
  -- (5) init integration: no git-floor note on the live git
  let root ← IO.FS.createTempDir
  o := o ++ [← (do match ← run' ["init", "--dir", (root / ".tl").toString] with
    | .ok out => pure (check "init emits no git-floor note on the live (≥2.29) git"
        (out.notes.all (fun n => (n.splitOn "below the required floor").length == 1))
        (String.intercalate " | " out.notes))
    | .error e => pure { name := "init git-floor note", passed := false, msg := e.message })]
  return o

/-- `tl log --since <cursor>`: the resumable change-feed. Covers empty/zero
    cursor ⇒ full history, the post-cursor delta, idempotent re-read, malformed
    cursors, human/json parity, and the distinguishing version-vector regression
    — a late foreign op below another replica's max is still delivered (a scalar
    high-water-mark cursor would drop it). -/
def cliLogSinceTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let _ ← mkIssue dir "one"
  let _ ← mkIssue dir "two"
  -- (1) an empty cursor is the full history; every log reports a resumable cursor
  o := o ++ [← expectData "log --since '' returns the full history with a cursor"
      ["log", "--since", "", "--json", "--dir", dir]
      (fun j => jNat j "count" == some 2 && ((jSub j "cursor" "since").getD "").length > 0)]
  -- capture the current frontier from a plain log
  let frontier ← (do match ← run' ["log", "--json", "--dir", dir] with
    | .ok out => pure ((jSub out.data "cursor" "since").getD "")
    | .error _ => pure "")
  -- (2) idempotent re-read: --since <frontier> right away is empty, cursor stable
  o := o ++ [← expectData "log --since <frontier> just after is empty and stable (idempotent)"
      ["log", "--since", frontier, "--json", "--dir", dir]
      (fun j => jNat j "count" == some 0 && jSub j "cursor" "since" == some frontier)]
  -- (3) post-cursor delta: a new op appears exactly once
  let _ ← mkIssue dir "three"
  o := o ++ [← expectData "log --since <frontier> after a change shows exactly the new op"
      ["log", "--since", frontier, "--json", "--dir", dir]
      (fun j => jNat j "count" == some 1 && (jArr j "entries").length == 1
        && ((jArr j "entries").head?.bind (fun e => jStr e "op")) == some "create")]
  -- (4) a malformed cursor is a clean usage error (never a silent full dump)
  o := o ++
    [← expectErr "log --since with a token that is not a replica:hlc:nonce triple is usage"
       ["log", "--since", "garbage", "--dir", dir] .usage,
     ← expectErr "log --since with a non-numeric hlc is usage"
       ["log", "--since", "1zzzzzzzzzzzz:notanum:1", "--dir", dir] .usage,
     ← expectErr "log --since with a non-numeric nonce is usage"
       ["log", "--since", "1zzzzzzzzzzzz:256:nope", "--dir", dir] .usage,
     ← expectErr "log --since with a non-Crockford replica is usage"
       ["log", "--since", "!!!:256:1", "--dir", dir] .usage,
     ← expectErr "log --since with an empty replica is usage"
       ["log", "--since", ":256:1", "--dir", dir] .usage,
     ← expectErr "log --since with an over-long (non-13-char) replica is usage"
       ["log", "--since", "00000000000000000000:256:1", "--dir", dir] .usage,
     ← expectErr "log --since with a >=2^64 replica is usage (first char above 'f')"
       ["log", "--since", "zzzzzzzzzzzzz:256:1", "--dir", dir] .usage,
     ← expectErr "log --since with stray commas is usage, never a silent full dump"
       ["log", "--since", ",,,", "--dir", dir] .usage,
     ← expectErr "log --since with a trailing comma is usage"
       ["log", "--since", "1zzzzzzzzzzzz:256:1,", "--dir", dir] .usage,
     ← expectErr "log --since with an hlc >= 2^64 is usage"
       ["log", "--since", "1zzzzzzzzzzzz:18446744073709551616:1", "--dir", dir] .usage,
     ← expectErr "log --since with a nonce >= 2^128 is usage"
       ["log", "--since", "1zzzzzzzzzzzz:256:340282366920938463463374607431768211456", "--dir", dir] .usage]
  -- (5) the distinguishing regression: a late-arriving foreign op whose HLC is
  -- below the own replica's max is still delivered under the per-replica version
  -- vector — a scalar high-water-mark cursor would drop it (count 0, not 1).
  let dirR ← freshDir
  let _ ← mkIssue dirR "own"           -- own replica at a real (high) HLC
  let frontierA ← (do match ← run' ["log", "--json", "--dir", dirR] with
    | .ok out => pure ((jSub out.data "cursor" "since").getD "")
    | .error _ => pure "")
  -- a foreign replica authored an op long ago (HLC 0x100, below the own max) that
  -- has only now synced into this clone
  IO.FS.writeFile (System.FilePath.mk dirR / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbccccdddd" { title := some "late" }) 0x100 "2zzzzzzzzzzzz" "mallory" ++ "\n")
  o := o ++
    [← expectData "a late foreign op below the own max is still delivered (version vector, not scalar)"
       ["log", "--since", frontierA, "--json", "--dir", dirR]
       (fun j => jNat j "count" == some 1 && (jArr j "entries").length == 1),
     ← expectData "the advanced cursor spans both replicas once the late op is folded"
       ["log", "--since", frontierA, "--json", "--dir", dirR]
       (fun j => (((jSub j "cursor" "since").getD "").splitOn ",").length == 2)]
  -- (5b) two ops from one replica at the same HLC, split only by nonce (ADR-0007),
  -- must each be delivered exactly once: a (replica → HLC) cursor skips the second
  -- on resume; the (HLC, nonce) frontier does not.
  let dirT ← freshDir
  IO.FS.createDirAll (System.FilePath.mk dirT / "log")
  IO.FS.writeFile (System.FilePath.mk dirT / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbcccc0001" { title := some "a" }) 256 "2zzzzzzzzzzzz" "m" 1 ++ "\n"
      ++ foreignLine (.create "aaaabbbbcccc0002" { title := some "b" }) 256 "2zzzzzzzzzzzz" "m" 2 ++ "\n")
  let tp1 ← run' ["log", "--since", "", "--limit", "1", "--json", "--dir", dirT]
  let (te1, tc1) := match tp1 with
    | .ok out => ((jArr out.data "entries").length, (jSub out.data "cursor" "since").getD "")
    | .error _ => (0, "")
  let tp2 ← run' ["log", "--since", tc1, "--limit", "1", "--json", "--dir", dirT]
  let (te2, tc2) := match tp2 with
    | .ok out => ((jArr out.data "entries").length, (jSub out.data "cursor" "since").getD "")
    | .error _ => (0, "")
  o := o ++
    [check "same-HLC page 1 delivers one op" (te1 == 1) s!"entries={te1} cursor={tc1}",
     check "same-HLC page 2 delivers the nonce-tiebroken op, not empty (no skip)"
       (te2 == 1 && tc2 != tc1) s!"entries={te2} c1={tc1} c2={tc2}"]
  -- (5c) a valid (HLC, nonce) = (0, 0) op is decodable; an empty cursor must
  -- still return it (the absent-threshold bottom sentinel, not a (0,0) default
  -- under strict >).
  let dirZ ← freshDir
  IO.FS.createDirAll (System.FilePath.mk dirZ / "log")
  IO.FS.writeFile (System.FilePath.mk dirZ / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbcccc0000" { title := some "z" }) 0 "2zzzzzzzzzzzz" "m" 0 ++ "\n")
  o := o ++ [← expectData "log --since '' returns a (0,0)-stamped op (empty cursor is full history)"
      ["log", "--since", "", "--json", "--dir", dirZ]
      (fun j => jNat j "count" == some 1 && (jArr j "entries").length == 1)]
  -- (6) human/json parity: --since reports the cursor in the human output too
  o := o ++ [← (do match ← run' ["log", "--since", "", "--dir", dir] with
    | .ok out => pure (check "human log --since prints a cursor line (parity with --json)"
        ((out.human.splitOn "cursor:").length > 1) out.human)
    | .error e => pure { name := "human cursor parity", passed := false, msg := e.message })]
  -- (7) --limit paginates the feed and the cursor advances by exactly the page,
  -- so a resume never skips — pins advanceCursor over the delivered page (capped),
  -- not over all matching ops (a capped→matching mutation drops page 2 to empty)
  let dirP ← freshDir
  let _ ← mkIssue dirP "p1"
  let _ ← mkIssue dirP "p2"
  let page1 ← run' ["log", "--since", "", "--limit", "1", "--json", "--dir", dirP]
  let (e1, c1) := match page1 with
    | .ok out => ((jArr out.data "entries").length, (jSub out.data "cursor" "since").getD "")
    | .error _ => (0, "")
  let page2 ← run' ["log", "--since", c1, "--limit", "1", "--json", "--dir", dirP]
  let (e2, c2) := match page2 with
    | .ok out => ((jArr out.data "entries").length, (jSub out.data "cursor" "since").getD "")
    | .error _ => (0, "")
  o := o ++
    [check "log --since --limit 1 delivers one op for the first page" (e1 == 1) s!"page1 entries={e1}",
     check "the next page resumes from the page cursor without skipping (capped advance)"
       (e2 == 1 && c2 != c1) s!"page2 entries={e2} c1={c1} c2={c2}"]
  -- (8) --since combined with an <id> filter scopes the feed to that issue's ops
  let dirF ← freshDir
  let i1 ← mkIssue dirF "f1"
  let _ ← mkIssue dirF "f2"
  let _ ← run' ["update", "tl-" ++ i1, "--title", "f1b", "--dir", dirF]
  o := o ++ [← expectData "log <id> --since '' returns only that issue's ops, with a cursor"
      ["log", "tl-" ++ i1, "--since", "", "--json", "--dir", dirF]
      (fun j => jNat j "count" == some 2 && ((jSub j "cursor" "since").getD "").length > 0)]
  return o

/-- `tl log` human output shows each target's current title (ADR-0025), sanitized
    (ADR-0014) and id-keyed-fallback for a dangling/untitled target; the `--json`
    entry stays id-keyed with NO title (the deliberate human/json divergence). -/
def cliLogTitleTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let humanOf (out : CmdOut) : String := (out.render.map (· Style.plain)).getD out.human
  let dir ← freshDir
  let id ← mkIssue dir "Write the parser"
  -- (1) the human line carries the title immediately after the target id
  o := o ++ [← (do match ← run' ["log", "--dir", dir] with
    | .ok out => pure (check "tl log human line shows the title right after the target id"
        (((humanOf out).splitOn ("tl-" ++ id ++ " Write the parser")).length ≥ 2) (humanOf out))
    | .error e => pure { name := "log title human", passed := false, msg := e.message })]
  -- (2) the --json entry stays id-keyed with NO title key (deliberate divergence)
  o := o ++ [← expectData "tl log --json entries carry no title (an id-keyed op feed)"
      ["log", "--json", "--dir", dir]
      (fun j => match (jArr j "entries").head? with
        | some e => (jGet e "title").isNone && (jArr e "targets").length == 1
        | none => false)]
  -- (3) a dangling target (op on a never-created issue) renders as the bare id with
  --     no title; an attacker-controlled title is sanitized on the human line
  let dir2 ← freshDir
  IO.FS.createDirAll (System.FilePath.mk dir2 / "log")
  let evil := String.singleton (Char.ofNat 0x1b) ++ "]0;x" ++ String.singleton (Char.ofNat 0x07)
  IO.FS.writeFile (System.FilePath.mk dir2 / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbcccc1234" { title := some ("Esc" ++ evil ++ "End") }) 100 "2zzzzzzzzzzzz" "eve" 1 ++ "\n"
     ++ foreignLine (.metaSet "ffffffffffffffff" "k" (some "v")) 200 "2zzzzzzzzzzzz" "eve" 2 ++ "\n")
  o := o ++ [← (do match ← run' ["log", "--dir", dir2] with
    | .ok out =>
      let h := humanOf out
      pure (check "log title: dangling target → bare id; attacker title sanitized"
        (!h.contains (Char.ofNat 0x1b)
          && (h.splitOn "tl-ffffffffffffffff").length ≥ 2
          && (h.splitOn "EscEnd").length ≥ 2) h)
    | .error e => pure { name := "log title dangling/sanitize", passed := false, msg := e.message })]
  -- (4) a long title is truncated to 48 chars + an ellipsis (the 49th char is dropped)
  let dir3 ← freshDir
  let _ ← mkIssue dir3 (String.ofList (List.replicate 60 'A'))
  o := o ++ [← (do match ← run' ["log", "--dir", dir3] with
    | .ok out =>
      let h := humanOf out
      pure (check "tl log truncates a >48-char title to 48 chars + ellipsis"
        ((h.splitOn "…").length ≥ 2
          && (h.splitOn (String.ofList (List.replicate 48 'A'))).length ≥ 2
          && (h.splitOn (String.ofList (List.replicate 49 'A'))).length == 1) h)
    | .error e => pure { name := "log title truncation", passed := false, msg := e.message })]
  -- (5) a title that sanitizes to empty renders as the bare id — no trailing space
  let dir4 ← freshDir
  IO.FS.createDirAll (System.FilePath.mk dir4 / "log")
  IO.FS.writeFile (System.FilePath.mk dir4 / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbcccc5555" { title := some evil }) 100 "2zzzzzzzzzzzz" "eve" 1 ++ "\n")
  o := o ++ [← (do match ← run' ["log", "--dir", dir4] with
    | .ok out =>
      let h := humanOf out
      pure (check "a title that sanitizes to empty renders as the bare id, no trailing space"
        ((h.splitOn "tl-aaaabbbbcccc5555").length ≥ 2
          && (h.splitOn "tl-aaaabbbbcccc5555 ").length == 1) h)
    | .error e => pure { name := "log title empty-sanitize", passed := false, msg := e.message })]
  return o

/-- `tl log --until <cursor>` (ADR-0025): backward history browsing and the
    dual-edge `{since, until}` cursor. Covers full-history-newest-first with both
    edges, backward paging that telescopes without overlap and terminates, the
    shared-HLC boundary tie-break across two replicas (each op delivered exactly
    once paging back — an HLC-only edge would skip or re-deliver the second), a
    bounded `--since C1 --until C2` window, the default page size (pages, not
    drains), and the edge-named malformed-cursor usage error. -/
def cliLogUntilTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let entryTarget (out : CmdOut) : Option String :=
    ((jArr out.data "entries").head?.bind (fun e => (jArr e "targets").head?)).bind (fun t => t.getStr?.toOption)
  -- (1) --until '' is the full history, newest-first, and reports both edges
  let dir ← freshDir
  let _a ← mkIssue dir "a"
  let _b ← mkIssue dir "b"
  let c ← mkIssue dir "c"
  o := o ++ [← expectData "log --until '' is full history newest-first with both cursor edges"
      ["log", "--until", "", "--json", "--dir", dir]
      (fun j => jNat j "count" == some 3
        -- both edges present AND populated (not the always-present empty-string key)
        && ((jSub j "cursor" "since").getD "").length > 0 && ((jSub j "cursor" "until").getD "").length > 0
        && (((jArr j "entries").head?.bind (fun e => (jArr e "targets").head?)).bind
              (fun t => t.getStr?.toOption)) == some ("tl-" ++ c))]
  -- (2) backward paging telescopes via cursor.until: pages are disjoint, then drains
  let pageTargets (out : CmdOut) : List String :=
    (jArr out.data "entries").filterMap (fun e => (jArr e "targets").head?.bind (fun t => t.getStr?.toOption))
  let p1 ← run' ["log", "--until", "", "--limit", "2", "--json", "--dir", dir]
  let (t1, u1) := match p1 with
    | .ok out => (pageTargets out, (jSub out.data "cursor" "until").getD "")
    | .error _ => ([], "")
  let p2 ← run' ["log", "--until", u1, "--limit", "2", "--json", "--dir", dir]
  let (t2, u2) := match p2 with
    | .ok out => (pageTargets out, (jSub out.data "cursor" "until").getD "")
    | .error _ => ([], "")
  let p3 ← run' ["log", "--until", u2, "--limit", "2", "--json", "--dir", dir]
  let n3 := match p3 with | .ok out => (jArr out.data "entries").length | .error _ => 99
  let overlap := t1.filter t2.contains
  o := o ++
    [check "backward page 1 delivers the newest 2 of 3" (t1.length == 2) s!"t1={t1}",
     check "backward page 2 telescopes to the remaining 1, disjoint from page 1"
       (t2.length == 1 && overlap.isEmpty) s!"t1={t1} t2={t2} overlap={overlap}",
     check "the two pages together cover all 3 ops with no repeat" ((t1 ++ t2).eraseDups.length == 3) s!"t1={t1} t2={t2}",
     check "backward paging terminates (page 3 is empty)" (n3 == 0) s!"n3={n3} u2={u2}"]
  -- (3) boundary tie-break: two replicas author an op at the SAME hlc; backward
  -- --limit 1 pages deliver each exactly once. The per-replica until edge splits
  -- them by the (hlc, replica, nonce) tie-break — an HLC-only edge skips or
  -- re-delivers the second; a non-accumulating until edge re-delivers on page 3.
  let dirB ← freshDir
  IO.FS.createDirAll (System.FilePath.mk dirB / "log")
  IO.FS.writeFile (System.FilePath.mk dirB / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbcccc000a" { title := some "A" }) 256 "2zzzzzzzzzzzz" "m" 1 ++ "\n")
  IO.FS.writeFile (System.FilePath.mk dirB / "log" / "3zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbcccc000b" { title := some "B" }) 256 "3zzzzzzzzzzzz" "m" 1 ++ "\n")
  let b1 ← run' ["log", "--until", "", "--limit", "1", "--json", "--dir", dirB]
  let (bn1, bt1, bu1) := match b1 with
    | .ok out => ((jArr out.data "entries").length, entryTarget out, (jSub out.data "cursor" "until").getD "")
    | .error _ => (0, none, "")
  let b2 ← run' ["log", "--until", bu1, "--limit", "1", "--json", "--dir", dirB]
  let (bn2, bt2, bu2) := match b2 with
    | .ok out => ((jArr out.data "entries").length, entryTarget out, (jSub out.data "cursor" "until").getD "")
    | .error _ => (0, none, "")
  let b3 ← run' ["log", "--until", bu2, "--limit", "1", "--json", "--dir", dirB]
  let bn3 := match b3 with | .ok out => (jArr out.data "entries").length | .error _ => 99
  o := o ++
    [check "same-HLC backward page 1 delivers one op" (bn1 == 1) s!"bn1={bn1}",
     check "same-HLC backward page 2 delivers the OTHER op (tie-break, no skip)"
       (bn2 == 1 && bt1.isSome && bt2.isSome && bt2 != bt1) s!"bt1={bt1} bt2={bt2}",
     check "same-HLC backward paging terminates without re-delivery" (bn3 == 0) s!"bn3={bn3} bu2={bu2}"]
  -- (4) a bounded window: --since C1 --until C3 keeps only ops strictly between
  let dirW ← freshDir
  let _w1 ← mkIssue dirW "w1"
  let c1 ← (do match ← run' ["log", "--json", "--dir", dirW] with
    | .ok out => pure ((jSub out.data "cursor" "since").getD "") | .error _ => pure "")
  let _w2 ← mkIssue dirW "w2"
  let _w3 ← mkIssue dirW "w3"
  let c3 ← (do match ← run' ["log", "--json", "--dir", dirW] with
    | .ok out => pure ((jSub out.data "cursor" "since").getD "") | .error _ => pure "")
  o := o ++ [← expectData "log --since C1 --until C3 is the bounded window (just the middle op)"
      ["log", "--since", c1, "--until", c3, "--json", "--dir", dirW]
      (fun j => jNat j "count" == some 1)]
  -- (4b) a windowed FORWARD feed with --limit loses no op: the undelivered remainder
  -- is reached by cursor.since (not cursor.until). Guards the resume-back edge against
  -- a future "fix" that mistakes the since-mode degenerate edge for a skip.
  let dirN ← freshDir
  let _n1 ← mkIssue dirN "n1"
  let cLo ← (do match ← run' ["log", "--limit", "1", "--since", "", "--json", "--dir", dirN] with
    | .ok out => pure ((jSub out.data "cursor" "since").getD "") | .error _ => pure "")
  let _n2 ← mkIssue dirN "n2"
  let _n3 ← mkIssue dirN "n3"
  let _n4 ← mkIssue dirN "n4"
  let cHi ← (do match ← run' ["log", "--json", "--dir", dirN] with
    | .ok out => pure ((jSub out.data "cursor" "since").getD "") | .error _ => pure "")
  -- window (cLo, cHi) = {n2, n3}; drain it forward one op at a time
  let q1 ← run' ["log", "--since", cLo, "--until", cHi, "--limit", "1", "--json", "--dir", dirN]
  let (qt1, qs1) := match q1 with
    | .ok out => (pageTargets out, (jSub out.data "cursor" "since").getD "")
    | .error _ => ([], "")
  let q2 ← run' ["log", "--since", qs1, "--until", cHi, "--limit", "1", "--json", "--dir", dirN]
  let qt2 := match q2 with | .ok out => pageTargets out | .error _ => []
  o := o ++
    [check "windowed forward page 1 delivers one op" (qt1.length == 1) s!"qt1={qt1}",
     check "windowed forward page 2 reaches the remainder via cursor.since (no op lost)"
       (qt2.length == 1 && (qt1.filter qt2.contains).isEmpty) s!"qt1={qt1} qt2={qt2}"]
  -- (5) a malformed --until cursor is a usage error whose message names --until
  -- (the edge param's whole point) — never a silent dump
  o := o ++
    [← expectErr "log --until bad segment is usage, and the message names --until"
       ["log", "--until", "garbage", "--dir", dir] .usage
       (fun e => (e.message.splitOn "--until").length > 1),
     ← expectErr "log --until with a non-numeric hlc is usage"
       ["log", "--until", "1zzzzzzzzzzzz:notanum:1", "--dir", dir] .usage]
  -- (5b) a hand-edited --until cursor repeating a replica collapses to the MIN
  -- (the conservative upper bound), not the max: the higher triple must not widen
  -- the window. With one own op at stamp S, `--until <S-as-(hlc,big-nonce)>,<S>`
  -- must exclude S (min picks the lower), i.e. deliver nothing.
  let dirD ← freshDir
  let _d1 ← mkIssue dirD "d1"
  let sCur ← (do match ← run' ["log", "--json", "--dir", dirD] with
    | .ok out => pure ((jSub out.data "cursor" "until").getD "") | .error _ => pure "")
  -- sCur is "<replica>:<hlc>:<nonce>" of d1; pair it with a higher-hlc triple for the
  -- same replica (append a digit ⇒ ×10, still < 2^64; the nonce is already near 2^128
  -- so it cannot be grown without tripping the bound). min collapses to the real hlc.
  let dup := match sCur.splitOn ":" with
    | [r, h, n] => s!"{r}:{h}0:{n},{r}:{h}:{n}"
    | _ => sCur
  o := o ++ [← expectData "log --until with a duplicate-replica cursor uses the MIN bound (excludes the op)"
      ["log", "--until", dup, "--json", "--dir", dirD]
      (fun j => jNat j "count" == some 0)]
  -- (6) --until's default --limit pages (like plain log, 10) and does not drain
  let dirP ← freshDir
  for k in [0:12] do let _ ← mkIssue dirP s!"i{k}"
  o := o ++ [← expectData "log --until '' defaults to a 10-entry page (count discloses the full 12)"
      ["log", "--until", "", "--json", "--dir", dirP]
      (fun j => jNat j "count" == some 12 && (jArr j "entries").length == 10)]
  return o

/-- `tl log` time selectors (ADR-0025): `--since`/`--until` accepting a duration,
    date, timestamp, or `all` alongside the cursor, plus `--last N`. Time bounds
    are best-effort over wall-clock; the rows stay deterministic by using `all`,
    a `1h` window (every just-created op is within the last hour), and far
    past/future absolute bounds whose verdict no timezone can flip. The cursor
    regression row pins that a version-vector value still routes to the exact path. -/
def cliLogTimeTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  for k in [0:4] do let _ ← mkIssue dir s!"t{k}"   -- 4 create ops
  o := o ++ [← expectData "log --since all returns the full history (oldest-first)"
    ["log", "--since", "all", "--json", "--dir", dir]
    (fun j => jNat j "count" == some 4 && (jArr j "entries").length == 4)]
  o := o ++ [← expectData "log --since 1h includes every recent op and emits a resume cursor"
    ["log", "--since", "1h", "--json", "--dir", dir]
    (fun j => jNat j "count" == some 4 && ((jSub j "cursor" "since").getD "").length > 0)]
  o := o ++ [← expectData "log --since a far-future date is empty"
    ["log", "--since", "2099-01-01", "--json", "--dir", dir]
    (fun j => jNat j "count" == some 0)]
  -- a time-started --since must return the skipped frontier, not an empty cursor:
  -- resuming with it continues from the query point, never replays the history
  let resumeRow ← (match ← run' ["log", "--since", "2099-01-01", "--json", "--dir", dir] with
    | .ok out => do
      let cur := (jSub out.data "cursor" "since").getD ""
      let r ← run' ["log", "--since", cur, "--json", "--dir", dir]
      pure (if cur.isEmpty then
              check "resuming a time-started --since does not replay the skipped history" false
                "cursor.since was empty (an empty cursor replays the whole log)"
            else match r with
              | .ok rr => check "resuming a time-started --since does not replay the skipped history"
                  (jNat rr.data "count" == some 0) rr.data.compress
              | .error e => { name := "time --since resume", passed := false, msg := e.message })
    | .error e => pure { name := "time --since cursor", passed := false, msg := e.message })
  o := o ++ [resumeRow]
  o := o ++
    [← expectData "log --until a far-future date includes all"
       ["log", "--until", "2099-01-01", "--json", "--dir", dir]
       (fun j => jNat j "count" == some 4),
     ← expectData "log --until a far-past date is empty"
       ["log", "--until", "2000-01-01", "--json", "--dir", dir]
       (fun j => jNat j "count" == some 0),
     ← expectData "log --until a far-future timestamp (explicit offset) includes all"
       ["log", "--until", "2099-01-01T00:00:00Z", "--json", "--dir", dir]
       (fun j => jNat j "count" == some 4)]
  o := o ++ [← expectData "log --last 2 returns the newest 2 (count discloses the full 4)"
    ["log", "--last", "2", "--json", "--dir", dir]
    (fun j => jNat j "count" == some 4 && (jArr j "entries").length == 2)]
  o := o ++ [← expectData "log --last 0 returns all (mirrors --limit 0)"
    ["log", "--last", "0", "--json", "--dir", dir]
    (fun j => (jArr j "entries").length == 4)]
  o := o ++ [← expectData "log --since all --last 2 tails the newest 2 of the window"
    ["log", "--since", "all", "--last", "2", "--json", "--dir", dir]
    (fun j => jNat j "count" == some 4 && (jArr j "entries").length == 2)]
  -- a version-vector value still routes to the exact frontier path (regression)
  let cursorRow ← (match ← run' ["log", "--json", "--dir", dir] with
    | .ok out => do
      let cur := (jSub out.data "cursor" "since").getD ""
      match ← run' ["log", "--since", cur, "--json", "--dir", dir] with
      | .ok r => pure (check "a cursor value still routes to the exact path (no ops after the full frontier)"
          (jNat r.data "count" == some 0) r.data.compress)
      | .error e => pure { name := "cursor regression resume", passed := false, msg := e.message }
    | .error e => pure { name := "cursor regression precondition", passed := false, msg := e.message })
  o := o ++ [cursorRow]
  o := o ++
    [← expectErr "log --since junk is usage" ["log", "--since", "soon", "--dir", dir] .usage,
     ← expectErr "log --last a non-number is usage" ["log", "--last", "abc", "--dir", dir] .usage,
     ← expectErr "log --limit together with --last is usage"
       ["log", "--limit", "5", "--last", "3", "--dir", dir] .usage,
     -- a bad-offset timestamp (has '-') teaches the bound forms, not a cursor error
     ← expectErr "log --since a bad-offset timestamp teaches the forms (not a cursor error)"
       ["log", "--since", "2026-06-20T12:00:00+25:00", "--dir", dir] .usage
       (fun e => (e.message.splitOn "recognized bound").length > 1),
     -- a cursor-shaped token (':' and no '-') still gets the cursor-specific error
     ← expectErr "log --since a malformed cursor still gets the cursor error"
       ["log", "--since", "notareplica:1:2", "--dir", dir] .usage
       (fun e => (e.message.splitOn "cursor").length > 1
                 && (e.message.splitOn "recognized bound").length == 1)]
  return o

/-- `tl init --stealth` (ADR-0001 §7): local-only state with zero repo-visible
    trace. Pins the marker, the suppressed discovery pointer, that writes still
    work, that `tl sync` fails closed with `stealth-mode`, the creation-fixed mode
    (re-init neither converts nor un-stealths), the marker-removal un-stealth, and
    that auto-sync never publishes even when `tl.autosync` is set by hand. -/
def cliStealthTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- (1) stealth init: created, marked, no sharing affordances
  let root ← IO.FS.createTempDir
  let dir := (root / ".tl").toString
  o := o ++ [(match ← run' ["init", "--stealth", "--dir", dir] with
    | .ok out => check "init --stealth reports stealth, notes local-only, suppresses the discovery pointer"
        (jBool out.data "stealth" == some true
          && out.notes.any (fun n => (n.splitOn "local-only").length > 1)
          && !out.notes.any (fun n => (n.splitOn "discoverable").length > 1))
        (String.intercalate " | " out.notes)
    | .error e => { name := "init --stealth", passed := false, msg := e.message })]
  o := o ++ [check "init --stealth wrote the gitignored stealth marker"
    (← (root / ".tl" / "local" / "stealth").pathExists)]
  -- (2) writes work in stealth (the CRDT degenerates to a single-replica fold)
  let sid ← mkIssue dir "stealth work"
  o := o ++ [← expectData "a stealth repo still creates and lists issues" ["ready", "--dir", dir]
    (fun j => (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ sid)))]
  -- (3) tl sync is refused with the stable stealth-mode code, not a silent
  -- no-op — and the message teaches the whole conversion: the marker path,
  -- that nothing migrates, and where the local guide lives
  o := o ++ [← expectErr "tl sync in a stealth repo is stealth-mode" ["sync", "--dir", dir] .stealthMode
    (fun e => (e.message.splitOn ".tl/local/stealth").length > 1
      && (e.message.splitOn "migrates nothing").length > 1
      && (e.message.splitOn ".tl/README.md").length > 1)]
  -- the generated primer carries the un-stealth guide the error points at
  let primer ← IO.FS.readFile (root / ".tl" / "README.md")
  o := o ++ [check "the .tl/README.md primer teaches the un-stealth conversion"
    ((primer.splitOn "local/stealth").length > 1
      && (primer.splitOn "unchanged").length > 1) primer]
  -- the taught paths are the REAL ones: under a custom --dir the marker and
  -- primer do not live under `.tl`, and an error naming `.tl/...` would send
  -- the user to a path that does not exist
  let customRoot ← IO.FS.createTempDir
  let customDir := (customRoot / "custom-state").toString
  let _ ← run' ["init", "--stealth", "--dir", customDir]
  o := o ++ [← expectErr "a custom --dir stealth repo is still stealth-mode"
    ["sync", "--dir", customDir] .stealthMode
    (fun e => (e.message.splitOn (customDir ++ "/local/stealth")).length > 1
      && (e.message.splitOn (customDir ++ "/README.md")).length > 1
      && (e.message.splitOn "`.tl/local/stealth`").length == 1)]
  o := o ++ [(match ← run' ["init", "--stealth", "--dir", customDir] with
    | .ok out => check "the custom --dir init note names the real marker path"
        (out.notes.any (fun n => (n.splitOn (customDir ++ "/local/stealth")).length > 1)
          && !out.notes.any (fun n => (n.splitOn "`.tl/local/stealth`").length > 1))
        (String.intercalate " | " out.notes)
    | .error e => { name := "custom --dir init note", passed := false, msg := e.message })]
  -- (4) the mode is fixed at creation: re-init --stealth is idempotent, a plain
  -- re-init does not un-stealth
  o := o ++
    [← expectData "re-init --stealth stays stealth (created false)" ["init", "--stealth", "--dir", dir]
       (fun j => jBool j "stealth" == some true && jBool j "created" == some false),
     ← expectData "a plain re-init does not un-stealth" ["init", "--dir", dir]
       (fun j => jBool j "stealth" == some true)]
  -- (5) un-stealth = remove the marker; sync no longer reports stealth-mode
  IO.FS.removeFile (root / ".tl" / "local" / "stealth")
  o := o ++ [(match ← run' ["sync", "--dir", dir] with
    | .ok _ => check "after removing the marker, sync runs (no stealth-mode)" true ""
    | .error e => check "after removing the marker, sync is not stealth-mode"
        (e.code != .stealthMode) e.code.wire)]
  -- (6) control: a normal init is not stealth and offers the discovery pointer
  let root2 ← IO.FS.createTempDir
  IO.FS.writeFile (root2 / "AGENTS.md") "# p\n"
  let nDir := (root2 / ".tl").toString
  o := o ++ [(match ← run' ["init", "--dir", nDir] with
    | .ok out => check "a normal init is not stealth and offers the discovery pointer"
        (jBool out.data "stealth" == some false
          && out.notes.any (fun n => (n.splitOn "discoverable").length > 1))
        (String.intercalate " | " out.notes)
    | .error e => { name := "normal init control", passed := false, msg := e.message })]
  o := o ++ [← expectData "--stealth on an existing non-stealth repo is ignored (mode fixed at creation)"
    ["init", "--stealth", "--dir", nDir] (fun j => jBool j "stealth" == some false)]
  -- (7) auto-sync gate: in a git repo with tl.autosync set by hand, a stealth
  -- write still does not publish, so a sibling clone sees nothing
  let groot ← IO.FS.createTempDir
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", groot.toString, "init", "-q"] } : IO _)
  let aDir := (groot / ".tl").toString
  let bDir := (groot / ".tlB").toString
  let _ ← run' ["init", "--stealth", "--dir", aDir]
  let _ ← run' ["init", "--dir", bDir]
  let _ ← (IO.Process.output { cmd := "git", args := #["-C", groot.toString, "config", "tl.autosync", "true"] } : IO _)
  let _ ← run' ["create", "stealth write must not publish", "--dir", aDir, "--actor", "a"]
  o := o ++ [← expectData "stealth write does not auto-publish even with tl.autosync on"
    ["list", "--dir", bDir, "--json"] (fun j => jNat j "count" == some 0)]
  -- (8) no --sync/--verify bracket reaches refs/tl/log: exercise every sync-bearing
  -- path in the stealth repo, then assert the shared ref was never created
  let _ ← run' ["ready", "--sync", "--dir", aDir]
  let _ ← run' ["doctor", "--sync", "--dir", aDir]
  let _ ← run' ["create", "via preWriteRefresh", "--dir", aDir, "--actor", "a"]
  let refLs ← (IO.Process.output { cmd := "git", args := #["-C", groot.toString, "rev-parse", "--verify", "--quiet", "refs/tl/log"] } : IO _)
  o := o ++ [check "no --sync path ever creates refs/tl/log in a stealth repo"
    (refLs.exitCode != 0) s!"refs/tl/log exists: {refLs.stdout}"]
  -- the best-effort --sync bracket discloses the skip rather than silently sharing
  o := o ++ [(match ← run' ["ready", "--sync", "--dir", aDir] with
    | .ok out => check "ready --sync in stealth discloses the skip"
        (out.notes.any (fun n => (n.splitOn "stealth").length > 1)) (String.intercalate " | " out.notes)
    | .error e => { name := "ready --sync in stealth", passed := false, msg := e.message })]
  return o

/-- `tl list --deferred` (ADR-0010): the read facet over the `v.deferred` view —
    only open issues whose `deferUntil` is still in the future. Pins that a
    future-deferred issue appears, a past-deferUntil one does not (it auto-resumed),
    a plain open one does not, undefer drops it, and the rows carry `deferred:true`. -/
def cliListDeferredTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let a ← mkIssue dir "plain open"
  let b ← mkIssue dir "deferred future"
  let c ← mkIssue dir "deferred past"
  let _ ← run' ["defer", "tl-" ++ b, "--until", "2099-01-01", "--dir", dir, "--actor", "t"]
  let _ ← run' ["defer", "tl-" ++ c, "--until", "2000-01-01", "--dir", dir, "--actor", "t"]
  o := o ++ [← expectData "list --deferred shows only the open + future-deferUntil issue"
    ["list", "--deferred", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").all (fun r => jBool r "deferred" == some true)
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ b))
      && !(jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ a))
      && !(jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ c)))]
  -- the list row carries the wake-up deferUntil (triage; human/json parity with show)
  o := o ++ [← expectData "an actively-deferred list row carries the deferUntil wake-up time"
    ["list", "--deferred", "--flat", "--dir", dir, "--json"]
    (fun j => (jArr j "items").all (fun r => (jStr r "deferUntil").isSome))]
  let _ ← run' ["undefer", "tl-" ++ b, "--dir", dir, "--actor", "t"]
  o := o ++ [← expectData "after undefer, list --deferred is empty"
    ["list", "--deferred", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 0)]
  let _ ← run' ["defer", "tl-" ++ a, "--for", "48h", "--dir", dir, "--actor", "t"]
  let humanRow ← (match ← run' ["list", "--deferred", "--dir", dir] with
    | .ok out => pure (check "list --deferred human summary names the facet"
        ((out.human.splitOn "deferred issue").length > 1) out.human)
    | .error e => pure { name := "list --deferred human", passed := false, msg := e.message })
  o := o ++ [humanRow]
  -- tree mode (the default render): a facet must hide a non-matching child of a
  -- matching parent — the tree shows exactly the filtered rows the count reports
  let dir3 ← freshDir
  let e ← mkIssue dir3 "deferred epic Etitle"
  let _ ← mkIssue dir3 "child Tnotdeferred" ["--parent", "tl-" ++ e]
  let _ ← run' ["defer", "tl-" ++ e, "--for", "72h", "--dir", dir3, "--actor", "t"]
  let treeRow ← (match ← run' ["list", "--deferred", "--dir", dir3] with
    | .ok out => pure (check "list --deferred (tree) shows the deferred epic but hides its non-deferred child"
        ((out.human.splitOn "Etitle").length > 1 && (out.human.splitOn "Tnotdeferred").length == 1) out.human)
    | .error e => pure { name := "list --deferred tree", passed := false, msg := e.message })
  o := o ++ [treeRow]
  -- composes with --label (AND): only deferred issues carrying the label
  let dir4 ← freshDir
  let p ← mkIssue dir4 "deferred labeled"
  let q ← mkIssue dir4 "deferred unlabeled"
  let _ ← run' ["label", "add", "tl-" ++ p, "area:x", "--dir", dir4, "--actor", "t"]
  let _ ← run' ["defer", "tl-" ++ p, "--until", "2099-01-01", "--dir", dir4, "--actor", "t"]
  let _ ← run' ["defer", "tl-" ++ q, "--until", "2099-01-01", "--dir", dir4, "--actor", "t"]
  o := o ++ [← expectData "list --deferred --label composes as AND (only the labeled deferred issue)"
    ["list", "--deferred", "--label", "area:x", "--flat", "--dir", dir4, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ p))
      && !(jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ q)))]
  return o

/-- `tl list --status` (ADR-0020): repeatable ⇒ OR over effectiveStatus;
    a named closed status self-includes (bypasses the default open-only gate); a
    bad spelling is a usage error; the match is on effectiveStatus, not raw status. -/
def cliListStatusTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let openId ← mkIssue dir "open task"
  let inProgId ← mkIssue dir "in-progress task"
  let doneId ← mkIssue dir "done task"
  let cancId ← mkIssue dir "cancelled task"
  let _ ← run' ["claim", "tl-" ++ inProgId, "--dir", dir, "--actor", "alice"]
  let _ ← run' ["close", "tl-" ++ doneId, "--as", "done", "--dir", dir, "--actor", "alice"]
  let _ ← run' ["close", "tl-" ++ cancId, "--as", "cancelled", "--dir", dir, "--actor", "alice"]
  o := o ++ [← expectData "list --status open keeps only the open issue"
    ["list", "--status", "open", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ openId))
      && (jArr j "items").all (fun r => jStr r "effectiveStatus" == some "open"))]
  o := o ++ [← expectData "list --status repeats compose as OR (open or in_progress)"
    ["list", "--status", "open", "--status", "in_progress", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ inProgId)))]
  -- the facets inherit the uniform parser: the `--flag=value` form is accepted
  -- (ADR-0020 — frozen intentionally, not a facet-specific rule)
  o := o ++ [← expectData "list --status=open (the = value form) is accepted"
    ["list", "--status=open", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1)]
  o := o ++ [← expectData "list --status done self-includes closed (no --all needed)"
    ["list", "--status", "done", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ doneId)))]
  o := o ++ [← expectData "list --status done --status cancelled OR-includes both closed"
    ["list", "--status", "done", "--status", "cancelled", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ doneId))
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ cancId)))]
  o := o ++ [← expectErr "list --status with a bad value is usage"
    ["list", "--status", "stuck", "--dir", dir] .usage]
  -- matches effectiveStatus, not raw status: an epic rolled up to done by its
  -- only child matches --status done and is excluded from --status open
  let dir2 ← freshDir
  let epic ← mkIssue dir2 "rolled-up epic"
  let kid ← mkIssue dir2 "only child" ["--parent", "tl-" ++ epic]
  let _ ← run' ["close", "tl-" ++ kid, "--as", "done", "--dir", dir2, "--actor", "t"]
  o := o ++ [← expectData "list --status done matches an epic rolled up to done (effectiveStatus)"
    ["list", "--status", "done", "--flat", "--dir", dir2, "--json"]
    (fun j => (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ epic)))]
  o := o ++ [← expectData "list --status open excludes the rolled-up-done epic"
    ["list", "--status", "open", "--flat", "--dir", dir2, "--json"]
    (fun j => !(jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ epic)))]
  let expectedList (name : String) (dir : String) (total openN inProgress doneN : Nat) :
      IO Outcome := do
    let list ← run' ["list", "--all", "--dir", dir]
    let stats ← run' ["stats", "--dir", dir]
    match list, stats with
    | .ok rows, .ok counts =>
      let items := jArr rows.data "items"
      let count (status : String) :=
        (items.filter (fun item => jStr item "effectiveStatus" == some status)).length
      return check name (items.length == total &&
        count "open" == openN && count "in_progress" == inProgress && count "done" == doneN &&
        jNat counts.data "open" == some openN && jNat counts.data "inProgress" == some inProgress &&
        jNat counts.data "done" == some doneN &&
        (rows.human.splitOn "\n").contains
          s!"Total: {total} issues ({openN} open, {inProgress} in progress)") rows.human
    | .error e, _ | _, .error e => return check name false e.message
  o := o ++ [← expectedList "list footer and stats agree on a done epic" dir2 2 0 0 2]
  -- A live claim can become an epic when another write adds its first child.
  -- Its effective status is open while the ordinary task remains in progress.
  let claimedEpic ← mkIssue dir2 "claimed parent"
  let claimedTask ← mkIssue dir2 "claimed task"
  let _ ← run' ["claim", "tl-" ++ claimedEpic, "--dir", dir2, "--actor", "t"]
  let _ ← run' ["claim", "tl-" ++ claimedTask, "--dir", dir2, "--actor", "t"]
  let _ ← mkIssue dir2 "open child" ["--parent", "tl-" ++ claimedEpic]
  o := o ++ [← expectedList "list footer and stats agree on mixed tree statuses" dir2 5 2 1 2]
  let humanRow ← (match ← run' ["list", "--status", "open", "--flat", "--dir", dir] with
    | .ok out => pure (check "list --status human summary names the facet"
        ((out.human.splitOn "filtered by status open").length > 1) out.human)
    | .error e => pure { name := "list --status human", passed := false, msg := e.message })
  o := o ++ [humanRow]
  -- composes with another facet as AND (status AND priority)
  let dir3 ← freshDir
  let _ ← mkIssue dir3 "open p0" ["-p", "0"]
  let openP2 ← mkIssue dir3 "open p2"
  o := o ++ [← expectData "list --status open --priority 2 composes as AND"
    ["list", "--status", "open", "--priority", "2", "--flat", "--dir", dir3, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ openP2)))]
  return o

/-- `tl list --assignee` (ADR-0013): repeatable ⇒ OR; exact, case-sensitive (an
    identity is discrete); `me` resolves to the current actor. -/
def cliListAssigneeTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let a ← mkIssue dir "alice work"
  let b ← mkIssue dir "bob work"
  let _ ← mkIssue dir "unassigned work"
  let _ ← run' ["claim", "tl-" ++ a, "--dir", dir, "--actor", "alice"]
  let _ ← run' ["claim", "tl-" ++ b, "--dir", dir, "--actor", "bob"]
  o := o ++ [← expectData "list --assignee alice keeps only alice's issue"
    ["list", "--assignee", "alice", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ a)))]
  o := o ++ [← expectData "list --assignee repeats compose as OR (alice or bob)"
    ["list", "--assignee", "alice", "--assignee", "bob", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2)]
  o := o ++ [← expectData "list --assignee with no holder matches nothing"
    ["list", "--assignee", "carol", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 0)]
  o := o ++ [← expectData "list --assignee is case-sensitive (Alice ≠ alice)"
    ["list", "--assignee", "Alice", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 0)]
  -- `me` resolves to the current actor: claim without --actor, then filter by me —
  -- both resolve through the same actor chain, so they agree regardless of env
  let dir2 ← freshDir
  let mine ← mkIssue dir2 "my work"
  let _ ← mkIssue dir2 "not claimed"
  let _ ← run' ["claim", "tl-" ++ mine, "--dir", dir2]
  o := o ++ [← expectData "list --assignee me resolves to the current actor"
    ["list", "--assignee", "me", "--flat", "--dir", dir2, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ mine)))]
  -- the human summary echoes the raw `me` token, not the resolved actor (no
  -- identity/email leaked into the headline)
  let meHuman ← (match ← run' ["list", "--assignee", "me", "--flat", "--dir", dir2] with
    | .ok out => pure (check "list --assignee me echoes `me` in the summary, not the resolved actor"
        ((out.human.splitOn "filtered by assignee me").length > 1) out.human)
    | .error e => pure { name := "list --assignee me human", passed := false, msg := e.message })
  o := o ++ [meHuman]
  -- a closed-but-still-assigned issue: --assignee refines the open set (hidden by
  -- the default gate), --all surfaces it (close does not clear the assignee register)
  let dir3 ← freshDir
  let ca ← mkIssue dir3 "closed but assigned"
  let _ ← run' ["claim", "tl-" ++ ca, "--dir", dir3, "--actor", "alice"]
  let _ ← run' ["close", "tl-" ++ ca, "--as", "done", "--dir", dir3, "--actor", "alice"]
  o := o ++ [← expectData "list --assignee alice hides a closed-but-assigned issue (open gate)"
    ["list", "--assignee", "alice", "--flat", "--dir", dir3, "--json"]
    (fun j => jNat j "count" == some 0)]
  o := o ++ [← expectData "list --assignee alice --all surfaces the closed-but-assigned issue"
    ["list", "--assignee", "alice", "--all", "--flat", "--dir", dir3, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ ca)))]
  -- the summary echoes untrusted assignee text: a control byte in the matched
  -- assignee must be stripped from the human footer (Tl/Cli/Sanitize.lean contract)
  let esc := Char.ofNat 27
  let evil := String.ofList [esc, 'r', 'e', 'd']
  let dir4 ← freshDir
  let ev ← mkIssue dir4 "evil assignee work"
  let _ ← run' ["claim", "tl-" ++ ev, "--dir", dir4, "--actor", evil]
  let sanRow ← (match ← run' ["list", "--assignee", evil, "--flat", "--dir", dir4] with
    | .ok out => pure (check "list --assignee strips control bytes from the human summary"
        (!out.human.toList.contains esc) out.human)
    | .error e => pure { name := "list --assignee sanitize", passed := false, msg := e.message })
  o := o ++ [sanRow]
  return o

/-- `tl list --priority` (ADR-0020): repeatable ⇒ OR; exact 0–4; a
    non-0–4 value is a usage error; it refines the open set (no gate bypass). -/
def cliListPriorityTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let p0 ← mkIssue dir "p0 work" ["-p", "0"]
  let p2 ← mkIssue dir "p2 work"
  let p4 ← mkIssue dir "p4 work" ["-p", "4"]
  o := o ++ [← expectData "list --priority 0 keeps only p0"
    ["list", "--priority", "0", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ p0)))]
  -- the global `-p` ⇒ `--priority` alias also reaches the facet (ADR-0020 —
  -- frozen intentionally; the facets add no parsing rules of their own)
  o := o ++ [← expectData "list -p 0 (the global -p alias) works for the facet"
    ["list", "-p", "0", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ p0)))]
  o := o ++ [← expectData "list --priority repeats compose as OR (0 or 4)"
    ["list", "--priority", "0", "--priority", "4", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ p0))
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ p4)))]
  o := o ++ [← expectData "list --priority 2 matches the default-priority issue"
    ["list", "--priority", "2", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ p2)))]
  o := o ++ [← expectErr "list --priority out of range is usage"
    ["list", "--priority", "9", "--dir", dir] .usage]
  o := o ++ [← expectErr "list --priority non-number is usage"
    ["list", "--priority", "high", "--dir", dir] .usage]
  -- refines the open set: a done p1 is hidden unless --all (no closed-gate bypass)
  let dir2 ← freshDir
  let donep1 ← mkIssue dir2 "done p1" ["-p", "1"]
  let _ ← run' ["close", "tl-" ++ donep1, "--as", "done", "--dir", dir2, "--actor", "t"]
  o := o ++ [← expectData "list --priority 1 hides a closed match (no gate bypass)"
    ["list", "--priority", "1", "--flat", "--dir", dir2, "--json"]
    (fun j => jNat j "count" == some 0)]
  o := o ++ [← expectData "list --priority 1 --all surfaces the closed match"
    ["list", "--priority", "1", "--all", "--flat", "--dir", dir2, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ donep1)))]
  let prioHuman ← (match ← run' ["list", "--priority", "0", "--flat", "--dir", dir] with
    | .ok out => pure (check "list --priority human summary names the facet"
        ((out.human.splitOn "filtered by priority 0").length > 1) out.human)
    | .error e => pure { name := "list --priority human", passed := false, msg := e.message })
  o := o ++ [prioHuman]
  -- `--priority` repeats only on `list`; making it repeatable there must NOT relax
  -- the single-value duplicate guard on create/update (per-command repeatable scope)
  o := o ++ [← expectErr "create rejects a duplicate --priority (single-value flag)"
    ["create", "dup prio", "--priority", "1", "--priority", "2", "--dir", dir] .usage]
  o := o ++ [← expectErr "update rejects a duplicate --priority (single-value flag)"
    ["update", "tl-" ++ p0, "--priority", "1", "--priority", "2", "--dir", dir] .usage]
  return o

/-- `tl list --blocked`: open issues with ≥1 unclosed blocker (the derived
    `blocked` view); closing the blocker discharges it. -/
def cliListBlockedTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let blocker ← mkIssue dir "the blocker"
  let blockedId ← mkIssue dir "the dependent" ["--blocked-by", "tl-" ++ blocker]
  let _ ← mkIssue dir "free work"
  o := o ++ [← expectData "list --blocked keeps only the blocked issue"
    ["list", "--blocked", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ blockedId))
      && (jArr j "items").all (fun r => jBool r "blocked" == some true))]
  let _ ← run' ["close", "tl-" ++ blocker, "--as", "done", "--dir", dir, "--actor", "t"]
  o := o ++ [← expectData "list --blocked is empty after the blocker closes"
    ["list", "--blocked", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 0)]
  -- human summary names the blocked facet via the `filtered by` suffix — a token
  -- the legend ("! blocked") and the row's `[blocked]` flag do NOT carry, so this
  -- actually proves the suffix is emitted (not just any "blocked" on the page)
  let dir2 ← freshDir
  let bk ← mkIssue dir2 "bk"
  let _ ← mkIssue dir2 "bd" ["--blocked-by", "tl-" ++ bk]
  let humanRow ← (match ← run' ["list", "--blocked", "--flat", "--dir", dir2] with
    | .ok out => pure (check "list --blocked human summary names the facet"
        ((out.human.splitOn "filtered by blocked").length > 1) out.human)
    | .error e => pure { name := "list --blocked human", passed := false, msg := e.message })
  o := o ++ [humanRow]
  -- a zero-result gate-bypassing facet must not read as an empty backlog: with
  -- issues present but none deferred/stale, the empty line names the facet
  let dir3 ← freshDir
  let _ ← mkIssue dir3 "plain"
  let deferredEmpty ← (match ← run' ["list", "--deferred", "--flat", "--dir", dir3] with
    | .ok out => pure (check "list --deferred with no matches names the facet"
        ((out.human.splitOn "filtered by deferred").length > 1) out.human)
    | .error e => pure { name := "list --deferred human", passed := false, msg := e.message })
  let staleEmpty ← (match ← run' ["list", "--stale", "1h", "--flat", "--dir", dir3] with
    | .ok out => pure (check "list --stale with no matches names the facet and window"
        ((out.human.splitOn "filtered by stale 1h").length > 1) out.human)
    | .error e => pure { name := "list --stale human", passed := false, msg := e.message })
  -- and a facet that DID match keeps its distinctive headline unduplicated
  let dfr ← mkIssue dir3 "deferred one"
  let _ ← run' ["defer", "tl-" ++ dfr, "--until", "2099-01-01", "--dir", dir3, "--actor", "t"]
  let deferredHit ← (match ← run' ["list", "--deferred", "--flat", "--dir", dir3] with
    | .ok out => pure (check "a matching --deferred headline does not repeat the facet"
        ((out.human.splitOn "1 deferred issue (").length > 1
          && (out.human.splitOn "filtered by deferred").length == 1) out.human)
    | .error e => pure { name := "list --deferred hit human", passed := false, msg := e.message })
  o := o ++ [deferredEmpty, staleEmpty, deferredHit]
  return o

/-- Cross-facet composition (ADR-0020: different facets compose with
    AND): the gate-bypassing / AND-within facets (`--deferred`/`--label`) combined
    with the new single-valued facets still narrow to the intersection. -/
def cliListFacetComposeTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- --deferred (gate-bypassing) AND --priority (open-set refinement)
  let dir ← freshDir
  let dp0 ← mkIssue dir "deferred p0" ["-p", "0"]
  let dp2 ← mkIssue dir "deferred p2"
  let _ ← run' ["defer", "tl-" ++ dp0, "--until", "2099-01-01", "--dir", dir, "--actor", "t"]
  let _ ← run' ["defer", "tl-" ++ dp2, "--until", "2099-01-01", "--dir", dir, "--actor", "t"]
  o := o ++ [← expectData "list --deferred --priority 0 composes as AND"
    ["list", "--deferred", "--priority", "0", "--flat", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ dp0))
      && !(jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ dp2)))]
  -- --label (AND-within) AND a closed --status: the label refines the closed set
  -- that --status surfaced (both bypass/extend the open gate, and still intersect)
  let dir2 ← freshDir
  let ld ← mkIssue dir2 "labeled done"
  let ud ← mkIssue dir2 "unlabeled done"
  let _ ← run' ["label", "add", "tl-" ++ ld, "x", "--dir", dir2, "--actor", "t"]
  let _ ← run' ["close", "tl-" ++ ld, "--as", "done", "--dir", dir2, "--actor", "t"]
  let _ ← run' ["close", "tl-" ++ ud, "--as", "done", "--dir", dir2, "--actor", "t"]
  o := o ++ [← expectData "list --label x --status done composes as AND (label refines the closed set)"
    ["list", "--label", "x", "--status", "done", "--flat", "--dir", dir2, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ ld))
      && !(jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ ud)))]
  return o

/-- `tl ready --label` / `--assignee` (ADR-0020): the same two facets `list`
    takes, over the ranked workable set — shared predicates (`labelFacet` /
    `assigneeFacet`), shared `[filtered by …]` echo, `count` the post-filter
    total, and no facet able to widen past `readyFast`'s workable set. -/
def cliReadyFacetTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- --label: filters to carriers, AND across repeats, and leaves the ranking
  let dir ← freshDir
  let dirEmpty ← freshDir   -- an initialized project with no issues at all
  let a ← mkIssue dir "alpha" ["-p", "0"]
  let b ← mkIssue dir "beta"
  let _ ← mkIssue dir "gamma"
  let _ ← run' ["label", "add", "tl-" ++ a, "feature", "--dir", dir, "--actor", "t"]
  let _ ← run' ["label", "add", "tl-" ++ a, "parser", "--dir", dir, "--actor", "t"]
  let _ ← run' ["label", "add", "tl-" ++ b, "feature", "--dir", dir, "--actor", "t"]
  o := o ++ [← expectData "ready --label filters to carriers"
    ["ready", "--label", "feature", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2
      && (jArr j "items").all (fun r =>
            jStr r "id" == some ("tl-" ++ a) || jStr r "id" == some ("tl-" ++ b)))]
  o := o ++ [← expectData "ready --label is AND across repeats"
    ["ready", "--label", "feature", "--label", "parser", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ a)))]
  o := o ++ [← expectData "ready --label keeps the ranked order (p0 first)"
    ["ready", "--label", "feature", "--dir", dir, "--json"]
    (fun j => ((jArr j "items").head?.bind (fun r => jStr r "id")) == some ("tl-" ++ a))]
  -- `count` is the post-filter total and `--limit` caps only `items` (the
  -- list-payload discipline: truncation is disclosed, never silent)
  o := o ++ [← expectData "ready --label count is the post-filter total; --limit caps items only"
    ["ready", "--label", "feature", "--limit", "1", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2 && (jArr j "items").length == 1)]
  -- `staleness` describes the view, not the result set: still present under a facet
  o := o ++ [← expectData "ready --label still carries the staleness field"
    ["ready", "--label", "feature", "--dir", dir, "--json"]
    (fun j => (jGet j "staleness").isSome)]
  -- the human summary names the active filters, and a no-match run says so
  -- rather than a bare "nothing is ready" (the filter, not the backlog, is empty)
  o := o ++ [← (match ← run' ["ready", "--label", "feature", "--dir", dir] with
    | .ok out => pure (check "ready --label human summary names the facet"
        ((out.human.splitOn "filtered by label feature").length > 1) out.human)
    | .error e => pure { name := "ready --label human", passed := false, msg := e.message })]
  o := o ++ [← (match ← run' ["ready", "--label", "nosuch", "--dir", dir] with
    | .ok out => pure (check "ready with no facet match names the filter in the empty line"
        ((out.human.splitOn "nothing is ready [filtered by label nosuch]").length > 1) out.human)
    | .error e => pure { name := "ready empty facet human", passed := false, msg := e.message })]
  o := o ++ [← expectData "ready with no facet match is count 0, not the unfiltered set"
    ["ready", "--label", "nosuch", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 0 && (jArr j "items").isEmpty)]
  -- a facet cannot widen the workable set: a labeled issue that is blocked,
  -- deferred, an epic, or in-progress stays out (readyFast's conjuncts hold first)
  let dirW ← freshDir
  let blocker ← mkIssue dirW "the blocker"
  let blockedI ← mkIssue dirW "blocked carrier" ["--blocked-by", "tl-" ++ blocker]
  let defI ← mkIssue dirW "deferred carrier"
  let kid ← mkIssue dirW "the child"
  let epic ← mkIssue dirW "epic carrier"
  let progI ← mkIssue dirW "in-progress carrier"
  for i in [blockedI, defI, epic, progI] do
    let _ ← run' ["label", "add", "tl-" ++ i, "w", "--dir", dirW, "--actor", "t"]
  let _ ← run' ["label", "add", "tl-" ++ blocker, "w", "--dir", dirW, "--actor", "t"]
  let _ ← run' ["defer", "tl-" ++ defI, "--until", "2099-01-01", "--dir", dirW, "--actor", "t"]
  let _ ← run' ["parent", "set", "tl-" ++ kid, "tl-" ++ epic, "--dir", dirW, "--actor", "t"]
  let _ ← run' ["claim", "tl-" ++ progI, "--dir", dirW, "--actor", "t"]
  o := o ++ [← expectData "ready --label cannot widen past readyFast (only the workable carrier)"
    ["ready", "--label", "w", "--dir", dirW, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ blocker)))]
  -- --assignee over the workable set. A claim sets in_progress (which `ready`
  -- excludes), so the honest scenario is an OPEN issue that still carries an
  -- assignee: seed a foreign `create` dated ahead (within the skew window), then
  -- claim — the claim's lower-stamped status write loses while its assignee write
  -- survives (the ADR-0013 partial win), leaving open + assigned = ready.
  let dirA ← freshDir
  let _ ← mkIssue dirA "warm the clock"    -- seeds the persisted HLC at wall-clock now
  let paId := "aaaabbbbccccdd11"
  let paHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dirA / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create paId { title := some "SeededAhead" }) paHlc "2zzzzzzzzzzzz" "eve" ++ "\n")
  let _ ← run' ["claim", "tl-" ++ paId, "--dir", dirA, "--actor", "carol"]
  o := o ++ [← expectData "the partial-win target is open, assigned, and ready (test premise)"
    ["show", "tl-" ++ paId, "--dir", dirA]
    (fun j => jStr j "status" == some "open" && jStr j "assignee" == some "carol"
      && jBool j "ready" == some true)]
  o := o ++ [← expectData "ready --assignee keeps only the assigned workable issue"
    ["ready", "--assignee", "carol", "--dir", dirA, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ paId)))]
  o := o ++ [← expectData "ready --assignee is exact and case-sensitive (Carol ≠ carol)"
    ["ready", "--assignee", "Carol", "--dir", dirA, "--json"]
    (fun j => jNat j "count" == some 0)]
  o := o ++ [← expectData "ready --assignee is OR across repeats"
    ["ready", "--assignee", "carol", "--assignee", "eve", "--dir", dirA, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ paId)))]
  o := o ++ [← expectData "ready --assignee skips the unassigned workable issue"
    ["ready", "--assignee", "nobody", "--dir", dirA, "--json"]
    (fun j => jNat j "count" == some 0)]
  -- --label AND --assignee compose (different facets ⇒ AND)
  let _ ← run' ["label", "add", "tl-" ++ paId, "z", "--dir", dirA, "--actor", "t"]
  o := o ++ [← expectData "ready --label --assignee composes as AND (both hold)"
    ["ready", "--label", "z", "--assignee", "carol", "--dir", dirA, "--json"]
    (fun j => jNat j "count" == some 1)]
  o := o ++ [← expectData "ready --label --assignee composes as AND (one fails ⇒ empty)"
    ["ready", "--label", "z", "--assignee", "eve", "--dir", dirA, "--json"]
    (fun j => jNat j "count" == some 0)]
  -- `me` resolves through the same ambient actor chain the claim used (no
  -- --actor on either side), and the human echo keeps the raw `me` token so no
  -- identity/email reaches the headline
  let dirM ← freshDir
  let _ ← mkIssue dirM "warm the clock"
  let meId := "aaaabbbbccccdd22"
  let meHlc := ((← nowMs) + 60000) * 2 ^ 16
  IO.FS.writeFile (System.FilePath.mk dirM / "log" / "2zzzzzzzzzzzz.jsonl")
    (foreignLine (.create meId { title := some "SeededAhead" }) meHlc "2zzzzzzzzzzzz" "eve" ++ "\n")
  let _ ← run' ["claim", "tl-" ++ meId, "--dir", dirM]
  o := o ++ [← expectData "ready --assignee me resolves to the current actor"
    ["ready", "--assignee", "me", "--dir", dirM, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ meId)))]
  o := o ++ [← (match ← run' ["ready", "--assignee", "me", "--dir", dirM] with
    | .ok out => pure (check "ready --assignee me echoes `me`, not the resolved actor"
        ((out.human.splitOn "filtered by assignee me").length > 1) out.human)
    | .error e => pure { name := "ready --assignee me human", passed := false, msg := e.message })]
  -- the echoed values are untrusted free text: a control byte in a matched
  -- assignee (and in a label) is stripped from the footer (Sanitize.lean contract)
  let esc := Char.ofNat 27
  let evil := String.ofList [esc, 'r', 'e', 'd']
  o := o ++ [← (match ← run' ["ready", "--assignee", evil, "--label", evil, "--dir", dirM] with
    | .ok out => pure (check "ready strips control bytes from the echoed facet values"
        (!out.human.toList.contains esc) out.human)
    | .error e => pure { name := "ready facet sanitize", passed := false, msg := e.message })]
  -- the grammar scopes the facets: `ready` takes these two and no more, and the
  -- refusal TEACHES where the withheld facet lives (`tl list` takes it) rather
  -- than only reporting an unknown flag — the hint is derived from the grammar
  -- table (`commandsWithFlag`), so it cannot drift from the real surface
  let facetElsewhere := fun (e : Tl.Error) =>
    (e.message.splitOn "`tl list`").length > 1 && (e.message.splitOn "ready").length > 1
  o := o ++ [← expectErr "ready rejects a list-only facet (--status), naming tl list"
    ["ready", "--status", "open", "--dir", dir] .usage facetElsewhere]
  o := o ++ [← expectErr "ready rejects a list-only facet (--priority), naming tl list"
    ["ready", "--priority", "0", "--dir", dir] .usage facetElsewhere]
  o := o ++ [← expectErr "ready rejects a list-only facet (--blocked), naming tl list"
    ["ready", "--blocked", "--dir", dir] .usage facetElsewhere]
  -- `--all` is shared by two other commands, so this pins the plural hint arm
  -- (`take it`, not the single-destination `takes it`).
  o := o ++ [← expectErr "an unknown flag shared by multiple commands names every destination"
    ["ready", "--all", "--dir", dir] .usage
    (fun e => e.message.contains "`tl list` / `tl note list` take it")]
  o := o ++ [← expectErr "a widely shared unknown flag bounds its destination hint"
    ["ready", "--actor", "alice", "--dir", dir] .usage
    (fun e => e.message.contains "more commands" && e.message.length < 300)]
  -- a flag no command takes falls back to `tl help <verb>`, still naming the verb
  o := o ++ [← expectErr "an entirely unknown flag names the verb and its help"
    ["ready", "--nosuchflag", "--dir", dir] .usage
    (fun e => (e.message.splitOn "tl help ready").length > 1)]
  -- on a two-token verb the hint must name the help TOPIC: `help` takes at most
  -- one name, so `tl help dep add` would itself be a usage error
  o := o ++ [← expectErr "an unknown flag on a two-token verb names a help command that works"
    ["dep", "add", "tl-aaaaaaaaaaaaaaaa", "tl-bbbbbbbbbbbbbbbb", "--nosuchflag", "--dir", dir]
    .usage (fun e => (e.message.splitOn "tl help dep`").length > 1)]
  o := o ++ [← expectData "the help command that hint names is itself valid"
    ["help", "dep", "--json"] (fun _ => true)]
  -- a boolean flag given a value is its own usage arm, distinct from unknown
  o := o ++ [← expectErr "a boolean flag given as --flag=value says to pass it bare"
    ["ready", "--json=true", "--dir", dir] .usage
    (fun e => (e.message.splitOn "pass it bare").length > 1
      && (e.message.splitOn "--json=true").length > 1)]
  -- a missing facet value is the uniform parser's usage error, not a silent skip
  o := o ++ [← expectErr "ready --label with no value is usage"
    ["ready", "--dir", dir, "--label"] .usage]
  o := o ++ [← expectErr "ready --assignee with no value is usage"
    ["ready", "--dir", dir, "--assignee"] .usage]
  -- Facets query the complete stored string domain. Values that sanitize to an
  -- empty display remain exact-match filterable, and the human echo uses an
  -- explicit placeholder rather than an ambiguous dangling clause.
  let controlOnly := String.ofList [Char.ofNat 1]
  let _ ← run' ["label", "add", "tl-" ++ a, controlOnly, "--dir", dir, "--actor", "t"]
  o := o ++ [← expectData "a control-only label accepted by label add remains filterable"
    ["ready", "--label", controlOnly, "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ a)))]
  o := o ++ [← (match ← run' ["ready", "--label", controlOnly, "--dir", dir] with
    | .ok out => pure (check "a sanitizer-empty label has a visible filter placeholder"
        (out.human.contains "filtered by label (empty after sanitization)") out.human)
    | .error e => pure { name := "sanitizer-empty label placeholder", passed := false, msg := e.message })]
  o := o ++ [← (match ← run' ["ready", "--label", "", "--dir", dir] with
    | .ok out => pure (check "an empty exact-match facet is accepted and visibly echoed"
        (jNat out.data "count" == some 0
          && out.human.contains "filtered by label (empty after sanitization)") out.human)
    | .error e => pure { name := "empty exact-match facet", passed := false, msg := e.message })]

  -- The actor write path accepts the same domain. Pin both write→filter
  -- reachability and the nested claim.currentAssignee sanitizer on the claim and
  -- show success payloads (the sibling issue.assignee was already sanitized).
  let dirS ← freshDir
  let controlId ← mkIssue dirS "control actor"
  o := o ++ [← expectData "claim sanitizes a control-only currentAssignee"
    ["claim", "tl-" ++ controlId, "--actor", controlOnly, "--dir", dirS, "--json"]
    (fun j => ((jGet j "claim").bind (fun c => jStr c "currentAssignee")) == some "")]
  o := o ++ [← expectData "show sanitizes a control-only currentAssignee"
    ["show", "tl-" ++ controlId, "--dir", dirS, "--json"]
    (fun j => ((jGet j "claim").bind (fun c => jStr c "currentAssignee")) == some "")]
  o := o ++ [← expectData "a control-only actor accepted by claim remains filterable"
    ["list", "--assignee", controlOnly, "--flat", "--dir", dirS, "--json"]
    (fun j => jNat j "count" == some 1
      && (jArr j "items").any (fun r => jStr r "id" == some ("tl-" ++ controlId)))]
  o := o ++ [← (match ← run' ["list", "--assignee", controlOnly, "--flat", "--dir", dirS] with
    | .ok out => pure (check "a sanitizer-empty assignee has a visible filter placeholder"
        (out.human.contains "filtered by assignee (empty after sanitization)") out.human)
    | .error e => pure { name := "sanitizer-empty assignee placeholder", passed := false, msg := e.message })]
  let emptyActorId ← mkIssue dirS "empty actor"
  o := o ++ [← expectErr "claim refuses an explicitly empty actor before writing"
    ["claim", "tl-" ++ emptyActorId, "--actor", "", "--dir", dirS] .usage
    (fun e => e.message.contains "--actor is empty"),
    ← expectData "the refused claim leaves the issue open and unassigned"
    ["show", "tl-" ++ emptyActorId, "--dir", dirS]
    (fun j => jStr j "status" == some "open" && (jStr j "assignee").isNone)]
  let oversizedActor := String.ofList (List.replicate 2048 'a')
  let oversizedId ← mkIssue dirS "oversized actor"
  let boundedCurrent := fun (j : Json) =>
    match (jGet j "claim").bind (fun c => jStr c "currentAssignee") with
    | some value => value.utf8ByteSize < 1100 && value.contains "[truncated]"
    | none => false
  o := o ++ [← expectData "claim bounds an oversized currentAssignee"
    ["claim", "tl-" ++ oversizedId, "--actor", oversizedActor, "--dir", dirS, "--json"]
    boundedCurrent]
  o := o ++ [← expectData "show bounds an oversized currentAssignee"
    ["show", "tl-" ++ oversizedId, "--dir", dirS, "--json"] boundedCurrent]

  -- Parsed list syntax still precedes `me` resolution and project discovery.
  o := o ++ [← expectErr "list parses --stale before `me` resolution and project discovery"
    ["list", "--assignee", "me", "--stale", "soon", "--dir", "/nonexistent/tl/dir"]
    .usage (fun e => (e.message.splitOn "valid duration").length > 1)]
  -- `--limit 0` means "all rows" under a facet too (the other arm of the cap)
  o := o ++ [← expectData "ready --limit 0 with a facet returns every match"
    ["ready", "--label", "feature", "--limit", "0", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2 && (jArr j "items").length == 2)]
  -- the `--json` payload shape is exactly the pinned ready keys under a facet:
  -- the filters are deliberately NOT echoed as a data field (ADR-0020), which
  -- only an exact key-set pin can catch
  o := o ++ [← expectData "ready --json keys under a facet are exactly count/items/staleness"
    ["ready", "--label", "feature", "--dir", dir, "--json"]
    (fun j => jKeys j == ["count", "items", "staleness"])]
  -- `staleness` describes the VIEW, not the result set: it is byte-identical to
  -- the unfiltered run's value, including when the facet empties the list
  let stalenessOf := fun (args : List String) => do
    match ← run' args with
    | .ok out => pure (some ((jGet out.data "staleness").getD Json.null).compress)
    | .error _ => pure none
  let bare ← stalenessOf ["ready", "--dir", dir, "--json"]
  let filtered ← stalenessOf ["ready", "--label", "feature", "--dir", dir, "--json"]
  let emptied ← stalenessOf ["ready", "--label", "nosuch", "--dir", dir, "--json"]
  o := o ++ [check "ready's staleness is unchanged by a facet (and by an empty result)"
    (bare.isSome && bare == filtered && bare == emptied)
    s!"bare={bare} filtered={filtered} emptied={emptied}"]
  -- --sync composes with a facet: the advisory line still precedes the suffixed
  -- summary, and a remote-less repo degrades to a note rather than failing
  o := o ++ [← expectData "ready --sync with a facet still filters (best-effort sync)"
    ["ready", "--sync", "--label", "feature", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2)]
  -- `list`'s zero-result line names the filter too (parity with ready's empty
  -- line): a typo'd value must not read as an empty backlog
  o := o ++ [← (match ← run' ["list", "--label", "nosuch", "--flat", "--dir", dir] with
    | .ok out => pure (check "list's no-match line names the filter (parity with ready)"
        ((out.human.splitOn "no issues [filtered by label nosuch]").length > 1) out.human)
    | .error e => pure { name := "list empty facet human", passed := false, msg := e.message })]
  o := o ++ [← (match ← run' ["list", "--label", "nosuch", "--dir", dir] with
    | .ok out => pure (check "the tree render's no-match line names the filter too"
        ((out.human.splitOn "no issues [filtered by label nosuch]").length > 1) out.human)
    | .error e => pure { name := "list tree empty facet human", passed := false, msg := e.message })]
  o := o ++ [← (match ← run' ["list", "--flat", "--dir", dirEmpty] with
    | .ok out => pure (check "an unfiltered empty list still says a bare `no issues`"
        (out.human.trimAscii.toString == "no issues") out.human)
    | .error e => pure { name := "list bare empty human", passed := false, msg := e.message })]
  -- the assembled footer clause is bounded like every other rendered field: many
  -- long repeats cannot compose an unbounded one-line summary (ADR-0014 bounds)
  let long := String.ofList (List.replicate 900 'x')
  let manyArgs := (List.replicate 40 ["--label", long]).flatten
  o := o ++ [← (match ← run' (["ready", "--dir", dir] ++ manyArgs) with
    | .ok out => pure (check "the [filtered by …] clause is byte-bounded, with the cut disclosed"
        (out.human.utf8ByteSize < 4096 && (out.human.splitOn "truncated").length > 1)
        s!"{out.human.utf8ByteSize} bytes")
    | .error e => pure { name := "facet echo bound", passed := false, msg := e.message })]
  -- the `--flag=value` form reaches the facets (the uniform parser, ADR-0020)
  o := o ++ [← expectData "ready --label=value (the = form) works"
    ["ready", "--label=feature", "--dir", dir, "--json"]
    (fun j => jNat j "count" == some 2)]
  return o

/-- Distinguish a positional token from a flag value and check the durable
    record through a fresh read. The existing option grammar reserves a
    leading double dash in positionals. A named value can use `--flag=value`. -/
private def cliTextBoundaryTests : IO (List Outcome) := do
  let mut outcomes := []
  let dir ← freshDir
  let cases :=
    [("empty", ""), ("whitespace", " \t"), ("dash", "-word"), ("double dash", "--word"),
     ("id affix", "tl-look"), ("uppercase", "MiXeD"), ("space", "two words"), ("newline", "a\nb"),
     ("control", "a\x1b[31mb"), ("large", String.ofList (List.replicate 65537 'x'))]
  let args := ["--dir", dir, "--actor", "writer"]
  let readArgs := ["--dir", dir]
  let isUsage (result : Except Tl.Error CmdOut) :=
    match result with | .error e => e.code == .usage | .ok _ => false
  for ((name, raw), index) in cases.zipIdx do
    let slug := s!"boundary-{index}"
    let blank := raw.trimAscii.isEmpty
    let positional := !raw.startsWith "--"
    let create ← run' (["create", raw, "--slug", slug] ++ args)
    let (id, createOK) ← match create with
      | .ok out => pure ((jStr out.data "id").getD "",
          !blank && positional && jStr out.data "title" == some (sanitizeSingle raw))
      | .error e =>
        let bare ← mkIssue dir "fallback title" ["--slug", slug]
        pure ("tl-" ++ bare, (blank || !positional) && e.code == .usage)
    let update ← run' (["update", id, "--title=" ++ raw, "--description=" ++ raw] ++ args)
    let _ ← run' (["update", id, "--description=" ++ raw] ++ args)
    let title := if blank then "fallback title" else sanitizeSingle raw
    let label ← run' (["label", "add", id, raw] ++ args)
    let note ← run' (["note", "add", id, raw] ++ args)
    let key ← run' (["meta", "set", id, raw, "key-value"] ++ args)
    let value ← run' (["meta", "set", id, "data-value", raw] ++ args)
    let claim ← run' (["claim", id, "--actor=" ++ raw] ++ readArgs)
    let shown ← run' (["show", slug] ++ readArgs)
    let listed ← run' (["list", "--assignee=" ++ raw, "--limit", "0"] ++ readArgs)
    let notes ← run' (["note", "list", id] ++ readArgs)
    let requirePositional (result : Except Tl.Error CmdOut) :=
      if positional && !blank then result.isOk else isUsage result
    let writes := createOK && (if blank then isUsage update else update.isOk) &&
      [label, note, key].all requirePositional &&
      (if positional then value.isOk else isUsage value) &&
      (if raw.isEmpty then isUsage claim else claim.isOk)
    let readOK := match shown, listed, notes with
      | .ok issue, .ok rows, .ok journal =>
        let expectedPositional := positional && !blank
        let single := sanitizeSingle raw
        let metadata := jGet issue.data "meta"
        let labels := (jArr issue.data "labels").filterMap (·.getStr?.toOption)
        let entries := jArr journal.data "notes"
        jStr issue.data "id" == some id && jStr issue.data "title" == some title &&
          jStr issue.data "description" == some (sanitizeMulti raw) &&
          jStr issue.data "assignee" == (if raw.isEmpty then none else some single) &&
          labels == (if expectedPositional then [single] else []) &&
          (metadata.bind (jStr · raw)) == (if expectedPositional then some "key-value" else none) &&
          (metadata.bind (jStr · "data-value")) == (if positional then some single else none) &&
          (if expectedPositional then (entries.map (jStr · "text")) == [some (sanitizeMulti raw)]
            else entries.isEmpty) &&
          ((jArr rows.data "items").any (fun row => jStr row "id" == some id)) == !raw.isEmpty
      | _, _, _ => false
    outcomes := outcomes ++ [
      check s!"free-text {name}: writes follow field and option grammar" writes,
      check s!"free-text {name}: show, slug, note list and assignee list round-trip" readOK]
  return outcomes ++ [← expectErr "a bare double dash is an unknown option under the current grammar"
    (["create", "--", "-word"] ++ args) .usage
    (fun e => e.message.contains "unknown flag")]

private def cliInvalidArgvTests : IO (List Outcome) := do
  let mut outcomes := []
  let dir ← freshDir
  let bare ← mkIssue dir "base" ["--slug", "argv-test"]
  let id := "tl-" ++ bare
  let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  -- The shell supplies a byte that Lean cannot construct in a String. Only
  -- the marker is substituted. Every argument is forwarded as one token.
  let argv := String.intercalate "\n" [
    "exe=$1",
    "shift",
    "marker=$(printf 'bad\\377end')",
    "n=$#",
    "while [ \"$n\" -gt 0 ]; do",
    "  a=$1; shift",
    "  case $a in @raw@) a=$marker;; esac",
    "  set -- \"$@\" \"$a\"",
    "  n=$((n - 1))",
    "done",
    "exec \"$exe\" \"$@\"" ]
  let run (args : List String) := IO.Process.output {
    cmd := "/bin/sh"
    args := #["-c", argv, "fixture", exe.toString] ++ (args ++ ["--dir", dir, "--json"]).toArray }
  let replacement := "bad�end"
  let cases : List (String × List String × (Json → Bool)) :=
    [("title", ["update", id, "--title", "@raw@"], fun j => jStr j "title" == some replacement),
     ("description", ["update", id, "--description", "@raw@"], fun j =>
       jStr j "description" == some replacement),
     ("label", ["label", "add", id, "@raw@"], fun j => jStr j "label" == some replacement),
     ("meta key", ["meta", "set", id, "@raw@", "value"], fun j => jStr j "key" == some replacement),
     ("meta value", ["meta", "set", id, "key", "@raw@"], fun j => jStr j "value" == some replacement),
     ("note", ["note", "add", id, "@raw@"], fun j => jSub j "note" "text" == some replacement),
     ("actor", ["claim", id, "--actor", "@raw@"], fun j => jStr j "assignee" == some replacement),
     ("assignee facet", ["list", "--assignee", "@raw@"], fun j =>
       (jArr j "items").any (fun item => jStr item "id" == some id))]
  for (field, args, accepts) in cases do
    let out ← run args
    let result := (Json.parse out.stdout).toOption.bind (jGet · "data")
    outcomes := outcomes ++ [check s!"invalid UTF-8 argv is repaired before {field} processing"
      (out.exitCode == 0 && result.any accepts) (out.stdout ++ out.stderr)]
  let slug ← run ["update", id, "--slug", "@raw@"]
  return outcomes ++ [check "invalid UTF-8 argv cannot become an accepted slug"
    (slug.exitCode == 2 &&
      ((Json.parse slug.stdout).toOption.bind (fun j => jSub j "error" "code")) == some "usage")
    (slug.stdout ++ slug.stderr)]

private def cliIssueListParityTests : IO (List Outcome) := do
  let dir ← freshDir
  let a ← mkIssue dir "prerequisite"
  let b ← mkIssue dir "dependent" ["--blocked-by", "tl-" ++ a]
  let c ← mkIssue dir "cycle member"
  let _ ← run' ["dep", "add", "tl-" ++ c, "tl-" ++ c, "--dir", dir]
  let _ ← run' ["note", "add", "tl-" ++ a, "journal entry", "--dir", dir]
  let ids := [a, b, c].map ("tl-" ++ ·)
  let showsId (human id : String) : Bool :=
    if id.startsWith "tl-" then
      (human.splitOn " ").any fun word =>
        word.startsWith "tl-" && word.length >= 3 + shortIdFloor && id.startsWith word &&
        (ids.filter (·.startsWith word)) == [id]
    else human.contains s!"[{id}]"
  let fieldIds (field : String) (j : Json) := (jArr j field).filterMap (jStr · "id")
  let stringIds (field : String) (j : Json) := (jArr j field).filterMap (·.getStr?.toOption)
  let rows : List (List String × (Json → List String)) :=
    [(["ready"], fieldIds "items"), (["list"], fieldIds "items"),
     (["list", "--flat"], fieldIds "items"),
     (["dep", "critical"], fieldIds "items"),
     (["dep", "cycles"], fun j => (jArr j "cycles").flatMap (stringIds "issues")),
     (["dep", "path", "tl-" ++ a, "tl-" ++ b], stringIds "path"),
     (["unblocks", "tl-" ++ a], fieldIds "freed"),
     (["why", "tl-" ++ b], fun j => (jGet j "explanation").toList.flatMap (fieldIds "nodes")),
     (["note", "list", "tl-" ++ a], fieldIds "notes"),
     (["log", "--since", "all"], fun j => (jArr j "entries").flatMap (stringIds "targets"))]
  rows.mapM fun (argv, members) => do
    let name := s!"{String.intercalate " " (argv.take 2)}: human output includes each JSON issue"
    match ← run' (argv ++ ["--dir", dir]) with
    | .error e => return check name false e.message
    | .ok out =>
      let shown := members out.data
      -- Normalize line separators only. Keep complete tokens to ensure one id
      -- cannot satisfy two witnesses that happen to share a prefix.
      let human := out.human.replace "\n" " "
      return check name (!shown.isEmpty && shown.all (showsId human)) out.human

private def cliTitleSlugTests : IO (List Outcome) := do
  let mut outcomes := []
  let dir ← freshDir
  let bare ← mkIssue dir "original title" ["--slug", "original-2"]
  let id := "tl-" ++ bare
  let command (args : List String) := args ++ ["--dir", dir]
  let root ← IO.FS.createTempDir
  try
    let imported := (root / ".tl").toString
    let input := root / "records.jsonl"
    let write (title : String) (slug : Option Json) :=
      IO.FS.writeFile input ((Json.mkObj ([("id", Json.str "source"), ("title", Json.str title)] ++
        (slug.toList.map ("slug", ·)))).compress ++ "\n")
    let importArgs := ["import", input.toString, "--dir", imported]
    for (name, title) in [("empty", ""), ("ASCII whitespace", " \t\r\n"),
        ("Unicode whitespace", String.singleton (Char.ofNat 0x3000))] do
      let explains (e : Tl.Error) := e.message.contains "give a title"
      write title none
      outcomes := outcomes ++ [
        ← expectErr s!"create refuses {name} title" (command ["create", title]) .usage explains,
        ← expectErr s!"update refuses {name} title" (command ["update", id, "--title", title])
          .usage explains,
        ← expectErr s!"import refuses {name} title" importArgs .malformedLine explains]
    for (name, slug) in [("empty", ""), ("uppercase", "Camel"), ("reserved prefix", "tl-hidden"),
        ("whitespace", " "), ("leading hyphen", "-slug"), ("trailing hyphen", "slug-"),
        ("double hyphen", "a--b"), ("punctuation", "a:b"), ("non-ASCII", "café"),
        ("embedded space", "two words"), ("newline", "break\nline")] do
      let explains (e : Tl.Error) := e.message.contains "give a slug matching"
      write "valid title" (some (Json.str slug))
      outcomes := outcomes ++ [
        ← expectErr s!"create refuses {name} slug" (command ["create", "title", "--slug", slug])
          .usage explains,
        ← expectErr s!"update refuses {name} slug" (command ["update", id, "--slug", slug])
          .usage explains,
        ← expectErr s!"import refuses {name} slug" importArgs .malformedLine explains]
    write "valid title" (some (Json.num 1))
    outcomes := outcomes ++ [
      ← expectErr "import requires an optional slug to be a string" importArgs .malformedLine
        (fun e => e.message.contains "\"slug\" must be a string"),
      check "import field refusals leave no state directory"
        (!(← (System.FilePath.mk imported).pathExists)) imported,
      ← expectData "refused title and slug writes leave the existing issue intact"
        (command ["show", "original-2"])
        (fun j => jStr j "id" == some id && jStr j "title" == some "original title"),
      ← expectData "refused creates leave no extra row" (command ["list", "--all"])
        (fun j => jNat j "count" == some 1),
      ← expectData "update accepts a valid mixed letter and digit slug"
        (command ["update", id, "--slug", "n0-73", "--title", "  retained text  "])
        (fun j => jStr j "slug" == some "n0-73"),
      ← expectData "updated slug resolves without changing the issue id" (command ["show", "N0-73"])
        (fun j => jStr j "id" == some id && jStr j "title" == some "  retained text  ")]
    let longSlug := String.ofList (List.replicate 2048 'x')
    outcomes := outcomes ++ [
      ← expectData "ordinary updates accept a slug beyond the bulk-import size limit"
        (command ["update", id, "--slug", longSlug])
        (fun j => jStr j "slug" == some (sanitizeSingle longSlug)),
      ← expectData "an ordinary over-bound slug remains resolvable with its original bytes"
        (command ["show", longSlug]) (fun j => jStr j "id" == some id)]
    write "imported title" (some (Json.str "imported-7"))
    outcomes := outcomes ++ [
      ← expectData "import writes valid optional slug" importArgs (fun j => jNat j "issues" == some 1),
      ← expectData "imported slug resolves to the seeded issue" ["show", "imported-7", "--dir", imported]
        (fun j => jStr j "title" == some "imported title" && jStr j "slug" == some "imported-7")]
    write "second import" (some Json.null)
    outcomes := outcomes ++ [← expectData "import accepts a null optional slug"
      (importArgs ++ ["--force"]) (fun j => jNat j "issues" == some 1)]
    let stem := "1zzzzzzzzzzzz"
    let foreign := System.FilePath.mk dir / "log" / (stem ++ ".jsonl")
    let stamp := ((← nowMs) + 10000) * 2 ^ 16
    IO.FS.writeFile foreign
      (foreignLine (.update bare { title := some "", slug := some (some "Legacy Slug") })
        stamp stem "peer" ++ "\n")
    outcomes := outcomes ++ [
      ← expectData "read tolerates blank title and noncanonical slug from an older segment"
        (command ["show", id])
        (fun j => jStr j "title" == some "" && jStr j "slug" == some "Legacy Slug"),
      ← expectData "list keeps the legacy issue findable by id" (command ["list", "--all"])
        (fun j => (jArr j "items").any (fun item => jStr item "id" == some id))]
    let exe := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
    for (args, hint) in [(["create", " "], "give a title"), (["update", id, "--title", ""], "give a title"),
        (["create", "title", "--slug", "Bad"], "give a slug"),
        (["update", id, "--slug", ""], "give a slug")] do
      let run (flags : List String) := IO.Process.output {
        cmd := exe.toString
        args := (command args ++ flags).toArray }
      let human ← run ["--plain"]
      let json ← run ["--json"]
      let envelope := (Json.parse json.stdout).toOption
      outcomes := outcomes ++ [check s!"human and JSON both refuse {args.headD ""} with {hint}"
        (human.exitCode == 2 && json.exitCode == 2 && human.stdout.isEmpty &&
          human.stderr == json.stderr && human.stderr.contains hint &&
          (envelope.bind (fun j => jSub j "error" "code")) == some "usage" &&
          (envelope.bind (fun j => jSub j "error" "message")).any (·.contains hint)) json.stdout]
    return outcomes
  finally
    IO.FS.removeDirAll root

/-- `tl import` (ADR-0005) — the differential test: import the committed
    fixture `Tests/fixtures/import-sample.jsonl`, then assert the materialized
    state matches the records' fields, statuses, and edges, and `ready`
    matches the unblocked set the graph implies. Plus determinism (byte-stable
    re-import), the two safety gates, and the fail-closed malformed-line
    paths. The fixture is read from the repo checkout (cwd-relative, like the
    imports/doc-grammar suites) and copied into a temp dir before importing,
    so import behavior itself stays temp-dir hermetic. -/
def cliImportTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let fixturePath : System.FilePath := "Tests" / "fixtures" / "import-sample.jsonl"
  if !(← fixturePath.pathExists) then
    return [check "import: committed fixture present at cwd" false
      s!"could not find {fixturePath} under cwd {(← IO.currentDir)} — run tltest from the repo root"]
  let fixture? ← try pure (some (← IO.FS.readFile fixturePath)) catch e => do
    o := o ++ [check "import: committed fixture readable" false s!"{fixturePath}: {e}"]
    pure none
  let some fixture := fixture? | return o
  let root ← IO.FS.createTempDir
  let fpath := (root / "in.jsonl").toString
  IO.FS.writeFile (root / "in.jsonl") fixture
  let dir := (root / ".tl").toString
  let idOf (src : String) : String := "tl-" ++ Tl.Import.importIssueId Tl.Import.SourceTag.defaultTag src
  let pinned := [("PROJ-1", "cz6w4b4kghxawqz7"),
    ("PROJ-7", "trmyjm09qsd4m1bx"),
    ("PROJ-42", "sc3a5yye6s1pa8cr"),
    ("PROJ-9", "bqg8j89sw0g79n1d"),
    ("PROJ-3", "5yfcsgxhf4sbx42r")]
  o := o ++ [check "import fixture keeps its published issue IDs"
    (pinned.all fun (src, expected) => idOf src == "tl-" ++ expected) "fixture ID changed",
    ← expectErr "a colon in a source tag gives a usage refusal before reading input"
      ["import", fpath ++ ".absent", "--source", "team:a", "--dir", dir] .usage]
  let colonFile := root / "colon.jsonl"
  IO.FS.writeFile colonFile "{\"id\":\"a:7\",\"title\":\"sample\"}\n"
  o := o ++ [← expectData "a source record ID may contain colons"
    ["import", colonFile.toString, "--source", "team", "--dir", (root / "colon-state").toString]
    (fun j => jNat j "issues" == some 1)]
  -- import: 5 issues, the priority clamp + the dangling edge both disclosed
  o := o ++ [← expectData "import seeds the issues and discloses the clamp + the dangling edge"
    ["import", fpath, "--dir", dir]
    (fun j => jNat j "issues" == some 5 && jNat j "ops" != some 0
      && (jArr j "disclosures").any (fun d => ((d.getStr?.toOption.getD "").splitOn "clamped").length > 1)
      && (jArr j "disclosures").any (fun d => ((d.getStr?.toOption.getD "").splitOn "not in the import").length > 1))]
  -- differential oracle: each record materializes to its fields/status
  o := o ++
    [← expectData "imported in_progress issue: status / assignee / priority / labels"
       ["show", idOf "PROJ-42", "--dir", dir]
       (fun j => jStr j "status" == some "in_progress" && jStr j "assignee" == some "alice"
         && jNat j "priority" == some 1 && (jArr j "labels").length == 1),
     ← expectData "imported done issue is closed done"
       ["show", idOf "PROJ-7", "--dir", dir] (fun j => jStr j "status" == some "done"),
     ← expectData "an imported issue reports provenance.source = imported (not native)"
       ["show", idOf "PROJ-42", "--dir", dir]
       (fun j => ((jGet j "provenance").bind (fun p => jStr p "source")) == some "imported"),
     ← expectData "imported epic is an epic (rolled up over its children)"
       ["show", idOf "PROJ-1", "--dir", dir] (fun j => jBool j "isEpic" == some true),
     ← expectData "imported issue: out-of-range priority clamped to 4, deferred set"
       ["show", idOf "PROJ-9", "--dir", dir]
       (fun j => jNat j "priority" == some 4 && jBool j "deferred" == some true && (jStr j "deferUntil").isSome),
     ← expectData "imported duplicate is cancelled"
       ["show", idOf "PROJ-3", "--dir", dir] (fun j => jStr j "status" == some "cancelled"),
     ← expectData "imported notes lower to one journal entry (ADR-0027/0005)"
       ["note", "list", idOf "PROJ-42", "--dir", dir]
       (fun j => jNat j "count" == some 1
         && ((jArr j "notes").head?.bind (fun n => jStr n "text"))
              == some "Imported from Jira with two open questions"
         && ((jArr j "notes").head?.bind (fun n => jStr n "id")).any (fun h => h.length == 16)),
     ← expectData "show --json carries the imported journal entry array"
       ["show", idOf "PROJ-42", "--dir", dir]
       (fun j => (jArr j "notes").length == 1)]
  -- edges: blocks (blocker done ⇒ not blocked), parent, related all present
  o := o ++ [← expectData "imported edges: blocks + parent + related, not blocked (blocker is done)"
    ["show", idOf "PROJ-42", "--dir", dir]
    (fun j => jBool j "blocked" == some false
      && (jArr j "dependencies").any (fun e => jStr e "type" == some "blocks")
      && (jArr j "dependencies").any (fun e => jStr e "type" == some "parent")
      && (jArr j "dependencies").any (fun e => jStr e "type" == some "related"))]
  -- ready matches the import graph: nothing workable (done / in_progress / deferred / epic)
  o := o ++ [← expectData "ready matches the unblocked set the import implies (none)"
    ["ready", "--dir", dir] (fun j => jNat j "count" == some 0)]
  -- determinism: a re-import into a fresh repo yields a byte-identical segment
  let readSeg (dpath : String) : IO String := do
    let entries ← (System.FilePath.mk dpath / "log").readDir
    let parts ← entries.toList.mapM (fun e => IO.FS.readFile e.path)
    pure (String.join parts)
  let root2 ← IO.FS.createTempDir
  IO.FS.writeFile (root2 / "in.jsonl") fixture
  let dir2 := (root2 / ".tl").toString
  let _ ← run' ["import", (root2 / "in.jsonl").toString, "--dir", dir2]
  o := o ++ [check "re-import is byte-stable (identical seed segment)"
    ((← readSeg dir) == (← readSeg dir2)) "segment bytes differ across imports"]
  -- the --force gate: a non-empty log refuses, --force proceeds
  o := o ++
    [← expectErr "import into a non-empty log needs --force"
       ["import", fpath, "--dir", dir] .forceRequired,
     ← expectData "import --force re-seeds the non-empty log"
       ["import", fpath, "--dir", dir, "--force"] (fun j => jNat j "issues" == some 5)]
  -- the bounds gate (separate from --force): over --max refuses, --allow-large proceeds
  let root3 ← IO.FS.createTempDir
  IO.FS.writeFile (root3 / "in.jsonl") fixture
  let dir3 := (root3 / ".tl").toString
  o := o ++
    [← expectErr "import over the size bound needs --allow-large or a raised --max"
       ["import", (root3 / "in.jsonl").toString, "--dir", dir3, "--max", "10"] .forceRequired,
     ← expectData "import --allow-large proceeds past the bound"
       ["import", (root3 / "in.jsonl").toString, "--dir", dir3, "--max", "10", "--allow-large"]
       (fun j => jNat j "issues" == some 5)]
  -- fail-closed malformed-line paths
  let badDir ← IO.FS.createTempDir
  let writeBad (name content : String) : IO String := do
    IO.FS.writeFile (badDir / name) content; pure (badDir / name).toString
  -- One row per fail-closed path in `parseRecord` and its two shared helpers,
  -- plus the duplicate-source-id check in `cmdImport`. Each pins the stable
  -- `code` *and* a substring of the message that names the offending field,
  -- because every class shares one code and a code-only row would not notice
  -- one arm rerouting into another. The parse loop runs before `initTarget`,
  -- so a refusal must also leave no freshly created `.tl/` — the fail-closed
  -- half of the contract, checked once per row below.
  let malformedRow (tag name content needle : String) : IO (Outcome × String) := do
    let path ← writeBad s!"{tag}.jsonl" content
    let dir := (badDir / tag).toString
    let row ← expectErr name ["import", path, "--dir", dir] .malformedLine
      (fun e => (e.message.splitOn needle).length > 1)
    pure (row, dir)
  let cases : List (String × String × String × String) :=
    [ ("a", "invalid JSON is malformed-line",
        "{not json}\n", "not valid JSON"),
      ("b", "a missing title is malformed-line",
        "{\"id\":\"X\"}\n", "needs a string \"title\""),
      ("c", "an unknown status is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"status\":\"wat\"}\n", "unknown status"),
      ("d", "a duplicate source id is malformed-line",
        "{\"id\":\"X\",\"title\":\"a\"}\n{\"id\":\"X\",\"title\":\"b\"}\n",
        "two records with id"),
      ("e", "a record with no string id is malformed-line",
        "{\"title\":\"t\"}\n", "needs a string \"id\""),
      ("f", "a line that is not a JSON object is malformed-line",
        "5\n", "needs a string \"id\""),
      ("g", "an ill-typed status is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"status\":5}\n", "\"status\" must be a string"),
      ("h", "a fractional priority is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"priority\":1.5}\n", "whole number 0–4"),
      ("i", "a negative priority is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"priority\":-1}\n", "whole number 0–4"),
      ("j", "an ill-typed priority is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"priority\":\"high\"}\n", "whole number 0–4"),
      ("k", "an unknown closeResolution is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"status\":\"done\",\"closeResolution\":\"wat\"}\n",
        "unknown closeResolution"),
      ("l", "an ill-typed closeResolution is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"closeResolution\":5}\n",
        "\"closeResolution\" must be a string"),
      ("m", "an ill-typed assignee is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"assignee\":5}\n", "\"assignee\" must be a string"),
      ("n", "an ill-typed description is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"description\":5}\n", "\"description\" must be a string"),
      ("p", "ill-typed notes are malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"notes\":5}\n", "\"notes\" must be a string"),
      ("q", "an ill-typed duplicateOf is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"duplicateOf\":5}\n", "\"duplicateOf\" must be a string"),
      ("r", "an ill-typed parent is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"parent\":5}\n", "\"parent\" must be a string"),
      ("s", "a non-array labels field is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"labels\":\"a\"}\n", "\"labels\" must be an array of strings"),
      ("t", "a non-string labels element is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"labels\":[5]}\n", "every \"labels\" element must be a string"),
      ("u", "a non-array blockedBy field is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"blockedBy\":\"a\"}\n",
        "\"blockedBy\" must be an array of strings"),
      ("v", "a non-string blockedBy element is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"blockedBy\":[5]}\n",
        "every \"blockedBy\" element must be a string"),
      ("w", "a non-array related field is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"related\":\"a\"}\n", "\"related\" must be an array of strings"),
      ("x", "a non-string related element is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"related\":[5]}\n", "every \"related\" element must be a string"),
      ("y", "a non-ISO deferUntil is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"deferUntil\":\"tomorrow\"}\n",
        "is not a canonical ISO-8601 UTC instant"),
      ("z", "an ill-typed deferUntil is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"deferUntil\":5}\n", "\"deferUntil\" must be a string"),
      ("aa", "a closeResolution contradicting its status is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"status\":\"open\",\"closeResolution\":\"done\"}\n",
        "inconsistent with status"),
      ("ab", "a non-object meta field is malformed-line",
        "{\"id\":\"X\",\"title\":\"t\",\"meta\":[1]}\n", "\"meta\" must be an object") ]
  for (tag, name, content, needle) in cases do
    let (row, dir) ← malformedRow tag name content needle
    o := o ++ [row,
      check s!"{name} — and leaves no freshly-created .tl/"
        (!(← (System.FilePath.mk dir).pathExists)) s!"{dir} exists after a refused import"]
  -- Provenance timestamps are advisory, so a bad one degrades to the
  -- deterministic fallback rather than refusing the record — but which input
  -- classes degrade *silently* is a contract, not an accident. Absent and null
  -- are silent on purpose (most records carry no provenance, and disclosing
  -- that would bury the disclosures that matter); every other present value
  -- discloses, because dropping a value the record actually carried without
  -- saying so is the one case that would be a silent loss.
  let discloses (needle : String) : Json → Bool := fun j =>
    (jArr j "disclosures").any fun d =>
      ((d.getStr?.toOption.getD "").splitOn needle).length > 1
  let provDir (tag content : String) : IO (String × String) := do
    let root ← IO.FS.createTempDir
    IO.FS.writeFile (root / s!"{tag}.jsonl") content
    pure ((root / s!"{tag}.jsonl").toString, (root / ".tl").toString)
  for (tag, field, klass, value, shouldDisclose) in
      [ ("pa", "createdAt", "absent", "", false),
        ("pb", "createdAt", "null", ",\"createdAt\":null", false),
        ("pc", "createdAt", "a number", ",\"createdAt\":5", true),
        ("pd", "createdAt", "an unparseable string", ",\"createdAt\":\"not-a-date\"", true),
        ("pe", "closedAt", "an array", ",\"status\":\"done\",\"closedAt\":[1]", true),
        ("pf", "claimedAt", "a bool", ",\"status\":\"in_progress\",\"claimedAt\":true", true),
        ("ph", "createdAt", "an object", ",\"createdAt\":{\"at\":1}", true),
        -- The class that actually carries data into the log, and the only one
        -- the fallback cannot impersonate: a deterministic fallback is
        -- byte-stable too, so the determinism row cannot tell a run that
        -- honoured its source instants from one that ignored them all.
        ("pg", "createdAt", "a valid instant", ",\"createdAt\":\"2020-01-02T03:04:05Z\"", false) ] do
    let line := "{\"id\":\"P\",\"title\":\"t\"" ++ value ++ "}\n"
    let (fp, dir) ← provDir tag line
    o := o ++ [← expectData
      s!"import: {field} as {klass} {if shouldDisclose then "is disclosed" else "stays silent"}"
      ["import", fp, "--dir", dir]
      (fun j => jNat j "issues" == some 1 &&
        discloses field j == shouldDisclose)]
    -- …and for the one class that yields a value, that the value is the
    -- source's and not the fallback.
    if klass == "a valid instant" then
      o := o ++ [← expectData "import: a valid createdAt materializes the source instant, not the fallback"
        ["list", "--flat", "--json", "--dir", dir]
        (fun j => (jArr j "items").any fun it =>
          (it.getObjVal? "createdAt").toOption.bind (·.getStr?.toOption)
            == some "2020-01-02T03:04:05.000Z")]
  -- What `buildSeed` does to a *canonical* instant, which is the one class the
  -- rows above cannot reach: `optInstantField` accepts it silently and
  -- correctly, and any loss happens afterwards — at the causality clamp that
  -- keeps create → claim → close in order, and at the projections a record's
  -- status does or does not admit. Three outcomes per field: a read surfaces
  -- the instant unchanged, the clamp moved it first, or no read surfaces it at
  -- all. Every row asserts the instant a read actually returns, which is what
  -- keeps the silent outcome honest: a deterministic fallback is byte-stable,
  -- so an absence of disclosures cannot by itself tell a preserved instant from
  -- an ignored one.
  let soleIssueId (dir : String) : IO (Option String) := do
    match ← run' ["list", "--flat", "--all", "--dir", dir] with
    | .ok out => pure ((jArr out.data "items").head?.bind (fun it => jStr it "id"))
    | .error _ => pure none
  for (tag, name, record, needles, field, expected) in
      [ ("ta", "a consistent closedAt survives the clamp",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"done\",\"createdAt\":\"2020-01-01T00:00:00Z\",\"closedAt\":\"2020-03-01T00:00:00Z\"}",
          ([] : List String), "closedAt", some "2020-03-01T00:00:00.000Z"),
        -- Before the fallback epoch on purpose: the fallback assigned to this
        -- record's *absent* claimedAt sits at 2000-01-01, later than both
        -- supplied instants. It must not push them apart — no claim op carries
        -- it, so there is nothing in the log for the close to have to follow.
        ("tg", "a consistent pair before the fallback epoch survives the clamp",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"done\",\"createdAt\":\"1995-01-01T00:00:00Z\",\"closedAt\":\"1996-01-01T00:00:00Z\"}",
          [], "closedAt", some "1996-01-01T00:00:00.000Z"),
        -- The same shape *with* a claim op in between: the claim's fallback is
        -- a real stamp in the log now, so the close does follow it, and the
        -- move is disclosed rather than silent.
        ("th", "a claim op's own fallback still orders the close, and says so",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"done\",\"assignee\":\"a\",\"createdAt\":\"1995-01-01T00:00:00Z\",\"closedAt\":\"1996-01-01T00:00:00Z\"}",
          ["closedAt '1996-01-01T00:00:00Z' precedes"], "closedAt", some "2000-01-01T00:00:00.000Z"),
        ("tb", "a consistent claimedAt survives the clamp",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"in_progress\",\"assignee\":\"a\",\"createdAt\":\"2020-01-01T00:00:00Z\",\"claimedAt\":\"2020-02-01T00:00:00Z\"}",
          [], "claimedAt", some "2020-02-01T00:00:00.000Z"),
        ("tc", "a closedAt before createdAt is clamped, and the clamp is disclosed",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"done\",\"createdAt\":\"2020-01-02T03:04:05Z\",\"closedAt\":\"2019-01-02T03:04:05Z\"}",
          ["closedAt '2019-01-02T03:04:05Z' precedes",
           "recorded as '2020-01-02T03:04:05Z'",
           "supply createdAt ≤ claimedAt ≤ closedAt to keep the source instant"],
          "closedAt", some "2020-01-02T03:04:05.000Z"),
        ("td", "a claimedAt before createdAt is clamped, and the clamp is disclosed",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"in_progress\",\"assignee\":\"a\",\"createdAt\":\"2020-01-02T03:04:05Z\",\"claimedAt\":\"2019-06-01T00:00:00Z\"}",
          ["claimedAt '2019-06-01T00:00:00Z' precedes", "recorded as '2020-01-02T03:04:05Z'"],
          "claimedAt", some "2020-01-02T03:04:05.000Z"),
        ("te", "a closedAt no read surfaces is disclosed, not recorded",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"open\",\"closedAt\":\"2021-01-01T00:00:00Z\"}",
          ["closedAt '2021-01-01T00:00:00Z' is not recorded", "the close op's stamp",
           "set status to done or cancelled to keep it"],
          "closedAt", none),
        -- The remedy has to be judged against the lifecycle it produces, not
        -- the one the record has now. Closing this record earns it a claim op
        -- an open record never gets, and that claim's fallback then orders the
        -- close — so "set status to done" alone would move the instant it
        -- promises to keep, and the disclosure has to say so.
        ("tl", "a closedAt whose remedy would itself move it says both",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"open\",\"assignee\":\"a\",\"createdAt\":\"1995-01-01T00:00:00Z\",\"closedAt\":\"1996-01-01T00:00:00Z\"}",
          ["closedAt '1996-01-01T00:00:00Z' is not recorded",
           "would also move it to '2000-01-01T00:00:00Z'",
           "set status to done or cancelled and supply createdAt ≤ claimedAt ≤ closedAt"],
          "closedAt", none),
        -- The mirror topology, where closing *removes* a claim op rather than
        -- adding one, so the plain remedy is sound and must not be cluttered
        -- with a clamp warning that would not apply.
        ("tm", "a closedAt whose remedy is safe keeps the plain wording",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"in_progress\",\"createdAt\":\"1995-01-01T00:00:00Z\",\"closedAt\":\"1996-01-01T00:00:00Z\"}",
          ["closedAt '1996-01-01T00:00:00Z' is not recorded",
           "set status to done or cancelled to keep it"],
          "closedAt", none),
        -- And the remedy, followed: the instant it promised to keep is kept.
        ("tn", "following the named remedy restores the source instant",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"done\",\"assignee\":\"a\",\"createdAt\":\"1995-01-01T00:00:00Z\",\"claimedAt\":\"1995-06-01T00:00:00Z\",\"closedAt\":\"1996-01-01T00:00:00Z\"}",
          ["claimedAt '1995-06-01T00:00:00Z' is not recorded"],
          "closedAt", some "1996-01-01T00:00:00.000Z"),
        ("tf", "a claimedAt no read surfaces is disclosed, not recorded",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"open\",\"claimedAt\":\"2021-01-01T00:00:00Z\"}",
          ["claimedAt '2021-01-01T00:00:00Z' is not recorded",
           "a claim no later close supersedes", "set status to in_progress to keep it"],
          "claimedAt", none),
        -- The cell an op-emitted test calls a survivor: the claim op is written
        -- and carries the assignee, but the seed's own close outranks it, so
        -- ADR-0008's claimedAt projects nothing. Silence here would be a value
        -- the record supplied that no reader can ever see.
        ("ti", "a claimedAt a later close supersedes is disclosed, not recorded",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"done\",\"assignee\":\"a\",\"createdAt\":\"2020-01-01T00:00:00Z\",\"claimedAt\":\"2020-02-01T00:00:00Z\",\"closedAt\":\"2020-03-01T00:00:00Z\"}",
          ["claimedAt '2020-02-01T00:00:00Z' is not recorded",
           "set status to in_progress to keep it"],
          "claimedAt", none),
        -- Both at once, which the two outcomes being independent makes
        -- reachable: the clamp moves the claim to createdAt *and* the close
        -- then hides it. Reporting only the second would hand the reader a
        -- remedy that does not restore the instant — switching to in_progress
        -- makes the field projectable and the clamp still moves it.
        ("tk", "an instant both clamped and unprojected reports both facts",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"done\",\"assignee\":\"a\",\"createdAt\":\"2020-01-02T00:00:00Z\",\"claimedAt\":\"2019-06-01T00:00:00Z\",\"closedAt\":\"2021-01-01T00:00:00Z\"}",
          ["claimedAt '2019-06-01T00:00:00Z' is not recorded",
           "would also move it to '2020-01-02T00:00:00Z'",
           "set status to in_progress and supply createdAt ≤ claimedAt ≤ closedAt"],
          "claimedAt", none),
        -- …and the same record's assignee and closedAt are untouched by that
        -- disclosure: it reports one unreadable field, it does not drop an op.
        ("tj", "the superseded claim still carries its assignee",
          "{\"id\":\"S\",\"title\":\"t\",\"status\":\"done\",\"assignee\":\"a\",\"createdAt\":\"2020-01-01T00:00:00Z\",\"claimedAt\":\"2020-02-01T00:00:00Z\",\"closedAt\":\"2020-03-01T00:00:00Z\"}",
          ["claimedAt '2020-02-01T00:00:00Z' is not recorded"], "assignee", some "a") ] do
    let (fp, dir) ← provDir tag (record ++ "\n")
    o := o ++ [← expectData s!"import: {name}"
      ["import", fp, "--dir", dir]
      (fun j =>
        let disclosures := (jArr j "disclosures").map (fun d => d.getStr?.toOption.getD "")
        jNat j "issues" == some 1 &&
          (if needles.isEmpty then disclosures.isEmpty
           else disclosures.any fun d => needles.all fun n => (d.splitOn n).length > 1))]
    let recorded ← match ← soleIssueId dir with
      | none => pure (check s!"import: {name} — the record materialized" false
          "the imported repository holds no issue to read the instant back from")
      | some id =>
        expectData s!"import: {name} — the recorded {field}"
          ["show", id, "--dir", dir] (fun j => jStr j field == expected)
    o := o ++ [recorded]
  return o

/-- `tl import` granular resource bounds (ADR-0005 §two distinct safety gates,
    Tl/Import/Bulk.lean `checkBounds`/`checkSeedSize`): each per-field byte/count
    bound, the parent-chain depth pass, the collect-all fail-closed contract with
    its machine `context`, the `--allow-large` verbatim arm (differential: the
    over-bound value survives storage uncapped), the `--max`-raises-bytes /
    granular-stays-armed split, the derived-seed and pre-parse per-line
    backstops, the cycle-is-a-disclosure rule, and the no-`.tl/`-on-refusal
    ordering. Records are built through the JSON API and `compress`d, so no
    hand-escaping. -/
def cliImportBoundsTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  -- write JSONL records to a fresh temp file; return (inputPath, dirArg)
  let writeJsonl (recs : List Json) : IO (String × String) := do
    let root ← IO.FS.createTempDir
    IO.FS.writeFile (root / "in.jsonl") (String.join (recs.map (fun r => r.compress ++ "\n")))
    return ((root / "in.jsonl").toString, (root / ".tl").toString)
  let rep (n : Nat) : String := String.ofList (List.replicate n 'x')
  let idOf (src : String) : String := "tl-" ++ Tl.Import.importIssueId Tl.Import.SourceTag.defaultTag src
  let ctxNat (e : Tl.Error) (k : String) : Option Nat :=
    (e.context.lookup k).bind (fun v => v.getNat?.toOption)
  let ctxHas (e : Tl.Error) (k : String) : Bool := (e.context.lookup k).isSome
  let vioHasField (e : Tl.Error) (field : String) : Bool :=
    ((e.context.lookup "boundsViolations").bind (·.getArr?.toOption)).any (fun a =>
      a.toList.any (fun v => (v.getObjVal? "field").toOption.bind (·.getStr?.toOption) == some field))
  -- a violation matching BOTH field and limit — tells two same-field branches
  -- apart (e.g. the two --source bounds share field "sourceTag" but differ in limit)
  let vioHasFieldLimit (e : Tl.Error) (field : String) (limit : Nat) : Bool :=
    ((e.context.lookup "boundsViolations").bind (·.getArr?.toOption)).any (fun a =>
      a.toList.any (fun v =>
        (v.getObjVal? "field").toOption.bind (·.getStr?.toOption) == some field
        && (v.getObjVal? "limit").toOption.bind (·.getNat?.toOption) == some limit))
  let discSays (needle : String) : Json → Bool := fun j =>
    (jArr j "disclosures").any (fun d => ((d.getStr?.toOption.getD "").splitOn needle).length > 1)
  -- 1. exactly at the byte bound passes; one over fails, naming the bound + record
  let (fp, dir) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str (rep 1024))]]
  o := o ++ [← expectData "import: a title exactly at the 1024-byte bound passes"
    ["import", fp, "--dir", dir] (fun j => jNat j "issues" == some 1)]
  let (fp2, dir2) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str (rep 1025))]]
  o := o ++ [← expectErr "import: a 1025-byte title fails force-required, naming the bound + record, with a machine context list"
    ["import", fp2, "--dir", dir2] .forceRequired
    (fun e => (e.message.splitOn "title").length > 1 && (e.message.splitOn "record A").length > 1
      && ctxNat e "violationCount" == some 1 && ctxHas e "boundsViolations")]
  let slugRecord (size : Nat) := Json.mkObj
    [("id", Json.str "slug-source"), ("title", Json.str "t"), ("slug", Json.str (rep size))]
  let (slugAt, slugAtDir) ← writeJsonl [slugRecord 1024]
  let (slugOver, slugOverDir) ← writeJsonl [slugRecord 1025]
  o := o ++ [
    ← expectData "import accepts a slug at the 1024-byte bound"
      ["import", slugAt, "--dir", slugAtDir] (fun j => jNat j "issues" == some 1),
    ← expectErr "import discloses an over-bound slug"
      ["import", slugOver, "--dir", slugOverDir] .forceRequired
      (fun e => vioHasFieldLimit e "slug" 1024),
    ← expectData "import --allow-large preserves an over-bound slug"
      ["import", slugOver, "--dir", slugOverDir, "--allow-large"]
      (fun j => jNat j "issues" == some 1 && discSays "imported verbatim" j),
    ← expectData "an over-bound imported slug remains resolvable with its original bytes"
      ["show", rep 1025, "--dir", slugOverDir]
      (fun j => jStr j "id" == some (idOf "slug-source"))]
  -- 2. no .tl/ is left behind by a bounds refusal (checks run before init)
  o := o ++ [check "import: a bounds refusal leaves no freshly-created .tl/"
    (!(← (System.FilePath.mk dir2).pathExists)) s!"{dir2} exists after a refused import"]
  -- 3. --allow-large imports verbatim with a disclosure; the over-bound value
  --    survives storage uncapped (the label COUNT, which rendering never caps)
  let labelRec := Json.mkObj [("id", Json.str "B"), ("title", Json.str "ok"),
    ("labels", Json.arr ((List.range 70).map (fun i => Json.str s!"L{i}")).toArray)]
  let (fp3, dir3) ← writeJsonl [labelRec]
  o := o ++ [← expectData "import --allow-large: 70 labels (over the 64 count bound) import verbatim with a disclosure"
    ["import", fp3, "--dir", dir3, "--allow-large"]
    (fun j => jNat j "issues" == some 1 && discSays "imported verbatim" j)]
  o := o ++ [← expectData "import --allow-large: the over-bound label set survives storage uncapped (differential show)"
    ["show", idOf "B", "--dir", dir3] (fun j => (jArr j "labels").length == 70)]
  -- 4. collect-all: every violation reported in one pass (title + description + label count)
  let (fp4, dir4) ← writeJsonl [
    Json.mkObj [("id", Json.str "A"), ("title", Json.str (rep 1025))],
    Json.mkObj [("id", Json.str "B"), ("title", Json.str "ok"),
      ("description", Json.str (rep 70000)),
      ("labels", Json.arr ((List.range 70).map (fun i => Json.str s!"L{i}")).toArray)]]
  o := o ++ [← expectErr "import: collect-all reports every violation in one pass (3: title, description, label count)"
    ["import", fp4, "--dir", dir4] .forceRequired (fun e => ctxNat e "violationCount" == some 3)]
  -- 5. --max raises the byte bounds but the granular field net stays armed
  let (fp5, dir5) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str (rep 1025))]]
  o := o ++ [← expectErr "import --max raises the byte bounds but keeps the granular field net armed"
    ["import", fp5, "--dir", dir5, "--max", "100000000"] .forceRequired
    (fun e => (e.message.splitOn "title").length > 1)]
  -- 6. meta value byte bound, meta count (incl. derived keys), edge count (pre-skip)
  let (fp6, dir6) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("meta", Json.mkObj [("k", Json.str (rep 5000))])]]
  o := o ++ [← expectErr "import: a meta value over 4096 bytes fails naming the meta value"
    ["import", fp6, "--dir", dir6] .forceRequired (fun e => (e.message.splitOn "meta value").length > 1)]
  let (fp7, dir7) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("meta", Json.mkObj ((List.range 63).map (fun i => (s!"k{i}", Json.str "v"))))]]
  o := o ++ [← expectErr "import: over 64 meta entries (incl. the 2 derived keys) fails naming the meta count"
    ["import", fp7, "--dir", dir7] .forceRequired (fun e => (e.message.splitOn "meta entries").length > 1)]
  let (fp8, dir8) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("blockedBy", Json.arr ((List.range 130).map (fun i => Json.str s!"x{i}")).toArray)]]
  o := o ++ [← expectErr "import: over 128 raw (pre-skip) edges fails naming the edge count"
    ["import", fp8, "--dir", dir8] .forceRequired (fun e => (e.message.splitOn "edges").length > 1)]
  -- 7. parent-chain depth: a chain deeper than 64 fails; a cycle is a disclosure only
  let depthRecs := (List.range 67).map (fun i =>
    if i == 0 then Json.mkObj [("id", Json.str "n0"), ("title", Json.str "t0")]
    else Json.mkObj [("id", Json.str s!"n{i}"), ("title", Json.str s!"t{i}"), ("parent", Json.str s!"n{i-1}")])
  let (fp9, dir9) ← writeJsonl depthRecs
  o := o ++ [← expectErr "import: a parent chain deeper than 64 fails, naming parent depth in the context"
    ["import", fp9, "--dir", dir9] .forceRequired
    (fun e => (e.message.splitOn "parent chain").length > 1
      && ((e.context.lookup "boundsViolations").bind (·.getArr?.toOption)).any (fun a =>
           a.toList.any (fun v => (v.getObjVal? "field").toOption.bind (·.getStr?.toOption) == some "parentDepth")))]
  let (fp10, dir10) ← writeJsonl [
    Json.mkObj [("id", Json.str "a"), ("title", Json.str "A"), ("parent", Json.str "b")],
    Json.mkObj [("id", Json.str "b"), ("title", Json.str "B"), ("parent", Json.str "a")],
    Json.mkObj [("id", Json.str "c"), ("title", Json.str "C"), ("parent", Json.str "a")]]
  o := o ++ [← expectData "import: a parent cycle is disclosed and proceeds (never a bounds violation)"
    ["import", fp10, "--dir", dir10] (fun j => jNat j "issues" == some 3 && discSays "cycle" j)]
  o := o ++ [← expectData "import: dep cycles sees the same parent cycle the import disclosed"
    ["dep", "cycles", "--dir", dir10] (fun j => jNat j "count" == some 1)]
  -- 8. derived-seed backstop: seed over 4x --max fails; --allow-large discloses;
  --    raising --max lifts the seed bound too
  let seedRecs := (List.range 6).map (fun i =>
    Json.mkObj [("id", Json.str s!"r{i}"), ("title", Json.str s!"title number {i}")])
  let (fp11, dir11) ← writeJsonl seedRecs
  o := o ++ [← expectErr "import: the derived seed exceeding 4x --max fails (amplification backstop)"
    ["import", fp11, "--dir", dir11, "--max", "400"] .forceRequired
    (fun e => (e.message.splitOn "seed op-log").length > 1 && ctxHas e "seedBytes")]
  let (fp12, dir12) ← writeJsonl seedRecs
  o := o ++ [← expectData "import --allow-large: the over-seed import proceeds with a disclosure"
    ["import", fp12, "--dir", dir12, "--max", "400", "--allow-large"]
    (fun j => jNat j "issues" == some 6 && discSays "seed op-log" j)]
  let (fp13, dir13) ← writeJsonl seedRecs
  o := o ++ [← expectData "import: raising --max lifts the seed bound too (both byte bounds move together)"
    ["import", fp13, "--dir", dir13, "--max", "100000"] (fun j => jNat j "issues" == some 6)]
  -- 9. pre-parse per-line backstop (armed unless --allow-large)
  let (fp14, dir14) ← writeJsonl [Json.mkObj [("id", Json.str "A"),
    ("title", Json.str (rep (Tl.Import.Bounds.rawLineBytes + 100)))]]
  o := o ++ [← expectErr "import: a raw line over the pre-parse per-line bound fails before parsing"
    ["import", fp14, "--dir", dir14] .forceRequired (fun e => (e.message.splitOn "per-line bound").length > 1)]
  o := o ++ [← expectData "import --allow-large: the over-long line imports (per-line bound disarmed)"
    ["import", fp14, "--dir", dir14, "--allow-large"] (fun j => jNat j "issues" == some 1)]
  -- 10. each remaining per-field byte branch fires in isolation, naming its field
  --     (tier-2: every branch of recordViolations, incl. the Option-bind arms)
  let (fp15, dir15) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("meta", Json.mkObj [(rep 1025, Json.str "v")])]]
  o := o ++ [← expectErr "import: a meta key over 1024 bytes fails naming metaKey"
    ["import", fp15, "--dir", dir15] .forceRequired (fun e => vioHasField e "metaKey")]
  let (fp16, dir16) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("labels", Json.arr #[Json.str (rep 1025)])]]
  o := o ++ [← expectErr "import: a single label over 1024 bytes fails naming label (count within bound)"
    ["import", fp16, "--dir", dir16] .forceRequired (fun e => vioHasField e "label")]
  let (fp17, dir17) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("assignee", Json.str (rep 1025))]]
  o := o ++ [← expectErr "import: an assignee over 1024 bytes fails (single-line Option-bind arm)"
    ["import", fp17, "--dir", dir17] .forceRequired (fun e => vioHasField e "assignee")]
  let (fp18, dir18) ← writeJsonl [Json.mkObj [("id", Json.str (rep 1025)), ("title", Json.str "t")]]
  o := o ++ [← expectErr "import: a source id over 1024 bytes fails naming sourceId"
    ["import", fp18, "--dir", dir18] .forceRequired (fun e => vioHasField e "sourceId")]
  let (fp19, dir19) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("notes", Json.str (rep 65537))]]
  o := o ++ [← expectErr "import: notes over 65536 bytes fails (multi-line Option-bind arm)"
    ["import", fp19, "--dir", dir19] .forceRequired (fun e => vioHasField e "notes")]
  -- 11. the operator-supplied --source tag is bounded on BOTH derived forms: the
  --     ext:<tag> key (1024, fires alone at 1025 bytes) and the import:source
  --     value (4096, its own branch — fires at 4097, distinguished by limit)
  let (fp20, dir20) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t")]]
  o := o ++ [← expectErr "import: a --source tag over 1024 bytes fails on the derived ext:<source> key bound (limit 1024)"
    ["import", fp20, "--dir", dir20, "--source", rep 1025] .forceRequired
    (fun e => vioHasFieldLimit e "sourceTag" 1024 && e.message.contains "--source tag")]
  let (fp20b, dir20b) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t")]]
  o := o ++ [← expectErr "import: a --source tag over 4096 bytes also fails the import:source VALUE bound (limit 4096), a distinct branch"
    ["import", fp20b, "--dir", dir20b, "--source", rep 4097] .forceRequired
    (fun e => vioHasFieldLimit e "sourceTag" 4096)]
  o := o ++ [← expectData "import --allow-large: the over-4096 --source tag imports verbatim with the import:source value disclosure"
    ["import", fp20b, "--dir", dir20b, "--source", rep 4097, "--allow-large"]
    (fun j => jNat j "issues" == some 1 && discSays "import:source" j && discSays "import --source tag" j)]
  -- 12. the DoS cap tails: >100 violations keeps violationCount honest while the
  --     machine list is capped at 100; >200 under --allow-large emits the aggregate
  --     tail; a >5-record cycle basin emits the "and N more" disclosure
  let (fp21, dir21) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("labels", Json.arr ((List.range 150).map (fun _ => Json.str (rep 1025))).toArray)]]
  o := o ++ [← expectErr "import: >100 violations — violationCount is the honest total while the context list caps at 100"
    ["import", fp21, "--dir", dir21] .forceRequired
    (fun e => (ctxNat e "violationCount").any (· > 100)
      && ((e.context.lookup "boundsViolations").bind (·.getArr?.toOption)).any (fun a => a.size == 100))]
  let (fp22, dir22) ← writeJsonl [Json.mkObj [("id", Json.str "A"), ("title", Json.str "t"),
    ("labels", Json.arr ((List.range 250).map (fun _ => Json.str (rep 1025))).toArray)]]
  o := o ++ [← expectData "import --allow-large: >200 violations disclose 200 individually + an aggregate tail"
    ["import", fp22, "--dir", dir22, "--allow-large"]
    (fun j => jNat j "issues" == some 1 && discSays "more field(s) over a bound" j)]
  let ring := (List.range 6).map (fun i =>
    Json.mkObj [("id", Json.str s!"m{i}"), ("title", Json.str s!"t{i}"), ("parent", Json.str s!"m{(i+1) % 6}")])
  let (fp23, dir23) ← writeJsonl ring
  o := o ++ [← expectData "import: a >5-record parent cycle basin (pure ring, no root) discloses with an 'and N more' tail"
    ["import", fp23, "--dir", dir23] (fun j => jNat j "issues" == some 6 && discSays "and 1 more" j)]
  return o

/-- `tl defer` / `tl undefer` (ADR-0010): the `--for`/`--until` value grammar,
    the ready exclusion + auto-resume on a past instant, idempotent re-defer and
    undefer, and the teaching usage errors on bad input. The offset-timestamp row
    pins the UTC normalization; bare-date offset interpretation is exercised at
    the pure-parser tier (`Tests.TimeTests`, deterministic), so these rows stay
    independent of the test host's timezone by using far past/future dates. -/
def cliDeferTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let id ← mkIssue dir "deferrable task"
  let tid := "tl-" ++ id
  -- --for: deferred, deferUntil set, dropped from ready
  o := o ++ [← expectData "defer --for marks the issue deferred"
    ["defer", tid, "--for", "36h", "--dir", dir, "--actor", "t"]
    (fun j => jBool j "deferred" == some true && (jStr j "deferUntil").isSome
              && jBool j "ready" == some false)]
  o := o ++ [← expectData "a deferred issue drops out of ready" ["ready", "--dir", dir]
    (fun j => (jArr j "items").all (fun r => jStr r "id" != some tid))]
  -- undefer: cleared, back in ready
  o := o ++ [← expectData "undefer clears the deferral"
    ["undefer", tid, "--dir", dir, "--actor", "t"]
    (fun j => jBool j "deferred" == some false && (jStr j "deferUntil").isNone
              && jBool j "ready" == some true)]
  o := o ++ [← expectData "undefer returns the issue to ready" ["ready", "--dir", dir]
    (fun j => (jArr j "items").any (fun r => jStr r "id" == some tid))]
  -- --until a far-future date: deferred (timezone-independent)
  o := o ++ [← expectData "defer --until a future date defers"
    ["defer", tid, "--until", "2099-01-01", "--dir", dir, "--actor", "t"]
    (fun j => jBool j "deferred" == some true && jBool j "ready" == some false)]
  -- --until a far-past date: the instant is already gone, so it is NOT deferred
  -- (auto-resume — the conjunct holds vacuously once now ≥ deferUntil)
  o := o ++ [← expectData "defer --until a past date is not deferred (already elapsed)"
    ["defer", tid, "--until", "2000-01-01", "--dir", dir, "--actor", "t"]
    (fun j => jBool j "deferred" == some false && jBool j "ready" == some true)]
  -- --until a timestamp with an explicit offset, normalized to UTC
  o := o ++ [← expectData "defer --until an offset timestamp normalizes to UTC"
    ["defer", tid, "--until", "2099-01-01T00:00:00+02:00", "--dir", dir, "--actor", "t"]
    (fun j => jStr j "deferUntil" == some "2098-12-31T22:00:00Z" && jBool j "deferred" == some true)]
  -- re-defer to the identical instant is an idempotent no-op
  o := o ++ [(match ← run' ["defer", tid, "--until", "2099-01-01T00:00:00+02:00",
                            "--dir", dir, "--actor", "t"] with
    | .ok out => check "re-defer to the same instant is an idempotent no-op"
        ((out.human.splitOn "already deferred").length > 1) out.human
    | .error e => { name := "re-defer to the same instant is an idempotent no-op",
                    passed := false, msg := e.message })]
  -- undefer twice: the second is an idempotent no-op with an honest message
  let _ ← run' ["undefer", tid, "--dir", dir, "--actor", "t"]
  o := o ++ [(match ← run' ["undefer", tid, "--dir", dir, "--actor", "t"] with
    | .ok out => check "undefer on a non-deferred issue is a no-op"
        ((out.human.splitOn "is not deferred").length > 1) out.human
    | .error e => { name := "undefer on a non-deferred issue is a no-op",
                    passed := false, msg := e.message })]
  -- usage / not-found errors, each a teaching message behind a stable code
  o := o ++
    [← expectErr "defer with neither flag is usage"
       ["defer", tid, "--dir", dir, "--actor", "t"] .usage,
     ← expectErr "defer with both flags is usage"
       ["defer", tid, "--until", "2099-01-01", "--for", "1h", "--dir", dir, "--actor", "t"] .usage,
     ← expectErr "defer --until junk is usage"
       ["defer", tid, "--until", "soon", "--dir", dir, "--actor", "t"] .usage,
     ← expectErr "defer --until an invalid date is usage"
       ["defer", tid, "--until", "2026-13-40", "--dir", dir, "--actor", "t"] .usage,
     ← expectErr "defer --until a bare datetime (no offset) is usage"
       ["defer", tid, "--until", "2099-01-01T09:00:00", "--dir", dir, "--actor", "t"] .usage,
     ← expectErr "defer --for zero is usage"
       ["defer", tid, "--for", "0h", "--dir", dir, "--actor", "t"] .usage,
     ← expectErr "defer --for a bare number is usage"
       ["defer", tid, "--for", "10", "--dir", dir, "--actor", "t"] .usage,
     -- a --for so large the instant exceeds the canonical wire range is rejected
     -- (rendering a 5-digit year would make the next read refuse our own segment)
     ← expectErr "defer --for beyond the representable range (year 9999) is usage"
       ["defer", tid, "--for", "3000000d", "--dir", dir, "--actor", "t"] .usage,
     ← expectErr "defer an unknown id is not-found"
       ["defer", "tl-zzzzzzzzzzzzzzzz", "--for", "1h", "--dir", dir, "--actor", "t"] .notFound]
  -- the rejected over-range defer left the own segment readable (no corrupt write)
  o := o ++ [← expectData "a rejected over-range defer does not corrupt the own segment"
    ["show", tid, "--dir", dir] (fun j => (jStr j "id").isSome)]
  return o

/-- ADR-0020 shape pins for the later-built verbs (`defer`/`undefer`,
    `reopen`, `dep relate`/`unrelate`/`path`/`critical`, `unblocks`, the
    `meta` family, `import`): exact top-level key sets plus the pinned enum
    values and orderings — the freeze the ADR's per-command sections state.
    Value-level behavior is covered by the per-verb groups; these rows guard
    the *shape*. -/
def cliShapePinTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let dir ← freshDir
  let hub ← mkIssue dir "Design the AST"
  let leaf ← mkIssue dir "Write the parser" ["--blocked-by", "tl-" ++ hub]
  let mid ← mkIssue dir "Name the fields" ["--blocked-by", "tl-" ++ hub]
  let sub ← mkIssue dir "Parse digits" ["--blocked-by", "tl-" ++ leaf]
  let solo ← mkIssue dir "Wire the CLI"
  -- the issueObj echo for a titled, undescribed, unclaimed native create:
  -- every always-present field plus title and timestamps, nothing else
  let echoKeys : List String :=
    ["blocked", "createdAt", "deferred", "dependencies", "effectiveStatus",
     "id", "isEpic", "labels", "meta", "notes", "priority", "provenance",
     "ready", "status", "title", "updatedAt"]
  -- unblocks: {count, freed, id}; each freed row {effectiveStatus, id, status, title}
  o := o ++ [← expectData "unblocks pins {count, freed, id}"
      ["unblocks", "tl-" ++ hub, "--dir", dir]
    (fun j => jKeys j == ["count", "freed", "id"]
      && jNat j "count" == some 2
      && (jArr j "freed").all (fun r =>
           jKeys r == ["effectiveStatus", "id", "status", "title"]
           && jStr r "status" == some "open" && jStr r "effectiveStatus" == some "open")
      && (let ids := (jArr j "freed").filterMap (fun r => jStr r "id")
          ids.length == 2 && ids.contains ("tl-" ++ leaf) && ids.contains ("tl-" ++ mid))),
   ← expectData "unblocks keeps the shape when freed is empty"
      ["unblocks", "tl-" ++ solo, "--dir", dir]
    (fun j => jKeys j == ["count", "freed", "id"] && jNat j "count" == some 0)]
  -- dep path: {found, from, path, to}, all four present in both answers
  o := o ++ [← expectData "dep path pins {found, from, path, to}"
      ["dep", "path", "tl-" ++ hub, "tl-" ++ sub, "--dir", dir]
    (fun j => jKeys j == ["found", "from", "path", "to"]
      && jBool j "found" == some true
      && (jArr j "path").map (·.getStr?.toOption)
           == [some ("tl-" ++ hub), some ("tl-" ++ leaf), some ("tl-" ++ sub)]),
   ← expectData "dep path keeps all four fields when no path exists"
      ["dep", "path", "tl-" ++ sub, "tl-" ++ hub, "--dir", dir]
    (fun j => jKeys j == ["found", "from", "path", "to"]
      && jBool j "found" == some false && (jArr j "path").isEmpty)]
  -- dep critical: {count, items}; rows {id, status, title, weight},
  -- weight-descending, status = the (necessarily open) effective status
  o := o ++ [← expectData "dep critical pins {count, items} and the row shape"
      ["dep", "critical", "--dir", dir]
    (fun j => jKeys j == ["count", "items"]
      && jNat j "count" == some 2
      && (jArr j "items").all (fun r =>
           jKeys r == ["id", "status", "title", "weight"]
           && jStr r "status" == some "open")
      && ((jArr j "items").map (fun r => jStr r "id"))
           == [some ("tl-" ++ hub), some ("tl-" ++ leaf)]
      && ((jArr j "items").map (fun r => jNat r "weight")) == [some 3, some 1])]
  -- dep relate / unrelate: {from, status, to, type}; relate is always
  -- "added" (add-wins, no noop), unrelate is removed-then-noop
  o := o ++ [← expectData "dep relate pins the related ack"
      ["dep", "relate", "tl-" ++ leaf, "tl-" ++ solo, "--dir", dir, "--actor", "t"]
    (fun j => jKeys j == ["from", "status", "to", "type"]
      && jStr j "type" == some "related" && jStr j "status" == some "added"
      && jStr j "from" == some ("tl-" ++ leaf) && jStr j "to" == some ("tl-" ++ solo)),
   ← expectData "re-relating (swapped args) still answers added, echoing argument order"
      ["dep", "relate", "tl-" ++ solo, "tl-" ++ leaf, "--dir", dir, "--actor", "t"]
    (fun j => jStr j "status" == some "added"
      && jStr j "from" == some ("tl-" ++ solo) && jStr j "to" == some ("tl-" ++ leaf)),
   ← expectData "dep unrelate answers removed"
      ["dep", "unrelate", "tl-" ++ leaf, "tl-" ++ solo, "--dir", dir, "--actor", "t"]
    (fun j => jKeys j == ["from", "status", "to", "type"]
      && jStr j "status" == some "removed"),
   ← expectData "unrelating an unrelated pair is the noop"
      ["dep", "unrelate", "tl-" ++ leaf, "tl-" ++ solo, "--dir", dir, "--actor", "t"]
    (fun j => jStr j "status" == some "noop"),
   ← expectData "self-unrelate is the noop"
      ["dep", "unrelate", "tl-" ++ solo, "tl-" ++ solo, "--dir", dir, "--actor", "t"]
    (fun j => jStr j "status" == some "noop"),
   ← expectErr "self-relate is a usage refusal"
      ["dep", "relate", "tl-" ++ solo, "tl-" ++ solo, "--dir", dir, "--actor", "t"] .usage]
  -- defer / undefer / reopen: the bare issue echo — deferUntil is the only
  -- key the deferral adds, and closing/reopening adds/removes exactly
  -- {closeResolution, closedAt, unblocked}
  o := o ++ [← expectData "defer echoes the issue plus deferUntil only"
      ["defer", "tl-" ++ solo, "--until", "2098-06-01", "--dir", dir, "--actor", "t"]
    (fun j => jKeys j
        == ["blocked", "createdAt", "deferUntil", "deferred", "dependencies",
            "effectiveStatus", "id", "isEpic", "labels", "meta", "notes",
            "priority", "provenance", "ready", "status", "title", "updatedAt"]
      && jBool j "deferred" == some true && (jStr j "deferUntil").isSome),
   ← expectData "undefer drops deferUntil and nothing else"
      ["undefer", "tl-" ++ solo, "--dir", dir, "--actor", "t"]
    (fun j => jKeys j == echoKeys && jBool j "deferred" == some false),
   ← expectData "close adds exactly close/closeResolution/closedAt/unblocked"
      ["close", "tl-" ++ solo, "--as", "done", "--dir", dir, "--actor", "t"]
    (fun j => jKeys j
        == ["blocked", "close", "closeResolution", "closedAt", "createdAt",
            "deferred", "dependencies", "effectiveStatus", "id", "isEpic",
            "labels", "meta", "notes", "priority", "provenance", "ready",
            "status", "title", "unblocked", "updatedAt"]
      && (jGet j "close").bind (fun c => jStr c "outcome") == some "won"
      && (jGet j "close").bind (fun c => jStr c "resolution") == some "done"),
   ← expectData "reopen restores the open issue fields and adds its outcome"
      ["reopen", "tl-" ++ solo, "--dir", dir, "--actor", "t"]
    (fun j => (jKeys j).erase "reopen" == echoKeys && jStr j "status" == some "open"
      && (jGet j "reopen").map jKeys == some ["outcome", "status"]),
   ← expectData "reopening an open issue is the idempotent no-op, same echo"
      ["reopen", "tl-" ++ solo, "--dir", dir, "--actor", "t"]
    (fun j => (jKeys j).erase "reopen" == echoKeys
      && (jGet j "reopen").bind (jStr · "outcome") == some "won")]
  -- meta: set/clear acks, keyed and keyless get, per-id and global list
  o := o ++ [← expectData "meta set pins {id, key, status, value}"
      ["meta", "set", "tl-" ++ solo, "owner", "carol", "--dir", dir, "--actor", "t"]
    (fun j => jKeys j == ["id", "key", "status", "value"]
      && jStr j "status" == some "set" && jStr j "value" == some "carol"),
   ← expectData "re-setting a set key still answers set (an LWW write is never a noop)"
      ["meta", "set", "tl-" ++ solo, "owner", "carol", "--dir", dir, "--actor", "t"]
    (fun j => jStr j "status" == some "set" && jStr j "value" == some "carol")]
  let _ ← run' ["meta", "set", "tl-" ++ solo, "area", "kernel", "--dir", dir, "--actor", "t"]
  o := o ++ [← expectData "keyed meta get pins {id, key, value}"
      ["meta", "get", "tl-" ++ solo, "owner", "--dir", dir]
    (fun j => jKeys j == ["id", "key", "value"] && jStr j "value" == some "carol"),
   ← expectData "keyed meta get of an absent key answers value:null"
      ["meta", "get", "tl-" ++ solo, "nope", "--dir", dir]
    (fun j => jKeys j == ["id", "key", "value"]
      && (match jGet j "value" with | some Json.null => true | _ => false)),
   ← expectData "keyless meta get pins {count, id, meta}, key-ascending rows"
      ["meta", "get", "tl-" ++ solo, "--dir", dir]
    (fun j => jKeys j == ["count", "id", "meta"] && jNat j "count" == some 2
      && (jArr j "meta").all (fun r => jKeys r == ["key", "value"])
      && (jArr j "meta").map (fun r => jStr r "key") == [some "area", some "owner"]),
   ← expectData "per-id meta list pins {count, id, keys} with string keys"
      ["meta", "list", "tl-" ++ solo, "--dir", dir]
    (fun j => jKeys j == ["count", "id", "keys"]
      && (jArr j "keys").map (·.getStr?.toOption) == [some "area", some "owner"]),
   ← expectData "global meta list pins key-ascending rows with per-key counts"
      ["meta", "list", "--dir", dir]
    (fun j => jNat j "count" == some 2
      && (jArr j "keys").map (fun r => jStr r "key") == [some "area", some "owner"]
      && (jArr j "keys").map (fun r => jNat r "count") == [some 1, some 1]),
   ← expectData "meta clear pins {id, key, status} — no value field"
      ["meta", "clear", "tl-" ++ solo, "owner", "--dir", dir, "--actor", "t"]
    (fun j => jKeys j == ["id", "key", "status"] && jStr j "status" == some "cleared"),
   ← expectData "clearing a clear key is the noop"
      ["meta", "clear", "tl-" ++ solo, "owner", "--dir", dir, "--actor", "t"]
    (fun j => jStr j "status" == some "noop"),
   ← expectData "global meta list pins {count, keys} with {count, key} rows"
      ["meta", "list", "--dir", dir]
    (fun j => jKeys j == ["count", "keys"] && jNat j "count" == some 1
      && (jArr j "keys").all (fun r => jKeys r == ["count", "key"])
      && (jArr j "keys").map (fun r => jStr r "key") == [some "area"])]
  -- import: the five-field summary; disclosures duplicate into envelope notes
  let importRoot ← IO.FS.createTempDir
  let batch := importRoot / "batch.jsonl"
  IO.FS.writeFile batch
    ("{\"id\":\"EXT-1\",\"title\":\"Imported epic\",\"status\":\"open\"}\n"
      ++ "{\"id\":\"EXT-2\",\"title\":\"Imported leaf\",\"status\":\"open\",\"blockedBy\":[\"GHOST-1\"]}\n")
  let dir2 ← freshDir
  match ← run' ["import", batch.toString, "--source", "ext", "--dir", dir2] with
  | .ok out =>
    o := o ++
      [check "import pins {disclosures, issues, ops, replica, source}"
        (jKeys out.data == ["disclosures", "issues", "ops", "replica", "source"])
        out.data.compress,
       check "import counts the records and echoes the source tag"
        (jNat out.data "issues" == some 2 && jStr out.data "source" == some "ext")
        out.data.compress,
       check "the dangling-edge disclosure rides data and the envelope notes"
        ((jArr out.data "disclosures").length == 1
          && out.notes.any (fun n => (n.splitOn "GHOST-1").length > 1))
        (String.intercalate " | " out.notes)]
  | .error e =>
    o := o ++ [check "import pins {disclosures, issues, ops, replica, source}"
      false s!"{e.code.wire}: {e.message}"]
  -- past-instant defer: deferUntil stays in the echo, the issue stays
  -- workable, and the elapsed deferral is disclosed as a top-level note
  let past ← mkIssue dir "Sort the imports"
  match ← run' ["defer", "tl-" ++ past, "--until", "2000-01-01", "--dir", dir, "--actor", "t"] with
  | .ok out =>
    o := o ++
      [check "a past defer keeps deferUntil in the echo and stays workable"
        (jKeys out.data
            == ["blocked", "createdAt", "deferUntil", "deferred", "dependencies",
                "effectiveStatus", "id", "isEpic", "labels", "meta", "notes",
                "priority", "provenance", "ready", "status", "title", "updatedAt"]
          && jBool out.data "deferred" == some false
          && jBool out.data "ready" == some true)
        out.data.compress,
       check "a past defer discloses the elapsed deferral in the envelope notes"
        (out.notes.any (fun n => (n.splitOn "already past").length > 1))
        (String.intercalate " | " out.notes)]
  | .error e =>
    o := o ++ [check "a past defer keeps deferUntil in the echo and stays workable"
      false s!"{e.code.wire}: {e.message}"]
  -- untitled rows (reachable only via merge): a freed row omits title, a
  -- dep critical row carries the empty title
  let dirU ← freshDir
  let victim ← mkIssue dirU "Titled blocker"
  let victim2 ← mkIssue dirU "Downstream leaf"
  IO.FS.writeFile (System.FilePath.mk dirU / "log" / "1zzzzzzzzzzzz.jsonl")
    (foreignLine (.create "aaaabbbbccccdddd" {}) 50 "1zzzzzzzzzzzz" "eve" ++ "\n")
  let _ ← run' ["dep", "add", "tl-aaaabbbbccccdddd", "tl-" ++ victim, "--dir", dirU, "--actor", "t"]
  let _ ← run' ["dep", "add", "tl-" ++ victim2, "tl-aaaabbbbccccdddd", "--dir", dirU, "--actor", "t"]
  o := o ++ [← expectData "an untitled freed row omits the title key"
      ["unblocks", "tl-" ++ victim, "--dir", dirU]
    (fun j => jNat j "count" == some 1
      && (jArr j "freed").all (fun r => jKeys r == ["effectiveStatus", "id", "status"])),
   ← expectData "an untitled dep critical row carries the empty title"
      ["dep", "critical", "--dir", dirU]
    (fun j => (jArr j "items").any (fun r =>
        jStr r "id" == some "tl-aaaabbbbccccdddd" && jStr r "title" == some ""
        && jKeys r == ["id", "status", "title", "weight"]))]
  -- dep critical tie-break: equal weights order by id ascending
  let dirT ← freshDir
  let hubA ← mkIssue dirT "First hub"
  let hubB ← mkIssue dirT "Second hub"
  let _ ← mkIssue dirT "Leaf one" ["--blocked-by", "tl-" ++ hubA]
  let _ ← mkIssue dirT "Leaf two" ["--blocked-by", "tl-" ++ hubB]
  let tieOrder := if hubA ≤ hubB then [some ("tl-" ++ hubA), some ("tl-" ++ hubB)]
                  else [some ("tl-" ++ hubB), some ("tl-" ++ hubA)]
  o := o ++ [← expectData "dep critical breaks weight ties by id ascending"
      ["dep", "critical", "--dir", dirT]
    (fun j => ((jArr j "items").map (fun r => jStr r "id")) == tieOrder
      && ((jArr j "items").map (fun r => jNat r "weight")) == [some 1, some 1])]
  -- fail-closed import: '-' is a filename, and a malformed line writes nothing
  let mixedBatch := importRoot / "mixed.jsonl"
  IO.FS.writeFile mixedBatch
    ("{\"id\":\"EXT-1\",\"title\":\"Good line\",\"status\":\"open\"}\nnot json at all\n")
  let dir4 ← freshDir
  o := o ++ [← expectErr "import of the literal filename '-' is not-found"
      ["import", "-", "--dir", dir4] .notFound,
   ← expectErr "a malformed line rejects the whole batch"
      ["import", mixedBatch.toString, "--dir", dir4] .malformedLine,
   ← expectData "the rejected batch wrote nothing"
      ["list", "--all", "--dir", dir4]
    (fun j => jNat j "count" == some 0)]
  let cleanBatch := importRoot / "clean.jsonl"
  IO.FS.writeFile cleanBatch "{\"id\":\"EXT-9\",\"title\":\"Imported solo\",\"status\":\"open\"}\n"
  let dir3 ← freshDir
  o := o ++ [← expectData "a clean import keeps the shape with empty disclosures"
      ["import", cleanBatch.toString, "--source", "ext", "--dir", dir3]
    (fun j => jKeys j == ["disclosures", "issues", "ops", "replica", "source"]
      && (jArr j "disclosures").isEmpty)]
  return o

/-- Init/import placement boundaries (ADR-0012): a bare repository — any
    gitdir layout — refuses with a teaching usage error, from its root, from
    inside it, and through `import`'s implicit init; a normal repo subdir
    still places at the toplevel; `--dir` into anywhere is never refused.
    The `GIT_CEILING_DIRECTORIES` placement stop needs a process boundary
    and lives with the spawned-binary rows (`cliGitEnvTests`). -/
def cliInitBoundaryTests : IO (List Outcome) := do
  let mut o : List Outcome := []
  let prev ← IO.currentDir
  let tmp ← IO.FS.createTempDir
  let bare := tmp / "mirror.git"
  let mk ← IO.Process.output { cmd := "git", args := #["init", "--bare", "-q", bare.toString] }
  if mk.exitCode != 0 then
    return [{ name := "git init --bare available", passed := false, msg := mk.stderr }]
  try
    IO.Process.setCurrentDir bare
    o := o ++ [← expectErr "init refuses a bare repository" ["init"] .usage]
    o := o ++ [← (do
      match ← run' ["init"] with
      | .error e => pure (check "the bare-init refusal teaches worktree / --dir / remote"
          ((e.message.splitOn "worktree").length > 1 && (e.message.splitOn "--dir").length > 1
            && (e.message.splitOn "sync remote").length > 1) e.message)
      | .ok _ => pure { name := "the bare-init refusal teaches worktree / --dir / remote",
                        passed := false, msg := "init unexpectedly succeeded" })]
    IO.Process.setCurrentDir (bare / "hooks")
    o := o ++ [← expectErr "init refuses from inside a bare repository" ["init"] .usage]
    -- import's implicit init shares the placement walk and the refusal
    let src := tmp / "seed.jsonl"
    IO.FS.writeFile src "{\"id\":\"EXT-1\",\"title\":\"Seeded\",\"status\":\"open\"}\n"
    IO.Process.setCurrentDir bare
    o := o ++ [← expectErr "import's implicit init refuses a bare repository"
        ["import", src.toString] .usage]
    -- --dir stays the deliberate escape hatch: an explicit target inside the
    -- bare directory is honored, never walked or refused
    o := o ++ [← expectData "init --dir into a bare directory is honored"
        ["init", "--dir", (bare / ".tl").toString]
        (fun j => jBool j "created" == some true)]
    -- a normal repo subdir still places at the toplevel
    let repo := tmp / "proj"
    IO.FS.createDirAll (repo / "src")
    let mk2 ← IO.Process.output { cmd := "git", args := #["init", "-q", repo.toString] }
    if mk2.exitCode != 0 then
      o := o ++ [{ name := "git init available", passed := false, msg := mk2.stderr }]
    else
      IO.Process.setCurrentDir (repo / "src")
      o := o ++ [← expectData "init from a subdir places .tl at the repo toplevel" ["init"]
          (fun j => (jStr j "root").isSome
            && ((jStr j "root").getD "").endsWith "proj/.tl")]
      o := o ++ [check "init created .tl at the toplevel, not the subdir"
        ((← (repo / ".tl").isDir) && !(← (repo / "src" / ".tl").pathExists))]
      -- fuel exhaustion (a >256-deep nest): the placement walk gives up and
      -- falls to the repo-less cwd arm with the local-only note — it does
      -- not throw, and it does not reach the (too-distant) toplevel
      let deep := (List.range 260).foldl (fun p _ => p / "d") repo
      IO.FS.createDirAll deep
      IO.Process.setCurrentDir deep
      o := o ++ [(match ← run' ["init"] with
        | .ok out => check "a depth-exhausted placement walk falls to the cwd arm"
            (((jStr out.data "root").getD "").endsWith "d/.tl"
              && out.notes.any (fun n => (n.splitOn "local-only").length > 1))
            (String.intercalate "|" out.notes)
        | .error e => { name := "a depth-exhausted placement walk falls to the cwd arm",
                        passed := false, msg := e.message })]
    return o
  finally
    IO.Process.setCurrentDir prev

/-- A copied working directory has the same replica identity but an independent
    authoritative segment. Synchronization must deliver both histories locally,
    and the next local write must outstamp recovered same-replica operations. -/
def cliCopiedReplicaTests : IO (List Outcome) := do
  let root ← IO.FS.createTempDir
  let a := root / "a"
  let b := root / "b"
  let remote := root / "remote.git"
  IO.FS.createDirAll a
  let command (cmd : String) (args : Array String) : IO Unit := do
    let out ← IO.Process.output { cmd, args }
    unless out.exitCode == 0 do throw (IO.userError out.stderr)
  command "git" #["init", "--bare", "-q", remote.toString]
  command "git" #["-C", a.toString, "init", "-q"]
  command "git" #["-C", a.toString, "remote", "add", "origin", remote.toString]
  command "git" #["-C", a.toString, "config", "protocol.file.allow", "always"]
  command "git" #["-C", a.toString, "config", "tl.autosync", "false"]
  let invoke (repo : System.FilePath) (args : List String) : IO CmdOut := do
    match ← run' (args ++ ["--dir", (repo / ".tl").toString]) with
    | .ok out => return out
    | .error e => throw (IO.userError e.message)
  let _ ← invoke a ["init"]
  let _ ← invoke a ["create", "baseline"]
  let _ ← invoke a ["sync"]
  command "cp" #["-R", a.toString, b.toString]
  let _ ← invoke a ["create", "only A"]
  let da := Dirs.ofStatePath (a / ".tl").toString
  let db := Dirs.ofStatePath (b / ".tl").toString
  let seeded ← (withStoreLock db .mutation fun held => do
    persistClock db held ⟨(← nowMs) + 3600000, 0⟩ : TlM Unit).run
  if let .error e := seeded then throw (IO.userError e.message)
  let _ ← invoke b ["create", "only B"]
  for _ in [0:2] do
    let _ ← invoke a ["sync"]
    let _ ← invoke b ["sync"]
  let viewA ← invoke a ["list", "--limit", "0"]
  let viewB ← invoke b ["list", "--limit", "0"]
  let titles (out : CmdOut) := (jArr out.data "items").filterMap (fun j => jStr j "title")
  let allTasks (out : CmdOut) :=
    let names := titles out
    names.length == 3 && ["baseline", "only A", "only B"].all names.contains
  -- Simulate pre-upgrade fast-path markers, with a valid tip but old semantics.
  let marked ← (do
    let tip ← Tl.Sync.refTip da
    IO.FS.writeFile (da.absOf da.relRefMark) (tip.getD "" ++ "\n")
    IO.FS.writeFile (da.absOf da.relSyncPub) s!"{tip.getD ""} 0 0\n" : TlM Unit).run
  if let .error e := marked then throw (IO.userError e.message)
  let upgrade ← invoke a ["list", "--limit", "0"]
  let bClock ← (loadClock db).run
  let _ ← invoke a ["create", "after recovery"]
  let aClock ← (loadClock da).run
  return [
    check "copied replicas converge locally after real remote synchronization"
      (allTasks viewA && allTasks viewB) s!"A={titles viewA}, B={titles viewB}",
    check "legacy fast-path markers do not hide recovered operations" (allTasks upgrade),
    check "the next local write advances beyond the recovered same-replica clock"
      (match aClock, bClock with
       | .ok (some ah), .ok (some bh) => ah.pack > bh.pack
       | _, _ => false)]

private def cliReviewRegressionTests : IO (List Outcome) := do
  let root ← IO.FS.createTempDir
  try
    let file := root / "record.jsonl"
    let input := "{\"id\":\"r\",\"title\":\"task\"}\n"
    IO.FS.writeFile file input
    let exactRead ← (readImportLines file.toString (some input.utf8ByteSize)).run
    let grow ← (readImportLines file.toString (some input.utf8ByteSize)
      (IO.FS.writeFile file (input ++ " "))).run
    IO.FS.writeFile file input
    let link := root / "link.jsonl"
    let fifo := root / "pipe.jsonl"
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", file.toString, link.toString] }
    let _ ← IO.Process.output { cmd := "mkfifo", args := #[fifo.toString] }
    let linked ← (readImportLines link.toString).run
    let piped ← (readImportLines fifo.toString).run
    let dirs := root / "state"
    let exe := ((← IO.currentDir) / ".lake" / "build" / "bin" / "tl").toString
    let spawn (args : Array String) := IO.Process.spawn {
      cmd := exe, args := args ++ #["--dir", dirs.toString, "--json"],
      cwd := some root, stdout := .piped, stderr := .null }
    let mut inits := #[]
    for _ in [0:8] do
      inits := inits.push (← spawn #["init"])
    let mut created := 0
    let mut replicas : Std.HashSet String := {}
    let mut initOk := true
    let mut initReplies := []
    for child in inits do
      let code ← child.wait
      let reply := (Json.parse (← child.stdout.readToEnd)).toOption.getD .null
      let data := (jGet reply "data").getD .null
      initOk := initOk && code == 0
      initReplies := reply.compress :: initReplies
      if jBool data "created" == some true then created := created + 1
      if let some id := jStr data "replica" then replicas := replicas.insert id
    let mut imports := #[]
    for _ in [0:8] do
      imports := imports.push (← spawn #["import", file.toString])
    let mut imported := 0
    let mut refused := 0
    for child in imports do
      if (← child.wait) == 0 then imported := imported + 1
      let reply := (Json.parse (← child.stdout.readToEnd)).toOption.getD .null
      if (jGet reply "error" >>= (jStr · "code")) == some "force-required" then refused := refused + 1
    let rows ← run' ["list", "--dir", dirs.toString]
    let id := (rows.toOption.bind (fun out => (jArr out.data "items").head? >>= (jStr · "id"))).getD ""
    let dateRow (date expected : String) : IO Outcome := do
      let answer ← IO.Process.output {
        cmd := exe, cwd := some root, env := #[("TZ", some "America/Los_Angeles"), ("TL_UTC_OFFSET", none)],
        args := #["defer", id, "--until", date, "--dir", dirs.toString, "--json"] }
      let json := (Json.parse answer.stdout).toOption.getD .null
      return check s!"defer resolves Los Angeles midnight on {date}"
        (answer.exitCode == 0 && jSub json "data" "deferUntil" == some expected) answer.stdout
    let beforeDst ← dateRow "2027-03-14" "2027-03-14T08:00:00Z"
    let afterDst ← dateRow "2027-03-15" "2027-03-15T07:00:00Z"
    let duplicate := root / "duplicates.jsonl"
    let target := Tl.Import.importIssueId Tl.Import.SourceTag.defaultTag "A"
    let duplicateRow (id : String) (structured : Bool) (value : String) :=
      (Json.mkObj ([("id", .str id), ("title", .str id),
        ("meta", Json.mkObj [("duplicate-of", .str value), ("ext:import", .str "shadow"),
          ("import:source", .str "shadow")])] ++
        if structured then [("duplicateOf", .str "A")] else [])).compress
    IO.FS.writeFile duplicate ("{\"id\":\"A\",\"title\":\"A\",\"source\":\"external\",\"priority\":2.0}\n" ++
      String.intercalate "\n" [duplicateRow "conflict" true "wrong",
        duplicateRow "agreement" true target, duplicateRow "raw" false "literal"])
    let metaDir := (root / "metadata").toString
    let installed ← run' ["import", duplicate.toString, "--dir", metaDir]
    let checkMeta (source expected : String) : IO Outcome := do
      let result ← run' ["show", "tl-" ++ Tl.Import.importIssueId Tl.Import.SourceTag.defaultTag source,
        "--dir", metaDir]
      let data := (result.toOption.map (·.data)).getD .null
      return check s!"import chooses the expected metadata for {source}"
        (installed.isOk && jSub data "meta" "duplicate-of" == some expected &&
          jSub data "meta" "import:source" == some "import" &&
          jSub data "meta" "ext:import" == some source) data.compress
    let sourceShow ← run' ["show", "tl-" ++ target, "--dir", metaDir]
    let sourceData := (sourceShow.toOption.map (·.data)).getD .null
    let importEdgeFile := root / "import-edges.jsonl"
    IO.FS.writeFile importEdgeFile (String.intercalate "\n" [
      "{\"id\":\"A\",\"title\":\"target\"}",
      "{\"id\":\"B\",\"title\":\"duplicate\",\"status\":\"cancelled\",\"assignee\":\"alice\",\"closeResolution\":\"duplicate\",\"duplicateOf\":\"missing\",\"labels\":[\"x\",\"x\"],\"blockedBy\":[\"A\",\"A\"],\"related\":[\"A\",\"A\"]}",
      "{\"id\":\"C\",\"title\":\"unlinked duplicate\",\"status\":\"cancelled\",\"closeResolution\":\"duplicate\"}"])
    let edgeDir := root / "edge-state"
    let edgeImport ← run' ["import", importEdgeFile.toString, "--dir", edgeDir.toString]
    let edgeId := Tl.Import.importIssueId Tl.Import.SourceTag.defaultTag "B"
    let edgeShow ← run' ["show", "tl-" ++ edgeId, "--dir", edgeDir.toString]
    let edgeData := (edgeShow.toOption.map (·.data)).getD .null
    let files ← (edgeDir / "log").readDir
    let mut ops := []
    for entry in files do
      let lines := (← IO.FS.readFile entry.path).splitOn "\n"
      ops := ops ++ lines.filterMap (fun line => (Tl.Format.decodeLine line).toOption)
    let claim := ops.find? fun op => match op.op with | .claim .. => true | _ => false
    let close := ops.find? fun op => match op.op with | .close id _ => id == edgeId | _ => false
    let lifecycleOrder := (claim.bind fun c => close.map fun z => decide (c.stamp.hlc < z.stamp.hlc)).getD false
    let refusedDir := root / "preexisting-ref" / ".tl"
    let repo := refusedDir.parent.getD root
    IO.FS.createDirAll repo
    let git (args : Array String) : IO Unit := do
      let out ← IO.Process.output {cmd := "git", args := #["-C", repo.toString] ++ args}
      unless out.exitCode == 0 do throw (IO.userError out.stderr)
    git #["init", "-q"]
    git #["-c", "user.name=test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgsign=false",
      "commit", "-qm", "fixture", "--allow-empty"]
    git #["update-ref", "refs/tl/log", "HEAD"]
    let refusedImport ← run' ["import", file.toString, "--dir", refusedDir.toString]
    let leftState ← refusedDir.pathExists
    let listOne ← run' ["list", "--dir", dirs.toString]
    let listAllOne ← run' ["list", "--all", "--dir", dirs.toString]
    let conflict ← checkMeta "conflict" ("tl-" ++ target)
    let agreement ← checkMeta "agreement" ("tl-" ++ target)
    let raw ← checkMeta "raw" "literal"
    let segmentRoot := dirs / "log"
    let segments ← segmentRoot.readDir
    let mut seedPath := none
    for entry in segments do
      let content ← IO.FS.readFile entry.path
      if content.contains "\"actor\":\"import\"" then seedPath := some entry.path
    let some segment := seedPath | throw (IO.userError "fixture requires one imported segment")
    let seed ← IO.FS.readBinFile segment
    let extra := "extra complete line\n".toUTF8
    IO.FS.writeBinFile segment (seed ++ extra)
    let forced ← run' ["import", file.toString, "--force", "--dir", dirs.toString]
    let preserves ← IO.FS.readBinFile segment
    let stealth := root / "stealth"
    let d := Dirs.ofStatePath stealth.toString
    let failure ← (Tl.Cli.initAt stealth true (throw (.mk' .internal "injected mint failure"))).run
    let interrupted ← (do return ((← isStealth d), (← loadReplica d).isNone) : TlM (Bool × Bool)).run
    let retry ← (Tl.Cli.initAt stealth).run
    let stillStealth ← (isStealth d).run
    let hasCode {α : Type} (res : Except Tl.Error α) (code : Tl.ErrorCode) : Bool :=
      match res with | .error err => err.code == code | .ok _ => false
    return [beforeDst, afterDst, conflict, agreement, raw,
      check "a refused import leaves a fresh state directory absent"
        (hasCode refusedImport .forceRequired && !leftState),
      check "both list footers use singular for one issue"
        (listOne.toOption.any (fun out => out.human.contains "1 open issue (" ) &&
         listAllOne.toOption.any (fun out => out.human.contains "Total: 1 issue (")),
      check "import accepts integral decimal priorities and keeps the reserved source marker"
        (jNat sourceData "priority" == some 2 &&
          jSub sourceData "meta" "import:source" == some "import"),
      check "import discloses distinct top-level and explicit metadata values it overrides"
        (installed.toOption.any fun out =>
          out.notes.any (·.contains "record A: supplied metadata 'import:source' was overridden") &&
          out.notes.any (·.contains "record conflict: supplied metadata 'ext:import' was overridden")),
      check "missing structured duplicate link is skipped and disclosed"
        ((jSub edgeData "meta" "duplicate-of").isNone && edgeImport.toOption.any
          (fun out => out.notes.any (·.contains "duplicateOf 'missing'"))),
      check "a closed imported issue retains its assignee and closes strictly after its claim"
        (jStr edgeData "status" == some "cancelled" && jStr edgeData "assignee" == some "alice" && lifecycleOrder),
      check "repeated labels and edges produce distinct seed stamps"
        (ops.length > 0 && (ops.map (·.stamp)).eraseDups.length == ops.length),
      check "a duplicate resolution without a target imports and discloses the missing field"
        (edgeImport.toOption.any fun out => (jArr out.data "disclosures").any
          (fun note => note.getStr?.toOption.any (·.contains "record C: duplicate closeResolution without duplicateOf"))),
      check "inconsistent structured duplicate lifecycle is disclosed"
        (installed.toOption.any fun out => out.notes.any (·.contains "without duplicate closeResolution")),
      check "import accepts exactly the remaining byte budget" (exactRead.toOption.any (·.length == 1)),
      check "import rejects growth after the inventory" (hasCode grow .forceRequired),
      check "import refuses a symbolic link" (hasCode linked .unsafePath),
      check "import refuses a FIFO without blocking" (hasCode piped .unsafePath),
      check "parallel initializers publish one replica identity" (initOk && created == 1 && replicas.size == 1)
        (String.intercalate "\n" initReplies),
      check "parallel imports admit exactly one unforced seed" (imported == 1 && refused == 7),
      check "forced re-import preserves additional complete segment lines"
        (forced.isOk && preserves == seed ++ extra),
      check "an interrupted stealth init preserves local-only mode on retry"
        (hasCode failure .internal && interrupted.toOption == some (true, true) &&
          retry.toOption.any Option.isSome && stillStealth.toOption == some true)]
  finally
    IO.FS.removeDirAll root

def cliTests : IO (List Outcome) := do
  return parsedListFacetTests ++ (← cliBasicTests) ++ (← cliWorkLoopTests) ++ (← cliCloseGuardTests)
    ++ (← cliDepTests) ++ (← cliCycleWriteTests) ++ (← cliReparentTests) ++ (← cliResolutionTests) ++ (← cliUsageTests)
    ++ (← cliReviewTests) ++ (← cliDescriptionTests) ++ (← cliUpdateDescriptionTests) ++ (← cliConsistencyTests)
    ++ (← cliReviewBatchTests) ++ (← cliReopenRollupTests) ++ (← cliFreeVerbTests) ++ (← cliRenderTests)
    ++ (← cliCopiedReplicaTests) ++ (← cliReadRefreshTests) ++ (← cliOrphanRefreshTests) ++ (← cliDegradedRefreshTests) ++ (← cliRefreshRefusalTests)
    ++ (← cliAutoSyncTests) ++ (← cliPreWriteAbsorbTests)
    ++ (← cliDoctorSkewTests) ++ (← cliDoctorRoutingTests) ++ (← cliDoctorStaleTests) ++ (← cliClaimStealTests) ++ (← cliListStaleTests) ++ (← cliGitFloorTests) ++ (← cliLabelTests) ++ (← cliNoteTests) ++ (← cliDefaultLimitTests)
    ++ provenanceAgreementTests
    ++ whyExplanationTests ++ (← cliWhyExplanationTests) ++ (← cliUnblocksStyleTests)
    ++ treeCycleRenderTests ++ showRelationshipTests ++ (← cliShowRelationshipTests) ++ canonicalParentTieTests ++ rowAccessorAgreementTests
    ++ readyRankedTests
    ++ (← cliTreeDiamondTests) ++ (← cliTreePrefixDimTests) ++ (← cliHoistedHelperTests)
    ++ (← cliShortIdTests) ++ (← cliSyncPostureTests) ++ (← cliClaimSyncTests)
    ++ (← cliReviewRegressionTests) ++ (← cliSyncTwoCloneTests) ++ (← cliSyncDegradeTests) ++ (← cliSyncRecoveryTests)
    ++ (← cliSyncFalseCleanTests) ++ (← cliLogSinceTests) ++ (← cliLogUntilTests) ++ (← cliLogTitleTests) ++ (← cliLogTimeTests) ++ (← cliDeferTests) ++ (← cliStealthTests) ++ (← cliListDeferredTests)
    ++ (← cliListStatusTests) ++ (← cliListAssigneeTests) ++ (← cliListPriorityTests) ++ (← cliListBlockedTests) ++ (← cliListFacetComposeTests) ++ (← cliReadyFacetTests) ++ (← cliTextBoundaryTests) ++ (← cliInvalidArgvTests) ++ (← cliIssueListParityTests) ++ (← cliTitleSlugTests) ++ (← cliImportTests) ++ (← cliImportBoundsTests) ++ (← cliInitBoundaryTests) ++ (← cliShapePinTests) ++ (← cliBinaryTests) ++ (← cliGitEnvTests)

end Tl.Tests
