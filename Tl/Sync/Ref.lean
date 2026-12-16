/-
`Tl.Sync.Ref` — read/write the dedicated `refs/tl/log` via git plumbing
(ADR-0001 §2/§5). Stage-3 sharing's foundation; the transport legs (local
worktree, remote fetch/push) build on this and the line-union (`Merge`).

`tl` never touches the user's index, branch, or HEAD — only this ref, via
`hash-object` / `mktree` / `commit-tree` / `update-ref`. In-ref encoding
(decided here, ADR-0001): the ref commit's tree holds one blob per replica
named `<replica-id>.jsonl` at the root, plus any carried-unknown entries
(the tree is the `log/` contents *plus* reserved and unknown non-replica
entries — the ADR-0008 transport preserve-unknown rule);
commits are parent-chained (so a non-fast-forward push is detectable);
the author/committer is a fixed neutral `tl <tl@localhost>` set via
`GIT_*` env, so a sync leaks no per-user git identity into ref metadata
(the actor already rides each op's envelope as provenance, ADR-0013).

git is shelled out (a runtime prerequisite, ADR-0006), never linked, and
every spawn scrubs inherited repository-routing / config-injection
environment (`scrubbedGitVars`, ADR-0012) so an ambient `GIT_DIR`-style
override can never point a subprocess at a different repository than the
one discovery selected. Tested I/O shell; no Mathlib. The full `tl sync`
orchestration (local writeback + the legs) is a separate command atop
these primitives.
-/
import Tl.Sync.Merge
import Std.Data.HashSet
import Std.Sync.Mutex

namespace Tl.Sync

open Tl.Store

/-- The repo to run git in: the directory holding `.tl` (`""` ⇒ cwd). -/
private def repoOf (d : Dirs) : String := if d.base.isEmpty then "." else d.base

private def fixedIdentity : List (String × Option String) :=
  [("GIT_AUTHOR_NAME", some "tl"), ("GIT_AUTHOR_EMAIL", some "tl@localhost"),
   ("GIT_COMMITTER_NAME", some "tl"), ("GIT_COMMITTER_EMAIL", some "tl@localhost")]

/-- Environment variables scrubbed from every subprocess `tl` spawns
    (ADR-0012 "Sanitized git subprocess environment"). Once discovery selects
    repository A, no variable *in this set* can point a git call at another
    repository, worktree, object store, index, namespace, or remote
    configuration — a shell, IDE, git hook (git itself exports `GIT_DIR` into
    hooks), or automation wrapper can otherwise make `tl sync` publish A's
    task data into repository B or absorb B's into A. Four groups:

    - repository/worktree/object-store/index/namespace routing: `GIT_DIR`,
      `GIT_WORK_TREE`, `GIT_COMMON_DIR`, `GIT_OBJECT_DIRECTORY`,
      `GIT_ALTERNATE_OBJECT_DIRECTORIES`, `GIT_INDEX_FILE`, `GIT_NAMESPACE`;
    - object-graph / fetch-state routing: `GIT_GRAFT_FILE`,
      `GIT_SHALLOW_FILE`, `GIT_REPLACE_REF_BASE`;
    - per-invocation config injection, which can rewrite `remote.<n>.url`,
      `url.*.insteadOf`, or `tl.*` keys: `GIT_CONFIG` (the `git config`
      builtin's file redirect — every `tl` config read is that builtin),
      `GIT_CONFIG_COUNT` (its removal makes git ignore the unbounded
      `GIT_CONFIG_KEY_*`/`GIT_CONFIG_VALUE_*` families, which git consults
      only under a valid count), `GIT_CONFIG_PARAMETERS` (the `git -c`
      internal channel), `GIT_CONFIG_SYSTEM`, `GIT_CONFIG_GLOBAL`;
    - config *relocation*: `XDG_CONFIG_HOME`, whose `git/config` is a global
      config file — an inherited one carrying a `url.*.insteadOf` rewrite
      silently redirects a push to another repository, which is the
      `GIT_CONFIG_GLOBAL` injection by another spelling, so scrubbing one
      without the other closes nothing. Unsetting it falls back to
      `$HOME/.config`, so `~/.gitconfig`, `~/.git-credentials`, and `~/.ssh`
      (all `HOME`-relative, not XDG-relative) keep working.

    **The set is bounded by cost, and the guarantee is bounded with it.** A
    variable is scrubbed when unsetting it restores git's default,
    credential-preserving behavior. `HOME` fails that test — it locates
    `~/.gitconfig`, `~/.git-credentials`, and `~/.ssh`, so unsetting it breaks
    every authenticated remote — and it is therefore preserved *despite*
    being able to redirect: a `HOME` an IDE, task runner, or CI image points
    at a directory the user does not control can carry a `url.*.insteadOf` in
    its `.gitconfig` and reroute a push exactly like the scrubbed variables
    above. That is a **carried residual**, not a covered case (ADR-0012
    Consequences / ADR-0014 T7); it needs no control of `PATH` or of the git
    binary. `tl` does not prevent it — it discloses it: `doctor`'s
    `gitRouting` row reports when any of a remote's effective push URLs (after
    `insteadOf`/`pushInsteadOf` rewriting, `effectivePushUrls`) differs from
    its configured push target, and when a push-destination key is sourced from
    the global scope (`configFromGlobal`).
    Also preserved and non-redirecting: `GIT_CEILING_DIRECTORIES` (it can stop
    a walk, never redirect one, and `tl`'s own walks honor it). -/
def scrubbedGitVars : List String :=
  ["GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY",
   "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_INDEX_FILE", "GIT_NAMESPACE",
   "GIT_GRAFT_FILE", "GIT_SHALLOW_FILE", "GIT_REPLACE_REF_BASE",
   "GIT_CONFIG", "GIT_CONFIG_COUNT", "GIT_CONFIG_PARAMETERS",
   "GIT_CONFIG_SYSTEM", "GIT_CONFIG_GLOBAL", "XDG_CONFIG_HOME"]

/-- The scrub as spawn-env entries (`none` = unset the inherited variable),
    prepended to every spawn's `env`; entries apply left-to-right, so a
    caller's own entries (e.g. the fixed ref-commit identity) still land. -/
def gitEnvScrub : Array (String × Option String) :=
  (scrubbedGitVars.map (fun v => (v, (none : Option String)))).toArray

/-- The subset of `scrubbedGitVars` that reroutes the *repository, worktree,
    object store, index, or namespace* — the vars for which "plain `git` in
    this shell binds a different repository than `tl` does" is literally true.
    `doctor`'s `gitRouting` row surfaces these when inherited. The config-file
    vars (`GIT_CONFIG*`, `XDG_CONFIG_HOME`) are deliberately excluded: they
    relocate *configuration*, not the repository, inheriting one (especially
    `XDG_CONFIG_HOME`) is common and benign, and "unset it to align" is wrong,
    even harmful, advice for them. They are still scrubbed — only the *nag* is
    scoped to the vars whose inheritance genuinely means a split repository. -/
def repoRoutingVars : List String :=
  ["GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY",
   "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_INDEX_FILE", "GIT_NAMESPACE",
   "GIT_GRAFT_FILE", "GIT_SHALLOW_FILE", "GIT_REPLACE_REF_BASE"]

/-- Local git plumbing is sub-second on tl's tiny ref; this short wall-clock
    bound catches a *hung* local git (a stale index/ref lock, a credential helper
    waiting on input) without false-timing a legitimately slow op. -/
private def localGitTimeoutMs : Nat := 5000

/-- The network legs (ls-remote / fetch / push) get a longer bound — a slow or
    congested network is normal; an unbounded wait on an unreachable remote is
    the failure to prevent. -/
private def remoteGitTimeoutMs : Nat := 30000

/-- Preserve the deadline diagnostic along with any failed group-cleanup result. -/
def timeoutDiagnostic (timeoutMs : Nat) (cleanup : Except IO.Error Bool) : String :=
  let message := s!"timed out after {timeoutMs}ms — a git process or inherited input/output pipe did not finish; stop the hung helper or hook, then retry"
  match cleanup with
  | .ok true => message
  | .ok false => message ++ "; no process was signalled — check for a surviving Git helper"
  | .error e => message ++ s!"; process cleanup failed: {e} — stop the surviving helper"

/-- Spawn `cfg` with `stdin`, waiting at most `timeoutMs` for it to exit. On
    expiry the isolated process group is sent a termination signal, and no further wait is
    made — so a hung git or inherited pipe cannot wedge a tl
    command — and the result is `(124, .empty, "timed out …")`: the conventional
    timeout exit, which every caller already treats as a git failure (→ a
    best-effort `degraded` note, or a thrown `internal`). Otherwise the real
    `(exitCode, stdout-bytes, stderr-text)`. Both pipes drain on tasks so a full
    stdout/stderr buffer can't deadlock the wait; the wait is a 10ms `tryWait`
    poll on the calling thread — no extra thread, ≤10ms fast-path latency, no
    busy-spin. The deadline covers child exit and all three pipe tasks;
    zero opts out of both. Group termination is cleanup, not a sandbox: a deliberately
    detached descendant is not contained by this runner. -/
def runBounded (cfg : IO.Process.SpawnArgs) (stdin : ByteArray) (timeoutMs : Nat) :
    IO (UInt32 × ByteArray × String) := do
  -- every subprocess goes through here, so this is the one place the
  -- ADR-0012 environment scrub is applied — a git call that bypassed it
  -- would re-open the cross-repository routing hole
  let started ← IO.monoMsNow
  let spawned ← IO.Process.spawn { cfg with env := gitEnvScrub ++ cfg.env,
                                            stdin := .piped, stdout := .piped, stderr := .piped,
                                            setsid := true }
  let groupId := Sys.childPid spawned
  let (stdinH, child) ← spawned.takeStdin
  -- drain stdout/stderr and write stdin on concurrent tasks before the wait. A child
  -- that interleaves a large stdout with reading a large stdin would otherwise deadlock
  -- against a synchronous stdin write (its stdout pipe fills with no reader, so it
  -- blocks writing stdout while we block writing stdin). The write task owns `stdinH`,
  -- so the handle closes (child stdin EOF) as soon as the write completes — not at
  -- function end — which the EOF-driven callers (hash-object/mktree) need; a failed
  -- child keeps its own diagnostic, and a successful child must receive all input.
  let outTask ← IO.asTask child.stdout.readBinToEnd Task.Priority.dedicated
  let errTask ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let inTask ← IO.asTask
    (do stdinH.write stdin; stdinH.flush)
    Task.Priority.dedicated
  if timeoutMs == 0 then
    let code ← child.wait  -- explicit unbounded opt-out includes streams
    let input := inTask.get
    if code == 0 then IO.ofExcept input
    let out ← IO.ofExcept outTask.get
    let err ← IO.ofExcept errTask.get
    return (code, out, err)
  -- One budget covers execution AND every pipe task. Child exit alone is
  -- insufficient: a grandchild may still own stdout, stderr, or stdin.
  for _ in [0 : timeoutMs / 10 + 1] do
    if (← IO.monoMsNow) - started ≥ timeoutMs then break
    -- Do not reap the leader while descendants may still hold pipes: its
    -- retained PID identifies the owned group until cleanup, without reuse.
    if (← IO.hasFinished outTask) && (← IO.hasFinished errTask)
        && (← IO.hasFinished inTask) then
      if let some code ← child.tryWait then
        if code == 0 then IO.ofExcept inTask.get
        let out ← IO.ofExcept outTask.get
        let err ← IO.ofExcept errTask.get
        return (code, out, err)
    IO.sleep 10
  -- Terminate the isolated process group, including inherited-pipe owners.
  -- A group that exited between observation and cleanup may already be gone.
  let cleanup ← (Sys.terminateProcessGroup groupId).toBaseIO
  -- Reap asynchronously: cleanup must not turn an expired deadline into a
  -- second unbounded wait, even if the OS delays termination.
  let _ ← IO.asTask (do let _ ← child.wait.toBaseIO; pure ()) Task.Priority.dedicated
  return (124, ByteArray.empty, timeoutDiagnostic timeoutMs cleanup)

/-- Cache each queried timeout per repo for the lifetime of the process. -/
initialize timeoutCache : Std.Mutex (Std.HashMap (String × Bool) Nat) ← Std.Mutex.new {}

/-- Preserve the boundaries of Git's diagnostic lines in a single-line
    message. Keep the original output for status and retry classification. -/
private def gitDiagnostic (raw : String) : String :=
  String.intercalate " | " ((((raw.replace "\r" "\n").splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty))

/-- Local plumbing must stay offline even when Git needs a missing object in
    a partial clone. Disable lazy fetching and deny Git transport protocols. -/
private def localGitEnv : Array (String × Option String) :=
  #[("GIT_NO_LAZY_FETCH", some "1"), ("GIT_ALLOW_PROTOCOL", some "")]

private def configUnset (code : UInt32) (stderr : String) : Bool :=
  code == 1 && stderr.trimAscii.toString.isEmpty

/-- Read one `tl.git*TimeoutMs` git-config value (ms), falling back to `dflt`
    when unset. The config read is itself bounded (the local
    default) so a hung git can't even wedge timeout resolution. `0` is legal — it
    disables the bound (see `runBounded`). -/
private def readTimeoutNat (d : Dirs) (key : String) (dflt : Nat) : IO Nat := do
  let (code, out, err) ← runBounded
    { cmd := "git", args := #["-C", repoOf d, "config", "--get", key], env := localGitEnv } .empty localGitTimeoutMs
  if configUnset code err then return dflt
  if code != 0 then
    throw (IO.userError s!"cannot read {key} (git exit {code}): {gitDiagnostic err} — check repository access and Git configuration, then retry")
  let some timeout := (String.fromUTF8? out).bind (fun raw =>
        raw.trimAscii.toString.toNat?)
    | throw (IO.userError s!"invalid {key} — set a nonnegative integer in milliseconds (0 disables the timeout), or unset the key")
  return timeout

/-- The (local, remote) git timeouts for `d`, read fresh from git config
    (`tl.gitTimeoutMs` / `tl.gitRemoteTimeoutMs`, ms; defaults `localGitTimeoutMs`
    / `remoteGitTimeoutMs`). Public for tests; production uses the cached
    `resolveTimeout`. -/
def readTimeoutsUncached (d : Dirs) : IO (Nat × Nat) :=
  return (← readTimeoutNat d "tl.gitTimeoutMs" localGitTimeoutMs,
          ← readTimeoutNat d "tl.gitRemoteTimeoutMs" remoteGitTimeoutMs)

/-- Load only the relevant budget. A local operation can proceed even when
    the remote timeout is misconfigured. -/
private def resolveTimeout (d : Dirs) (remote : Bool) : IO Nat := do
  let key := (repoOf d, remote)
  timeoutCache.atomically do
    if let some timeout := (← get)[key]? then return timeout
    let timeout ← if remote then readTimeoutNat d "tl.gitRemoteTimeoutMs" remoteGitTimeoutMs
      else readTimeoutNat d "tl.gitTimeoutMs" localGitTimeoutMs
    modify (·.insert key timeout)
    return timeout

/-- Decode only textual Git commands. Tree listings and blobs use the byte path. -/
def decodeGitStdout (out : ByteArray) : Except IO.Error String :=
  match String.fromUTF8? out with
  | some decoded => .ok decoded
  | none => .error (IO.userError
      "Git returned non-UTF-8 text — check the Git executable and repository configuration, then retry")

/-- Run `git -C <repo> <args>` (optional stdin / extra env). The wall-clock bound
    is the configured local timeout, or the remote one when `remote` is set (the
    network legs). -/
private def git (d : Dirs) (args : List String) (stdin : ByteArray := .empty)
    (env : List (String × Option String) := []) (remote : Bool := false) :
    IO IO.Process.Output := do
  let timeout ← resolveTimeout d remote
  let (code, out, err) ← runBounded
    { cmd := "git", args := #["-C", repoOf d] ++ args.toArray,
      env := #[("LC_ALL", some "C")] ++ (if remote then #[] else localGitEnv) ++ env.toArray }
    stdin timeout
  let stdout ← IO.ofExcept (decodeGitStdout out)
  return { exitCode := code, stdout, stderr := err }

private def gitWritePermissionDenied (op stderr : String) : Bool :=
  ["hash-object", "mktree", "commit-tree", "update-ref"].contains op &&
    (stderr.splitOn "\n").any fun raw =>
      let line := raw.trimAscii.toString
      line.startsWith "error: insufficient permission for adding an object to repository database" ||
        ((line.startsWith "error: " || line.startsWith "fatal: ") &&
          ["Operation not permitted", "Permission denied", "Read-only file system"].any
            (fun reason => line.endsWith (": " ++ reason) || line.endsWith (": " ++ reason ++ ".")))

/-- Return the diagnostic for a Git object or ref write blocked by permissions. -/
def gitWritePermissionDiagnostic (e : Tl.Error) : Option String :=
  match e.context.lookup "gitWritePermissionDiagnostic" with
  | some (.str diagnostic) => some diagnostic
  | _ => none

/-- A plumbing failure uses the existing public error code. The context field
    lets the auto-publication layer select its recovery message without
    parsing a user-facing error. -/
private def gitErr (op : String) (o : IO.Process.Output) : Tl.Error :=
  let diagnostic := s!"git {op} failed (exit {o.exitCode}): {gitDiagnostic o.stderr}"
  if gitWritePermissionDenied op o.stderr then
    { code := .internal
      message := s!"{diagnostic} — retry from a context with write access to the Git directory"
      context := [("gitWritePermissionDiagnostic", .str diagnostic)] }
  else .mk' .internal s!"{diagnostic} — check Git/repository access, then retry the command"

private def gitIO (op : String) (action : IO α) : TlM α :=
  liftSys (fun e => .mk' .internal
    s!"cannot run Git {op}: {e} — check Git and repository access, then retry") action

private def gitRead (d : Dirs) (op : String) (args : List String) : TlM IO.Process.Output :=
  gitIO op (git d args)

private def outsideGitRepo (o : IO.Process.Output) : Bool :=
  o.exitCode == 128 && o.stderr.startsWith "fatal: not a git repository"

private def run (d : Dirs) (op : String) (args : List String) (stdin : ByteArray := .empty)
    (env : List (String × Option String) := []) (remote : Bool := false) : TlM String := do
  let o ← gitIO op (git d args stdin env remote)
  if o.exitCode == 0 then return o.stdout.trimAscii.toString
  else throw (gitErr op o)

/-- Run git with raw-`ByteArray` stdin and stdout — the byte-faithful path for
    `hash-object`/`cat-file` (a segment line may carry arbitrary bytes; the union
    is a *byte*-level line set, ADR-0001 §5). Uses the configured local Git deadline via `runBounded`. -/
private def gitBytes (d : Dirs) (args : List String) (stdin : ByteArray) (allowLazyFetch : Bool) :
    IO (UInt32 × ByteArray × String) := do
  let lo ← resolveTimeout d false
  runBounded { cmd := "git", args := #["-C", repoOf d] ++ args.toArray,
               env := #[("LC_ALL", some "C")] ++ (if allowLazyFetch then #[] else localGitEnv) } stdin lo

/-- The `TlM` wrapper over `gitBytes`: a non-zero exit is an `internal` git
    failure carrying the stderr (the caller maps expected conditions itself). -/
private def runBytes (d : Dirs) (op : String) (args : List String)
    (stdin : ByteArray := .empty) (allowLazyFetch : Bool := false) : TlM ByteArray := do
  let (code, out, err) ← gitIO op (gitBytes d args stdin allowLazyFetch)
  if code == 0 then return out
  else throw (gitErr op { exitCode := code, stdout := "", stderr := err })

/-- Is the `.tl` directory inside a usable git repository? (The override /
    repo-less case has no ref transport — the caller reports `no-upstream`.) -/
def inGitRepo (d : Dirs) : TlM Bool := do
  let o ← gitRead d "directory" ["rev-parse", "--git-dir"]
  if o.exitCode == 0 then return true
  if outsideGitRepo o then return false
  throw (gitErr "rev-parse --git-dir" o)

/-- A captured Git object identity. Its constructor is private: callers must
    resolve a ref once through `pinRef`, then pass this value to tree readers.
    A mutable ref name cannot accidentally become a second snapshot read. -/
structure PinnedRef where
  private mk ::
  oid : String

/-- Capture an immutable object identity before reading any of its contents.
    A missing ref is empty; operational Git failures are not empty state. -/
def pinRef (d : Dirs) (ref : String) : TlM (Option PinnedRef) := do
  let o ← gitIO "rev-parse" (git d ["rev-parse", "--verify", "--quiet", ref])
  if o.exitCode == 0 then return some ⟨o.stdout.trimAscii.toString⟩
  else if o.exitCode == 1 && o.stderr.trimAscii.toString.isEmpty then return none
  else throw (gitErr "rev-parse" o)

/-- The current task-log identity, captured once. -/
def pinLogRef (d : Dirs) : TlM (Option PinnedRef) := pinRef d "refs/tl/log"

/-- The current `refs/tl/log` commit oid, or `none` if the ref is unset. -/
def refTip (d : Dirs) : TlM (Option String) :=
  return (← pinLogRef d).map (·.oid)

/-- An unrecognized tree entry, carried as the exact bytes between NUL
    delimiters in `git ls-tree -z`. The raw name is its cross-tree union key. -/
structure ForeignEntry where
  name : ByteArray
  raw : ByteArray
deriving Inhabited, BEq, DecidableEq

instance : Repr ForeignEntry where
  reprPrec entry _ := repr (entry.name.data, entry.raw.data)

/-- A recognized root segment and the blob containing its bytes. -/
structure SegmentBlob where
  replicaId : String
  oid : String
deriving Repr, Inhabited, BEq

private def invalidTreeListing : Tl.Error :=
  .mk' .internal "Git returned a malformed ls-tree record — check the Git executable and repository, then retry the original command"

/-- Classify complete NUL-delimited records before reading any blobs.
    Only the ASCII metadata and candidate replica names need decoding. -/
private def parseTreeObjects (listing : ByteArray) :
    Except Tl.Error (List SegmentBlob × List ForeignEntry × List String) := do
  let mut objects := #[]
  let mut start := 0
  let mut tab := none
  let mut segments : Array SegmentBlob := #[]
  let mut foreign : Array ForeignEntry := #[]
  let mut names : Std.HashSet ByteArray := {}
  let mut i := 0
  for byte in listing do
    if byte == 0 then
      let some separator := tab | throw invalidTreeListing
      let some header := String.fromUTF8? (listing.extract start separator)
        | throw invalidTreeListing
      let [mode, kind, oid] := header.splitOn " " | throw invalidTreeListing
      unless mode.length == 6 && mode.toList.all (fun c => '0' ≤ c && c ≤ '7')
        && (kind == "blob" || kind == "tree" || kind == "commit")
        && (oid.length == 40 || oid.length == 64) && oid.toList.all Char.isHexDigit
        && separator + 1 < i do
        throw invalidTreeListing
      let name := listing.extract (separator + 1) i
      if names.contains name then throw invalidTreeListing
      names := names.insert name
      let replica := (String.fromUTF8? name).bind fun text =>
        let id := (text.dropEnd 6).toString
        if text.endsWith ".jsonl" && (Tl.Clock.Replica.mk id).valid then some id else none
      match replica with
      | some id =>
        if kind == "blob" then segments := segments.push { replicaId := id, oid }
      | none =>
        -- Gitlinks refer to commits in another repository.
        if kind != "commit" then objects := objects.push oid
        foreign := foreign.push { name, raw := listing.extract start i }
      start := i + 1
      tab := none
    else if byte == 9 && tab.isNone then
      tab := some i
    i := i + 1
  unless start == listing.size do throw invalidTreeListing
  return (segments.toList, foreign.toList, objects.toList)

def parseTreeListing (listing : ByteArray) :
    Except Tl.Error (List SegmentBlob × List ForeignEntry) := do
  let (segments, foreign, _) ← parseTreeObjects listing
  return (segments, foreign)

/-- A linear walk of two name-sorted entry lists (fuel is `|a| + |b|`; the
    zero arm is dead). Within a git tree names are unique, so each side is
    duplicate-free after its sort. -/
private def unionForeignGo : Nat → List ForeignEntry → List ForeignEntry → List ForeignEntry
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel + 1, x :: xs, y :: ys =>
    if x.name == y.name then
      (if lexLeBytes x.raw y.raw then y else x) :: unionForeignGo fuel xs ys
    else if lexLeBytes x.name y.name then x :: unionForeignGo fuel xs (y :: ys)
    else y :: unionForeignGo fuel (x :: xs) ys

/-- Union two carried-unknown entry sets by name. A name on both sides with
    differing lines keeps the lexicographically greater raw line — an
    arbitrary but deterministic, *side-symmetric* pick: two replicas merging
    in opposite directions build the same tree, so concurrent carriers
    converge instead of ping-ponging the ref into churn commits. (A
    *reserved* entry a binary actually recognizes — the ADR-0008 snapshot —
    is line-unioned by that binary and never reaches this rule.) Output is
    name-sorted. -/
def unionForeign (a b : List ForeignEntry) : List ForeignEntry :=
  let le := fun (x y : ForeignEntry) => lexLeBytes x.name y.name
  unionForeignGo (a.length + b.length) (a.mergeSort le) (b.mergeSort le)

/-- Decode Git's batch response in request order. Only the header is text.
    Blob sizes frame arbitrary bytes, including embedded NUL and LF. -/
def decodeBlobBatch (blobs : List SegmentBlob) (raw : ByteArray) :
    Except Tl.Error (List SegmentData) := do
  let invalid := Tl.Error.mk' .internal "incomplete or malformed Git blob batch — check the object store and Git executable, then retry sync"
  let mut pos := 0
  let mut segments := #[]
  for blob in blobs do
    let mut endHeader := pos
    while endHeader < raw.size && raw[endHeader]! != 10 do
      endHeader := endHeader + 1
    let some header := String.fromUTF8? (raw.extract pos endHeader) | throw invalid
    let [oid, "blob", sizeText] := header.splitOn " " | throw invalid
    let some size := sizeText.toNat? | throw invalid
    let start := endHeader + 1
    let stop := start + size
    unless oid == blob.oid && raw[stop]? == some 10 do throw invalid
    segments := segments.push { replicaId := blob.replicaId, bytes := raw.extract start stop }
    pos := stop + 1
  unless pos == raw.size do throw invalid
  return segments.toList

/-- The segments plus carried-unknown entries stored at `ref` (both empty when
    the ref is unset). Reads the commit's tree: a canonical
    `<replica-id>.jsonl` blob is a segment; every other entry — a reserved
    future name, a junk/crafted name, a non-blob — is returned as a
    `ForeignEntry` for the writers to carry through verbatim (ADR-0008), never
    materialized into `.tl/log/` (locally produced segment names are always
    valid, and `enumerateSegments`' on-disk junk check is unchanged, so a
    crafted tree entry still cannot become or flag a local file). One
    exception: a segment-*named* entry that is not a blob is dropped outright —
    carrying it could collide with that replica's real segment entry in a
    later tree build. -/
def readPinnedEntries (d : Dirs) (ref : PinnedRef) (allowLazyFetch : Bool := false) :
    TlM (List SegmentData × List ForeignEntry) := do
  let listing ← runBytes d "ls-tree" ["ls-tree", "-z", ref.oid] .empty allowLazyFetch
  let (blobs, foreign, objects) ← MonadExcept.ofExcept (parseTreeObjects listing)
  -- mktree checks that carried entries exist but does not hydrate them.
  -- Request only their metadata so unknown contents stay out of memory.
  if allowLazyFetch && !objects.isEmpty then
    let ids := String.join (objects.map fun oid => oid ++ "\n")
    let _ ← runBytes d "cat-file" ["cat-file", "--batch-check"] ids.toUTF8 true
  if blobs.isEmpty then return ([], foreign)
  let requests := String.join (blobs.map fun blob => blob.oid ++ "\n")
  let raw ← runBytes d "cat-file" ["cat-file", "--batch"] requests.toUTF8 allowLazyFetch
  let segments ← MonadExcept.ofExcept (decodeBlobBatch blobs raw)
  return (segments, foreign)

/-- Read an optional captured snapshot; an absent ref contributes no entries. -/
def readPinnedEntries? (d : Dirs) (ref : Option PinnedRef) (allowLazyFetch : Bool := false) :
    TlM (List SegmentData × List ForeignEntry) :=
  match ref with
  | none => pure ([], [])
  | some pinned => readPinnedEntries d pinned allowLazyFetch

/-- Convenience reader for callers that do not need to retain the identity.
    Resolve once, then read only the captured object. -/
def readRefEntriesAt (d : Dirs) (ref : String) :
    TlM (List SegmentData × List ForeignEntry) := do
  readPinnedEntries? d (← pinRef d ref)

/-- The segments stored at `ref` — the segment-only view of
    `readRefEntriesAt`, for read-only callers that never rebuild the tree. -/
def readRefAt (d : Dirs) (ref : String) : TlM (List SegmentData) :=
  return (← readRefEntriesAt d ref).1

/-- The segments plus carried-unknown entries in the local `refs/tl/log`. -/
def readRefEntries (d : Dirs) : TlM (List SegmentData × List ForeignEntry) :=
  readRefEntriesAt d "refs/tl/log"

/-- The segments stored in the local `refs/tl/log`. -/
def readRef (d : Dirs) : TlM (List SegmentData) := readRefAt d "refs/tl/log"

/-- Associate one validated object name with each requested blob. -/
def decodeStoredOids (expected : Nat) (result : String) : Except Tl.Error (List String) := do
  let oids := result.splitOn "\n"
  unless oids.length == expected && oids.all (fun oid =>
      (oid.length == 40 || oid.length == 64) && oid.toList.all Char.isHexDigit) do
    throw (.mk' .internal "Git returned an incomplete or malformed blob list — check the Git executable and retry sync")
  return oids

/-- Hash one segment directly. For multiple segments, Git reads private
    numbered files in one invocation. Quoting follows Git's --stdin-paths
    convention so a temporary directory containing a newline is unambiguous. -/
private def storeBlobs (d : Dirs) (segments : List SegmentData) : TlM (List String) := do
  match segments with
  | [] => return []
  | [s] => return [← run d "hash-object" ["hash-object", "-w", "--stdin"] s.bytes]
  | _ =>
    IO.FS.withTempDir fun tmp => do
      let root ← IO.FS.realPath tmp
      let mut paths := #[]
      for (segment, index) in segments.zipIdx do
        let path := root / toString index
        IO.FS.writeBinFile path segment.bytes
        let quoted := ((path.toString.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n"
        paths := paths.push ("\"" ++ quoted ++ "\"\n")
      let result ← run d "hash-object" ["hash-object", "-w", "--no-filters", "--stdin-paths"]
        (String.join paths.toList).toUTF8
      MonadExcept.ofExcept (decodeStoredOids segments.length result)

/-- Build a `refs/tl/log` commit (blob per segment plus the carried-unknown
    entries verbatim, one tree, a commit under the neutral identity with
    `parents`) without moving any ref — the caller does the `update-ref` /
    `push`. Multiple parents let the remote leg make the merge commit descend
    from both the local and the fetched-remote tip, so the push fast-forwards
    (ADR-0001 §5). `mktree` normalizes entry order, so equal content builds
    an identical tree regardless of input order (the no-churn property).
    Returns the commit oid. -/
private def buildCommit (d : Dirs) (segs : List SegmentData) (foreign : List ForeignEntry)
    (parents : List String) : TlM String := do
  let oids ← storeBlobs d segs
  let entries := segs.zipWith (fun s oid => s!"100644 blob {oid}\t{s.replicaId}.jsonl".toUTF8) oids
  let listing := (entries ++ foreign.map (·.raw)).foldl
    (fun acc entry => (acc ++ entry).push 0) ByteArray.empty
  let tree ← run d "mktree" ["mktree", "-z"] listing
  let commitArgs := ["commit-tree", tree, "-m", "tl log"]
    ++ parents.flatMap (fun p => ["-p", p])
  run d "commit-tree" commitArgs (env := fixedIdentity)

/-- The compare-and-set `update-ref` argv: require the ref still be
    `expectedTip` (or absent — the empty old-value). -/
private def casArgs (commit : String) (expectedTip : Option String) : List String :=
  ["update-ref", "refs/tl/log", commit]
    ++ (match expectedTip with | some p => [p] | none => [""])

/-- Git's files backend reports an existing lock on the target ref before the
    lock holder publishes its new tip. Pin the diagnostic locale and require
    the target lock path and existing-file error together. -/
private def refLockContended (stderr : String) : Bool :=
  let first := (stderr.splitOn "\n").head?.getD ""
  first.startsWith "fatal: update_ref failed for ref 'refs/tl/log': cannot lock ref 'refs/tl/log': Unable to create '" &&
    first.endsWith "/refs/tl/log.lock': File exists."

private def updateRefCas (d : Dirs) (commit : String) (expectedTip : Option String) :
    TlM (Option String) := do
  let o ← gitIO "update-ref" (git d (casArgs commit expectedTip))
  if o.exitCode == 0 then return some commit
  if o.exitCode == 124 then throw (gitErr "update-ref" o)
  if refLockContended o.stderr then return none
  if gitWritePermissionDenied "update-ref" o.stderr then throw (gitErr "update-ref" o)
  if (← refTip d) != expectedTip then return none
  throw (gitErr "update-ref" o)

/-- Write `segs` plus the carried-unknown `foreign` entries as the new
    `refs/tl/log` tip with a compare-and-set against `expectedTip` (the value
    the segments and entries were read at), so a concurrent writer is not
    clobbered. Throws on a CAS rejection (a stale tip) like any git failure.
    Returns the new commit oid. -/
def writeRef (d : Dirs) (segs : List SegmentData) (foreign : List ForeignEntry)
    (expectedTip : Option String) : TlM String := do
  let commit ← buildCommit d segs foreign expectedTip.toList
  let _ ← run d "update-ref" (casArgs commit expectedTip)
  return commit

/-- Like `writeRef`, but returns `none` to retry if a sibling moved the ref or
    still holds its lock. Other Git failures are thrown. -/
def writeRefCas (d : Dirs) (segs : List SegmentData) (foreign : List ForeignEntry)
    (expectedTip : Option String) : TlM (Option String) := do
  let commit ← buildCommit d segs foreign expectedTip.toList
  updateRefCas d commit expectedTip

/-! ## Remote transport primitives (ADR-0001 §5) — used by `Tl.Sync.Remote` -/

private def readConfig (d : Dirs) (args : List String) (key : String) :
    TlM (Option String) := do
  let op := s!"config '{key}'"
  let o ← gitRead d op (["config"] ++ args ++ [key])
  if o.exitCode == 0 then return some o.stdout
  if configUnset o.exitCode o.stderr then return none
  -- With multiple worktrees and no extension, a worktree config scope does
  -- not exist. Git reports this differently from an unset key.
  if args.head? == some "--worktree" && o.exitCode == 128 &&
      o.stderr.startsWith "fatal: --worktree cannot be used with multiple working trees unless the config" then
    return none
  throw (gitErr op o)

/-- Identity lookup stays bounded even if the project's timeout config is
    unavailable. The identity resolver can fall back to the OS identity. -/
def gitIdentityEmail (dir : Option String) : TlM (Option String) := do
  let atDir := dir.elim #[] (fun path => #["-C", path])
  let (code, out, err) ← liftSys (fun e => .mk' .internal
    s!"cannot read Git identity: {e} — check Git access or set TL_ACTOR")
    (runBounded { cmd := "git", args := atDir ++ #["config", "--get", "user.email"] }
      .empty localGitTimeoutMs)
  if configUnset code err then return none
  if code != 0 then
    throw (gitErr "config read for 'user.email'" { exitCode := code, stdout := "", stderr := err })
  let email ← liftSys (fun e => .mk' .internal
    s!"cannot decode Git identity: {e} — repair user.email or set TL_ACTOR")
    (IO.ofExcept (decodeGitStdout out))
  return some email.trimAscii.toString

/-- Run the fixed hostname lookup used by the actor fallback, with the same
    short deadline as local Git reads. The caller owns the fallback identity. -/
def hostnameOutput : IO (UInt32 × ByteArray × String) :=
  runBounded { cmd := "hostname" } .empty localGitTimeoutMs

/-- A `git config --get <key>` value, or `none` if unset. Read failures throw. -/
def gitConfig (d : Dirs) (key : String) : TlM (Option String) := do
  return (← readConfig d ["--get"] key).map (·.trimAscii.toString)

private def configValues (raw : Option String) : List String :=
  (raw.getD "").splitOn "\n" |>.filterMap (fun line =>
    let value := line.trimAscii.toString
    if value.isEmpty then none else some value)

/-- Set a local `git config <key> <value>`; returns whether it took. -/
def gitConfigSet (d : Dirs) (key value : String) : TlM Bool := do
  let o ← gitIO "config" (git d ["config", key, value])
  return o.exitCode == 0

/-- Every value of `key` at `scope` (`--global`/`--local`/`--worktree`), in
    config order — `[]` when unset there. Read failures throw. Reading a scope directly (not `--get` then
    `--show-origin`) attributes each value to its scope without ambiguity — the
    primitive `doctor` uses to tell a repo-controlled setting from one a global
    `~/.gitconfig` supplies (the HOME residual, ADR-0012/ADR-0014 T7).
    `--global` reads `$HOME/.gitconfig` — `XDG_CONFIG_HOME` is scrubbed, so the
    global scope is exactly the residual channel. `--get-all` keeps *all*
    values: `remote.<n>.pushurl` is multi-valued and git pushes to every one,
    so a global decoy pushurl added alongside a local one is a real extra push
    target a last-value read would miss. -/
def gitConfigScopedAll (d : Dirs) (scope key : String) : TlM (List String) := do
  return configValues (← readConfig d [scope, "--includes", "--get-all"] key)

/-- Is single-valued `key` (a remote selector or a URL, where git takes the
    last scope to set it) supplied by the *global* scope and not overridden by
    a *repository* scope — local or linked-worktree config? git precedence is
    worktree > local > global, so global-set with both repo scopes unset means
    the global value is what git uses. This is how `doctor` distinguishes a
    push-destination key the user set in their repo from one an inherited or
    hostile `HOME` injected (ADR-0012 Consequences / ADR-0014 T7). Worktree
    scope is consulted (`config.worktree`, a linked worktree's own config) so a
    worktree override is correctly treated as repo-controlled, never flagged. -/
def configFromGlobal (d : Dirs) (key : String) : TlM Bool := do
  let g ← gitConfigScopedAll d "--global" key
  let l ← gitConfigScopedAll d "--local" key
  let w ← gitConfigScopedAll d "--worktree" key
  return !g.isEmpty && l.isEmpty && w.isEmpty

/-- The git runtime floor (ADR-0006): `tl` shells out to git plumbing for the
    `refs/tl/log` transport and discovery, and requires git ≥ 2.29. -/
def gitFloor : Nat × Nat := (2, 29)

/-- Parse `git --version` output to `(major, minor)`. Scans every line for the
    `git version ` marker (so a prepended banner/warning line on stdout does not
    defeat it), tolerant of a build suffix (`git version 2.39.3 (Apple Git-145)`,
    `git version 2.45.2.windows.1`). `none` when no line carries the marker or its
    two leading components are not numeric. -/
def parseGitVersion (raw : String) : Option (Nat × Nat) := do
  let line ← (raw.splitOn "\n").find? (fun l => (l.splitOn "git version ").length ≥ 2)
  let rest ← (line.splitOn "git version ")[1]?
  let ver := (rest.trimAscii.toString.splitOn " ").head?.getD ""
  match ver.splitOn "." with
  | major :: minor :: _ =>
    match major.toNat?, minor.toNat? with
    | some mj, some mn => some (mj, mn)
    | _, _ => none
  | _ => none

/-- `v ≥ gitFloor` (major, then minor). -/
def gitMeetsFloor (v : Nat × Nat) : Bool :=
  gitFloor.1 < v.1 || (gitFloor.1 == v.1 && gitFloor.2 ≤ v.2)

/-- Run `git --version` (bounded) → `(major, minor)`, or `none` when git is absent
    on PATH or its output is unparseable. Needs no repo, so it takes no `Dirs`. -/
def gitVersion (timeoutMs : Nat := localGitTimeoutMs) : IO (Option (Nat × Nat)) := do
  match ← (runBounded { cmd := "git", args := #["--version"] } .empty timeoutMs).toBaseIO with
  | .ok (0, out, _) => return (String.fromUTF8? out).bind parseGitVersion
  | _ => return none

/-- The working-tree toplevel of the repository `d` binds to
    (`rev-parse --show-toplevel`), `none` outside any repo or where no
    working tree exists. Under the environment scrub this is git's own
    classification of the filesystem-discovered location — doctor compares
    it against the state root to report a split-brain placement. -/
def gitToplevel (d : Dirs) : TlM (Option String) := do
  let o ← gitRead d "worktree root" ["rev-parse", "--show-toplevel"]
  if o.exitCode == 0 then return some o.stdout.trimAscii.toString
  if outsideGitRepo o ||
      (o.exitCode == 128 && o.stderr.startsWith "fatal: this operation must be run in a work tree") then
    return none
  throw (gitErr "rev-parse --show-toplevel" o)

/-- True when `d` is inside a *linked* git worktree — its `--git-dir` differs
    from the shared `--git-common-dir`. This is exactly where auto-sync's local
    leg is free and cross-worktree sharing is the point (ADR-0016 §4); false in
    the main worktree or outside a repo. -/
def isLinkedWorktree (d : Dirs) : TlM Bool := do
  let some root ← gitToplevel d | return false
  let worktree := { d with base := root }
  let gd ← gitRead worktree "directory" ["rev-parse", "--git-dir"]
  let gcd ← gitRead worktree "common directory" ["rev-parse", "--git-common-dir"]
  if gd.exitCode != 0 then throw (gitErr "rev-parse --git-dir" gd)
  if gcd.exitCode != 0 then throw (gitErr "rev-parse --git-common-dir" gcd)
  let resolve (out : IO.Process.Output) :=
    IO.FS.realPath (System.FilePath.mk root / out.stdout.trimAscii.toString)
  return (← resolve gd) != (← resolve gcd)

/-- The current branch (`none` on a detached HEAD). -/
def currentBranch (d : Dirs) : TlM (Option String) := do
  let o ← gitRead d "branch" ["symbolic-ref", "--short", "-q", "HEAD"]
  if o.exitCode == 0 then return some o.stdout.trimAscii.toString
  if (o.exitCode == 1 && o.stderr.trimAscii.toString.isEmpty) || outsideGitRepo o then return none
  throw (gitErr "symbolic-ref HEAD" o)

/-- Does the named remote exist (has a configured URL)? -/
def remoteExists (d : Dirs) (remote : String) : TlM Bool :=
  return (← gitConfig d s!"remote.{remote}.url").isSome

/-- Every merged value of `key` across all scopes, in config order (no scope
    flag ⇒ the effective merged view git itself uses). `[]` when unset. -/
def gitConfigAll (d : Dirs) (key : String) : TlM (List String) := do
  return configValues (← readConfig d ["--get-all"] key)

/-- The URLs git will *actually push to* for `remote`, after applying every
    `url.<base>.insteadOf` / `url.<base>.pushInsteadOf` rewrite —
    `remote get-url --push --all` is exactly what `git push` resolves. The
    `--all` is load-bearing: `remote.<n>.pushurl` is multi-valued and git
    pushes to *every* value, so a rewrite (or an injection) that only moves a
    non-first push URL is invisible to a single-URL `get-url --push`. It
    expands the URLs and exits without contacting the remote, so this stays a
    local read (`doctor` calls it on the no-network path). Read failures throw,
    including if the configured remote disappears after resolution. A URL
    equal to the remote name can be a relative filesystem path and is kept.

    Compared element-wise against the *raw* configured push targets
    (`gitConfigAll remote.<n>.pushurl`, else `.url`), this is how `doctor`
    discloses the ADR-0012 `HOME` residual: a rewrite living in a git config
    `tl` cannot scrub still redirects a push, and a raw target that resolves to
    a different URL is exactly that redirect, visible without a network
    round-trip. -/
def effectivePushUrls (d : Dirs) (remote : String) : TlM (List String) := do
  let o ← gitRead d "push URLs" ["remote", "get-url", "--push", "--all", remote]
  if o.exitCode != 0 then throw (gitErr "remote get-url" o)
  return configValues (some o.stdout)

/-- Fetch into an invocation-private ref. `FETCH_HEAD` belongs to ordinary
    Git users too, so it is never read as transport evidence. The private ref
    is removed on success and failure; a captured OID supplies both the tree
    and merge parent. The fetch leaves ordinary FETCH_HEAD untouched.

    `afterFetch` forces concurrent ordinary fetches and nested syncs in tests;
    `entropy` covers unavailable/short entropy without probabilistic fixtures. -/
def fetchRemoteLog (d : Dirs) (remote : String)
    (afterFetch : TlM Unit := pure ())
    (entropy : UInt32 → IO ByteArray := Sys.entropy) :
    TlM (Option String × List SegmentData × List ForeignEntry) := do
  let ls ← run d "ls-remote" ["ls-remote", remote, "refs/tl/log"] (remote := true)
  unless (ls.splitOn "\n").any (·.endsWith "\trefs/tl/log") do return (none, [], [])
  let bytes ← liftSys (fun e => .mk' .internal
    s!"cannot allocate a private fetch ref: {e} — restore OS entropy and retry `tl sync`") (entropy 16)
  unless bytes.size == 16 do
    throw (.mk' .internal "cannot allocate a private fetch ref: short entropy read — retry `tl sync` and report this if it persists")
  let scratch := "refs/tl/incoming/" ++ Tl.Format.toCrockford (Sys.natOfBytesBE bytes) 26
  let fetch : TlM _ := do
    -- Empty refmap prevents configured tracking refspecs from moving the
    -- local task-log ref as a side effect of this fetch.
    let _ ← run d "fetch" ["fetch", "--no-tags", "--no-write-fetch-head", "--refmap=", remote,
      s!"refs/tl/log:{scratch}"] (remote := true)
    afterFetch
    let some pinned ← pinRef d scratch
      | throw (.mk' .internal "the private fetched ref disappeared — retry `tl sync`; another process may be modifying internal refs")
    let (segs, foreign) ← readPinnedEntries d pinned (allowLazyFetch := true)
    return (some pinned.oid, segs, foreign)
  -- Capture both layers of failure so cleanup always runs and its diagnostic
  -- can accompany the primary error, including when Git could not be spawned.
  let attempt {α : Type} (action : TlM α) : BaseIO (Except Tl.Error α) := do
    match ← action.run.toBaseIO with
    | .ok result => return result
    | .error e => return .error (.mk' .internal s!"Git I/O failed: {e} — check Git and repository access, then retry sync")
  let fetched ← attempt fetch
  let cleaned ← attempt (run d "update-ref" ["update-ref", "-d", scratch])
  if let .error cleanup := cleaned then
    let advice := s!"scratch ref cleanup failed: {cleanup.message}. After resolving the cleanup error, run `git update-ref -d {scratch}` in this repository"
    match fetched with
    | .error primary => throw { primary with message := s!"{primary.message}. {advice}" }
    | .ok _ => throw { cleanup with message := advice }
  MonadExcept.ofExcept fetched

/-- Build the merge commit (tree = `segs` plus the carried-unknown `foreign`
    entries, parents = `parents`) and compare-and-set the local `refs/tl/log`
    to it against `expectedLocalTip`. Returns the oid, or `none` if a
    concurrent local writer moved the ref or holds its lock (the caller retries). -/
def writeRefMergeCas (d : Dirs) (segs : List SegmentData) (foreign : List ForeignEntry)
    (parents : List String) (expectedLocalTip : Option String) : TlM (Option String) := do
  let commit ← buildCommit d segs foreign parents
  updateRefCas d commit expectedLocalTip

/-- Push `commit` to the remote's `refs/tl/log`. Returns `true` on success,
    `false` only on a genuine non-fast-forward race (the caller re-fetches and
    retries — ADR-0001 §5). Classification uses `--porcelain`'s machine-readable
    status (`(non-fast-forward)` / `(fetch first)`), not a loose stderr scan: a
    hook/policy decline, a permission denial, or a transport failure is a real
    error thrown with its reason — never retried into a misleading push-rejected.
    Pushing the explicit oid (`<commit>:refs/tl/log`) rather than the ref name
    sends exactly what was just written, immune to a concurrent local move. -/
def pushRefLog (d : Dirs) (remote : String) (commit : String) : TlM Bool := do
  let o ← gitIO "push" (git d ["push", "--porcelain", remote, s!"{commit}:refs/tl/log"]
            (remote := true))
  if o.exitCode == 0 then return true
  -- --porcelain writes per-ref status to stdout; only these two reasons are the
  -- retryable race (a hook decline reads "(... hook declined)", an auth/transport
  -- failure has no porcelain status line at all)
  let status := o.stdout
  let rejected := (status.splitOn "\n").any fun line =>
    match line.splitOn "\t" with
    | ["!", refs, reason] =>
      refs.endsWith ":refs/tl/log" &&
        (reason == "[rejected] (non-fast-forward)" || reason == "[rejected] (fetch first)")
    | _ => false
  if rejected then
    return false
  else throw (.mk' .internal
    s!"git push to '{remote}' failed (exit {o.exitCode}): {gitDiagnostic (status ++ "\n" ++ o.stderr)} — check remote access and any server-side hooks, then retry `tl sync`")

end Tl.Sync
