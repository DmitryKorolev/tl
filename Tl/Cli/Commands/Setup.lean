/- Project initialization and bulk import. -/
import Tl.Cli.Commands.Shared
import Tl.Cli.Init
import Tl.Import.Bulk

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

/-- The committed discovery pointer (ADR-0011 §3): the one line an agent file
    carries so any harness surfaces `tl` with zero config. -/
def discoveryPointer : String :=
  "task state lives in `tl` (a git-native tracker) — run `tl ready --json` for what to work on and `tl doctor` for health; load the tl skill or `tl help --json` for how to drive it."

/-- The gitignored `.tl/README.md` primer (ADR-0011 §3) for anyone who opens
    `.tl/` directly. -/
def readmePrimer : String :=
  "# tl — task tracker\n\n" ++
  "This directory holds tl's task state for the project. It is gitignored and\n" ++
  "managed by tl — do not edit it by hand. State is an append-only op log under\n" ++
  "`log/`; every read is a fold over it.\n\n" ++
  "  tl ready                 what to work on now (ranked, unblocked)\n" ++
  "  tl claim <id>            take a ready item\n" ++
  "  tl close <id> --as done  finish it\n" ++
  "  tl why <id>              why something is blocked\n" ++
  "  tl sync                  share: publish + absorb via the refs/tl/log git ref\n" ++
  "  tl sync --local          share with sibling worktrees without contacting a remote\n" ++
  "  tl doctor                project health\n" ++
  "  tl help                  all commands (tl help --json for the grammar)\n\n" ++
  "Sharing modes: state initialized outside a Git repository stays in that\n" ++
  "directory until it becomes a Git repo. Use `tl sync --local` to share\n" ++
  "with sibling worktrees or `tl sync` to also sync with a configured remote.\n" ++
  "A stealth project (marker file `local/stealth` in this\n" ++
  "directory) never shares; to convert it, delete that marker and run `tl sync`\n" ++
  "— nothing migrates: log format, ids, and history are unchanged.\n"

/-- Where `init`/`import` place state (ADR-0001 §4, ADR-0012): the `--dir`/`TL_DIR`
    override wins; else the enclosing repo's toplevel; outside any repo, the cwd
    (with a local-only note). The placement walk honors the same boundaries as
    discovery: a `GIT_CEILING_DIRECTORIES` entry stops the search (repo-less
    placement, with a note), and a bare-gitdir layout refuses with a teaching
    usage error — a bare repository has no working tree to hold `.tl` state
    (`--dir` remains the deliberate escape hatch: an explicit target is never
    walked or refused). Shared by `cmdInit` and `cmdImport`'s implicit init. -/
def initTarget (dirOverride : Option String) : TlM (System.FilePath × List String) := do
  let override : Option String ← match dirOverride with
    | some p => pure (some p)
    | none => liftSys (fun e => .mk' .internal s!"environment read failed: {e}") (IO.getEnv "TL_DIR")
  match override with
  | some p => pure (System.FilePath.mk p, [])
  | none =>
    let cwd ← liftSys (fun e => .mk' .internal s!"{e}") IO.currentDir
    let ceilingList ← ceilingDirs
    -- `.ok` = repo toplevel found; `.error note` = no repo (the note explains
    -- why when a ceiling stopped the search early). Like discovery, ceilings
    -- bound the ascent only — the starting directory is always examined
    -- (git semantics, ADR-0012).
    let rec findRoot (dir : System.FilePath) (fuel : Nat) (atStart : Bool) :
        TlM (Except (List String) System.FilePath) := do
      match fuel with
      | 0 => return .error []
      | fuel + 1 =>
        if !atStart && ceilingList.contains dir.toString then
          return .error [s!"GIT_CEILING_DIRECTORIES stopped the repository search at {dir}"]
        if ← liftSys (fun e => .mk' .internal s!"{e}") (hasGitBoundary dir) then
          return .ok dir
        else if ← liftSys (fun e => .mk' .internal s!"{e}") (isGitDirLayout dir) then
          throw (.mk' .usage
            s!"cannot initialize tl in a git repository directory ({dir}): a bare repository has no working tree for .tl state — run `tl init` in a worktree or clone of it, or pass --dir to place state at an explicit directory; a bare repository still works as a sync remote")
        else
          match dir.parent with
          | some p => if p == dir then return .error [] else findRoot p fuel false
          | none => return .error []
    match ← findRoot cwd 256 true with
    | .ok root => pure (root / ".tl", [])
    | .error ceilingNote => pure (cwd / ".tl", ceilingNote ++
        ["not inside a git repository — state stays local-only until used under a git repo with a remote"])

def cmdInit (dirOverride : Option String) (stealth : Bool) : TlM CmdOut := do
  let (target, note) ← initTarget dirOverride
  let created ← initAt target stealth
  let dirs := Dirs.ofStatePath target.toString
  let replica ← loadReplica dirs
  -- stealth (ADR-0001 §7): mark at *creation* so sharing stays disabled. The mode
  -- is fixed at creation — `--stealth` does not retroactively convert an existing
  -- repo, and a plain re-init never un-stealths. `stealthy` is the resulting state.
  let stealthy ← isStealth dirs
  let stealthNote : List String :=
    if stealthy then
      [s!"stealth: task state is local-only and never shared — `tl sync` is disabled and auto-sync stays off; to start sharing later, remove `{dirs.stealthDisplayPath}` and run `tl sync`"]
    else if stealth then
      ["--stealth ignored: already initialized and not stealth — the sharing mode is fixed at creation"]
    else []
  -- auto-sync default (ADR-0021 §5 / ADR-0016 §4): ON for a linked worktree,
  -- opt-in elsewhere, never overriding an existing knob. Stealth never auto-syncs.
  let autosyncNote ← if stealthy then pure [] else Tl.Sync.autoSyncInitDefault dirs
  -- write/refresh the gitignored primer (ADR-0011 §3), through the no-follow
  -- shim like every other .tl write
  writePrimer dirs readmePrimer
  -- the committed discovery pointer: suggest adding it to a root agent file;
  -- never auto-edit the user's committed files (no-surprise ethos — ADR-0011
  -- §3, decision: print, do not write; create no file when none exists). Stealth
  -- never offers it — a committed breadcrumb is the one thing stealth must avoid.
  let pointerNote : List String ← if stealthy then pure [] else do
    let rootDir := target.parent.getD (System.FilePath.mk ".")
    let mut existing : List String := []
    for f in ["AGENTS.md", "CLAUDE.md", "GEMINI.md"] do
      if ← liftSys (fun e => .mk' .internal s!"{e}") (rootDir / f).pathExists then
        existing := existing ++ [f]
    if existing.isEmpty then
      pure ["to make tl discoverable to agents, add this line to a root agent file (e.g. AGENTS.md):", discoveryPointer]
    else
      pure [s!"to make tl discoverable, add this line to {String.intercalate " / " existing} if not already present:", discoveryPointer]
  let data := Json.mkObj
    [("root", Json.str target.toString),
     ("replica", (replica.map (·.id)).elim Json.null Json.str),
     ("created", Json.bool created.isSome),
     ("stealth", Json.bool stealthy)]
  let human := match created with
    | some r => s!"Initialized tl in {target} (replica {r.id})" ++ (if stealthy then " — stealth (local-only)" else "")
    | none => s!"{target} already initialized — nothing to do (idempotent)"
  -- git runtime floor (ADR-0006): warn at setup if a present git is below 2.29, so
  -- the prerequisite is caught now rather than as a cryptic plumbing failure. git
  -- absent ⇒ no note: init can create local-only state outside any repo.
  -- a git read error must never fail init (it can create local-only state outside
  -- any repo) — fold to no note, like the git-absent case
  let gitFloorNote ← (try
      liftSys (fun e => .mk' .internal s!"{e}") (do
        match ← Tl.Sync.gitVersion with
        | some v => if Tl.Sync.gitMeetsFloor v then pure ([] : List String)
                    else pure [s!"git {v.1}.{v.2} is below the required floor git ≥ 2.29 — tl's git plumbing may fail cryptically; upgrade git"]
        | none => pure [])
    catch _ => pure ([] : List String))
  return { data, human, notes := note ++ stealthNote ++ pointerNote ++ autosyncNote ++ gitFloorNote }

/-- Read one inventory of regular JSONL files. Budget the bytes from the
    open descriptors, including data added after the directory was listed. -/
def readImportLines (path : String) (limit : Option Nat := none)
    (beforeRead : IO Unit := pure ()) : TlM (List (String × String)) := do
  let fp := System.FilePath.mk path
  let md ← liftSys (fun e => .mk' .notFound s!"cannot read import path '{path}': {e}") fp.symlinkMetadata
  let files ← if md.type == .dir then do
      let entries ← liftSys (mapSysError path) fp.readDir
      pure ((entries.toList.filter (·.fileName.endsWith ".jsonl")).map (·.path)
        |>.mergeSort (fun a b => a.toString ≤ b.toString))
    else pure [fp]
  liftM beforeRead
  let mut total := 0
  let mut content := []
  for file in files do
    let openError := fun e => match Sys.errnoOf e with
      | some "EINVAL" | some "ELOOP" =>
        .mk' .unsafePath s!"import requires regular files — replace {file} with a regular JSONL file"
      | _ => mapSysError file.toString e
    let fd ← liftSys openError (Sys.openImport file.toString)
    let (data, size) ← try
        let mut bytes := ByteArray.empty
        let mut used := total
        repeat
          let count := (limit.map (fun cap => min 65536 (cap - used + 1))).getD 65536
          let chunk ← liftSys (mapSysError file.toString) (Sys.readImport fd count.toUInt32)
          if chunk.isEmpty then break
          used := used + chunk.size
          if limit.any (used > ·) then
            throw (.mk' .forceRequired s!"import input exceeds the {limit.getD 0}-byte bound — pass --allow-large, or raise --max <bytes>, for a trusted local migration")
          bytes := bytes ++ chunk
        pure (bytes, used)
      finally
        liftSys (mapSysError file.toString) (Sys.close fd)
    total := size
    let some input := String.fromUTF8? data
      | throw (.mk' .malformedLine s!"import file {file} is not UTF-8 — convert it to UTF-8 and retry")
    content := ((file.fileName).getD file.toString, input) :: content
  return content.reverse.flatMap (fun (f, c) =>
    (c.splitOn "\n").filterMap (fun l => if l.trimAscii.toString.isEmpty then none else some (f, l)))

/-- Whether the repo already holds task state: any non-empty local segment, or a
    present `refs/tl/log` (the `--force` gate's "non-empty op-log", ADR-0005). The
    ref check is best-effort — outside a git repo it is simply absent. -/
def logIsNonEmpty (d : Dirs) : TlM Bool := do
  let (segs, _) ← readSegments d
  if segs.any (fun s => s.bytes.size > 0) then return true
  match ← ((Tl.Sync.refTip d).run.toBaseIO : IO _) with
  | .ok (.ok (some _)) => return true
  | _ => return false

/-- `tl import <path>` (ADR-0005): parse tl's bulk-import format into a
    deterministic seed op-log under an import replica. Implicit-inits a fresh
    repo; refuses a non-empty log without `--force`; bounds the input size unless
    `--allow-large`/`--max`. Both gates are separate — neither flag bypasses the
    other (ADR-0014 T6). Every clamp, skipped edge, and fallback time is disclosed. -/
def cmdImport (dirOverride : Option String) (path : String) (sourceTagArg : Option String)
    (force allowLarge : Bool) (maxArg : Option Nat) : TlM CmdOut := do
  let some tag := Tl.Import.SourceTag.parse? (sourceTagArg.getD "import")
    | throw (.mk' .usage "choose a --source tag without a colon; source record IDs may contain colons")
  let opts : Tl.Import.ImportOptions :=
    { sourceTag := tag, force, allowLarge, maxBytes := maxArg.getD 5000000 }
  let fileLines ← readImportLines path (if allowLarge then none else some opts.maxBytes)
  -- parse every line; fail-closed on a malformed line or a duplicate source id.
  -- `seen` is a set (O(1)); buildSeed re-sorts, so the cons order is irrelevant.
  let mut records : List (String × Tl.Import.ImportRecord) := []
  let mut parseDisc : List String := []
  let mut seen : Std.HashSet String := ∅
  for (f, line) in fileLines do
    -- per-line size gate BEFORE parsing, so a pathological line cannot drive the
    -- JSON parser unbounded (ADR-0005 granular bounds); shares the --allow-large arm
    if line.utf8ByteSize > Tl.Import.Bounds.rawLineBytes && !allowLarge then
      throw (.mk' .forceRequired s!"import line in {f} is {line.utf8ByteSize} bytes, over the {Tl.Import.Bounds.rawLineBytes}-byte per-line bound — one record should not be this large; split the source, or pass --allow-large for a trusted migration")
    let (r, dsc) ← MonadExcept.ofExcept (Tl.Import.parseRecord line)
    if seen.contains r.sourceId then
      throw (.mk' .malformedLine s!"import has two records with id '{r.sourceId}' — source ids map 1:1 to a tl id, so they must be unique")
    seen := seen.insert r.sourceId
    records := (f, r) :: records
    parseDisc := parseDisc ++ dsc
  -- granular resource bounds + the derived-seed bound (ADR-0005): adjudicated on
  -- the pure records/seed BEFORE any `.tl/` is created, so a bounds refusal never
  -- leaves a freshly-initialized repo behind
  let boundsDisc ← MonadExcept.ofExcept (Tl.Import.checkBounds opts records)
  let result0 := Tl.Import.buildSeed opts records parseDisc
  let seedDisc ← MonadExcept.ofExcept (Tl.Import.checkSeedSize opts result0)
  let result := { result0 with disclosures := result0.disclosures ++ boundsDisc ++ seedDisc }
  -- resolve the target + implicit init (the documented exception to no-auto-init)
  let (target, initNotes) ← initTarget dirOverride
  let d := Dirs.ofStatePath target.toString
  let refuse := Tl.Error.mk' .forceRequired "this repo already holds task state (a local segment or refs/tl/log) — `import` refuses to double-seed; pass --force to append the import as a fresh seed"
  -- Check a pre-existing shared log before minting the first local replica.
  -- The check under both locks still arbitrates concurrent imports.
  unless force || (← target.pathExists) do
    if ← logIsNonEmpty d then throw refuse
  let _ ← initAt target
  let bytes := String.join (result.lines.map (· ++ "\n"))
  withStoreLock d .refresh fun refresh =>
    withStoreLock d .mutation fun mutation => do
      if !force && (← logIsNonEmpty d) then
        throw refuse
      Tl.Sync.installSeedSegment d refresh mutation result.segmentReplica bytes.toUTF8
  let notes := result.disclosures ++ initNotes
  let data := Json.mkObj
    [("issues", jnum result.issueCount), ("ops", jnum result.opCount),
     ("replica", Json.str result.segmentReplica), ("source", Json.str opts.sourceTag),
     ("disclosures", Json.arr (result.disclosures.map (Json.str ∘ sanitizeSingle)).toArray)]
  return { data
           human := s!"Imported {result.issueCount} issue(s), {result.opCount} ops, under source '{sanitizeSingle opts.sourceTag}'"
                    ++ (if result.disclosures.isEmpty then "" else s!" ({result.disclosures.length} disclosure(s))")
           notes := notes.map sanitizeSingle }

end Tl.Cli
