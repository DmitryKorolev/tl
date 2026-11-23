/-
Subprocess interruption and contention tests. The test worker observes native
storage or lock boundaries while driving the shipped CLI entry point. Fresh
processes and decoded log bytes check the outcome independently of the echo.
-/
import Tl.Cli.Main
import Tests.Harness
import Tests.JsonUtil

namespace Tl.Tests

open Lean (Json)
open Tl.Store

private def crashExit : UInt32 := 86

def crashProbeEnv : String := "TL_TEST_CRASH_PROBE"

@[extern "tl_test_arm_crash"]
private opaque armCrash (kind : UInt8) (path : @&String) : IO Bool

def runCrashProbe (kind path : String) (args : List String) : IO UInt32 := do
  let operation ← match kind with
    | "append" => pure Sys.StorageWrite.append
    | "replace" => pure Sys.StorageWrite.replace
    | _ => throw (IO.userError "choose append or replace for the storage checkpoint")
  unless ← armCrash operation.code path do
    throw (IO.userError "give a nonempty relative path for the storage checkpoint")
  Tl.Cli.run args

private def binary (worker : Bool := false) : IO String := do
  let name := if worker then "tltestWorker" else "tl"
  return ((← IO.currentDir) / ".lake" / "build" / "bin" / name).toString

private def cli (args : List String) : IO IO.Process.Output := do
  IO.Process.output { cmd := ← binary, args := args.toArray }

private def interrupted (kind path : String) (args : List String) : IO IO.Process.Output := do
  IO.Process.output {
    cmd := ← binary true
    args := (["--crash-probe", kind, path] ++ args).toArray
    env := #[(crashProbeEnv, some "1")] }

private def jsonOut (out : IO.Process.Output) : Option Json :=
  (Json.parse out.stdout).toOption

private def successfulData (out : IO.Process.Output) : Option Json :=
  if out.exitCode == 0 then (jsonOut out).bind (jGet · "data") else none

private def requireData (args : List String) : IO Json := do
  let out ← cli args
  let some data := successfulData out
    | throw (IO.userError s!"fixture command {args} failed: {out.stdout}{out.stderr}")
  return data

private def newIssue (title : String) (args : List String) : IO String := do
  let data ← requireData (["create", title] ++ args)
  let some id := jStr data "id"
    | throw (IO.userError "fixture create returned no id")
  return id

private def clipped (out : IO.Process.Output) : String :=
  s!"exit {out.exitCode}, stdout {out.stdout}, stderr {out.stderr}"

def dependencyCrashTests : IO (List Outcome) := do
  let mut rows := []
  for verb in ["add", "remove"] do
    for point in [Sys.StorageWrite.append, .replace] do
      let root ← IO.FS.createTempDir
      try
        let path := root / ".tl"
        let dirs := Dirs.ofStatePath path.toString
        let args := ["--dir", path.toString, "--json"]
        let mutArgs := args ++ ["--actor", "crash-fixture"]
        let init ← requireData (["init"] ++ args)
        let some replica := jStr init "replica"
          | throw (IO.userError "fixture init returned no replica")
        let a ← newIssue "dependent" mutArgs
        let b ← newIssue "blocker" mutArgs
        let command := ["dep", verb, a, b] ++ mutArgs
        let adding := verb == "add"
        if !adding then
          let _ ← requireData (["dep", "add", a, b] ++ mutArgs)
        let seg := dirs.relSegment replica
        let oldSegment ← IO.FS.readBinFile (dirs.absOf seg)
        let oldClock ← IO.FS.readFile (dirs.absOf dirs.relClock)
        let (operation, target) := match point with
          | .append => ("append", seg)
          | .replace => ("replace", dirs.relClock)
        let stopped ← interrupted operation target command
        let landed ← IO.FS.readBinFile (dirs.absOf seg)
        let clockAtStop ← IO.FS.readFile (dirs.absOf dirs.relClock)
        let retry ← cli command
        let shown ← requireData (["show", a] ++ args)
        let hasEdge := (jArr shown "dependencies").any fun item =>
          jStr item "type" == some "blocks" && jStr item "from" == some b && jStr item "to" == some a
        let finalSegment ← IO.FS.readBinFile (dirs.absOf seg)
        let finalClock ← IO.FS.readFile (dirs.absOf dirs.relClock)
        let clockOK := match point with
          | .append => clockAtStop == oldClock
          | .replace => oldClock < clockAtStop
        let noOp := (successfulData retry).any fun data =>
          jStr data "from" == some b && jStr data "to" == some a && jStr data "status" == some "noop"
        let planned := if adding then "added" else "removed"
        let tag := s!"dep {verb} after {operation} checkpoint"
        rows := rows ++ [
          check s!"{tag} interrupts the {planned} command before acknowledgment"
            (stopped.exitCode == crashExit && stopped.stdout.isEmpty) (clipped stopped),
          check s!"{tag} leaves one new complete record and the expected clock"
            (landed.extract 0 oldSegment.size == oldSegment &&
              (Tl.Store.completeLines landed).length == (Tl.Store.completeLines oldSegment).length + 1 &&
              clockOK) s!"clock {oldClock} → {clockAtStop}",
          check s!"{tag} retry reports noop for the original edge"
            noOp (clipped retry),
          check s!"{tag} retry preserves durable bytes and the folded outcome"
            (finalSegment == landed && finalClock == clockAtStop && hasEdge == adding) shown.compress]
      finally
        IO.FS.removeDirAll root
  return rows

private def requiredString (data : Json) (key : String) : IO String := do
  let some value := jStr data key
    | throw (IO.userError s!"fixture returned no {key}: {data.compress}")
  return value

private def readFileIfPresent (path : System.FilePath) : IO (Option String) := do
  if ← path.pathExists then some <$> IO.FS.readFile path else pure none

def importCrashTests : IO (List Outcome) := do
  let root ← IO.FS.createTempDir
  try
    let input := root / "source.jsonl"
    IO.FS.writeFile input "{\"id\":\"a\",\"title\":\"imported\",\"labels\":[\"example\"]}\n"
    let runArgs (dir : System.FilePath) := ["--dir", dir.toString, "--json"]
    let importArgs (dir : System.FilePath) := ["import", input.toString] ++ runArgs dir
    let baseline := root / "uninterrupted"
    let baselineReport ← requireData (importArgs baseline)
    let seed ← requiredString baselineReport "replica"
    let baselineDirs := Dirs.ofStatePath baseline.toString
    let expected ← IO.FS.readBinFile (baselineDirs.absOf (baselineDirs.relSegment seed))
    let expectedList ← requireData (["list", "--all"] ++ runArgs baseline)
    let mut rows := []
    for name in ["ignore", "clock", "replica", "seed replace", "seed append"] do
      let dir := root / name
      let d := Dirs.ofStatePath dir.toString
      let seedRel := d.relSegment seed
      let append := name == "seed append"
      let target := match name with
        | "ignore" => d.tlRel ++ "/.gitignore"
        | "clock" => d.relClock
        | "replica" => d.relReplica
        | _ => seedRel
      if append then
        let _ ← requireData (["init"] ++ runArgs dir)
        IO.FS.createDirAll d.logPath
        IO.FS.writeBinFile (d.absOf seedRel) (joinLines ((completeLines expected).take 1))
      let stopped ← interrupted (if append then "append" else "replace") target
        (importArgs dir ++ if append then ["--force"] else [])
      let ignoreAtStop ← readFileIfPresent (d.absOf (d.tlRel ++ "/.gitignore"))
      let clockAtStop ← readFileIfPresent (d.absOf d.relClock)
      let replicaAtStop ← readFileIfPresent (d.absOf d.relReplica)
      let seedAtStop ← (readSegment d seed).run
      let committed := name == "seed replace" || append
      rows := rows ++ [
        check s!"import {name}: interruption leaves the expected committed files"
          (stopped.exitCode == crashExit && stopped.stdout.isEmpty && ignoreAtStop == some "*\n" &&
            (clockAtStop.isSome == (name != "ignore")) &&
            (replicaAtStop.isSome == (committed || name == "replica")) &&
            (match seedAtStop with
              | .ok bytes => bytes == (if committed then expected else ByteArray.empty)
              | .error _ => false)) (clipped stopped)]
      let retry ← cli (importArgs dir)
      if committed then
        let err := (jsonOut retry).bind (jGet · "error")
        rows := rows ++ [check s!"import {name}: ordinary retry teaches the force override"
          (retry.exitCode != 0 && err.bind (jStr · "code") == some "force-required" &&
            (err.bind (jStr · "message")).any (·.contains "--force")) (clipped retry)]
        let _ ← requireData (importArgs dir ++ ["--force"])
      else
        rows := rows ++ [check s!"import {name}: ordinary retry completes the import"
          ((successfulData retry).any (fun data => jStr data "replica" == some seed)) (clipped retry)]
      let final ← IO.FS.readBinFile (d.absOf seedRel)
      let finalList ← requireData (["list", "--all"] ++ runArgs dir)
      let finalReplica ← readFileIfPresent (d.absOf d.relReplica)
      let comparable (j : Json) := jArr j "items"
      rows := rows ++ [check s!"import {name}: retry converges to the uninterrupted seed"
        (final == expected && comparable finalList == comparable expectedList &&
          replicaAtStop.all (fun id => finalReplica == some id))]
    return rows
  finally
    IO.FS.removeDirAll root

def initCrashTests : IO (List Outcome) := do
  let root ← IO.FS.createTempDir
  try
    let mut rows := []
    for stage in ["ignore", "stealth", "clock", "replica", "primer"] do
      let dir := root / stage
      let d := Dirs.ofStatePath dir.toString
      let args := ["--dir", dir.toString, "--json"]
      let target := match stage with
        | "ignore" => d.tlRel ++ "/.gitignore"
        | "stealth" => d.relStealth
        | "clock" => d.relClock
        | "replica" => d.relReplica
        | _ => d.tlRel ++ "/README.md"
      let stopped ← interrupted "replace" target (["init", "--stealth"] ++ args)
      let hadReplica ← readFileIfPresent (d.absOf d.relReplica)
      let hadClock ← readFileIfPresent (d.absOf d.relClock)
      let hadStealth ← readFileIfPresent (d.absOf d.relStealth)
      let hadPrimer ← (d.absOf (d.tlRel ++ "/README.md")).pathExists
      let ignore ← readFileIfPresent (d.absOf (d.tlRel ++ "/.gitignore"))
      let retry ← requireData (["init"] ++ (if stage == "ignore" then ["--stealth"] else []) ++ args)
      let replica ← requiredString retry "replica"
      let verify ← requireData (["init"] ++ args)
      let refused ← cli (["sync"] ++ args)
      rows := rows ++ [
        check s!"init {stage}: the interruption leaves exactly the expected prefix"
          (stopped.exitCode == crashExit && stopped.stdout.isEmpty && ignore == some "*\n" &&
            hadStealth.isSome == (stage != "ignore") &&
            hadClock.isSome == (["clock", "replica", "primer"].contains stage) &&
            hadReplica.isSome == (["replica", "primer"].contains stage) &&
            hadPrimer == (stage == "primer")) (clipped stopped),
        check s!"init {stage}: retry completes the same stealth identity"
          (hadReplica.all (fun before => before == replica ++ "\n") &&
            jGet retry "created" == some (Json.bool hadReplica.isNone) &&
            jStr verify "replica" == some replica && jGet verify "stealth" == some (Json.bool true) &&
            ((jsonOut refused).bind (jGet · "error")).any
              (fun err => jStr err "code" == some "stealth-mode")) verify.compress]
    -- A copied store starts without its local replica. A stop after first mint
    -- must leave the new identity in place before the create's first append.
    let dir := root / "copied"
    let d := Dirs.ofStatePath dir.toString
    let args := ["--dir", dir.toString, "--json"]
    let _ ← requireData (["init", "--stealth"] ++ args)
    let _ ← newIssue "existing task" (args ++ ["--actor", "crash-fixture"])
    let original ← IO.FS.readFile (d.absOf d.relReplica)
    IO.FS.removeFile (d.absOf d.relReplica)
    let create := ["create", "after interrupted mint"] ++ args ++ ["--actor", "crash-fixture"]
    let stopped ← interrupted "replace" d.relReplica create
    let minted ← IO.FS.readFile (d.absOf d.relReplica)
    let mintedId := minted.trimAscii.toString
    let segment := d.absOf (d.relSegment mintedId)
    let before ← segment.pathExists
    let created ← requireData create
    let after ← IO.FS.readFile (d.absOf d.relReplica)
    let listed ← requireData (["list", "--all"] ++ args)
    return rows ++ [
      check "first-write interruption mints one new replica before appending a create"
        (stopped.exitCode == crashExit && minted != original && !before) (clipped stopped),
      check "retry reuses the mint, appends once, and preserves the copied task"
        (minted == after && (completeLines (← IO.FS.readBinFile segment)).length == 1 &&
          (jArr listed "items").length == 2 &&
          ((jGet created "provenance").bind (jStr · "replica")) == some mintedId) listed.compress]
  finally
    IO.FS.removeDirAll root

private def requireStore (work : TlM α) : IO α := do
  match ← work.run with
  | .ok result => return result
  | .error err => throw (IO.userError err.message)

def lockProbeEnv : String := "TL_TEST_LOCK_PROBE"

@[extern "tl_test_arm_lock_notice"]
private opaque armLockNotice : IO Unit

def runLockProbe (args : List String) : IO UInt32 := do
  armLockNotice
  Tl.Cli.run args

def parentContentionTests : IO (List Outcome) := do
  let root ← IO.FS.createTempDir
  try
    let path := root / ".tl"
    let dirs := Dirs.ofStatePath path.toString
    let args := ["--dir", path.toString, "--json"]
    let mutArgs := args ++ ["--actor", "reparent-fixture"]
    let init ← requireData (["init", "--stealth"] ++ args)
    let replica ← requiredString init "replica"
    let child ← newIssue "child" mutArgs
    let a ← newIssue "first candidate" mutArgs
    let b ← newIssue "second candidate" mutArgs
    let other ← newIssue "other child" (mutArgs ++ ["--parent", a])
    let segment := dirs.absOf (dirs.relSegment replica)
    let before ← IO.FS.readBinFile segment
    let start parent := do
      IO.Process.spawn {
        cmd := ← binary true
        args := (["--lock-probe", "parent", "set", child, parent] ++ mutArgs).toArray
        env := #[(lockProbeEnv, some "1")]
        stdout := .piped
        stderr := .piped }
    -- Both callers must reach an actual failed flock before either can write.
    -- With a pre-lock budget both would already have read the parentless child.
    let (writerA, writerB, noticeA, noticeB) ← requireStore <|
      withStoreLock dirs .mutation fun _ => do
        let writerA ← start a
        let writerB ← start b
        let noticeA ← writerA.stderr.getLine
        let noticeB ← writerB.stderr.getLine
        return (writerA, writerB, noticeA, noticeB)
    let collect (writer : IO.Process.Child { stdout := .piped, stderr := .piped }) :
        IO IO.Process.Output := do
      let stdout ← writer.stdout.readToEnd
      let stderr ← writer.stderr.readToEnd
      return { exitCode := ← writer.wait, stdout, stderr }
    let outA ← collect writerA
    let outB ← collect writerB
    let oneReplaced (out : IO.Process.Output) (target : String) (replaced : List String) :=
      (successfulData out).any fun data =>
        jStr data "id" == some child && jStr data "parent" == some target &&
        ((jGet data "reparent").any fun reparent =>
          jStr reparent "status" == some "set" &&
          jArr reparent "replaced" == replaced.map Json.str)
    let after ← IO.FS.readBinFile segment
    let lines := (completeLines after).drop (completeLines before).length
    let records := lines.mapM (decodeOwnedLine replica)
    let order := match records with
      | .ok [first, middle, last] =>
        match first.op, middle.op, last.op with
        | .depAdd (firstParent, firstChild, .Parent),
          .depRemove (oldParent, oldChild, .Parent) observed,
          .depAdd (lastParent, lastChild, .Parent) =>
          let display := Tl.Format.displayId
          let firstId := display firstParent
          let lastId := display lastParent
          if [firstId, lastId] == [a, b] || [firstId, lastId] == [b, a] then
            if firstParent == oldParent && [firstChild, oldChild, lastChild].all (fun id =>
                display id == child) && decide (first.stamp ∈ observed) &&
                first.stamp.hlc < middle.stamp.hlc && middle.stamp.hlc < last.stamp.hlc then
              some (firstId, lastId)
            else none
          else none
        | _, _, _ => none
      | _ => none
    let loaded ← requireStore (readState dirs false)
    let parentsOf id := match Tl.Cli.resolveToken loaded.state id with
      | .ok resolved => (loaded.state.parentsOf resolved).map Tl.Format.displayId
      | .error _ => []
    let retry ← order.mapM fun (_, last) => do
      let clockPath := dirs.absOf dirs.relClock
      let clock ← IO.FS.readFile clockPath
      let out ← cli (["parent", "set", child, last] ++ mutArgs)
      let finalSegment ← IO.FS.readBinFile segment
      let finalClock ← IO.FS.readFile clockPath
      return (successfulData out).any (fun data =>
        (jGet data "reparent").any fun reparent =>
          jStr reparent "status" == some "noop" && (jArr reparent "replaced").isEmpty) &&
        finalSegment == after && finalClock == clock
    let notice := "test worker reached a busy lock\n"
    return [
      check "both parent writers reached the held mutation lock"
        (noticeA == notice && noticeB == notice) s!"{noticeA}{noticeB}",
      check "both parent writers succeed and acknowledge their own locked decisions"
        (order.any fun (first, last) =>
          if first == a then oneReplaced outA a [] && oneReplaced outB b [a]
          else last == a && oneReplaced outB b [] && oneReplaced outA a [b])
        s!"{clipped outA}; {clipped outB}",
      check "serialized reparent appends add, observed remove, and add, with ascending stamps"
        (after.extract 0 before.size == before && order.isSome) s!"{lines.length} new lines",
      check "the second writer leaves exactly one parent and preserves the other child's parent"
        (order.any fun (_, last) => parentsOf child == [last] && parentsOf other == [a])
        s!"parents {parentsOf child} and {parentsOf other}",
      check "retrying the second writer reports noop without appending or advancing the clock"
        (retry == some true)]
  finally
    IO.FS.removeDirAll root

private def fixtureSegment (replica : String) (title : String) : SegmentData × String :=
  let r := (Tl.Clock.Replica.mk replica).toNat?.getD 0
  let stamp : Tl.Crdt.Stamp := ⟨100 * 2 ^ 16, r, 37⟩
  let id := Tl.Format.mintIssueId stamp
  let record : Tl.Format.ParsedOp :=
    { v := 1, stamp, op := .create id { title := some title }, actor := some "refresh-fixture" }
  (⟨replica, (Tl.Format.renderLine record ++ "\n").toUTF8⟩, Tl.Format.displayId id)

def refreshCrashTests : IO (List Outcome) := do
  let mut rows := []
  for stage in ["first replacement", "explicit repair", "last replacement", "own append",
      "ref marker", "cache"] do
    let root ← IO.FS.createTempDir
    try
      let git ← IO.Process.output { cmd := "git", args := #["-C", root.toString, "init", "-q"] }
      unless git.exitCode == 0 do throw (IO.userError git.stderr)
      let dir := root / ".tl"
      let dirs := Dirs.ofStatePath dir.toString
      let args := ["--dir", dir.toString, "--json"]
      let init ← requireData (["init"] ++ args)
      let own ← requiredString init "replica"
      let oldTip ← requireStore (Tl.Sync.writeRef dirs [] [] none)
      let _ ← requireData (["list", "--all"] ++ args)
      let ownOnly := stage == "own append"
      let first := fixtureSegment (if ownOnly then own else (Tl.Clock.Replica.ofNat 1).id) "first"
      let second := fixtureSegment (Tl.Clock.Replica.ofNat 2).id "second"
      let entries := if ownOnly then [first] else [first, second]
      let newTip ← requireStore (Tl.Sync.writeRef dirs (entries.map (·.1)) [] (some oldTip))
      let (kind, path) := match stage with
        | "first replacement" | "explicit repair" => ("replace", dirs.relSegment first.1.replicaId)
        | "last replacement" => ("replace", dirs.relSegment second.1.replicaId)
        | "own append" => ("append", dirs.relSegment own)
        | "ref marker" => ("replace", dirs.relRefMark)
        | _ => ("replace", dirs.relCache)
      let stopped ← interrupted kind path (["list", "--all"] ++ args)
      let atStop ← entries.mapM fun (seg, _) => requireStore (readSegment dirs seg.replicaId)
      let markAtStop ← requireStore (loadRefMark dirs)
      let incomplete := stage == "first replacement" || stage == "explicit repair"
      let shouldMark := stage == "ref marker" || stage == "cache"
      let diagnosed ← requireData (["doctor"] ++ args)
      let diagnostic := (jArr diagnosed "checks").find? (fun row => jStr row "name" == some "refMark")
      let expectedStatus := if incomplete then "warn" else "ok"
      if stage == "explicit repair" then
        let _ ← requireData (["sync"] ++ args)
      let retried ← cli (["list", "--all"] ++ args)
      let final ← entries.mapM fun (seg, _) => requireStore (readSegment dirs seg.replicaId)
      let finalMark ← requireStore (loadRefMark dirs)
      let finalDiag ← requireData (["doctor"] ++ args)
      let finalGraph := (jArr finalDiag "checks").find? (fun row => jStr row "name" == some "refMark")
      rows := rows ++ [
        check s!"refresh {stage}: interruption leaves the expected segments and marker"
          (stopped.exitCode == crashExit && stopped.stdout.isEmpty &&
            atStop == (if incomplete then [first.1.bytes, ByteArray.empty] else entries.map (·.1.bytes)) &&
            markAtStop == some (if shouldMark then newTip else oldTip)) (clipped stopped),
        check s!"refresh {stage}: doctor checks actual coverage of the current ref"
          (diagnostic.bind (jStr · "status") == some expectedStatus &&
            (!incomplete || (diagnostic.bind (jStr · "message")).any (·.contains "tl sync")))
          diagnosed.compress,
        check s!"refresh {stage}: retry recovers exactly the published tasks and marker"
          (final == entries.map (·.1.bytes) && finalMark == some newTip &&
            finalGraph.bind (jStr · "status") == some "ok" &&
            (successfulData retried).any (fun data =>
              let ids := (jArr data "items").filterMap (jStr · "id")
              ids.length == entries.length && entries.all (fun (_, id) => ids.contains id))) (clipped retried)]
    finally
      IO.FS.removeDirAll root
  return rows

end Tl.Tests
