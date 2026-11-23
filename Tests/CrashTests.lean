/-
Subprocess interruption tests. The test worker arms a native checkpoint and
drives the same CLI entry point as the shipped binary. Retrying uses a fresh
production process and inspects the durable bytes independently of the echo.
-/
import Tl.Cli.Main
import Tests.Harness
import Tests.JsonUtil

namespace Tl.Tests

open Lean (Json)
open Tl.Store

private def crashExit : UInt32 := 86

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
  IO.Process.output { cmd := ← binary true, args := (["--crash-probe", kind, path] ++ args).toArray }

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

end Tl.Tests
