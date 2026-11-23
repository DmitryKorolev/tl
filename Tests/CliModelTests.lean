/-
The scenario supplies the expected operation. Only the stamp and the resulting
create mint are taken from the executable's log.
-/
import Tl.Cli.Main
import Tests.Harness
import Tests.JsonUtil

namespace Tl.Tests
namespace CliModel

open Lean (Json)
open Tl.Crdt Tl.Format Tl.Kernel Tl.Store

private def actor := "model-fixture"

private def run (dir : System.FilePath) (argv : List String) (json : Bool := true) :
    IO IO.Process.Output := do
  let binary := (← IO.currentDir) / ".lake" / "build" / "bin" / "tl"
  IO.Process.output {
    cmd := binary.toString
    args := (argv ++ ["--dir", dir.toString, if json then "--json" else "--plain"]).toArray }

private def dataOf (out : IO.Process.Output) : IO Json := do
  if out.exitCode == 0 then
    if let some data := (Json.parse out.stdout).toOption.bind (jGet · "data") then
      return data
  throw (IO.userError s!"command exited {out.exitCode}: {out.stdout}{out.stderr}")

private inductive Step
  | create (title : String)
  | add (blocker dependent : IssueId)
  | remove (blocker dependent : IssueId)
  | close (id : IssueId)
  | reopen (id : IssueId)

private def Step.args : Step → List String
  | .create title => ["create", title]
  | .add blocker dependent => ["dep", "add", displayId dependent, displayId blocker]
  | .remove blocker dependent => ["dep", "remove", displayId dependent, displayId blocker]
  | .close id => ["close", displayId id, "--as", "done"]
  | .reopen id => ["reopen", displayId id]

private def Step.target (step : Step) : Option IssueId :=
  match step with
  | .create _ => none
  | .add _ id | .remove _ id | .close id | .reopen id => some id

private def Step.expected (step : Step) (s : State) (st : Stamp) :
    Option (WireOp × Op) :=
  match step with
  | .create title =>
    let id := mintIssueId st
    let writes : ScalarWrites := { title := some title }
    some (.create id writes, .create id st writes)
  | .add blocker dependent =>
    let edge : Edge := (blocker, dependent, .Blocks)
    if s.edges.Present edge then none else some (.depAdd edge, .edgeAdd edge st)
  | .remove blocker dependent =>
    let edge : Edge := (blocker, dependent, .Blocks)
    let observed := s.edges.tagsOf edge
    if s.edges.Present edge then some (.depRemove edge observed, .edgeRemove edge observed) else none
  | .close id =>
    let writes : ScalarWrites := { status := some .Done, closeResolution := some (some .Done) }
    if (s.issueData id).statusOf == .Done then none
    else some (.close id .Done, .setFields id st writes)
  | .reopen id =>
    let writes : ScalarWrites :=
      { status := some .Open, closeResolution := some none, assignee := some none }
    if (s.issueData id).statusOf == .Open then none
    else some (.reopen id, .setFields id st writes)

private def Step.ack (step : Step) (expected : Option WireOp) (id : IssueId)
    (data : Json) (notes : List Json) : Bool :=
  match step with
  | .add b a | .remove b a =>
    let action := match expected with
      | some (.depAdd _) => "added"
      | some (.depRemove ..) => "removed"
      | _ => "noop"
    jStr data "from" == some (displayId b) && jStr data "to" == some (displayId a) &&
      jStr data "status" == some action &&
      (if action == "added" && a == b then notes.any (fun n =>
        n.getStr?.toOption.any (·.contains "closes a blocks cycle")) else notes.isEmpty)
  | .create title =>
    jStr data "id" == some (displayId id) && jStr data "title" == some title && notes.isEmpty
  | .close _ =>
    jStr data "id" == some (displayId id) &&
      (jGet data "close").any (fun info => jStr info "outcome" == some "won" &&
        jStr info "resolution" == some "done") && notes.isEmpty
  | .reopen _ =>
    jStr data "id" == some (displayId id) &&
      (jGet data "reopen").any (fun info => jStr info "outcome" == some "won" &&
        jStr info "status" == some "open") && notes.isEmpty

private def tokens (s : String) : List String := (s.replace "\n" " ").splitOn " "

private def visiblePrefix (ids : List IssueId) (printed : List String) (id : IssueId) : Bool :=
  printed.any fun word => word.length >= 7 && word.startsWith "tl-" &&
    (ids.filter (fun candidate => (displayId candidate).startsWith word)) == [id]

private def inspect (dir : System.FilePath) (s : State) (target : IssueId) (label : String) :
    IO (List Outcome) := do
  let shown ← dataOf (← run dir ["show", displayId target])
  let humanShow ← run dir ["show", displayId target] false
  let ready ← dataOf (← run dir ["ready", "--limit", "0"])
  let humanReady ← run dir ["ready", "--limit", "0"] false
  let readyIds := s.ready 0
  let listed := (jArr ready "items").filterMap (jStr · "id")
  let effective := statusWire (s.effectiveStatus target)
  let expectedEdges := s.presentEdges.filter (fun (f, t, _) => f == target || t == target)
  let deps := jArr shown "dependencies"
  let edgeVisible (edge : Edge) := deps.any fun row =>
    let (f, t, _) := edge
    jStr row "type" == some "blocks" && jStr row "from" == some (displayId f) &&
      jStr row "to" == some (displayId t)
  return [
    check s!"{label}: fresh show matches kernel status and edges"
      (jStr shown "id" == some (displayId target) && jStr shown "effectiveStatus" == some effective &&
        deps.length == expectedEdges.length && expectedEdges.all edgeVisible) shown.compress,
    checkEq s!"{label}: fresh ready matches kernel order" listed (readyIds.map displayId),
    check s!"{label}: human reads show the JSON issue identities"
      (humanShow.exitCode == 0 && (tokens humanShow.stdout).contains (displayId target) &&
        humanReady.exitCode == 0 &&
        readyIds.all (visiblePrefix s.presentIssues (tokens humanReady.stdout))) humanReady.stdout]

private structure RunState where
  model : State := State.empty
  segment : ByteArray := .empty
  outcomes : Array Outcome := #[]

private def execute (dir : System.FilePath) (replica : String) (before : RunState)
    (step : Step) (label : String) : IO (RunState × IssueId) := do
  let output ← run dir (step.args ++ ["--actor", actor])
  let data ← dataOf output
  let dirs := Dirs.ofStatePath dir.toString
  let read ← (readSegment dirs replica).run
  let .ok disk := read | throw (IO.userError "could not read the model fixture's segment")
  let lines := completeLines (disk.extract before.segment.size disk.size)
  let observed := lines.head?.bind (fun line => (decodeOwnedLine replica line).toOption)
  let stamp := (observed.map (·.stamp)).getD ⟨0, 0, 0⟩
  let expected := step.expected before.model stamp
  let target := step.target.getD (mintIssueId stamp)
  let wireMatches := match expected, observed with
    | none, none => lines.isEmpty && disk == before.segment
    | some (wire, _), some op =>
      lines.length == 1 && op.actor == some actor &&
        op.op.wire == wire.wire && (Json.mkObj (payloadFields op.op)) == Json.mkObj (payloadFields wire)
    | _, _ => false
  let model := match expected with
    | some (_, op) => Tl.Kernel.apply before.model op
    | none => before.model
  let notes := (Json.parse output.stdout).toOption.map (jArr · "notes") |>.getD []
  let rows := #[
    check s!"{label}: disk carries the scenario's expected operation"
      (disk.extract 0 before.segment.size == before.segment && !tornTail disk && wireMatches)
      output.stdout,
    check s!"{label}: JSON acknowledges the expected decision"
      (step.ack (expected.map (·.1)) target data notes) output.stdout] ++
      (← inspect dir model target label).toArray
  return ({ model, segment := disk, outcomes := before.outcomes ++ rows }, target)

def cliModelTests : IO (List Outcome) := do
  let mut all := #[]
  for seed in [17, 42, 71] do
    let root ← IO.FS.createTempDir
    try
      let dir := root / ".tl"
      let init ← dataOf (← run dir ["init"])
      let some replica := jStr init "replica"
        | throw (IO.userError "model fixture init returned no replica")
      let (first, a) ← execute dir replica {} (.create "model alpha") s!"seed {seed} create alpha"
      let (second, b) ← execute dir replica first (.create "model beta") s!"seed {seed} create beta"
      let generated := sample seed 5 fun current =>
        let (next, choice) := nextNat current 6
        let step := match choice with
          | 0 => Step.add a b | 1 => .remove a b | 2 => .close a
          | 3 => .reopen a | 4 => .close b | _ => .reopen b
        (step, next)
      let steps := [Step.add b a, .add b a, .close b, .reopen b, .remove b a, .remove b a,
        .add a a] ++ generated
      let mut state := second
      for (step, index) in steps.zipIdx do
        let (next, _) ← execute dir replica state step s!"seed {seed} step {index}"
        state := next
      all := all ++ state.outcomes
    finally
      IO.FS.removeDirAll root
  return all.toList

end CliModel
end Tl.Tests
