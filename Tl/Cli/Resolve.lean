/-
`Tl.Cli.Resolve` — id/slug resolution (ADR-0007 §resolution) and the actor
chain (ADR-0013).

The `tl-` prefix is the unconditional discriminator: a token beginning with
it is an id — stripped, ASCII-case-folded, Crockford-symbol-aliased
(`o`→`0`, `i`/`l`→`1`), then matched as a full id or unambiguous prefix; any
other token is a slug (case-folded, never symbol-aliased — slugs are author
intent). `>1` match → `ambiguous-id` naming the full `tl-…` candidates.

The actor resolves first-hit-wins: `--actor` (unless `me`) → `TL_ACTOR` →
git `user.email` → `<os-user>@<hostname>`; `me` resolves through the same
chain (ADR-0013). (`--assignee` is reserved for the future assignee read
filter, not provenance — ADR-0013 actor/assignee split.)
-/
import Tl.Cli.Project
import Tl.Format.Fields
import Tl.Sync.Ref  -- `runBounded`: a hung git-config/hostname must not wedge a verb

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format

/-- Normalize a typed id token: case-fold + Crockford symbol aliases. -/
def normalizeIdToken (s : String) : String :=
  String.ofList (s.toList.map (fun c =>
    match c.toLower with
    | 'o' => '0'
    | 'i' | 'l' => '1'
    | c' => c'))

private def ambiguous (input : String) (candidates : List IssueId) : Tl.Error :=
  { code := .ambiguousId
    message := s!"'{input}' matches {candidates.length} issues — use a longer prefix or the full id: {String.intercalate ", " (candidates.map displayId)}"
    context := [("input", .str input),
                ("candidates", .arr (candidates.map (Lean.Json.str ∘ displayId)).toArray)] }

private def notFound (input : String) (what : String) : Tl.Error :=
  { code := .notFound
    message := s!"no issue {what} '{input}' — check `tl list`, or use the full tl-… id"
    context := [("input", .str input)] }

private def slugMatches (s : State) (slug : String) (i : IssueId) : Bool :=
  ((s.issueData i).slug.value.getD none) == some slug

/-- Resolve a positional issue token against a state (ADR-0007). -/
def resolveToken (s : State) (tok : String) : Except Tl.Error IssueId :=
  -- the discriminator is case-insensitive like the rest of id input
  -- (ADR-0007: ids case-fold; a slug can never begin with tl-)
  if isIdToken tok then
    let pref := normalizeIdToken (tok.drop idAffix.length |>.toString)
    if pref.isEmpty then
      .error (notFound tok "with id")
    else
      match s.presentIssues.filter (·.startsWith pref) with
      | [i] => .ok i
      | [] => .error (notFound tok "with id")
      | many => .error (ambiguous tok many)
  else
    match s.presentIssues.filter (slugMatches s tok.toLower) with
    | [i] => .ok i
    | [] => .error (notFound tok "with slug")
    | many => .error (ambiguous tok many)

/-- A canonical slug resolves to its unique present owner. Slugs are not
    globally unique under merge, so uniqueness is a premise of the lookup. -/
theorem resolveToken_uniqueSlug (s : State) (slug : Slug) (i : IssueId)
    (present : i ∈ s.presentIssues)
    (owns : (s.issueData i).slug.value.getD none = some slug.value)
    (unique : ∀ j ∈ s.presentIssues, (s.issueData j).slug.value.getD none = some slug.value → j = i) :
    resolveToken s slug.value = .ok i := by
  have filtered : s.presentIssues.filter (slugMatches s slug.value) = [i] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ (State.presentIssues_nodup s))
      (List.nodup_singleton i)).mpr
    intro j
    constructor
    · intro hj
      have ⟨hp, hm⟩ := List.mem_filter.mp hj
      exact List.mem_singleton.mpr (unique j hp (beq_iff_eq.mp hm))
    · intro hj
      have heq := List.mem_singleton.mp hj
      subst j
      exact List.mem_filter.mpr ⟨present, beq_iff_eq.mpr owns⟩
  simp only [resolveToken, slug.bare, Bool.false_eq_true, ↓reduceIte, slug.canonical, filtered]

private def fallbackActor (repoDir : Option String) : IO String := do
  -- read user.email from the target repo (`git -C <repoDir>` walks up to its repo
  -- root), not the process cwd — so `--dir repoB` records repoB's identity. Bound
  -- the read: a hung credential/exec helper (a config `include` firing one) or an
  -- NFS-hung dir must not wedge a mutating verb — on timeout/error we fall through
  -- the ADR-0013 chain (5s, like the local-git bound).
  let cArgs := match repoDir with | some p => #["-C", p] | none => #[]
  let git ← (Tl.Sync.runBounded
      { cmd := "git", args := cArgs ++ #["config", "--get", "user.email"] } ByteArray.empty 5000).toBaseIO
  if let .ok (0, outBytes, _) := git then
    if let some s := String.fromUTF8? outBytes then
      let email := s.trimAscii.toString
      if !email.isEmpty then return email
  let user := (← IO.getEnv "USER").getD ((← IO.getEnv "LOGNAME").getD "unknown")
  let host ← (Tl.Sync.runBounded { cmd := "hostname", args := #[] } ByteArray.empty 5000).toBaseIO
  let mut hostname := "localhost"
  if let .ok (0, outBytes, _) := host then
    if let some s := String.fromUTF8? outBytes then
      let h := s.trimAscii.toString
      unless h.isEmpty do hostname := h
  return s!"{user}@{hostname}"

private def explicitActor (source value : String) : TlM String := do
  if value.isEmpty then
    throw (.mk' .usage s!"{source} is empty — supply a nonempty actor name or omit the override to use the default identity")
  return value

/-- The ADR-0013 actor chain. `repoDir` (the `--dir` override, when given) is where
    the git-config read runs via `git -C` — so under `--dir repoB` the actor comes
    from repoB's `user.email`, not the process cwd's repo. -/
def resolveActor (flag : Option String) (repoDir : Option String := none) : TlM String := do
  if let some actor := flag then
    if actor != "me" then return ← explicitActor "--actor" actor
  let env ← liftSys (fun e => .mk' .internal s!"cannot read TL_ACTOR: {e} — check the process environment and retry") (IO.getEnv "TL_ACTOR")
  if let some actor := env then return ← explicitActor "TL_ACTOR" actor
  liftSys (fun e => .mk' .internal s!"cannot resolve the default identity: {e} — supply --actor and retry") (fallbackActor repoDir)

end Tl.Cli
