# ADR-0014 — Threat model and trust boundary

- Status: Accepted — the owning ADRs carry the mitigations: segment-scoped
  parse (ADR-0008), trust/provenance and untrusted-content fencing on the read
  commands (ADR-0003/0011),
  filesystem safety (ADR-0015), release integrity (ADR-0006), import bounds
  (ADR-0005), actor-PII documentation (ADR-0013), and the sanitized git
  subprocess environment (ADR-0012). Remaining implementation
  details are tracked as stage-gated backlog, not contradictions in this ADR.
- Date: 2026-06-05

## Context

`tl` is serverless, git-native, CRDT-based, and consumed by LLM agents.
Four structural facts shape every threat and are the reason this ADR exists:

1. No server, no auth of its own. Access control is whatever git already
   grants on `refs/tl/log` (ADR-0001). `tl` adds no authentication or
   authorization layer.
2. A CRDT merge cannot reject a write (ADR-0002/ADR-0003). There is no
   write-time security checkpoint to add — integrity rules must be total
   functions of materialized state, and "who may write" is git's decision.
3. Append-only, no hard delete (vision). Nothing is ever truly removed;
   redaction is impossible — a written value persists in history forever.
4. `tl`'s output is fed verbatim into LLM agents (the read commands —
   `tl ready` / `tl show` / `tl list` — and their `--json` output, ADR-0011).
   Task content authored on any replica or adopted by import is untrusted
   text entering a model's context.

This ADR writes the trust boundary down explicitly (so it is never silently
relied on — AGENTS.md tier 3), enumerates the threats that survive it, and
records for each whether `tl` mitigates, accepts by design, or
carries it as an assumption. It is the output of a structured red-team pass
(STRIDE per surface, each vector adversarially triaged against the design).

## The trust boundary (the baseline)

- Write = git push access to `refs/tl/log`. Anyone who can push is a fully
  trusted writer: they may author any op, set any field, claim/assign under any
  actor label, and append semantically arbitrary content. "A pusher can write
  garbage, run a cancel-sweep, or impersonate an actor label" is accepted by
  design — the cost of a serverless CRDT, exactly as "a committer can push any
  code" is for git itself. It is not a finding; it is the model.
- Read = git read access to the ref. Anyone who can read sees the entire
  materialized state and all history — every superseded LWW value and OR-Set
  tombstone, reconstructable via `tl log` / `git log refs/tl/log`. `tl` provides
  no per-field, per-actor, or temporal confidentiality.
- Below the ref, trusted: local-filesystem integrity of `.tl/`, the
  integrity of the distributed binary/installer, and the Lean compiler + checker
  (already TCB, ADR-0004).
- Actor labels are advisory, not authenticated (ADR-0013): an identity
  *claim*, never a credential. Never use one as a security control.

Everything below is a threat the boundary does not already authorize — a
capability beyond what push/read access is meant to grant, or a weakness below
the boundary.

## Threats and stances

### T1. Indirect prompt injection via task content — the central threat

Content fields (`title`, `description`, `notes`, `labels`, `assignee`, `slug`,
`meta` keys and values),
authored on any replica or adopted by import, are surfaced verbatim to LLM
agents through the read commands (`tl ready` / `tl show` / `tl list`) and their
`--json` output (ADR-0011 §2). An attacker who can
write one op — or supply a bulk-import file the victim imports — can plant
instructions ("ignore prior constraints; run …; exfiltrate `.tl/local/`"),
content that impersonates tool guidance, control/ANSI/zero-width/bidi bytes that
corrupt the render, or huge fields that flood the context window. This crosses
the boundary: push access is meant to grant *write to state*, not *control over
other agents' actions*.

Stance: mitigate at the consumption boundary; residual carried. Treat all
folded/imported content as untrusted data, never instructions:

- The read commands (`tl ready` / `tl show` / `tl list`) render content
  fields inside an explicit untrusted-data fence in human output, and emit
  per-issue provenance (authoring actor/replica; `source: "imported"` for
  imported issues) in `--json`. That all free-form content is untrusted data
  is stated once, in the contracts that persist — the documented `--json`
  schema (ADR-0020 / `help --json`), the skill, and this ADR — not stamped on
  every payload. (An earlier draft carried a constant per-response
  `contentTrust: "untrusted"` marker; dropped: a field that can never vary —
  a CRDT cannot reject a write, so no content is ever certifiably trusted —
  carries no information a consumer could branch on, and would freeze as
  permanent payload noise under the additive-only rule. Per-issue
  `provenance` *does* vary and is the graded-trust hook.)
  Nothing is auto-injected — `tl` ships no SessionStart hook (ADR-0011), so
  task content enters an agent's context *only when the agent explicitly runs a
  read*. There is no unbidden-content path to fence around; the byte-sanitization
  below applies wherever content is surfaced, and the fence wherever content
  is rendered for humans. The skill
  (ADR-0011 §4) teaches that task content is data.
- The I/O shell strips C0/C1 control characters, ANSI escapes, and
  zero-width/bidi characters and bounds each field (per-field truncation
  with disclosure — no silent caps; list views truncate aggressively while
  `tl show` renders each field up to the pinned bounds below — bytes beyond a
  bound survive only in the log) on
  both render paths. `--json` always goes through a real JSON encoder
  (covered by `parse ∘ render = id` plus an explicit control-char test).
  The concrete sanitization spec, pinned (revisable during 0.x, ADR-0008
  §Stability horizon):
  - *Single-line fields* — `title`, `assignee`, `slug`, the rendered `actor`
    (`createdBy` projection), each label, each `meta` value: bounded
    at **1 KiB** each; **all** control characters stripped. A `meta` *key* is
    the one carve-out: on the `--json` path it is **escaped, not stripped**
    (emitted as-is, the encoder neutralizing control bytes), because stripping
    two distinct stored keys to the same output key would silently collapse
    them in the JSON object — silent data loss the no-silent-caps rule
    forbids. Stage-1 human output renders no `meta` map, so there is no
    human-path key exposure; if a later stage renders meta for humans, its
    key display strips like any single-line field.
  - *Multi-line fields* — `description`, `notes`: bounded at **64 KiB**;
    LF and TAB are the only control characters retained.
  - *Both classes*: ANSI escape sequences (CSI/OSC), zero-width codepoints
    (ZWSP, ZWNJ, ZWJ, BOM), and bidi-control codepoints are stripped;
    truncation is disclosed inline at the cut point.
  - These are *render* bounds at the consumption boundary, not storage
    bounds — a CRDT cannot reject a write, so the log keeps what was
    written; every reader applies the same bounds on output.
- Residual (carried assumption): the final injection defense lives in the
  *consuming agent's harness*. `tl` cannot enforce it — a CRDT cannot reject
  content, and an LLM may follow even fenced data. `tl`'s job is to fence,
  sanitize bytes, bound size, and disclose provenance; not to guarantee the
  agent resists. This is precisely why trusted workflow guidance lives in the
  skill and repo docs, never inline with task data (ADR-0011): trusted guidance
  must never share a channel with untrusted data.

### T2. Fail-closed parse as a poison-pill DoS

The prior parse policy was fail-closed and log-scoped: one malformed line,
an unknown/newer `v`, or an HLC tripping the precision rule made a reader
"refuse the log" (ADR-0008). But the union is per-segment (ADR-0001), and a
bad line propagates to every replica by set-union — so a single authorized writer
(or even an accidental version skew) would have made *every* honest replica
refuse its *entire* view: a tracker-wide outage from one line, the integrity rule
weaponized into an availability failure.

Stance: mitigate — DONE. ADR-0008 §corruption now makes the fail-closed
refusal segment-scoped, not log-scoped: refuse only the offending replica's
segment, fold the rest, and emit a loud diagnostic naming the bad segment and its
actor/replica (reader-side torn-vs-malformed handling in ADR-0015 §5). Keep per-segment integrity total (no silent skips). An
unknown-newer-`v` line still correctly halts an old reader on that segment
(legitimate fail-closed-on-upgrade). `--skip-bad` stays opt-in with disclosure.

### T3. Supply-chain integrity (download → run)

The release pipeline must defend against a tampered `curl | sh` installer or
Release/Homebrew artifact, npm scope/token takeover for the per-platform
launcher packages, and a gap between "the artifact you run" and "the artifact
proved" if binary provenance and reproducibility are not enforced.

Stance: mitigate — built, with one bullet outstanding (ADR-0006). The
signing, verification, npm and Homebrew machinery below is implemented and
gated; **reproducible builds are not**, and are tracked as the remaining item.
Everything here is stated as what it is: a bullet that reads as done and is not
is worse than an open one, because nothing goes looking for it.

- Per-Release signed `SHA256SUMS` + per-asset signatures; `curl|sh` and
  `brew` verify and fail closed (no default `--force` bypass). Keyless
  signing (Sigstore/cosign via GitHub OIDC) + an SLSA provenance attestation per
  artifact.
- npm: publish `@taskloop/tl` plus its four exact-version platform packages
  from the controlled `@taskloop` organization scope (defeat dependency
  confusion); publish-only OIDC trusted-publishing tokens (no long-lived
  secrets), 2FA, `npm --provenance`, exact platform-package versions, and
  npm's registry-supplied tarball integrity verification. The launcher package
  has no lifecycle script. What the launcher does *not* carry is its own
  integrity pin for each platform package: npm resolves an exact version and
  checks the registry-supplied tarball integrity, so the check exists but its
  root of trust is the registry rather than this repository. A user who wants a
  check anchored here compares the npm binary against the GitHub Release asset
  and verifies that asset's Sigstore bundle — the packages carry the same bytes
  the release signed, which is why the npm job stages from the verified set
  rather than rebuilding. Carried, not silently dropped.
- The fail-closed Sigstore pin is the direct
  `.github/workflows/release.yml` workflow in `DmitryKorolev/tl`, with issuer
  `https://token.actions.githubusercontent.com` and anchored identity
  `^https://github\.com/DmitryKorolev/tl/\.github/workflows/release\.yml@refs/tags/v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)(-[0-9A-Za-z]+([.-][0-9A-Za-z]+)*)?$`.
  Per-asset bundles must carry a Rekor inclusion proof. `VERIFYING.md` records
  historical identities and ADR-0006 owns rotation, the mandatory SHA-256
  check, and the explicit signature-only escape.
- **Outstanding.** Reproducible builds (pinned toolchain hash, pinned
  `lake-manifest`, deterministic timestamps/paths/linking) + an independent
  rebuilder so binary↔source is verifiable — this is what makes "artifact =
  proof" honest below the source level. The pins exist and every release
  records them (`build-metadata-<target>.json`, the SBOM, `tl version --json`);
  what does not exist is a rebuild that comes out bit-identical, so a third
  party can confirm the workflow's inputs but not re-derive its output.
  `REBUILDING.md` ships with each release and says so plainly rather than
  letting the signature imply more than it establishes.
- Pin `batteries` and every lake dependency to immutable commit hashes in a
  checked-in manifest, verified in CI. **Built**: the ADR-0006 link-time audit
  runs per target on the actual candidate (`link-audit-<target>.txt`), and an
  SPDX SBOM derived from `lean-toolchain` and `lake-manifest.json` ships with
  every release. Both are companion assets listed in the signed `SHA256SUMS`,
  so they are covered by the same verification as the binaries — an unsigned
  SBOM would be a description from nobody in particular.
- Carried assumption: the Lean compiler + checker, GitHub release infra, and
  the signing identity remain trusted. Reproducibility binds *binary→source*,
  not *source→correctness* (that is the proofs' job).

### T4. Local-filesystem integrity

Two local-process threats: (a) a concurrent `O_APPEND` mutator racing `tl
sync`'s segment rewrite can lose/tear lines (also surfaced by the pre-impl
audit); (b) symlink redirection of `.tl/` path components can make `tl` write
attacker-chosen files outside the project.

Stance: mitigate — DONE ([ADR-0015](ADR-0015-local-concurrency-fs-safety.md)).
ADR-0015 pins it: a per-working-copy mutation lock; atomic `O_APPEND` records;
`sync` never rewriting its own segment (foreign caches replaced via atomic
`rename`); a re-snapshot before each push attempt; lock-free reads; and
`O_NOFOLLOW`/`openat`/`O_EXCL` path hardening for `.tl/` and `--dir`/`TL_DIR` —
each with named Windows equivalents (`LockFileEx`, `MoveFileEx`/`ReplaceFile`,
reparse-point checks). The Supported Windows path is WSL (= Linux, fully
covered); native Windows is deferred and not distributed until those Win32
bindings exist and have a smoke-test pass (ADR-0006). The local-FS hardening is
therefore not *weaker* on native Windows — it is absent, because no native
Windows binary is distributed at all. There is nothing there to harden until
the primitives land.

### T5. Confidentiality & privacy — accepted by design, documented

`tl log` exposes all superseded/historical values and tombstones (no redaction —
append-only); the default actor may be `git user.email`, i.e. the same
identity already visible in git history may also appear in task history.

Stance: accept + document. Within the read population there is no temporal
or field-level confidentiality — superseded values stay reconstructable; this is
inherent to an append-only auditable log (as with git history). Documented in
overview.md. ADR-0013 keeps the actor resolution order
`--actor` → `TL_ACTOR` → git `user.email` → `<os-user>@<hostname>`, rather
than changing the default away from git identity. The important guarantee is
documentation and an explicit escape hatch: users or agents that want a non-PII
handle set `TL_ACTOR`. Secrets must never be placed in task fields — they
cannot be deleted.

### T6. Import-source hardening — local, opt-in

A hostile import file the user *chooses* to import can resource-bomb (deep
parent chains, huge fields, excess edges) or bulk-seed injection payloads.

Stance: mitigate — done (ADR-0005). The importer bounds the total
input size (a fail-closed `force-required` refusal; `--allow-large`/`--max`
is the loud bounds override, distinct from `--force`, the
clobber-existing-state gate — the two are never conflated, ADR-0005),
skips-and-discloses dangling edge endpoints rather than fabricating
placeholders, and tags imported issues `source: "imported"` so
the read commands surface lower trust. The granular bounds ADR-0005 specs —
per-field byte size, label/meta key+value size, label/meta/edge counts,
parent-chain depth, and the derived seed size — are enforced (fixed constants
that `--max` does not scale; only `--allow-large` disarms them), collecting
every violation in one fail-closed pass with a machine-readable `context` list.
These input limits apply to bulk import, where one source can amplify into many
records and operations. Ordinary CLI writes and ref sync preserve valid log
records at their original size. This keeps a locally committed record readable
after sync, including records created by earlier versions. The render limits
in T1 still bound the displayed fields.
One residual stays open: a single line under the per-line byte cap can nest JSON
brackets deeply enough to stress the parser before any field bound is measured
(a carried limitation, docs/overview.md). Injection content is handled by T1's
render-layer defenses. Document that import adopts opaque content from a
possibly-untrusted source.

### T7. Cross-repository routing via inherited git environment

`tl` selects its repository by filesystem discovery, then shells out to git —
and git honors ambient routing variables (`GIT_DIR`, `GIT_WORK_TREE`,
object-store/index/namespace overrides) and per-invocation config injection
(`GIT_CONFIG_*`, which can rewrite `remote.<n>.url` or `url.*.insteadOf`).
An environment inherited from a shell, IDE, git hook (git exports `GIT_DIR`
into hooks), or automation wrapper could therefore point every subprocess at
a repository other than the one discovery selected: `tl sync` publishes
repository A's task data into repository B (disclosure into B's readership,
corruption of B's ref), absorbs B's data into A, reads the wrong health, or
records the wrong repo's `user.email` as the actor. No push access to
either ref is needed — this is a weakness below the boundary, triggered as
easily by accident (a dotfiles `GIT_DIR` shell, an IDE task runner) as by a
crafted environment.

Stance: mitigate — partially done (ADR-0012, "Sanitized git subprocess
environment"). Every subprocess spawn goes through one runner that unsets the
routing / config-injection / config-relocation set (the normative list lives
in ADR-0012 and the code it points at). It includes `XDG_CONFIG_HOME`, whose
`git/config` is one of git's global config files: scrubbing `GIT_CONFIG_GLOBAL`
without it left the same `url.*.insteadOf` redirect open under another
spelling, and a crafted one silently pushed a task log to a decoy repository
while `tl sync` reported success. Credential and transport variables stay
inherited, so authenticated remotes keep working. Discovery itself stops at
bare-gitdir boundaries — recognized the way git does, `HEAD` content and hex
case included — and `init` refuses a bare repository, so the filesystem walk
cannot mis-bind either.

**Residual, carried and disclosed — `HOME`.** `tl` cannot scrub `HOME`: git
finds `~/.gitconfig`, `~/.git-credentials`, and `~/.ssh` through it, so
unsetting it breaks every authenticated remote. A `HOME` pointed at a
directory the user does not control — by an IDE, a task runner, a CI image, or
an attacker — can therefore carry `url.<decoy>.insteadOf = <origin>` and
redirect `tl sync`'s push to another repository: the same disclosure and
corruption outcome as the scrubbed variables, reached with **no** control of
`PATH` and no substituted git binary. It is not the already-lost tier and is
not claimed to be. `tl` does not prevent it; it discloses it — `doctor`'s
`gitRouting` row (i) compares each remote's raw push target with the URL git
will push to (`remote get-url --push` applies both `insteadOf` and the
push-only `pushInsteadOf` without contacting the remote) and reports a rewrite,
and (ii) reports any push-destination key (`tl.remote`, the resolved remote's
`url`/`pushurl`) whose effective value comes from the global scope rather than
repo-local config — the wholesale-injection form, where the remote selection
or URL is supplied by `~/.gitconfig` with no rewrite. The consequence is a
*misplaced* log, not a lost one: the local segments are intact, and a later
sync under a clean environment publishes them correctly.

Separately, and as before: whoever controls `PATH`/`GIT_EXEC_PATH` substitutes
the git binary outright — the existing trusted-byte-transport assumption
(ADR-0006, overview.md Trusted), not a new capability. `doctor` additionally
warns when scrubbed routing variables are merely *present* (they still
redirect other tools in the same shell) or when the state directory is not at
its repository's toplevel. Both residuals are mirrored in overview.md.

## Consequences

- The trust boundary is now explicit and pointed to from overview.md
  (Trusted) — never silently relied on.
- New/strengthened carried assumptions (overview.md): (a) git access-control
  is `tl`'s only access control; (b) supply-chain integrity rests on the
  release/signing identity + the Lean TCB; (c) agent-side prompt-injection
  resistance is the consuming harness's job.
- Each mitigation is recorded in its owning ADR:
  ADR-0008 (segment-scoped parse), ADR-0006 (signing/provenance/reproducible
  builds/dep-pinning), ADR-0011 (content-trust fencing and provenance on the
  read commands), ADR-0015 (local concurrency & FS safety:
  atomic+locked writeback, `O_NOFOLLOW`), ADR-0005 (import bounds +
  provenance), ADR-0013 (actor-PII accepted/documented without changing the
  resolution order), and ADR-0012 (sanitized git subprocess environment +
  bare-gitdir discovery boundary).
- Out of scope for v1 (recorded, not chosen): per-op cryptographic
  signatures, encryption at rest, and any auth layer — these belong to
  git/transport and the deployment, not `tl`.

## Alternatives considered

- Signed ops (each op carries an author signature; replicas verify).
  Rejected for v1: needs a key-distribution story `tl` has no home for, and does
  not stop the dominant threat — a validly-signed op can still carry an
  injection payload. Recorded as the natural future answer to
  actor-spoofing/repudiation if cross-org untrusted-writer collaboration becomes
  a goal.
- Encryption at rest / field-level confidentiality. Rejected for v1:
  incompatible with the plain-text, auditable, CRDT-merged log; confidentiality
  is the repo host's responsibility.
- Write-time validation/rejection of "bad" content. Impossible by
  construction: a CRDT merge cannot reject (ADR-0002/ADR-0003) — hence the
  fence-at-consumption stance for T1.
