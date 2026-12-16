# ADR-0016 — Same-machine sharing: worktrees and local-first sync

- Status: Accepted
- Date: 2026-06-05

## Context

Agents increasingly run one per git worktree of the same repo on one
machine (e.g. an orchestrator that gives each agent an isolated worktree). `tl`
must let those agents coordinate — see each other's tasks and claims — smoothly.

The pieces are already correct:

- A linked worktree is its own repository boundary, so it gets its own
  gitignored `.tl/` (own replica-id, clock, segment) and never binds the
  parent's ([ADR-0012](ADR-0012-discovery-and-directory-override.md)).
- Each worktree is therefore a distinct replica with a distinct id, so the
  CRDT converges with no corruption ([ADR-0007](ADR-0007-identity-hlc-ids.md)).

But the transport was wrong for this case. Sync was remote-mediated
(`fetch → union → push`, reporting `no-upstream` when no remote is configured —
[ADR-0001](ADR-0001-op-log-on-dedicated-ref.md) §5), and reads fold only the
local `.tl/log/` segment files (§6). So two worktrees on one machine could
not see each other without a configured remote and network round-trips — absurd,
because git keeps `refs/tl/log` in the common `.git` directory, already
shared across every linked worktree of the repo. The shared substrate is sitting
right there; the design just wasn't using it.

This ADR pins how same-machine agents share, and what stays inherently
remote-bound.

## The substrate gradient

What agents physically share decides the transport — there is no single answer:

| Agents share… | Transport | Network? |
|---|---|---|
| Same checkout (one `.tl/`) | none — reads fold the shared local segments; the mutation lock serializes writes (ADR-0015) | none |
| Same repo, different worktrees | the common `.git` → one shared `refs/tl/log` | none (this ADR) |
| Separate clones, same machine | no shared ref; a local-path / `file://` remote (a peer or a shared bare repo) | none, but it is the remote leg |
| Fully sandboxed (own container, no shared FS/`.git`) | a network remote — the only common substrate | yes, mandatory |

The bottom row is inherent to a serverless design (the sync-bounded cost ADR-0001
already accepts), not a `tl` defect. "Remote" ≠ "network": only true
cross-host sandboxing forces a network endpoint.

## Decision

### 1. Local-first sync

`tl sync` (and auto-sync) run a local leg before the remote leg:

- Local leg (always runs): reconcile against the local `refs/tl/log` —
  update it from this replica's own segment, and materialize the *other*
  replicas' segments from it into `.tl/log/` (the §3 foreign-cache writeback of
  [ADR-0015](ADR-0015-local-concurrency-fs-safety.md): temp-file + atomic
  `rename` for foreign segments; locked append for missing same-replica lines). For worktrees of one repo this ref is the
  shared common-`.git` ref, so the local leg is the same-machine transport.
- Remote leg (only if a remote exists): the existing `fetch → union → push`
  to the configured remote (ADR-0001 §5).

`no-upstream` now gates only the remote leg. The local leg still runs, so a
worktree with no remote configured still shares with its siblings — zero network.
A lone clone's local leg is a cheap no-op (no local peer) and the remote leg does
the work, exactly as today.

This is consistent with the segment-per-mutation / ref-at-sync rule: a mutation
still writes only its own segment, and the ref is (re)built from segments at sync
time (ADR-0001 §6) — the local leg just also *reads* the shared ref to absorb
siblings.

**Built form (the local leg).** `tl sync` is implemented (`Tl/Sync/Local.lean`,
`syncLocal`): publish the own segment into the ref by the canonicalized union +
compare-and-set, retrying on a lost CAS race; absorb the *other* replicas'
segments into `.tl/log/` by atomic rename. Missing own-replica lines are
recovered by append under the mutation lock, preserving local concurrent writes. Because the
union is canonicalized (ADR-0001 §5), a sync with nothing new is a byte-stable
no-op — it builds no churn commit. The `--json` `data` is a forever-contract
shape with one leg-result object per leg, so adding the remote leg never
restructures it:

```json
{ "local":  { "ran": true, "published": false, "absorbed": ["<replica-id>"], "tip": "<oid>" },
  "remote": { "ran": false, "reason": "no-upstream" } }
```

`local.ran` is false outside a git repo (no shared ref). `remote` is `null`
only outside a git repo; since the remote leg landed (`Tl/Sync/Remote.lean`,
ADR-0001 §5 built form) it is its own leg-result object —
`{ "ran": false, "reason": "no-upstream" }` when no remote is configured.
`tl sync --local` runs only the local leg. In a Git repo it reports
`{ "ran": false, "reason": "local-only" }` for the remote leg, skips remote
resolution and transport, and leaves the last remote-sync marker intact.
In a partial clone, local sync disables lazy fetching and fails if required
objects are missing. Full sync can fetch those objects from a promisor remote.
Stealth refuses either form with `stealth-mode`.
In a leg that ran, `tip` is always present: the resulting `refs/tl/log` OID,
or `null` when the ref does not exist yet and the run published nothing into
it — nothing new to publish, or no readable local replica to publish from;
the `{"ran": false}` leg forms carry no `tip`.

### 2. Worktree sharing uses the shared common-`.git` ref

Linked worktrees of a repo share `refs/tl/log` because git keeps it in
`$GIT_COMMON_DIR` (like `refs/heads`/`refs/tags`), not per-worktree like `HEAD`
and the index. Each worktree keeps its own gitignored `.tl/` (own replica-id,
clock, segment — ADR-0012/0007); only the ref is shared, and it is the
transport. No `.tl/` contents are shared on disk, so per-replica ownership is
preserved. The common dir this relies on is the one git derives from the
worktree's own `.git` file — an inherited `GIT_COMMON_DIR` (or any other
routing variable) is scrubbed from every git subprocess (ADR-0012,
"Sanitized git subprocess environment"), so ambient environment cannot
repoint the shared ref.

### 3. Read-time refresh (b-min with a ref-OID trigger)

Reads stay pure folds of the local `.tl/log/*.jsonl` segments — git is kept
off the steady-state read path. Smoothness comes from a cheap trigger, not from
folding the ref on every read:

- Before folding, a read does an O(1) compare of the shared `refs/tl/log`
  OID against the last-materialized OID recorded in `.tl/local/` (a new
  gitignored marker file; not part of the log format, no `v` bump).
- Unchanged (the common case) → fold the local files. Cost ≈ reading one
  small ref. Negligible.
- Moved (a sibling synced) → incrementally materialize the changed foreign
  segments (the §3 atomic rename), record the new OID, then fold.

So cross-worktree visibility is live without putting git/object-store inflate
on every read, and without the agent having to remember to `sync`.

A read may therefore perform a foreign-cache write (atomic rename, no
mutation lock — the same write `sync` already does). On a read-only filesystem a
read skips the refresh and folds what it has (a moment stale), never failing.
Atomic rename gives concurrent readers complete files. Reconciliation takes
the union of the captured ref and the complete lines already on disk.

**Built form (read-time refresh).** Implemented as `Tl/Sync/Local.refreshFromRef`,
run by `loadView` before every read fold and — per the write-path freshness
section below — by every write verb *before* `transact` takes the mutation
lock (not by `doctor`, which stays a pure diagnostic). The marker is
`.tl/local/ref-mark`
(gitignored, no `v` bump). The trigger is one `git rev-parse refs/tl/log`
compared against the mark: equal ⇒ fold the local files, git untouched;
different ⇒ take the worktree materialization lock, re-pin the ref, combine the pinned ref and local segments with the transport
union, materialize changes through the §3 writeback, record the new OID, then
fold. The whole refresh is best-effort; the unchanged-tip path is lock-free — it catches both thrown `Tl.Error`s
and raw `IO.Error`s (git absent, a read-only FS) and degrades to "fold what is
on disk," never failing the read; a genuine path-safety/corruption problem is
still surfaced by the subsequent fold. It does **not** publish — that is the
local leg (§1) / auto-sync (§4); a sibling's write is visible on the next read
only once that sibling has published it. A degrade that the read could not
recover from is **disclosed** (a `RefreshOutcome.degraded` note on the read and
in the `--json` envelope's `notes` array — ADR-0008 loud-not-silent), never a
silently stale view.

**Every git invocation is wall-clock-bounded** (`runBounded`, `Tl/Sync/Ref.lean`):
a hung git — a stale index/ref lock, a credential helper waiting on input, an
unreachable remote — would otherwise hang a `tl` command forever, the opposite of
the best-effort posture above. On expiry the child is SIGTERM-killed and the call
yields the conventional timeout exit (124), which the existing paths already
treat as a git failure: best-effort calls degrade as above, explicit ones throw.
The bound is short for local plumbing and longer for the network legs
(ls-remote/fetch/push), each overridable via git config —
`tl.gitTimeoutMs` / `tl.gitRemoteTimeoutMs` (milliseconds; `0` disables the
bound), read once per repo. The killed-mid-flight remote legs stay safe because
`refs/tl/log` updates are atomic server-side (§1, ADR-0001 §5).

**Write-path freshness.** A built form that excluded the locked write path
would mean a directed `claim`/`close`/`update`/`dep`
by id from a worktree that had not read recently ran its guards against a stale
view: it could fail `not-found` for a task that exists only on the shared ref,
or — worse for coordination — let two worktrees both claim the same item (the
LWW join still converges, but the readiness guard that exists to prevent the
double-claim was bypassed). The decision: a **pre-transact local absorb**. Every
write verb runs the *same* `refreshFromRef` reads use, in the CLI layer *before*
`transact` acquires the mutation lock (foreign absorb holds only the materialization lock; any same-replica recovery
takes and releases its own lock before the transaction — `Tl.Store.transact` is in the `Store` layer and cannot import
`Sync` anyway). Guards then run against the freshest local-leg state. This is
symmetric with reads — a write is never staler than a read — at the cost of one
`git rev-parse` per write (O(1) when the ref has not moved). The *remote* fetch
stays opt-in (`tl sync`, and a future `claim --verify`); auto-sync's publish-half
(§4 / ADR-0021) is its outbound mirror. Alternatives rejected: `claim --verify`
*only* (leaves `close`/`update`/`dep`-by-id stale, and is opt-in — the footgun
remains by default); pinning a "read before a directed write" contract in docs
(a silent footgun for exactly the multi-agent case tl targets).

Hardening notes (review-driven): the marker write reuses the atomic-replace
`writeLocalFile`, which carries a per-call CSPRNG temp suffix for a fresh temporary inode per replacement (matching
`writeForeignSegment`). The materialize never overwrites the own segment; when
the own replica id is *unknown* (the `.tl/local/replica` file was removed) it
creates absent segments and leaves every existing segment alone. After a
new identity is minted, the transport union retains the orphaned segment's
unpublished complete lines so the next publish can deliver them. A worktree whose
only segments are foreign-and-refused **discloses** rather than fails (the
all-refused error fires only with no own replica to anchor a partial read —
ADR-0008 × this §3), so a single bad sibling segment cannot take down a reader.

**Boundary.** The marker records the *ref OID*. A marked segment on disk
can also contain unpublished lines. Detecting a changed ref by OID assumes the
gitignored cache under `.tl/log/` is tl-managed and not edited by hand
(`.tl/README.md` says so). If a foreign cache file is *externally* deleted or
truncated while the ref stays put, the matching marker pins the read to the
on-disk content until the ref next moves; `tl sync` re-materializes
unconditionally (it ignores the marker), and `doctor` can reconcile marker vs
on-disk. Crash safety is intact regardless: the foreign write is an atomic
rename and the marker is written *after* it, so a crash leaves a stale (never
ahead-of-disk) marker that the next read corrects. Stop writers to the state
directory before manually removing or replacing `.tl/local/replica`. An
in-flight transaction can still append under the old identity, and a refresh
can apply a snapshot captured before that append.

### 4. Auto-sync defaults on for worktrees

Because the local leg is free (no network), `tl init` enables auto-sync by
default when it detects a linked worktree (still opt-in elsewhere, still
removable — ADR-0001 §4). Promptly publishing a write into the shared ref is what
makes a sibling's read-refresh see it. The *process model* — what it runs
(the local leg only), synchronous and best-effort, no debounce, the `tl.autosync`
config — is pinned in [ADR-0021](ADR-0021-auto-sync-process-model.md).

### 5. Bounds (unchanged in spirit)

Visibility is still sync-bounded: worktree A sees B's op once B has published
it into the shared ref via B's (auto-)sync. The local-first leg makes both
"publish" and "absorb" free and near-instant on one machine, but it does not make
a mutation visible before the writer publishes it (segment-per-mutation,
ref-at-sync). Fully sandboxed agents reconcile only through the remote leg.

### 6. Build order when sync is implemented (decided)

The two transports share most machinery, so the order is layered, not a
fork. (1) Build the **shared core first**: `refs/tl/log` read/write via git
plumbing and the per-segment complete-line union merge — both transports use
it unchanged. (2) Then the **local-first worktree leg** (this ADR): it needs
no remote, no auth, no push-rejection/retry, no `no-upstream` — the smallest
increment that delivers a real milestone (same-machine worktree-per-agent
sharing) and exercises the shared core end to end. (3) Then the **remote
fetch/push leg** (ADR-0001 §5): push-rejection retry, `no-upstream`, and the
auto-sync offer, layered on the now-proven core — this is the leg that makes
state *travel to other clones*.

Rationale: worktree-first sequences riskiest-code-last (remote transport
complexity sits atop a core already validated locally) and reaches a working
sharing milestone earliest; the remote leg, which is what a shareable
dogfood backlog ultimately wants, reuses every piece below it. For a
single-agent / single-checkout user neither leg is on the critical path —
the single checkout already works — so this order costs nothing to defer
and nothing to resume.

## Consequences

- Worktree agents coordinate with zero network and near-live visibility. The
  absurd "round-trip to a remote to talk to a sibling on the same disk" is gone;
  a no-remote worktree set shares correctly instead of silently getting nothing
  (the old `no-upstream` dead-end).
- The read path stays cheap and git-free in steady state — the hot
  `ready`/`show`/`list` path the agent loop hammers pays only an O(1) ref
  check until something actually changes.
- Reads can now write a foreign cache (atomic rename under the worktree materialization lock) — a deliberate
  softening of "reads never mutate," gated on filesystem writability.
- Staging: the local leg is part of the sync machinery
  ([Stage 3](../vision.md)); worktree-per-agent dogfooding therefore wants a
  minimal `tl sync` (at least its local leg) pulled forward, exactly as
  vision already allows for multi-clone sharing.
- Tested (shell, ADR-0001 sync set): the local leg with no remote (two
  worktrees share), the ref-OID trigger (unchanged-skip vs moved-materialize),
  the read-only-FS skip, and "a sibling's write is visible after its
  (auto-)sync." The remote leg's tests are unchanged.

## Alternatives considered

- b-max — fold the shared ref on every read. Rejected: it reintroduces
  git/object-store access + zlib-inflate into the hot read path, repeated on every
  fresh process and growing with log size — the wrong trade for a read-heavy agent
  workload. Its one upside (drop the foreign-cache files, since the ref is the
  foreign store) is not worth coupling reads to the object store. It also does
  not make sharing "instant" — both variants are bounded by the writer
  publishing to the ref; b-max only removes the reader's pull step.
- Shared `.tl/` via `TL_DIR` (one replica, many agents). Works today and is
  the documented interim workaround: point every worktree at one `.tl/`,
  collapsing to the single-checkout model serialized by the mutation lock. But
  `TL_DIR` is meant for test/CI isolation, it gives up per-worktree replica
  identity/ownership, and the `.tl/` must live somewhere all worktrees can reach.
  Fine as a stopgap, not the model.
- Remote-only (the prior behavior). Rejected: forces a configured remote and
  round-trips for worktrees that already share the ref locally, and dead-ends on
  `no-upstream` for the common no-remote worktree case.
- Put `.tl/log/` segments in the common `.git` dir (physically shared).
  Rejected: it abandons the gitignored-working-tree layout, muddies per-replica
  ownership and the discovery boundary, and the shared ref already provides
  the substrate without moving the segments.

The refresh and publication markers use local format version 2. Unversioned
markers are discarded on upgrade so an old "already reconciled" decision cannot
suppress same-replica recovery. The existing transaction clock floor over the
own segment ensures the next write outstamps recovered own-replica operations.
`Tl.Sync.recoveryDelta_mem_iff` characterizes the exact missing-line selector;
`Tl.Sync.recoveryDelta_append_iff` proves that appending its output gives exactly
the union of local and received line sets; `recoveryDelta_after_append` proves
that replaying the same received snapshot selects no more lines. These internal
selector theorems do
not prove disk I/O or scheduling: native recovery and copied-clone tests cover
the append, lock, clock, marker, and failure paths.

Local sync and read refresh share the per-worktree materialization lock from the
disk snapshot through marker publication. A read that encounters a busy lock
reports a degraded refresh and folds its disk view. Same-replica recovery takes
the mutation lock inside the materialization lock. Ordinary transactions
release the mutation lock before local sync. Remote network calls run outside
both locks.


When a restored worktree lacks its replica identity, refresh preserves existing
segments. It records the shared tip only when every received complete line is
accounted for. Both reads and explicit sync disclose an incomplete refresh.
Run `tl init` to establish a new identity, then `tl sync` to reconcile the
preserved segments. Doctor checks the current shared tip for missing complete
lines, including when a previous marker still covers every previously read
line. A known replica can repair missing lines with `tl sync`.

After an interrupted foreign replacement or own append, the previous marker
remains until refresh accounts for every complete line in the inspected tip.
The next read can repeat materialization. A stop after marker replacement
leaves the complete materialization, even if the cache still needs rebuilding.
The subprocess tests stop at each of those boundaries and verify both read
retry and explicit repair.
