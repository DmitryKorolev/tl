# Release prerequisites

Everything the release pipeline depends on that does not live in this
repository. Writing `environment: release` in a workflow does not create a
protected environment; declaring trusted publishing in a comment does not
register it with npm. Each item below is state configured somewhere else, and
the pipeline is only as strong as the weakest of them.

The audit checks what can be checked from a shell with `gh` authenticated. What
it cannot check is listed here with an owner and a procedure, and carried in the
Trusted section of [overview.md](overview.md) — a dependency that is neither
verified nor recorded is the one that fails at the worst moment.

## Which of these apply

Not all of them, and not always the same ones. A prerequisite belongs to a
distribution channel, and `release/plan.json` says which channels a release
publishes. A section below whose channel is disabled produces **no prerequisite** — no row
reading *missing*, and none reading *unchecked*. "Missing" is a defect report,
and a channel nobody is publishing has no defect. It does produce one visible
row, in a class of its own, so that a reader can see the plan was consulted
rather than the section forgotten.

`tlrelease prereqs` reads `release/plan.json` and applies that
rule. A deferred channel's rows are reported as **deferred**, counted in their
own class, and never contribute to the verdict — so the signing job's audit
passes on a release that publishes through neither npm nor Homebrew. Enabling a
channel in the plan is what turns its rows back into prerequisites, which is
also the moment its bootstrap has to be done.

A plan the audit cannot *read* is a third answer again: those rows come back
*unchecked*, never *deferred*. "Off" is a decision somebody made, and a file
nobody could parse is not evidence of one.

The v0.2.0 plan enables all four channels. Check every section before tagging.

## Before a hosted rehearsal

A branch `workflow_dispatch` run can rehearse a private repository. It needs
GitHub Actions enabled, hosted runners available, and the intended commit on a
remote branch. The workflow must also exist on the default branch for manual
dispatch. Private repositories use the account's included Actions quota and
paid usage; standard hosted runner usage in public repositories is free
([GitHub billing](https://docs.github.com/en/billing/concepts/product-billing/github-actions)).
Visibility is a publication prerequisite below, not a rehearsal prerequisite.

Run the required local gates and hosted CI on the intended candidate, then
dispatch the full build rehearsal on its branch:

```sh
gh workflow run release.yml --repo DmitryKorolev/tl \
  --ref <candidate-branch> -f handoff_only=false
```

Inspect the gates, validated release-tool handoff, stamp, four build legs,
smoke tests, link audits, build metadata and uploaded candidate artifacts.
`handoff_only=true` runs only the gates and tool handoff. Neither mode signs or
publishes: the signing and publication jobs require a pushed tag. A branch
rehearsal needs no publication secrets, protected release environment, npm
bootstrap, or Homebrew tap. Live signing and final manifest assembly remain
part of the first tagged release's verification.

## Before the first release, once

### 0. The repository must be public

Everything below assumes it. GitHub Releases are the source of truth for
artifacts (ADR-0006), and a private repository serves its release assets only
to authenticated clients with access: an anonymous `GET` of
`https://github.com/DmitryKorolev/tl/releases/latest` answers **404**. That is
not a configuration detail, it is the whole distribution story —

- `install.sh` resolves the latest tag from that redirect and downloads every
  asset from `/releases/download/<tag>/`. Both 404 for a user.
- `Formula/tl.rb` downloads its binary, its Sigstore bundle and the notice from
  the same place, so `brew install tl` cannot work.
- `VERIFYING.md` tells a user to download the asset, `SHA256SUMS` and the
  bundles. They cannot.
- Once npm is enabled, its packages would still install — npm does not care
  where the binaries came from — but the release they are meant to be checkable
  against would be unreachable, which removes the property the npm job exists
  to preserve.

Deployment protection rules are also a paid feature on private repositories
(free on public ones), so the `release` environment's required reviewers and
`v*` deployment-tag rule — the whole of section 2 — may not be configurable at
all while the repository is private. Confirm that before relying on them.

Before changing visibility, review the Git commit history, the shared
`refs/tl/log` task history, closed pull requests, and Actions logs for material
that should remain private. Decide whether commit author addresses and task
provenance may be exposed. Confirm that hosted CI can run and define the
protection and bypass policy for `main` and release tags; private-repository
plan limits may prevent reading or configuring the detailed rules until the
repository is public. After the visibility change, inspect the effective rules
and bypass access, then run hosted gates before creating a release tag.

If pull requests are disabled, leave a pull-request requirement out of the
`main` rule. CI runs automatically on pushes to candidate branches. Required
checks match the checked commit, check name and configured source, rather than
the workflow's trigger type
([GitHub required-check troubleshooting](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/troubleshooting-rules)).
A manual release rehearsal does not produce all the CI check names below.
Before requiring CI for direct pushes, exercise the candidate-to-`main` path
with the chosen checks on GitHub.

The repository must be public before publication so users can fetch release assets.

### Protect `main` before accepting public contributions

Use an active branch ruleset targeting `main` (or equivalent branch
protection) to require the CI checks, restrict deletion, and block force pushes.
For the current workflow, the required check names are:

- `build-and-test (ubuntu-latest)`
- `build-and-test (macos-latest)`
- `release-policy`
- `hermetic-release`
- `homebrew-formula`
- `git-floor`

Confirm these exact contexts on a successful candidate push and bind their
source to GitHub Actions when configuring the requirement. With pull requests
disabled, keep the pull-request requirement off: push the candidate branch,
wait for checks, then advance `main` to that same checked commit. A new squash
or merge commit has a different identity and needs its own checks. Prove this
path against the actual rules before relying on it.

Start with an empty bypass list so the owner and installed apps also follow
the rules. Document any deliberate exception and inspect app access separately
from collaborators. These rules gate writes; repository administrators retain
the ability to edit the rules themselves. GitHub Free supports branch
protection on public repositories; private repositories need a qualifying
paid plan ([GitHub protected branches](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches)).
Release-tag and environment protections below are separate requirements.

### 1. Bootstrap the five npm packages — *only when the npm channel is enabled*

The launcher is `@taskloop/tl`. Its four platform packages are
`@taskloop/tl-bin-darwin-arm64`, `@taskloop/tl-bin-darwin-x64`,
`@taskloop/tl-bin-linux-arm64` and `@taskloop/tl-bin-linux-x64`.

For a new namespace only, generate placeholders with the following command.

```sh
tlrelease npm-bootstrap --root . --identity release/identity.json \
  --targets release/targets.json --output /tmp/tl-bootstrap
```

Publish missing placeholders under 2FA in the printed order, launcher last.
Version `0.0.0` contains no usable binary. The registry may set `latest`
to this placeholder even when publishing under `bootstrap`. Leave existing
versions in place. Never advertise the placeholders as an installation path.

Before tagging, check each package with `npm view <package> dist-tags`.
In the package settings confirm an active GitHub Actions trusted publisher
for this repository, workflow filename `release.yml`, environment `release`,
with direct publication allowed. Check pending configurations for expiry.
Require 2FA and disable bypass tokens. The prerequisite audit carries these
npm checks as assumptions. It does not inspect the registry or publisher UI.

Stable publication sets `latest` with the publish command. Prereleases use
`next`. After publication, check every published package's tag and install
the launcher from a clean directory. On retry, a matching version with a
stale tag stops publication. Follow the reported manual repair command
under 2FA and retry. This workflow has no separate tag-editing permission.

### 2. Create and protect the `release` environment

The `sign`, `publish-release`, `publish-homebrew` and `publish-npm` jobs declare `environment: release`. That
declaration is inert until the environment exists and carries protection rules.
Without them, anyone who can create a tag can cause this workflow to sign —
with an identity every verifier accepts — whatever commit that tag points at.

`publish-npm` names it for a second reason as well: npm treats the environment
as part of a trusted publisher's configuration, and GitHub only puts one into
the OIDC subject for a job that references it, so the name here and the name
registered on npmjs.com must agree.

In repository settings → Environments → `release`:

- **Required reviewers**: at least one, and not the person who pushed the tag
  where the platform allows that distinction.
- **Deployment branches and tags**: restrict to the tag pattern `v*`, so a
  branch push can never enter this environment.

### 3. Protect the `v*` tags with a ruleset

Independently of the environment, a repository ruleset targeting tags matching
`v*` should restrict who may create, update and delete them. The workflow's
ancestry check — that the tagged commit is on `origin/main` — is a backstop and
not a substitute: it sees what the tag points at, never who pushed it.

### 4. Create the Homebrew tap and its credential — *only when the Homebrew channel is enabled*

`DmitryKorolev/homebrew-tap` must exist with a `Formula/` directory, and the
`HOMEBREW_TAP_TOKEN` secret must hold a token with write access to it.
`GITHUB_TOKEN` cannot write to another repository. A stable release now fails
if this secret is missing, rather than warning and exiting zero — a green
release that quietly did not update a promised channel is worse than a red one.

Store it in the protected **release environment**. `publish-homebrew` now names
that environment, as do signing and both other publication jobs. Its approval
and tag restrictions therefore apply before the credential becomes available.
A prerelease renders its preview formula without cloning or pushing the tap;
a stable release refuses a missing credential before either effect.

Every tap commit is signed by the release signer (ADR-0006), so the channel
also needs:

- A dedicated, unencrypted ed25519 key generated for this purpose, not a
  maintainer's personal key: `ssh-keygen -t ed25519 -N "" -f tap-signer`.
- `release/tap-signer.json`, committed through review, recording the
  committer identity and the public half:
  `{"name": "...", "email": "...", "publicKey": "ssh-ed25519 AAAA..."}` — the
  first two fields of `tap-signer.pub`, without its comment. GitHub shows the
  commits as Verified only if the key is registered as a GitHub **signing key
  only** on the account that owns that email. Do not register it as an
  authentication key or deploy key.
- The private key as the `HOMEBREW_TAP_SIGNING_KEY` secret in the protected
  release environment. A stable release refuses a missing key before rendering.

A manual publish uses the same record and passes the key file itself:
`tlrelease homebrew-publish --dist dist --manifest dist/release-manifest.json --tap tap --signer release/tap-signer.json --signing-key tap-signer --dry-run`
checks the key against the record, and any commit already waiting to be pushed,
without writing. Record which branch rules the tap enforces; a "require signed
commits" rule is not an allowlist of this signer.

## Before every release

Run the stripped Linux core checks, the full release policy and the native
package-manager checks. Confirm all build legs and their smoke tests in a
branch rehearsal before tagging.

- The tag is a SemVer `v` tag whose version matches every copy
  (`tlrelease version-consistency --root . --tag <tag>` —
  also run by the release policy on the tagged commit).
- The tagged commit is on `main`. The `sign` job enforces this.
- `tlrelease prereqs` passes.

## What the checker cannot see

Recorded here and in [overview.md](overview.md) as carried assumptions, because
a check that cannot run must not be silently absent:

`tlrelease prereqs` reads more than this table once claimed. It
inspects the actual rule *types* on the `release` environment (a
required-reviewers rule with at least one reviewer, and a deployment policy
whose tag patterns cover `v*` and which admits no branch deployments at all),
and each tag ruleset's target, enforcement state, ref conditions and whether it
carries a creation restriction. "Ref conditions" means the include set covers
*every* `v*` tag — `~ALL`, `refs/tags/*` or `refs/tags/v*`, with no exclude
list — rather than merely containing a pattern that begins `refs/tags/v`: a
ruleset naming the single tag `v1.0.0`, or the one line `v1.*`, restricts that
tag or that line and leaves the rest of the namespace open. This matters
because a
count of protection rules is satisfied by a wait timer and a count of rulesets
by an unrelated branch rule. It also distinguishes "not found" from "could not
read" for the Homebrew tap and release environment. A failed API read
blocks release as unchecked. Investigate connectivity before changing
configuration. Check npm separately as described above.

What remains genuinely out of reach:

The `Applies` column follows the same rule as the sections: an assumption
belonging to a disabled channel is not being carried, because nothing is
relying on it.

| Assumption | Why it cannot be checked here | Owner | Applies |
|---|---|---|---|
| The required reviewer is not the same person who pushes the tag | The API exposes who may approve, not who will push; on a single-maintainer repository the two coincide by definition | repository admin | always |
| All required npm names exist | The audit queries GitHub only. Check the registry separately. | npm org owner | npm enabled |
| Each npm package's trusted publisher names *this* workflow and environment | npm exposes no public API for a package's trusted-publisher configuration | npm org owner | npm enabled |
| No classic automation token can still publish the packages | Same | npm org owner | npm enabled |
| `HOMEBREW_TAP_TOKEN` grants write access to the tap and nothing else | A secret's scope is not readable from a workflow | repository admin | Homebrew enabled |
| `HOMEBREW_TAP_SIGNING_KEY` is the private key of the signer in `release/tap-signer.json`, and is held nowhere a tap-token holder can reach | A secret is not readable from a workflow; the match is checked by the publication itself before anything is written | repository admin | Homebrew enabled |
| GitHub Actions and Sigstore behave as documented | Third-party infrastructure (ADR-0014) | — | always |
| npm behaves as documented | Third-party infrastructure (ADR-0014) | — | npm enabled |

Each is a *live* assumption, not a one-time one: an environment's protection
rules can be removed, and a trusted publisher can be reconfigured, without
anything in this repository changing. Re-run the audit whenever repository or
npm-organization permissions change — and on the release that enables a
channel, because that is when its rows start being carried.
