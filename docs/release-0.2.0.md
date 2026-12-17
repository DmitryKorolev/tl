# tl 0.2.0 release notes

## Share work across local worktrees

Run `tl sync --local` to exchange task updates between worktrees without
contacting a remote. If a write is saved locally but Git cannot publish it
to sibling worktrees, the CLI explains how to retry. Use `tl sync` when
you also intend to exchange changes with the configured remote.

## Faster reads and clearer diagnostics

- Repeated `tl list` and `tl ready` queries can reuse a snapshot after
  checking the log contents. Stale or damaged snapshots rebuild from the log.
- Dependency diagnostics show the edges involved in a cycle. Repeated
  dependency additions avoid duplicate writes.
- Reopen results and summaries reflect effective status. Parent changes
  use the state observed under the mutation lock.

## Installation

The release plan adds npm and Homebrew for macOS and Linux. The installer
and GitHub binaries remain available. See the [installation guide](../README.md#install)
and [verification instructions](../VERIFYING.md). The task log stays at
format 3. Existing repositories need no conversion.
