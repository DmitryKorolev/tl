# tl 0.2.1 release notes

- Upgraded Lean, Mathlib and Batteries to the revisions for Lean 4.37.0.
- Improved supervisor diagnostics for worker execution errors and extended
  the process-boundary audit to cover Lean's binary-output API.
- The `no-project` error now explains how to initialize a fresh linked
  worktree and recover tasks already published through the shared local Git ref.
- The installation guide leads with Homebrew and npm.

The task log stays at format 3. Existing repositories need no conversion.
See the [installation guide](../README.md#install) and
[verification instructions](../VERIFYING.md).
