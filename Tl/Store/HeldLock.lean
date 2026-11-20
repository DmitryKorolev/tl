/- The mutation and refresh locks protect different files in the same worktree.
   Only the acquisition bracket constructs a directory- and purpose-specific token. -/
import Tl.Store.Paths

namespace Tl.Store

inductive LockKind where
  | mutation | refresh
  deriving DecidableEq

structure HeldLock (dirs : Dirs) (kind : LockKind) where
  private mk ::
  private descriptor : UInt32

abbrev MutationLock (d : Dirs) := HeldLock d .mutation
abbrev RefreshLock (d : Dirs) := HeldLock d .refresh

/-- The bounded blocking wait (ADR-0015 §1: "a few seconds"). -/
def defaultLockTimeoutMs : Nat := 5000

private def lockPollMs : Nat := 50

/-- Acquire the mutation lock, polling up to `timeoutMs`. Returns the held
    fd; the caller must `releaseLock` it. -/
private def acquireLock (d : Dirs) (timeoutMs : Nat := defaultLockTimeoutMs)
    (materialization : Bool := false) : TlM UInt32 := do
  let rel := if materialization then d.relLocal ++ "/refresh.lock" else d.relLock
  let purpose := if materialization then "refresh" else "mutation"
  let attempts := timeoutMs / lockPollMs + 1
  -- On macOS, simultaneous O_CREAT opens can transiently report ENOENT while
  -- another process is creating the lock file. Retry within the poll budget.
  let rec openLock : Nat → TlM (UInt32 × Nat)
    | 0 => throw (.mk' .internal s!"lock path {rel} disappeared — recreate the state directory and retry")
    | n + 1 => do
      let flags := Sys.flagCreate ||| Sys.flagWrite
      match ← (Sys.openNoFollow d.base rel flags).toBaseIO with
      | .ok fd => return (fd, n + 1)
      | .error err =>
        if n > 0 && Sys.errnoOf err == some "ENOENT" then
          liftSys (mapSysError rel) (IO.sleep lockPollMs.toUInt32)
          openLock n
        else throw (mapSysError rel err)
  let (fd, polls) ← openLock attempts
  let rec loop : Nat → TlM UInt32
    | 0 => do
      throw { code := .lockBusy
              message := s!"another tl process holds the {purpose} lock — retry shortly; a crashed holder's lock is released by the OS automatically"
              context := [("path", .str (d.absOf rel).toString),
                          ("timeoutMs", .num ⟨timeoutMs, 0⟩)] }
    | n + 1 => do
      if ← liftSys (mapSysError rel) (Sys.tryLock fd true) then
        return fd
      -- don't sleep into the terminal poll: the next call would be `loop 0` (which
      -- only throws), so sleeping first overshoots the timeout by one poll interval
      if n == 0 then loop 0
      else do
        liftSys (fun e => .mk' .internal s!"{e}") (IO.sleep lockPollMs.toUInt32)
        loop n
  -- close the fd on every non-success exit (timeout or an unexpected errno)
  try loop polls
  catch e =>
    let _ ← (Sys.close fd).toBaseIO
    throw e

/-- Release and close the lock fd (best-effort: the OS would reclaim it). -/
private def releaseLock (fd : UInt32) : TlM Unit := do
  let _ ← (Sys.unlock fd).toBaseIO
  let _ ← (Sys.close fd).toBaseIO
  return ()

/-- Run a critical section with the acquired lock. The bracket owns its descriptor
    and closes it on every exit. Callers use the token only within the callback. -/
def withStoreLock (d : Dirs) (kind : LockKind) (body : HeldLock d kind → TlM α)
    (timeoutMs : Nat := defaultLockTimeoutMs) : TlM α := do
  let fd ← acquireLock d timeoutMs (kind == .refresh)
  try body ⟨fd⟩ finally releaseLock fd

end Tl.Store
