-- tl — root module. Every `.lean` file under `Tl/` must be imported here, or
-- it is invisible to `lake build` (AGENTS.md). Mapping to the TCB boundary
-- (ADR-0004): `Tl.Crdt.*` and `Tl.Kernel.*` are the proved core (no I/O);
-- `Tl.Format.*`, `Tl.Clock.*`, `Tl.Sync.*`, `Tl.Cli.*` are the tested shell
-- `Tl.Import.*` is the tested-shell bulk importer (ADR-0005). See docs/codebase-map.md.

-- Verified core (proved, no I/O)
import Tl.Crdt.Order
import Tl.Crdt.Map
import Tl.Crdt.MapFold
import Tl.Crdt.Lww
import Tl.Crdt.OrSet
import Tl.Crdt.Journal
import Tl.Kernel.State
import Tl.Kernel.Op
import Tl.Kernel.ClaimWrites
import Tl.Kernel.Apply
import Tl.Kernel.Invariant
import Tl.Kernel.Rollup
import Tl.Kernel.RollupSpec
import Tl.Kernel.RollupSat
import Tl.Kernel.RollupFast
import Tl.Kernel.Ready
import Tl.Kernel.ReadyFast
import Tl.Kernel.Why
import Tl.Kernel.Cycles
import Tl.Kernel.HashMapView
import Tl.Kernel.Tarjan
import Tl.Kernel.SccFast
import Tl.Kernel.CyclesFast
import Tl.Kernel.Theorems
import Tl.Kernel.FoldFast
import Tl.Kernel.Frame
import Tl.Kernel.NotesInvariant
import Tl.Kernel.CloseMono
import Tl.Kernel.Claim
import Tl.Kernel.Reach
import Tl.Kernel.ReachBFS
import Tl.Kernel.ReachFrontier
import Tl.Kernel.Path
import Tl.Kernel.RollupAcyclic
import Tl.Kernel.SccProps
import Tl.Kernel.CycleRepair
import Tl.Kernel.Unblocks
import Tl.Kernel.Ranking
import Tl.Kernel.CanonParent

-- Tested I/O shell
import Tl.Error
import Tl.Build.Stamp
import Tl.Build.Provenance
import Tl.Hash.Sha256
import Tl.Clock.Hlc
import Tl.Clock.Replica
import Tl.Clock.Skew
import Tl.Clock.SkewConverge
import Tl.Format.Crockford
import Tl.Format.Record
import Tl.Format.Time
import Tl.Format.Version
import Tl.Format.Codec
import Tl.Format.Ids
import Tl.Format.Fields
import Tl.Store.Sys
import Tl.Store.Paths
import Tl.Store.Local
import Tl.Store.Lines
import Tl.Store.Quarantine
import Tl.Store.Segment
import Tl.Store.Materialize
import Tl.Store.Cache
import Tl.Store.HeldLock
import Tl.Store.Lock
import Tl.Sync.Merge
import Tl.Sync.Ref
import Tl.Sync.Recovery
import Tl.Sync.Local
import Tl.Sync.Remote
import Tl.Sync.AutoSync
import Tl.Cli.Envelope
import Tl.Cli.Init
import Tl.Cli.Project
import Tl.Cli.Sanitize
import Tl.Cli.Render
import Tl.Cli.Resolve
import Tl.Cli.Grammar
import Tl.Cli.Licenses
import Tl.Import.Bulk
import Tl.Cli.Commands
import Tl.Cli.Main
