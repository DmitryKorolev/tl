/- CLI entry points and build information. The command implementations live in
   the family modules below. Release tooling reads the product version here. -/
import Tl.Cli.Commands.Shared
import Tl.Cli.Commands.Sync
import Tl.Cli.Commands.Lists
import Tl.Cli.Commands.Inspect
import Tl.Cli.Commands.Graph
import Tl.Cli.Commands.Lifecycle
import Tl.Cli.Commands.Annotations
import Tl.Cli.Commands.Diagnostics
import Tl.Cli.Commands.Setup
import Tl.Cli.Licenses
import Tl.Build.Provenance

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

/-- The product version (keep in lockstep with lakefile.lean's package
    version; `tl version` is the single user-facing source). -/
def productVersion : String := "0.2.0"

/-- The `build` object of `tl version --json`. `commit` is `null` rather than
    `""` for a development build: an agent branching on provenance should get a
    type-level absence, not an empty string that reads as a real value. -/
def buildProvenanceJson (p : Tl.Build.Provenance) : Json :=
  Json.mkObj
    [("kind", Json.str p.kind.name),
     ("commit", if p.commit.isEmpty then Json.null else Json.str p.commit),
     ("dirty", Json.bool p.dirty),
     ("toolchain", Json.str p.toolchain),
     ("manifestDigest", Json.str p.manifestDigest)]

/-- The human build line, in parity with `buildProvenanceJson` — same facts,
    same order. A development build names no commit because it has none; the
    dirty line says outright that the commit does not describe the binary,
    since that is the case where trusting the commit would mislead. -/
def buildProvenanceHuman (p : Tl.Build.Provenance) : String :=
  let pins := s!"toolchain {p.toolchain}, manifest {(p.manifestDigest.take 12).toString}"
  match p.kind with
  | .development => s!"development build (no source commit stamped) — {pins}"
  | .dirty => s!"dirty build — commit {p.shortCommit} plus uncommitted changes, so it does not describe this binary — {pins}"
  | .clean => s!"clean build — commit {p.shortCommit} — {pins}"

def cmdVersion : CmdOut :=
  let p := Tl.Build.current
  { data := Json.mkObj
      [("version", Json.str productVersion), ("logFormat", jnum supportedVersion),
       ("build", buildProvenanceJson p)]
    human := s!"tl {productVersion} (log format v{supportedVersion})\n{buildProvenanceHuman p}" }

/-- `tl licenses` / `tl --licenses`: the third-party notice, embedded in the
    binary (ADR-0006 compliance deliverable). Human output is the notice
    itself; `--json` wraps the same text so the surface has human/json parity.
    The human string drops the notice's final newline because the stream layer
    prints it with `IO.println` — this keeps the process stdout byte-equal to
    the `THIRD-PARTY-LICENSES` file (spawned-binary test). -/
def cmdLicenses : CmdOut :=
  { data := Json.mkObj [("text", Json.str thirdPartyLicenses)]
    human := if thirdPartyLicenses.endsWith "\n"
             then (thirdPartyLicenses.dropEnd 1).toString else thirdPartyLicenses }

end Tl.Cli
