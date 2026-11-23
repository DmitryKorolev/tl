/- Labels, journal notes, and metadata. -/
import Tl.Cli.Commands.Shared

namespace Tl.Cli

open Tl.Store
open Tl.Kernel
open Tl.Format
open Tl.Crdt
open Lean (Json)

/-! ## label verbs -/

def cmdLabelAdd (dirOverride : Option String) (tok label : String) (actor : String) : TlM CmdOut := do
  if label.trimAscii.isEmpty then
    throw (.mk' .usage "a label must be non-empty — `tl label add <id> <label>`")
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let i ← resolveToken s tok
    -- idempotent: an already-present label appends nothing (mirrors re-close)
    if (s.issueData i).labels.presentElements.contains label then .ok []
    else .ok [.labelAdd i label])
  let i ← MonadExcept.ofExcept (resolveToken ctx.loaded.state tok)
  let status := if parsed.isEmpty then "noop" else "added"
  return { data := Json.mkObj
            [("type", Json.str "label"), ("id", Json.str (displayId i)),
             ("label", Json.str (sanitizeSingle label)), ("status", Json.str status)]
           human := if parsed.isEmpty then s!"{displayId i} already has label '{sanitizeSingle label}'"
                    else s!"Labeled {displayId i} '{sanitizeSingle label}'"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

def cmdLabelRemove (dirOverride : Option String) (tok label : String) (actor : String) : TlM CmdOut := do
  if label.trimAscii.isEmpty then
    throw (.mk' .usage "a label must be non-empty — `tl label remove <id> <label>`")
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let i ← resolveToken s tok
    let lbls := (s.issueData i).labels
    -- presence, not raw add-tags: a non-present label has nothing to retract
    if !lbls.presentElements.contains label then .ok []
    else .ok [.labelRemove i label (lbls.tagsOf label)])
  let i ← MonadExcept.ofExcept (resolveToken ctx.loaded.state tok)
  let status := if parsed.isEmpty then "noop" else "removed"
  return { data := Json.mkObj
            [("type", Json.str "label"), ("id", Json.str (displayId i)),
             ("label", Json.str (sanitizeSingle label)), ("status", Json.str status)]
           human := if parsed.isEmpty then s!"{displayId i} had no label '{sanitizeSingle label}' — nothing to do"
                    else s!"Unlabeled {displayId i} '{sanitizeSingle label}'"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }


/-! ## The notes journal verbs (ADR-0027) -/

/-- The no-secure-deletion disclosure every removal carries (ADR-0027). -/
private def noteRemovalDisclosure : String :=
  "hidden from views; the text remains in the replicated log history and in already-synced clones"

/-- Resolve a `<note-id>` inside one issue's journal (ADR-0027): a full
    canonical tag string (`<hlc>.<replica>.<nonce>`, told apart by shape — its
    two dots) is the always-unique fallback; anything else is a handle prefix
    over the *live* entries, ASCII-case-folded and Crockford-aliased like issue
    ids. A collision refuses with the colliding entries' canonical tags.
    Returns the entry's tag, its stored handle, and whether it is already
    removed.

    A token that *looks* canonical (two dots) but is not a valid stamp — or
    names no entry here — is a bad CLI argument, so it surfaces a `usage` /
    `not-found` error that teaches `tl note list`; it never leaks the codec's
    `malformed-line` code and its "repair the line / --skip-bad" advice, which
    would misread a mistyped argument as log corruption. -/
private def resolveNoteToken (jn : Tl.Crdt.Journal) (noteTok : String) :
    Except Tl.Error (Tl.Crdt.Stamp × String × Bool) := do
  if (noteTok.splitOn ".").length == 3 then
    -- shaped like a canonical tag; parse it ourselves so a malformed one is a
    -- CLI `usage` error, not the wire codec's `malformed-line`
    let tag ← match stampOfTag noteTok with
      | .ok st => pure st
      | .error _ => throw (.mk' .usage
          s!"'{noteTok}' is not a valid note id or canonical tag for this issue — run `tl note list <id>` (or `--all`) to see the note ids")
    match jn.payloadOf tag with
    | some pl => return (tag, pl.handle, !(decide (jn.Visible tag)))
    | none => throw (.mk' .notFound
        s!"no note with tag '{noteTok}' in this issue's journal — `tl note list <id> --all` shows every entry with its tag")
  else
    let norm := normalizeIdToken noteTok
    if norm.isEmpty then
      throw (.mk' .usage
        "note remove needs a <note-id>: a handle (or unambiguous prefix) from `tl note list`, or a full canonical tag")
    let cands := jn.visibleEntries.filterMap (fun (st, pl) =>
      if (normalizeIdToken pl.handle).startsWith norm then some (st, pl.handle) else none)
    match cands with
    | [] => throw (.mk' .notFound
        s!"no visible note matches '{noteTok}' in this issue's journal — `tl note list <id>` shows the handles; a removed entry is reachable by its canonical tag (`--all`)")
    | [(st, h)] => return (st, h, false)
    | _ => throw (.mk' .usage
        (s!"note id '{noteTok}' is ambiguous here (it matches {cands.length} entries) — "
          ++ "use a longer prefix or a full canonical tag: "
          ++ String.intercalate ", " (cands.map (fun (st, _) => tagOfStamp st))))

/-- `tl note add <id> <text>`: append one immutable journal entry (ADR-0027).
    `-` as the text reads stdin (handled at dispatch, the `create` body
    convention). The note id is minted from the record's own stamp
    (`mintNoteId`); the envelope actor rides into the entry payload at fold
    time. Echoes the new entry. -/
def cmdNoteAdd (dirOverride : Option String) (tok text : String) (actor : String) : TlM CmdOut := do
  if text.trimAscii.isEmpty then
    throw (.mk' .usage
      "a note needs text — `tl note add <id> <text>` (`-` reads it from stdin)")
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx stamps => do
    let i ← resolveToken ctx.loaded.state tok
    let some st := stamps.head?
      | .error (.mk' .internal
          "transact provided no stamp for note add — this is a bug in tl; please report it")
    .ok [.noteAdd i (mintNoteId st) text])
  let i ← MonadExcept.ofExcept (resolveToken ctx.loaded.state tok)
  let some (handle, st) := parsed.head?.bind (fun pp =>
      match pp.op with | .noteAdd _ note _ => some (note, pp.stamp) | _ => none)
    | throw (.mk' .internal "note add wrote no record — this is a bug in tl; please report it")
  let entry := noteEntryJson st ⟨handle, text, some actor⟩
  let data := Json.mkObj
    [("id", Json.str (displayId i)), ("note", entry), ("status", Json.str "added")]
  return { data, human := s!"Added note [{handle}] to {displayId i}"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `tl note list <id> [--all]`: the visible journal, oldest first
    (stamp-ascending — the proved kernel order); `--all` adds removed-entry
    placeholders in their true positions (provenance shown, text hidden — the
    log itself is the deliberate escape hatch). -/
def cmdNoteList (dirOverride : Option String) (tok : String) (all skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  let jn := (v.issueData i).notes
  let rows : List (Tl.Crdt.Stamp × Tl.Crdt.NotePayload × Bool) :=
    if all then jn.allEntries
    else jn.visibleEntries.map (fun (st, pl) => (st, pl, false))
  let data := Json.mkObj
    [("id", Json.str (displayId i)), ("count", jnum rows.length),
     ("notes", Json.arr (rows.map (fun (st, pl, rem) => noteEntryJson st pl rem)).toArray)]
  let human :=
    if rows.isEmpty then s!"{displayId i} has no notes"
    else String.intercalate "\n" (rows.map (fun (st, pl, rem) => noteHumanLine st pl rem))
  return { data, human, notes }

/-- `tl note remove <id> <note-id>`: tombstone one entry — exactly the entry
    whose tag the resolved handle names (remove-exactness is a kernel
    theorem). The output carries the honesty disclosure: removal hides the
    entry from materialized views only (ADR-0027, no secure deletion). -/
def cmdNoteRemove (dirOverride : Option String) (tok noteTok : String) (actor : String) : TlM CmdOut := do
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let i ← resolveToken s tok
    let jn := (s.issueData i).notes
    let (tag, handle, alreadyRemoved) ← resolveNoteToken jn noteTok
    if alreadyRemoved then .ok []
    else .ok [.noteRemove i handle (jn.entries.tagsOf tag)])
  let i ← MonadExcept.ofExcept (resolveToken ctx.loaded.state tok)
  -- Report the resolved 16-char handle in every outcome (removed / noop), so
  -- the `note` field shape never depends on whether the write fired. The
  -- noop path (an already-removed entry) carries no op to read it from, so
  -- re-resolve against the folded state — the same resolution the build saw.
  let handle ← MonadExcept.ofExcept (do
    let jn := (ctx.loaded.state.issueData i).notes
    let (_, h, _) ← resolveNoteToken jn noteTok
    pure h)
  let status := if parsed.isEmpty then "noop" else "removed"
  let data := Json.mkObj
    [("id", Json.str (displayId i)), ("note", Json.str (sanitizeSingle handle)),
     ("status", Json.str status), ("disclosure", Json.str noteRemovalDisclosure)]
  let human := (if parsed.isEmpty then
      s!"note [{handle}] in {displayId i} is already removed — nothing to do"
    else s!"Removed note [{handle}] from {displayId i}") ++ s!" ({noteRemovalDisclosure})"
  return { data, human
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `tl label list`: the label vocabulary — every present label with how many
    issues carry it (sorted by name, a deterministic read). -/
def cmdLabelList (dirOverride : Option String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  -- one pass: each present issue's label set is computed once and the counts
  -- accumulate per label into a sorted assoc map; the JSON rows and the human
  -- lines read the same counted list (the old shape re-counted every label
  -- twice, each count rescanning every issue). `insertWith` keeps the list
  -- sorted by label as it goes, so the result is already name-ordered — no
  -- separate sort. An issue's label set is duplicate-free (presentElements of
  -- the OR-Set), so counts stay per-issue. `v.issueData` reads the once-built
  -- data hash (= `s.issueData`, `issueDataH_eq`) — the raw find was O(N) per
  -- issue, Θ(N²) over the label scan.
  let counted : List (String × Nat) := Id.run do
    let mut acc : List (String × Nat) := []
    for i in v.present do
      for l in (v.issueData i).labels.presentElements do
        acc := AssocList.insertWith (· + ·) l 1 acc
    return acc
  let rows := counted.map (fun (l, n) =>
    Json.mkObj [("label", Json.str (sanitizeSingle l)), ("count", jnum n)])
  return { data := Json.mkObj [("count", jnum counted.length), ("labels", Json.arr rows.toArray)]
           human := if counted.isEmpty then "no labels"
                    else String.intercalate "\n" (counted.map (fun (l, n) => s!"{sanitizeSingle l}  {n}"))
           notes }

/-! ## meta (the opaque per-key side-channel — drives nothing, ADR-0002) -/

/-- `tl meta set <id> <key> <value>`: write an opaque metadata value (per-key
    LWW). No theorem touches it (frame lemma); filter/cross-ref only. -/
def cmdMetaSet (dirOverride : Option String) (tok key value : String) (actor : String) : TlM CmdOut := do
  if key.trimAscii.isEmpty then
    throw (.mk' .usage "a meta key must be non-empty — `tl meta set <id> <key> <value>`")
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, _) ← transact d (some actor) 1 (fun ctx _ => do
    let i ← resolveToken ctx.loaded.state tok
    .ok [.metaSet i key (some value)])
  let i ← MonadExcept.ofExcept (resolveToken ctx.loaded.state tok)
  return { data := Json.mkObj
            [("id", Json.str (displayId i)), ("key", Json.str (sanitizeSingle key)),
             ("value", Json.str (sanitizeSingle value)), ("status", Json.str "set")]
           human := s!"set {sanitizeSingle key} on {displayId i}"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `tl meta clear <id> <key>`: tombstone a metadata key. A disclosed noop when
    the key carries no current value. -/
def cmdMetaClear (dirOverride : Option String) (tok key : String) (actor : String) : TlM CmdOut := do
  if key.trimAscii.isEmpty then
    throw (.mk' .usage "a meta key must be non-empty — `tl meta clear <id> <key>`")
  let (d, _, freshNotes) ← Tl.Sync.preWriteRefresh dirOverride
  let (ctx, parsed) ← transact d (some actor) 1 (fun ctx _ => do
    let s := ctx.loaded.state
    let i ← resolveToken s tok
    if (((s.issueData i).metadata.find key).bind (·.value)).join.isNone then .ok []
    else .ok [.metaSet i key none])
  let i ← MonadExcept.ofExcept (resolveToken ctx.loaded.state tok)
  let status := if parsed.isEmpty then "noop" else "cleared"
  return { data := Json.mkObj
            [("id", Json.str (displayId i)), ("key", Json.str (sanitizeSingle key)), ("status", Json.str status)]
           human := if parsed.isEmpty then s!"{displayId i} had no {sanitizeSingle key} — nothing to do"
                    else s!"cleared {sanitizeSingle key} on {displayId i}"
           notes := freshNotes ++ writeNotes ctx ++ (← Tl.Sync.autoSyncLocal d ctx.replica) }

/-- `tl meta get <id> [<key>]`: read one metadata value, or all of an issue's. -/
def cmdMetaGet (dirOverride : Option String) (tok : String) (key : Option String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  let i ← MonadExcept.ofExcept (resolveToken v.state tok)
  let dta := v.issueData i
  match key with
  | some k =>
    let val := ((dta.metadata.find k).bind (·.value)).join
    return { data := Json.mkObj
              [("id", Json.str (displayId i)), ("key", Json.str (sanitizeSingle k)),
               ("value", val.elim Json.null (Json.str ∘ sanitizeSingle))]
             human := val.elim s!"(no {sanitizeSingle k})" sanitizeSingle, notes }
  | none =>
    let pairs := (AMap.keys dta.metadata).filterMap (fun k =>
      ((dta.metadata.find k).bind (·.value)).join.map (fun val => (k, val)))
    let rows := pairs.map (fun (k, val) =>
      Json.mkObj [("key", Json.str (sanitizeSingle k)), ("value", Json.str (sanitizeSingle val))])
    return { data := Json.mkObj
              [("id", Json.str (displayId i)), ("count", jnum pairs.length), ("meta", Json.arr rows.toArray)]
             human := if pairs.isEmpty then s!"{displayId i} has no meta"
                      else String.intercalate "\n" (pairs.map (fun (k, val) => s!"{sanitizeSingle k}: {sanitizeSingle val}")), notes }

/-- `tl meta list [<id>]`: the metadata keys in use — for one issue, or every key
    with how many issues carry it. -/
def cmdMetaList (dirOverride : Option String) (idTok : Option String) (skipBad : Bool) : TlM CmdOut := do
  let v ← loadView dirOverride skipBad
  let notes ← cleanReadNotes v
  match idTok with
  | some tok =>
    let i ← MonadExcept.ofExcept (resolveToken v.state tok)
    let keys := (AMap.keys (v.issueData i).metadata).filter (fun k =>
      (((v.issueData i).metadata.find k).bind (·.value)).join.isSome)
    return { data := Json.mkObj
              [("id", Json.str (displayId i)), ("count", jnum keys.length),
               ("keys", Json.arr (keys.map (Json.str ∘ sanitizeSingle)).toArray)]
             human := if keys.isEmpty then s!"{displayId i} has no meta"
                      else String.intercalate "\n" (keys.map sanitizeSingle), notes }
  | none =>
    let counted : List (String × Nat) := Id.run do
      let mut acc : List (String × Nat) := []
      for i in v.present do
        let dta := v.issueData i
        for k in (AMap.keys dta.metadata) do
          if (((dta.metadata.find k).bind (·.value)).join.isSome) then
            acc := AssocList.insertWith (· + ·) k 1 acc
      return acc
    let rows := counted.map (fun (k, n) =>
      Json.mkObj [("key", Json.str (sanitizeSingle k)), ("count", jnum n)])
    return { data := Json.mkObj [("count", jnum counted.length), ("keys", Json.arr rows.toArray)]
             human := if counted.isEmpty then "no meta in use"
                      else String.intercalate "\n" (counted.map (fun (k, n) => s!"{sanitizeSingle k}  {n}")), notes }

end Tl.Cli
