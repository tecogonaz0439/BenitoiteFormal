/-
Filesystem utilities: symlink-free sorted walks, hardlink-first copy for CAS,
atomic directory-based locks, and deterministic gzip compression.
-/
import Lean.Data.Json
import FormalCore.Crypto.Sha256

namespace FormalCore.Sys.Fs
open Lean

/-- Recursively list all regular files under `root`, sorted by relative POSIX path, rejecting symlinks. -/
partial def walkRegularFiles (root : System.FilePath) : IO (Array String) := do
  let rec go (prefixRel : String) (acc : Array String) : IO (Array String) := do
    let dir := if prefixRel.isEmpty then root else root / prefixRel
    let entries ← dir.readDir
    let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
    let mut out := acc
    for e in sorted do
      let rel := if prefixRel.isEmpty then e.fileName else s!"{prefixRel}/{e.fileName}"
      let md ← e.path.symlinkMetadata
      if md.type == .symlink then
        throw (IO.userError s!"symlink rejected under {root}: {rel}")
      else if md.type == .dir then
        out ← go rel out
      else if md.type == .file then
        out := out.push rel
    return out
  let files ← go "" #[]
  return files.qsort (· < ·)

/-- Streaming constant-memory file copy. -/
def copyFile (src dst : System.FilePath) : IO Unit := do
  if let some p := dst.parent then IO.FS.createDirAll p
  let hin ← IO.FS.Handle.mk src .read
  let hout ← IO.FS.Handle.mk dst .write
  repeat do
    let chunk ← hin.read 65536
    if chunk.isEmpty then break
    hout.write chunk

/-- Prefer hardlink on the same filesystem (0 extra disk space / instant CAS staging), fallback to copy. -/
def hardlinkOrCopy (src dst : System.FilePath) : IO Unit := do
  if let some p := dst.parent then IO.FS.createDirAll p
  if (← dst.pathExists) then IO.FS.removeFile dst
  try
    IO.FS.hardLink src dst
  catch _ =>
    copyFile src dst

/-- Copy a directory tree without symlinks, using hardlinks when possible. -/
def mirrorTree (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  let files ← walkRegularFiles src
  for rel in files do
    hardlinkOrCopy (src / rel) (dst / rel)

/-- Ensure output directory is either newly created or completely empty (and not a symlink). -/
def ensureFreshDir (dir : System.FilePath) : IO Unit := do
  if (← dir.pathExists) then
    let md ← dir.symlinkMetadata
    if md.type != .dir then
      throw (IO.userError s!"output path is not a directory: {dir}")
    let entries ← dir.readDir
    if !entries.isEmpty then
      throw (IO.userError s!"output directory is not empty: {dir}")
  else
    IO.FS.createDirAll dir

/-- Atomic POSIX directory lock (`mkdir` is atomic across macOS/Linux). -/
def withDirLock (lockDir : System.FilePath) (ownerMeta : Json) (action : IO α) : IO α := do
  if let some p := lockDir.parent then IO.FS.createDirAll p
  try
    IO.FS.createDir lockDir
  catch e =>
    throw (IO.userError s!"lock already held at {lockDir}: {e}")
  try
    IO.FS.writeFile (lockDir / "owner.json") (ownerMeta.pretty ++ "\n")
    action
  finally
    try
      if (← (lockDir / "owner.json").pathExists) then
        IO.FS.removeFile (lockDir / "owner.json")
      IO.FS.removeDir lockDir
    catch _ => pure ()

/-- Whether anything (also a broken symbolic link) is at `p`. Only a
    missing entry (`ENOENT`) is `false`; any other failure to read its
    attributes (permissions, a loop of links, a path component that is
    not a directory) is an error, never taken for absence. -/
def entryExists (p : System.FilePath) : IO Bool := do
  match ← p.symlinkMetadata.toBaseIO with
  | .ok _ => pure true
  | .error (.noFileOrDirectory ..) => pure false
  | .error e => throw (IO.userError s!"cannot read the attributes of {p}: {e}")

/-- Remove `p` and everything under it with `rm -rf`. Returns the problem
    when `rm` fails or something is still at `p` afterwards (or that
    cannot be told), and `none` once nothing is there. Never throws. -/
def removeTreeProblem (p : System.FilePath) : IO (Option String) := do
  try
    let r ← IO.Process.output { cmd := "rm", args := #["-rf", p.toString] }
    if r.exitCode != 0 then
      return some s!"removing {p} failed (rm exited {r.exitCode}): {r.stderr.trimAscii}"
    match ← p.symlinkMetadata.toBaseIO with
    | .error (.noFileOrDirectory ..) => return none
    | .error e => return some s!"removing {p}: whether it is gone cannot be read: {e}"
    | .ok _ => return some s!"removing {p} left it in place"
  catch e =>
    return some s!"removing {p} failed: {e}"

/-- Run `body`, then `cleanup` whether `body` succeeded or failed. A
    cleanup that reports a problem (or throws) fails the call: after a
    successful `body` with the cleanup's problem; after a failed `body`
    with `body`'s error followed by the cleanup's problem, so the first
    failure is kept and the second is not lost. -/
def withCleanup (body : IO α) (cleanup : IO (Option String)) : IO α := do
  let r ← body.toBaseIO
  let c ← try cleanup catch e => pure (some (toString e))
  match r, c with
  | .ok a, none => pure a
  | .ok _, some m => throw (IO.userError s!"cleanup failed: {m}")
  | .error e, none => throw e
  | .error e, some m => throw (IO.userError s!"{e}\n(cleanup also failed: {m})")

/-- Run `body`, then remove `dir` (`removeTreeProblem`), as `withCleanup`. -/
def withRemovedAfter (dir : System.FilePath) (body : IO α) : IO α :=
  withCleanup body (removeTreeProblem dir)

/-- Create `dirs` (below `root`), then run `body`, removing `root` afterwards
    as `withRemovedAfter`. The directories are created inside the removal,
    so a failure to create one does not leave the part already created. -/
def withFreshDirs (root : System.FilePath) (dirs : Array System.FilePath) (body : IO α) : IO α :=
  withRemovedAfter root do
    for d in dirs do IO.FS.createDirAll d
    body

/-- Deterministically gzip `src` into `dst` (mtime=0 via `gzip -n`). -/
def gzipFile (src dst : System.FilePath) : IO Unit := do
  if let some p := dst.parent then IO.FS.createDirAll p
  let r ← IO.Process.output {
    cmd := "/bin/sh",
    args := #["-c", "exec gzip -n -c \"$1\" > \"$2\"", "--", src.toString, dst.toString]
  }
  if r.exitCode != 0 then
    throw (IO.userError s!"gzip failed for {src}: {r.stderr}")

/-- Hash every regular file under `root` in deterministic order. -/
def hashTree (root : System.FilePath) : IO (Array (String × Nat × String)) := do
  let files ← walkRegularFiles root
  let mut out : Array (String × Nat × String) := Array.mkEmpty files.size
  for rel in files do
    let (sz, sha) ← FormalCore.Crypto.Sha256.hashFile (root / rel)
    out := out.push (rel, sz, sha)
  return out

end FormalCore.Sys.Fs
