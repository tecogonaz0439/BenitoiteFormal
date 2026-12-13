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
  let out ← IO.Process.output { cmd := "ln", args := #[src.toString, dst.toString] }
  if out.exitCode != 0 then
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
