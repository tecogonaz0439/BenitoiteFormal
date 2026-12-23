/-
Two-repository root resolution (BenitoiteFormal + Benitoite processor),
canonical relative path validation, symlink rejection, and path redaction.
Resolves the split workspace layout (`crates/benitoite-cli/Cargo.toml` in the
processor tree).
-/
import Lean.Data.Json

namespace FormalCore.Repo.Roots
open Lean

inductive RepoRole where
  | formal
  | processor
  deriving BEq, DecidableEq, Repr

def RepoRole.toString : RepoRole → String
  | .formal => "formal"
  | .processor => "processor"

instance : ToJson RepoRole where
  toJson r := .str r.toString

instance : FromJson RepoRole where
  fromJson? j := do
    match ← j.getStr? with
    | "formal" => pure .formal
    | "processor" => pure .processor
    | other => throw s!"unknown repository role: {other}"

structure RepoRoots where
  formal : System.FilePath
  processor : System.FilePath
  deriving Repr

def RepoRoots.path (r : RepoRoots) : RepoRole → System.FilePath
  | .formal => r.formal
  | .processor => r.processor

def RepoRoots.forRole (r : RepoRoots) (role : String) : Except String System.FilePath :=
  match role with
  | "formal" => .ok r.formal
  | "processor" => .ok r.processor
  | other => .error s!"unknown repository role: {other}"

/-- Normalize a POSIX path string by resolving `.` and `..` segments without requiring existence on disk. -/
def normalizePosixPath (raw : String) : String := Id.run do
  let isAbs := raw.startsWith "/"
  let mut stack : Array String := #[]
  for seg in raw.splitOn "/" do
    if seg.isEmpty || seg == "." then
      continue
    else if seg == ".." then
      if !stack.isEmpty && stack.back! != ".." then
        stack := stack.pop
      else if !isAbs then
        stack := stack.push ".."
    else
      stack := stack.push seg
  let joined := String.intercalate "/" stack.toList
  if isAbs then "/" ++ joined else if joined.isEmpty then "." else joined

/-- Resolve a possibly relative `System.FilePath` to a normalized absolute path against `IO.currentDir`. -/
def toAbsPath (p : System.FilePath) : IO System.FilePath := do
  let raw ← if p.isAbsolute then pure p.toString else do
    let cwd ← IO.currentDir
    pure (cwd / p).toString
  return System.FilePath.mk (normalizePosixPath raw)

private partial def findFormalUpwards (dir : System.FilePath) : IO (Option System.FilePath) := do
  let lakefile := dir / "lakefile.lean"
  let rootLean := dir / "Benitoite.lean"
  if (← lakefile.pathExists) && (← rootLean.pathExists) then
    return some (← IO.FS.realPath dir)
  match dir.parent with
  | none => return none
  | some p =>
    if p == dir then return none
    findFormalUpwards p

def resolveFormalRoot : IO System.FilePath := do
  if let some envRoot ← IO.getEnv "BENITOITE_FORMAL_REPO" then
    if !envRoot.isEmpty then
      let p ← toAbsPath (System.FilePath.mk envRoot)
      if (← (p / "lakefile.lean").pathExists) && (← (p / "Benitoite.lean").pathExists) then
        return (← IO.FS.realPath p)
      throw (IO.userError s!"BENITOITE_FORMAL_REPO={envRoot}: missing lakefile.lean or Benitoite.lean")
  let appFound ← try
    let appPath ← IO.appPath
    match appPath.parent with
    | some appDir => findFormalUpwards appDir
    | none => pure none
  catch _ => pure none
  let cwdFound ← try
    let cwd ← IO.currentDir
    findFormalUpwards cwd
  catch _ => pure none
  match appFound, cwdFound with
  | some a, some c =>
    if a != c then
      throw (IO.userError s!"ambiguous BenitoiteFormal root: executable belongs to {a}, current directory is inside {c}; set BENITOITE_FORMAL_REPO explicitly")
    return a
  | some a, none => return a
  | none, some c => return c
  | none, none =>
    throw (IO.userError "could not locate BenitoiteFormal root (missing lakefile.lean + Benitoite.lean)")

/-- Compute candidate processor root path without requiring its manifest (for error redaction). -/
def processorLocation (formal : System.FilePath) : IO System.FilePath := do
  let candidate : System.FilePath ← match (← IO.getEnv "BENITOITE_REPO") with
    | some envRoot => pure (System.FilePath.mk envRoot)
    | none =>
      match formal.parent with
      | some p => pure (p / "Benitoite")
      | none => throw (IO.userError s!"cannot infer sibling Benitoite from {formal}")
  try IO.FS.realPath candidate catch _ => return candidate

/-- Resolve and validate the processor repository root (`crates/benitoite-cli/Cargo.toml`). -/
def resolveProcessorRoot (formal : System.FilePath) : IO System.FilePath := do
  let candidate ← processorLocation formal
  let manifest := candidate / "crates" / "benitoite-cli" / "Cargo.toml"
  let isFile ← try
    let md ← manifest.metadata
    pure (md.type == .file)
  catch _ => pure false
  if !isFile then
    throw (IO.userError s!"processor repository {candidate}: missing crates/benitoite-cli/Cargo.toml")
  IO.FS.realPath candidate

def resolveRoots : IO RepoRoots := do
  let formal ← resolveFormalRoot
  let processor ← resolveProcessorRoot formal
  return { formal, processor }

/-- Resolve only the formal root, for commands that read no processor file (the certificate scan
    generator and its local test). `processor` is the unvalidated candidate location and is used
    only to redact paths in diagnostics. -/
def resolveFormalOnlyRoots : IO RepoRoots := do
  let formal ← resolveFormalRoot
  let processor ← try processorLocation formal catch _ => pure (System.FilePath.mk "")
  return { formal, processor }

/-- Validate a canonical POSIX relative path (no leading '/', no '..', no '.', no '\\', no empty segments). -/
def checkRelative (rel : String) : Except String System.FilePath := do
  if rel.isEmpty then throw "empty relative path"
  if rel.startsWith "/" || rel.contains '\\' then
    throw s!"path must be a relative POSIX path: {rel}"
  let parts := rel.splitOn "/"
  for part in parts do
    if part.isEmpty || part == "." || part == ".." then
      throw s!"non-canonical relative path segment in: {rel}"
  pure (parts.foldl (fun acc seg => acc / System.FilePath.mk seg) (System.FilePath.mk ""))

/-- Verify a relative path under `root` exists and contains no symlinks along its path. -/
def resolveSafeFile (root : System.FilePath) (rel : String) : IO System.FilePath := do
  let _ ← IO.ofExcept (checkRelative rel)
  let parts := rel.splitOn "/"
  let mut cur := root
  for seg in parts do
    cur := cur / seg
    let md ← cur.symlinkMetadata
    if md.type == .symlink then
      throw (IO.userError s!"symlink rejected: {rel}")
  let md ← cur.symlinkMetadata
  if md.type != .file then
    throw (IO.userError s!"expected regular file: {rel}")
  return cur

/-- Redact absolute repository paths in diagnostics (longest prefix first, works even without manifest). -/
def redactRepositoryPaths (formal processor : System.FilePath) (text : String)
    (processorMarker : String := "<wt>") : String :=
  let fStr := formal.toString
  let pStr := processor.toString
  let pairs := if fStr.length >= pStr.length then
    [(fStr, "<formal>"), (pStr, processorMarker)]
  else
    [(pStr, processorMarker), (fStr, "<formal>")]
  pairs.foldl (fun acc (src, dst) => if src.isEmpty then acc else acc.replace src dst) text

def redactPaths (roots : RepoRoots) (text : String) : String :=
  redactRepositoryPaths roots.formal roots.processor text

/-- Single source of truth for exchange document format versions. -/
def exchangeDocumentVersions : List (String × Nat) := [
  ("corpus", 29),
  ("table", 10),
  ("coverage", 8),
  ("coverage-program", 9),
  ("proofQueries", 5),
  ("proofResponses", 5)
]

def exchangeVersionForRole (role : String) : Except String Nat :=
  let key := if role == "builtins" || role == "stdlib" then "table" else role
  match exchangeDocumentVersions.lookup key with
  | some v => .ok v
  | none => .error s!"unknown exchange document role '{role}'"

/-- Version of the proof index envelope (`queries-{n}/index.json`, `certificates-{n}/index.json`).
    The envelope is written by the formal side and is not one of the processor's exchange documents,
    so it is not listed in `exchangeDocumentVersions`. -/
def proofIndexVersion : Nat := 1

end FormalCore.Repo.Roots
