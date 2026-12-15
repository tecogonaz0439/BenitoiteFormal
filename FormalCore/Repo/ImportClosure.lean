/-
Automatic transitive Lean 4 `import` + compile-time embedded-data (`include_str` / `IO.FS.readFile`)
closure extraction and full Cargo workspace Rust source closure hashing.
Provides architecture-independent, commit-independent semantic tool identity for CAS.
-/
import Std.Data.HashSet
import FormalCore.Crypto.Sha256

namespace FormalCore.Repo.ImportClosure
open FormalCore.Crypto

private def trimAscii (s : String) : String := s.trimAscii.toString

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/--
Extract all module names imported by a Lean source file.
Handles `import A`, `import A B` (multi-module lines), `public/private/meta/all import`.
-/
def parseImports (content : String) : Array String := Id.run do
  let mut result : Array String := #[]
  let mut inBlockComment : Nat := 0
  for rawLine in content.splitOn "\n" do
    let line := trimAscii rawLine
    if inBlockComment > 0 then
      if hasSubstr line "-/" then
        inBlockComment := inBlockComment - 1
      continue
    if line.startsWith "/-" then
      if !hasSubstr line "-/" then
        inBlockComment := inBlockComment + 1
      continue
    if line.isEmpty || line.startsWith "--" || line.startsWith "module" || line.startsWith "prelude" then
      continue
    let code := match line.splitOn "--" with
      | head :: _ => trimAscii head
      | [] => ""
    if code.isEmpty then continue
    let tokens := (code.splitOn " ").filter (!·.isEmpty)
    let mods? : Option (List String) := match tokens with
      | "import" :: "all" :: ms => if ms.isEmpty then none else some ms
      | "import" :: ms => if ms.isEmpty then none else some ms
      | "public" :: "import" :: "all" :: ms => if ms.isEmpty then none else some ms
      | "public" :: "import" :: ms => if ms.isEmpty then none else some ms
      | "private" :: "import" :: ms => if ms.isEmpty then none else some ms
      | "meta" :: "import" :: ms => if ms.isEmpty then none else some ms
      | "public" :: "meta" :: "import" :: ms => if ms.isEmpty then none else some ms
      | _ => none
    match mods? with
    | some ms =>
      for m in ms do result := result.push m
    | none =>
      -- Lean requires all `import` lines in the module header; stop at first declaration
      break
  return result

private def startsWithAt (cs : Array Char) (idx : Nat) (pat : Array Char) : Bool := Id.run do
  if idx + pat.size > cs.size then return false
  for j in [:pat.size] do
    if cs[idx + j]! != pat[j]! then return false
  return true

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.'

private def normalizeRelUnderRoot (baseDirRel : String) (relExpr : String) (ctx : String) :
    Except String String := do
  let mut stack : Array String := #[]
  if !baseDirRel.isEmpty then
    for seg in baseDirRel.splitOn "/" do
      if !seg.isEmpty && seg != "." then
        stack := stack.push seg
  for seg in relExpr.splitOn "/" do
    if seg.isEmpty || seg == "." then
      continue
    else if seg == ".." then
      if stack.isEmpty then
        throw s!"{ctx}: relative path '{relExpr}' escapes repository root"
      stack := stack.pop
    else
      stack := stack.push seg
  if stack.isEmpty then
    throw s!"{ctx}: resolved empty path for '{relExpr}'"
  return String.intercalate "/" stack.toList

private def parentRelDir (relPath : String) : String :=
  match (relPath.splitOn "/").reverse with
  | _ :: revParents => String.intercalate "/" revParents.reverse
  | [] => ""

private def lineIndent (line : String) : Nat :=
  (line.toList.takeWhile (fun c => c == ' ' || c == '\t')).length

/--
Verify that every `IO.FS.readFile` call in `tests/CertificateScan.lean` lies strictly inside the
indented `if let some directory := directory then` block guarded by `IO.getEnv "BENITOITE_MEASURE_FIXTURE"`.
-/
private def allCallsInsideIndentBlock (content guardNeedle branchNeedle callNeedle : String)
    (expectedCount : Nat) : Except String Unit := do
  let lines := content.splitOn "\n"
  let mut sawGuard := false
  let mut inBranch := false
  let mut branchIndent : Nat := 0
  let mut insideCount : Nat := 0
  let mut outsideCount : Nat := 0
  for rawLine in lines do
    let trimmed := trimAscii rawLine
    if inBranch && !trimmed.isEmpty && !trimmed.startsWith "--" then
      if lineIndent rawLine <= branchIndent then
        inBranch := false
    if hasSubstr rawLine guardNeedle then
      sawGuard := true
    else if sawGuard && !inBranch && hasSubstr rawLine branchNeedle then
      inBranch := true
      branchIndent := lineIndent rawLine
    if hasSubstr rawLine callNeedle && !trimmed.startsWith "--" then
      if inBranch then insideCount := insideCount + 1
      else outsideCount := outsideCount + 1
  if !sawGuard then
    throw s!"missing guard '{guardNeedle}'"
  if outsideCount > 0 then
    throw s!"found {outsideCount} '{callNeedle}' call(s) outside guarded branch '{branchNeedle}'"
  if insideCount != expectedCount then
    throw s!"expected exactly {expectedCount} '{callNeedle}' call(s) inside guarded branch, found {insideCount}"
  return ()

/--
Verify that the single `IO.FS.Handle.mk` in `tests/refinement_type_audit.lean` lies inside the
`run_cmd do` block AFTER the early-return `BENITOITE_TYPE_AUDIT_AXIOMS_ONLY` guard.
-/
private def allCallsAfterEarlyReturn (content guardNeedle callNeedle : String)
    (expectedCount : Nat) : Except String Unit := do
  let lines := content.splitOn "\n"
  let mut inGuardedBlock := false
  let mut insideCount : Nat := 0
  let mut outsideCount : Nat := 0
  for rawLine in lines do
    let trimmed := trimAscii rawLine
    if inGuardedBlock && !trimmed.isEmpty && !trimmed.startsWith "--" && lineIndent rawLine == 0 then
      inGuardedBlock := false
    if hasSubstr rawLine guardNeedle && hasSubstr rawLine "then return" then
      inGuardedBlock := true
    if hasSubstr rawLine callNeedle && !trimmed.startsWith "--" then
      if inGuardedBlock then insideCount := insideCount + 1
      else outsideCount := outsideCount + 1
  if outsideCount > 0 then
    throw s!"found {outsideCount} '{callNeedle}' call(s) outside early-return guard '{guardNeedle}'"
  if insideCount != expectedCount then
    throw s!"expected exactly {expectedCount} '{callNeedle}' call(s) after guard, found {insideCount}"
  return ()

/--
Strict call-shape, guard-containment, and exact-count allowlist for compile-time metaprogramming IO.
Instead of allowing an entire file, each entry pins the exact file, lexical containment inside the
env-gated branch, call shape, and exact occurrence count so moving or adding even one call fails loudly!
-/
private def checkAllowlistedMetaRead (leanRelPath content : String)
    (readCalls : Array (String × String)) : Except String Unit := do
  if readCalls.isEmpty then return ()
  if leanRelPath == "tests/CertificateScan.lean" then
    if readCalls.size != 3 then
      throw s!"{leanRelPath}: expected exactly 3 BENITOITE_MEASURE_FIXTURE readFile calls, found {readCalls.size}"
    for (kind, snippet) in readCalls do
      if kind != "IO.FS.readFile" || !hasSubstr snippet "(root / " then
        throw s!"{leanRelPath}: unallowlisted compile-time read '{kind}' ({snippet})"
    match allCallsInsideIndentBlock content
        "IO.getEnv \"BENITOITE_MEASURE_FIXTURE\"" "if let some " "IO.FS.readFile" 3 with
    | .ok () => return ()
    | .error e => throw s!"{leanRelPath}: {e}"
  if leanRelPath == "tests/refinement_type_audit.lean" then
    if readCalls.size != 1 then
      throw s!"{leanRelPath}: expected exactly 1 BENITOITE_TYPE_AUDIT_AXIOMS_ONLY Handle.mk call, found {readCalls.size}"
    let (kind, _) := readCalls[0]!
    if kind != "IO.FS.Handle.mk" then
      throw s!"{leanRelPath}: unallowlisted compile-time IO call '{kind}'"
    match allCallsAfterEarlyReturn content
        "IO.getEnv \"BENITOITE_TYPE_AUDIT_AXIOMS_ONLY\"" "IO.FS.Handle.mk" 1 with
    | .ok () => return ()
    | .error e => throw s!"{leanRelPath}: {e}"
  let (kind, snippet) := readCalls[0]!
  throw s!"{leanRelPath}: unparseable compile-time {kind} in metaprogramming file ({snippet})"

private def checkAllowlistedMetaProc (leanRelPath : String)
    (procCalls : Array (String × String)) : Except String Unit := do
  if procCalls.isEmpty then return ()
  if leanRelPath == "Benitoite/Exchange/StandardSource.lean" then
    -- Exactly 1 `IO.Process.run {cmd := "sha256sum"}` call over the already-hashed catalog.json
    if procCalls.size != 1 then
      throw s!"{leanRelPath}: expected exactly 1 compile-time sha256sum IO.Process.run call, found {procCalls.size}"
    let (kind, snippet) := procCalls[0]!
    if kind != "IO.Process.run" || !hasSubstr snippet "\"sha256sum\"" then
      throw s!"{leanRelPath}: unallowlisted compile-time process call '{kind}' ({snippet})"
    return ()
  let (kind, snippet) := procCalls[0]!
  throw s!"{leanRelPath}: unallowlisted compile-time {kind} in metaprogramming file ({snippet})"

private def sliceSnippet (cs : Array Char) (start len : Nat) : String :=
  let endIdx := min cs.size (start + len)
  String.ofList (cs.extract start endIdx).toList

/--
Extract compile-time embedded data file paths referenced relative to `leanRelPath`'s parent directory,
properly skipping Lean comments (`-- ...`, nested `/- ... -/`), char literals, and string literals:
1. `include_str "<rel>"` / `include_str% "<rel>"` — fails loudly if non-literal or unparseable.
2. Metaprogramming markers (`elab `, `elab_rules`, `@[command_elab]`, `@[term_elab]`, `run_cmd`,
   `#eval`, `initialize `, `builtin_initialize`) + compile-time file/process calls
   (`IO.FS.readFile`, `IO.FS.readBinFile`, `IO.FS.Handle.mk`, `IO.FS.lines`, unqualified `readFile`/
   `readBinFile`/`Handle.mk`/`lines` after `open IO.FS`, and `IO.Process.{run,output,spawn}`) —
   enforces exact `(file, call-shape, exact-count)` allowlist.
-/
def parseEmbeddedDataPaths (leanRelPath content : String) : Except String (Array String) := do
  let parentDir := parentRelDir leanRelPath
  let cs := content.toList.toArray
  let n := cs.size
  let patInc1 := "include_str".toList.toArray
  let patInc2 := "include_str%".toList.toArray
  let patElab := "elab ".toList.toArray
  let patElabRules := "elab_rules".toList.toArray
  let patCmdElab := "@[command_elab]".toList.toArray
  let patTermElab := "@[term_elab]".toList.toArray
  let patRunCmd := "run_cmd".toList.toArray
  let patHashEval := "#eval".toList.toArray
  let patInit := "initialize ".toList.toArray
  let patBuiltinInit := "builtin_initialize".toList.toArray
  let patOpenIoFs := "open IO.FS".toList.toArray
  let patReadDir := "IO.FS.readFile (dir / ".toList.toArray
  let patReadFile := "IO.FS.readFile".toList.toArray
  let patReadBin := "IO.FS.readBinFile".toList.toArray
  let patHandleMk := "IO.FS.Handle.mk".toList.toArray
  let patLines := "IO.FS.lines".toList.toArray
  let patUnqRead := "readFile".toList.toArray
  let patUnqReadBin := "readBinFile".toList.toArray
  let patUnqHandle := "Handle.mk".toList.toArray
  let patUnqLines := "lines".toList.toArray
  let patProcRun := "IO.Process.run".toList.toArray
  let patProcOut := "IO.Process.output".toList.toArray
  let patProcSpawn := "IO.Process.spawn".toList.toArray
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLineComment := false
  let mut inString := false
  let mut escaped := false
  let mut sawMeta := false
  let mut sawOpenIoFs := false
  let mut includePaths : Array String := #[]
  let mut readPaths : Array String := #[]
  let mut unparseableReads : Array (String × String) := #[]
  let mut unallowedProcs : Array (String × String) := #[]
  let prevBoundary (idx : Nat) : Bool :=
    idx == 0 || !isIdentChar cs[idx - 1]!
  let nextBoundary (idx : Nat) : Bool :=
    idx >= n || !isIdentChar cs[idx]!
  while i < n do
    let c := cs[i]!
    if inLineComment then
      if c == '\n' then inLineComment := false
      i := i + 1
    else if blockDepth > 0 then
      if i + 1 < n && c == '/' && cs[i + 1]! == '-' then
        blockDepth := blockDepth + 1; i := i + 2
      else if i + 1 < n && c == '-' && cs[i + 1]! == '/' then
        blockDepth := blockDepth - 1; i := i + 2
      else
        i := i + 1
    else if inString then
      if escaped then escaped := false; i := i + 1
      else if c == '\\' then escaped := true; i := i + 1
      else if c == '"' then inString := false; i := i + 1
      else i := i + 1
    else
      if i + 1 < n && c == '/' && cs[i + 1]! == '-' then
        blockDepth := 1; i := i + 2
      else if i + 1 < n && c == '-' && cs[i + 1]! == '-' then
        inLineComment := true; i := i + 2
      else if c == '"' then
        inString := true; i := i + 1
      else if c == '\'' && prevBoundary i then
        if i + 2 < n && cs[i + 1]! == '\\' && i + 3 < n && cs[i + 3]! == '\'' then
          i := i + 4
        else if i + 2 < n && cs[i + 1]! != '\\' && cs[i + 2]! == '\'' then
          i := i + 3
        else
          i := i + 1
      else if prevBoundary i && startsWithAt cs i patOpenIoFs && nextBoundary (i + patOpenIoFs.size) then
        sawOpenIoFs := true
        i := i + patOpenIoFs.size
      else if prevBoundary i && (
          startsWithAt cs i patElab ||
          (startsWithAt cs i patElabRules && nextBoundary (i + patElabRules.size)) ||
          startsWithAt cs i patCmdElab ||
          startsWithAt cs i patTermElab ||
          (startsWithAt cs i patRunCmd && nextBoundary (i + patRunCmd.size)) ||
          (startsWithAt cs i patHashEval && nextBoundary (i + patHashEval.size)) ||
          startsWithAt cs i patInit ||
          (startsWithAt cs i patBuiltinInit && nextBoundary (i + patBuiltinInit.size))) then
        sawMeta := true
        i := i + 4
      else if prevBoundary i && (
          (startsWithAt cs i patInc2 && nextBoundary (i + patInc2.size)) ||
          (startsWithAt cs i patInc1 && nextBoundary (i + patInc1.size))) then
        let step := if startsWithAt cs i patInc2 then patInc2.size else patInc1.size
        let mut j := i + step
        while j < n && (cs[j]! == ' ' || cs[j]! == '\t' || cs[j]! == '\n' || cs[j]! == '\r') do j := j + 1
        if j < n && cs[j]! == '"' then
          j := j + 1
          let mut lit : Array Char := #[]
          while j < n && cs[j]! != '"' do
            if cs[j]! == '\\' && j + 1 < n then
              lit := lit.push cs[j + 1]!
              j := j + 2
            else
              lit := lit.push cs[j]!
              j := j + 1
          if j < n && cs[j]! == '"' && !lit.isEmpty then
            let norm ← normalizeRelUnderRoot parentDir (String.ofList lit.toList) leanRelPath
            includePaths := includePaths.push norm
            i := j + 1
          else
            throw s!"{leanRelPath}: empty or unterminated include_str literal"
        else
          throw s!"{leanRelPath}: unparseable non-literal include_str expression (cannot verify compile-time input closure)"
      else if prevBoundary i && startsWithAt cs i patReadDir then
        let mut j := i + patReadDir.size
        let mut exprChars : Array Char := #[]
        while j < n && cs[j]! != ')' do
          exprChars := exprChars.push cs[j]!
          j := j + 1
        if j < n && cs[j]! == ')' then
          let expr := String.ofList exprChars.toList
          let rawSegs := expr.splitOn "/"
          let mut pathSegs : Array String := #[]
          let mut valid := true
          for rs in rawSegs do
            let t := trimAscii rs
            if t.startsWith "\"" && t.endsWith "\"" && t.length >= 2 then
              pathSegs := pathSegs.push ((t.drop 1).dropEnd 1).toString
            else
              valid := false
          if valid && !pathSegs.isEmpty then
            let norm ← normalizeRelUnderRoot parentDir (String.intercalate "/" pathSegs.toList) leanRelPath
            readPaths := readPaths.push norm
          else
            unparseableReads := unparseableReads.push ("IO.FS.readFile", s!"(dir / {expr})")
          i := j + 1
        else
          unparseableReads := unparseableReads.push ("IO.FS.readFile", "unterminated (dir / ...)")
          i := i + patReadDir.size
      else if prevBoundary i && startsWithAt cs i patReadFile && nextBoundary (i + patReadFile.size) then
        unparseableReads := unparseableReads.push ("IO.FS.readFile", sliceSnippet cs i 48)
        i := i + patReadFile.size
      else if prevBoundary i && startsWithAt cs i patReadBin && nextBoundary (i + patReadBin.size) then
        unparseableReads := unparseableReads.push ("IO.FS.readBinFile", sliceSnippet cs i 48)
        i := i + patReadBin.size
      else if prevBoundary i && startsWithAt cs i patHandleMk && nextBoundary (i + patHandleMk.size) then
        unparseableReads := unparseableReads.push ("IO.FS.Handle.mk", sliceSnippet cs i 48)
        i := i + patHandleMk.size
      else if prevBoundary i && startsWithAt cs i patLines && nextBoundary (i + patLines.size) then
        unparseableReads := unparseableReads.push ("IO.FS.lines", sliceSnippet cs i 48)
        i := i + patLines.size
      else if sawOpenIoFs && prevBoundary i && startsWithAt cs i patUnqRead && nextBoundary (i + patUnqRead.size) then
        unparseableReads := unparseableReads.push ("readFile", sliceSnippet cs i 48)
        i := i + patUnqRead.size
      else if sawOpenIoFs && prevBoundary i && startsWithAt cs i patUnqReadBin && nextBoundary (i + patUnqReadBin.size) then
        unparseableReads := unparseableReads.push ("readBinFile", sliceSnippet cs i 48)
        i := i + patUnqReadBin.size
      else if sawOpenIoFs && prevBoundary i && startsWithAt cs i patUnqHandle && nextBoundary (i + patUnqHandle.size) then
        unparseableReads := unparseableReads.push ("Handle.mk", sliceSnippet cs i 48)
        i := i + patUnqHandle.size
      else if sawOpenIoFs && prevBoundary i && startsWithAt cs i patUnqLines && nextBoundary (i + patUnqLines.size) then
        -- Only flag unqualified `lines` when applied to an argument (not variable bindings/projections like `let lines :=`, `lines :`, `lines.size`)
        let mut k := i + patUnqLines.size
        while k < n && (cs[k]! == ' ' || cs[k]! == '\t') do k := k + 1
        let looksLikeCall :=
          if k >= n then false
          else
            let ch := cs[k]!
            ch == '(' || ch == '"' || isIdentChar ch
        if looksLikeCall then
          unparseableReads := unparseableReads.push ("lines", sliceSnippet cs i 48)
        i := i + patUnqLines.size
      else if prevBoundary i && startsWithAt cs i patProcRun && nextBoundary (i + patProcRun.size) then
        unallowedProcs := unallowedProcs.push ("IO.Process.run", sliceSnippet cs i 48)
        i := i + patProcRun.size
      else if prevBoundary i && startsWithAt cs i patProcOut && nextBoundary (i + patProcOut.size) then
        unallowedProcs := unallowedProcs.push ("IO.Process.output", sliceSnippet cs i 48)
        i := i + patProcOut.size
      else if prevBoundary i && startsWithAt cs i patProcSpawn && nextBoundary (i + patProcSpawn.size) then
        unallowedProcs := unallowedProcs.push ("IO.Process.spawn", sliceSnippet cs i 48)
        i := i + patProcSpawn.size
      else
        i := i + 1
  if sawMeta then
    checkAllowlistedMetaRead leanRelPath content unparseableReads
    checkAllowlistedMetaProc leanRelPath unallowedProcs
    return includePaths ++ readPaths
  else
    return includePaths

/-- Convert a Lean module name (`Foo.Bar.Baz`) to its relative file path (`Foo/Bar/Baz.lean`). -/
def moduleToRelPath (modName : String) : String :=
  (modName.replace "." "/") ++ ".lean"

structure FileFingerprint where
  relPath : String
  bytes : Nat
  sha256 : String
  deriving BEq, Repr

private def finalizeLeanClosure (formalRoot : System.FilePath) (relPaths : Array String) :
    IO (String × Array FileFingerprint) := do
  let sorted := (relPaths.toList.eraseDups).toArray.qsort (· < ·)
  let mut fps : Array FileFingerprint := Array.mkEmpty sorted.size
  let mut hasher := Sha256.init
  for rel in sorted do
    let full := formalRoot / rel
    if !(← full.pathExists) then
      throw (IO.userError s!"leanSourceClosure: missing required closure file '{rel}' under {formalRoot}")
    let md ← full.symlinkMetadata
    if md.type == .symlink then
      throw (IO.userError s!"leanSourceClosure: symlink rejected '{rel}'")
    let (sz, digest) ← Sha256.hashFile full
    fps := fps.push { relPath := rel, bytes := sz, sha256 := digest }
    hasher := Sha256.update hasher s!"{rel}\t{sz}\t{digest}\n".toUTF8
  return (Sha256.finishHex hasher, fps)

/--
Modules excluded from semantic (task-key) digests, declared by module name:
the process monitor decides how a stage is watched and killed (RSS
sampling, memory-limit enforcement, `memoryMeasured`/`oomKilled`, the
cgroup path), never what its uncaptured result is. Changing it must not
invalidate passed results; its freshness is checked separately against
the full closure (machine-local build receipts), and `--final --fresh`
execution exercises it. The `policy-selftest` stage, which tests the
whole tool including the monitor, is the one exception and uses the full
closure digest instead.

Exclusion is per declared module only: import tracing still walks
through an excluded module, and anything it imports stays in the digest
unless that module is itself declared here, so new result-deciding code
can never leave the key by being imported from the monitor.
-/
def semanticExcludedModules : List String :=
  ["FormalCore.Sys.ProcessMonitor"]

/-- Whether a closure-relative path belongs to a semantically excluded
    module (see `semanticExcludedModules`). -/
def semanticExcludedRelPath (rel : String) : Bool :=
  semanticExcludedModules.any (fun m => rel == moduleToRelPath m)

/-- Native (C) source attached to a Lean module file in closures, when the
    module's `extern` declarations are implemented by a sibling C file. -/
def nativeSourceForLeanRel (rel : String) : Option String :=
  match rel with
  | "FormalCore/Sys/ProcessExec.lean" => some "FormalCore/Sys/process_exec.c"
  | _ => none

/-- Recompute a closure digest from fingerprints with the semantically
    excluded files (see `semanticExcludedRelPath`) removed. The fingerprints
    must already be sorted, as returned by the closure functions. -/
def semanticDigestOfFingerprints (fps : Array FileFingerprint) : String :=
  let hasher := fps.foldl (fun h fp =>
    if semanticExcludedRelPath fp.relPath then h
    else Sha256.update h s!"{fp.relPath}\t{fp.bytes}\t{fp.sha256}\n".toUTF8) Sha256.init
  Sha256.finishHex hasher

private partial def traceLeanQueue (formalRoot : System.FilePath)
    (initQueue : List String) (initRelPaths : Array String) :
    IO (Array String) := do
  let mut visited : Std.HashSet String := {}
  let mut queue : List String := initQueue
  let mut relPaths : Array String := initRelPaths
  while !queue.isEmpty do
    match queue with
    | [] => break
    | m :: rest =>
      queue := rest
      if visited.contains m then continue
      visited := visited.insert m
      let rel := moduleToRelPath m
      let full := formalRoot / rel
      if (← full.pathExists) then
        relPaths := relPaths.push rel
        -- The C helper implementing a module's `extern` declarations is
        -- part of every full closure that reaches the module, so
        -- stale-binary checks see it.
        if let some nativeRel := nativeSourceForLeanRel rel then
          if (← (formalRoot / nativeRel).pathExists) then
            relPaths := relPaths.push nativeRel
        let content ← IO.FS.readFile full
        let embedded ← IO.ofExcept (parseEmbeddedDataPaths rel content)
        for emb in embedded do
          if !(← (formalRoot / emb).pathExists) then
            throw (IO.userError s!"leanSourceClosure: missing compile-time embedded file '{emb}' referenced by '{rel}'")
          relPaths := relPaths.push emb
        for dep in parseImports content do
          if !visited.contains dep then
            queue := dep :: queue
  return relPaths

/--
Compute the exact transitive local Lean source closure starting from `rootModules`
plus `lean-toolchain`, `lakefile.lean`, `lake-manifest.json`, every automatically discovered
compile-time embedded data file (`include_str` / elaborator `readFile`), and any `extraDataFiles`.
Fails loudly if a root module, declared `extraDataFile`, embedded file, or unparseable
compile-time file/process read is encountered!
Returns `(combinedSha256, sortedFileFingerprints)`.
-/
def leanSourceClosure (formalRoot : System.FilePath)
    (rootModules : List String) (extraDataFiles : List String := []) :
    IO (String × Array FileFingerprint) := do
  if rootModules.isEmpty then
    throw (IO.userError "leanSourceClosure: rootModules cannot be empty")
  let mut relPaths : Array String := #["lean-toolchain", "lakefile.lean", "lake-manifest.json"]
  for extra in extraDataFiles do
    let full := formalRoot / extra
    if !(← full.pathExists) then
      throw (IO.userError s!"leanSourceClosure: missing declared extraDataFile '{extra}' under {formalRoot}")
    relPaths := relPaths.push extra
  for rm in rootModules do
    let rel := moduleToRelPath rm
    if !(← (formalRoot / rel).pathExists) then
      throw (IO.userError s!"leanSourceClosure: missing root module file '{rel}' under {formalRoot}")
  let finalRels ← traceLeanQueue formalRoot rootModules relPaths
  finalizeLeanClosure formalRoot finalRels

/--
Compute the exact transitive local Lean source closure starting directly from `.lean` file paths
relative to `formalRoot` (e.g., `tests/CertificateScan.lean`, `tests/RecordProjection.lean`,
`tests/refinement_type_audit.lean`), tracing all `import`s and compile-time embedded files.
-/
def leanFileClosure (formalRoot : System.FilePath)
    (rootFiles : List String) (extraDataFiles : List String := []) :
    IO (String × Array FileFingerprint) := do
  if rootFiles.isEmpty then
    throw (IO.userError "leanFileClosure: rootFiles cannot be empty")
  let mut relPaths : Array String := #["lean-toolchain", "lakefile.lean", "lake-manifest.json"]
  for extra in extraDataFiles do
    let full := formalRoot / extra
    if !(← full.pathExists) then
      throw (IO.userError s!"leanFileClosure: missing declared extraDataFile '{extra}' under {formalRoot}")
    relPaths := relPaths.push extra
  let mut initMods : List String := []
  for rf in rootFiles do
    let full := formalRoot / rf
    if !(← full.pathExists) then
      throw (IO.userError s!"leanFileClosure: missing root file '{rf}' under {formalRoot}")
    let md ← full.symlinkMetadata
    if md.type == .symlink then
      throw (IO.userError s!"leanFileClosure: symlink rejected '{rf}'")
    relPaths := relPaths.push rf
    let content ← IO.FS.readFile full
    let embedded ← IO.ofExcept (parseEmbeddedDataPaths rf content)
    for emb in embedded do
      if !(← (formalRoot / emb).pathExists) then
        throw (IO.userError s!"leanFileClosure: missing compile-time embedded file '{emb}' referenced by '{rf}'")
      relPaths := relPaths.push emb
    for dep in parseImports content do
      initMods := dep :: initMods
  let finalRels ← traceLeanQueue formalRoot initMods relPaths
  finalizeLeanClosure formalRoot finalRels

/-- Parse `[workspace]` `members = [...]` entries from root `Cargo.toml`. -/
def parseWorkspaceMembers (cargoToml : String) : Except String (Array String) := do
  let mut inWorkspace := false
  let mut inMembers := false
  let mut members : Array String := #[]
  for rawLine in cargoToml.splitOn "\n" do
    let line := match rawLine.splitOn "#" with
      | h :: _ => trimAscii h
      | [] => ""
    if line.isEmpty then continue
    if line.startsWith "[" then
      inWorkspace := line == "[workspace]"
      inMembers := false
      continue
    if !inWorkspace then continue
    if !inMembers && line.startsWith "members" && hasSubstr line "=" then
      inMembers := true
      let afterEq := match line.splitOn "=" with | _ :: r :: _ => r | _ => ""
      let parts := afterEq.splitOn "\""
      let mut idx : Nat := 1
      while idx < parts.length do
        let m := parts[idx]!
        if !m.isEmpty then members := members.push m
        idx := idx + 2
      if hasSubstr afterEq "]" then inMembers := false
    else if inMembers then
      let parts := line.splitOn "\""
      let mut idx : Nat := 1
      while idx < parts.length do
        let m := parts[idx]!
        if !m.isEmpty then members := members.push m
        idx := idx + 2
      if hasSubstr line "]" then inMembers := false
  if members.isEmpty then
    throw "Cargo.toml: no [workspace] members found"
  return members

private partial def collectRustFilesUnder (base : System.FilePath) (prefixRel : String)
    (acc : Array String) : IO (Array String) := do
  let dir := if prefixRel.isEmpty then base else base / prefixRel
  if !(← dir.pathExists) then return acc
  let entries ← dir.readDir
  let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
  let mut out := acc
  for e in sorted do
    let fn := e.fileName
    if fn == "target" || fn == ".git" || fn == ".DS_Store" then continue
    let rel := if prefixRel.isEmpty then fn else s!"{prefixRel}/{fn}"
    let md ← e.path.symlinkMetadata
    if md.type == .symlink then
      throw (IO.userError s!"rustWorkspaceClosure: symlink rejected '{rel}'")
    if md.type == .dir then
      out ← collectRustFilesUnder base rel out
    else if md.type == .file then
      out := out.push rel
  return out

/--
Extract all `include_str!(...)` and `include_bytes!(...)` file paths referenced in a Rust source file,
properly skipping `//` comments, nested `/* ... */` comments, regular strings `"..."`, and raw
strings `r"..."` / `r#"..."#`.
Supports literal `"<rel>"` (resolved against `.rs` file's parent dir) and
`concat!(env!("CARGO_MANIFEST_DIR"), "<rel>")` (resolved against `memberDir`).
Fails loudly on any unparseable or escaping macro argument.
-/
def parseRustIncludedFiles (rsRelPath memberDir content : String) : Except String (Array String) := do
  let parentDir := parentRelDir rsRelPath
  let cs := content.toList.toArray
  let n := cs.size
  let patStr := "include_str!".toList.toArray
  let patBytes := "include_bytes!".toList.toArray
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLineComment := false
  let mut inString := false
  let mut escaped := false
  let mut inRawString := false
  let mut rawHashes : Nat := 0
  let mut out : Array String := #[]
  let prevBoundary (idx : Nat) : Bool :=
    idx == 0 || !isIdentChar cs[idx - 1]!
  let parseQuoted (s : String) : Option String :=
    let t := trimAscii s
    if t.startsWith "\"" && t.endsWith "\"" && t.length >= 2 then
      some ((t.drop 1).dropEnd 1).toString
    else none
  while i < n do
    let c := cs[i]!
    if inLineComment then
      if c == '\n' then inLineComment := false
      i := i + 1
    else if blockDepth > 0 then
      if i + 1 < n && c == '/' && cs[i + 1]! == '*' then
        blockDepth := blockDepth + 1; i := i + 2
      else if i + 1 < n && c == '*' && cs[i + 1]! == '/' then
        blockDepth := blockDepth - 1; i := i + 2
      else
        i := i + 1
    else if inRawString then
      if c == '"' then
        let mut h : Nat := 0
        while i + 1 + h < n && h < rawHashes && cs[i + 1 + h]! == '#' do
          h := h + 1
        if h == rawHashes then
          inRawString := false
          i := i + 1 + h
        else
          i := i + 1
      else
        i := i + 1
    else if inString then
      if escaped then escaped := false; i := i + 1
      else if c == '\\' then escaped := true; i := i + 1
      else if c == '"' then inString := false; i := i + 1
      else i := i + 1
    else
      if i + 1 < n && c == '/' && cs[i + 1]! == '/' then
        inLineComment := true; i := i + 2
      else if i + 1 < n && c == '/' && cs[i + 1]! == '*' then
        blockDepth := 1; i := i + 2
      else if (c == 'r' || (c == 'b' && i + 1 < n && cs[i + 1]! == 'r')) && prevBoundary i then
        let startR := if c == 'b' then i + 1 else i
        let mut j := startR + 1
        let mut hashes : Nat := 0
        while j < n && cs[j]! == '#' do
          hashes := hashes + 1; j := j + 1
        if j < n && cs[j]! == '"' then
          inRawString := true
          rawHashes := hashes
          i := j + 1
        else
          i := i + 1
      else if c == '"' then
        inString := true; i := i + 1
      else if c == '\'' then
        -- Skip char literal like `'"'` or `'\\'` so `"` inside char literal doesn't open string
        if i + 2 < n && cs[i + 1]! == '\\' && i + 3 < n && cs[i + 3]! == '\'' then
          i := i + 4
        else if i + 2 < n && cs[i + 1]! != '\\' && cs[i + 2]! == '\'' then
          i := i + 3
        else
          i := i + 1
      else if prevBoundary i && (startsWithAt cs i patStr || startsWithAt cs i patBytes) then
        let step := if startsWithAt cs i patBytes then patBytes.size else patStr.size
        let mut j := i + step
        while j < n && (cs[j]! == ' ' || cs[j]! == '\t' || cs[j]! == '\n' || cs[j]! == '\r') do j := j + 1
        if j >= n || cs[j]! != '(' then
          throw s!"{rsRelPath}: unparseable include_str!/include_bytes! without '('"
        j := j + 1
        let mut depth : Nat := 1
        let mut innerInStr := false
        let mut innerEsc := false
        let mut argChars : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if innerInStr then
            argChars := argChars.push ch
            if innerEsc then innerEsc := false
            else if ch == '\\' then innerEsc := true
            else if ch == '"' then innerInStr := false
          else
            if ch == '"' then
              innerInStr := true
              argChars := argChars.push ch
            else if ch == '(' then
              depth := depth + 1
              argChars := argChars.push ch
            else if ch == ')' then
              depth := depth - 1
              if depth > 0 then argChars := argChars.push ch
            else
              argChars := argChars.push ch
          j := j + 1
        if depth != 0 then
          throw s!"{rsRelPath}: unterminated include_str!/include_bytes!(...)"
        let arg := trimAscii (String.ofList argChars.toList)
        match parseQuoted arg with
        | some lit =>
          let norm ← normalizeRelUnderRoot parentDir lit rsRelPath
          out := out.push norm
        | none =>
          -- Handle `concat!(env!("CARGO_MANIFEST_DIR"), "<rel>")`
          if arg.startsWith "concat!(" && arg.endsWith ")" then
            let inner := trimAscii (((arg.drop "concat!(".length).dropEnd 1).toString)
            let parts := (inner.splitOn ",").map trimAscii |>.filter (!·.isEmpty)
            match parts with
            | [firstPart, secondPart] =>
              if firstPart == "env!(\"CARGO_MANIFEST_DIR\")" then
                match parseQuoted secondPart with
                | some lit =>
                  let relPart := if lit.startsWith "/" then (lit.drop 1).toString else lit
                  let norm ← normalizeRelUnderRoot memberDir relPart rsRelPath
                  out := out.push norm
                | none =>
                  throw s!"{rsRelPath}: unparseable concat! second argument in include_str!/include_bytes!: {arg}"
              else
                throw s!"{rsRelPath}: unsupported concat! base in include_str!/include_bytes!: {arg}"
            | _ =>
              throw s!"{rsRelPath}: unsupported concat! arity in include_str!/include_bytes!: {arg}"
          else
            throw s!"{rsRelPath}: unparseable include_str!/include_bytes! argument: {arg}"
        i := j
      else
        i := i + 1
  return out

/--
Compute the deterministic full Cargo workspace Rust source closure for `processorRoot`:
- Root `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml` (mandatory)
- `.cargo/**` (e.g. `.cargo/config.toml`) when present
- Every workspace member listed in `[workspace] members` (all regular files under each crate:
  `Cargo.toml`, `build.rs`, `src/**`, `tests/**`, `examples/**`, `benches/**`, `formal-shared/**`,
  etc., excluding `target/` and `.git/`)
- Every file referenced by `include_str!` / `include_bytes!` from any `.rs` file in any workspace
  member (including paths outside member directories like `LICENSE-APACHE`, `LICENSE-MIT`,
  `tools/derive/examples/Bounded.bnt`)
- Any explicitly requested `extraFiles` (failing loudly if missing!).
Architecture-independent and commit-independent!
-/
def rustWorkspaceClosure (processorRoot : System.FilePath) (extraFiles : List String := []) :
    IO (String × Array FileFingerprint) := do
  let rootTomlPath := processorRoot / "Cargo.toml"
  if !(← rootTomlPath.pathExists) then
    throw (IO.userError s!"rustWorkspaceClosure: missing Cargo.toml in {processorRoot}")
  let lockPath := processorRoot / "Cargo.lock"
  if !(← lockPath.pathExists) then
    throw (IO.userError s!"rustWorkspaceClosure: missing Cargo.lock in {processorRoot}")
  let toolchainPath := processorRoot / "rust-toolchain.toml"
  if !(← toolchainPath.pathExists) then
    throw (IO.userError s!"rustWorkspaceClosure: missing rust-toolchain.toml in {processorRoot}")
  let tomlText ← IO.FS.readFile rootTomlPath
  let members ← IO.ofExcept (parseWorkspaceMembers tomlText)
  let mut rels : Array String := #["Cargo.toml", "Cargo.lock", "rust-toolchain.toml"]
  if (← (processorRoot / ".cargo").pathExists) then
    rels ← collectRustFilesUnder processorRoot ".cargo" rels
  if (← (processorRoot / "tools" / "derive").pathExists) then
    rels ← collectRustFilesUnder processorRoot "tools/derive" rels
  let mut memberFiles : Array (String × String) := #[]
  for member in members do
    let memberDir := processorRoot / member
    if !(← memberDir.pathExists) then
      throw (IO.userError s!"rustWorkspaceClosure: missing workspace member '{member}' in {processorRoot}")
    let before := rels.size
    rels ← collectRustFilesUnder processorRoot member rels
    for idx in [before:rels.size] do
      memberFiles := memberFiles.push (rels[idx]!, member)
  for (rsRel, memberDir) in memberFiles do
    if rsRel.endsWith ".rs" then
      let txt ← IO.FS.readFile (processorRoot / rsRel)
      let included ← IO.ofExcept (parseRustIncludedFiles rsRel memberDir txt)
      for incRel in included do
        let full := processorRoot / incRel
        if !(← full.pathExists) then
          -- `bundled-licenses` release-only feature generates THIRD_PARTY_LICENSES outside formal-exchange builds
          if rsRel == "crates/benitoite-cli/src/cli/tools/licenses.rs" &&
             incRel == "crates/benitoite-cli/licenses/THIRD_PARTY_LICENSES" then
            continue
          throw (IO.userError s!"rustWorkspaceClosure: missing file '{incRel}' referenced by include_str!/include_bytes! in '{rsRel}'")
        let md ← full.symlinkMetadata
        if md.type == .symlink then
          throw (IO.userError s!"rustWorkspaceClosure: symlink rejected '{incRel}' (referenced by '{rsRel}')")
        rels := rels.push incRel
  for extra in extraFiles do
    let p := processorRoot / extra
    if !(← p.pathExists) then
      throw (IO.userError s!"rustWorkspaceClosure: missing declared extra path '{extra}' in {processorRoot}")
    let md ← p.symlinkMetadata
    if md.type == .symlink then
      throw (IO.userError s!"rustWorkspaceClosure: symlink rejected '{extra}'")
    if md.type == .dir then
      rels ← collectRustFilesUnder processorRoot extra rels
    else if md.type == .file then
      rels := rels.push extra
  let sorted := (rels.toList.eraseDups).toArray.qsort (· < ·)
  if sorted.size <= 3 then
    throw (IO.userError s!"rustWorkspaceClosure: workspace member crates contained no source files in {processorRoot}")
  let mut fps : Array FileFingerprint := Array.mkEmpty sorted.size
  let mut hasher := Sha256.init
  for rel in sorted do
    let full := processorRoot / rel
    let (sz, digest) ← Sha256.hashFile full
    fps := fps.push { relPath := rel, bytes := sz, sha256 := digest }
    hasher := Sha256.update hasher s!"{rel}\t{sz}\t{digest}\n".toUTF8
  return (Sha256.finishHex hasher, fps)

/-- Backward-compatible alias pointing to full `rustWorkspaceClosure`. -/
def rustSourceClosure (processorRoot : System.FilePath) (extraFiles : List String := []) :
    IO (String × Array FileFingerprint) :=
  rustWorkspaceClosure processorRoot extraFiles

end FormalCore.Repo.ImportClosure
