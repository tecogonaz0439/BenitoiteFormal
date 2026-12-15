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
Files excluded from semantic (task-key) digests: the process monitor and its
C helper decide how a stage is watched and killed, never what its result is.
Changing them must not invalidate passed results; their freshness is checked
separately against the full closure (machine-local build receipts), and
`--final --fresh` execution exercises them. The `policy-selftest` stage,
which tests the whole tool including the monitor, is the one exception and
uses the full closure digest instead.
-/
def semanticExcludedRelPath (rel : String) : Bool :=
  rel == "FormalCore/Sys/Process.lean" || rel == "FormalCore/Sys/process_rusage.c"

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
        -- The C helper linked to the process monitor is part of every full
        -- closure that reaches the monitor, so stale-binary checks see it.
        if rel == "FormalCore/Sys/Process.lean" &&
            (← (formalRoot / "FormalCore/Sys/process_rusage.c").pathExists) then
          relPaths := relPaths.push "FormalCore/Sys/process_rusage.c"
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

/-! ### Static runtime-read closure audit for reusable Rust check stages -/

private def skipRustSpaces (cs : Array Char) (idx : Nat) : Nat := Id.run do
  let n := cs.size
  let mut i := idx
  while i < n do
    let c := cs[i]!
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      i := i + 1
    else if i + 1 < n && c == '/' && cs[i + 1]! == '/' then
      i := i + 2
      while i < n && cs[i]! != '\n' do i := i + 1
    else if i + 1 < n && c == '/' && cs[i + 1]! == '*' then
      i := i + 2
      let mut d : Nat := 1
      while i < n && d > 0 do
        if i + 1 < n && cs[i]! == '/' && cs[i + 1]! == '*' then d := d + 1; i := i + 2
        else if i + 1 < n && cs[i]! == '*' && cs[i + 1]! == '/' then d := d - 1; i := i + 2
        else i := i + 1
    else
      break
  return i

private def readBalancedParens (cs : Array Char) (openIdx : Nat) : Except String (String × Nat) := do
  let n := cs.size
  if openIdx >= n || cs[openIdx]! != '(' then
    throw "expected '('"
  let mut j := openIdx + 1
  let mut depth : Nat := 1
  let mut chars : Array Char := #[]
  let mut inStr := false
  let mut esc := false
  while j < n && depth > 0 do
    let c := cs[j]!
    if inStr then
      chars := chars.push c
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
      j := j + 1
    else
      if c == '"' then inStr := true; chars := chars.push c; j := j + 1
      else if c == '(' then depth := depth + 1; chars := chars.push c; j := j + 1
      else if c == ')' then
        depth := depth - 1
        if depth > 0 then chars := chars.push c
        j := j + 1
      else
        chars := chars.push c; j := j + 1
  if depth != 0 then throw "unterminated '(...)'"
  return (String.ofList chars.toList, j)

private def parseQuoted (s : String) : Option String :=
  let t := trimAscii s
  if t.length >= 2 && t.startsWith "\"" && t.endsWith "\"" then
    some ((t.drop 1).dropEnd 1).toString
  else
    none

/--
Extract external module references (`mod foo;` and `#[path = "..."] mod foo;`) from a Rust file,
properly skipping comments, strings, raw strings, and char literals.
Returns `(explicitPath?, modIdent)` pairs.
-/
def parseRustModRefs (content : String) : Except String (Array (Option String × String)) := do
  let cs := content.toList.toArray
  let n := cs.size
  let patPathAttr := "#[path".toList.toArray
  let patMod := "mod".toList.toArray
  let mut i : Nat := 0
  let mut inLineComment := false
  let mut blockDepth : Nat := 0
  let mut inString := false
  let mut escaped := false
  let mut pendingPath : Option String := none
  let mut out : Array (Option String × String) := #[]
  let prevB (idx : Nat) : Bool := idx == 0 || !isIdentChar cs[idx - 1]!
  let nextB (idx : Nat) : Bool := idx >= n || !isIdentChar cs[idx]!
  while i < n do
    let c := cs[i]!
    if inLineComment then
      if c == '\n' then inLineComment := false
      i := i + 1
    else if blockDepth > 0 then
      if i + 1 < n && c == '/' && cs[i + 1]! == '*' then blockDepth := blockDepth + 1; i := i + 2
      else if i + 1 < n && c == '*' && cs[i + 1]! == '/' then blockDepth := blockDepth - 1; i := i + 2
      else i := i + 1
    else if inString then
      if escaped then escaped := false; i := i + 1
      else if c == '\\' then escaped := true; i := i + 1
      else if c == '"' then inString := false; i := i + 1
      else i := i + 1
    else
      if i + 1 < n && c == '/' && cs[i + 1]! == '/' then inLineComment := true; i := i + 2
      else if i + 1 < n && c == '/' && cs[i + 1]! == '*' then blockDepth := 1; i := i + 2
      else if c == 'r' && prevB i && i + 1 < n && (cs[i + 1]! == '#' || cs[i + 1]! == '"') then
        let mut h : Nat := 0
        let mut k := i + 1
        while k < n && cs[k]! == '#' do h := h + 1; k := k + 1
        if k < n && cs[k]! == '"' then
          k := k + 1
          let mut closed := false
          while k < n && !closed do
            if cs[k]! == '"' then
              let mut m : Nat := 0
              while m < h && k + 1 + m < n && cs[k + 1 + m]! == '#' do m := m + 1
              if m == h then k := k + 1 + h; closed := true else k := k + 1
            else k := k + 1
          i := k
        else i := i + 1
      else if c == '"' then inString := true; i := i + 1
      else if c == '\'' && prevB i then
        if i + 2 < n && cs[i + 1]! == '\\' && i + 3 < n && cs[i + 3]! == '\'' then i := i + 4
        else if i + 2 < n && cs[i + 1]! != '\\' && cs[i + 2]! == '\'' then i := i + 3
        else i := i + 1
      else if startsWithAt cs i patPathAttr then
        let mut k := i + patPathAttr.size
        while k < n && cs[k]! != ']' do k := k + 1
        if k < n && cs[k]! == ']' then
          let inside := String.ofList (cs.extract (i + patPathAttr.size) k).toList
          match inside.splitOn "=" with
          | [_, rhs] =>
            match parseQuoted (trimAscii rhs) with
            | some p => pendingPath := some p
            | none => throw s!"unparseable #[path = ...] attribute: {inside}"
          | _ => throw s!"malformed #[path ...] attribute: {inside}"
          i := k + 1
        else
          i := i + patPathAttr.size
      else if prevB i && startsWithAt cs i patMod && nextB (i + patMod.size) then
        let k0 := skipRustSpaces cs (i + patMod.size)
        let mut k := k0
        while k < n && isIdentChar cs[k]! do k := k + 1
        let modName := String.ofList (cs.extract k0 k).toList
        let k1 := skipRustSpaces cs k
        if !modName.isEmpty && k1 < n && cs[k1]! == ';' then
          out := out.push (pendingPath, modName)
          pendingPath := none
          i := k1 + 1
        else
          if k1 < n && cs[k1]! == '{' then pendingPath := none
          i := k
      else if c == ';' || c == '{' || c == '}' then
        -- Clear stale pending #[path] if a non-mod item was encountered
        pendingPath := none
        i := i + 1
      else
        i := i + 1
  return out

private def joinRelAllowRoot (baseRel rel ctx : String) : Except String String := do
  let r := trimAscii rel
  if r.startsWith "/" then
    throw s!"{ctx}: absolute path rejected '{r}'"
  let mut parts : Array String := if baseRel.isEmpty then #[] else (baseRel.splitOn "/").filter (!·.isEmpty) |>.toArray
  for seg in r.splitOn "/" do
    if seg.isEmpty || seg == "." then continue
    else if seg == ".." then
      if parts.isEmpty then
        throw s!"{ctx}: path '{rel}' escapes workspace root"
      parts := parts.pop
    else
      parts := parts.push seg
  return String.intercalate "/" parts.toList

private def isInsideWorkspaceMembers (relPath : String) (members : List String) : Bool :=
  members.any fun m => relPath == m || relPath.startsWith (m ++ "/")

/-- Extract `include!("...")` relative file paths from a Rust source file. -/
private def parseRustIncludeMacroFiles (content : String) : Except String (Array String) := do
  let cs := content.toList.toArray
  let n := cs.size
  let patInc := "include!".toList.toArray
  let mut i : Nat := 0
  let mut inLineComment := false
  let mut blockDepth : Nat := 0
  let mut inString := false
  let mut escaped := false
  let mut out : Array String := #[]
  let prevB (idx : Nat) : Bool := idx == 0 || !isIdentChar cs[idx - 1]!
  while i < n do
    let c := cs[i]!
    if inLineComment then
      if c == '\n' then inLineComment := false
      i := i + 1
    else if blockDepth > 0 then
      if i + 1 < n && c == '/' && cs[i + 1]! == '*' then blockDepth := blockDepth + 1; i := i + 2
      else if i + 1 < n && c == '*' && cs[i + 1]! == '/' then blockDepth := blockDepth - 1; i := i + 2
      else i := i + 1
    else if inString then
      if escaped then escaped := false; i := i + 1
      else if c == '\\' then escaped := true; i := i + 1
      else if c == '"' then inString := false; i := i + 1
      else i := i + 1
    else
      if i + 1 < n && c == '/' && cs[i + 1]! == '/' then inLineComment := true; i := i + 2
      else if i + 1 < n && c == '/' && cs[i + 1]! == '*' then blockDepth := 1; i := i + 2
      else if c == '"' then inString := true; i := i + 1
      else if prevB i && startsWithAt cs i patInc then
        let k0 := skipRustSpaces cs (i + patInc.size)
        if k0 < n && cs[k0]! == '(' then
          let (argText, nextI) ← readBalancedParens cs k0
          match parseQuoted (trimAscii argText) with
          | some lit => out := out.push lit
          | none => throw s!"unparseable non-literal include!({trimAscii argText})"
          i := nextI
        else
          i := i + patInc.size
      else
        i := i + 1
  return out

private def isRustIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Check whether `ident` appears as a whole Rust identifier outside string literals in `text`. -/
private def containsRustIdent (text ident : String) : Bool := Id.run do
  let cs := text.toList.toArray
  let pat := ident.toList.toArray
  let n := cs.size
  let m := pat.size
  if m == 0 || m > n then return false
  let mut i : Nat := 0
  let mut inStr := false
  let mut esc := false
  while i < n do
    let c := cs[i]!
    if inStr then
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
      i := i + 1
    else
      if c == '"' then inStr := true; i := i + 1
      else if (i == 0 || !isRustIdentChar cs[i - 1]!) &&
              i + m <= n && startsWithAt cs i pat &&
              (i + m == n || !isRustIdentChar cs[i + m]!) then
        return true
      else
        i := i + 1
  return false

/-- Pre-scan a Rust file to collect variable names and function names tainted by `env!("CARGO_MANIFEST_DIR")`. -/
private def collectManifestDirTaint (content : String) : (Array String × Array String) := Id.run do
  let cs := content.toList.toArray
  let n := cs.size
  let patConst := "const".toList.toArray
  let patFn := "fn".toList.toArray
  let mut vars : Array String := #[]
  let mut fns : Array String := #[]
  let mut i : Nat := 0
  let mut inLineComment := false
  let mut blockDepth : Nat := 0
  let mut inString := false
  let mut escaped := false
  let prevB (idx : Nat) : Bool := idx == 0 || !isRustIdentChar cs[idx - 1]!
  let nextB (idx : Nat) : Bool := idx >= n || !isRustIdentChar cs[idx]!
  while i < n do
    let c := cs[i]!
    if inLineComment then
      if c == '\n' then inLineComment := false
      i := i + 1
    else if blockDepth > 0 then
      if i + 1 < n && c == '/' && cs[i + 1]! == '*' then blockDepth := blockDepth + 1; i := i + 2
      else if i + 1 < n && c == '*' && cs[i + 1]! == '/' then blockDepth := blockDepth - 1; i := i + 2
      else i := i + 1
    else if inString then
      if escaped then escaped := false; i := i + 1
      else if c == '\\' then escaped := true; i := i + 1
      else if c == '"' then inString := false; i := i + 1
      else i := i + 1
    else
      if i + 1 < n && c == '/' && cs[i + 1]! == '/' then inLineComment := true; i := i + 2
      else if i + 1 < n && c == '/' && cs[i + 1]! == '*' then blockDepth := 1; i := i + 2
      else if c == '"' then inString := true; i := i + 1
      else if prevB i && startsWithAt cs i patConst && nextB (i + patConst.size) then
        let k0 := skipRustSpaces cs (i + patConst.size)
        let mut k := k0
        while k < n && isRustIdentChar cs[k]! do k := k + 1
        let varName := String.ofList (cs.extract k0 k).toList
        let mut stmtEnd := k
        while stmtEnd < n && cs[stmtEnd]! != ';' do stmtEnd := stmtEnd + 1
        let stmtText := String.ofList (cs.extract k stmtEnd).toList
        if !varName.isEmpty && hasSubstr stmtText "env!(\"CARGO_MANIFEST_DIR\")" then
          if !vars.contains varName then vars := vars.push varName
        i := k
      else if prevB i && startsWithAt cs i patFn && nextB (i + patFn.size) then
        let id0 := skipRustSpaces cs (i + patFn.size)
        let mut k := id0
        while k < n && isRustIdentChar cs[k]! do k := k + 1
        let fnName := String.ofList (cs.extract id0 k).toList
        -- Advance to function body `{` (stop at `;` for trait declarations), inspecting signature
        let sigStart := k
        let mut b := k
        let mut foundBrace := false
        while b < n do
          if cs[b]! == '{' then foundBrace := true; break
          else if cs[b]! == ';' then break
          b := b + 1
        let sigText := String.ofList (cs.extract sigStart b).toList
        if foundBrace && !fnName.isEmpty && (hasSubstr sigText "PathBuf" || hasSubstr sigText "Path" || hasSubstr sigText "String" || hasSubstr sigText "str") then
          let bodyStart := b + 1
          let mut bd : Nat := 1
          let mut bStr := false
          let mut bEsc := false
          b := bodyStart
          while b < n && bd > 0 do
            let bc := cs[b]!
            if bStr then
              if bEsc then bEsc := false
              else if bc == '\\' then bEsc := true
              else if bc == '"' then bStr := false
              b := b + 1
            else
              if bc == '"' then bStr := true; b := b + 1
              else if bc == '{' then bd := bd + 1; b := b + 1
              else if bc == '}' then bd := bd - 1; b := b + 1
              else b := b + 1
          let bodyText := String.ofList (cs.extract bodyStart b).toList
          if hasSubstr bodyText "env!(\"CARGO_MANIFEST_DIR\")" then
            if !fns.contains fnName then fns := fns.push fnName
        i := k
      else
        i := i + 1
  return (vars, fns)

/--
Audit a single Rust file in a reusable test/CLI closure for runtime reads outside workspace members:
1. Skips comments, char literals, `#[path = "..."]`, and `include_str!`/`include_bytes!` (already hashed in closure).
2. Rejects `env::var`, `env::var_os`, and `current_dir`.
3. Rejects `concat!(...)` and `format!(...)` referencing `env!("CARGO_MANIFEST_DIR")` or tainted roots.
4. Rejects string literals containing `"../../"` parent-traversal segments escaping a workspace crate.
5. Tracks variables bound to `env!("CARGO_MANIFEST_DIR")` and functions returning it, and follows every
   chained `.join(...)`/`.parent()`/`.unwrap()`/`.expect(...)` from direct `env!("CARGO_MANIFEST_DIR")`,
   tainted variables, and tainted function calls, rejecting any non-literal `.join(...)` or path
   escaping workspace members (except the tightly-scoped prelude lookup in `cli_process.rs`).
-/
def auditRustFileRuntimeReads (rsRelPath memberDir content : String)
    (workspaceMembers : List String) : Except String Unit := do
  let (constTaintedVars, taintedFns) := collectManifestDirTaint content
  let mut taintedVars : Array String := constTaintedVars
  let cs := content.toList.toArray
  let n := cs.size
  let patIncStr := "include_str!".toList.toArray
  let patIncBytes := "include_bytes!".toList.toArray
  let patIncMacro := "include!".toList.toArray
  let patPathAttr := "#[path".toList.toArray
  let patManifest := "env!(\"CARGO_MANIFEST_DIR\")".toList.toArray
  let patEnvVar := "env::var".toList.toArray
  let patEnvVarOs := "env::var_os".toList.toArray
  let patCurDir := "current_dir".toList.toArray
  let patConcat := "concat!".toList.toArray
  let patFormat := "format!".toList.toArray
  let patLet := "let".toList.toArray
  let patMut := "mut".toList.toArray
  let patFn := "fn".toList.toArray
  let mut i : Nat := 0
  let mut inLineComment := false
  let mut blockDepth : Nat := 0
  let mut braceDepth : Nat := 0
  let prevB (idx : Nat) : Bool := idx == 0 || !isRustIdentChar cs[idx - 1]!
  let nextB (idx : Nat) : Bool := idx >= n || !isRustIdentChar cs[idx]!
  let checkPathChain (startPos jInit : Nat) : Except String Nat := do
    let mut j := jInit
    let mut curPath := memberDir
    while j < n && cs[j]! == '.' do
      let m0 := skipRustSpaces cs (j + 1)
      let mut m1 := m0
      while m1 < n && isRustIdentChar cs[m1]! do m1 := m1 + 1
      let method := String.ofList (cs.extract m0 m1).toList
      let pOpen := skipRustSpaces cs m1
      if pOpen < n && cs[pOpen]! == '(' then
        let (argText, nextJ) ← readBalancedParens cs pOpen
        if method == "join" then
          let trimmedArg := trimAscii argText
          match parseQuoted trimmedArg with
          | some lit =>
            curPath ← joinRelAllowRoot curPath lit s!"rust runtime-read audit ({rsRelPath})"
          | none =>
            -- Tightly-scoped allowlists for verified in-workspace fixture lookups:
            -- 1. `cli_process.rs`: `path.strip_prefix("<benitoite>/")` under `crates/benitoite-core/src/prelude/stdlib`
            -- 2. `cli_process/formal_check.rs`: fixture entries listed in `expected.json` or the literal `method-proof-steps` array
            let winStart := if startPos > 450 then startPos - 450 else 0
            let localWindow := String.ofList (cs.extract winStart (min n (nextJ + 120))).toList
            if (rsRelPath == "crates/benitoite-cli/tests/cli_process.rs" &&
                curPath == "crates/benitoite-core/src/prelude/stdlib" &&
                trimmedArg == "relative" &&
                hasSubstr localWindow "path.strip_prefix(\"<benitoite>/\")") ||
               (rsRelPath == "crates/benitoite-cli/tests/cli_process/formal_check.rs" &&
                trimmedArg == "case[\"path\"].as_str().unwrap()" &&
                hasSubstr localWindow "root.join(\"expected.json\")") ||
               (rsRelPath == "crates/benitoite-cli/tests/cli_process/formal_check.rs" &&
                trimmedArg == "file" &&
                hasSubstr localWindow "tests/fixtures/method-proof-steps") ||
               (rsRelPath == "crates/benitoite-cli/tests/cli_process/formal_check.rs" &&
                trimmedArg == "format!(\"{name}.bnt\")" &&
                hasSubstr localWindow "inputs.join(format!(\"{name}.bnt\"))") then
              pure ()
            else
              throw s!"rust runtime-read audit ({rsRelPath}): non-literal CARGO_MANIFEST_DIR.join({trimmedArg})"
        else if method == "parent" then
          curPath ← joinRelAllowRoot curPath ".." s!"rust runtime-read audit ({rsRelPath})"
        else if method == "unwrap" || method == "expect" || method == "to_path_buf" || method == "as_path" || method == "canonicalize" then
          pure ()
        else
          j := nextJ
          break
        j := skipRustSpaces cs nextJ
      else
        break
    if !isInsideWorkspaceMembers curPath workspaceMembers then
      throw s!"rust runtime-read audit ({rsRelPath}): runtime path '{curPath}' escapes workspace members {workspaceMembers}"
    return j
  while i < n do
    let c := cs[i]!
    if inLineComment then
      if c == '\n' then inLineComment := false
      i := i + 1
    else if blockDepth > 0 then
      if i + 1 < n && c == '/' && cs[i + 1]! == '*' then blockDepth := blockDepth + 1; i := i + 2
      else if i + 1 < n && c == '*' && cs[i + 1]! == '/' then blockDepth := blockDepth - 1; i := i + 2
      else i := i + 1
    else
      if i + 1 < n && c == '/' && cs[i + 1]! == '/' then inLineComment := true; i := i + 2
      else if i + 1 < n && c == '/' && cs[i + 1]! == '*' then blockDepth := 1; i := i + 2
      else if startsWithAt cs i patPathAttr then
        let mut k := i + patPathAttr.size
        while k < n && cs[k]! != ']' do k := k + 1
        i := if k < n then k + 1 else i + patPathAttr.size
      else if c == 'r' && prevB i && i + 1 < n && (cs[i + 1]! == '#' || cs[i + 1]! == '"') then
        let mut h : Nat := 0
        let mut k := i + 1
        while k < n && cs[k]! == '#' do h := h + 1; k := k + 1
        if k < n && cs[k]! == '"' then
          let bodyStart := k + 1
          k := bodyStart
          let mut closed := false
          let mut bodyEnd := bodyStart
          while k < n && !closed do
            if cs[k]! == '"' then
              let mut m : Nat := 0
              while m < h && k + 1 + m < n && cs[k + 1 + m]! == '#' do m := m + 1
              if m == h then bodyEnd := k; k := k + 1 + h; closed := true else k := k + 1
            else k := k + 1
          let rawBody := String.ofList (cs.extract bodyStart bodyEnd).toList
          if hasSubstr rawBody "../../" then
            throw s!"rust runtime-read audit ({rsRelPath}): raw string literal contains parent-escaping relative path '../../'"
          i := k
        else i := i + 1
      else if c == '"' then
        let bodyStart := i + 1
        let mut k := bodyStart
        let mut esc := false
        while k < n do
          if esc then esc := false; k := k + 1
          else if cs[k]! == '\\' then esc := true; k := k + 1
          else if cs[k]! == '"' then break
          else k := k + 1
        let litBody := String.ofList (cs.extract bodyStart k).toList
        if hasSubstr litBody "../../" then
          throw s!"rust runtime-read audit ({rsRelPath}): string literal contains parent-escaping relative path '{litBody}'"
        i := if k < n then k + 1 else n
      else if c == '\'' && prevB i then
        if i + 2 < n && cs[i + 1]! == '\\' && i + 3 < n && cs[i + 3]! == '\'' then i := i + 4
        else if i + 2 < n && cs[i + 1]! != '\\' && cs[i + 2]! == '\'' then i := i + 3
        else i := i + 1
      else if prevB i && (startsWithAt cs i patIncStr || startsWithAt cs i patIncBytes || startsWithAt cs i patIncMacro) then
        -- Compile-time include_str!/include_bytes! are hashed in rustWorkspaceClosure;
        -- include! files are enqueued and audited separately by auditRustCheckRuntimeReads.
        let step :=
          if startsWithAt cs i patIncStr then patIncStr.size
          else if startsWithAt cs i patIncBytes then patIncBytes.size
          else patIncMacro.size
        let k0 := skipRustSpaces cs (i + step)
        if k0 < n && cs[k0]! == '(' then
          let (_, nextI) ← readBalancedParens cs k0
          i := nextI
        else
          i := i + step
      else if prevB i && (startsWithAt cs i patConcat || startsWithAt cs i patFormat) then
        let macroName := if startsWithAt cs i patConcat then "concat!" else "format!"
        let step := if startsWithAt cs i patConcat then patConcat.size else patFormat.size
        let k0 := skipRustSpaces cs (i + step)
        if k0 < n && cs[k0]! == '(' then
          let (argText, nextI) ← readBalancedParens cs k0
          if hasSubstr argText "env!(\"CARGO_MANIFEST_DIR\")" ||
             taintedVars.any (fun v => containsRustIdent argText v) ||
             taintedFns.any (fun f => containsRustIdent argText f) then
            throw s!"rust runtime-read audit ({rsRelPath}): {macroName} builds dynamic path from CARGO_MANIFEST_DIR ({trimAscii argText})"
          i := nextI
        else
          i := i + step
      else if prevB i && startsWithAt cs i patEnvVarOs && nextB (i + patEnvVarOs.size) then
        throw s!"rust runtime-read audit ({rsRelPath}): unallowlisted runtime env::var_os ({sliceSnippet cs i 48})"
      else if prevB i && startsWithAt cs i patEnvVar && nextB (i + patEnvVar.size) then
        throw s!"rust runtime-read audit ({rsRelPath}): unallowlisted runtime env::var ({sliceSnippet cs i 48})"
      else if prevB i && !(i > 0 && cs[i - 1]! == '.') && startsWithAt cs i patCurDir && nextB (i + patCurDir.size) then
        throw s!"rust runtime-read audit ({rsRelPath}): unallowlisted runtime current_dir ({sliceSnippet cs i 48})"
      else if prevB i && startsWithAt cs i patFn && nextB (i + patFn.size) then
        if braceDepth == 0 then
          taintedVars := constTaintedVars
        i := i + patFn.size
      else if prevB i && startsWithAt cs i patLet && nextB (i + patLet.size) then
        let mut k := skipRustSpaces cs (i + patLet.size)
        if startsWithAt cs k patMut && nextB (k + patMut.size) then
          k := skipRustSpaces cs (k + patMut.size)
        let id0 := k
        while k < n && isRustIdentChar cs[k]! do k := k + 1
        let varName := String.ofList (cs.extract id0 k).toList
        if !varName.isEmpty && varName != "_" then
          let mut stmtEnd := k
          let mut sDepth : Nat := 0
          let mut sStr := false
          let mut sEsc := false
          while stmtEnd < n do
            let sc := cs[stmtEnd]!
            if sStr then
              if sEsc then sEsc := false
              else if sc == '\\' then sEsc := true
              else if sc == '"' then sStr := false
              stmtEnd := stmtEnd + 1
            else
              if sc == '"' then sStr := true; stmtEnd := stmtEnd + 1
              else if sc == '{' || sc == '(' then sDepth := sDepth + 1; stmtEnd := stmtEnd + 1
              else if sc == '}' || sc == ')' then
                if sDepth > 0 then sDepth := sDepth - 1
                stmtEnd := stmtEnd + 1
              else if sc == ';' && sDepth == 0 then break
              else stmtEnd := stmtEnd + 1
          let stmtText := String.ofList (cs.extract k stmtEnd).toList
          let isTainted :=
            hasSubstr stmtText "env!(\"CARGO_MANIFEST_DIR\")" ||
            taintedVars.any (fun v => containsRustIdent stmtText v) ||
            taintedFns.any (fun f => containsRustIdent stmtText f)
          if isTainted then
            if !taintedVars.contains varName then taintedVars := taintedVars.push varName
          else
            taintedVars := taintedVars.filter (· != varName)
        i := k
      else if c == '{' then
        braceDepth := braceDepth + 1
        i := i + 1
      else if c == '}' then
        if braceDepth > 0 then braceDepth := braceDepth - 1
        if braceDepth == 0 then taintedVars := constTaintedVars
        i := i + 1
      else if prevB i && startsWithAt cs i patManifest then
        let mut j := skipRustSpaces cs (i + patManifest.size)
        if j < n && cs[j]! == ')' then
          j := skipRustSpaces cs (j + 1)
        let nextJ ← checkPathChain i j
        i := nextJ
      else if prevB i && isRustIdentChar c then
        let isFieldAccess := i > 0 && cs[i - 1]! == '.'
        let mut k := i
        while k < n && isRustIdentChar cs[k]! do k := k + 1
        let ident := String.ofList (cs.extract i k).toList
        if !isFieldAccess && taintedFns.contains ident then
          let p0 := skipRustSpaces cs k
          if p0 < n && cs[p0]! == '(' then
            let (_, afterCall) ← readBalancedParens cs p0
            let j0 := skipRustSpaces cs afterCall
            if j0 < n && cs[j0]! == '.' then
              let nextJ ← checkPathChain i j0
              i := nextJ
            else
              i := afterCall
          else
            i := k
        else if !isFieldAccess && taintedVars.contains ident then
          let j0 := skipRustSpaces cs k
          if j0 < n && cs[j0]! == '.' then
            let nextJ ← checkPathChain i j0
            i := nextJ
          else
            i := k
        else
          i := k
      else
        i := i + 1
  return ()

/--
Resolve and audit the full `mod` / `#[path]` / `include!` Rust file closure starting at `rootFileRel`
under `processorRoot`. Follows Rust's module resolution order (`<stem>/<mod>.rs` before `<parent>/<mod>.rs`
for files other than `mod.rs`/`lib.rs`/`main.rs`), and fails loudly on missing files, escaping paths,
`concat!`/`format!` with `CARGO_MANIFEST_DIR`, relative `"../../"` paths, or `env::var`/`current_dir`.
Returns the sorted list of audited relative paths.
-/
def auditRustCheckRuntimeReads (processorRoot : System.FilePath) (memberDir rootFileRel : String) :
    IO (Array String) := do
  let rootToml := processorRoot / "Cargo.toml"
  if !(← rootToml.pathExists) then
    throw (IO.userError s!"rust runtime-read audit: missing Cargo.toml in {processorRoot}")
  let members ← IO.ofExcept (parseWorkspaceMembers (← IO.FS.readFile rootToml))
  let mut queue : List String := [rootFileRel]
  let mut visited : Std.HashSet String := {}
  let mut audited : Array String := #[]
  while !queue.isEmpty do
    let rel := queue.head!
    queue := queue.tail!
    if visited.contains rel then continue
    visited := visited.insert rel
    let full := processorRoot / rel
    if !(← full.pathExists) then
      throw (IO.userError s!"rust runtime-read audit: missing file '{rel}' under {processorRoot}")
    let content ← IO.FS.readFile full
    IO.ofExcept (auditRustFileRuntimeReads rel memberDir content members.toList)
    audited := audited.push rel
    let modRefs ← IO.ofExcept (parseRustModRefs content)
    let incFiles ← IO.ofExcept (parseRustIncludeMacroFiles content)
    let parentDir := parentRelDir rel
    let baseName := (rel.splitOn "/").getLastD rel
    let isDirRootMod := baseName == "mod.rs" || baseName == "lib.rs" || baseName == "main.rs"
    let stem := if rel.endsWith ".rs" then (rel.dropEnd 3).toString else rel
    for incRel in incFiles do
      let resolved ← IO.ofExcept (normalizeRelUnderRoot parentDir incRel s!"rust runtime-read audit ({rel})")
      if !isInsideWorkspaceMembers resolved members.toList then
        throw (IO.userError s!"rust runtime-read audit ({rel}): include!('{incRel}') resolves to '{resolved}' outside workspace members")
      if !visited.contains resolved then
        queue := resolved :: queue
    for (pathAttr?, modName) in modRefs do
      let resolved ← match pathAttr? with
        | some explicitRel =>
          IO.ofExcept (normalizeRelUnderRoot parentDir explicitRel s!"rust runtime-read audit ({rel})")
        | none =>
          let parentCand1 := if parentDir.isEmpty then s!"{modName}.rs" else s!"{parentDir}/{modName}.rs"
          let parentCand2 := if parentDir.isEmpty then s!"{modName}/mod.rs" else s!"{parentDir}/{modName}/mod.rs"
          let stemCand1 := s!"{stem}/{modName}.rs"
          let stemCand2 := s!"{stem}/{modName}/mod.rs"
          let candidates :=
            if isDirRootMod then [parentCand1, parentCand2, stemCand1, stemCand2]
            else [stemCand1, stemCand2, parentCand1, parentCand2]
          let mut found : Option String := none
          for cand in candidates do
            if found.isNone && (← (processorRoot / cand).pathExists) then
              found := some cand
          match found with
          | some r => pure r
          | none =>
            throw (IO.userError s!"rust runtime-read audit: cannot resolve 'mod {modName};' from '{rel}' (checked {candidates})")
      if !visited.contains resolved then
        queue := resolved :: queue
  return audited.qsort (· < ·)

end FormalCore.Repo.ImportClosure
