/-
Rust runtime-read audit (`FormalPlan.RustCheckAudit`): statically scans a
Rust test root's `mod`/`#[path]`/`include!` closure and rejects runtime
reads (`env::var`, `current_dir`, non-literal `CARGO_MANIFEST_DIR` joins,
escaping relative paths) that would read outside the workspace members.

The implementation lives here, next to no other machinery, so the
semantic root for stages declaring a `rustCheckAuditTarget` pulls in
only this module (plus its small private helpers): editing the Lean
import-closure computation in `FormalCore.Repo.ImportClosure` does not
change those stages' task keys. A few leaf helpers shared with the
workspace-closure code are copied privately rather than imported, for
exactly that independence.
-/
import Std.Data.HashSet

namespace FormalPlan.RustCheckAudit
open Lean

private def trimAscii (s : String) : String := s.trimAscii.toString

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def startsWithAt (cs : Array Char) (idx : Nat) (pat : Array Char) : Bool := Id.run do
  if idx + pat.size > cs.size then return false
  for j in [:pat.size] do
    if cs[idx + j]! != pat[j]! then return false
  return true

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.'

private def sliceSnippet (cs : Array Char) (start len : Nat) : String :=
  let endIdx := min cs.size (start + len)
  String.ofList (cs.extract start endIdx).toList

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

/-- Parse `[workspace]` `members = [...]` entries from root `Cargo.toml`. -/
private def parseWorkspaceMembers (cargoToml : String) : Except String (Array String) := do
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
private def parseRustModRefs (content : String) : Except String (Array (Option String × String)) := do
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
private def auditRustFileRuntimeReads (rsRelPath memberDir content : String)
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


end FormalPlan.RustCheckAudit
