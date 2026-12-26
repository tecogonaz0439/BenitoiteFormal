/-
Parsing of the `[workspace] members` list from a root `Cargo.toml`.

This single implementation is shared by the Rust workspace source
closure (in `FormalCore.Repo.ImportClosure`) and the Rust runtime-read
audit (`FormalPlan.RustCheckAudit`), which must agree on the workspace
membership: were the two copies to drift, the audit and the key
computation would silently disagree. Keeping it in a leaf module lets
the audit share the parser without importing the closure machinery.
-/

namespace FormalCore.Repo.WorkspaceMembers

private def trimAscii (s : String) : String := s.trimAscii.toString

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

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

end FormalCore.Repo.WorkspaceMembers
