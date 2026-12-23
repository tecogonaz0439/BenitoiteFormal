/-
Shared command-line argument helpers for the full-comparison tools:
reading `--flag value` options, repeated options, boolean flags, and
absolute paths, plus the default executable locations under a formal
tree's `.lake/build/bin`.

This single copy replaces the per-module private duplicates that used
to live in each `formalPlan` handler module; handlers import this
module and `open FormalCore.CliArgs`.
-/
import FormalCore.Repo.Roots
import FormalCore.Sys.Fs

namespace FormalCore.CliArgs
open Lean
open FormalCore.Repo.Roots
open FormalCore.Sys.Fs

def cliGetOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

def cliHasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

def cliGetMultiOpt (args : List String) (flag : String) : List String :=
  let rec go : List String → List String
    | k :: v :: rest => if k == flag then v :: go rest else go (v :: rest)
    | _ => []
  go args

def cliReqAbsOpt (args : List String) (flag : String) : IO System.FilePath := do
  match cliGetOpt args flag with
  | some p => toAbsPath (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

def cliOptAbsOpt (args : List String) (flag : String) : IO (Option System.FilePath) := do
  match cliGetOpt args flag with
  | some p => pure (some (← toAbsPath (System.FilePath.mk p)))
  | none => pure none

def cliOptNatStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n =>
      if n == 0 then throw (IO.userError s!"{flag} must be >= 1, got '{s}'")
      return n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

def cliOptNatNonNegStrict (args : List String) (flag : String) (defaultVal : Nat) : IO Nat := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return defaultVal
  | some s =>
    match s.toNat? with
    | some n => return n
    | none => throw (IO.userError s!"invalid non-negative integer for {flag}: '{s}'")

def cliOptNatMaybeStrict (args : List String) (flag : String) : IO (Option Nat) := do
  match cliGetOpt args flag with
  | none =>
    if args.contains flag then throw (IO.userError s!"missing value for {flag}")
    return none
  | some s =>
    match s.toNat? with
    | some n => return some n
    | none => throw (IO.userError s!"invalid integer for {flag}: '{s}'")

def cliReqPathOpt (args : List String) (flag : String) : IO System.FilePath := do
  match cliGetOpt args flag with
  | some p => pure (System.FilePath.mk p)
  | none => throw (IO.userError s!"missing {flag}")

def cliGetAllOpts (args : List String) (flag : String) : Array System.FilePath := Id.run do
  let mut out : Array System.FilePath := #[]
  let mut xs := args
  while !xs.isEmpty do
    match xs with
    | f :: v :: rest =>
      if f == flag then
        out := out.push (System.FilePath.mk v)
        xs := rest
      else
        xs := v :: rest
    | _ :: rest => xs := rest
    | [] => break
  return out

def cliDefaultExePaths (roots : RepoRoots) : IO (System.FilePath × System.FilePath) := do
  let binDir := roots.formal / ".lake" / "build" / "bin"
  return (binDir / "formalPlan", binDir / "formalSuite")

end FormalCore.CliArgs
