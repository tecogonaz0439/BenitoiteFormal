import Benitoite.Exchange.ResourceTraceCheck
import Benitoite.Interval.UniqueJson

open Lean
open Benitoite.Release.Refinement.ResourceTraceCheck
open Benitoite.Interval.Exchange

private def checkFile (path : String) : IO (Nat × String × Nat) := do
  let raw ← IO.FS.readFile path
  match UniqueJson.parse raw >>= decodeInput with
  | .error e => return (2, e, 0)
  | .ok input =>
    match checkResourceTrace input with
    | .error e => return (1, s!"{input.name}: {e}", 0)
    | .ok _ => return (0, input.name, input.rows.length)

def main (paths : List String) : IO UInt32 := do
  if paths.isEmpty then
    IO.eprintln "usage: resource_trace.lean TRACE..."
    return 2
  let mut exitCode := 0
  for path in paths do
    let (code, message, rows) ← checkFile path
    IO.println <| (Json.mkObj [
      ("path", toJson path), ("code", toJson code), ("message", toJson message), ("rows", toJson rows)
    ]).compress
    exitCode := max exitCode code
  return UInt32.ofNat exitCode
