/-
`formalSuite test-all` aggregation: runs the exchange, interval, proof,
and misc suites plus the CLI smoke test in one invocation. Kept in its
own module (imported only by the `formalSuite` entry point) so no tested
suite's key carries the others.
-/
import Lean.Data.Json
import FormalCore.Json.Strict
import FormalSuite.Harness
import FormalSuite.Tests.ExchangeCore
import FormalSuite.Tests.IntervalTests
import FormalSuite.Tests.MiscTests
import FormalSuite.Proof.Suite

namespace FormalSuite.Tests.TestAll
open Lean
open FormalCore.Json.Strict
open FormalSuite.Harness

private def cliGetOpt (args : List String) (flag : String) : Option String :=
  let rec go : List String → Option String
    | k :: v :: rest => if k == flag then some v else go (v :: rest)
    | _ => none
  go args

/-- `test-all` command entry point. -/
def cliMainTestAll (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let env ← loadSuiteEnv
  let c1 ← FormalSuite.Tests.ExchangeCore.runExchangeTests env none
  let c2 ← FormalSuite.Tests.IntervalTests.runIntervalTests env.roots none
  let c3 ← FormalSuite.Proof.Suite.runProofTests env none
  let c4 ← FormalSuite.Tests.MiscTests.runMiscTests env none
  let c5 ← runCliSmoke env.roots
  let t1 ← IO.monoMsNow
  let ok := c1 == 0 && c2 == 0 && c3 == 0 && c4 == 0 && c5 == 0
  if let some out := cliGetOpt args "--output" then
    writePretty out (Json.mkObj [
      ("ok", toJson ok),
      ("elapsedMs", toJson (t1 - t0))
    ])
  IO.println s!"formalSuite test-all: ok={ok} (total {t1 - t0}ms)"
  return if ok then 0 else 1

end FormalSuite.Tests.TestAll
