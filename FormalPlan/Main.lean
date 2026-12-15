/-
CLI entry point for `formalPlan` (Benitoite-independent Lean 4 orchestrator, CAS runner,
verifier, and offline generators). Command routing lives in `FormalPlan.Dispatch`;
this module only forwards to it, so the executable's freshness closure
(`FormalPlan.Main`) still covers the whole tool.
-/
import FormalPlan.Dispatch

def main (args : List String) : IO UInt32 :=
  FormalPlan.Dispatch.runCli args
