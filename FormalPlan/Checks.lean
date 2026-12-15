/-
Repository input integrity checks (`evidence`, `shared`), the Lean axiom
audit checker, and surface expectation draft generation.

This module is an aggregator: each command lives in its own submodule
(`FormalPlan.Checks.Evidence`, `.Shared`, `.Axioms`, `.Draft`) so that a
stage's task key can depend on the closure of the one command it runs.
All submodules keep the `FormalPlan.Checks` namespace, so callers are
unchanged.
-/
import FormalPlan.Checks.Evidence
import FormalPlan.Checks.Shared
import FormalPlan.Checks.Axioms
import FormalPlan.Checks.Draft
