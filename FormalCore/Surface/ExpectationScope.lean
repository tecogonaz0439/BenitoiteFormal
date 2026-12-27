/-
Which inputs the rows of the surface expectations table may name.

The stages that compare against the table each read only the rows of the inputs they compare
(the `surface-all` shards the rows of their inputs, `budget-whole-inner` the rows of its own
input), so a row that names no compared input is checked by no stage. `named-final`, whose key
carries the whole table and the whole corpus, refuses such a row with `orphanExpectationRow?`.
The check is defined here, below both `formalSuite` and `formalPlan`, so that `formalPlan`'s
self-test exercises the same function that `named-final` runs.
-/
import Lean.Data.Json

namespace FormalCore.Surface.ExpectationScope
open Lean

/-- The input that `budget-whole-inner` compares, outside the corpus; only its program row
    (`kind = "program"`, `name = null`) may name it. -/
def budgetWholeInput : String × String := ("golden", "budget-whole-inner")

/-- The first row of `rows` that names no compared input: whose key's `(group, input)` is
    neither in `corpusInputs` nor the program row of `budgetWholeInput`. A row without a
    string `group` and `input` is returned too. -/
def orphanExpectationRow? (rows : Array Json) (corpusInputs : (String × String) → Bool) :
    Option Json :=
  rows.find? fun r =>
    match (r.getObjVal? "key").toOption with
    | none => true
    | some key =>
      match (key.getObjValAs? String "group").toOption, (key.getObjValAs? String "input").toOption with
      | some g, some i =>
        if (g, i) == budgetWholeInput then
          !((key.getObjValAs? String "kind").toOption == some "program" &&
            (key.getObjVal? "name").toOption == some Json.null)
        else !corpusInputs (g, i)
      | _, _ => true

/-- The error `named-final` reports for a `surface-all` shard input `(group, input)` that is
    excluded or has outside names but carries a surface run. `formalPlan`'s input-mutation test
    expects this text for the input it tampers with. -/
def shardNonNullSurfaceRunError (group input : String) : String :=
  s!"named-final: shard excluded/outside input ({group}, {input}) has non-null surface run"

end FormalCore.Surface.ExpectationScope
