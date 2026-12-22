# BenitoiteFormal

Japanese translation: [README-ja.md](README-ja.md)

BenitoiteFormal is the Lean 4 formalization for stage 2 (the stage that handles the main theorems) of the formal verification of the [Benitoite](https://github.com/tecogonaz0439/Benitoite) language implementation, together with the tools for the full comparison with the implementation. It is developed alongside Benitoite and tagged with the same version numbers. No packages are provided. The structure of this repository is described in "Structure" below, and the working rules for agents are in [AGENTS.md](AGENTS.md).

The rules of the design document [Core calculus and desugaring](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/01-spec/01-12-core-calculus.md) are defined in Lean, and for the core with refinements `Benitoite.Release.Refinement` and the surface with refinements `Benitoite.Release.Refinement.Surface`, the project proves Properties 1–3, target soundness, the exhaustiveness decision, and the soundness of the checker and acceptance. The authoritative judgments and main theorems are placed in these two namespaces. The modules of the old `Benitoite.Release` and the old `Benitoite.Surface` are limited to the domain of the embedding into the core with refinements, the shared definitions and their dependencies, and the syntax of interval inputs ([07-04 "Correspondence with 01-12"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#correspondence-with-01-12)). The targets, approach, assumptions, and correspondence with 01-12 are specified in 07-04. The English version of the design documents in the language implementation's repository is authoritative. For the formalized rules, the Lean definitions here are authoritative, and the rules of 01-12 are a copy of them. When changing a formalized rule, change the Lean definitions and the copy of 01-12 in the same change, and confirm that `lake build` passes without `sorry`. The outputs of the language implementation's decisions and type checking are compared with these (stage E).

The two repositories are placed side by side under the same parent directory. After cloning this repository, run the following at the root of this repository to prepare the language implementation at the same version tag.

```sh
git clone https://github.com/tecogonaz0439/Benitoite.git ../Benitoite
git -C ../Benitoite checkout v0.0.15
```

The language implementation's working tree is specified by the environment variable `BENITOITE_REPO`. When it is omitted, the adjacent `../Benitoite` is used. Version tags match the language implementation (the `v0.0.15` of this repository corresponds to `v0.0.15` of the language implementation).

## What is proved and what is not proved

- Theorems are propositions about Lean definitions and do not prove the Rust language implementation itself.
- The correspondence with the language implementation is confirmed by full comparison on finite inputs ([07-03 "Differential testing"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#differential-testing)).
- The main theorems hold under the assumptions and trust conditions listed in [07-04 "Assumptions of the formalization"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#assumptions-of-the-formalization) and [07-04 "Trust conditions of the formalization with refinements"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#trust-conditions-of-the-formalization-with-refinements). Interval analysis has the trust scope of A1 (the level of guarantee of the evaluation relation for interval analysis) ([07-04 "Evaluation relation for the interval analysis target fragment"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#evaluation-relation-for-the-interval-analysis-target-fragment)).
- The current full-comparison identification checks only the state of this repository's working tree and does not check the state of the language implementation. Therefore, full-comparison results spanning the two repositories cannot be used for acceptance until the identification is rebuilt ([07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results)).
- For regular expression predicates, parsing (including `Regex.inspect` for the error position and reason) and whole-text matching are Lean definitions, while the check that variable patterns inside type predicates are valid is performed only by the language implementation; because that check rejects only more programs and Lean evaluates an unparseable pattern as `false`, acceptance soundness is preserved.
- The Thompson automaton model defined in Lean (`Benitoite/Release/Refinement/RegexNfa.lean`) returns, for every regular expression syntax tree and every string, the same result as the derivative-based matching (`Nfa.matches_compile`), and this result is equivalent to the declarative meaning of regular expressions (`Nfa.matchesList_compile_iff`). The correspondence between the Rust implementation and this model is not the subject of the proof. It is checked on finite inputs by comparing the lines that the language implementation's test `nfa_dump_for_formal_comparison` writes with those that `tests/RegexNfaDump.lean` writes from the model ([07-04 "Scope of the formalization with refinements"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#scope-of-the-formalization-with-refinements)).
- The items listed in [07-04 "Non-goals"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#non-goals) are outside the scope of proof.

## Requirements

The following are required for local checks that do not need the language implementation's working tree (the `lean` unit, the default `lake build`, and the axiom audit).

- Lean 4.34.1 (fixed by `lean-toolchain`). The toolchain is installed by elan.
- `sha256sum` (GNU coreutils format output). The default `lake build` uses it to check the fingerprint of the standard catalog ([Benitoite/Exchange/StandardSource.lean](Benitoite/Exchange/StandardSource.lean)).
- `git`, Bash 3.2 or later, and Python 3.9 or later. Python must be 3.9 or later because it uses `Path.is_relative_to`.
- A 12 GiB memory limit per Lean process (the `moreLeanArgs` of `lakefile.toml`). The same limit is applied to `lake env lean` when checking a single file. Lean builds are not run in parallel. Run on a machine with at least 12 GiB of free memory.

The `python`, `headings`, and `shared` units require the language implementation's working tree (the same version tag). Specify it with `BENITOITE_REPO`.

The following are required only for the full comparison.

- The Rust toolchain (`cargo`, `rustc`) and the feature `formal-exchange`.
- On Linux, `systemd-run --user --scope` (it must reach the user's systemd and its DBus even over ssh). On macOS, the full comparison itself watches with `ps` (no separate tool is needed).
- `awk`. It is used to check the list of proof axioms.
- About 1 hour when split across multiple machines ([07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results)).

## Checks

```sh
scripts/check.sh --only lean
```

`lake build` shows places where proofs are omitted (`sorry`) as warnings. The `lean` unit of `scripts/check.sh` performs this default build and the rejection of `sorry`, and then runs the two certificate-scan tests that need no language implementation's working tree: `tests/test_certificate_scan.py`, which runs the `surfaceCheck` executable built by the default build, and `tests/CertificateScan.lean`, which checks handwritten query and response documents. They catch a change of the proof-query or proof-response format whose fixed expectations are otherwise read only by the full comparison. The full comparison including the connection to Rust is performed in "Full comparison" below.

`scripts/check.sh` has the following units. They can be selected with `--only lean,python,headings,shared`. When omitted, all are run.

| Unit | Content | Language implementation's working tree |
|---|---|---|
| `lean` | The default `lake build`, rejection of `sorry`, `tests/test_certificate_scan.py`, and `tests/CertificateScan.lean` | Not needed |
| `python` | Self-tests of the full-comparison tools (`test_formal_policy.py`), Python syntax checking, and checking the fingerprint of the evidence for surface expectations | Needed |
| `headings` | Checking references from this repository's Lean, Python, and documents to headings in the language implementation's design documents (reads the English design documents of the language implementation) | Needed |
| `shared` | Byte-for-byte agreement of shared copies | Needed |

`python`, `headings`, and `shared` require the language implementation's working tree. For work that does not change Lean (documents, Python, and shell only), run `--only python,headings,shared`. The `lean` unit is run for work that changes Lean, on a machine with enough memory. The output destinations and saved artifacts of the full comparison are described in "Execution and output" under "Full comparison" below.

`surfaceCheck --write-queries` also uses `sha256sum` on `PATH` for the index of queries (the unit in which Lean asks for proof candidates). The query index and comparison reports record the SHA-256 of the actual bytes of the three input documents and the query document.

### Axioms

The axiom confirmation mainly consists of an audit over all constants of `Benitoite.`. The following command follows dependencies from all constants of `Benitoite.` and fails if any axiom other than Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`) appears.

```sh
BENITOITE_TYPE_AUDIT_AXIOMS_ONLY=1 lake env lean -M 12288 tests/refinement_type_audit.lean
```

In addition, the main theorems and main lemmas are passed by name to `#print axioms`. The list consists of the main theorems of the core with refinements and the surface ([07-04 "Properties proved"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#properties-proved)), the main lemmas supporting them (the mutual induction of Property 1, the soundness of the checker, acceptance, and exhaustiveness, the connection between the local analysis of Scope and the evaluation of the accepted body, the preservation of the builder's leaves and cells, the equivalence of the decision for the interpolation part, and the preparation of exchange inputs), the example of `main` that satisfies the premises of surface target soundness (`TargetReachExamples.main_reach`), the example that satisfies the premises of the theorem on the normal return value (`ReturnMeaningExamples.return_refinement`, `ReturnMeaningExamples.guarantees_return_meaning`), the runtime corollaries of unreachable alternatives, the uniqueness of the destination of explicit widening, and the concrete examples of scoped upper bounds and the counterexamples of rules with the clause index allowance removed.

```sh
cat > /tmp/axioms.lean <<'LEAN'
import Benitoite
#print axioms Benitoite.Release.Refinement.config_progress
#print axioms Benitoite.Release.Refinement.config_preservation
#print axioms Benitoite.Release.Refinement.config_steps_preservation
#print axioms Benitoite.Release.Refinement.config_step_sound
#print axioms Benitoite.Release.Refinement.config_initial_typing
#print axioms Benitoite.Release.Refinement.config_effect_soundness
#print axioms Benitoite.Release.Refinement.config_effect_soundness_resources
#print axioms Benitoite.Release.Refinement.config_effect_soundness_noLamNames
#print axioms Benitoite.Release.Refinement.config_step_target_sound
#print axioms Benitoite.Release.Refinement.config_reachable_target_sound
#print axioms Benitoite.Release.Refinement.config_reachable_target_sound_event
#print axioms Benitoite.Release.Refinement.config_return_meaning
#print axioms Benitoite.Release.Refinement.config_return_refinement
#print axioms Benitoite.Release.Refinement.program_guarantees
#print axioms Benitoite.Release.Refinement.nonresource_guarantees
#print axioms Benitoite.Release.Refinement.Surface.desugar_typed
#print axioms Benitoite.Release.Refinement.Surface.HasTypeQ.desugar
#print axioms Benitoite.Release.Refinement.Surface.HasBlockQ.desugar
#print axioms Benitoite.Release.Refinement.Surface.surface_config_effect_soundness
#print axioms Benitoite.Release.Refinement.Surface.surface_config_target_sound
#print axioms Benitoite.Release.Refinement.Surface.surface_config_target_sound_event
#print axioms Benitoite.Release.Refinement.StandardModel.included_guarantees
#print axioms Benitoite.Release.Refinement.StandardModel.included_legacy_guarantees
#print axioms Benitoite.Release.Refinement.Surface.surface_guarantees
#print axioms Benitoite.Release.Refinement.Surface.linked_main
#print axioms Benitoite.Release.Refinement.Surface.checkProgramAccepted_main
#print axioms Benitoite.Release.Refinement.Surface.Check.checkExprAt_sound
#print axioms Benitoite.Release.Refinement.Surface.Check.checkBlockAt_sound
#print axioms Benitoite.Release.Refinement.Surface.CheckTables.checkProgram_sound
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.checkProgramAccepted_sound
#print axioms Benitoite.Release.Refinement.Surface.CheckAccept.acceptProgram_sound
#print axioms Benitoite.Release.Refinement.Surface.ScopeSound.productionRules_sound
#print axioms Benitoite.Release.Refinement.Surface.ScopeLower.analyzeBody_sound
#print axioms Benitoite.Release.Refinement.Surface.ScopeLower.analyzeBody_requiredIndex
#print axioms Benitoite.Release.Refinement.Surface.ScopeSound.scope_check_connection
#print axioms Benitoite.Release.Refinement.Surface.ScopeSound.scope_local_connection
#print axioms Benitoite.Release.Refinement.Surface.ScopeSound.scope_local_typed
#print axioms Benitoite.Release.Refinement.Surface.ScopeSound.scope_check_core
#print axioms Benitoite.Release.Refinement.Surface.ScopeSound.http_check_connection
#print axioms Benitoite.Release.Refinement.builder_step_no_event
#print axioms Benitoite.Release.Refinement.builder_step_frame
#print axioms Benitoite.Release.Refinement.capture_builder_cell
#print axioms Benitoite.Release.Refinement.resume_builder_cell
#print axioms Benitoite.Release.Refinement.drop_local_silent
#print axioms Benitoite.Release.Refinement.Surface.Check.interpAllowed_spec
#print axioms Benitoite.Release.Refinement.Surface.TargetReachExamples.main_reach
#print axioms Benitoite.Release.Refinement.ReturnMeaningExamples.return_refinement
#print axioms Benitoite.Release.Refinement.ReturnMeaningExamples.guarantees_return_meaning
#print axioms Benitoite.Release.Refinement.Surface.TargetObservedExamples.main_observed
#print axioms Benitoite.Release.Refinement.Surface.TargetObservedExamples.wrong_rule_unsound
#print axioms Benitoite.Release.Refinement.Surface.TargetObservedExamples.narrow_rejected
#print axioms Benitoite.Release.Refinement.Surface.TargetStepExamples.no_write_event_passwd
#print axioms Benitoite.Release.Refinement.Surface.TargetStepExamples.readCall_no_passwd
#print axioms Benitoite.Release.Refinement.Surface.TargetStepExamples.handleLogs_never_observes_data
#print axioms Benitoite.Release.Refinement.Surface.TargetStepExamples.wrong_rule_unsound
#print axioms Benitoite.Release.Refinement.Surface.TargetStepExamples.handleEtc_rejected
#print axioms Benitoite.Release.Refinement.Surface.TargetCoverExamples.main_reach
#print axioms Benitoite.Release.Refinement.Surface.TargetCoverExamples.program_target_sound
#print axioms Benitoite.Release.Refinement.Surface.TargetCoverExamples.main_never_passwd
#print axioms Benitoite.Release.Refinement.Surface.TargetWriteExamples.main_reach
#print axioms Benitoite.Release.Refinement.Surface.TargetWriteExamples.program_target_sound
#print axioms Benitoite.Release.Refinement.Surface.TargetWriteExamples.main_never_passwd
#print axioms Benitoite.Release.Refinement.Surface.Monad2Examples.desugared_typed
#print axioms Benitoite.Release.Refinement.Coverage.coverage_sound
#print axioms Benitoite.Release.Refinement.Coverage.coverage_extension_sound
#print axioms Benitoite.Release.Refinement.checkMatchWithView_exhaustive_sound
#print axioms Benitoite.Release.Refinement.irrefutableWithView_sound
#print axioms Benitoite.Release.Refinement.checkMatchWithView_unreachable_sound
#print axioms Benitoite.Release.Refinement.checkMatchWithView_unreachable_runtime
#print axioms Benitoite.Release.Refinement.checkMatchWithView_unreachable_runtime_of_C_Match
#print axioms Benitoite.Release.Refinement.firstAlt_not_unreachable
#print axioms Benitoite.Release.Refinement.HasTypeArmsQ.slotsOk
#print axioms Benitoite.Release.Refinement.ScopeWiden.widenPathIn_target_unique
#print axioms Benitoite.Release.Refinement.Surface.ScopeLower.analyzeBody_numbered
#print axioms Benitoite.Release.Refinement.Surface.ScopeState.requestLitBound_known_ports_wf
#print axioms Benitoite.Release.Refinement.Surface.ScopeSound.scope_local_typed_of_typed
#print axioms Benitoite.Release.Refinement.Surface.Check.builderOp_empty_rejected
#print axioms Benitoite.Release.Refinement.usefulWithView_extension_exhaustive
#print axioms Benitoite.Release.Refinement.builderApply_value_typed
#print axioms Benitoite.Release.Refinement.StateTyE.builder_new
#print axioms Benitoite.Release.Refinement.StateTyE.builder_operation
#print axioms Benitoite.Release.Refinement.StateTyE.builder_error
#print axioms Benitoite.Release.Refinement.StateTyE.builder_progress
#print axioms Benitoite.Release.Refinement.StateTyE.builder_live
#print axioms Benitoite.Exchange.CheckInput.prepare_sound
#print axioms Benitoite.Exchange.CheckInput.prepare_agrees
#print axioms Benitoite.Exchange.CheckInput.prepare_entry
#print axioms Benitoite.Exchange.BuiltinAgreement.standardCheck_sound
LEAN
lake env lean -M 12288 /tmp/axioms.lean
```

Separately from the list of main theorems, check the independent small proofs and the lemmas of shared definitions. These are not included in the premises and conclusions of the main theorems.

```sh
cat > /tmp/side-axioms.lean <<'LEAN'
import Benitoite
#print axioms Benitoite.Checked.ListIndex.checkIndex_failure_iff
#print axioms Benitoite.Checked.ListIndex.checkIndex_projection
#print axioms Benitoite.Checked.ListIndex.checkIndex_success_iff
#print axioms Benitoite.Checked.ListIndex.checkedIndex_get_eq
#print axioms Benitoite.Checked.ListLength.checkLength_invalid_first
#print axioms Benitoite.Checked.ListLength.checkLength_invalid_iff
#print axioms Benitoite.Checked.ListLength.checkLength_outOfRange_iff
#print axioms Benitoite.Checked.ListLength.checkLength_projection
#print axioms Benitoite.Checked.ListLength.checkLength_success_iff
#print axioms Benitoite.Checked.NonEmptyList.nonEmpty_failure_iff
#print axioms Benitoite.Checked.NonEmptyList.nonEmpty_from_to
#print axioms Benitoite.Checked.NonEmptyList.nonEmpty_head_tail
#print axioms Benitoite.Checked.NonEmptyList.nonEmpty_map
#print axioms Benitoite.Checked.NonEmptyList.nonEmpty_success_iff
#print axioms Benitoite.Checked.NonEmptyList.nonEmpty_to_from
#print axioms Benitoite.Checked.Range.erase_make
#print axioms Benitoite.Checked.Scope.erase_makeEndpoint
#print axioms Benitoite.Library.ResultLaws.flatMap_left_identity
#print axioms Benitoite.Library.ResultLaws.flatMap_right_identity
#print axioms Benitoite.Release.Coverage.integer_atom_query
#print axioms Benitoite.Release.Coverage.integer_atoms_partition
#print axioms Benitoite.Release.Coverage.integer_covered_iff
#print axioms Benitoite.Release.Coverage.integer_full_no_other
#print axioms Benitoite.Release.Coverage.integer_interval_bounds
#print axioms Benitoite.Release.Coverage.integer_partition_unique
#print axioms Benitoite.Release.Coverage.integer_shapes_complete
#print axioms Benitoite.Release.Coverage.segments_ends
#print axioms Benitoite.Release.Coverage.segments_unique
#print axioms Benitoite.Release.Integer64Literal.toValue
#print axioms Benitoite.Release.Integer64Magnitude.negValue
#print axioms Benitoite.Release.Integer64Value.toInt_bounds
LEAN
lake env lean -M 12288 /tmp/side-axioms.lean
```

### Tests on independent inputs

First run the default `lake build`. The tests call the executables in `.lake/build/bin/`. Run the following at the root of the repository.

```sh
python3 -B tests/test_batch2_exchange.py
python3 -B tests/test_batch3_exchange.py
python3 -B tests/test_batch4_exchange.py
python3 -B tests/test_batch5_exchange.py
python3 -I tests/test_named_exchange.py
python3 -I tests/test_extensible_exchange.py
python3 -I tests/test_try_exchange.py
python3 -B tests/test_width_exchange.py
python3 -B tests/test_range_exchange.py
python3 -B tests/test_interval_exchange.py
```

The list consists of tests that confirm the exchange of independent inputs. Tests that scan certificates, re-check proofs, or read the language implementation's real source or full-comparison output (`test_certificate_scan.py`, `test_proof_recheck.py`, `test_range_sources.py`, `test_range_rejections.py`, etc.) are not included here and are run in the full-comparison stage. `test_certificate_scan.py` is also run from the `lean` unit of `scripts/check.sh`, and `test_named_final.py` is run from the `python` unit of `scripts/check.sh`. In the list, `test_width_exchange.py` writes inputs and outputs under `target/` of the language implementation's working tree when arguments are omitted. `batch2`–`batch5` are the names of independent input directories, and `b3`, `g2`, and `g3` are the names of groups of the language implementation's exports.

## Full comparison

The full comparison runs the six Lean entry points and `intervalDiff` against the language implementation's exports and compares the results of desugaring, the built-in table, exhaustiveness, surface checking, interval analysis, and the real VM ([07-03 "Differential testing"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#differential-testing)). The six entry points are `desugarDiff`, `builtinCheck`, `coverageDiff`, `coverageProgramDiff`, `surfaceCheck`, and `surfaceCheckAll`. It performs the default `lake build`, the builds of the six entry points and `intervalDiff`, the exports of the language implementation, and the comparison of each independent exchange and real source in order. The required time depends on the inputs and build state, so record it in the execution record. Output is placed under `target/` of the language implementation's working tree and is not placed inside this repository.

### Terms and variables

| Term | Content |
|---|---|
| Part | One of the `units` of the plan (`part`). It holds the range of inputs for a stage and the expectations. |
| Stage | The `stage` of a part. The unit of building, exporting, and comparison. |
| Bundle | A directory (`bundle`) that collects the materials a part reads. `prepare` and `pack-worker` create it. |
| Store | The output destination where `collect` merges the results from each machine. |
| Lock | The `run-worker.lock` that `run-worker` creates in the output destination. |
| Responder | `answer_proof_queries`, which answers proof queries. |
| Query | The unit in which Lean asks for a proof candidate. |
| Relevant state | The state of the inputs, code, and tools relevant to a check's result. The final relevant state is the state at the completion of a change and at a release candidate ([07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results)). |
| P1 | The acceptance condition that the Lean entry points also accept the inputs that Rust accepted. |
| A1 | The level of guarantee of the evaluation relation for interval analysis ([07-04 "Evaluation relation for the interval analysis target fragment"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#evaluation-relation-for-the-interval-analysis-target-fragment)). |
| Stage 2 and stage E | The formalization stages of 07-04. Stage 2 handles the main theorems, and stage E handles the connection to the language implementation's output. |
| Independent exchange and independent input | An independent exchange is a pair of an independently prepared exchange format and input. An independent input is that input document. |

The following variables are used by the commands in this section.

| Variable | Content |
|---|---|
| `$draft` | Path to the JSON plan of the full comparison. |
| `$prep` | Output destination of `prepare`. |
| `$pack` | Output destination of `pack-worker`. |
| `$host` | Name of the machine that runs the part (used in `machines/<name>/`). |
| `$repo` | Root of this repository's working tree on the machine that runs the part (absolute path). The language implementation's working tree is the adjacent `../Benitoite` or `BENITOITE_REPO`. |
| `$results` | Output destination of `run-worker` (per machine). |
| `$results_a` and `$results_b` | Output destinations of `run-worker` on the two machines. |
| `$cargo_target` | Cargo output destination of the language implementation. |
| `$store` | Store of `collect`. |
| `$failed` | Destination to which the directories of failed parts are moved. |
| `$merged` | Output destination of `merge`. |
| `$reuse` | Output destination of `reuse-plan`. |
| `$previous_prep`, `$previous_results`, and `$previous_diff` | Output destination of the previous `prepare`, store of the previous results, and the whole uncommitted diff when the previous plan was made (the output of `git diff --binary HEAD`). |
| `$previous_merged` | Output destination of the previous `merge`. |
| `$merged_full` | Results composed separately without reuse. |
| `$compare_json` and `$proof_compare_json` | Output destinations of the reports of `compare-results` and `formal_proof_compare.py`. |
| `$parts` | List of IDs of the parts passed to `run-worker`. |

### Plan

The full comparison requires a plan in JSON. This repository does not include a plan. There is no generator that creates the plan JSON itself. Prepare the plan as JSON with the fields below. The format follows [07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results), and the plan validation of `scripts/check/formal_plan.py` checks the following fields.

| Field | Content |
|---|---|
| `version` | 1 or 2. Version 1 is a single-machine plan and does not have `distributed`. Version 2 is a multi-machine plan and must have `distributed: true`. |
| `profile` | `full` or `local`. An execution without arguments uses only `full`. |
| `base` and `head` | 40-digit Git IDs. `head` matches the `HEAD` of this repository's working tree. |
| `source` | `changedPaths`, `diffSha256`, and `untracked`. `diffSha256` is the SHA-256 of `git diff --binary HEAD`. |
| `tools` | Tools with `name`, `version`, and `sha256`. It must include a tool named `lean-toolchain` and a tool named `lean`, and on multiple machines it also includes `rustc`. |
| `config` | `cargoFeatures`, `leanArgs`, `exchangeVersions`, `seed`, `proofSteps`, `timeoutSeconds`, `proofExchange`, and `memoryLimits`. In `full`, it also has `exportTestOptLevel` and `productionProofMultiplier`. |
| `artifacts` | `path`, `bytes`, and `sha256` of the materials placed in the bundle. |
| `units` | Parts. Each has `id`, `stage`, `first`, `last`, `keys`, `rowKeys`, `expected`, and `dependsOn`. |

The `stage`, `keys`, and `rowKeys` of `units` must match the check stages and input shapes defined by `scripts/check/formal_plan.py`.

If `prepare` is run with an empty `artifacts` array, it creates the bundle from the language implementation's exports and fills in `artifacts` (only for a `full` plan). For a `full` plan, place the reviewed `expected-diff.json` in the same directory as the plan file (the fields are checked by `_preparation_diff` of `scripts/check/formal_plan.py`). Take `head` and `source` from this repository's working tree when the plan is made: `head` must match `HEAD` at that time, `source.changedPaths` must match the list of `git diff --name-only HEAD`, and `source.diffSha256` must match the SHA-256 of `git diff --binary HEAD`.

`scripts/check-formal.sh` without arguments reads the plan in `BENITOITE_FORMAL_PLAN` (the default is `scripts/check/formal-execution-plan.json`). If there is no plan, it ends with `full execution plan is missing`. To run with a specified plan, pass the environment variable as follows.

```sh
BENITOITE_FORMAL_PLAN=/path/to/execution-plan.json scripts/check-formal.sh
```

Only a single-machine version 1 `full` plan runs without arguments. This invocation runs all parts of the plan in order, composes and `verify`s them, and copies the manifest to the three output destinations. For a `local` plan or a multi-machine plan (version 2, `distributed: true`), use the procedure from `prepare` onward.

### Execution and output

`prepare` validates the plan and outputs `execution-plan.json` and the bundle. When recreating the language implementation's exports, also start from `prepare`. After preparing the plan, run `prepare` as follows.

```sh
bash scripts/check-formal.sh prepare --plan "$draft" --output "$prep"
```

The comparison outputs are divided into three destinations. `run-ID` uses the shell process number by default and can be changed with each environment variable.

| Output | Default destination | Environment variable |
|---|---|---|
| Desugaring, built-in table, program exhaustiveness, surface checking, and feature-specific exchange | `target/desugar-diff/run-ID/` | `BENITOITE_DESUGAR_DIFF_DIR` |
| Ordinary exhaustiveness and view independent inputs | `target/coverage-diff/run-ID/` | `BENITOITE_COVERAGE_DIFF_DIR` |
| Interval exports, independent comparison, Rust/Lean analysis, evaluation relation/VM, and overall manifest | `target/interval-diff/run-ID/` | `BENITOITE_INTERVAL_DIFF_DIR` |

The three output destinations must be new locations in the language implementation's working tree each time, or empty directories. The interval output destination is placed under `target/interval-diff/`. A location that is the same place or a parent or child of another by real path, a path containing `..`, or reuse of old output is rejected. This condition is also required after resolving symbolic links.

The base for relative input paths passed to `check-formal.sh` (`--plan`, `--input`, `--source`, `--previous-results`, etc.) is the root of BenitoiteFormal. The base for relative `--output` paths that specify comparison output destinations (including the re-read destination of `verify`) and the environment variables in the table above is the root of the language implementation's working tree, and locations outside the language implementation's tree cannot be specified. When using the output of `prepare` as input to the next command, pass absolute paths to `--plan` and `--input` so that the base is not mistaken. `compare-results --output`, which writes only the comparison report, uses the root of BenitoiteFormal as its base, like the inputs (it can also write outside the language implementation's tree).

The constraint on full-comparison identification is described in "What is proved and what is not proved". The fingerprint of reuse (`reuse-plan`) is also made only from the formalization tree and does not detect changes to the language implementation. The `desugar-export` of `prepare` runs on a temporary tree that contains only the tracked files of the language implementation. Untracked files of the language implementation are not visible from this stage, but are visible from stages that use the actual language implementation tree.

### Interval comparison

In interval analysis, the real CLI is also built from the same relevant state, and the evaluation relation and the VM's values, failures, and reachability are compared on closed target inputs. The four interval exports are run sequentially for identity, manifest, range, and vm. `tests/test_interval_exchange.py` compares the independent expectations of the five profiles (base, flow, width, range, domain) with analyze/eval, reads each of the following 10 families from `--rust-dir`, and checks ordinary analysis. Table paths are relative to the interval output destination.

| Set of real sources | Directory |
|---|---|
| All existing cases and independent programs | `programs/`. Concatenate after checking the input names, groups, and order of the two original corpora |
| Correspondence between the identities of the original AST and Surface | `identity/` |
| All relation definitions and budget stops | `manifest/manifest-interval/` |
| Ordinary analysis of Range | `range/interval/` |
| Original and annotated sources of arithmetic and flow | `vm/original/` and `vm/instrumented/` |
| Original and annotated sources of Range | `vm/range/original/` and `vm/range/instrumented/` |
| Original and annotated sources of shifts | `vm/shifts/original/` and `vm/shifts/instrumented/` |

The standalone interval exchange uses version 3 of `interval-corpus` and `interval-report`, embedded Surface version 18, and traversal version 1. Every original definition must have a `rangeParams` array listing the kinds of its range parameters in declaration order. The array is empty if no range parameters are declared. The Lean reader rejects older interval inputs and inputs with a different embedded Surface version. The field contracts are specified in [07-04 "Standalone exchange reader for interval analysis"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#standalone-exchange-reader-for-interval-analysis).

The version-matched comparison checks normal values, warning candidates, merged user-facing warnings, operation counts, peak simultaneous retention, stop locations, and classifications, and also confirms the manifest of all relation definitions and the unobserved and unanalyzed ranges. Read the number of type-checking successes, analysis out-of-scope, Top, and budget stops separately from evaluations excluded with reasons. Do not treat an empty comparison, agreement only on all Top, or depth-based analysis exclusion as success.

The comparison output is placed in `comparison/`. The two modes of the five profiles are summarized in `profile-manifest.json`, the analyses of the 10 families in `real-source-summary.json`, and the evaluation relation and real VM in `vm/vm-summary.json`, `vm/range/range-vm-summary.json`, and `vm/shifts/shift-vm-summary.json` (all under `comparison/`). Inputs in the shift domain and Byte and UnsignedInteger8 inputs are separated as VM checks against independent expectations and are not added to the count of agreement with the evaluation relation. The comparison scope, including the three fields of Range, the projection of the same success value, and the precedence of reversal, and the limits of A1 follow [07-04 "Evaluation relation for the interval analysis target fragment"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#evaluation-relation-for-the-interval-analysis-target-fragment).

Before comparison, `interval-collect` reads the exports one by one and checks the headers between exports and the input names, groups, and order of the two original corpora. It does not copy the bodies, and saves the relative index, the input order, and the pre-comparison input hashes (`input-manifest.json`) to the interval output destination.

At the end of the full comparison, `scripts/check/formal_interval.py` checks all inputs and all reports of the three output destinations and their counts. `manifest-comparison.json` has the correspondence between independent inputs and all definitions of the 10 families, and `manifest.json` has the hashes of all files after execution and the comparison counts. The manifest itself is excluded from the hash list. It is finalized after the final check of the six entry points succeeds, and is read back to reject additions, omissions, alterations, and count differences. The public use of `Log.formatRecord` is also checked by the direct call to `log-standard` in `batch3/g2/corpus.json` of the desugaring output destination and by the success of the six entry points and the input hashes in `batch3/g2-exchange-results.json`.

The full comparison is assigned to the breakpoints that close the connection between Rust and Lean and to the final relevant state. The success of the default build, checks with only independent inputs, and local comparisons that do not use all cases are evidence for their respective scopes. When saving or citing full-comparison results, do not depend only on temporary `target/` logs; leave the input list, hashes, counts of each entry point, exclusion reasons, and execution state in a permanent record. The concrete assignment and citation conditions follow [07-03 "Implementation conventions and static checks"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#implementation-conventions-and-static-checks).

### Comparison of the run-time regular expression automaton

The stage `regex-nfa` compares the Thompson automaton that the language implementation uses for run-time whole-text matching of `String.matches` with the Lean model `Benitoite/Release/Refinement/RegexNfa.lean`. `scripts/check/formal_regex_nfa.py` runs the following three in order and fails if any of them ends with a nonzero status.

1. The test `nfa_dump_for_formal_comparison` of `benitoite-core` in the language implementation's working tree, with `BENITOITE_NFA_DUMP` naming the output file.
2. `tests/RegexNfaDump.lean` (`lake env lean -M 12288 --run`), which reads the syntax trees and strings from that output and writes the same lines from the model, adding the result of derivative-based matching.
3. `tests/compare_regex_nfa.py`, which compares the two outputs.

Before comparing lines, `tests/compare_regex_nfa.py` checks that both outputs are nonempty and that the case numbers are consecutive from 0. From the generation conditions of the test it builds the kind, parse result, and list of strings planned for each case, and checks each case of the language implementation's output against that plan; for the fixed boundary inputs it also checks the case header (the pattern or the tree). Enumerated cases are checked without their headers, because the comparison does not rebuild the enumeration. It also checks that the numbers of pattern cases, directly built tree cases, parse failures, string runs, and derivative lines equal those of the plan; that each string has the lines it needs (`st` until the end of the string or an empty state list, and `final` for a parsed pattern or a directly built tree; `pfinal` for a pattern); that each parsed pattern or directly built tree has `nfa`, `inst`, `probes`, and one `cls` line per character-class instruction; that state numbers are below the number of instructions and the numbers of strings, patterns, and probes are Unicode scalar values (the range ends of directly built trees may be surrogates or out of range on purpose); and that each `final` of the model is immediately followed by exactly one `deriv` with the same value. Enumeration uses a maximum of 4 leaves and operators in total for patterns and 3 for directly built trees. Fixed boundary cases are added separately. The stage does not run the larger enumeration. The stage's timeout is 600 seconds, the same as the stages that build with Cargo (`stageOverrides` of `timeoutSeconds`). When the full comparison runs `lake` under the wrapper of a shared Lake lock, the script runs its inner `lake` under the same wrapper. The two outputs are written to a new temporary directory for each run and removed after the comparison. Only `regex-nfa/report.json` in the desugaring output destination is kept, with the counts of cases, pattern and tree cases, parse successes and failures, string runs, state, instruction, class, and derivative lines, structure errors, and differences, the number of planned cases, the counts expected from the generation conditions, and the sizes. The full comparison accepts the stage only when the sizes are the defaults and the expected counts, the planned cases, and the counts equal those computed from the generation conditions of the default sizes. No file of expected results is kept. Because the stage reads an export built from the language implementation's Rust sources, whose changes the reuse keys do not detect, it is not reused ("Reusing previous results"). `tests/test_compare_regex_nfa.py` gives the comparison small handwritten outputs with missing, duplicated, reordered, and replaced lines, strings, and cases and checks that all of them fail. `scripts/check/test_formal_policy.py` runs `scripts/check/formal_regex_nfa.py` with small stand-ins for Cargo and Lake and checks that the stage fails when the export, the model, or the comparison fails, and gives the stage's check of the report a valid report and broken ones. Both need no build and run from the `python` unit of `scripts/check.sh`.

### Running on multiple machines

A multi-machine full-comparison plan (version 2, `distributed: true`) has parts, dependencies, tools, settings, and expectations, and the machine that runs a part is chosen at execution time. Each machine is sent a bundle containing only the materials for the parts or stages it runs. Because the materials are determined per stage, parts of the same stage can be moved between machines without rebuilding the bundle.

```sh
bash scripts/check-formal.sh pack-worker --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --stage surface-all --stage refinement-axioms --output "$pack"
# Pass the machine name (usually the host name) and the concurrency. If a required build is missing, run it first,
# and if it is in machines/<machine-name>/ of the output destination, use it after comparing the SHA-256 of the current executables with the record.
ssh "$host" "BENITOITE_FORMAL_JOBS=3 bash '$repo/scripts/check-formal-worker.sh' '$repo' '$host' '$pack' \
  '$results' '$cargo_target' surface-all-0000 surface-all-0001 refinement-axioms-0000"
```

The `$repo`, `$pack`, `$results`, and `$cargo_target` passed to the worker must be absolute paths.

The responder and the Lean comparison executables are launched with memory limits ([07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results)). On Linux machines, `systemd-run --user --scope` must be available (it must reach the user's systemd and its DBus even over ssh); if it is not available, that part does not run and is refused.

`environment.peakRssBytes` of a Linux part JSON is the maximum of `memory.peak` of the cgroup v2 of the scope created for each launch. For a script stage, it is the value of the whole scope including the script and its descendants, not the RSS of a single process. A part with no readable value has `null`, and if a limit was set, it is left in `memoryLimitBytes`. The macOS watchdog and recording by `wait4` are unchanged.

The comparison CLI is built in `formal-cli/` under the Cargo output destination of the language implementation's working tree (the explicit `CARGO_TARGET_DIR`, or `target/` of the language implementation's working tree if unspecified). `proof-rust-*` and `formal-check-test` use `formal-exchange/`. Range and interval comparisons use the CLI in `formal-cli/` and check it against the SHA-256 of the build record. The Cargo used for exports and the output destinations of tools that read `target/` of the language implementation's working tree directly are unchanged.

When two working trees on the same host are used at the same time, pass different machine names such as `host-a-2`. This is because the build output destination differs for each working tree. `run-worker` exclusively creates a lock `run-worker.lock` (containing the PID, host name, and machine name) in the output destination and removes it when finished. If the lock exists, `run-worker` for the same output destination and `collect` that uses it as a source or store refuse. If the lock remains after an abnormal termination, the operator checks `ps -p <PID>` on the host written in the lock, confirms that it is not running, and then removes the lock. To remove unstarted parts from a running machine, place `stop` in the output destination. It waits for running parts to finish and records the parts that were not started as `notStarted` in `worker-<machine-name>-exits.json`, then exits with status 1. The removed parts are run on another machine.

When re-running a failed part on another machine, move the directory of the failed part outside the output destination and then run the same ID. The output destination of each machine is merged into one store by `collect`. `collect` refuses parts with the same name but different contents and merges them into one if the contents are the same. All checks are performed before copying, so when it refuses, the store is unchanged and the same store can be retried after fixing the arguments. Pass the moved failed attempt to `--attempt`, and pass the cause and fix to `--cause` and `--fix` in the same order (for a build attempt, `machine-name/part-ID=directory`). `collect` records the chain of attempts in `collect.json` of the store, and `merge` reads it.

```sh
bash scripts/check-formal.sh collect --plan "$prep/execution-plan.json" --output "$store" \
  --source "$results_a" --source "$results_b" \
  --attempt "surface-all-0021=$failed/surface-all-0021" --cause 'signal 9 (memory)' --fix 'moved to host-b'
bash scripts/check-formal.sh merge --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --results "$store" --output "$merged"
bash scripts/check-formal.sh verify --plan "$prep/execution-plan.json" --output "$merged"
```

For a stage that reads all surface parts, such as `named-final`, run it with the collected store as the output destination on the machine that has the build of that store. The checks for composition and the fact that OS and CPU are not compared follow [07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results).

### Reusing previous results

In a multi-machine full comparison, specifying the previous plan and part results copies the raw evidence of previously successful parts for surface inputs and stages whose keys match, without running the Lean comparison. The targets to copy, the keys, the conditions for not copying, and the fact that nothing is copied in the final relevant state follow [07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results).

All parts of the previous run are collected in the same form as the store of `collect`: in one store at `<previous results>/<part-ID>/part.json`, and builds at `<previous results>/machines/<machine-name>/<part-ID>/part.json`. If a `part.json` of the previous plan is not in this form, `reuse-plan` refuses. The previous composition output (the output destination of `merge`) is also in this form and can be passed as is. A previous plan with worker assignments (version 1 `workers`) is refused. If the uncommitted diff of the previous plan includes `formal_plan.py`, pass the whole uncommitted diff of the previous run to `--previous-source-diff`. Otherwise, all surface inputs are run.

```sh
bash scripts/check-formal.sh prepare --plan "$draft" --output "$prep"
bash scripts/check-formal.sh reuse-plan --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --previous-plan "$previous_prep/execution-plan.json" --previous-results "$previous_results" \
  --previous-source-diff "$previous_diff" --output "$reuse"
# Put the inputs to copy and the previous materials of the stages into the bundle. Because the machine that runs a part is chosen at execution time,
# parts run on a different machine previously can also be copied.
bash scripts/check-formal.sh pack-worker --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --stage surface-all --output "$pack" --reuse "$reuse" --previous-results "$previous_results"
ssh "$host" "bash '$repo/scripts/check-formal-worker.sh' '$repo' '$host' '$pack' '$results' '$cargo_target' $parts"
bash scripts/check-formal.sh collect --plan "$prep/execution-plan.json" --output "$store" --source "$results"
bash scripts/check-formal.sh merge --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --results "$store" --output "$merged" --reuse "$reuse"
bash scripts/check-formal.sh verify --plan "$prep/execution-plan.json" --output "$merged"
```

The default is to pass `--previous-results`. Only when running on a machine that has the store of all previous parts may you omit `--previous-results`, make the bundle smaller, and pass the absolute path of the store to `BENITOITE_FORMAL_REUSE_SOURCES` so that it is read directly (`run-worker --reuse "$pack/reuse" --reuse-sources "$previous_results"`). Inputs that could not be copied leave the reason in `reuseFallbacks` of the surface part report, and stage groups that could not be copied leave the reason in `worker-<machine-name>-reuse-fallbacks.json` of the output. Whether to copy is decided by comparing the SHA-256 of the current executables of the copying machine with the record, and is not compared with the OS or CPU of the previous machine.

In a change that uses reuse for the first time, run the same plan without `--reuse` on an idle machine, compose it separately, and compare the two. Exit 0 is the acceptance condition.

```sh
bash scripts/check-formal.sh compare-results --left "$merged" --right "$merged_full" --strict-raw \
  --output "$compare_json"
```

In the final relevant state, do not use `--reuse`, and add `--final` to composition and re-reading. `--final` refuses the specification of a reuse list and results containing copied parts or inputs.

### Comparing proofs with the previous full comparison

After changing the responder or Lean re-checking, the full comparison compares the proof exchange of surface parts with the previous full comparison by the keys of inputs, entry points, and queries. Because `compare-results` compares rows, counts, and raw materials by part ID, differences are numerous when the plan version or part division differs, and it does not compare the per-row state of query responses or the use of certificates by entry point. The comparison is performed by the following script, and exit 0 is the acceptance condition.

```sh
python3 -B scripts/check/formal_proof_compare.py --left "$previous_merged" --right "$merged" \
  --output "$proof_compare_json"
```

Pass the output destinations of `merge` (`results.json` and the parts' `part.json`) on both sides. Compositions of version 1 plans with worker assignments are also read. The pass conditions are as follows. Rows of queries proved before do not become other than proved. For each entry point present on both sides, `used` plus `undetermined` equals `unused` (the difference between the `used` and `undetermined` divisions is treated as a known difference). The current side has zero rejected certificates. There is no preparation failure caused only by a cutoff without a certificate. Rows of cutoffs in an exchange that ended in acceptance are limited to those of a candidate different from the accepted candidate (the cutoff paragraph of [07-04 "Properties proved"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#properties-proved)) or those of an arbitrary obligation. Rows that matched before and rows accepted by Lean are still the same, and there is no row of a P1 violation. Exit 1 means that a condition was broken, and 2 means that the store cannot be read. The report also records the counts of `aboveProductionLimit` and `comparisonLimitExceeded` and their change by entry point, the number of response operations and the total number of steps used, and the accepted cutoff rows and the state of the exchange before the entry point. The self-test is `--self-test`, and it runs from the full-comparison self-test (`scripts/check/test_formal_policy.py`).

## Status

The six ordinary entry points read corpus 26; builtins and stdlib read table 10; coverage reads version 8; and coverage-program reads version 9. Corpus 25 is the version of the desugaring input format, and table 10 is the version of the builtins and stdlib table format. Corpus, builtins, and stdlib have the same `standardTable` identifiers as the embedded standard catalog. The independent-input tests pass handwritten independent inputs to each entry point and to `intervalDiff` of interval analysis. The default build, the independent-input tests, and the axiom confirmation are evidence for the Lean stage and are distinguished from the evidence of the full comparison with Rust by `scripts/check-formal.sh`.

The rules for the fields of corpus 26 and table 10 follow [07-04 "Exchange format versions"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#exchange-format-versions) and [named independent inputs](tests/named-exchange/README.md#corpus-26-と-table-10-の欄) (in Japanese). The details of the rejection of older versions, `rangeParams`, `nranges`, and `lambdaEffects` are there.

The judgments, checks, and theorems of the old `Core` and old `Surface`, and the main theorems of the judgments of the old `Release` and the modules read only by them, were removed. The roles and readers of the 74 modules of the old `Release` and the 3 modules of the old `Surface` that remain in the default imports are described in the table of [07-04 "Correspondence with 01-12"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#correspondence-with-01-12).

## Structure

| Directory or file | Content | Section of the design document |
|---|---|---|
| `Benitoite/Release/Refinement/` | The core with refinements. Syntax (`Syntax`), typing (`Typing`), transitions (`Semantics`), state typing (`StateTyping`), trust conditions, the model of standard declarations and the built-in table, exhaustiveness (`Coverage`, `CoverageInitial`, `CoverageExtension`, `CoverageRuntime`), the embedding of old judgments (`Legacy*`), and local references to the image of old-syntax states (`EmbeddedLocalRefs`) | 01-12 "Core calculus formalization with refinements" through 01-12 "State typing with refinements" |
| `Benitoite/Release/Refinement/MainStatements.lean` / `MainProgress.lean` / `MainTheorems.lean` / `MainEffects.lean` / `MainConfigEffects.lean` / `MainConfigTargets.lean` / `MainConfigStepSound.lean` / `MainConfigTheorems.lean` | The statements and proofs of Properties 2 and 3 of configurations including the resource table and of target soundness (progress is in `MainProgress`), the bundle of public statements `ProgramGuarantees`, the lemmas of old relations, and the embedding of the old model that does not handle resources | 01-12 "Properties to verify" |
| `Benitoite/Release/Refinement/StandardModelApplication.lean` / `SurfaceLibrary.lean` / `SurfaceMain.lean` | Application of the main theorems to programs containing standard declarations, and the main theorems for the surface main | 01-12 "Properties to verify" |
| `Benitoite/Release/Refinement/Surface/` | Syntax, typing, desugaring, and Property 1 of the surface with refinements (`Property1*`, `Theorems`), the checker and soundness (`Check*`), the surface that concretizes ranges (`OpenSurface*`), and local Scope analysis and acceptance of mandatory decisions (`Scope*`, `CheckAccept*`) | 01-12 "Elaborated surface syntax and surface typing", 01-12 "Surface checking and acceptance with refinements", and 01-12 "Connection theorems for local Scope analysis" |
| Directly under `Benitoite/Release/`, and under `Release/Lemmas/` and `Release/Order/` | The 74 modules of the old `Release`. The domain of the embedding into the core with refinements, shared definitions and their dependencies, and the dependencies of all declarations of the retained modules | 07-04 "Correspondence with 01-12" |
| `Benitoite/Surface/` | The 3 modules of the syntax of interval inputs (`Syntax`, `BuilderSyntax`, `FormatSpec`) | 01-12 "Evaluation relation for the interval analysis target fragment" |
| `Benitoite/Exchange/` | Reading and writing the exchange format, conversion to the surface with refinements, preparation of check inputs (`CheckInput`), the name mapping that maps internal names to standard names (`CanonicalNames`; an example is `CanonicalNamesExamples`), checking against the standard table (`BuiltinAgreement`), and inputs of mandatory decisions (`Observe`) | 07-04 "Exchange format versions" |
| `Benitoite/Interval/` | The evaluation relation, analysis, and budget of interval analysis, and the connection to the surface with refinements | 01-12 "Domain of closed integer intervals" through 01-12 "Standalone exchange reader for interval analysis" |
| `Benitoite/Scope/` | The domain and covering of operation target ranges, and the adopted definitions of local analysis | 01-12 "Domain and covering of operation target ranges" through 01-12 "Connection theorems for local Scope analysis" |
| `Benitoite/Checked/` / `Benitoite/Library/ResultLaws.lean` / `Benitoite/Shared/` | Independent small models of checked values, small proofs of the laws of Result, and shared definitions of intervals and approximations | 01-12 "Standalone small models of checked values" and 01-12 "Result laws and concrete examples of two-argument dictionaries" |
| `DesugarDiff/` / `BuiltinCheck/` / `CoverageDiff/` / `CoverageProgramDiff/` / `SurfaceCheck/` / `IntervalDiff/` | The 7 executables (`lean_exe` of `lakefile.toml`). The six entry points and `intervalDiff` | |

Definition names correspond to the names of the rules of 01-12 (rule `E-Return` is constructor `Step.E_Return`, rule `C-Sub` is `HasTypeCQ.C_Sub`, and rule `K-Let` is `ContTy.K_Let`).

## Review

Review requests and responses for definitions and statements are kept with the records of the corresponding changes and are not published.

In review, confirm that the definitions agree with the reason for the change and the intent of the rules of 01-12, that the copy of the English version of 01-12 agrees with the definitions, that the statements of the theorems agree with the properties of 01-12, and that the assumptions are limited to those listed in 07-04. The body of a proof is not reviewed if it passes `lake build` (07-04 "Review and handling of discovered errors").

## License

Licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT License](LICENSE-MIT), at your option (`MIT OR Apache-2.0`).

Copyright (c) 2026 tecogonaz and Benitoite contributors
