# BenitoiteFormal

Japanese translation: [README-ja.md](README-ja.md)

BenitoiteFormal is the Lean 4 formalization for stage 2 (the stage that handles the main theorems) of the formal verification of the [Benitoite](https://github.com/tecogonaz0439/Benitoite) language implementation, together with the tools for the full comparison with the implementation. It is developed alongside Benitoite and tagged with the same version numbers. No packages are provided. The structure of this repository is described in "Structure" below, and the working rules for agents are in [AGENTS.md](AGENTS.md).

The rules of the design document [Core calculus and desugaring](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/01-spec/01-12-core-calculus.md) are defined in Lean, and for the core with refinements `Benitoite.Release.Refinement` and the surface with refinements `Benitoite.Release.Refinement.Surface`, the project proves Properties 1–3, target soundness, the exhaustiveness decision, and the soundness of the checker and acceptance. The authoritative judgments and main theorems are placed in these two namespaces. The modules of the old `Benitoite.Release` and the old `Benitoite.Surface` are limited to the domain of the embedding into the core with refinements, the shared definitions and their dependencies, and the syntax of interval inputs ([07-04 "Correspondence with 01-12"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#correspondence-with-01-12)). The targets, approach, assumptions, and correspondence with 01-12 are specified in 07-04. The English version of the design documents in the language implementation's repository is authoritative. For the formalized rules, the Lean definitions here are authoritative, and the rules of 01-12 are a copy of them. When changing a formalized rule, change the Lean definitions and the copy of 01-12 in the same change, and confirm that `formalPlan check-build` passes (it runs `lake build` and rejects `sorry`). The outputs of the language implementation's decisions and type checking are compared with these (stage E).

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

The following are required for local checks that do not need the language implementation's working tree (the default `lake build` and the axiom audit).

- Lean 4.34.1 (fixed by `lean-toolchain`). The toolchain is installed by elan.
- `sha256sum` (GNU coreutils format output). The default `lake build` uses it to check the fingerprint of the standard catalog ([Benitoite/Exchange/StandardSource.lean](Benitoite/Exchange/StandardSource.lean)).
- `git`.
- A 12 GiB memory limit per Lean process (the `moreLeanArgs` of `lakefile.lean`). The same limit is applied to `lake env lean` when checking a single file. Lean builds are not run in parallel. Run on a machine with at least 12 GiB of free memory. The Lake configuration is written in Lean (`lakefile.lean`) because the process-execution C helper (`FormalCore/Sys/process_exec.c`) is linked as an `extern_lib`.
- A C compiler (`cc`, the compiler Lake's `buildO` uses by default), needed to build that helper. The helper is compiled as position-independent code (`-fPIC`), since the Lean toolchain links the executables as position-independent executables and some Linux compilers (Fedora's GCC, for example) do not emit such code by default. On Linux the executables link against the Lean toolchain's bundled glibc 2.26, so the helper calls only functions that glibc 2.26's `libc.so.6` already provides at the symbol versions it exports (`stat`, for instance, resolves to `__xstat@GLIBC_2.2.5`; `pipe2` and `waitid` arrived well before 2.26), using `fork`/`execve` for spawning instead of `posix_spawn_file_actions_addchdir_np`, which arrived in glibc 2.29; on macOS any supported SDK works, and the standardized `addchdir` is referenced only when building against a macOS 26 SDK (older SDKs use the `_np` form).

The evidence and shared-input checks and the full comparison require the language implementation's working tree (the same version tag). Specify it with `BENITOITE_REPO`.

The following are required only for the full comparison.

- The Rust toolchain (`cargo`, `rustc`) and the feature `formal-exchange`.
- On Linux, `systemd-run --user --scope` (it must reach the user's systemd and its DBus even over ssh). On macOS, the full comparison itself launches each stage in its own process group and watches it (no separate tool is needed).

## Checks

Run the local checks directly. Build the executables first (`lake build` builds them into `.lake/build/bin/`).

```sh
lake build
./.lake/build/bin/formalPlan check-build
./.lake/build/bin/formalPlan check-inputs evidence
./.lake/build/bin/formalPlan check-inputs shared
./.lake/build/bin/formalPlan self-test
./.lake/build/bin/formalSuite test-all
```

| Check | Content | Language implementation's working tree |
|---|---|---|
| `formalPlan check-build` | `lake build` rejecting places where proofs are omitted (`sorry`), including warnings replayed from a cached build log. It applies the same gate (`verifyLeanBuildOutput`) as the `lean-build` stage but builds different targets: the default targets except the running `formalPlan` executable, for which the `FormalPlan` library is built instead. Run `lake build` first when the `formalPlan` binary itself must be relinked | Not needed |
| `formalPlan check-inputs evidence` | Semantic fact checks of the evidence and approval decisions for surface expectations (statuses, diagnostic codes and locations, modes, and the other facts each row depends on; wording and help text are not compared) | Needed |
| `formalPlan check-inputs shared` | Byte-for-byte agreement of shared copies | Needed |
| `formalPlan input-mutation-test --bundle <dir> --work <dir> [--store <dir>] [--cargo-target <dir>] [--staged <dir>] [--only <stage>]...` | Tamper tests of nine mutations across eight stages (`certificate-scan`, `proof-recheck`, `range-sources`, `surface-all`, `named-final` (two mutations), `interval-collect`, `interval`, `interval-manifest`): each stage runs on the unmodified staged copy as a control, then on the mutated copy, which must fail for the registered reason; the staged real inputs are hashed before the control and verified unchanged after the mutated run. `--staged` (the upstream stage reports) is required for the `named-final` mutations | Needed, with a prepared bundle |
| `formalPlan self-test` | Self-tests of the full-comparison tools (content-addressed store, task keys and their invalidation, build and process limits including the OOM guard, the axiom audit, and the semantic evidence check (`check-inputs evidence`)). `--only <suite>` runs a single named suite. Run it as an unprivileged user: its negative examples of unreadable entries rely on errors that do not depend on privileges (a path through a regular file, a loop of links), but its other checks are written for an ordinary user | Needed for some suites |
| `formalSuite test-all` | Exchange, interval, proof, and miscellaneous tests on independent inputs, plus a CLI smoke test | Needed for some suites |
| `formalSuite certificate-scan --formal-root . --plan ./.lake/build/bin/formalPlan --output <dir>` and `lake env lean -M 12288 tests/CertificateScan.lean` | The two certificate-scan tests that need no language implementation's working tree: the first runs `gen-cert-scan --check` and the `surfaceCheck` executable built by the default build on the scan fixtures, and the second checks handwritten query and response documents. They catch a change of the proof-query or proof-response format whose fixed expectations are otherwise read only by the full comparison (the `certificate-scan` and `certificate-scan-axioms` stages). Run them after `lake build` in work that changes the proof-query or proof-response format | Not needed |

`input-mutation-test` also needs the language implementation's CLI and proof solver (`answer_proof_queries`) built beforehand under the Cargo target given with `--cargo-target` (or `CARGO_TARGET_DIR`, or `--store`); `formalPlan prepare` builds them. For the two `named-final` mutations, `--staged <dir>` must contain the upstream stage reports with this layout: `desugar/p1-scope` (from `program-desugar`), `desugar/surface-check/shards` (from `surface-all`), and the scalar reports `desugar/report.json`, `desugar/builtin-report.json`, `desugar/named-programs-coverage-report.json`, `coverage-source/report.json`, `coverage-source/future-report.json`, the four `desugar/batch3/{k3,k4,m1,t3}-exchange-results.json` files, and the ten `desugar/<stem>-surfaceCheck-report.json` files of the named-input stages.

Headings referenced from this repository's Lean sources and documents are not checked automatically: the language implementation repository's own heading check scans only its own tree, so references from this repository are not compared anywhere. Update such references when a heading changes.

For work that does not change Lean (documents only), run the two `check-inputs` commands. Run `lake build` and then `formalPlan check-build` for work that changes Lean, on a machine with enough memory; `check-build` does not relink the running `formalPlan` binary, so the preceding `lake build` is what rebuilds it. The output destinations and saved artifacts of the full comparison are described in "Plan and execution" and "Running on multiple machines" under "Full comparison" below.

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

First run the default `lake build`. The tests are implemented in `formalSuite` and call the executables in `.lake/build/bin/`. Run the following at the root of the repository.

```sh
./.lake/build/bin/formalSuite test-all
```

`test-all` runs the exchange tests, the interval tests, the proof tests, the miscellaneous tests, and a CLI smoke test. It does not include the eight independent exchange stages; run those one at a time with `formalSuite independent --stage <name>` (`width-independent`, `named-independent`, `extensible-independent`, `try-independent`, `batch2-independent`, `batch3-independent`, `batch4-independent`, and `range-independent`), and the interval tests with `formalSuite interval-tests`.

Tests that scan certificates, re-check proofs, or read the language implementation's real source or full-comparison output are not included here; they run as stages of the full comparison. In the independent-input fixtures under `tests/`, `width-independent` writes inputs and outputs under `target/` of the language implementation's working tree when run through the full comparison. `batch2`–`batch5` are the names of independent input directories, and `b3`, `g2`, and `g3` are the names of groups of the language implementation's exports.

## Full comparison

The full comparison runs the six Lean entry points and `intervalDiff` against the language implementation's exports and compares the results of desugaring, the built-in table, exhaustiveness, surface checking, interval analysis, and the real VM ([07-03 "Differential testing"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#differential-testing)). The six entry points are `desugarDiff`, `builtinCheck`, `coverageDiff`, `coverageProgramDiff`, `surfaceCheck`, and `surfaceCheckAll`. It performs the default `lake build`, the builds of the six entry points and `intervalDiff`, the exports of the language implementation, and the comparison of each independent exchange and real source in order. The required time depends on the inputs and build state, so record it in the execution record. Output is placed in the bundle, store, and run directories given to `formalPlan` and is not placed inside this repository. Cargo build artifacts of the language implementation are placed in the Cargo target directory given with `--cargo-target`, else in `CARGO_TARGET_DIR`, else in `$store/cargo-target` (the store given to `run` or `prepare`); a target inside the language implementation's working tree is refused.

### Terms and variables

| Term | Content |
|---|---|
| Task | One unit of the plan. It is identified by a content key computed from its inputs, tool closures, and configuration; its display id names the stage and shard (for example `surface-all-0000`). |
| Stage | The kind of a task (build, export, or one comparison). The unit of building, exporting, and comparison. |
| Bundle | A directory that collects the materials produced by `prepare` from the language implementation's exports. |
| Store | The content-addressed store that holds passed task results and run sessions. Rerunning with the same store reuses passed tasks whose keys match. |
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
| `$bundle` | Output destination of `prepare` (the exported materials). |
| `$store` | Content-addressed store directory. |
| `$plan` | Path of the plan JSON written by `formalPlan plan`. |
| `$run` | Output destination of `finalize` (holds `run-manifest.json`). |
| `$previous_run` | A previous finalized run directory, for `compare-runs`. |
| `$cargo_target` | Cargo output destination of the language implementation. |
| `$compare_json` | Output destination of the `compare-runs` report. |

### Plan and execution

The plan JSON is created by `formalPlan plan`; it is not written by hand and this repository includes no plan. `prepare` runs the language implementation's exports into the bundle, and `plan` computes every task key from the bundle, the store, and the closures of the tools and inputs each stage reads.

```sh
./.lake/build/bin/formalPlan attest-self --store "$store"
./.lake/build/bin/formalPlan prepare --output "$bundle" --store "$store" --cargo-target "$cargo_target" --allow-processor-target-staging
./.lake/build/bin/formalPlan plan --profile full --bundle "$bundle" --store "$store" --output "$plan"
./.lake/build/bin/formalPlan run --plan "$plan" --store "$store" --jobs 4
./.lake/build/bin/formalPlan finalize --plan "$plan" --store "$store" --output "$run" --final
./.lake/build/bin/formalPlan verify --plan "$plan" --run "$run" --store "$store" --final
```

`run` executes the tasks whose keys are not already passed in the store, or passes them from the store when their keys match; `--fresh` forces execution. Resource limits (memory and time per stage) are read from `FormalPlan/limits.json` and are not part of the task keys. `finalize --final` verifies plan completeness, artifact hashes, and zero P1 violations, and writes `run-manifest.json`; `verify` re-reads a finalized run and repeats the checks. Both read each task's counts, verdict, and artifacts from its passed entry in the store, under the store's run lock (`run-worker.lock`): while a `run`, `plan`, `import`, `cas-invalidate`, or another `finalize` or `verify` of the same store holds it, they refuse with `lock already held`. `plan`, which reads the store's passed entries to count the tasks it expects to pass from the store, holds the same lock and refuses the same way. `finalize`, with or without `--final`, also refuses a task that its session records as not passed (for example a `--fresh` execution that failed, which leaves the earlier passed entry in the store), since the manifest would record it as passed and `verify` compares the manifest with the session. To finalize the earlier passed results, name the session in which they passed with `--session`. Part of plan completeness is that the `surface-all` executable reads the key of the input it checks with an independent batch proof cycle from the module that `finalize` also reads (`FormalCore/Surface/IndependentBatch.lean`): that module must be in the source closure the stage's task key carries, so the two keys are one definition and changing it changes the stage's key.

When a `--fresh` execution passes and its key already has a passed entry, the execution must reproduce that entry's stage and item, verdict (status, exit code, failure reason), counts (including P1 violations), and whether process-group isolation and memory measurement were active, and, for `surface-all`, which keeps its verdict and counts in its own report rather than in a counts file, the verdict fields of `surface-report.json` (`passed`, `gateError`, `inputCount`, `rowCount`, `counts`, `comparisonCounts`, `productionCounts`, and each row's key and comparison). When it does, the entry is replaced by that execution's result and artifacts, so `finalize` and `verify` read those of the latest execution: the new entry is built in full under the store's `tmp/` and swapped in by two renames (the previous entry aside, then the new one into place; when the second fails, the previous one is put back), and the previous entry is removed only after the new one is in place. When it does not, the task fails, the execution is recorded as a failed attempt with the differing fields as its reason, and the stored entry, and the build receipt of a build stage, are left as they were. Elapsed time, peak RSS, the memory limit, the audit provenance (commits, machine, OS, architecture, toolchain versions, time), and the rest of the artifacts are not compared, since they differ between executions of the same key (stage reports carry elapsed-time fields, store paths, and the sizes and hashes of the files they reference, and the logs carry timings). A `--fresh` run of part of a plan replaces only the entries of the tasks it executes. An entry directory that holds no verified passed result of its key (a missing or not passed `result.json`, or tampered artifacts) is a broken entry: an execution that would store under it fails as an attempt that names it, and it stays until it is discarded with `cas-invalidate --digest`. Without `--fresh`, a stored passed entry is kept: the build stages, which always execute, keep it without this comparison. Every writer of the entries (`run`, `import`, `cas-invalidate`) and every reader (`plan`, `finalize`, `verify`) holds the store's `run-worker.lock`.

Every stage process of `run`, and every export process of `prepare`, starts from an empty environment. It receives the fixed variables `BENITOITE_REPO`, `BENITOITE_FORMAL_REPO`, `CARGO_TARGET_DIR`, `CARGO_INCREMENTAL=0`, and `CARGO_NET_OFFLINE=true`; its own temporary directory as `TMPDIR`, `TMP`, `TEMP`, and `BENITOITE_FORMAL_TMP` and its own empty directory as `HOME`, both under the stage's work directory, which is created inside its removal and removed after the stage, also when creating a part of it fails (a work directory that cannot be removed fails the run, after the stage's own failure if it failed); `LANG=C.UTF-8` and `TZ=UTC`; and, from the environment of `formalPlan run`, only `PATH`, `CARGO_HOME`, `RUSTUP_HOME`, `ELAN_HOME`, `SDKROOT`, `DEVELOPER_DIR`, and the user session's `XDG_RUNTIME_DIR` and `DBUS_SESSION_BUS_ADDRESS`, each only when that environment has it (a missing `CARGO_HOME`, `RUSTUP_HOME`, or `ELAN_HOME` is resolved to `.cargo`, `.rustup`, or `.elan` under that environment's `HOME`). Variables such as `RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, `RUST_TEST_THREADS`, or other `BENITOITE_*` variables do not reach a stage. An export process gets its own temporary directory and empty home outside the export output (removed after the export; a failed removal fails `prepare` in the same way), `CARGO_PROFILE_TEST_OPT_LEVEL=1`, and the variables of its export stage. The `bin` directories of the toolchains the run checked (below) lead the `PATH` of a stage or export process, a `cargo` command starts the checked Rust toolchain's own `cargo`, and `$LAKE` is the checked Lean toolchain's own `lake`. The names and the fixed values are defined in `FormalPlan.StageEnv` and are therefore in every task key and every export key; the values taken from the environment are machine-local and are not. On Linux, `systemd-run` keeps the session environment it needs, and the cgroup helper starts the command from the stage environment; the session variables also reach the stage so that a stage which itself starts a memory-limited command, as `formalPlan self-test` in the `policy-selftest` stage does, can start `systemd-run --user`.

The toolchains and dependencies of a full comparison are prepared before it runs, for example by building the language implementation once; the tool does not install or fetch them, and it does not block the network either. Before the first stage, `run` checks, without starting any toolchain command, the toolchains its stages use: that the toolchain homes exist, are absolute paths, and give toolchain directories that can be entries of `PATH` (no `:`); that the Rust toolchain named by the language implementation's toolchain file and the Lean toolchain named by `lean-toolchain` are each one directory name (not empty, `.`, or `..`, and free of `/`, `:`, and line breaks) whose directory lies in its home; that their executables are installed there as regular, executable files of the toolchain's own `bin` (`cargo`, `rustc`, the executables of the components the toolchain file lists, those a selected stage's cargo subcommand starts, such as `cargo-clippy` and `clippy-driver` for `cargo clippy`, and `lean` and `lake`); that the dependency caches `Cargo.lock` needs are in `CARGO_HOME`; and that `lake-manifest.json` exists and lists no package (the formal tree has no external Lake package, and the check does not verify what a package directory holds, so a listed package is refused even when its directory exists); and then that the checked toolchain's `cargo metadata --offline --locked` resolves the dependencies. The check reads `rust-toolchain.toml`, or the legacy one-line `rust-toolchain` (both at once, or a component entry other than a double-quoted string, is refused); the Rust workspace closure of a full comparison still requires `rust-toolchain.toml`, so a tree with only the legacy file passes the check but not the comparison. `run` then takes the versions recorded in its results' audit provenance once from the checked `rustc` and `lean` by their absolute paths (a toolchain it did not check is not started and its version is left empty; `plan`, `finalize`, and `verify` start no toolchain for it). `prepare` checks the Rust toolchain the same way before the first export (no export starts `lake`). When `prepare` or `attest-self` starts `lake` itself (`prepare` without `--store`, and `attest-self`), the Lean toolchain is checked first and the checked toolchain's `lake` starts from the same empty environment as a stage. The stages and exports start the checked toolchains' executables by their absolute paths, with the checked `bin` directories leading `PATH`, so a command they start by name finds the checked executable before any rustup or elan proxy later on `PATH`, and a missing toolchain or component is refused instead of installed. The `cargo` commands of the catalog carry `--offline`, and every stage and export environment has `CARGO_NET_OFFLINE=true`, which also covers the `cargo` a stage starts itself (`regex-nfa`). The same check refuses Cargo configuration that no key covers: `config` or `config.toml` in `CARGO_HOME`; `.cargo/config` or `.cargo/config.toml` in a directory above the language implementation tree (the configuration inside the tree is part of the Rust workspace closure); and the same files in a directory that holds isolated copies of the tree (the store's `isolated-proc`, or the bundle directory that holds `prepare`'s staged copy) or in a directory above it. The directories above are read on the real path, symbolic links resolved. An isolated copy in the store that is itself a symbolic link (also a broken one) is refused rather than reused. `BENITOITE_LAKE_CMD` may name where the `lake` executable is, but it must be the checked Lean toolchain's own `lake` (the same file, also through another link) by its absolute path; any other is refused. A non-empty `BENITOITE_LAKE_ARGS` is refused by the entry points of a full comparison that start `lake` or a stage (`prepare` with or without `--store`, `attest-self`, `plan`, `run`, the bundle retry, and `regex-nfa`), since extra Lake arguments would change the stages outside their keys.

The toolchains `run` checks follow from the selected tasks, not from whether a toolchain file is present. The Rust toolchain is checked when a selected task is a `cargo` command, runs in a copy of the language implementation tree, or runs in that tree, and the run is then refused when that tree has no `Cargo.toml`. A task in that tree or a copy of it counts even when it does not start Cargo itself, since the check cannot see which of them start it from inside (`regex-nfa` does). The Lean toolchain is checked when a selected task has `$LAKE` as its command, in an argument, or in a required executable, or builds a Lean executable or `.olean` closure, and the run is then refused when `lean-toolchain` is missing. A toolchain's `bin` directory or executable that is a broken symbolic link, or whose attributes or real path cannot be read (no permission on a parent, a loop of links, a path through a regular file), is refused with that error, not reported as missing; so is a `BENITOITE_LAKE_CMD` whose attributes or real path cannot be read (only an absolute path with nothing there is reported as not the checked `lake`). The temporary directories of the check, of the version query, and of the self-check are removed afterwards, and a failed removal fails the command (after its own failure, if any).

Only the standard layout of the rustup and elan homes is accepted: the executables lie in `toolchains/<name>/bin` of the home. A home moved elsewhere as a whole and named by `RUSTUP_HOME` or `ELAN_HOME`, and a home directory that is itself a symbolic link, pass. A toolchain linked from a tree outside the home (`rustup toolchain link`, `elan toolchain link`), and a toolchain directory under `toolchains` that alone is a symbolic link out of the home, are refused, since their real paths lie outside the home.

In the final relevant state, every task must execute in that state: use `run --fresh`, `finalize --final --fresh`, and `verify --final --fresh`. Do not rely on store reuse, or on another machine's passed results, as evidence of execution in the final relevant state. Use a new, empty store (and a new Cargo target directory). In a store that already holds passed entries for the same keys, the final run's results are compared with those entries and replace them, so `finalize` and `verify` read the final run's artifacts and provenance; a new store also keeps the failed attempts that the manifest lists to those of the final run.

The final full comparison therefore runs:

```sh
./.lake/build/bin/formalPlan run --plan "$plan" --store "$store" --jobs 4 --fresh
# enter the session printed by run as "[run] recorded session <id> (<n> tasks)"
read -r session
test -n "$session" || exit 1
./.lake/build/bin/formalPlan finalize --plan "$plan" --store "$store" --output "$run" --session "$session" --final --fresh
./.lake/build/bin/formalPlan verify --plan "$plan" --run "$run" --store "$store" --final --fresh
```

Without `--session`, `finalize` takes the latest session of the plan in the store, which is another run when the same plan ran again after the final run. Naming the session printed by that `run` keeps its logs and the finalized record together.

`finalize --fresh` and `verify --fresh` reject a run in which a task was reused instead of executed in that run's session. After they pass, confirm in `run-manifest.json` that `bundle-solver-build`, `standard-bundle-retry-real-1`, `standard-bundle-retry-real-3`, `standard-bundle-retry-real-4`, and `named-final` have `status` `passed` and `cached` `false` (in the Markdown summary, `Source` is `exec`). The first builds the language implementation's bundle solver (`answer_standard_bundle_queries`); the next three answer the standard bundle queries with that solver, search the priority-0 queries that stopped at the comparison limit 40,960 again at 250,000, and recheck the certificates in Lean; the last compares all surface parts. A result reused from the store shows only that the solver passed with the same task key earlier, not that the solver of the final state ran.

The constraint on full-comparison identification is described in "What is proved and what is not proved". The `desugar-export` step of `prepare` runs on a temporary tree that contains only the tracked files of the language implementation. Untracked files of the language implementation are not visible from this step, but are visible from stages that use the actual language implementation tree.

Compare two finalized runs with:

```sh
./.lake/build/bin/formalPlan compare-runs --left "$previous_run" --right "$run" --output "$compare_json"
```

### Interval comparison

In interval analysis, the real CLI is also built from the same relevant state, and the evaluation relation and the VM's values, failures, and reachability are compared on closed target inputs. The four interval exports are run sequentially for identity, manifest, range, and vm. The `interval` stage (`formalSuite interval`) compares the independent expectations of the five profiles (base, flow, width, range, domain) with analyze/eval, reads each of the following 10 families from its `--rust-dir` arguments, and checks ordinary analysis. Table paths are relative to the interval output destination.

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

At the end of the full comparison, the `interval-manifest` stage checks all inputs and all reports and their counts. `manifest-comparison.json` has the correspondence between independent inputs and all definitions of the 10 families, and `manifest.json` has the hashes of all files after execution and the comparison counts. The manifest itself is excluded from the hash list. It is finalized after the final check of the six entry points succeeds, and is read back to reject additions, omissions, alterations, and count differences. The public use of `Log.formatRecord` is also checked by the direct call to `log-standard` in `batch3/g2/corpus.json` of the desugaring output destination and by the success of the six entry points and the input hashes in `batch3/g2-exchange-results.json`.

The full comparison is assigned to the breakpoints that close the connection between Rust and Lean and to the final relevant state. The success of the default build, checks with only independent inputs, and local comparisons that do not use all cases are evidence for their respective scopes. When saving or citing full-comparison results, do not depend only on temporary logs; leave the input list, hashes, counts of each entry point, exclusion reasons, and execution state in a permanent record. The concrete assignment and citation conditions follow [07-03 "Implementation conventions and static checks"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#implementation-conventions-and-static-checks).

### Comparison of the run-time regular expression automaton

The stage `regex-nfa` compares the Thompson automaton that the language implementation uses for run-time whole-text matching of `String.matches` with the Lean model `Benitoite/Release/Refinement/RegexNfa.lean`. `formalSuite regex-nfa` (`FormalSuite/Exchange/RegexNfa.lean`) does the following three in order and fails the stage if any of them fails.

1. The test `nfa_dump_for_formal_comparison` of `benitoite-core` in the language implementation's working tree, with `BENITOITE_NFA_DUMP` naming the output file.
2. `tests/RegexNfaDump.lean` (`lake env lean -M 12288 --run`), which reads the syntax trees and strings from that output and writes the same lines from the model, adding the result of derivative-based matching. The stage passes the run's checked Lean toolchain's own `lake` as `--lake $LAKE`, like the axiom-audit stages (`check-axioms --run-audit --lake $LAKE`) and the bundle retry; run by hand without `--lake`, it is `BENITOITE_LAKE_CMD`, else the `lake` of `PATH`.
3. The comparison of the two outputs (`FormalSuite.Exchange.RegexNfa.compare`).

Before comparing lines, the comparison checks that both outputs are nonempty and that the case numbers are consecutive from 0. From the generation conditions of the test it builds the kind, parse result, and list of strings planned for each case, and checks each case of the language implementation's output against that plan; for the fixed boundary inputs it also checks the case header (the pattern or the tree). Enumerated cases are checked without their headers, because the comparison does not rebuild the enumeration. It also checks that the numbers of pattern cases, directly built tree cases, parse failures, string runs, and derivative lines equal those of the plan; that each string has the lines it needs (`st` until the end of the string or an empty state list, and `final` for a parsed pattern or a directly built tree; `pfinal` for a pattern); that each parsed pattern or directly built tree has `nfa`, `inst`, `probes`, and one `cls` line per character-class instruction; that state numbers are below the number of instructions and the numbers of strings, patterns, and probes are Unicode scalar values (the range ends of directly built trees may be surrogates or out of range on purpose); and that each `final` of the model is immediately followed by exactly one `deriv` with the same value. Enumeration uses a maximum of 4 leaves and operators in total for patterns and 3 for directly built trees. Fixed boundary cases are added separately. The stage does not run the larger enumeration. The stage's timeout is 600 seconds (`stageOverrides` in `FormalPlan/limits.json`). The two outputs are written to a temporary directory under the output destination and removed after the comparison. Only `report.json` and `counts.json` are kept; `report.json` has the counts of cases, pattern and tree cases, parse successes and failures, string runs, state, instruction, class, and derivative lines, structure errors, and differences, the number of planned cases, the counts expected from the generation conditions, and the sizes. `checkReport` reads every count, the version, and each value of `sizes` and `expectedCounts` as a non-negative integer JSON number (a boolean, a string, or a number with a decimal fraction such as `4.0` is refused), and checks the counts in two groups. The counts that the generation conditions fix are compared with the numbers computed from the generation conditions of the default sizes: the sizes must be the defaults (4 and 3); the expected counts, and the counted pattern cases, directly built tree cases, parse failures, string runs, and derivative lines, must equal those of the generation; the planned cases and the compared cases must equal the number of cases of the generation; and the parse successes and failures must add up to the pattern cases, and the pattern and tree cases to all cases. The state, instruction, and class line counts depend on the automata and are not computed from the generation; the stage checks only that they are recorded and satisfy relations that every compared output satisfies: at least as many state lines as derivative lines (each string run of a parsed case has at least `st 0`), at least as many instruction lines as parsed patterns and directly built trees (every automaton has at least one instruction), and at least one class line and no more class lines than instruction lines (one `cls` line per character-class instruction, and the fixed boundary inputs include character classes). No file of expected results is kept. The stage's key carries the digest of the language implementation's Rust workspace and the import closure of `tests/RegexNfaDump.lean`, so the stage is not reused when the Rust sources or the model change. A dump that contains a carriage return (CRLF line endings) is refused. The output destination must be new or empty; an existing report is never overwritten. In `counts.json`, `mismatched` is the number of differences and structure errors, plus one only when the stage's check of the report fails without either. `formalSuite regex-nfa --self-test` (also run by `formalSuite test-all`) needs no built language implementation and checks the following. On small handwritten outputs, the comparison fails for a duplicated case, a missing line of each kind (`st`, `final`, the last `text`, `nfa`, `cls`, `pfinal`), an empty side, a line before the first case, a different order of instruction targets or of a state list, missing, duplicated, misplaced, and differing `deriv` lines, and numbers out of range. With the plan, it also fails when both sides lose, duplicate, or replace the same string run (the last without changing the number of runs), when both sides replace a fixed header, a parse result, or a case kind, and when the case count differs from the plan. The generation of the default sizes is fixed by independent numbers: 3,984 enumerated pattern trees and 1,359 directly built trees, 5,415 cases, 297,734 string runs and 297,569 derivative lines, the positions and some contents of the fixed headers, and 60,042 cases at the larger sizes (5 and 4). The stage is run with stand-in `cargo` and `lake` scripts: a failing `cargo`, a `cargo` that writes a whole dump and then exits non-zero (3, and 101 as Cargo does for a failed test), a `cargo` that writes no dump, a failing `lean`, a `lean` that writes its dump and then fails, a `lean` that writes no dump, and differing outputs must fail; a destination that already holds a report is refused, and a dump with CRLF line endings is refused while it is read without leaving the dump directory behind. The stage's check of the report is given a valid report (also read back from its text) and broken ones: missing fields, counts that differ from the generation, line counts that break the relations above (all zero, no class line, more class lines than instruction lines, fewer state lines than derivative lines, fewer instruction lines than parsed cases), and values of another type (a boolean, a string, or a number with a fraction such as `1.0` or `4.0`, in a count, the version, `sizes`, or `expectedCounts`).

### Running on multiple machines

Remote dispatch is not implemented in the current tools: `formalPlan dispatch` and `formalPlan pack` refuse to run. Run the plan locally on each machine with `formalPlan run`, import the resulting store entries on the coordinating machine, run the plan there once more, and finalize there:

```sh
./.lake/build/bin/formalPlan import --source <worker-store> --store "$store"
./.lake/build/bin/formalPlan run --plan "$plan" --store "$store" --jobs 4
./.lake/build/bin/formalPlan finalize --plan "$plan" --store "$store" --output "$run" --final
```

`import` verifies each passed task's key and artifact hashes before copying it, and skips build stages; it runs under the destination store's `run-worker.lock`. The coordinating machine's `run` then executes the build stages fresh in its own session — `finalize --final` requires every non-reusable (build) task to have run fresh in the finalizing session — while reusing the imported passed tasks whose keys match. A `--fresh` run or finalization rejects tasks that were imported or reused instead of executed in that run, so imported results cannot serve as evidence for the final relevant state; for that state, run with `--fresh` on the coordinating machine (see "Reusing previous results"). The responder and the Lean comparison executables are launched with memory limits ([07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results)). On Linux machines, `systemd-run --user --scope` must be available (it must reach the user's systemd and its DBus even over ssh); if it is not available, the measurement is reported as incomplete and the task fails.

The comparison CLI is built in `formal-cli/` under the Cargo output destination given with `--cargo-target` (else `CARGO_TARGET_DIR`, else `$store/cargo-target`); a destination inside the language implementation's working tree is refused. `proof-rust-*` and `formal-check-test` use `formal-exchange/`. Range and interval comparisons use the CLI in `formal-cli/` and check it against the SHA-256 of the build record.

For a stage that reads all surface parts, such as `named-final`, the run stages its upstream artifacts from the store into the task sandbox, so run it on a machine whose store holds those upstream results. The checks for composition and the fact that OS and CPU are not compared follow [07-03 "Recording and citing results"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results).

### Reusing previous results

Reuse is by task key: rerunning `formalPlan run` with the same store passes tasks whose keys still match without executing them, and executes the rest. `--fresh` forces every task to execute in that run; an execution whose key already has a passed entry must reproduce its verdict and counts, and then replaces that entry (see "Plan and execution"). In the final relevant state, every task must execute in that state: use `run --fresh`, `finalize --final --fresh`, and `verify --final --fresh`, and do not rely on reuse (or on results imported from another machine) as evidence of execution in that state. For non-final runs, record which tasks were store hits in the run manifest.

A task key contains the stage's declared inputs, its launch configuration (the normalized per-stage settings in `TaskKey.config`, with proof-search arguments already expanded), and the semantic closures of the code that decides the stage's result: the result-evaluation module (`FormalPlan.ResultEval`: counts reading, the pass verdict including the conditions under which output verifications run, template expansion, and, through `FormalPlan.StageEnv`, the stage environment) for every run stage; the Cargo-test and Lean-build output verifiers only for stages that run those verifications; the Rust runtime-read audit only for stages that declare it (implemented in `FormalPlan.RustCheckAudit`, independent of the Lean import-closure computation); and, for each declared Lean or Rust executable, the closure of the module that implements the invoked command (for `formalSuite`, its subcommand's module, so the `formalSuite` stages do not share one closure). A stage that runs a `formalPlan` subcommand therefore carries only that subcommand's module (for example `FormalPlan.Checks.Axioms` for `check-axioms`), not the whole `formalPlan` closure. The one exception is `policy-selftest`, which exercises the whole tool and carries the full `FormalPlan.Main` closure. The stage catalog (`FormalPlan/Catalog.lean`) as a whole, the runner and plan-building wiring, the store, and the process monitor (`FormalCore/Sys/ProcessMonitor.lean`: RSS sampling, memory-limit enforcement, the `memoryMeasured`/`oomKilled` verdict, and the Linux cgroup path) are not in any key (except through `policy-selftest`): editing them, or editing another stage's catalog entry, does not invalidate a stage's passed result, because each stage's own settings already travel in its config. The execution half the monitor builds on (`FormalCore/Sys/ProcessExec.lean` and `process_exec.c`: spawning, pipe capture, exit-code decoding, and deadline enforcement) is in the key of every stage whose tools reach it, because comparisons decide their verdicts from what it captures. The bundle is bound the same way: `bundle-manifest.json` records one freshness key per export stage (its launch configuration, its tools' semantic closures, and the semantic closure of the export execution and judging code, `FormalPlan.ExportRun` — subprocess capture and exit-code reading, the export environment of `FormalPlan.StageEnv`, the Cargo-test output verdict, and result collection — with the monitor filtered out) alongside the processor source digest, and `plan` checks only the recorded keys, so monitoring, store, catalog, or other-stage edits do not force a `prepare` rebuild, while an edit to the code that runs or judges an export does. Machine-local freshness is a separate concern with a separate root: before execution, the full closure of each required executable is checked against the machine-local build receipt (`attest-self` and `requiredTools`), so a stale binary is rejected even though the monitor's code is not part of any key. Defects in that unkeyed infrastructure are caught by `formalPlan self-test` and by the final `--fresh` execution; if a defect is found after results were passed, discard the affected entries with `cas-invalidate` (below) instead of trusting them.

A stage that reads only part of a shared file carries only that part, and reads only that part (`FormalPlan/InputSlice.lean`). The task key carries the part's size and SHA-256 under `<path>#slice`, and the task sandbox holds exactly that part under `<path>`, rendered by the same function, so the stage cannot read the rest of the file. The parts are:

| Stage | File | Part |
|---|---|---|
| each `surface-all` shard | `scripts/check/fixtures/formal-surface-expectations.json` | the rows whose `(group, input)` belongs to the shard, in file order (an empty array when there is none) |
| each `surface-all` shard | `desugar/named-programs-{corpus,builtins,stdlib}.json` | the rows of the shard's inputs, in file order, and every header field; the corpus's whole-corpus `annotations` totals are written as `{}`, since each input is checked with its own totals |
| `budget-whole-inner` | the expectations table | the rows of `(golden, budget-whole-inner)` |
| `program-desugar`, `program-builtins`, `program-coverage`, and the local `desugar`, `builtins`, `coverage-program` | the expectations table | the key, comparison, and reason of each `outOfScope` program row |
| `program-desugar` | `exchange/desugar_export/exchange-manifest.json` | the fields `programs` and `p1OutsideByGroup` |
| `p1-scope` | the exchange manifest | the fields `named`, `programs`, and `p1OutsideByGroup` |
| each `named-input-<stem>` | the exchange manifest | the `named` element of its stem (two elements with one stem are refused) |

`surface-all` is sharded by input name, not by position: input `(group, name)` belongs to shard `b` of a fixed count (`surfaceShardCount`, 33) when the first eight hex digits of the SHA-256 of the group, a NUL, and the name, taken modulo the count, equal `b`. Adding, removing, or changing one input or one expectation row changes only the key of that input's shard; a shard that holds no corpus input is not planned. Each shard compares every expectation row of its inputs, whatever the row's kind, so a row of a compared input is never skipped for want of an observed row with its key. The checks that need a whole file run in a stage whose key carries the whole file:

| Check | Stage that always runs it |
|---|---|
| Row shape and duplicates of the whole expectations table | `named-final` |
| No orphan expectation row: every row names a corpus input, except the program row of `(golden, budget-whole-inner)` (`FormalCore/Surface/ExpectationScope.lean`) | `named-final` |
| The three bundle files: version, standard table identity, no duplicate input, the same inputs in the same order, the counts | `named-final` |
| Every corpus input is in exactly one `surface-all` shard; the shards' results are combined in corpus order | `named-final` |

`named-final` is a mandatory stage of the full profile, so `finalize --final` refuses a run without it. Before a stage starts, `run` stages its isolated inputs and its upstream artifacts and then hashes the inputs against the key: every staged input must be counted in the key under the name its staging implies (`<path>#slice` for a part, `<path>` for a whole file), no upstream artifact may take the path of an input, and the sandbox may hold no other file. An upstream result is accepted under the same conditions as a reused one (passed, its digest is that of its own stored key, no P1 violation, its artifacts match their hashes). A key that carries only a handler's closure of `formalPlan` or `formalSuite` also carries the bytes of the executable's routing files (`FormalPlan/Main.lean` and `FormalPlan/Dispatch.lean`, or `FormalSuite/Main.lean`), as the tool `lean-entry:$PLAN` or `lean-entry:$SUITE`, so a change of which handler a subcommand reaches changes the key.

A stage run in the formal tree (`cwdRole` `formal`) reads its declared inputs at their live paths, not in the sandbox: after it exits, `run` hashes those live sources (the part a slice names, or the whole file) against the key again, and refuses one that changed or became a symlink. `policy-selftest`, which copies the formal tree and reads its limits, routing files, catalogs, manifests, and fixtures from the live tree, carries the whole formal tree in its key as the tool `formal-tree`: every regular file under the top-level entries of the Lean libraries, the comparison programs, `exchange`, `scripts`, and `tests`, by path, size, and SHA-256, leaving out `.lake`, `.git`, and hidden files and refusing a symlink. The tree is checked again before and after the run. Its key also carries the Rust workspace closure of the language implementation, whose sources its runtime-read audit and workspace closures read.

`TaskKey.schemaVersion` (currently 4) is raised explicitly whenever the meaning of a key changes incompatibly — what its inputs, tools, or config contain — so that entries stored under the old meaning can never be read back as new results. Raise it in the same change that alters the key's composition; raising it invalidates every stored entry by construction, which is the intended one-time cost of a semantic change. Version 3 (from 2) reflects the execution/monitor split, per-subcommand `formalSuite` roots, and the expanded-argument launch configuration. Version 4 (from 3) reflects the parts of files carried in place of whole files, the `surface-all` shards by input name, and the executables' routing files.

```sh
# Discard passed store entries by stage or digest so the next run re-executes them (--all discards every entry; a bare call refuses to discard anything):
./.lake/build/bin/formalPlan cas-invalidate --store "$store" --stage <stage-name>...
./.lake/build/bin/formalPlan cas-invalidate --store "$store" --digest <task-digest>...
./.lake/build/bin/formalPlan cas-invalidate --store "$store" --all
./.lake/build/bin/formalPlan cas-invalidate --store "$store" --stage <stage-name>... --plan <plan.json>
```

Invalidation runs under the store's run lock (`run-worker.lock`) and validates the selection before removing anything: stage names must be known catalog stages and digests must be well-formed — otherwise (or on an unknown stage name) nothing is removed. Selection by `--stage` parses every candidate entry to find the stage's entries and their dependents, so an unparseable entry blocks it. Selection by `--digest` parses candidates only to compute the dependents closure: an unparseable entry is left out of that closure (it cannot be reused as a pass) without blocking the selection, and can itself be discarded by digest; `--all` never parses results. Discarding an entry by stage or by digest also discards the passed entries that depend on it (entries whose keys reference a discarded digest, transitively); pass `--plan <plan.json>` to widen that closure over the plan's `dependsOn` graph.

Each stage runs in its own process group (via `FormalCore/Sys/process_exec.c`: `posix_spawn` with `POSIX_SPAWN_SETPGROUP` on macOS; on Linux, where the Lean toolchain's bundled glibc 2.26 predates `posix_spawn_file_actions_addchdir_np`, a `fork`/`execve` path with the same semantics — new group, signal mask cleared and every signal disposition restored to the default, the child's `PATH` searched in the parent before the fork, and every inherited fd above the standard three closed in the child before exec; on the cgroup path, where the child is started stopped and cannot report a failed exec, a command named by a path must also be an existing executable regular file, checked before the fork). The exit is first observed with `waitid` (`WEXITED | WNOWAIT`) so the watcher can stop and sweep the group while the pid is still reserved, before `wait4` reaps the child; no group kill is sent after the reap. While it runs, the whole process tree's RSS is sampled (`FormalCore/Sys/ProcessMonitor.lean`) and the group is killed on timeout or limit excess; `peakRssBytes` is the larger of the sampled process-tree peak and the kernel's `ru_maxrss` record for the child itself (bytes on macOS, KiB converted on Linux; on the Linux cgroup path the command alone runs under `MemoryMax` in a child cgroup under a `systemd-run --user --scope` (given `--expand-environment=no` from systemd 254 on, where the option exists; depending on the version, `systemd-run --scope` would otherwise expand `$` in the command line itself (257 does not by default, 262 does), so the option keeps the command and its arguments unchanged; the version is read once per process from `systemd-run --version`, and a version that cannot be read refuses the run), and the helper outside that cgroup reads `memory.peak` and `memory.events` after the run, so a kernel OOM kill of the command leaves the record intact: the run is then measured and judged OOM from the kernel's `oom_kill` count (or a peak over the limit), while a run whose record cannot be read is unmeasured and is never judged OOM from its exit code alone). `ru_maxrss` is one process's own maximum, not the tree's simultaneous sum, so a spike in a descendant between samples is caught only when a sample sees it; a memory-limited stage whose recorded peak exceeds its limit is judged OOM after exit as well. Stages without a memory limit are measured the same way. `memoryMeasured` means the kernel returned a peak, no measurement error occurred, and the watcher demonstrably worked (it saw the root pid in a live sample, or no sample completed before the child was reaped); `run` and `finalize --final`/`verify --final` require the process group, that measurement, and — for memory-limited stages — a recorded peak.

`compare-runs` compares two finalized runs by task digest, status, counts, and totals. It does not compare per-row proof-exchange state (see the next section).

### Comparing proofs with the previous full comparison

A per-row comparison of proof exchanges between two full-comparison runs (which proved queries were lost, how proof usage moved between entries, and whether comparison stops are on the accepted candidate) is not provided by the current tools: the script that performed it read the previous merged-run format, which `finalize` no longer produces, and no equivalent command exists yet. Until one exists, this comparison must not be cited as performed. `compare-runs` above is the available between-runs comparison.

## Status

The six ordinary entry points read corpus 29; builtins and stdlib read table 10; coverage reads version 8; and coverage-program reads version 9. Corpus 29 is the version of the desugaring input format, and table 10 is the version of the builtins and stdlib table format. Corpus, builtins, and stdlib have the same `standardTable` identifiers as the embedded standard catalog. The independent-input tests pass handwritten independent inputs to each entry point and to `intervalDiff` of interval analysis. The default build, the independent-input tests, and the axiom confirmation are evidence for the Lean stage and are distinguished from the evidence of the full comparison with Rust by whether they were produced by a finalized full-comparison run (`formalPlan finalize --final`).

The rules for the fields of corpus 29 and table 10 follow [07-04 "Exchange format versions"](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#exchange-format-versions) and [named independent inputs](tests/named-exchange/README.md#corpus-29-と-table-10-の欄) (in Japanese). The details of the rejection of older versions, `rangeParams`, `nranges`, and `lambdaEffects` are there.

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
| `DesugarDiff/` / `BuiltinCheck/` / `CoverageDiff/` / `CoverageProgramDiff/` / `SurfaceCheck/` / `IntervalDiff/` | The 7 executables (`lean_exe` of `lakefile.lean`). The six entry points and `intervalDiff` | |
| `FormalCore/` / `FormalPlan/` / `FormalSuite/` | The full-comparison tools (`formalPlan` and `formalSuite`) and their shared core (strict JSON, hashing, process management, and the content-addressed store) | 07-03 "Differential testing" |
| `scripts/check/fixtures/` | Approved surface expectations and their evidence fixtures | 07-03 "Recording and citing results" |

Definition names correspond to the names of the rules of 01-12 (rule `E-Return` is constructor `Step.E_Return`, rule `C-Sub` is `HasTypeCQ.C_Sub`, and rule `K-Let` is `ContTy.K_Let`).

## Review

In review, confirm that the definitions agree with the reason for the change and the intent of the rules of 01-12, that the copy of the English version of 01-12 agrees with the definitions, that the statements of the theorems agree with the properties of 01-12, and that the assumptions are limited to those listed in 07-04. The body of a proof is not reviewed if it passes `formalPlan check-build` (07-04 "Review and handling of discovered errors").

## License

Licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT License](LICENSE-MIT), at your option (`MIT OR Apache-2.0`).

Copyright (c) 2026 tecogonaz and Benitoite contributors
