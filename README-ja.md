# BenitoiteFormal

> この文書は、[英語版](README.md)（`README.md`）の日本語の訳である。訳の元: 英語版 `README.md`（blob `e9cfbd3d280c8e4fd34c4ca5a40947423d15dfd5`）。英語版を正とし、食い違うときは英語版に従う。

処理系のリポジトリ [Benitoite](https://github.com/tecogonaz0439/Benitoite) の形式検証の段階 2（主定理を扱う段階）の Lean 4 のプロジェクトと、処理系との全比較の道具を置くリポジトリである。Benitoite と並べて開発し、同じ版の番号のタグを付ける。配布物は作らない。このリポジトリの構成は下の「構成」に、エージェント向けの作業の決まりは [AGENTS.md](AGENTS.md) にある。

設計書 [Core calculus and desugaring](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/01-spec/01-12-core-calculus.md) の規則を Lean で定義し、篩付きの核 `Benitoite.Release.Refinement` と篩付きの表層 `Benitoite.Release.Refinement.Surface` について、性質 1〜3・対象健全性・網羅性の判定・検査器と受理の健全性を証明する。規範とする判断と主定理はこの2つの名前空間に置く。旧 `Benitoite.Release` と旧 `Benitoite.Surface` のモジュールは、篩付きの核への埋め込みの定義域、共有の定義とその依存、区間の入力の構文に限る（[07-04「Correspondence with 01-12」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#01-12-との対応)）。対象、進め方、仮定、01-12 との対応は 07-04 で定める。設計書は処理系のリポジトリの英語版を正とする。形式化した規則はここの Lean の定義を正とし、01-12 の規則はその写しである。形式化した規則を変えるときは、Lean の定義と 01-12 の写しを同じ変更で直し、`lake build` が `sorry` なしで通ることを確かめる。処理系の判定と型検査の出力をこれらと比べる（段階 E）。

2つのリポジトリは、同じ親のディレクトリの下に並べて置く。このリポジトリを clone した後、このリポジトリの根で次を走らせ、処理系を同じ版のタグで用意する。

```sh
git clone https://github.com/tecogonaz0439/Benitoite.git ../Benitoite
git -C ../Benitoite checkout v0.0.15
```

処理系の作業ツリーは環境変数 `BENITOITE_REPO` で指定する。省略したときは隣の `../Benitoite` を使う。版のタグは処理系にそろえる（このリポジトリの `v0.0.15` に対して、処理系も `v0.0.15`）。

## 何を証明し、何を証明しないか

- 定理は Lean の定義についての命題であり、Rust の処理系そのものを証明するものではない。
- 処理系との対応は、有限の入力での全比較で確かめる（[07-03「Differential testing」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#差分テスト)）。
- 主定理は、[07-04「Assumptions of the formalization」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#形式化で仮定するもの)と[07-04「Trust conditions of the formalization with refinements」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#篩を含む形式化の信頼条件)に挙げた仮定と信頼条件の下で成り立つ。区間解析には A1（区間解析の評価関係の保証の水準）の信頼の範囲がある（[07-04「Evaluation relation for the interval analysis target fragment」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#区間解析の対象構文の評価関係)）。
- 今の全比較の識別は、このリポジトリの作業ツリーの状態だけを照合し、処理系の状態を照合しない。そのため、2つのリポジトリにまたがる全比較の結果は、識別を作り直すまで受け入れに使えない（[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#結果の保存と引用)）。
- 正規表現の述語については、解析（誤りの位置と理由の `Regex.inspect` を含む）と全体の一致は Lean の定義であり、型の述語の中の変数のパターンが正しいことの検査は処理系だけが行う。この検査は受理するプログラムを減らすだけで、Lean は解析できないパターンを `false` と評価するので、受理の健全性は保たれる。
- Lean で定義した Thompson NFA の模型（`Benitoite/Release/Refinement/RegexNfa.lean`）は、全ての正規表現の構文木と全ての文字列について、導関数による一致と同じ結果を返し（`Nfa.matches_compile`）、この結果は正規表現の宣言的な意味と同値である（`Nfa.matchesList_compile_iff`）。Rust の実装とこの模型の対応は、証明の対象ではない。処理系の試験 `nfa_dump_for_formal_comparison` が書き出す行と、`tests/RegexNfaDump.lean` が模型から書き出す行を比べて、有限の入力で確かめる（[07-04「Scope of the formalization with refinements」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#篩を含む形式化の範囲)）。
- [07-04「Non-goals」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#非目標)に挙げた事項は証明の対象外である。

## 必要なもの

局所の検査のうち、処理系の作業ツリーを要しないもの（`lean` の単位、既定の `lake build`、公理の監査）には次が要る。

- Lean 4.34.1（`lean-toolchain` で固定する）。ツールチェーンは elan が導入する。
- `sha256sum`（GNU coreutils の形の出力）。既定の `lake build` が標準カタログの指紋を照合するのに使う（[Benitoite/Exchange/StandardSource.lean](Benitoite/Exchange/StandardSource.lean)）。
- `git`、Bash 3.2 以上、Python 3.9 以上。Python は `Path.is_relative_to` を使うため 3.9 以上を要する。
- Lean のプロセスごとに 12 GiB のメモリの上限を付ける（`lakefile.toml` の `moreLeanArgs`）。ファイルを一つ検査する `lake env lean` にも同じ上限を付ける。Lean のビルドは並行させない。メモリが 12 GiB 以上空いている機械で走らせる。

`python`・`headings`・`shared` の単位には処理系の作業ツリー（同じ版のタグ）が要る。`BENITOITE_REPO` で指定する。

全比較にだけ要るものは次のとおりである。

- Rust のツールチェーン（`cargo`、`rustc`）と feature `formal-exchange`。
- Linux では `systemd-run --user --scope`（ssh の先でも利用者の systemd とその DBus に届くこと）。macOS では `ps` による見張りを全比較が自分で行う（別の道具は要らない）。
- `awk`。証明の公理の一覧の照合に使う。
- 複数機に分けた場合で約 1 時間（[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#結果の保存と引用)）。

## 検査

```sh
scripts/check.sh --only lean
```

`lake build` は、証明を省いた箇所（`sorry`）を警告として示す。`scripts/check.sh` の `lean` は、この既定ビルドと `sorry` の拒否を行い、続けて処理系の作業ツリーを要しない証明書の走査の試験を二つ走らせる。既定ビルドが作る `surfaceCheck` の実行ファイルを起動する `tests/test_certificate_scan.py` と、手書きの照会と応答の文書を確かめる `tests/CertificateScan.lean` である。これらは、ほかには全比較だけが読む固定の期待を通して、証明の照会と応答の形式の変更を捕まえる。Rust との接続を含む全比較は、下の「全比較」で行う。

`scripts/check.sh` は次の単位を持つ。`--only lean,python,headings,shared` の形で選べる。省略するとすべて走らせる。

| 単位 | 中身 | 処理系の作業ツリー |
|---|---|---|
| `lean` | 既定の `lake build`、`sorry` の拒否、`tests/test_certificate_scan.py`、`tests/CertificateScan.lean` | 要らない |
| `python` | 全比較の道具の自己検査（`test_formal_policy.py`）、Python の構文検査、表層の期待値の証拠の指紋の照合 | 要る |
| `headings` | このリポジトリの Lean・Python・文書から処理系の設計書の見出しへの参照の照合（処理系の英語版の設計書を読む） | 要る |
| `shared` | 共有の写しのバイトの一致 | 要る |

`python`・`headings`・`shared` は処理系の作業ツリーを要する。Lean を変えない作業（文書・Python・シェルだけ）では `--only python,headings,shared` を走らせる。`lean` の単位は、Lean を変えた作業で、メモリに余裕のある機械で走らせる。全比較の出力先と保存物は、下の「全比較」の「実行と出力」に書く。

`surfaceCheck --write-queries` の照会（Lean が証明の候補を問い合わせる単位）の索引にも、`PATH` 上の `sha256sum` を使う。照会の索引と比較報告に入力3文書および照会文書の実バイトの SHA-256 を記録する。

### 公理

公理の確かめは、`Benitoite.` の全定数を対象にする監査を主とする。次のコマンドは `Benitoite.` の全定数から依存を辿り、Lean の標準の公理（`propext`・`Quot.sound`・`Classical.choice`）のほかに公理が現れたら失敗する。

```sh
BENITOITE_TYPE_AUDIT_AXIOMS_ONLY=1 lake env lean -M 12288 tests/refinement_type_audit.lean
```

あわせて、主定理と主な補題を名指しで `#print axioms` に渡す。一覧は、篩付きの核と表層の主定理（[07-04「Properties proved」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#証明する性質)）と、それを支える主な補題（性質 1 の相互帰納、検査器と受理と網羅性の健全性、Scope の局所解析と受理した本体の評価の接続、構築器の葉とセルの保持、補間の部分の判定の同値、交換の入力の準備）と、表層の対象健全性の前提を満たす main の例（`TargetReachExamples.main_reach`）と、正常な返却値の定理の前提を満たす例（`ReturnMeaningExamples.return_refinement`・`ReturnMeaningExamples.guarantees_return_meaning`）と、到達しない選択肢の実行時の系、明示拡大の行き先の一意性、範囲付きの上限の具体例と節の添字の許容を外した規則の反例である。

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

主定理の一覧とは別に、独立した小証明と共有の定義の補題を確かめる。これらは主定理の前提と結論に入らない。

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

### 独立入力の試験

先に既定の `lake build` を走らせる。試験は `.lake/build/bin/` の実行ファイルを呼ぶ。リポジトリの根で次を実行する。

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

一覧は、独立入力の交換を確かめる試験である。証明書の走査、証明の再検査、処理系の実ソースや全比較の出力を読む試験（`test_certificate_scan.py`・`test_proof_recheck.py`・`test_range_sources.py`・`test_range_rejections.py` など）はここに含めず、全比較の段で走らせる。`test_certificate_scan.py` は `scripts/check.sh` の `lean` の単位からも走り、`test_named_final.py` は `scripts/check.sh` の `python` の単位から走る。一覧の `test_width_exchange.py` は、引数を省くと処理系の作業ツリーの `target/` の下に入力と出力を書く。`batch2`〜`batch5` は独立入力のディレクトリの名前、`b3`・`g2`・`g3` は処理系の書き出しの群の名前である。

## 全比較

全比較は、Lean の6つの入口と `intervalDiff` を処理系の書き出しに対して走らせ、脱糖・組み込み表・網羅性・表層検査・区間解析・実 VM の結果を比べる（[07-03「Differential testing」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#差分テスト)）。6つの入口は `desugarDiff`・`builtinCheck`・`coverageDiff`・`coverageProgramDiff`・`surfaceCheck`・`surfaceCheckAll` である。既定の `lake build`、6つの入口と `intervalDiff` のビルド、処理系の書き出し、各独立交換と実ソースの比較を順に行う。所要時間は入力とビルドの状態に依存するため、その実行の記録へ残す。出力は処理系の作業ツリーの `target/` の下に置き、このリポジトリの中には置かない。

### 用語と変数

| 語 | 内容 |
|---|---|
| 部分 | 計画の `units` の一つ（`part`）。段の入力の範囲と期待を持つ。 |
| 段 | 部分の `stage`。ビルド・書き出し・比較の単位。 |
| 束 | 部分が読む資料をまとめたディレクトリ（`bundle`）。`prepare` と `pack-worker` が作る。 |
| 置き場 | `collect` が各機の結果を重ねる出力先。 |
| 錠 | `run-worker` が出力先に作る `run-worker.lock`。 |
| 応答器 | 証明の問い合わせに答える `answer_proof_queries`。 |
| 照会 | Lean が証明の候補を問い合わせる単位。 |
| 関係状態 | 検査の結果に関わる入力・コード・道具の状態。最終の関係状態は、変更の完了と公開の候補の状態（[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#結果の保存と引用)）。 |
| P1 | Rust が受理した入力を Lean の入口も受理するという受理の条件。 |
| A1 | 区間解析の評価関係の保証の水準（[07-04「Evaluation relation for the interval analysis target fragment」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#区間解析の対象構文の評価関係)）。 |
| 段階 2・段階 E | 07-04 の形式化の段階。段階 2 は主定理、段階 E は処理系の出力との接続を扱う。 |
| 独立交換・独立入力 | 独立交換は、独立に用意した交換の形式と入力の組である。独立入力はその入力文書を指す。 |

次の変数は、この節のコマンドで使う。

| 変数 | 内容 |
|---|---|
| `$draft` | 全比較の計画の JSON のパス。 |
| `$prep` | `prepare` の出力先。 |
| `$pack` | `pack-worker` の出力先。 |
| `$host` | 部分を走らせる機械の名前（`machines/<名前>/` に使う）。 |
| `$repo` | 部分を走らせる機械の、このリポジトリの作業ツリーの根（絶対パス）。処理系の作業ツリーはその隣の `../Benitoite` か `BENITOITE_REPO`。 |
| `$results` | `run-worker` の出力先（機械ごと）。 |
| `$results_a`・`$results_b` | 2台の機械の `run-worker` の出力先。 |
| `$cargo_target` | 処理系の Cargo の出力先。 |
| `$store` | `collect` の置き場。 |
| `$failed` | 失敗した部分のディレクトリを移す先。 |
| `$merged` | `merge` の出力先。 |
| `$reuse` | `reuse-plan` の出力先。 |
| `$previous_prep`・`$previous_results`・`$previous_diff` | 前回の `prepare` の出力先・結果の置き場・前回の計画を作ったときの未コミット差分の全体（`git diff --binary HEAD` の出力）。 |
| `$previous_merged` | 前回の `merge` の出力先。 |
| `$merged_full` | 再利用を使わずに別に合成した結果。 |
| `$compare_json`・`$proof_compare_json` | `compare-results`・`formal_proof_compare.py` の報告の出力先。 |
| `$parts` | `run-worker` に渡す部分の ID の列。 |

### 計画

全比較には計画の JSON が要る。このリポジトリには計画を含めない。計画の JSON そのものを作る生成器はない。計画は、下の欄を持つ JSON として用意する。形式は[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#結果の保存と引用)に従い、`scripts/check/formal_plan.py` の計画の検証が次の欄を確かめる。

| 欄 | 内容 |
|---|---|
| `version` | 1 または 2。版 1 は単機の計画で、`distributed` を持たない。版 2 は複数機の計画で、`distributed: true` を必ず持つ。 |
| `profile` | `full` または `local`。引数なしの実行は `full` だけ。 |
| `base`・`head` | 40 桁の Git の ID。`head` はこのリポジトリの作業ツリーの `HEAD` と一致する。 |
| `source` | `changedPaths`・`diffSha256`・`untracked`。`diffSha256` は `git diff --binary HEAD` の SHA-256。 |
| `tools` | `name`・`version`・`sha256` を持つ道具。`lean-toolchain` と `lean` の名前の道具を必ず含み、複数機では `rustc` も含む。 |
| `config` | `cargoFeatures`・`leanArgs`・`exchangeVersions`・`seed`・`proofSteps`・`timeoutSeconds`・`proofExchange`・`memoryLimits`。`full` では `exportTestOptLevel`・`productionProofMultiplier` も持つ。 |
| `artifacts` | 束に入れる資料の `path`・`bytes`・`sha256`。 |
| `units` | 部分。`id`・`stage`・`first`・`last`・`keys`・`rowKeys`・`expected`・`dependsOn` を持つ。 |

`units` の `stage`・`keys`・`rowKeys` は、`scripts/check/formal_plan.py` が定義する検査段と入力の形に合わせる。

計画は、`artifacts` を空の配列にして `prepare` を走らせると、処理系の書き出しから束を作って `artifacts` を埋める（`full` の計画に限る）。`full` の計画では、計画のファイルと同じディレクトリにレビュー済みの `expected-diff.json` を置く（欄は `scripts/check/formal_plan.py` の `_preparation_diff` が検査する）。`head` と `source` は、計画を作るときのこのリポジトリの作業ツリーから取り、`head` はそのときの `HEAD`、`source.changedPaths` は `git diff --name-only HEAD` の一覧、`source.diffSha256` は `git diff --binary HEAD` の SHA-256 に一致させる。

引数なしの `scripts/check-formal.sh` は `BENITOITE_FORMAL_PLAN` の計画を読む（既定は `scripts/check/formal-execution-plan.json`）。計画が無ければ `full execution plan is missing` で終わる。計画を指定して走らせるには、次のように環境変数を渡す。

```sh
BENITOITE_FORMAL_PLAN=/path/to/execution-plan.json scripts/check-formal.sh
```

引数なしで走るのは、単機の版 1 の `full` の計画だけである。この起動は、計画の全部分を順に走らせ、合成して `verify` し、3つの出力先に manifest を写す。`local` の計画と、複数機の計画（版 2、`distributed: true`）は、`prepare` 以下の手順を使う。

### 実行と出力

`prepare` は計画を検証し、`execution-plan.json` と束を出力する。処理系の書き出しを作り直す場合も `prepare` から始める。計画を用意したら、次のように `prepare` を走らせる。

```sh
bash scripts/check-formal.sh prepare --plan "$draft" --output "$prep"
```

比較の出力先は3つに分ける。`run-ID` は既定ではシェルのプロセス番号を使い、各環境変数で変更できる。

| 出力 | 既定の出力先 | 環境変数 |
|---|---|---|
| 脱糖・組み込み表・プログラム網羅性・表層検査と機能別の交換 | `target/desugar-diff/run-ID/` | `BENITOITE_DESUGAR_DIFF_DIR` |
| 通常網羅性と view の独立入力 | `target/coverage-diff/run-ID/` | `BENITOITE_COVERAGE_DIFF_DIR` |
| 区間の書き出し・独立比較・Rust/Lean 解析・評価関係/VM・全体の manifest | `target/interval-diff/run-ID/` | `BENITOITE_INTERVAL_DIFF_DIR` |

3つの出力先は、毎回処理系の作業ツリーの中の新しい場所、または空のディレクトリを指定する。区間の出力先は `target/interval-diff/` の下に置く。実パスで同じ場所・親子になる場所、`..` を含むパス、古い出力の再利用は拒否する。シンボリックリンクを解決した後もこの条件を要求する。

`check-formal.sh` に渡す相対の入力パス（`--plan`、`--input`、`--source`、`--previous-results` など）の基点は BenitoiteFormal の根である。比較の出力先を指定する相対の `--output`（`verify` の再読先を含む）と上の表の環境変数の基点は処理系の作業ツリーの根であり、処理系の木の外は指定できない。`prepare` の出力を次のコマンドの入力にする場合は、`--plan` と `--input` に絶対パスを渡すと基点を取り違えない。比較報告だけを書く `compare-results --output` は、入力と同じく BenitoiteFormal の根が基点である（処理系の木の外にも書ける）。

全比較の識別の制約は「何を証明し、何を証明しないか」に書いた。再利用（`reuse-plan`）の指紋も形式化の木だけから作り、処理系の変更は検出しない。`prepare` の `desugar-export` は処理系の追跡ファイルだけを写した一時の木で走る。処理系の未追跡ファイルはこの段からは見えないが、実際の処理系の木を使う段からは見える。

### 区間の比較

区間解析では、同じ関係状態から実 CLI もビルドし、閉じた対象入力の評価関係と VM の値・失敗・到達を比較する。区間の4つの書き出しは identity・manifest・range・vm ごとに逐次実行する。`tests/test_interval_exchange.py` は5つの profile（base・flow・width・range・domain）の独立期待値を analyze/eval で比較し、次の10系統をそれぞれ `--rust-dir` から読み、通常解析を照合する。表のパスは区間の出力先からの相対パスである。

| 実ソースの集合 | ディレクトリ |
|---|---|
| 既存の全件と独立プログラム | `programs/`。元の2 corpus の入力名・群・順序を照合して連結する |
| 元 AST と Surface の識別の対応 | `identity/` |
| 全関係定義と予算停止 | `manifest/manifest-interval/` |
| Range の通常解析 | `range/interval/` |
| 算術・フローの元ソースと標識付きソース | `vm/original/`・`vm/instrumented/` |
| Range の元ソースと標識付きソース | `vm/range/original/`・`vm/range/instrumented/` |
| シフトの元ソースと標識付きソース | `vm/shifts/original/`・`vm/shifts/instrumented/` |

The standalone interval exchange uses version 3 of `interval-corpus` and `interval-report`, embedded Surface version 18, and traversal version 1. Every original definition must have a `rangeParams` array listing the kinds of its range parameters in declaration order. The array is empty if no range parameters are declared. The Lean reader rejects older interval inputs and inputs with a different embedded Surface version. The field contracts are specified in [07-04「Standalone exchange reader for interval analysis」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#区間解析の独立交換の読者).

版を揃えた比較では、正常値・警告候補・統合後の利用者向け警告・操作数・最大同時保持・停止位置と分類を照合し、全関係定義の manifest と未発見・未解析の範囲も確認する。型検査の成功件数、解析の対象外・Top・予算停止と、評価の理由付き除外を分けて読む。空の比較・全 Top だけの一致・解析の深さ除外を成功にしない。

比較の出力は `comparison/` に置く。5つの profile の両モードは `profile-manifest.json`、10系統の解析は `real-source-summary.json`、評価関係と実 VM は `vm/vm-summary.json`・`vm/range/range-vm-summary.json`・`vm/shifts/shift-vm-summary.json` にまとめる（いずれも `comparison/` 配下）。シフトの域内と Byte・UnsignedInteger8 の入力は独立期待値による VM の照合として分け、評価関係との一致件数に加えない。Range の三欄・同じ成功値の射影・逆転の優先を含む比較範囲と A1 の限界は[07-04「Evaluation relation for the interval analysis target fragment」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#区間解析の対象構文の評価関係)に従う。

比較前の `interval-collect` は、書き出しを一件ずつ読み、書き出し間のヘッダーと、元の2 corpus の入力名・群・順序を照合する。本文は複写せず、相対索引と入力順、比較前の入力ハッシュ（`input-manifest.json`）を区間の出力先に保存する。

全比較の最後に `scripts/check/formal_interval.py` が3つの出力先の全入力・全報告と件数を照合する。`manifest-comparison.json` は独立入力と10系統の全定義の対応、`manifest.json` は実行後の全ファイルのハッシュと比較件数を持つ。manifest 自身はハッシュの一覧から除く。6つの入口の最終照合が成功してから確定し、読み戻して追加・欠落・改変・件数の相違を拒否する。`Log.formatRecord` の公開利用も、脱糖の出力先の `batch3/g2/corpus.json` の `log-standard` に直接の call があることと、`batch3/g2-exchange-results.json` の6つの入口の成功・入力ハッシュで照合する。

全比較は Rust と Lean の接続を閉じる区切りと最終の関係状態に割り当てる。既定ビルド・独立入力だけの検査・全件を使わない局所比較の成功は、それぞれの範囲の証拠である。全比較の結果を保存・引用するときは、一時的な `target/` のログだけに依存せず、入力一覧・ハッシュ・各入口の件数・除外理由・実行状態を永続の記録へ残す。具体的な割り当てと引用条件は[07-03「Implementation conventions and static checks」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#実装の規約と静的な検査)に従う。

### 実行時の正規表現の自動機の比較

段 `regex-nfa` は、処理系が `String.matches` の実行時の全体一致に使う Thompson NFA と、Lean の模型 `Benitoite/Release/Refinement/RegexNfa.lean` を比べる。`scripts/check/formal_regex_nfa.py` が次の三つを順に走らせ、どれかの終了状態が 0 でなければ失敗にする。

1. 処理系の作業ツリーの `benitoite-core` の試験 `nfa_dump_for_formal_comparison`。`BENITOITE_NFA_DUMP` で出力のファイルを指す。
2. `tests/RegexNfaDump.lean`（`lake env lean -M 12288 --run`）。その出力から構文木と文字列を読み、模型から同じ行を書き出して、導関数による一致の結果を足す。
3. `tests/compare_regex_nfa.py`。二つの出力を比べる。

`tests/compare_regex_nfa.py` は、行を比べる前に、両方の出力が空でないことと、組の番号が 0 から続くことを確かめる。試験の生成の条件から、組ごとに予定した種類・解析の成否・文字列の列を作り、処理系の出力の各組をその予定と照らす。固定の境の入力は、組の見出し（パターンか木）も照らす。列挙した組は見出しを照らさない（比べる台本は列挙を作り直さない）。さらに、パターンの組・直接作った木の組・解析の失敗・文字列の実行・導関数の行の数が予定と同じこと、文字列ごとに要る行（解析に成功したパターンか直接作った木なら、文字列の終わりか状態の列が空になるまでの `st` と `final`、パターンなら `pfinal`）がそろうこと、解析に成功したパターンか直接作った木に `nfa`・`inst`・`probes` と文字の集まりの命令ごとに一行の `cls` があること、状態の番号が命令の数より小さく、文字列・パターン・`probes` の番号が Unicode のスカラー値であること（直接作った木の区間の端は、サロゲートや範囲の外の番号を意図して含んでよい）、模型の各 `final` の直後に同じ値の `deriv` がちょうど一つあることを確かめる。列挙の上限は、葉と演算の数の和で、パターンは 4、直接作る木は 3 とする。これとは別に境界の入力を加える。列挙の上限を引き上げた拡大照合は、この段に含めない。段の打切りは、Cargo でビルドする段と同じ 600 秒である（`timeoutSeconds` の `stageOverrides`）。全比較が共有の Lake のロックのラッパーの下で `lake` を走らせるときは、台本の中の `lake` も同じラッパーの下で走らせる。二つの出力は実行ごとに新しい一時のディレクトリに書き、比べた後に消す。残すのは脱糖の出力先の `regex-nfa/report.json` だけで、組、パターンと木の組、解析の成功と失敗、文字列の実行、状態・命令・文字の集まり・導関数の行、形の誤り、違いの件数と、予定した組の数、生成の条件から求めた件数、大きさを持つ。全比較は、大きさが既定で、報告の期待の件数と予定した組の数と件数が既定の大きさの生成の条件から求めた数と同じときだけ、この段を通す。期待する結果のファイルは持たない。この段は処理系の Rust のソースから作る書き出しを読み、その変更を再利用の鍵が検出しないので、再利用しない（「前回の結果の再利用」）。`tests/test_compare_regex_nfa.py` は、行・文字列・組の欠落・重複・順の入れ替え・置き換えを含む小さい手書きの出力を比べる台本に与え、全て失敗になることを確かめる。`scripts/check/test_formal_policy.py` は、Cargo と Lake を小さい代役に置き換えて `scripts/check/formal_regex_nfa.py` を起動し、書き出し・模型・比較のどれかが失敗すると段が失敗することを確かめ、段の報告の判定に正常な報告と壊した報告を与える。どちらもビルドを要せず、`scripts/check.sh` の `python` の単位から走る。

### 複数機での実行

複数機の全比較の計画（版 2、`distributed: true`）は部分・依存・道具・設定・期待を持ち、部分を走らせる機械は実行のときに選ぶ。各機には、走らせる部分か段の資料だけを詰めた束を送る。資料は段ごとに決まるので、同じ段の部分は束を作り直さずに機械の間で移せる。

```sh
bash scripts/check-formal.sh pack-worker --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --stage surface-all --stage refinement-axioms --output "$pack"
# 機械の名前（ふつうはホスト名）と同時数を渡す。要るビルドが無ければ先に走らせ、
# 出力先の machines/<機械の名前>/ にあれば、今の実行ファイルの SHA-256 を記録と比べて使う。
ssh "$host" "BENITOITE_FORMAL_JOBS=3 bash '$repo/scripts/check-formal-worker.sh' '$repo' '$host' '$pack' \
  '$results' '$cargo_target' surface-all-0000 surface-all-0001 refinement-axioms-0000"
```

ワーカーに渡す `$repo`・`$pack`・`$results`・`$cargo_target` は絶対パスでなければならない。

応答器と Lean の比較の実行ファイルはメモリの上限つきで起動する（[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#結果の保存と引用)）。Linux の機械では `systemd-run --user --scope` が使えること（ssh の先でも利用者の systemd とその DBus に届くこと）が要り、使えなければその部分は走らずに断る。

Linux の部分 JSON の `environment.peakRssBytes` は、起動ごとに作る scope の cgroup v2 の `memory.peak` の最大値である。スクリプトの段ではスクリプトと子孫を含む scope 全体の値であり、一つのプロセスの RSS ではない。読めた値が無い部分は `null` とし、設定した上限があれば `memoryLimitBytes` に残す。macOS の見張りと `wait4` による記録は変わらない。

比較用の CLI は処理系の作業ツリーの Cargo の出力先（明示した `CARGO_TARGET_DIR`、未指定なら処理系の作業ツリーの `target/`）の `formal-cli/` にビルドする。`proof-rust-*` と `formal-check-test` は `formal-exchange/` を使う。範囲と区間の比較は `formal-cli/` の CLI を使い、ビルドの記録の SHA-256 と照合する。書き出し用の Cargo と、処理系の作業ツリーの `target/` を直接読む道具の出力先は変わらない。

同じホストの2つの作業ツリーを同時に使うときは、`host-a-2` のように別の機械の名前を渡す。ビルドの出力先が作業ツリーごとに違うためである。`run-worker` は出力先に錠 `run-worker.lock`（中身は PID・ホスト名・機械の名前）を排他で作り、終わると消す。錠があると、同じ出力先の `run-worker` と、そこを元か置き場とする `collect` は断る。異常終了で錠が残ったときは、錠に書かれたホストで `ps -p <PID>` を見て走っていないことを確かめてから、操作者が錠を消す。走っている機械から未起動の部分を外すには、出力先に `stop` を置く。走っている部分の終わりを待ち、起動しなかった部分を `worker-<機械の名前>-exits.json` に `notStarted` として記して終了 1 で終わる。外した部分は別の機械で走らせる。

失敗した部分を別の機械で走らせ直すときは、失敗した部分のディレクトリを出力先の外へ移してから、同じ ID を走らせる。各機の出力先は `collect` で一つの置き場へ重ねる。`collect` は中身の違う同じ名前の部分を断り、中身が同じなら一つにまとめる。照合はすべて写す前に行うので、断ったときは置き場が変わらず、引数を直して同じ置き場でやり直せる。移した失敗の試行は `--attempt` に渡し、原因と修正を `--cause` と `--fix` に同じ順で渡す（ビルドの試行は `機械の名前/部分の ID=ディレクトリ`）。`collect` は試行の連鎖を置き場の `collect.json` に記し、`merge` がそれを読む。

```sh
bash scripts/check-formal.sh collect --plan "$prep/execution-plan.json" --output "$store" \
  --source "$results_a" --source "$results_b" \
  --attempt "surface-all-0021=$failed/surface-all-0021" --cause 'signal 9 (memory)' --fix 'moved to host-b'
bash scripts/check-formal.sh merge --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --results "$store" --output "$merged"
bash scripts/check-formal.sh verify --plan "$prep/execution-plan.json" --output "$merged"
```

`named-final` のように全表層部分を読む段は、集めた置き場を出力先として、その置き場のビルドを持つ機械で走らせる。合成の照合と、OS・CPU を照合しないことは[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#結果の保存と引用)に従う。

### 前回の結果の再利用

複数機の全比較では、前回の計画と部分結果を指定すると、鍵の一致した表層の入力と段について Lean の比較を走らせずに前回の成功した部分の生の証拠を写す。写す対象・鍵・写さない条件と、最終の関係状態では写さないことは[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-03-compiler-testing.md#結果の保存と引用)に従う。

前回の全部分は、`collect` の置き場と同じ形で、一つの置き場の `<前回の結果>/<部分の ID>/part.json` に、ビルドは `<前回の結果>/machines/<機械の名前>/<部分の ID>/part.json` に集める。この形でない前回の計画の `part.json` があると `reuse-plan` は断る。前回の合成の出力（`merge` の出力先）もこの形であり、そのまま渡せる。担当の割り当て（版 1 の `workers`）を持つ前回の計画は断る。前回の計画の未コミット差分が `formal_plan.py` を含むときは、前回の未コミット差分の全体を `--previous-source-diff` に渡す。渡さないと、表層の入力をすべて走らせる。

```sh
bash scripts/check-formal.sh prepare --plan "$draft" --output "$prep"
bash scripts/check-formal.sh reuse-plan --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --previous-plan "$previous_prep/execution-plan.json" --previous-results "$previous_results" \
  --previous-source-diff "$previous_diff" --output "$reuse"
# 写す入力と段の前回の資料を束に入れる。部分を走らせる機械は実行のときに選ぶので、前回に別の機械で
# 走った部分も写せるようにする。
bash scripts/check-formal.sh pack-worker --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --stage surface-all --output "$pack" --reuse "$reuse" --previous-results "$previous_results"
ssh "$host" "bash '$repo/scripts/check-formal-worker.sh' '$repo' '$host' '$pack' '$results' '$cargo_target' $parts"
bash scripts/check-formal.sh collect --plan "$prep/execution-plan.json" --output "$store" --source "$results"
bash scripts/check-formal.sh merge --plan "$prep/execution-plan.json" --input "$prep/bundle" \
  --results "$store" --output "$merged" --reuse "$reuse"
bash scripts/check-formal.sh verify --plan "$prep/execution-plan.json" --output "$merged"
```

`--previous-results` を渡すのを既定とする。前回の全部分の置き場を持つ機械で走らせるときだけ、`--previous-results` を省いて束を小さくし、`BENITOITE_FORMAL_REUSE_SOURCES` に置き場の絶対パスを渡して直接読ませてよい（`run-worker --reuse "$pack/reuse" --reuse-sources "$previous_results"`）。写せなかった入力は表層の部分の報告の `reuseFallbacks`、写せなかった段の組は出力の `worker-<機械の名前>-reuse-fallbacks.json` に理由が残る。写すかは、写す機械の今の実行ファイルの SHA-256 を記録と比べて決め、前回の機械の OS・CPU とは比べない。

再利用を初めて使う変更では、空いている機械で同じ計画を `--reuse` なしで走らせて別に合成し、2つを比べる。終了 0 を受け入れの条件とする。

```sh
bash scripts/check-formal.sh compare-results --left "$merged" --right "$merged_full" --strict-raw \
  --output "$compare_json"
```

最終の関係状態では `--reuse` を使わず、合成と再読に `--final` を付ける。`--final` は再利用の一覧の指定と、写した部分・入力を含む結果を断る。

### 前の全比較との証明の突き合わせ

応答器や Lean の再検査を変えた後の全比較は、前の全比較と、表層の部分の証明の交換を入力・入口・照会の鍵ごとに突き合わせる。`compare-results` は行・件数・生の資料を部分の ID ごとに比べるので、計画の版や部分の分け方が違うと差が多く、照会の応答の行ごとの状態と、入口ごとの証明書の使い方は比べない。突き合わせは次のスクリプトで行い、終了 0 を受け入れの条件とする。

```sh
python3 -B scripts/check/formal_proof_compare.py --left "$previous_merged" --right "$merged" \
  --output "$proof_compare_json"
```

両方とも `merge` の出力先（`results.json` と部分の `part.json`）を渡す。担当の割り当ての版 1 の計画の合成も読む。合格の条件は次のとおりである。前に証明した照会の行が証明以外にならない。両側にある入口ごとに `used`＋`undetermined` と `unused` が等しい（`used` と `undetermined` の分け方の違いは既知の差とする）。今の側の拒否した証明書が 0 である。証明書を伴わない打ち切りだけを理由とする準備の失敗が無い。受理で終わった交換の打ち切りの行は、受理した候補と異なる候補のもの（[07-04「Properties proved」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#証明する性質)の打ち切りの段落）か、任意の義務のものに限る。前に一致した行と Lean が受理した行は今も同じであり、P1 の違反の行が無い。終了 1 は条件が破れたこと、2 は置き場が読めないことを表す。報告には、ほかに `aboveProductionLimit`・`comparisonLimitExceeded` の数と入口ごとの変化、応答の操作の数と使った手数の合計、受け入れた打ち切りの行とその入口の前の交換の状態を記す。自己検査は `--self-test` で、全比較の自己検査（`scripts/check/test_formal_policy.py`）から走る。

## 状態

通常の6つの入口は corpus 26、builtins・stdlib は table 10、coverage は版 8、coverage-program は版 9 を読む。corpus 26 は脱糖の入力の形式の版、table 10 は builtins と stdlib の表の形式の版である。corpus・builtins・stdlib は埋め込みの標準カタログと同じ `standardTable` の識別子を持つ。各入口と区間解析の `intervalDiff` には、独立入力の試験で手書きの独立入力を渡す。既定ビルドと独立入力の試験と公理の確かめは Lean 段の証拠であり、`scripts/check-formal.sh` による Rust との全比較の証拠とは区別する。

corpus 26 と table 10 の欄の規則は[07-04「Exchange format versions」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#交換の形式の版)と[名前付きの独立入力](tests/named-exchange/README.md#corpus-26-と-table-10-の欄)（日本語）に従う。旧版の拒否、`rangeParams`、`nranges`、`lambdaEffects` の細則はそちらに置く。

旧 `Core`、旧 `Surface` の判断・検査・定理と、旧 `Release` の判断の主定理とそれだけが読むモジュールは削除した。既定の import に残す旧 `Release` の74モジュールと旧 `Surface` の3モジュールの役割と読者は、[07-04「Correspondence with 01-12」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#01-12-との対応)の表に記す。

## 構成

| ディレクトリ・ファイル | 内容 | 設計書の節 |
|---|---|---|
| `Benitoite/Release/Refinement/` | 篩付きの核。構文（`Syntax`）、型付け（`Typing`）、遷移（`Semantics`）、状態の型付け（`StateTyping`）、信頼条件、標準の宣言と組み込みの表のモデル、網羅性（`Coverage`・`CoverageInitial`・`CoverageExtension`・`CoverageRuntime`）、旧の判断の埋め込み（`Legacy*`）と旧の構文の状態の像の局所参照（`EmbeddedLocalRefs`） | 01-12「Core calculus formalization with refinements」から 01-12「State typing with refinements」まで |
| `Benitoite/Release/Refinement/MainStatements.lean` / `MainProgress.lean` / `MainTheorems.lean` / `MainEffects.lean` / `MainConfigEffects.lean` / `MainConfigTargets.lean` / `MainConfigStepSound.lean` / `MainConfigTheorems.lean` | 資源表を含む構成の性質 2・3 と対象健全性の言明と証明（進行は `MainProgress`）、公開の言明の束 `ProgramGuarantees`、旧の関係の補題と資源を扱わない旧の模型の埋込み | 01-12「Properties to verify」 |
| `Benitoite/Release/Refinement/StandardModelApplication.lean` / `SurfaceLibrary.lean` / `SurfaceMain.lean` | 標準の宣言を含むプログラムへの主定理の適用、表層の main についての主定理 | 01-12「Properties to verify」 |
| `Benitoite/Release/Refinement/Surface/` | 篩付きの表層の構文・型付け・脱糖・性質 1（`Property1*`・`Theorems`）、検査器と健全性（`Check*`）、範囲を具体化する表層（`OpenSurface*`）、Scope の局所解析と必須の判定の受理（`Scope*`・`CheckAccept*`） | 01-12「Elaborated surface syntax and surface typing」・01-12「Surface checking and acceptance with refinements」・01-12「Connection theorems for local Scope analysis」 |
| `Benitoite/Release/` の直下と `Release/Lemmas/`・`Release/Order/` | 旧 `Release` の74モジュール。篩付きの核への埋め込みの定義域、共有の定義とその依存、保持するモジュールの全宣言の依存 | 07-04「Correspondence with 01-12」 |
| `Benitoite/Surface/` | 区間の入力の構文の3モジュール（`Syntax`・`BuilderSyntax`・`FormatSpec`） | 01-12「Evaluation relation for the interval analysis target fragment」 |
| `Benitoite/Exchange/` | 交換の形式の読み書き、篩付きの表層への変換、検査の入力の準備（`CheckInput`）、内部名を標準の名前へ写す名前の写し（`CanonicalNames`。例は `CanonicalNamesExamples`）、標準表との照合（`BuiltinAgreement`）、必須の判定の入力（`Observe`） | 07-04「Exchange format versions」 |
| `Benitoite/Interval/` | 区間解析の評価関係・解析・予算と、篩付きの表層との接続 | 01-12「Domain of closed integer intervals」から 01-12「Standalone exchange reader for interval analysis」まで |
| `Benitoite/Scope/` | 操作の対象の範囲の領域と被覆、局所解析の採用定義 | 01-12「Domain and covering of operation target ranges」から 01-12「Connection theorems for local Scope analysis」まで |
| `Benitoite/Checked/` / `Benitoite/Library/ResultLaws.lean` / `Benitoite/Shared/` | 検査済みの値の独立した小モデル、Result の法則の小証明、区間と近似の共有の定義 | 01-12「Standalone small models of checked values」・01-12「Result laws and concrete examples of two-argument dictionaries」 |
| `DesugarDiff/` / `BuiltinCheck/` / `CoverageDiff/` / `CoverageProgramDiff/` / `SurfaceCheck/` / `IntervalDiff/` | 7つの実行ファイル（`lakefile.toml` の `lean_exe`）。6つの入口と `intervalDiff` | |

定義の名前は 01-12 の規則の名前に対応させる（規則 `E-Return` は構成子 `Step.E_Return`、規則 `C-Sub` は `HasTypeCQ.C_Sub`、規則 `K-Let` は `ContTy.K_Let`）。

## レビュー

定義と言明のレビューの依頼と回答は、対応する変更の記録とともに保管し、公開しない。

レビューでは、定義が変更の理由と 01-12 の規則の意図と一致すること、英語版 01-12 の写しが定義と一致すること、定理の言明が 01-12 の性質と一致すること、仮定が 07-04 に挙げたものに限られることを確かめる。証明の本体は、`lake build` を通ればレビューしない（07-04「Review and handling of discovered errors」）。

## ライセンス

[Apache License, Version 2.0](LICENSE-APACHE) または [MIT License](LICENSE-MIT) のいずれかを選べる条件でライセンスされる（`MIT OR Apache-2.0`）。

Copyright (c) 2026 tecogonaz and Benitoite contributors
