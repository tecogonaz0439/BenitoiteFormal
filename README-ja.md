# BenitoiteFormal

> この文書は、[英語版](README.md)（`README.md`）の日本語の訳である。訳の元: 英語版 `README.md`（blob `e9cfbd3d280c8e4fd34c4ca5a40947423d15dfd5`）。英語版を正とし、食い違うときは英語版に従う。

処理系のリポジトリ [Benitoite](https://github.com/tecogonaz0439/Benitoite) の形式検証の段階 2（主定理を扱う段階）の Lean 4 のプロジェクトと、処理系との全比較の道具を置くリポジトリである。Benitoite と並べて開発し、同じ版の番号のタグを付ける。配布物は作らない。このリポジトリの構成は下の「構成」に、エージェント向けの作業の決まりは [AGENTS.md](AGENTS.md) にある。

設計書 [Core calculus and desugaring](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/01-spec/01-12-core-calculus.md) の規則を Lean で定義し、篩付きの核 `Benitoite.Release.Refinement` と篩付きの表層 `Benitoite.Release.Refinement.Surface` について、性質 1〜3・対象健全性・網羅性の判定・検査器と受理の健全性を証明する。規範とする判断と主定理はこの2つの名前空間に置く。旧 `Benitoite.Release` と旧 `Benitoite.Surface` のモジュールは、篩付きの核への埋め込みの定義域、共有の定義とその依存、区間の入力の構文に限る（[07-04「Correspondence with 01-12」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#01-12-との対応)）。対象、進め方、仮定、01-12 との対応は 07-04 で定める。設計書は処理系のリポジトリの英語版を正とする。形式化した規則はここの Lean の定義を正とし、01-12 の規則はその写しである。形式化した規則を変えるときは、Lean の定義と 01-12 の写しを同じ変更で直し、`formalPlan check-build`（`lake build` を走らせて `sorry` を拒む）が通ることを確かめる。処理系の判定と型検査の出力をこれらと比べる（段階 E）。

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

局所の検査のうち、処理系の作業ツリーを要しないもの（`lean` の単位、既定の `lake build`、公理の監査）に必要なものは次のとおりである。

- Lean 4.34.1（`lean-toolchain` で固定する）。toolchain は elan が入れる。
- `sha256sum`（GNU coreutils 形式の出力）。既定の `lake build` は、標準カタログの指紋の照合に使う（[Benitoite/Exchange/StandardSource.lean](Benitoite/Exchange/StandardSource.lean)）。
- `git`。
- Lean のプロセスごとの 12 GiB のメモリ上限（`lakefile.lean` の `moreLeanArgs`）。ファイルを一つ検査する `lake env lean` にも同じ上限を付ける。Lean のビルドは並行して走らせない。空きメモリが 12 GiB 以上ある機械で走らせる。Lake の設定は Lean で書く（`lakefile.lean`）。プロセス実行の C の補助（`FormalCore/Sys/process_exec.c`）を `extern_lib` として組み込むためである。
- C コンパイラ（`cc`。Lake の `buildO` が既定で使うもの）。上の補助をビルドするために要る。補助は位置に依らないコード（`-fPIC`）としてコンパイルする。Lean の toolchain は実行ファイルを位置に依らない実行ファイルとしてリンクし、Linux のコンパイラには既定でそのコードを出さないもの（たとえば Fedora の GCC）があるためである。Linux では実行ファイルは Lean の toolchain が同梱する glibc 2.26 に対してリンクされるため、補助が呼ぶ関数は、glibc 2.26 の `libc.so.6` がすでに出している記号の版で提供されるものだけである（たとえば `stat` は `__xstat@GLIBC_2.2.5` に解決され、`pipe2` と `waitid` は 2.26 よりずっと前に出た）。起動には glibc 2.29 で入った `posix_spawn_file_actions_addchdir_np` の代わりに `fork`/`execve` を使う。macOS では対応する SDK でよく、標準化された `addchdir` は macOS 26 の SDK でビルドするときにだけ参照し（古い SDK では `_np` の形を使う）。

証拠と共有入力の検査、および全比較には、処理系の作業ツリー（同じ版のタグ）が要る。`BENITOITE_REPO` で指定する。

全比較だけに必要なものは次のとおりである。

- Rust toolchain（`cargo`・`rustc`）と `formal-exchange` の feature。
- Linux では `systemd-run --user --scope`（ssh からでも利用者の systemd と DBus に届くこと）。macOS では全比較自身が各段を独立のプロセスの群れで起動して監視する（別の道具は要らない）。

## 検査

局所の検査は直接の命令で走らせる。先に実行ファイルをビルドする（`lake build` は `.lake/build/bin/` に作る）。

```sh
lake build
./.lake/build/bin/formalPlan check-build
./.lake/build/bin/formalPlan check-inputs evidence
./.lake/build/bin/formalPlan check-inputs shared
./.lake/build/bin/formalPlan self-test
./.lake/build/bin/formalSuite test-all
```

| 検査 | 内容 | 処理系の作業ツリー |
|---|---|---|
| `formalPlan check-build` | `lake build` で、証明を省いた箇所（`sorry`）を拒む。キャッシュしたビルドの記録から再表示された警告も拒否する。全比較の `lean-build` の段と同じ関門（`verifyLeanBuildOutput`）を使うが、対象が違う。`check-build` は既定の対象のうち走っている `formalPlan` 実行ファイルだけを外し（代わりに `FormalPlan` ライブラリを作る）。実行ファイル自体を作り直すときは、先に `lake build` を走らせる | 要らない |
| `formalPlan check-inputs evidence` | 表層の期待値の証拠と承認の決定の、実質的な事実の照合（状態、診断のコードと位置、mode など、各行が依る事実。文言と help は比べない） | 要る |
| `formalPlan check-inputs shared` | 共有の写しのバイト一致 | 要る |
| `formalPlan input-mutation-test --bundle <束> --work <作業> [--store <保管所>] [--cargo-target <Cargo の出力先>] [--staged <上流の報告>] [--only <段>]...` | 8つの段への9種の書き換え（`certificate-scan`、`proof-recheck`、`range-sources`、`surface-all`、`named-final`（2種）、`interval-collect`、`interval`、`interval-manifest`）の入力の改ざんの試験。各段を、書き換え前の写しで対照として走らせ、書き換えた写しで登録した理由で失敗することを確かめる。写した実物の入力は対照の前にハッシュを取り、書き換え後の実行の後に変わっていないことを確かめる。`named-final` の書き換えには `--staged`（上流の段の報告）が要る | 要る。準備した束も要る |
| `formalPlan self-test` | 全比較の道具の自己検査（内容アドレスの保管所、課題の鍵とその無効化、ビルドとプロセスの上限（OOM の守りを含む）、公理の監査、証拠の実質的な事実の検査（`check-inputs evidence`））。`--only <群>` で一つの群だけを走らせる。特権の無い利用者で走らせる。読めない項目の負例は特権によらない誤り（普通のファイルを途中に含むパス、リンクの輪）で作るが、ほかの照らしは普通の利用者を前提に書いている | 一部の群で要る |
| `formalSuite test-all` | 独立入力の交換・区間・証明・雑多な試験と CLI の煙試験 | 一部の群で要る |
| `formalSuite certificate-scan --formal-root . --plan ./.lake/build/bin/formalPlan --output <置き場>` と `lake env lean -M 12288 tests/CertificateScan.lean` | 処理系の作業ツリーを要しない証明書の走査の試験の二つ。前者は `gen-cert-scan --check` と、既定のビルドが作る `surfaceCheck` の実行ファイルを走査の fixture に対して走らせ、後者は手書きの照会と応答の文書を確かめる。これらは、ほかには全比較（`certificate-scan` と `certificate-scan-axioms` の段）だけが読む固定の期待を通して、証明の照会と応答の形式の変更を捕まえる。証明の照会と応答の形式を変える作業では、`lake build` の後にこれらを走らせる | 要らない |

`input-mutation-test` には、処理系の CLI と証明の solver（`answer_proof_queries`）が事前にビルドされていることも要る。置き場は `--cargo-target`（または `CARGO_TARGET_DIR`、`--store`）の下であり、`formalPlan prepare` が作る。`named-final` の2種の書き換えでは、`--staged <dir>` に上流の段の報告が次の並びで入っていなければならない。`desugar/p1-scope`（`program-desugar` から）、`desugar/surface-check/shards`（`surface-all` から）、および単独の報告 `desugar/report.json`、`desugar/builtin-report.json`、`desugar/named-programs-coverage-report.json`、`coverage-source/report.json`、`coverage-source/future-report.json`、`desugar/batch3/{k3,k4,m1,t3}-exchange-results.json` の4件、named-input の段の `desugar/<幹>-surfaceCheck-report.json` 10件である。

このリポジトリの Lean のソースと文書から引く見出しへの参照は、自動では照合しない。処理系のリポジトリの見出しの検査は自分の木だけを見るため、このリポジトリからの参照はどこでも比べられない。見出しが変わったら、参照を合わせて直す。

Lean を変えない作業（文書だけ）では、2つの `check-inputs` を走らせる。Lean を変えた作業では、メモリに余裕のある機械で先に `lake build` を走らせてから `formalPlan check-build` を走らせる。`check-build` は走っている `formalPlan` を作り直さないので、実行ファイル自体の作り直しは先の `lake build` が行う。全比較の出力先と保存する成果物は、下の「全比較」の「計画と実行」と「複数機での実行」に書く。

`surfaceCheck --write-queries` も、照会の索引に `PATH` 上の `sha256sum` を使う（Lean が証明の候補を尋ねる単位）。照会の索引と照合の報告には、3つの入力文書と照会文書の実際のバイトの SHA-256 を記す。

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

先に既定の `lake build` を走らせる。試験は `formalSuite` に実装し、`.lake/build/bin/` の実行ファイルを呼ぶ。リポジトリの根で次を走らせる。

```sh
./.lake/build/bin/formalSuite test-all
```

`test-all` は交換の試験、区間の試験、証明の試験、雑多な試験、CLI の煙試験を走らせる。8つの独立交換の段は含めない。一つずつ `formalSuite independent --stage <名前>` で走らせる（`width-independent`・`named-independent`・`extensible-independent`・`try-independent`・`batch2-independent`・`batch3-independent`・`batch4-independent`・`range-independent`）。区間の試験は `formalSuite interval-tests` である。

証明書の走査、証明の再検査、処理系の実ソースや全比較の出力を読む試験は、ここには含めない。全比較の段として走らせる。`tests/` の下の独立入力の fixture のうち、`width-independent` は全比較を通して走らせると、処理系の作業ツリーの `target/` の下に入出力を書く。`batch2`–`batch5` は独立入力のディレクトリの名であり、`b3`・`g2`・`g3` は処理系の書き出しの群の名である。

## 全比較

全比較は、6つの Lean の入口と `intervalDiff` を処理系の書き出しに対して走らせ、脱糖・組込み表・網羅性・表層の検査・区間解析・実 VM の結果を比べる（[07-03「Differential testing」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#differential-testing)）。6つの入口は `desugarDiff`・`builtinCheck`・`coverageDiff`・`coverageProgramDiff`・`surfaceCheck`・`surfaceCheckAll` である。既定の `lake build`、6つの入口と `intervalDiff` のビルド、処理系の書き出し、各独立交換と実ソースの比較を順に行う。要する時間は入力とビルドの状態で変わるので、実行の記録に残す。出力は `formalPlan` に渡した束・保管所・実行のディレクトリに置き、このリポジトリの中には置かない。処理系の Cargo の成果物は、`--cargo-target` で渡した Cargo の出力先（無ければ `CARGO_TARGET_DIR`、どちらも無ければ `run`・`prepare` に渡した保管所の下の `cargo-target`）に置く。処理系の作業ツリーの中の出力先は拒否する。

### 用語と変数

| 用語 | 内容 |
|---|---|
| 課題（task） | 計画の一単位。入力・道具の閉包・設定から作る内容の鍵で識別し、表示の ID は段と分片を示す（例: `surface-all-0000`）。 |
| 段（stage） | 課題の種類（ビルド・書き出し・一つの比較）。検査と実行の単位。 |
| 束（bundle） | `prepare` が処理系の書き出しから作った材料を集めたディレクトリ。 |
| 保管所（store） | 合格した課題の結果と実行のセッションを置く、内容アドレスの保管所。同じ保管所で再び走らせると、鍵が一致する合格した課題を引き継ぐ。 |
| 応答器（responder） | 証明の照会に答える `answer_proof_queries`。 |
| 照会（query） | Lean が証明の候補を尋ねる単位。 |
| 関係状態（relevant state） | 検査の結果に関係する入力・コード・道具の状態。最終の関係状態は、変更の完了時と release candidate の時点である（[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results)）。 |
| P1 | Lean の入口も Rust が受理した入力を受理する、という受け入れ条件。 |
| A1 | 区間解析の評価関係の保証の水準（[07-04「Evaluation relation for the interval analysis target fragment」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#evaluation-relation-for-the-interval-analysis-target-fragment)）。 |
| 段階2と段階E | 07-04 の形式化の段階。段階2は主定理を受け持ち、段階Eは処理系の出力との接続を受け持つ。 |
| 独立交換と独立入力 | 独立交換は、独立に用意した交換形式と入力の組である。独立入力はその入力文書である。 |

この節の命令で使う変数は次のとおりである。

| 変数 | 内容 |
|---|---|
| `$bundle` | `prepare` の出力先（書き出しの材料）。 |
| `$store` | 内容アドレスの保管所のディレクトリ。 |
| `$plan` | `formalPlan plan` が書く計画 JSON のパス。 |
| `$run` | `finalize` の出力先（`run-manifest.json` を持つ）。 |
| `$previous_run` | 前回の確定した実行のディレクトリ（`compare-runs` 用）。 |
| `$cargo_target` | 処理系の Cargo の出力先。 |
| `$compare_json` | `compare-runs` の報告の出力先。 |

### 計画と実行

計画の JSON は `formalPlan plan` が作る。手で書くことはなく、このリポジトリには計画を含めない。`prepare` は処理系の書き出しを束へ集め、`plan` は束・保管所・各段が読む道具と入力の閉包から全課題の鍵を計算する。

```sh
./.lake/build/bin/formalPlan attest-self --store "$store"
./.lake/build/bin/formalPlan prepare --output "$bundle" --store "$store" --cargo-target "$cargo_target" --allow-processor-target-staging
./.lake/build/bin/formalPlan plan --profile full --bundle "$bundle" --store "$store" --output "$plan"
./.lake/build/bin/formalPlan run --plan "$plan" --store "$store" --jobs 4
./.lake/build/bin/formalPlan finalize --plan "$plan" --store "$store" --output "$run" --final
./.lake/build/bin/formalPlan verify --plan "$plan" --run "$run" --store "$store" --final
```

`run` は、保管所に鍵が一致する合格した結果がある課題を引き継ぎ、無い課題を実行する。`--fresh` を付けると、その実行では全課題を実行する。資源の上限（段ごとのメモリと時間）は `FormalPlan/limits.json` から読み、課題の鍵には入れない。`finalize --final` は計画の完全性・成果物のハッシュ・P1 違反のゼロを確かめ、`run-manifest.json` を書く。`verify` は確定した実行を読み直して同じ検査を繰り返す。どちらも、各課題の件数・判定・成果物を、保管所の合格した項目から、保管所の実行のロック（`run-worker.lock`）の下で読む。同じ保管所の `run`、`plan`、`import`、`cas-invalidate`、別の `finalize` か `verify` がロックを持つ間は、`lock already held` で断る。保管所から引き継ぐと見込む課題を数えるために保管所の合格した項目を読む `plan` も、同じロックを持ち、同じように断る。`finalize` は、`--final` の有無によらず、セッションが合格でないと記録する課題（例えば失敗した `--fresh` の実行。保管所には前の合格した項目が残る）も断る。manifest はそれを合格と記録し、`verify` は manifest をセッションと照らすからである。前の合格した結果を確定するには、それが合格したセッションを `--session` で指定する。計画の完全性には、`surface-all` の実行ファイルが、独立の束の証明の周回で確かめる入力の鍵を、`finalize` も読むモジュール（`FormalCore/Surface/IndependentBatch.lean`）から読むことも含まれる。そのモジュールは、段の課題の鍵が持つソースの閉包に入っていなければならない。このため二つの鍵は一つの定義であり、それを変えると段の鍵が変わる。

`--fresh` の実行が合格し、その鍵に合格した項目が既にあるときは、その実行は、項目の段と項目の鍵、判定（状態・終了コード・失敗の理由）、件数（P1 違反を含む）、プロセスの群れの隔離とメモリの測定が働いたかを再現しなければならない。判定と件数を件数のファイルでなく自分の報告に持つ `surface-all` では、`surface-report.json` の判定の欄（`passed`、`gateError`、`inputCount`、`rowCount`、`counts`、`comparisonCounts`、`productionCounts`、各行の鍵と比較の結果）も再現しなければならない。再現すれば、項目をその実行の結果と成果物で置き換える。このため `finalize` と `verify` は最後の実行のものを読む。新しい項目は保管所の `tmp/` の下に全て組み上げ、二度の名前の付け替えで入れ替える（前の項目を脇へ移し、次に新しい項目を置く。後者が失敗すれば前の項目を戻す）。前の項目は、新しい項目を置いた後にだけ消す。再現しなければ課題は失敗し、その実行は違った欄を理由とする失敗した試行として記録され、保管した項目と、ビルドの段の受領書はそのまま残る。経過時間・最大 RSS・メモリの上限・監査の由来（コミット、機械、OS、アーキテクチャ、道具の版、時刻）・成果物の残りは照らさない。同じ鍵の実行の間で違うためである（段の報告は経過時間の欄と保管所のパスと、参照するファイルの大きさとハッシュを持ち、ログは時間を持つ）。計画の一部だけを `--fresh` で走らせると、実行した課題の項目だけを置き換える。鍵の確かめられた合格の結果を持たない項目のディレクトリ（`result.json` が無いか合格でないもの、成果物が改ざんされたもの）は壊れた項目である。そこに保管しようとする実行は、それを名指す失敗した試行になり、壊れた項目は `cas-invalidate --digest` で捨てるまで残る。`--fresh` を付けないときは、保管した合格の項目を残す。常に実行するビルドの段も、この照らしをせずに残す。項目を書く全ての道具（`run`、`import`、`cas-invalidate`）と読む全ての道具（`plan`、`finalize`、`verify`）は、保管所の `run-worker.lock` を持つ。

`run` の段のプロセスと `prepare` の書き出しのプロセスは、空の環境から始まる。渡すのは、固定の `BENITOITE_REPO`・`BENITOITE_FORMAL_REPO`・`CARGO_TARGET_DIR`・`CARGO_INCREMENTAL=0`・`CARGO_NET_OFFLINE=true`、段の作業のディレクトリの下に作る段の専用の一時のディレクトリ（`TMPDIR`・`TMP`・`TEMP`・`BENITOITE_FORMAL_TMP`）と空の `HOME`（どちらも段の後に消す。作業のディレクトリは消す範囲の中で作り、作る途中で失敗しても消す。作業のディレクトリを消せなければ実行を失敗にし、段が既に失敗していればその誤りの後に添える）、固定の `LANG=C.UTF-8`・`TZ=UTC`、`formalPlan run` の環境のうち `PATH`・`CARGO_HOME`・`RUSTUP_HOME`・`ELAN_HOME`・`SDKROOT`・`DEVELOPER_DIR` と、利用者のセッションの `XDG_RUNTIME_DIR`・`DBUS_SESSION_BUS_ADDRESS`（どちらもその環境にあるときだけ）だけである（`CARGO_HOME`・`RUSTUP_HOME`・`ELAN_HOME` が無ければ、その環境の `HOME` の下の `.cargo`・`.rustup`・`.elan` にする）。`RUSTFLAGS`・`CARGO_ENCODED_RUSTFLAGS`・`RUST_TEST_THREADS`・ほかの `BENITOITE_*` などは段に届かない。書き出しのプロセスには、書き出しの成果物の外に作る専用の一時のディレクトリと空の `HOME`（書き出しの後に消し、消せなければ同じく `prepare` を失敗にする）、`CARGO_PROFILE_TEST_OPT_LEVEL=1`、その書き出しの段の変数を渡す。段と書き出しのプロセスの `PATH` は、実行が確かめた道具の一式（下）の `bin` のディレクトリを先に置く。`cargo` の命令は確かめた Rust の道具の一式の `cargo` を起こし、`$LAKE` は確かめた Lean の道具の一式の `lake` である。名前と固定の値は `FormalPlan.StageEnv` に置くので全ての課題の鍵と全ての書き出しの鍵に入り、環境から取る値は機械ごとの値なので鍵に入れない。Linux では、`systemd-run` は利用者のセッションの要る環境を保ち、cgroup の補助のプロセスが段の環境から命令を起こす。セッションの二つの変数を段にも渡すのは、`policy-selftest` の段の `formalPlan self-test` のように、段の中でメモリの上限を付けた命令を起こす段が `systemd-run --user` を起こせるようにするためである。

全比較の道具の一式と依存は、実行の前に、例えば処理系を一度建てて用意しておく。道具は、それらを入れも取り寄せもしないが、網を塞ぐこともしない。`run` は、最初の段の前に、段が使う道具の一式を、道具の命令を起こさずに確かめる: 道具の置き場が在って絶対のパスであり、その下の道具の一式のディレクトリが `PATH` の一項目になれること（`:` を含まない）、処理系の道具の一式のファイルが指す Rust の道具の一式と `lean-toolchain` が指す Lean の道具の一式が、それぞれ一つのディレクトリの名前（空・`.`・`..` でなく、`/`・`:`・改行を含まない）で、そのディレクトリの実体が置き場の中にあること、その実行ファイルが、道具の一式の `bin` の中の通常の実行できるファイルとして入っていること（`cargo`、`rustc`、道具の一式のファイルが挙げる部品の実行ファイル、選んだ段の Cargo の副命令が起こすもの（`cargo clippy` なら `cargo-clippy` と `clippy-driver`）、`lean`、`lake`）、`Cargo.lock` が要る依存の置き場が `CARGO_HOME` に在ること、`lake-manifest.json` が在って包みを一つも挙げないこと（形式化の木に外の Lake の包みは無く、確かめは包みのディレクトリの中身を照らさないので、挙げた包みはディレクトリが在っても断る）。その後に、確かめた道具の一式の `cargo metadata --offline --locked` で依存が解けることを確かめる。確かめは `rust-toolchain.toml` か古い一行の形の `rust-toolchain` を読む（両方あるときと、部品の項目が二重引用符の文字列でないときは断る）。ただし全比較の Rust の作業空間の閉包は `rust-toolchain.toml` を求めるので、古い形のファイルだけの木は、確かめは通っても全比較は通らない。`run` は、その後に一度だけ、結果の監査の由来に記す版を、確かめた `rustc` と `lean` を絶対のパスで起こして取る（確かめなかった道具の一式は起こさず、その版は空にする。`plan`・`finalize`・`verify` は、このために道具を起こさない）。`prepare` は、最初の書き出しの前に、Rust の道具の一式を同じく確かめる（書き出しは `lake` を起こさない）。`prepare`（`--store` なし）と `attest-self` が自分で `lake` を起こすときは、先に Lean の道具の一式を確かめ、確かめた道具の一式の `lake` を段と同じ空の環境から起こす。段と書き出しは、確かめた道具の一式の実行ファイルを絶対のパスで起こし、確かめた `bin` を `PATH` の先に置く。そのため、段が名前で起こす命令は、`PATH` の後ろの rustup や elan の代理より先に確かめた実行ファイルを見つけ、無い道具の一式や部品は、入れずに断る。目録の `cargo` の命令には `--offline` を付け、全ての段と書き出しの環境に `CARGO_NET_OFFLINE=true` を置く。後者は、段が自分で起こす `cargo`（`regex-nfa`）にも当たる。同じ確かめで、どの鍵にも入らない Cargo の設定を断る: `CARGO_HOME` の `config`・`config.toml`、処理系の木より上のディレクトリの `.cargo/config`・`.cargo/config.toml`（木の中の設定は Rust の作業空間の閉包に入る）、処理系の写しを置くディレクトリ（保管所の `isolated-proc`、`prepare` が写しを置く束のディレクトリ）とその上のディレクトリの同じファイルである。上のディレクトリは、記号のリンクを解いた実体のパスで読む。保管所の写しそのものが記号のリンク（壊れたものを含む）なら、使い回さずに断る。`BENITOITE_LAKE_CMD` は `lake` の実行ファイルの場所を指してよいが、確かめた Lean の道具の一式の `lake`（別の名前のリンクを通してもよい。実体が同じファイル）を絶対のパスで指さなければ断る。空でない `BENITOITE_LAKE_ARGS` は、`lake` か段を起こす全比較の入口（`--store` の有無によらず `prepare`、`attest-self`、`plan`、`run`、束の再試行、`regex-nfa`）が断る。Lake の追加の引数は、段を鍵の外で変えるからである。

`run` が確かめる道具の一式は、選んだ課題で決まり、道具の一式のファイルの有無では決まらない。Rust の道具の一式は、選んだ課題に `cargo` の命令、処理系の写しで走る段、処理系の木で走る段があれば確かめ、そのときは処理系の木に `Cargo.toml` が無ければ断る。処理系の木か写しで走る段は、自分で Cargo を起こさなくても数える。中から Cargo を起こす段（`regex-nfa`）を、確かめの側で見分けられないためである。Lean の道具の一式は、選んだ課題に `$LAKE` を命令・引数・要る実行ファイルに持つもの、又は Lean の実行ファイルか `.olean` の閉包を建てるものがあれば確かめ、そのときは `lean-toolchain` が無ければ断る。道具の一式の `bin` のディレクトリや実行ファイルが壊れた記号のリンクであるとき、又は属性や実体のパスを読めない（親に権限が無い、リンクが輪になる、途中に普通のファイルがある、など）ときは、未導入とせず、その誤りの文を添えて断る。属性や実体のパスを読めない `BENITOITE_LAKE_CMD` も同じく断る（絶対パスの先に何も無いときだけ、確かめた `lake` でないとして断る）。この確かめ・版の取得・自己の照らしの一時のディレクトリは後で消し、消せなければ命令を失敗にする（命令が既に失敗していれば、その誤りの後に添える）。

道具の置き場は、rustup と elan の標準の形（置き場の `toolchains/<名前>/bin` に実行ファイルの実体がある）だけを受ける。置き場の全体を別の所に移して `RUSTUP_HOME`・`ELAN_HOME` で指す構成と、置き場のディレクトリそのものを記号のリンクにする構成は通る。`rustup toolchain link`・`elan toolchain link` で置き場の外の木を結んだ道具の一式と、`toolchains` の下の道具の一式のディレクトリだけを置き場の外への記号のリンクにした構成は、実体が置き場の外にあるので断る。

最終の関係状態では、全課題をその状態で実行する。`run --fresh`、`finalize --final --fresh`、`verify --final --fresh` を使う。保管所の引き継ぎや、別の機械の合格した結果を、その状態での実行の証拠にしない。新しい空の保管所（と新しい Cargo の出力先）を使う。同じ鍵の合格した項目を既に持つ保管所では、最終の実行の結果はそれらの項目と照らされて置き換わるので、`finalize` と `verify` は最終の実行の成果物と由来を読む。新しい保管所は、manifest が挙げる失敗した試行も最終の実行のものだけにする。

よって、最終の全比較は次で走らせる。

```sh
./.lake/build/bin/formalPlan run --plan "$plan" --store "$store" --jobs 4 --fresh
# run が "[run] recorded session <id> (<n> tasks)" と書いたセッションを入れる
read -r session
test -n "$session" || exit 1
./.lake/build/bin/formalPlan finalize --plan "$plan" --store "$store" --output "$run" --session "$session" --final --fresh
./.lake/build/bin/formalPlan verify --plan "$plan" --run "$run" --store "$store" --final --fresh
```

`--session` を付けないと、`finalize` は保管所にあるその計画の最新のセッションを選ぶ。最終の実行の後に同じ計画を走らせると、それは別の実行になる。その `run` が書いたセッションを指定すると、その実行の記録と確定の記録が食い違わない。

`finalize --fresh` と `verify --fresh` は、その実行のセッションで実行せずに引き継いだ課題がある実行を断る。これらが通った後に、`run-manifest.json` で、`bundle-solver-build`、`standard-bundle-retry-real-1`、`standard-bundle-retry-real-3`、`standard-bundle-retry-real-4`、`named-final` の `status` が `passed`、`cached` が `false` であることを確かめる（Markdown の要約では `Source` が `exec`）。一つ目は処理系の束の solver（`answer_standard_bundle_queries`）を建て、次の三つはその solver で標準の束の照会に答え、比較の上限 40,960 で止まった優先 0 の照会を 250,000 で探し直し、証明書を Lean で再検査する。最後は表層の全ての部分を比較する。保管所から引き継いだ結果は、同じ課題の鍵で前に通ったことを示すだけであり、最終の状態の solver が走ったことを示さない。

全比較の識別の制約は「何を証明し、何を証明しないか」に書く。`prepare` の `desugar-export` は、処理系の追跡ファイルだけを写した一時的な木で走るため、実際の木を使う段と異なり未追跡ファイルは見えない。

確定した二つの実行を比べるには次を使う。

```sh
./.lake/build/bin/formalPlan compare-runs --left "$previous_run" --right "$run" --output "$compare_json"
```

### 区間の比較

区間解析では、同じ関係状態から実 CLI もビルドし、閉じた対象入力の評価関係と VM の値・失敗・到達を比較する。区間の4つの書き出しは identity・manifest・range・vm ごとに逐次実行する。`interval` の段（`formalSuite interval`）は5つの profile（base・flow・width・range・domain）の独立期待値を analyze/eval と比べ、`--rust-dir` で渡した次の10系統を読み、通常解析を検査する。表のパスは区間の出力先からの相対である。

| 実ソースの集合 | ディレクトリ |
|---|---|
| 全既存ケースと独立プログラム | `programs/`。元の2つの corpus の入力名・群・順序を確かめてから連結する |
| 元 AST と Surface の識別の対応 | `identity/` |
| 全関係定義と予算停止 | `manifest/manifest-interval/` |
| Range の通常解析 | `range/interval/` |
| 算術とフロー、注釈付きの元ソース | `vm/original/` と `vm/instrumented/` |
| Range の元・注釈付きソース | `vm/range/original/` と `vm/range/instrumented/` |
| シフトの元・注釈付きソース | `vm/shifts/original/` と `vm/shifts/instrumented/` |

独立の区間交換は `interval-corpus` と `interval-report` の版3、埋め込み Surface の版18、横断（traversal）の版1を使う。全ての元定義は、範囲パラメータの種類を宣言順に並べた `rangeParams` の配列を持たなければならない。配列は空でもよい。Lean の読者は、版の古い区間入力と埋め込み Surface の版が違う入力を拒否する。欄の契約は [07-04「Standalone exchange reader for interval analysis」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#standalone-exchange-reader-for-interval-analysis) に定める。

版を合わせた比較は、正常値、警告候補、まとめた利用者向け警告、操作数、最大の同時保持、停止の位置と分類を照らす。あわせて、全関係定義の manifest と、観測されなかった範囲・未解析の範囲を確かめる。型検査の成功数、解析の対象外、Top、予算停止を、理由付きで除外した評価と分けて読む。空の比較、全 Top だけの一致、深さによる解析の除外を成功として扱わない。

比較の出力は `comparison/` に置く。5つの profile の2つのモードは `profile-manifest.json` に、10系統の解析は `real-source-summary.json` に、評価関係と実 VM は `vm/vm-summary.json`・`vm/range/range-vm-summary.json`・`vm/shifts/shift-vm-summary.json`（いずれも `comparison/` の下）にまとめる。シフトの領域にある入力と Byte・UnsignedInteger8 の入力は、独立期待値への VM の検査として分け、評価関係の一致の件数へ足さない。Range の三欄、同じ成功値の射影、逆転の優先を含む比較の範囲と、A1 の限界は [07-04「Evaluation relation for the interval analysis target fragment」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-04-formal-semantics.md#evaluation-relation-for-the-interval-analysis-target-fragment) に従う。

比較の前に、`interval-collect` が書き出しを一つずつ読み、書き出し間のヘッダと、2つの元の corpus の入力名・群・順序を検査する。本体は写さず、相対の索引・入力順・比較前の入力のハッシュ（`input-manifest.json`）を区間の出力先に保存する。

全比較の最後に、`interval-manifest` の段が全入力と全報告と件数を照合する。`manifest-comparison.json` は独立入力と10系統の全定義の対応を持ち、`manifest.json` は実行後の全ファイルのハッシュと比較の件数を持つ。manifest 自身はハッシュの一覧から除く。6つの入口の最終検査が成功した後に確定し、読み直して追加・欠落・改ざん・件数の違いを拒否する。`Log.formatRecord` の公開の利用も、脱糖の出力先の `batch3/g2/corpus.json` への `log-standard` の直接の呼出しと、`batch3/g2-exchange-results.json` の6つの入口の成功と入力ハッシュで検査する。

全比較は、Rust と Lean の接続を閉じる区切りと、最終の関係状態に割り当てる。既定ビルドの成功、独立入力だけの検査、全件を使わない局所の比較は、それぞれの範囲の証拠である。全比較の結果を保存・引用するときは、一時的なログだけに依らず、入力の一覧・ハッシュ・各入口の件数・除外の理由・実行の状態を恒久的な記録に残す。割り当てと引用の具体的な条件は [07-03「Implementation conventions and static checks」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#implementation-conventions-and-static-checks) に従う。

### 実行時の正規表現の自動機の比較

段 `regex-nfa` は、処理系が `String.matches` の実行時の全体一致に使う Thompson NFA と、Lean の模型 `Benitoite/Release/Refinement/RegexNfa.lean` を比べる。`formalSuite regex-nfa`（`FormalSuite/Exchange/RegexNfa.lean`）が次の三つを順に行い、どれかが失敗すれば段を失敗にする。

1. 処理系の作業ツリーの `benitoite-core` の試験 `nfa_dump_for_formal_comparison`。`BENITOITE_NFA_DUMP` で出力のファイルを指す。
2. `tests/RegexNfaDump.lean`（`lake env lean -M 12288 --run`）。その出力から構文木と文字列を読み、模型から同じ行を書き出して、導関数による一致の結果を足す。段は、公理の検査の段（`check-axioms --run-audit --lake $LAKE`）と束の再試行と同じく、実行が確かめた Lean の道具の一式の `lake` を `--lake $LAKE` で渡す。手で `--lake` なしに走らせたときは `BENITOITE_LAKE_CMD`、無ければ `PATH` の `lake` である。
3. 二つの出力の比較（`FormalSuite.Exchange.RegexNfa.compare`）。

比較は、行を比べる前に、両方の出力が空でないことと、組の番号が 0 から続くことを確かめる。試験の生成の条件から、組ごとに予定した種類・解析の成否・文字列の列を作り、処理系の出力の各組をその予定と照らす。固定の境の入力は、組の見出し（パターンか木）も照らす。列挙した組は見出しを照らさない（比較は列挙を作り直さない）。さらに、パターンの組・直接作った木の組・解析の失敗・文字列の実行・導関数の行の数が予定と同じこと、文字列ごとに要る行（解析に成功したパターンか直接作った木なら、文字列の終わりか状態の列が空になるまでの `st` と `final`、パターンなら `pfinal`）がそろうこと、解析に成功したパターンか直接作った木に `nfa`・`inst`・`probes` と文字の集まりの命令ごとに一行の `cls` があること、状態の番号が命令の数より小さく、文字列・パターン・`probes` の番号が Unicode のスカラー値であること（直接作った木の区間の端は、サロゲートや範囲の外の番号を意図して含んでよい）、模型の各 `final` の直後に同じ値の `deriv` がちょうど一つあることを確かめる。列挙の上限は、葉と演算の数の和で、パターンは 4、直接作る木は 3 とする。これとは別に境界の入力を加える。列挙の上限を引き上げた拡大照合は、この段に含めない。段の打切りは 600 秒である（`FormalPlan/limits.json` の `stageOverrides`）。二つの出力は出力先の下の一時のディレクトリに書き、比べた後に消す。残すのは出力先の `report.json` と `counts.json` だけで、`report.json` は組、パターンと木の組、解析の成功と失敗、文字列の実行、状態・命令・文字の集まり・導関数の行、形の誤り、違いの件数と、予定した組の数、生成の条件から求めた件数、大きさを持つ。`checkReport` は、全ての件数、版、`sizes` と `expectedCounts` の各値を、非負の整数の JSON の数として読み（真偽・文字列・`4.0` のような小数部のある数は断る）、件数を二つに分けて確かめる。生成の条件が決める件数は、既定の大きさの生成の条件から求めた数と照らす: 大きさが既定（4 と 3）であること、期待の件数と、数えたパターンの組・直接作った木の組・解析の失敗・文字列の実行・導関数の行の数が生成と同じこと、予定した組の数と比べた組の数が生成の組の数と同じこと、解析の成功と失敗の和がパターンの組の数に、パターンと木の組の和が組の数に等しいこと。状態・命令・文字の集まりの行の数は自動機によって決まり、生成の条件からは求めない。段は、それらが記録されていることと、比べた出力が必ず満たす関係だけを確かめる: 状態の行が導関数の行より少なくないこと（解析に成功した組の文字列の実行には、少なくとも `st 0` がある）、命令の行が解析に成功したパターンと直接作った木の数より少なくないこと（どの自動機にも命令が少なくとも一つある）、文字の集まりの行が少なくとも一つあり、命令の行より多くないこと（`cls` は文字の集まりの命令ごとに一行で、固定の境の入力は文字の集まりを含む）。期待する結果のファイルは持たない。段の鍵は処理系の Rust の作業ツリーの指紋と `tests/RegexNfaDump.lean` の取り込みの閉包を含むので、処理系の Rust のソースか模型が変われば再利用しない。復帰の文字（CRLF の行末）を含む出力は断る。出力先は新しいか空でなければならず、既にある報告を上書きしない。`counts.json` の `mismatched` は違いと形の誤りの数で、どちらも無いまま段の報告の判定が落ちたときだけ 1 を足す。`formalSuite regex-nfa --self-test`（`formalSuite test-all` からも走る）は、ビルドした処理系を要さず、次を確かめる。小さい手書きの出力で、組の重複、種類ごとの行の欠け（`st`・`final`・最後の `text`・`nfa`・`cls`・`pfinal`）、片側が空、最初の組より前の行、命令の遷移先や状態の列の順の違い、`deriv` の欠け・重複・位置の違い・値の違い、範囲の外の番号で、比較が失敗すること。予定を与えると、両側から同じ文字列の実行を消す・重ねる・別の文字列に置き換える（実行の数を変えない形を含む）、両側で固定の見出し・解析の成否・組の種類を置き換える、組の数が予定と違う、の各場合にも失敗すること。既定の大きさの生成を、独立の数で固定する（列挙したパターンの木 3,984 と直接作った木 1,359、組 5,415、文字列の実行 297,734 と導関数の行 297,569、固定の見出しの位置と一部の中身、大きさを広げた条件（5 と 4）の組 60,042）。代役の `cargo` と `lake` の台本で段を走らせ、失敗する `cargo`、書き出しを全て書いた後に 0 でない値で終わる `cargo`（3 と、試験が失敗したときの Cargo と同じ 101）、書き出しの無い `cargo`、失敗する `lean`、書き出しを書いた後に失敗する `lean`、書き出しの無い `lean`、違う出力で段が失敗することと、報告が既にある出力先を断ること、CRLF の行末の書き出しを読むときに断り、書き出しのディレクトリを残さないことを確かめる。段の報告の判定に、正常な報告（その文字列を読み直したものも）と壊した報告を与える: 項目の欠け、生成と違う件数、上の関係を破る行の数（全て 0、文字の集まりの行が無い、文字の集まりの行が命令の行より多い、状態の行が導関数の行より少ない、命令の行が解析に成功した組より少ない）、別の型の値（件数・版・`sizes`・`expectedCounts` の中の真偽・文字列・`1.0` や `4.0` のような小数部のある数）。

### 複数機での実行

遠隔の配分は今の道具には無い。`formalPlan dispatch` と `formalPlan pack` は実行を拒否する。各機械で計画を局所に走らせ、結果の保管所を調整機へ取り込み、調整機でもう一度計画を走らせてから、そこで確定する。

```sh
./.lake/build/bin/formalPlan import --source <作業機の保管所> --store "$store"
./.lake/build/bin/formalPlan run --plan "$plan" --store "$store" --jobs 4
./.lake/build/bin/formalPlan finalize --plan "$plan" --store "$store" --output "$run" --final
```

`import` は、各合格課題の鍵と成果物のハッシュを確かめてから写し、ビルドの段は写さない。取り込み先の保管所の `run-worker.lock` の下で走る。調整機の `run` は、ビルドの段を自分のセッションで新しく実行する（`finalize --final` は、引き継ぎでない段が確定するセッションで新しく実行されたことを要する）。取り込んだ合格した課題は、鍵が一致すれば引き継ぐ。`--fresh` の実行と確定は、取り込むか引き継いだ課題ではなく、その実行で実行した課題だけを受け付けるため、取り込んだ結果は最終の関係状態の証拠にはならない。最終の関係状態では、調整機で `--fresh` 付きで走らせる（「前回の結果の再利用」参照）。応答器と Lean の比較コマンドは、メモリの上限付きで起動する（[07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results)）。Linux の機械では `systemd-run --user --scope` が使えなければならない（ssh からでも利用者の systemd と DBus に届くこと）。使えなければ、測定は不完全として報告され、課題は失敗する。

比較の CLI は、Cargo の出力先（`--cargo-target` で指定したもの。無ければ `CARGO_TARGET_DIR`、どちらも無ければ保管所の下の `cargo-target`）の下の `formal-cli/` にビルドする。処理系の作業ツリーの中の出力先は拒否する。`proof-rust-*` と `formal-check-test` は `formal-exchange/` を使う。Range と区間の比較は `formal-cli/` の CLI を使い、ビルドの記録の SHA-256 と照合する。

表層の全部分を読む段（`named-final` など）は、上流の成果物を保管所から課題のサンドボックスへ写して読むため、その上流の結果を保管所が持つ機械で走らせる。合成の検査と、OS・CPU を比べないことは [07-03「Recording and citing results」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/design/07-quality/07-03-compiler-testing.md#recording-and-citing-results) に従う。

### 前回の結果の再利用

再利用は課題の鍵で行う。同じ保管所で `formalPlan run` を再び走らせると、鍵が一致する合格した課題は実行せずに引き継ぎ、残りを実行する。`--fresh` は、その実行で全課題を実行させる。鍵に合格した項目が既にある実行は、その判定と件数を再現しなければならず、再現すればその項目を置き換える（「計画と実行」を参照）。最終の関係状態では、全課題をその状態で実行する。`run --fresh`、`finalize --final --fresh`、`verify --final --fresh` を使う。再利用や、別の機械から取り込んだ結果を、その状態での実行の証拠にしない。最終でない実行では、保管所から引き継いだ課題を実行の manifest に残す。

課題の鍵には、その段が宣言した入力と起動の設定（正規化した段ごとの設定。`TaskKey.config`。証明の探査の引数は展開した後）と、段の結果を決めるコードの意味論的な閉包を入れる。すなわち、走る全ての段に結果の評価のモジュール（`FormalPlan.ResultEval`。件数の読み取り、出力の検証をどの条件で走らせるかを含む合否の判定、テンプレートの展開、`FormalPlan.StageEnv` を通じた段の環境）を含め、Cargo の試験の出力と Lean のビルドの出力の検証は、その検証を行う段にだけ入れ、Rust の実行時の読みの監査は、それを宣言した段にだけ入れ（監査の実装は `FormalPlan.RustCheckAudit` にあり、Lean の閉包の計算とは独立である）、宣言した各 Lean・Rust の実行ファイルについては、呼び出した命令を実装するモジュールの閉包を入れる（`formalSuite` では部分命令のモジュールであり、`formalSuite` の段が一つの閉包を共有しない）。`formalPlan` の部分命令を走らせる段（例えば `check-axioms`）は、`formalPlan` の全体の閉包ではなく、その命令のモジュール（`FormalPlan.Checks.Axioms`）だけを鍵に入れる。例外は `policy-selftest` である。道具の全体を試すため、`FormalPlan.Main` の全体の閉包を鍵に入れる。段の目録（`FormalPlan/Catalog.lean`）の全体、実行器と計画生成の配線、保管所、プロセスの見張り（`FormalCore/Sys/ProcessMonitor.lean`。RSS の標本、メモリ上限の強制、`memoryMeasured`・`oomKilled` の判定、Linux の cgroup の経路）は、どの鍵にも入れない（`policy-selftest` を除く）。これらや、別の段の目録の項目を変えても、その段の合格は無効にならない。各段の設定は自分の鍵の `config` に入るからである。見張りが使う実行の半分（`FormalCore/Sys/ProcessExec.lean` と `process_exec.c`。起動、管による入出力の捕らえ方、終了コードの読み方、時間切れの強制）は、それに届く全ての段の鍵に入る。比較の合否はそれが捕らえた内容で決まるからである。束も同じ作りで縛る。`bundle-manifest.json` は、書き出しの段ごとの鮮度の鍵（その段の起動の設定、道具の意味論的な閉包、および書き出しの実行と判定のコード `FormalPlan.ExportRun` の意味論的な閉包（子の出力の捕らえ方と終了コードの読み方、`FormalPlan.StageEnv` の書き出しの環境、Cargo の試験出力の合否、成果の回収。見張りは除く））と処理系のソースのハッシュを記録し、`plan` は記録された鍵だけを照らすため、見張り・保管所・段の目録・他の段を変えても束を作り直さずに済むが、書き出しを走らせ判定するコードを変えると作り直しが要る。機械の中の鮮度は別の根で確かめる。実行の前に、各実行ファイルの全体の閉包を機械の中のビルドの記録（`attest-self` と `requiredTools`）と照合する。見張りのコードがどの鍵にも入らなくても、古い実行ファイルは拒否される。鍵に入らない基盤の誤りは、`formalPlan self-test` と最終の `--fresh` の実行で捕まえる。誤りが見つかった後に合格していた結果は、捨てて走らせ直す（下の `cas-invalidate`）。

共有のファイルの一部だけを読む段は、その部分だけを鍵に入れ、その部分だけを読む（`FormalPlan/InputSlice.lean`）。課題の鍵は、部分の大きさと SHA-256 を `<path>#slice` の名前で持ち、課題のサンドボックスは、同じ関数で作ったその部分だけを `<path>` に置く。このため、段はファイルの残りを読めない。部分は次のとおりである。

| 段 | ファイル | 部分 |
|---|---|---|
| `surface-all` の各分片 | `scripts/check/fixtures/formal-surface-expectations.json` | `(group, input)` がその分片に属する行（ファイルの順。無ければ空の配列） |
| `surface-all` の各分片 | `desugar/named-programs-{corpus,builtins,stdlib}.json` | 分片の入力の行（ファイルの順）と全ての見出しの欄。各入力は自分の集計で検査するため、corpus の全体の集計 `annotations` は `{}` と書く |
| `budget-whole-inner` | 期待の表 | `(golden, budget-whole-inner)` の行 |
| `program-desugar`・`program-builtins`・`program-coverage`、手元の `desugar`・`builtins`・`coverage-program` | 期待の表 | `outOfScope` の program の行の key・comparison・reason |
| `program-desugar` | `exchange/desugar_export/exchange-manifest.json` | 欄 `programs` と `p1OutsideByGroup` |
| `p1-scope` | 交換の目録 | 欄 `named`・`programs`・`p1OutsideByGroup` |
| 各 `named-input-<stem>` | 交換の目録 | 自分の stem の `named` の要素（同じ stem の要素が二つあれば断る） |

`surface-all` は、位置でなく入力の名前で分片に分ける。入力 `(group, name)` は、group と NUL と name をつないだ SHA-256 の先頭 8 桁の 16 進を、固定の数（`surfaceShardCount`。33）で割った余りの分片に属する。一つの入力や一つの期待の行を足す・消す・変えると、その入力の分片の鍵だけが変わる。corpus の入力を持たない分片は計画に入れない。各分片は、自分の入力の期待の行を、行の種類によらず全て照らす。このため、照らす入力の行が、同じ鍵の観測が無いという理由で読み飛ばされることはない。ファイルの全体が要る検査は、そのファイルの全体を鍵に持つ段で行う。

| 検査 | 必ず走らせる段 |
|---|---|
| 期待の表の全体の行の形と重複 | `named-final` |
| 孤立した期待の行が無いこと。各行は corpus の入力を指す。例外は `(golden, budget-whole-inner)` の program の行だけである（`FormalCore/Surface/ExpectationScope.lean`） | `named-final` |
| 三つの束のファイルの版、標準の表の同一性、入力の重複が無いこと、同じ入力が同じ順にあること、件数 | `named-final` |
| corpus の各入力が `surface-all` のちょうど一つの分片にあること。分片の結果は corpus の順に合わせる | `named-final` |

`named-final` は full の必須の段であり、`finalize --final` は、それを欠く実行を断る。`run` は、段を始める前に、隔離した入力と上流の成果物を置いてから、入力を鍵と照らす。置いた入力は、置き方に合う名前（部分は `<path>#slice`、全体は `<path>`）で鍵に入っていなければならない。上流の成果物が入力のパスを占めてはならず、サンドボックスにほかのファイルがあってもならない。上流の結果は、再利用する結果と同じ条件で受け入れる（合格していること、その digest が自分の保管された鍵の digest であること、P1 の違反が無いこと、成果物がハッシュと合うこと）。`formalPlan` や `formalSuite` の処理のモジュールの閉包だけを持つ鍵は、実行ファイルの振り分けのファイル（`FormalPlan/Main.lean` と `FormalPlan/Dispatch.lean`、または `FormalSuite/Main.lean`）のバイトも、道具 `lean-entry:$PLAN` や `lean-entry:$SUITE` として持つ。部分命令がどの処理に届くかを変えると、鍵が変わる。

形式化の木で走る段（`cwdRole` が `formal`）は、宣言した入力を、サンドボックスでなく生のパスで読む。`run` は、その段が終わった後に、生のソース（部分なら部分、ほかはファイルの全体）を鍵ともう一度照らし、変わったものとシンボリックリンクになったものを断る。`policy-selftest` は、形式化の木を写し、上限・振り分けのファイル・カタログ・目録・固定の資料を生の木から読む。そのため、鍵に形式化の木の全体を道具 `formal-tree` として持つ。`formal-tree` は、Lean のライブラリ・比べのプログラム・`exchange`・`scripts`・`tests` の一番上の項目の下の全ての通常のファイルを、パス・大きさ・SHA-256 で並べたものであり、`.lake`・`.git`・隠しファイルを除き、シンボリックリンクを断る。木は、走る前と後にもう一度照らす。また、実行時の読み込みの監査と作業木の閉包の計算が処理系の Rust のソースを読むので、処理系の Rust の作業木の閉包も鍵に持つ。

`TaskKey.schemaVersion`（現在は 4）は、鍵の意味が非互換に変わったとき、すなわち、その入力・道具・設定の中身が変わったときに、明示的に上げる。鍵の組み立てを変える改造の中で上げる。上げると、保管済みの項目は全て作り直しになる。これは、意味の変更の一回だけの費用として意図したものである。版 3（版 2 から）は、実行と見張りの分け方、`formalSuite` の部分命令ごとの根、展開した引数の起動の設定を反映する。版 4（版 3 から）は、ファイルの全体に替えて部分を鍵に入れること、`surface-all` を入力の名前で分片に分けること、実行ファイルの振り分けのファイルを反映する。

```sh
# 段またはハッシュで指定した合格項目を捨て、次回の実行で走らせ直させる（--all は全項目。何も指定しなければ捨てずに拒否する）:
./.lake/build/bin/formalPlan cas-invalidate --store "$store" --stage <段の名前>...
./.lake/build/bin/formalPlan cas-invalidate --store "$store" --digest <課題のハッシュ>...
./.lake/build/bin/formalPlan cas-invalidate --store "$store" --all
./.lake/build/bin/formalPlan cas-invalidate --store "$store" --stage <段の名前>... --plan <plan.json>
```

捨てる処理は実行のロック（`run-worker.lock`）の下で走り、消す前に選択を確かめる。段の名前は目録の既知の段でなければならず、ハッシュは形が正しくなければならず、さもなければ何も消さない。段による選択は、その段の項目と下流を見つけるために候補の全項目を解析するため、解析できない項目があると止まる。ハッシュによる選択は、下流の閉包を計算するためにだけ候補を解析する。解析できない項目はその閉包の候補から外すだけにし（合格として再利用されることはない）、選択自体は止めず、壊れた項目もハッシュで指定して捨てられる。全項目による選択は結果を解析しない。段でもハッシュでも項目を捨てるときは、それに依る下流の合格項目も（既定で）捨てる。下流は、鍵が捨てるハッシュを参照する項目であり、推移的に辿る。`--plan <plan.json>` を付けると、その閉包を計画の `dependsOn` のグラフでも広げる。

各段は独立のプロセスの群れで起動する（`FormalCore/Sys/process_exec.c`。macOS では `posix_spawn` の `POSIX_SPAWN_SETPGROUP`、Linux では Lean の toolchain が同梱する glibc 2.26 に `posix_spawn_file_actions_addchdir_np` が無いため同じ意味を持つ `fork`/`execve` の経路（新しい群れ、信号の遮断の解除と全ての信号の既定への復帰、子の `PATH` の探索は fork の前に親で行い、標準の三つより上の継承した fd は全て exec の前に子で閉じる。cgroup の経路では子を止めた形で起こし、exec の失敗を親に返せないので、パスで名指した命令が、存在する実行できる普通のファイルであることも fork の前に確かめる））。終了は先に `waitid`（`WEXITED | WNOWAIT`）で観測するため、見張りは子の pid がまだ取られたままのうちに止まり群れを掃除でき、その後に `wait4` が回収する。回収の後に群れへ kill を送ることはない。実行中はプロセスの木の全体の RSS を標本として取り（`FormalCore/Sys/ProcessMonitor.lean`）、時間切れや上限超過では群れを止める。`peakRssBytes` は標本の木のピークと、カーネルの記録した子自身の最大の RSS（`ru_maxrss`。Linux では KiB からバイトに換算する）の大きい方にする（Linux の cgroup の経路では、命令だけが `systemd-run --user --scope` の下の子の cgroup で `MemoryMax` の下に置かれ（systemd 254 から後は `--expand-environment=no` を渡し、命令と引数を変えずに届ける。この旗は 254 で加わり、`--scope` で `systemd-run` が命令の行の `$` を既定で自分で展開するかは版による（257 は展開せず、262 は展開する）。版はプロセスごとに一度 `systemd-run --version` から読み、読めなければ実行を断る）、その cgroup の外にいる補助が実行の後に `memory.peak` と `memory.events` を読むため、カーネルが命令を OOM で止めても記録は残る。そのときは測定済みとして、カーネルの `oom_kill` の件数（あるいは上限を超えたピーク）から OOM と判定する。記録が読めない実行は測定の完了していないものとして扱い、終了コードだけから OOM と判定することはない）。`ru_maxrss` は一つのプロセス自身の最大であり、木の同時の合計ではないため、孫の一瞬の超過は標本がそれを見たときにだけ捕まる。上限のある段で記録されたピークが上限を超えていれば、終了の後でも OOM の不合格になる。上限の無い段も同じように測る。`memoryMeasured` は、カーネルが最大の RSS を返し、測定の誤りが無く、見張りが実際に働いたこと（生きている標本で根の pid を見たか、回収の前に標本が一度も完了しなかったか）を意味する。`run` と `finalize --final`・`verify --final` は、プロセスの群れ、測定の完了、そして上限のある段では記録されたピークを要する。

`compare-runs` は、確定した二つの実行を課題のハッシュ（digest）・状態・件数・合計で比べる。行ごとの証明の交換の状態は比べない（次節）。

### 前の全比較との証明の突き合わせ

二つの全比較の間で、証明した照会の行が失われていないか、入口ごとに証明の利用がどう移ったか、比較の停止が受理した候補のものかを、行ごとに比べる道具は今の道具には無い。かつてこれを行った台本は、前の合成の置き場の形式を読み、今の `finalize` はその形式を作らないため、同じ働きの命令はまだ無い。あるまでは、この突き合わせを行ったとは引用しない。実行の間の比較で使えるのは、上の `compare-runs` である。

## 状態

通常の6つの入口は corpus 29、builtins・stdlib は table 10、coverage は版 8、coverage-program は版 9 を読む。corpus 29 は脱糖の入力の形式の版、table 10 は builtins と stdlib の表の形式の版である。corpus・builtins・stdlib は埋め込みの標準カタログと同じ `standardTable` の識別子を持つ。各入口と区間解析の `intervalDiff` には、独立入力の試験で手書きの独立入力を渡す。既定ビルドと独立入力の試験と公理の確かめは Lean の段階の証拠であり、確定した全比較の実行（`formalPlan finalize --final`）で得たかどうかで、Rust との全比較の証拠と区別する。

corpus 29 と table 10 の欄の規則は[07-04「Exchange format versions」](https://github.com/tecogonaz0439/Benitoite/blob/v0.0.15/docs/ja/design/07-quality/07-04-formal-semantics.md#交換の形式の版)と[名前付きの独立入力](tests/named-exchange/README.md#corpus-29-と-table-10-の欄)（日本語）に従う。旧版の拒否、`rangeParams`、`nranges`、`lambdaEffects` の細則はそちらに置く。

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
| `DesugarDiff/` / `BuiltinCheck/` / `CoverageDiff/` / `CoverageProgramDiff/` / `SurfaceCheck/` / `IntervalDiff/` | 7つの実行ファイル（`lakefile.lean` の `lean_exe`）。6つの入口と `intervalDiff` | |
| `FormalCore/` / `FormalPlan/` / `FormalSuite/` | 全比較の道具（`formalPlan`・`formalSuite`）と、その共有の土台（厳密な JSON、ハッシュ、プロセス管理、内容アドレスの保管所） | 07-03「Differential testing」 |
| `scripts/check/fixtures/` | 承認済みの表層の期待値と証拠の fixture | 07-03「Recording and citing results」 |

定義の名前は 01-12 の規則の名前に対応させる（規則 `E-Return` は構成子 `Step.E_Return`、規則 `C-Sub` は `HasTypeCQ.C_Sub`、規則 `K-Let` は `ContTy.K_Let`）。

## レビュー

レビューでは、定義が変更の理由と 01-12 の規則の意図と一致すること、英語版 01-12 の写しが定義と一致すること、定理の言明が 01-12 の性質と一致すること、仮定が 07-04 に挙げたものに限られることを確かめる。証明の本体は、`formalPlan check-build` を通ればレビューしない（07-04「Review and handling of discovered errors」）。

## ライセンス

[Apache License, Version 2.0](LICENSE-APACHE) または [MIT License](LICENSE-MIT) のいずれかを選べる条件でライセンスされる（`MIT OR Apache-2.0`）。

Copyright (c) 2026 tecogonaz and Benitoite contributors
