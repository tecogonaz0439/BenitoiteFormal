#!/usr/bin/env python3
"""形式化の比較の入口・交換・結果の再読を検査する。"""

import ast
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


def fixture_roots(temporary):
    work = Path(temporary).resolve()
    processor, formal = work / 'Benitoite', work / 'BenitoiteFormal'
    manifest = processor / 'crates/benitoite-cli/Cargo.toml'
    manifest.parent.mkdir(parents=True)
    manifest.touch()
    formal.mkdir()
    return processor, formal


def execute(arguments, cwd, env=None):
    return subprocess.run(arguments, cwd=cwd, env=env, text=True, capture_output=True)


class FormalPolicyTests(unittest.TestCase):
    def test_fixed_inputs_are_in_their_repository(self):
        from formal_interval import range_source_paths
        from repo_roots import resolve_roots

        repos = resolve_roots()
        exchange = 'crates/benitoite-cli/tests/desugar_export'
        kept = repos.processor / exchange
        moved = repos.formal / 'exchange/desugar_export'
        fixed = range_source_paths()
        self.assertEqual(fixed, dict(source_expected=kept / 'range-sources/expected.json',
                                     report_expected=moved / 'range-sources/report-expected.json',
                                     report_inputs=kept / 'range-sources/report-inputs',
                                     budget_expected=kept / 'range-budget/expected.json'))

        # 分離のときに旧 formal/ から移した範囲と、後から個別に移したファイルを確かめる。
        formal_dirs = ('Benitoite', 'tests', 'SurfaceCheck', 'BuiltinCheck', 'CoverageDiff',
                       'CoverageProgramDiff', 'DesugarDiff', 'IntervalDiff')
        formal_files = ('Benitoite.lean', 'README.md', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain',
                        'scripts/check-formal.sh', 'scripts/check-formal-worker.sh',
                        *(f'scripts/check/{name}' for name in (
                            'formal_plan.py', 'formal_interval.py', 'interval_artifacts.py', 'formal_axioms.awk',
                            'formal_proof_compare.py', 'at_mutations.py', 'generate-budget.py', 'test_formal_policy.py',
                            'fixtures/formal-fragment-rejections.json', 'fixtures/formal-surface-approval.md',
                            'fixtures/formal-surface-expectations.json', 'fixtures/proof-queries-v5.json',
                            'fixtures/proof-responses-v5.json', 'fixtures/proof-queries-index-v1.json')),
                        *(f'exchange/desugar_export/{name}' for name in (
                            'check_at.py', 'check_batch3.py', 'check_failure.py', 'check_named.py',
                            'exchange-manifest.json', 'interval/check-manifest.py', 'interval/prepare-range.py',
                            'interval/surface_keys.py', 'interval/README.md', 'interval/range-expectations.json',
                            'batch3/manifest.json', 'range-sources/report-expected.json')))
        processor_dirs = ('crates/benitoite-cli/testdata', *(f'{exchange}/{name}' for name in (
            'at-entry', 'entry-acceptance', 'range-sources/report-inputs', 'range-sources/contract-counterparts')))
        processor_files = tuple(f'{exchange}/{name}' for name in (
            'refinement-cases.json', 'scope-tables-expected.json', 'routing-manifest.json',
            'range-sources/expected.json', 'range-budget/expected.json', 'range-sources/contract-counterparts/expected.json'))
        for root, directories, files in ((repos.formal, formal_dirs, formal_files),
                                         (repos.processor, processor_dirs, processor_files)):
            paths = subprocess.check_output(['git', 'ls-files', '--cached', '-z', '--', *directories], cwd=root)
            tracked = {os.fsdecode(path) for path in paths.split(b'\0') if path}
            for directory in directories:
                self.assertTrue(any(path.startswith(directory + '/') for path in tracked),
                                f'{root.name}/{directory}: no tracked inputs')
            missing = [path for path in sorted(tracked.union(files)) if not (root / path).is_file()]
            self.assertEqual(missing, [], f'{root.name}: missing fixed inputs')

        handoff = json.loads(fixed['report_expected'].read_bytes())
        for case in handoff['cases']:
            source = fixed['report_inputs'] / Path(case['file']).name
            self.assertTrue(source.is_file(), str(source))

    def test_real_proof_exchange_documents_pass_plan_versions(self):
        import formal_plan

        # Lean が書いた実物の照会・応答・索引を、計画の版の照合に通す。
        # 照会と応答は版 3、索引の包みは版 1 のままである。
        config = {"exchangeVersions": dict(formal_plan._DOCUMENT_VERSIONS)}
        fixtures = ROOT / 'scripts/check/fixtures'
        queries = fixtures / 'proof-queries-v5.json'
        responses = fixtures / 'proof-responses-v5.json'
        index = fixtures / 'proof-queries-index-v1.json'
        formal_plan._exchange_version(queries, 'proofQueries', config)
        formal_plan._exchange_version(responses, 'proofResponses', config)
        self.assertTrue(formal_plan._index(index))
        for role, fixture in (('proofQueries', queries), ('proofResponses', responses)):
            document = json.loads(fixture.read_bytes())
            document['version'] = 1
            with self.assertRaises(ValueError):
                formal_plan._exchange_version(fixture, role, config, document)

    def test_diagnostics_redact_both_repository_paths(self):
        from unittest.mock import patch
        import repo_roots

        # 根の一方が他方の接頭辞になっても、置換後にリポジトリ名の一部が残らない。
        with tempfile.TemporaryDirectory(prefix='benitoite-redact-') as temporary:
            processor, formal = fixture_roots(temporary)
            with patch.object(repo_roots, 'formal_root', return_value=formal), patch.dict(
                    os.environ, BENITOITE_REPO=str(processor)):
                log = f'{formal}/source.bnt\n{processor}/target/report.json'
                self.assertEqual(repo_roots.redact_repository_paths(log),
                                 '<formal>/source.bnt\n<wt>/target/report.json')
                self.assertEqual(repo_roots.redact_repository_paths(log, processor_marker='<repo>'),
                                 '<formal>/source.bnt\n<repo>/target/report.json')

    def test_formal_entries_and_failure_propagation(self):
        import formal_plan

        # 部分入口の下で外部の道具を代え、実行・失敗・未到達の報告を読む。
        with tempfile.TemporaryDirectory(prefix='benitoite-formal-parts-') as temporary:
            root, formal = fixture_roots(temporary)
            (formal / 'scripts/check').mkdir(parents=True)
            shutil.copy2(ROOT / 'scripts/check-formal.sh', formal / 'scripts/check-formal.sh')
            for helper in ('formal_axioms.awk', 'formal_plan.py', 'formal_interval.py',
                           'interval_artifacts.py', 'repo_roots.py'):
                shutil.copy2(ROOT / 'scripts/check' / helper, formal / 'scripts/check' / helper)
            tests = formal / 'tests'
            tests.mkdir(parents=True)
            (formal / 'lean-toolchain').write_text('fixture\n')
            external = root / 'external'
            external.mkdir()
            log = root / 'commands.jsonl'
            head = 'a' * 40
            env = dict(os.environ, PATH=str(external) + os.pathsep + os.environ['PATH'], BENITOITE_REPO=str(root),
                       POLICY_LOG=str(log), POLICY_GIT_HEAD=head,
                       POLICY_LEAN_TOOLS=' '.join(formal_plan._LEAN_EXECUTABLES))
            env.pop('BENITOITE_FORMAL_PLAN', None)
            env.pop('CARGO_TARGET_DIR', None)

            tool_source = '''
import json, os, sys
from pathlib import Path
name, *args = sys.argv
name = Path(name).name
if name == 'git':
    assert Path.cwd() == Path(os.environ['BENITOITE_REPO']).with_name('BenitoiteFormal')
    if args[0] == 'rev-parse':
        print(os.environ['POLICY_GIT_HEAD'])
    sys.exit(0)
if name == 'lean':
    print('Lean (version 4.34.1, local-target, commit 123abc, Release)')
    sys.exit(0)
if name == 'rustc':
    print('fixture Rust')
    sys.exit(0)
with Path(os.environ['POLICY_LOG']).open('a') as stream:
    stream.write(json.dumps([name, *args]) + '\\n')
if name == 'lake' and args == ['build']:
    if os.environ.get('POLICY_FAIL') == 'build':
        sys.exit(7)
    if os.environ.get('POLICY_STOP'):
        Path(os.environ['POLICY_STOP']).write_text('')
    # 既定のターゲットは七つの実行ファイルを作る（lakefile.toml）。
    for tool in os.environ['POLICY_LEAN_TOOLS'].split():
        built = Path('.lake/build/bin') / tool
        built.parent.mkdir(parents=True, exist_ok=True)
        built.write_text(os.environ.get('POLICY_LEAN_BIN', 'fixture') + tool)
    print('Build completed successfully (8 jobs).')
elif name == 'lake' and args[-1] == 'tests/refinement_type_audit.lean':
    assert os.environ['BENITOITE_TYPE_AUDIT_AXIOMS_ONLY'] == '1'
    print(os.environ['POLICY_AXIOM_REPORT'])
elif name == 'lake' and args[-1] in ('tests/CertificateScan.lean', 'tests/RecordProjection.lean'):
    print(os.environ.get('POLICY_LOCAL_AXIOM_REPORT', "'fixture' does not depend on any axioms"))
elif name == 'cargo':
    processor = Path(os.environ['BENITOITE_REPO'])
    assert processor == Path.cwd() and processor.name == 'Benitoite'
    assert Path(os.environ['CARGO_TARGET_DIR']) == processor / 'target/formal-exchange'
    if os.environ.get('POLICY_FAIL') in ('build', 'cargo'):
        sys.exit(17)
    print('test result: ok. 2 passed; 0 failed;')
else:
    raise AssertionError((name, args))
'''
            for name in ('git', 'lean', 'lake', 'cargo', 'rustc'):
                path = external / name
                path.write_text('#!' + sys.executable + '\n' + tool_source)
                path.chmod(0o755)
            toolchain = formal / 'lean-toolchain'
            def ref(path, name=None):
                return dict(path=path.name if name is None else name, bytes=path.stat().st_size,
                            sha256=hashlib.sha256(path.read_bytes()).hexdigest())
            src = root / 'bundle'
            src.mkdir()
            fixture = src / 'fixture.json'
            fixture.write_text('{}\n')
            stages = ('lean-build', 'refinement-axioms', 'check-axioms', 'proof-rust-test',
                      'certificate-scan-axioms', 'record-projection-axioms')
            def unit(stage, deps):
                return dict(id=f'{stage}-0000', stage=stage, first=0, last=1,
                            keys=[dict(group='stage', input=stage)], rowKeys=[], expected=[], dependsOn=list(deps))
            plan = dict(version=1, profile='local', base=head, head=head, artifacts=[ref(fixture)],
                        source=dict(changedPaths=[], diffSha256=hashlib.sha256(b'').hexdigest(), untracked=[]),
                        config=dict(cargoFeatures=['formal-exchange'], leanArgs=['-M', '12288'], seed=0,
                                    exchangeVersions={'corpus': 29, 'table': 10, 'coverage': 8,
                                                      'coverage-program': 9, 'proofQueries': 5, 'proofResponses': 5},
                                    proofSteps=dict(value=100000, source='fixture'),
                                    proofExchange=dict(maxRounds=2, proofMultiplier=10, source='fixture'),
                                    timeoutSeconds=formal_plan._TIMEOUTS,
                                    memoryLimits=formal_plan._MEMORY_LIMITS),
                        tools=[dict(name='lean-toolchain', version='fixture', sha256=ref(toolchain)['sha256']),
                               *(dict(name=name, version='Lean (version 4.34.1, local-target, commit 123abc, Release)',
                                      sha256=ref(external/'lean')['sha256'])
                                 for name in ('lean', 'lake', 'awk', 'cargo', *formal_plan._LEAN_EXECUTABLES))],
                        units=[unit(stage, ('refinement-axioms-0000',) if stage == 'check-axioms' else
                                    ('lean-build-0000',) if stage in ('refinement-axioms', 'certificate-scan-axioms',
                                                                      'record-projection-axioms') else ())
                               for stage in stages])
            path = root / 'draft.json'
            path.write_text(json.dumps(plan))
            shell = ['bash', str(formal / 'scripts/check-formal.sh')]
            missing = execute(shell, root, env)
            self.assertEqual(missing.returncode, 2)
            self.assertIn('full execution plan is missing', missing.stderr)
            self.assertFalse(log.exists())
            prepared = root / 'prepared'
            result = execute([*shell, 'prepare', '--plan', str(path), '--output', str(prepared)], root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            frozen, bundle = prepared / 'execution-plan.json', prepared / 'bundle'
            def run(stage, attempts, environment):
                identifier = f'{stage}-0000'
                dest = attempts / identifier
                result = execute([*shell, 'run', '--plan', str(frozen), '--input', str(bundle), '--part', identifier,
                                  '--output', str(dest)], root, environment)
                self.assertTrue((dest / 'part.json').is_file(), result.stdout + result.stderr)
                return result, json.loads((dest / 'part.json').read_text())

            positive = root / 'passed'
            scan = 'Benitoite axiom scan: 12 constants; axioms: [Classical.choice, Quot.sound, propext]'
            named = "'fixture' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
            env['POLICY_AXIOM_REPORT'] = f'{scan}\n{named}'
            for stage in stages:
                result, part = run(stage, positive, env)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(len(part['commandExits']), 1)
                # Lake・Cargo・awk には上限を付けない。Linux では専用の scope がないので値を補わず、
                # macOS では wait4 の値を残す（設計書 07-03「Recording and citing results」）。
                self.assertIsNone(part['environment']['memoryLimitBytes'])
                peak = part['environment']['peakRssBytes']
                if sys.platform.startswith('linux'):
                    self.assertIsNone(peak)
                else:
                    self.assertIsInstance(peak, int)
                    self.assertGreater(peak, 0)
            merged = root / 'merged'
            result = execute([*shell, 'merge', '--plan', str(frozen), '--input', str(bundle), '--results',
                              str(positive), '--output', str(merged)], root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual({p.name for p in (merged/'manifests').iterdir()},
                             {'coverage.json', 'desugar.json', 'interval.json'})
            verify = [*shell, 'verify', '--plan', str(frozen), '--output', str(merged)]
            self.assertEqual(execute(verify, root, env).returncode, 0)
            # 相対の出力先でも再読は断らない（引数のパスを入口で絶対パスにする）。
            # 入力は形式化の根、出力は処理系の根から引く。どちらも呼び出し元とは別に確かめる。
            relative_plan = os.path.relpath(frozen, formal)
            relative = execute([*shell, 'verify', '--plan', relative_plan, '--output', 'merged'],
                               external, env)
            self.assertEqual(relative.returncode, 0, relative.stderr)
            outside = execute([*shell, 'verify', '--plan', relative_plan,
                               '--output', str(formal / 'merged')], external, env)
            self.assertEqual(outside.returncode, 2, outside.stderr)
            self.assertIn('output must be inside the processor repository', outside.stderr)
            lean_build = json.loads((positive / 'lean-build-0000/part.json').read_text())
            self.assertTrue(set(formal_plan._LEAN_EXECUTABLES) <= {row['name'] for row in lean_build['toolArtifacts']})
            (merged / 'manifests/coverage.json').write_text('{}')
            self.assertEqual(execute(verify, root, env).returncode, 2)

            # 複数機の計画（版 2）。部分を走らせる機械を実行のときに選び、ビルドは機械ごとに置く。
            dist_stages = ('lean-build', 'refinement-axioms', 'check-axioms', 'certificate-scan-axioms',
                           'proof-rust-test')
            distributed = dict(plan, version=2, distributed=True,
                               units=[unit(stage, ('refinement-axioms-0000',) if stage == 'check-axioms' else ())
                                      for stage in dist_stages],
                               tools=[*plan['tools'], dict(name='rustc', version='fixture Rust',
                                                           sha256=ref(external/'rustc')['sha256'])])
            dist_plan = root/'distributed.json'
            dist_plan.write_text(json.dumps(distributed))
            pack = root/'pack'
            result = execute([*shell, 'pack-worker', '--plan', str(dist_plan), '--input', str(bundle),
                              '--stage', 'refinement-axioms', '--part', 'check-axioms-0000', '--output', str(pack)],
                             root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(list((pack/'bundle').iterdir()), [])

            def run_worker(machine, output, *parts, environment=env, jobs='2'):
                return execute([*shell, 'run-worker', '--plan', str(pack/'execution-plan.json'),
                                '--input', str(pack/'bundle'), '--machine', machine, '--jobs', jobs,
                                '--output', str(output), *(arg for part in parts for arg in ('--part', part))],
                               root, environment)

            def refused(result, message):
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn(message, result.stderr)

            # 止めの印: 走っている部分の終わりを待ち、起動しなかった部分を記して終了 1 で終わる。
            alpha = root/'out-alpha'
            stopped = run_worker('alpha', alpha, 'refinement-axioms-0000', 'check-axioms-0000', jobs='1',
                                 environment=dict(env, POLICY_STOP=str(alpha/'stop')))
            self.assertEqual(stopped.returncode, 1, stopped.stderr)
            exits = json.loads((alpha/'worker-alpha-exits.json').read_text())
            self.assertEqual({key for key, row in exits.items() if row.get('notStarted')},
                             {'refinement-axioms-0000', 'check-axioms-0000'})
            self.assertEqual(exits['lean-build-0000']['code'], 0)
            self.assertTrue((alpha/'machines/alpha/lean-build-0000/part.json').is_file())
            refused(run_worker('alpha', alpha, 'refinement-axioms-0000'), 'remove the stop marker')
            (alpha/'stop').unlink()
            # 同じ出力先を二つの run-worker が同時に使わないよう、錠を排他で作る。錠は終わると消える。
            self.assertFalse((alpha/formal_plan._WORKER_LOCK).exists())
            (alpha/formal_plan._WORKER_LOCK).write_text('{"pid": 1, "host": "fixture"}\n')
            refused(run_worker('alpha', alpha, 'refinement-axioms-0000'), 'another run-worker uses this output')
            (alpha/formal_plan._WORKER_LOCK).unlink()
            # 同じ機械の二度目の起動は済んだビルドを読み直して使い、Lean のビルドを繰り返さない。
            log.unlink()
            result = run_worker('alpha', alpha, 'refinement-axioms-0000', 'check-axioms-0000')
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertNotIn(['lake', 'build'], [json.loads(line) for line in log.read_text().splitlines()])
            self.assertFalse((alpha/formal_plan._WORKER_LOCK).exists())
            exits = json.loads((alpha/'worker-alpha-exits.json').read_text())
            self.assertTrue(exits['lean-build-0000'].get('existing'))
            self.assertEqual(exits['check-axioms-0000']['code'], 0)
            beta = root/'out-beta'
            result = run_worker('beta', beta, 'certificate-scan-axioms-0000')
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue((beta/'machines/beta/lean-build-0000/part.json').is_file())
            # 済んだビルドの再確認: 別の機械の名前・別の node・失敗したビルドは使わずに断る。
            zeta = root/'out-zeta'
            (zeta/'machines/zeta').mkdir(parents=True)
            shutil.copytree(alpha/'machines/alpha/lean-build-0000', zeta/'machines/zeta/lean-build-0000')
            refused(run_worker('zeta', zeta, 'proof-rust-test-0000'), 'existing build belongs to another machine')
            moved_build = zeta/'machines/zeta/lean-build-0000/part.json'
            build_part = json.loads(moved_build.read_text())
            build_part['environment'].update(worker='zeta', node='other-host')
            moved_build.write_text(json.dumps(build_part))
            refused(run_worker('zeta', zeta, 'proof-rust-test-0000'), 'existing build belongs to another machine or node')
            eps = root/'out-eps'
            self.assertEqual(run_worker('eps', eps, 'proof-rust-test-0000',
                                        environment=dict(env, POLICY_FAIL='build')).returncode, 1)
            refused(run_worker('eps', eps, 'certificate-scan-axioms-0000'), 'existing build did not pass')
            failed_build = root/'failed-eps'/'lean-build-0000'
            failed_build.parent.mkdir()
            shutil.move(eps/'machines/eps/lean-build-0000', failed_build)
            # gamma で失敗した部分を出力先の外へ移し、delta で走らせ直す。
            gamma = root/'out-gamma'
            failed = run_worker('gamma', gamma, 'proof-rust-test-0000', environment=dict(env, POLICY_FAIL='cargo'))
            self.assertEqual(failed.returncode, 1, failed.stderr)
            store = root/'store'
            collect = [*shell, 'collect', '--plan', str(dist_plan), '--output']
            refused(execute([*collect, str(root/'store-refused'), '--source', str(gamma)], root, env), 'failed part')
            moved = root/'failed-gamma'/'proof-rust-test-0000'
            moved.parent.mkdir()
            shutil.move(gamma/'proof-rust-test-0000', moved)
            delta = root/'out-delta'
            result = run_worker('delta', delta, 'proof-rust-test-0000')
            self.assertEqual(result.returncode, 0, result.stderr)

            def rewrite(path, change):
                part = json.loads(path.read_text())
                change(part)
                path.write_text(json.dumps(part))

            def relink(part_dir, dependency, dependency_root):
                """依存の部分を書き換えた後、dependencies.json と部分の資料の一覧を合わせる。"""
                record = part_dir/'dependencies.json'
                rows = json.loads(record.read_text())
                for row in rows:
                    if row['id'] == dependency:
                        row['artifact'] = formal_plan._reference(dependency_root, dependency_root/dependency/'part.json')
                record.write_text(json.dumps(rows))
                rewrite(part_dir/'part.json', lambda part: part.update(artifacts=[
                    formal_plan._reference(part_dir, record) if row['path'] == 'dependencies.json' else row
                    for row in part['artifacts']]))

            # delta を OS と CPU の違う機械と見立てる。OS・CPU は記録だけで照合しない。
            remote_os = 'Linux' if platform.system() == 'Darwin' else 'Darwin'
            foreign = dict(platform=remote_os, architecture='fixture-arch',
                           leanVersion='Lean (version 4.34.1, other-target, commit 123abc, Release)')
            rewrite(delta/'machines/delta/lean-build-0000/part.json',
                    lambda part: part['environment'].update(foreign))
            relink(delta/'proof-rust-test-0000', 'lean-build-0000', delta/'machines/delta')
            rewrite(delta/'proof-rust-test-0000/part.json', lambda part: (
                part['environment'].update(foreign), part['toolArtifacts'][0].update(sha256='b' * 64)))
            # 同じ名前の部分の中身が違えば、重ねずに断る。
            twin = root/'out-beta-twin'
            shutil.copytree(beta, twin)
            changed_log = twin/'certificate-scan-axioms-0000'/'command-0000.log'
            changed_log.write_text(changed_log.read_text() + 'changed\n')
            refused(execute([*collect, str(root/'store-refused'), '--source', str(beta), '--source', str(twin)],
                            root, env), 'two sources hold different contents')
            # 走っている（または錠の残った）出力先は集めない。
            (beta/formal_plan._WORKER_LOCK).write_text('{}\n')
            refused(execute([*collect, str(root/'store-refused'), '--source', str(beta)], root, env),
                    'run-worker is still running')
            (beta/formal_plan._WORKER_LOCK).unlink()
            # 置き場の中で run-worker が走っている間（錠がある間）も重ねない。
            locked_store = root/'store-locked'
            locked_store.mkdir()
            (locked_store/formal_plan._WORKER_LOCK).write_text('{}\n')
            refused(execute([*collect, str(locked_store), '--source', str(beta)], root, env),
                    'run-worker is still running')
            self.assertEqual(sorted(path.name for path in locked_store.iterdir()), [formal_plan._WORKER_LOCK])
            sources = ['--source', str(alpha), '--source', str(beta), '--source', str(delta)]
            attempt = ['--attempt', f'proof-rust-test-0000={moved}', '--cause', 'cargo exited 17',
                       '--fix', 'ran again on delta']
            # 照合を通らない試行・鍵の形・採る部分の欠け・別の機械のビルドの試行は、置き場を変えずに断る。
            tampered_attempt = root/'failed-tampered'/'proof-rust-test-0000'
            shutil.copytree(moved, tampered_attempt)
            attempt_log = sorted(tampered_attempt.glob('*.log'))[0]
            attempt_log.write_text(attempt_log.read_text() + 'tampered\n')
            for arguments, message in (
                ([*sources, '--attempt', f'proof-rust-test-0000={tampered_attempt}', '--cause', 'c', '--fix', 'f'],
                 'artifact size or SHA-256 differs'),
                ([*sources, '--attempt', f'delta/proof-rust-test-0000={moved}', '--cause', 'c', '--fix', 'f'],
                 'a build attempt is MACHINE/ID'),
                ([*sources, '--attempt', f'lean-build-0000={failed_build}', '--cause', 'c', '--fix', 'f'],
                 'a build attempt is MACHINE/ID'),
                (['--source', str(alpha), *attempt], 'adopted passed part is missing'),
                ([*sources, '--attempt', f'alpha/lean-build-0000={failed_build}', '--cause', 'lake exited 7',
                  '--fix', 'f'], 'the failed build attempt belongs to another machine'),
                ([*sources, *attempt, '--attempt', 'proof-rust-test-0000'], 'each --attempt needs one --cause'),
            ):
                with self.subTest(collect=message):
                    unchanged = root/'store-unchanged'
                    refused(execute([*collect, str(unchanged), *arguments], root, env), message)
                    self.assertFalse(unchanged.exists())
            result = execute([*collect, str(store), *sources, *attempt], root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            # 同じ出力先を重ね直しても、中身が同じなら一つにまとめる。二つ目の連鎖は作らない。
            result = execute([*collect, str(store), '--source', str(alpha)], root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            listing = sorted(path.relative_to(store).as_posix() for path in store.rglob('*'))
            refused(execute([*collect, str(store), '--source', str(twin)], root, env),
                    'the store holds different contents')
            refused(execute([*collect, str(store), *attempt], root, env), 'already records an attempt chain')
            self.assertEqual(sorted(path.relative_to(store).as_posix() for path in store.rglob('*')), listing)
            merge = [*shell, 'merge', '--plan', str(dist_plan), '--input', str(bundle), '--results']
            good = root/'mixed-os'
            result = execute([*merge, str(store), '--output', str(good)], root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            result = execute([*shell, 'verify', '--plan', os.path.relpath(dist_plan, formal),
                              '--output', 'mixed-os'], external, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            merged = {(row.get('machine'), row['id']): row for row in json.loads((good/'results.json').read_text())['parts']}
            self.assertIn(('alpha', 'lean-build-0000'), merged)
            self.assertIn(('beta', 'lean-build-0000'), merged)
            chain = merged['delta', 'proof-rust-test-0000']['attempts']
            self.assertEqual([row['outcome'] for row in chain], ['failed', 'passed'])
            self.assertEqual(chain[0]['cause'], 'cargo exited 17')

            def tampered(change):
                bad = root/'bad-store'
                for directory in (bad, root/'bad-merged'):
                    if directory.exists():
                        shutil.rmtree(directory)
                shutil.copytree(store, bad)
                change(bad)
                return execute([*merge, str(bad), '--output', str(root/'bad-merged')], root, env)

            def part_change(relative, change):
                return lambda bad: rewrite(bad/relative/'part.json', change)

            def environment_change(relative, field, value):
                def change(part):
                    if value is None:
                        del part['environment'][field]
                    else:
                        part['environment'][field] = value
                return part_change(relative, change)

            def other_machine_dependency(bad):
                # 依存の記録を、同じ ID の別の機械（beta）のビルドに向ける。
                relink(bad/'refinement-axioms-0000', 'lean-build-0000', bad/'machines/beta')

            for change, expected_error in (
                (environment_change('refinement-axioms-0000', 'worker', 'gamma'),
                 'build lean-build-0000 is missing on machine gamma'),
                (environment_change('certificate-scan-axioms-0000', 'node', 'elsewhere'),
                 'machine beta ran on another node'),
                (environment_change('certificate-scan-axioms-0000', 'worker', 'Beta'), 'invalid machine name'),
                (environment_change('certificate-scan-axioms-0000', 'head', 'c' * 40), 'part HEAD differs'),
                (environment_change('certificate-scan-axioms-0000', 'leanVersion',
                                    'Lean (version 4.34.1, other-target, commit ff00ff, Release)'),
                 'Lean version differs'),
                (environment_change('certificate-scan-axioms-0000', 'rustcVersion', 'fixture Rust with another commit'),
                 'Rust version differs'),
                (environment_change('certificate-scan-axioms-0000', 'node', None), 'environment: invalid fields'),
                (part_change('refinement-axioms-0000', lambda part: part['toolArtifacts'][0].update(sha256='e' * 64)),
                 'lake executable SHA-256 changed on machine alpha'),
                (part_change('refinement-axioms-0000', lambda part: part['toolArtifacts'][0].pop('sha256')),
                 'tool: invalid fields'),
                (environment_change('proof-rust-test-0000', 'platform', 'Other'),
                 'adopted part differs from collect.json'),
                (other_machine_dependency, 'dependency attempt differs'),
                (lambda bad: shutil.move(bad/'check-axioms-0000', bad/'misplaced'), 'misplaced part result'),
                (lambda bad: (shutil.rmtree(bad/'check-axioms-0000'),
                              shutil.copytree(bad/'refinement-axioms-0000', bad/'check-axioms-0000')),
                 'part ID differs from its directory'),
                (lambda bad: shutil.copytree(bad/'failed', bad/'failed-copy') and
                 shutil.move(bad/'failed-copy', bad/'failed'/'extra'), 'failed attempts not in collect.json'),
            ):
                with self.subTest(error=expected_error):
                    refused(tampered(change), expected_error)

            failed = root / 'failed'
            for stage, code in (('lean-build', 7), ('refinement-axioms', None),
                                ('check-axioms', None), ('proof-rust-test', 17)):
                result, part = run(stage, failed, dict(env, POLICY_FAIL='build'))
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertEqual([row['exit']['code'] for row in part['commandExits']],
                                 [] if code is None else [code])
            for number, (report, message) in enumerate((
                ("'fixture' depends on axioms: [propext,\n Lean.ofReduceBool]", 'unexpected axiom Lean.ofReduceBool'),
                ("'fixture' depends on axioms: [sorryAx]", 'unexpected axiom sorryAx'),
                ("warning: declaration uses 'sorry'", 'declaration uses sorry'),
                ("'fixture' depends on axioms: [propext,", 'unterminated axiom list'),
                ('', 'no axiom reports'),
                (named, 'missing Benitoite axiom scan summary'),
                (f'{scan.replace("12 constants", "0 constants")}\n{named}', 'malformed Benitoite axiom scan summary'),
                (f'{scan.replace("propext", "Lean.ofReduceBool")}\n{named}', 'unexpected axiom Lean.ofReduceBool'),
            )):
                with self.subTest(audit=report):
                    rejected = root / f'audit-{number}'
                    case = dict(env, POLICY_AXIOM_REPORT=report)
                    for stage in stages[:2]:
                        self.assertEqual(run(stage, rejected, case)[0].returncode, 0)
                    result, part = run('check-axioms', rejected, case)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn(message, (rejected / 'check-axioms-0000/command-0000.log').read_text())
                    self.assertEqual(len(part['commandExits']), 1)
            for stage in ('certificate-scan-axioms', 'record-projection-axioms'):
                with self.subTest(stage=stage):
                    rejected = root / 'local-audit'
                    if not rejected.exists():
                        self.assertEqual(run('lean-build', rejected, env)[0].returncode, 0)
                    result, part = run(stage, rejected, dict(
                        env, POLICY_LOCAL_AXIOM_REPORT="'fixture' depends on axioms: [Lean.ofReduceBool]"))
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertEqual(part['commandExits'][0]['exit']['code'], 0)
                    self.assertIn('unexpected axiom Lean.ofReduceBool',
                                  (rejected / f'{stage}-0000/stage-failure.json').read_text())

            (tests / 'interval_source_compare.py').write_text('def check_stopped_independent(a, b): assert a == b\n')
            (tests / 'test_interval_exchange.py').write_text(
                'import os\nfrom interval_source_compare import check_stopped_independent\n'
                'for _ in range(int(os.environ["POLICY_INTERVAL_CALLS"])):\n'
                '    check_stopped_independent("fixture", "fixture")\n')
            for count in (0, 1, 2):
                result = execute([*shell, '_interval', '--'], root, dict(env, POLICY_INTERVAL_CALLS=str(count)))
                self.assertEqual(result.returncode, 0 if count == 1 else 1, result.stderr)
                if count == 1:
                    self.assertIn('check_stopped_independent: 1', result.stdout)
                else:
                    self.assertIn(f'expected one stopped independent comparison, observed {count}', result.stderr)

    def test_formal_stage_reuse(self):
        import formal_plan

        # 段の再利用: 鍵の一致した段は前回の部分を写し、合成と再読で引用を照合する。
        with tempfile.TemporaryDirectory(prefix='benitoite-formal-reuse-') as temporary:
            root, formal = fixture_roots(temporary)
            (formal / 'scripts/check').mkdir(parents=True)
            shutil.copy2(ROOT / 'scripts/check-formal.sh', formal / 'scripts/check-formal.sh')
            for helper in ('formal_axioms.awk', 'formal_plan.py', 'formal_interval.py',
                           'interval_artifacts.py', 'repo_roots.py'):
                shutil.copy2(ROOT / 'scripts/check' / helper, formal / 'scripts/check' / helper)
            (formal / 'lean-toolchain').write_text('fixture\n')
            external = root / 'external'
            external.mkdir()
            log = root / 'commands.jsonl'
            tool_source = '''
import json, os, sys
from pathlib import Path
name, *args = sys.argv
name = Path(name).name
if name == 'git':
    assert Path.cwd() == Path(os.environ['BENITOITE_REPO']).with_name('BenitoiteFormal')
    if args[0] == 'rev-parse':
        print(os.environ['POLICY_GIT_HEAD'])
    elif args[0] == 'show':
        sys.stdout.write(Path(args[1].split(':', 1)[1]).read_text())
    elif args[0] == 'ls-tree':
        sys.stdout.write(os.environ.get('POLICY_TREE_' + args[-1], os.environ['POLICY_TREE']) + '\\0')
    sys.exit(0)
if name == 'lean':
    print('Lean (version 4.34.1, local-target, commit 123abc, Release)')
    sys.exit(0)
if name == 'rustc':
    print('fixture Rust')
    sys.exit(0)
with Path(os.environ['POLICY_LOG']).open('a') as stream:
    stream.write(json.dumps([name, *args]) + '\\n')
if name == 'lake' and args == ['build']:
    for tool in os.environ['POLICY_LEAN_TOOLS'].split():
        built = Path('.lake/build/bin') / tool
        built.parent.mkdir(parents=True, exist_ok=True)
        built.write_text(os.environ.get('POLICY_LEAN_BIN', 'fixture') + tool)
    print('Build completed successfully (8 jobs).')
elif name == 'lake' and args[0] == 'build':
    built = Path('.lake/build/bin') / args[1]
    built.parent.mkdir(parents=True, exist_ok=True)
    built.write_text(os.environ.get('POLICY_LEAN_BIN', 'fixture') + args[1])
    print('Build completed successfully (2 jobs).')
elif name == 'lake' and args[-1] == 'tests/refinement_type_audit.lean':
    print(os.environ['POLICY_AXIOM_REPORT'])
elif name == 'cargo':
    processor = Path(os.environ['BENITOITE_REPO'])
    assert processor == Path.cwd() and processor.name == 'Benitoite'
    assert Path(os.environ['CARGO_TARGET_DIR']) == processor / 'target/formal-exchange'
    print('test result: ok. 2 passed; 0 failed;')
else:
    raise AssertionError((name, args))
'''
            for name in ('git', 'lean', 'lake', 'cargo', 'rustc'):
                path = external / name
                path.write_text('#!' + sys.executable + '\n' + tool_source)
                path.chmod(0o755)

            def ref(path):
                return dict(path=path.name, bytes=path.stat().st_size,
                            sha256=hashlib.sha256(path.read_bytes()).hexdigest())

            source = root / 'bundle'
            source.mkdir()
            (source / 'fixture.json').write_text('{}\n')
            lean_tools = formal_plan._REUSE_LEAN_TOOLS
            stages = ('lean-build', *(f'build-{tool}' for tool in lean_tools), 'refinement-axioms', 'check-axioms',
                      'proof-rust-test')
            # 複数機の計画ではビルド以外の部分がビルドを dependsOn に書かない（段の道具から求める）。
            deps = {'check-axioms': ['refinement-axioms-0000'],
                    **{f'build-{tool}': ['lean-build-0000'] for tool in lean_tools}}
            units = [dict(id=f'{stage}-0000', stage=stage, first=0, last=1, keys=[dict(group='stage', input=stage)],
                          rowKeys=[], expected=[], dependsOn=deps.get(stage, [])) for stage in stages]
            version = 'Lean (version 4.34.1, local-target, commit 123abc, Release)'
            plan = dict(version=2, distributed=True, profile='local', base='a' * 40, head='a' * 40,
                        artifacts=[ref(source / 'fixture.json')],
                        source=dict(changedPaths=[], diffSha256=hashlib.sha256(b'').hexdigest(), untracked=[]),
                        config=dict(cargoFeatures=['formal-exchange'], leanArgs=['-M', '12288'], seed=0,
                                    exchangeVersions={'corpus': 29, 'table': 10, 'coverage': 8,
                                                      'coverage-program': 9, 'proofQueries': 5, 'proofResponses': 5},
                                    proofSteps=dict(value=100000, source='fixture'),
                                    proofExchange=dict(maxRounds=2, proofMultiplier=10, source='fixture'),
                                    timeoutSeconds=formal_plan._TIMEOUTS,
                                    memoryLimits=formal_plan._MEMORY_LIMITS),
                        tools=[dict(name='lean-toolchain', version='fixture', sha256='b' * 64),
                               dict(name='rustc', version='fixture Rust', sha256='c' * 64),
                               *(dict(name=name, version=version, sha256='c' * 64)
                                 for name in ('lean', 'lake', 'awk', 'cargo', *lean_tools))],
                        units=units)
            every = [arg for unit in units for arg in ('--part', unit['id'])]
            shell = ['bash', str(formal / 'scripts/check-formal.sh')]
            tree = '100644 blob ' + '1' * 40 + '\tFixture.lean'
            scan = 'Benitoite axiom scan: 12 constants; axioms: [propext]'
            base = dict(os.environ, PATH=str(external) + os.pathsep + os.environ['PATH'], BENITOITE_REPO=str(root), POLICY_LOG=str(log),
                        POLICY_TREE=tree, POLICY_AXIOM_REPORT=f"{scan}\n'fixture' depends on axioms: [propext]",
                        POLICY_LEAN_TOOLS=' '.join(lean_tools))
            base.pop('BENITOITE_FORMAL_PLAN', None)
            base.pop('BENITOITE_FORMAL_LAKE_WRAPPER', None)
            base.pop('CARGO_TARGET_DIR', None)

            def prepared(name, head):
                draft = root / f'{name}.json'
                draft.write_text(json.dumps(dict(plan, head=head)))
                output = root / f'{name}-prepared'
                result = execute([*shell, 'prepare', '--plan', str(draft), '--output', str(output)], root,
                                 dict(base, POLICY_GIT_HEAD=head))
                self.assertEqual(result.returncode, 0, result.stderr)
                return output / 'execution-plan.json', output / 'bundle', dict(base, POLICY_GIT_HEAD=head)

            def run_worker(frozen, bundle, env, output, *extra, parts=every):
                return execute([*shell, 'run-worker', '--plan', str(frozen), '--input', str(bundle), '--machine',
                                'local', '--jobs', '1', '--output', str(output), *parts, *extra], root, env)

            previous, previous_bundle, previous_env = prepared('previous', 'a' * 40)
            results = root / 'previous-results'
            result = run_worker(previous, previous_bundle, previous_env, results)
            self.assertEqual(result.returncode, 0, result.stderr)
            failed = root / 'failed-results'
            bad = dict(previous_env, POLICY_AXIOM_REPORT=f"{scan}\n'fixture' depends on axioms: [sorryAx]")
            self.assertEqual(run_worker(previous, previous_bundle, bad, failed).returncode, 1)
            current, bundle, env = prepared('current', 'b' * 40)

            def reuse_plan(output, results_root, environment):
                result = execute([*shell, 'reuse-plan', '--plan', str(current), '--input', str(bundle),
                                  '--previous-plan', str(previous), '--previous-results', str(results_root),
                                  '--output', str(output)], root, environment)
                self.assertEqual(result.returncode, 0, result.stderr)
                return json.loads((output / 'reuse.json').read_text())

            reuse = root / 'reuse'
            document = reuse_plan(reuse, results, env)
            self.assertEqual([row['unit'] for row in document['units']], ['refinement-axioms-0000', 'check-axioms-0000'])
            self.assertEqual({row['unit'] for row in document['rerun']['units']}, set())
            changed = reuse_plan(root / 'reuse-tree', results,
                                 {**env, 'POLICY_TREE_' + 'b' * 40: tree.replace('1' * 40, '2' * 40)})
            self.assertEqual(changed['units'], [])
            self.assertEqual({row['reason'] for row in changed['rerun']['units']}, {'key differs: repository'})
            closure = reuse_plan(root / 'reuse-failed', failed, env)
            self.assertEqual(closure['units'], [])
            reasons = {row['unit']: row['reason'] for row in closure['rerun']['units']}
            self.assertIn('previous part failed', reasons['check-axioms-0000'])
            self.assertEqual(reasons['refinement-axioms-0000'], 'a dependency or dependent is rerun')

            # 担当の割り当て（workers）を持つ旧形式の前回の計画からは写さない。
            old_form = root / 'previous-with-workers.json'
            old_form.write_text(json.dumps(dict(json.loads(previous.read_text()), version=1, workers={})))
            refused = execute([*shell, 'reuse-plan', '--plan', str(current), '--input', str(bundle),
                               '--previous-plan', str(old_form), '--previous-results', str(results),
                               '--output', str(root / 'reuse-old-form')], root, env)
            self.assertEqual(refused.returncode, 2, refused.stderr)
            self.assertIn('version 1 worker assignment', refused.stderr)

            def rewrite(path, change):
                part = json.loads(path.read_text())
                change(part)
                path.write_text(json.dumps(part))

            def previous_copy(name, change):
                target = root / name
                shutil.copytree(results, target)
                change(target)
                return target

            def reuse_refused(results_root, message, previous_plan=previous):
                result = execute([*shell, 'reuse-plan', '--plan', str(current), '--input', str(bundle),
                                  '--previous-plan', str(previous_plan), '--previous-results', str(results_root),
                                  '--output', str(root / 'reuse-refused')], root, env)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(message, result.stderr)
                self.assertFalse((root / 'reuse-refused').exists())

            # 前回のビルドの置き場所と機械の名前、単機と複数機の計画の種類の違いを断る。
            reuse_refused(previous_copy('previous-misplaced', lambda target: shutil.move(
                target / 'machines/local/build-surfaceCheck-0000', target / 'build-surfaceCheck-0000')),
                'previous builds must be at')
            reuse_refused(previous_copy('previous-renamed', lambda target: shutil.move(
                target / 'machines/local', target / 'machines/other')),
                'previous build ran on another machine than its directory')
            single = root / 'previous-single.json'
            single.write_text(json.dumps({key: value for key, value in dict(
                json.loads(previous.read_text()), version=1).items() if key != 'distributed'}))
            reuse_refused(results, 'differ in kind', single)

            def other_machine(target):
                # 別の機械 other に、実行ファイルの SHA-256 の違う前回のビルドを置く。
                for build in sorted((target / 'machines/local').iterdir()):
                    copied = target / 'machines/other' / build.name
                    shutil.copytree(build, copied)
                    rewrite(copied / 'part.json', lambda part: (part['environment'].update(worker='other'), [
                        row.update(sha256='0' * 64) for row in part['toolArtifacts'] if row['name'] in lean_tools]))

            # Lean の七つは、写す段の前回の部分と同じ機械の名前のビルドから選ぶ。
            two = reuse_plan(root / 'reuse-two-machines', previous_copy('previous-two-machines', other_machine), env)
            self.assertEqual([row['components'] for row in two['units']],
                             [row['components'] for row in document['units']])

            def stale_record(target):
                # 前回の部分の依存の記録が、置き場のビルドの部分と違う SHA-256 を指す。
                part_dir = target / 'refinement-axioms-0000'
                record = part_dir / 'dependencies.json'
                rows = json.loads(record.read_text())
                for row in rows:
                    if row['id'] == 'lean-build-0000':
                        row['artifact']['sha256'] = '0' * 64
                record.write_text(json.dumps(rows))
                rewrite(part_dir / 'part.json', lambda part: part.update(artifacts=[
                    formal_plan._reference(part_dir, record) if row['path'] == 'dependencies.json' else row
                    for row in part['artifacts']]))

            stale = reuse_plan(root / 'reuse-stale-record', previous_copy('previous-stale-record', stale_record), env)
            self.assertEqual(stale['units'], [])
            self.assertEqual({row['unit']: row['reason'] for row in stale['rerun']['units']}['refinement-axioms-0000'],
                             'previous builds differ from the dependency record: lean-build-0000')

            pack = root / 'pack'
            result = execute([*shell, 'pack-worker', '--plan', str(current), '--input', str(bundle), *every,
                              '--output', str(pack), '--reuse', str(reuse), '--previous-results', str(results)],
                             root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            log.unlink()
            attempts = root / 'current-results'
            result = run_worker(pack / 'execution-plan.json', pack / 'bundle', env, attempts, '--reuse', str(pack / 'reuse'))
            self.assertEqual(result.returncode, 0, result.stderr)
            calls = [json.loads(line) for line in log.read_text().splitlines()]
            self.assertEqual({call[0] for call in calls}, {'lake', 'cargo'})
            self.assertNotIn('tests/refinement_type_audit.lean', [call[-1] for call in calls])
            self.assertTrue((attempts / 'check-axioms-0000' / formal_plan._ADOPTION).is_file())
            merged = root / 'merged'
            result = execute([*shell, 'merge', '--plan', str(current), '--input', str(bundle), '--results', str(attempts),
                              '--output', str(merged), '--reuse', str(reuse)], root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads((merged / 'results.json').read_text())['reuse']['parts'],
                             ['refinement-axioms-0000', 'check-axioms-0000'])
            verify = [*shell, 'verify', '--plan', str(current), '--output', str(merged)]
            self.assertEqual(execute(verify, root, env).returncode, 0)

            def cited_refused(change, message):
                bad, out = root / 'current-tampered', root / 'merged-tampered'
                for directory in (bad, out):
                    if directory.exists():
                        shutil.rmtree(directory)
                shutil.copytree(attempts, bad)
                change(bad)
                result = execute([*shell, 'merge', '--plan', str(current), '--input', str(bundle), '--results',
                                  str(bad), '--output', str(out), '--reuse', str(reuse)], root, env)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(message, result.stderr)

            # 写した段は、鍵に入れた実行ファイルのビルドが写した機械にあり、SHA-256 が一致しなければならない。
            cited_refused(lambda bad: shutil.rmtree(bad / 'machines/local/build-surfaceCheck-0000'),
                          'build build-surfaceCheck-0000 is missing on machine local')
            cited_refused(lambda bad: rewrite(bad / 'machines/local/build-surfaceCheck-0000/part.json', lambda part: [
                row.update(sha256='e' * 64) for row in part['toolArtifacts'] if row['name'] == 'surfaceCheck']),
                'surfaceCheck executable SHA-256 changed on machine local')
            # 今のビルドの Lean の実行ファイルが前回と違えば、その組を写さずに走らせる。
            rebuilt = root / 'current-results-rebuilt'
            result = run_worker(pack / 'execution-plan.json', pack / 'bundle', dict(env, POLICY_LEAN_BIN='changed'),
                                rebuilt, '--reuse', str(pack / 'reuse'))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertFalse((rebuilt / 'refinement-axioms-0000' / formal_plan._ADOPTION).exists())
            fallbacks = json.loads((rebuilt / 'worker-local-reuse-fallbacks.json').read_text())
            self.assertIn('tool executables differ', fallbacks[0]['reason'])
            # 済んだビルドの実行ファイルが記録と違えば、そのビルドを使わずに断る。
            result = run_worker(pack / 'execution-plan.json', pack / 'bundle', env, attempts,
                                parts=['--part', 'build-surfaceCheck-0000'])
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn('changed since its build part', result.stderr)
            # 最終の関係状態の合成と再読は、写した段を含む結果を断る。
            result = execute([*shell, 'merge', '--plan', str(current), '--input', str(bundle), '--results',
                              str(attempts), '--output', str(root / 'final'), '--reuse', str(reuse), '--final'],
                             root, env)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn('without --reuse', result.stderr)
            result = execute([*verify, '--final'], root, env)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn('final relation state contains reused', result.stderr)
            for path, error in ((merged / 'check-axioms-0000/command-0000.log', 'artifact size or SHA-256 differs'),
                                (merged / 'reuse/previous-plan.json', 'previous plan SHA-256 differs'),
                                (merged / 'refinement-axioms-0000' / formal_plan._ADOPTION, 'reuse adoption')):
                with self.subTest(tampered=path.name):
                    saved = path.read_bytes()
                    path.write_bytes(saved.replace(b'0', b'1', 1) if path.suffix == '.json' else saved + b'\n')
                    result = execute(verify, root, env)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn(error, result.stderr)
                    path.write_bytes(saved)
            self.assertEqual(execute(verify, root, env).returncode, 0)

    def test_formal_interval_inventory_relative(self):
        import formal_interval

        # 区間の資料の一覧は、相対の出力先でも絶対の出力先と同じになり、外へ出るリンクは断る。
        with tempfile.TemporaryDirectory(prefix='benitoite-interval-inventory-') as temporary:
            root = Path(temporary).resolve()
            for name in ('interval', 'desugar', 'coverage'):
                (root / 'out' / name).mkdir(parents=True)
                (root / 'out' / name / 'report.json').write_text('{}\n')
            relative = {name: Path('out') / name for name in ('interval', 'desugar', 'coverage')}
            saved = Path.cwd()
            os.chdir(root)
            try:
                rows = formal_interval.inventory(relative)
                self.assertEqual(rows, formal_interval.inventory({name: root / path for name, path in relative.items()}))
                (root / 'outside.json').write_text('{}\n')
                (root / 'out/desugar/link.json').symlink_to(root / 'outside.json')
                # formal_interval の require は AssertionError で断る。
                with self.assertRaises(AssertionError) as caught:
                    formal_interval.inventory(relative)
                self.assertIn('artifact link leaves output directory', str(caught.exception))
            finally:
                os.chdir(saved)

    def test_formal_plan_self_test(self):
        # 表層の入力の再利用・合成の照合・比較の道具の自己検査を走らせる。
        result = execute([sys.executable, '-B', 'scripts/check/formal_plan.py', '--self-test'], ROOT)
        self.assertEqual(result.returncode, 0, result.stdout[-2000:] + result.stderr[-2000:])
        self.assertIn('reuse verification:', result.stdout)
        self.assertIn('reuse driver:', result.stdout)

    def test_formal_interval_self_test(self):
        result = execute([sys.executable, '-B', 'scripts/check/formal_interval.py', '--self-test'], ROOT)
        self.assertEqual(result.returncode, 0, result.stdout[-2000:] + result.stderr[-2000:])
        self.assertIn('7 output files byte-identical', result.stdout)

    def test_formal_named_final(self):
        result = execute([sys.executable, '-B', 'tests/test_named_final.py'], ROOT)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_regex_nfa_comparison(self):
        # 処理系の NFA と模型の書き出しを比べる台本が、欠落・重複・順の入れ替え・所属の違い・空の出力・
        # deriv の欠落と重複を失敗にすること。処理系と Lean のビルドを要しない。
        result = execute([sys.executable, '-B', 'tests/test_compare_regex_nfa.py'], ROOT)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('OK', result.stderr)

    def test_regex_nfa_stage_script(self):
        # 段 regex-nfa の台本を、Cargo と Lake を小さい代役に置き換えて実際に起動する。処理系の書き出しの
        # 失敗・書き出しの無い成功・Lean の失敗・比べた結果の違いで段が失敗し、正常なら成功すること、既に
        # ある出力先を断ること、共有の Lake のロックのラッパーがあれば内側の lake をその下で起動することを
        # 確かめる。ビルドを要しない。
        with tempfile.TemporaryDirectory(prefix='benitoite-regex-nfa-stage-') as temporary:
            root = Path(temporary).resolve()
            processor, _ = fixture_roots(root / 'repos')
            bin_dir = root / 'bin'
            bin_dir.mkdir()
            stubs = {
                'cargo': r"""
import os, runpy, sys
from pathlib import Path
mode = os.environ.get('POLICY_CARGO', 'ok')
if mode == 'fail':
    sys.exit(101)
if mode == 'nodump':
    sys.exit(0)
comparer = runpy.run_path(os.environ['POLICY_COMPARER'])
cases = comparer['expected_cases'](int(os.environ['BENITOITE_NFA_DUMP_PATTERN_SIZE']),
                                   int(os.environ['BENITOITE_NFA_DUMP_TREE_SIZE']))
lines = []
for number, (kind, header, parsed, texts) in enumerate(cases):
    lines.append(header or f'case {number} {kind} ' + ('97' if kind == 'pattern' else 'eps'))
    if kind == 'pattern':
        lines.append('parse ok eps' if parsed else 'parse fail')
    if parsed:
        lines += ['nfa start 0 size 1', 'inst 0 M', 'probes 0']
    for text in texts:
        lines.append(text)
        if parsed:
            lines += ['st 0 0 1', 'final 1'] if text == 'text -' else ['st 0 0 1', 'st 1 - 0', 'final 0']
        if kind == 'pattern':
            lines.append('pfinal 0')
Path(os.environ['BENITOITE_NFA_DUMP']).write_text('\n'.join(lines) + '\n')
""",
                'lake': r"""
import os, sys
from pathlib import Path
with open(os.environ['POLICY_LOG'], 'a') as log:
    log.write('lake ' + ' '.join(sys.argv[1:]) + '\n')
mode = os.environ.get('POLICY_LAKE', 'ok')
if mode == 'fail':
    sys.exit(1)
source, target = sys.argv[-2:]
out = []
for line in Path(source).read_text().splitlines():
    if mode == 'differ' and line == 'final 0':
        line = 'final 1'
    out.append(line)
    if line.startswith('final '):
        out.append('deriv ' + line[6:])
Path(target).write_text('\n'.join(out) + '\n')
""",
                'wrapper': r"""
import os, sys
with open(os.environ['POLICY_LOG'], 'a') as log:
    log.write('wrapper ' + ' '.join(sys.argv[1:]) + '\n')
os.execvp('lake', ['lake', *sys.argv[2:]])
""",
            }
            for name, body in stubs.items():
                path = bin_dir / name
                path.write_text(f'#!{sys.executable}\n' + body, encoding='utf-8')
                path.chmod(0o755)
            log = root / 'calls.log'
            base = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ['PATH'], BENITOITE_REPO=str(processor),
                        POLICY_COMPARER=str(ROOT / 'tests/compare_regex_nfa.py'), POLICY_LOG=str(log))
            for name in ('BENITOITE_FORMAL_LAKE_WRAPPER', 'BENITOITE_NFA_DUMP', 'POLICY_CARGO', 'POLICY_LAKE'):
                base.pop(name, None)

            def stage(name, *extra, **env):
                output = root / name
                result = execute([sys.executable, '-B', 'scripts/check/formal_regex_nfa.py', '--output', str(output),
                                  '--pattern-size', '1', '--tree-size', '1', *extra], ROOT, dict(base, **env))
                return result, output

            result, output = stage('ok')
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            report = json.loads((output / 'report.json').read_text(encoding='utf-8'))
            self.assertEqual((report['cases'], report['differences'], report['structureErrors'], report['sizes']),
                             (6 + 53 + 9 + 19, 0, 0, dict(pattern=1, tree=1)))
            self.assertEqual(report['plannedCases'], report['cases'])
            self.assertIn('lake env lean -M 12288 --run tests/RegexNfaDump.lean', log.read_text())
            # 既定の大きさでないので、段の判定は断る。
            import formal_plan

            with self.assertRaisesRegex(ValueError, 'default sizes'):
                formal_plan._check_regex_nfa_report(0, report)
            # 既にある出力先は断り、中を書かない。
            result = execute([sys.executable, '-B', 'scripts/check/formal_regex_nfa.py', '--output', str(output)],
                             ROOT, base)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('FileExistsError', result.stderr)
            self.assertEqual(sorted(path.name for path in output.iterdir()), ['report.json'])
            for name, env, needle in (('cargo-fail', dict(POLICY_CARGO='fail'), 'exit 101, dump missing'),
                                      ('cargo-nodump', dict(POLICY_CARGO='nodump'), 'exit 0, dump missing'),
                                      ('lean-fail', dict(POLICY_LAKE='fail'), 'the model dump failed (exit 1)'),
                                      ('differ', dict(POLICY_LAKE='differ'), 'the processor and the model differ')):
                with self.subTest(name=name):
                    result, output = stage(name, **env)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(needle, result.stdout)
            self.assertGreater(json.loads((output / 'report.json').read_text(encoding='utf-8'))['differences'], 0)
            # 共有の Lake のロックのラッパーがあれば、内側の lake をその下で起動する。Cargo は包まない。
            log.write_text('')
            result, output = stage('wrapped', BENITOITE_FORMAL_LAKE_WRAPPER=str(bin_dir / 'wrapper'))
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            calls = log.read_text().splitlines()
            self.assertEqual([call.split(' ')[:5] for call in calls],
                             [['wrapper', 'codex-r50', 'env', 'lean', '-M'], ['lake', 'env', 'lean', '-M', '12288']])
            self.assertIn('codex-r50', result.stdout)
            self.assertNotIn('codex-r50 test', result.stdout)

    def test_regex_nfa_gate(self):
        # 段の判定が、正常な報告を通し、壊した報告を全て断ること。
        import copy

        import formal_plan

        comparer = runpy.run_path(str(ROOT / 'tests/compare_regex_nfa.py'))
        counts = comparer['expected_counts'](4, 3)
        cases = counts['pattern'] + counts['tree']
        good = dict(version=1, kind='regex-nfa-comparison', cases=cases, patternCases=counts['pattern'],
                    treeCases=counts['tree'], parseOk=counts['pattern'] - counts['parseFail'],
                    parseFail=counts['parseFail'], runs=counts['runs'], stateLines=741000, instLines=22874,
                    clsLines=10743, derivLines=counts['derivLines'], structureErrors=0, differences=0,
                    expectedCounts=counts, countMismatches=[], plannedCases=cases, sizes=dict(pattern=4, tree=3))
        formal_plan._check_regex_nfa_report(0, good)
        with tempfile.TemporaryDirectory(prefix='benitoite-regex-nfa-gate-') as temporary:
            directory = Path(temporary)
            (directory / 'command-0000.log').write_text('summary\n')
            (directory / 'data/desugar/regex-nfa').mkdir(parents=True)
            (directory / 'data/desugar/regex-nfa/report.json').write_text(json.dumps(good))
            child = dict(exit=dict(code=0), artifact=dict(path='command-0000.log'))
            formal_plan._check_gate('regex-nfa', directory, child)
            with self.assertRaisesRegex(ValueError, 'regex NFA'):
                formal_plan._check_gate('regex-nfa', directory, dict(child, exit=dict(code=1)))

        def broken(**changes):
            report = copy.deepcopy(good)
            for name, value in changes.items():
                if value is None:
                    report.pop(name)
                else:
                    report[name] = value
            return report

        # 終了 0 で、自分の期待の件数に反する一組だけの報告（件数の項目も欠ける）。
        tiny = dict(version=1, kind='regex-nfa-comparison', cases=1, patternCases=1, treeCases=0, parseOk=1,
                    parseFail=0, runs=1, derivLines=1, structureErrors=0, differences=0, countMismatches=[],
                    expectedCounts=dict(pattern=4037, tree=1378, parseFail=3))
        reports = dict(
            one_case=tiny,
            one_case_complete=dict(tiny, stateLines=1, instLines=1, clsLines=0, plannedCases=1,
                                 sizes=dict(pattern=4, tree=3)),
            no_state_lines=broken(stateLines=None), no_inst_lines=broken(instLines=None),
            no_cls_lines=broken(clsLines=None), no_sizes=broken(sizes=None), no_plan=broken(plannedCases=None),
            sizes=broken(sizes=dict(pattern=5, tree=4)), negative=broken(clsLines=-1), boolean=broken(differences=False),
            text=broken(runs=str(counts['runs'])),
            expected=broken(expectedCounts=dict(counts, runs=counts['runs'] - 1)),
            expected_short=broken(expectedCounts=dict(pattern=4037, tree=1378, parseFail=3)),
            runs=broken(runs=counts['runs'] - 1), derivs=broken(derivLines=counts['derivLines'] + 1),
            pattern=broken(patternCases=counts['pattern'] - 1, cases=cases - 1, plannedCases=cases - 1,
                           parseOk=counts['pattern'] - 4),
            planned=broken(plannedCases=cases + 1), mismatches=broken(countMismatches=[dict(name='runs')]),
            differences=broken(differences=1), structure=broken(structureErrors=1),
            parse=broken(parseOk=counts['pattern']), kind=broken(kind='other'), version=broken(version=2),
        )
        for name, report in reports.items():
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'regex NFA'):
                formal_plan._check_regex_nfa_report(0, report)
        with self.assertRaisesRegex(ValueError, 'regex NFA'):
            formal_plan._check_regex_nfa_report(1, good)

    def test_formal_proof_compare_self_test(self):
        # 二つの全比較の合成の証明の交換を突き合わせる台本の、合格と不合格の場面を確かめる。
        result = execute([sys.executable, '-B', 'scripts/check/formal_proof_compare.py', '--self-test'], ROOT)
        self.assertEqual(result.returncode, 0, result.stdout[-2000:] + result.stderr[-2000:])
        self.assertIn('equal stores passed', result.stdout)
        self.assertIn('a proved row became unproved -> provedLost', result.stdout)

    def test_formal_reuse_ignored_files_are_unread(self):
        import formal_plan

        # 再利用の鍵の追跡ファイルの SHA-256 は .rs・.md・docs/・Cargo の設定を除く。
        # 再利用できる段が起動する台本と、同じ置き場の Python がそれらを読まないことを確かめる。
        reads = re.compile(r"\.rs\b|\.md\b|docs/|Cargo\.(?:toml|lock)|['\"]cargo['\"]")
        scripts = set()
        for stage, spec in formal_plan._gate_commands().items():
            if spec.repo != 'formal' or not formal_plan._reusable_stage(stage):
                continue
            for argument in spec.argv:
                # 段の引数は段の作業の場所（形式化の根からの相対）から解決する。
                path = ROOT / spec.cwd / argument
                if path.suffix in ('.py', '.lean', '.awk') and path.is_file() and path.name != 'formal_plan.py':
                    scripts.add(path)
        self.assertTrue(any(path.suffix == '.lean' for path in scripts), 'no Lean script of a reusable stage')
        scripts.update(path for script in list(scripts) if script.suffix == '.py'
                       for path in script.parent.glob('*.py'))
        scripts.update((ROOT / 'tests').glob('*.py'))
        scripts.update((ROOT / 'tests').glob('*.lean'))
        scripts.add(ROOT / 'scripts/check/at_mutations.py')
        scripts.add(ROOT / 'scripts/check/repo_roots.py')
        self.assertGreater(len(scripts), 10)
        found = []
        for path in sorted(scripts):
            text = path.read_text(encoding='utf-8')
            if path.suffix == '.lean':
                # Lean のコメント（入れ子の /- -/ と行の --）を除き、IO.FS で読むパスの文字列も調べる。
                while re.search(r'/-(?:(?!/-|-/).)*-/', text, re.DOTALL):
                    text = re.sub(r'/-(?:(?!/-|-/).)*-/', lambda match: '\n' * match.group().count('\n'), text,
                                  flags=re.DOTALL)
            comment = '--' if path.suffix == '.lean' else '#'
            for number, line in enumerate(text.splitlines(), 1):
                # processor_root はこのパスの存在だけを確かめ、manifest の内容は読まない。
                if (path == ROOT / 'scripts/check/repo_roots.py'
                        and line.strip() == 'manifest = root / "crates/benitoite-cli/Cargo.toml"'):
                    continue
                if reads.search(line.split(comment, 1)[0]):
                    found.append(f'{path.relative_to(ROOT)}:{number}: {line.strip()}')
        self.assertEqual(found, [], 'update formal_plan._reuse_ignored before a reusable stage reads these files')

    def test_formal_remaining_batch3_main_order(self):
        # 四群の直接検査とは別に、最終入口からの呼び忘れと順序の退行を検出する。
        source = ROOT / 'exchange/desugar_export/check_named.py'
        tree = ast.parse(source.read_text(encoding='utf-8'))
        main = next(node for node in tree.body
                    if isinstance(node, ast.FunctionDef) and node.name == 'main')
        calls = sorted((node for node in ast.walk(main) if isinstance(node, ast.Call)
                        and isinstance(node.func, ast.Name)), key=lambda node: node.lineno)
        remaining = [call for call in calls if call.func.id == 'check_remaining_batch3']
        routing = [call for call in calls if call.func.id == 'check_routing']
        self.assertEqual(len(remaining), 1, 'main must call check_remaining_batch3 once')
        self.assertEqual(len(routing), 1, 'main must call check_routing once')
        self.assertEqual([ast.dump(arg) for arg in remaining[0].args],
                         [ast.dump(ast.Name(id='directory', ctx=ast.Load()))])
        self.assertFalse(remaining[0].keywords)
        self.assertLess(calls.index(remaining[0]), calls.index(routing[0]),
                        'check_remaining_batch3 must precede check_routing')

    def test_formal_remaining_batch3_profiles_and_failure_propagation(self):
        # 実際の最終読者とbatch3読者をつなぎ、外部の比較実行ファイルだけを代える。
        # 表層・コアの意味は全比較の責任であり、ここでは四群の欠落と失敗の隠蔽を拒む。
        with tempfile.TemporaryDirectory(prefix='benitoite-final-batch3-policy-') as temporary:
            root = Path(temporary).resolve()
            for name in ('exchange/desugar_export/check_named.py',
                         'exchange/desugar_export/check_batch3.py',
                         'exchange/desugar_export/batch3/manifest.json',
                         'tests/test_batch3_exchange.py', 'tests/test_named_exchange.py',
                         # 準備の拒否を読む分類の表。
                         'tests/test_range_sources.py', 'tests/p1_scope.py', 'scripts/check/repo_roots.py',
                         'scripts/check/formal_interval.py', 'scripts/check/interval_artifacts.py',
                         'Benitoite/Exchange/standard/catalog.json',
                         *(f'Benitoite/Exchange/StandardBodyBundles/{name}.lean'
                           for name in ('CoreLinks', 'CatalogKeys', 'Inventory'))):
                target = root / name
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / name, target)
            catalog_bytes = (root / 'Benitoite/Exchange/standard/catalog.json').read_bytes()
            catalog = json.loads(catalog_bytes)
            standard_table = dict(profile=catalog['profile'], revision=catalog['revision'],
                                  digest=hashlib.sha256(catalog_bytes).hexdigest())
            output = root / 'target/desugar-diff/policy'
            versions = {'corpus': 29, 'builtins': 10, 'stdlib': 10,
                        'coverage': 8, 'coverage-program': 9}
            # 期待する四群と件数は読者の列挙から算出しない。
            profiles = {
                'k3': {'scope': 5}, 'k4': {'range': 7},
                'm1': {'binary-minimal': 4, 'result': 13, 'user-result': 14},
                't3': {'higher-order': 3, 'super-paths': 3, 'failure': 3},
            }
            probe = 'preparation-policy'
            probe_inputs = {'rejected-probe': 1, 'accepted-probe': 1}
            for profile, names in {**profiles, probe: probe_inputs}.items():
                directory = output / 'batch3' / profile
                directory.mkdir(parents=True)
                inputs = []
                for name, count in names.items():
                    definitions = [{'scope': {'inScope': {'surface': {
                        'implementation': 'shared' if profile == 'm1' and name == 'result' and index < 6 else None
                    }}}} for index in range(count)]
                    inputs.append(dict(group='golden', name=name, excluded=[], definitions=definitions,
                                       impls=[], constants=[], patternConstants=[]))
                keys = [dict(group='golden', name=name) for name in names]
                program = [dict(item, matches=[], bindings=[]) for item in keys]
                coverage_count = {'k3': 0, 'k4': 1, 'm1': 7, 't3': 1, probe: 1}[profile]
                program[0]['matches'] = [{} for _ in range(coverage_count)]
                for name, data in {
                    'corpus': dict(inputs=inputs, standardTable=standard_table),
                    'builtins': dict(inputs=[dict(key, primitives=[]) for key in keys],
                                     standardTable=standard_table),
                    'stdlib': dict(inputs=[dict(key, functions=[], impls=[], standardRefs=(
                        [dict(kind='accessor', keys=['fn:123', 'Benitoite.Range.CheckedInteger.minimum'])]
                        if profile == 'k4' else [])) for key in keys], standardTable=standard_table),
                    'coverage': dict(cases=[{}]),
                    'coverage-program': dict(inputs=program),
                }.items():
                    (directory / (name + '.json')).write_text(json.dumps(dict(data, version=versions[name])))
            bin_dir = root / '.lake/build/bin'
            bin_dir.mkdir(parents=True)
            observer = '''
import json, os, sys
from pathlib import Path
tool = Path(sys.argv[0]).name
source = Path(sys.argv[1])
profile = source.parent.name
if source.name == 'accessor-collision.json':
    sys.stderr.write('surfaceCheck: input declaration overlaps standard key: fn:123\\n')
    sys.exit(2)
with open(os.environ['POLICY_LOG'], 'a') as log:
    log.write(json.dumps([profile, tool, *sys.argv[1:]]) + '\\n')
if os.environ.get('POLICY_FAIL_PROFILE') == profile:
    sys.exit(17)
gap = 'data declaration disagrees with the standard table: [Scope.ScopeError]'
reject = profile == 'preparation-policy' and os.environ.get('POLICY_PREPARATION_REJECTION') == '1'
if reject and tool == 'surfaceCheck' and sys.argv[-2] == 'rejected-probe':
    print('surfaceCheck: ' + gap, file=sys.stderr)
    sys.exit(2)
data = json.loads(source.read_text())
if tool == 'desugarDiff':
    count = sum(len(i['definitions']) for i in data['inputs'])
    report = dict(mismatches=[], golden=dict(definitions=dict(matched=count, mismatched=0, outside=0, excluded=0)))
elif tool == 'builtinCheck':
    report = dict(errors=[], summaryMismatchCount=0, checkedInputs=len(data['inputs']))
elif tool == 'surfaceCheckAll':
    count = sum(sum(d['scope']['inScope']['surface']['implementation'] is None for d in i['definitions'])
                + len({d['scope']['inScope']['surface']['implementation'] for d in i['definitions']
                       if d['scope']['inScope']['surface']['implementation'] is not None}) for i in data['inputs'])
    errors = [dict(reason=gap, group='golden', input='rejected-probe')] if reject else []
    report = dict(counts=dict(matched=count-len(errors), mismatched=0, outOfScope=0, tailMatchNormalized=0,
                              lazyRestriction=0, preparationFailure=len(errors)),
                  preparationErrors=errors, outcomes=[], standardBodies=dict(checked=0, tailNotCompared=0),
                  tailMatchAgrees=True, tailMatches=0, replacements=0)
elif tool == 'surfaceCheck':
    report = dict(group='golden', input=sys.argv[-2], result=dict(ok=True))
else:
    count = len(data['cases']) if tool == 'coverageDiff' else sum(len(i['matches']) + len(i['bindings']) for i in data['inputs'])
    report = dict(matched=count, mismatched=0, outOfScope=0, fuelExhausted=0)
Path(sys.argv[-1]).write_text(json.dumps(report))
if reject and tool == 'surfaceCheckAll':
    sys.exit(2)
sys.exit(1 if tool == 'coverageProgramDiff' and count == 0 else 0)
'''
            tools = ('coverageDiff', 'coverageProgramDiff', 'desugarDiff', 'builtinCheck',
                     'surfaceCheck', 'surfaceCheckAll')
            for tool in tools:
                target = bin_dir / tool
                target.write_text('#!' + sys.executable + '\n' + observer)
                target.chmod(0o755)
            log = root / 'calls.jsonl'
            env = dict(os.environ, POLICY_LOG=str(log))
            env.pop('POLICY_FAIL_PROFILE', None)
            command = [sys.executable, '-B', '-c',
                       "import runpy,sys; from pathlib import Path; "
                       "runpy.run_path(sys.argv[1])['check_remaining_batch3'](Path(sys.argv[2]))",
                       str(root / 'exchange/desugar_export/check_named.py'), str(output)]
            result = execute(command, root, env)
            self.assertEqual(result.returncode, 0, result.stderr)
            calls = [json.loads(line) for line in log.read_text().splitlines()]
            for profile, names in profiles.items():
                selected = [call for call in calls if call[0] == profile]
                self.assertEqual([call[1] for call in selected],
                                 [*tools[:4], *(['surfaceCheck'] * len(names)), 'surfaceCheckAll'])
                for call in selected:
                    self.assertEqual(Path(call[2]).parent, output / 'batch3' / profile)
                    if call[1] in ('desugarDiff', 'builtinCheck'):
                        directory = output / 'batch3' / profile
                        self.assertEqual(call[2:-1], [str(directory / f'{name}.json')
                                                      for name in ('corpus', 'builtins', 'stdlib')])
            for profile in profiles:
                with self.subTest(failure=profile):
                    log.unlink()
                    result = execute(command, root, dict(env, POLICY_FAIL_PROFILE=profile))
                    self.assertNotEqual(result.returncode, 0, result.stderr)
                    self.assertIn('got 17', result.stderr)
                    actual = [json.loads(line) for line in log.read_text().splitlines()]
                    first = next(index for index, call in enumerate(calls) if call[0] == profile)
                    # 一時の報告先は毎回変わるため、入力とツールの呼び出し列を照合する。
                    self.assertEqual([call[:-1] for call in actual], [call[:-1] for call in calls[:first + 1]])

            manifest_path = root / 'exchange/desugar_export/batch3/manifest.json'
            manifest = json.loads(manifest_path.read_text())
            for recorded, observed in ((True, True), (True, False), (False, True)):
                with self.subTest(recorded=recorded, observed=observed):
                    expected = dict(inputs=probe_inputs, definitions=2, surfaceChecks=2,
                                    coverageCases=1, programCoverageCases=1)
                    if recorded:
                        expected['preparationRejected'] = {'rejected-probe': ['Scope.ScopeError.At']}
                    manifest['profiles'][probe] = expected
                    manifest_path.write_text(json.dumps(manifest))
                    report = root / 'preparation-report.json'
                    report.unlink(missing_ok=True)
                    log.unlink()
                    result = execute(
                        [sys.executable, '-B', 'exchange/desugar_export/check_batch3.py',
                         '--rust-dir', str(output / 'batch3' / probe), '--report', str(report)],
                        root, dict(env, POLICY_PREPARATION_REJECTION=str(int(observed))))
                    actual = [json.loads(line)[1] for line in log.read_text().splitlines()]
                    self.assertEqual(actual, [*tools[:4], 'surfaceCheck', 'surfaceCheck', 'surfaceCheckAll'])
                    if recorded == observed:
                        self.assertEqual(result.returncode, 0, result.stderr)
                        comparison = json.loads(report.read_text())
                        self.assertEqual(comparison['preparation_rejected'], ['rejected-probe'])
                        full, = comparison['results']['surfaceCheckAll']
                        self.assertEqual(full['counts']['matched'], 1)
                        self.assertEqual(full['classified']['causes'], ['Scope.ScopeError.At'])
                    else:
                        self.assertEqual(result.returncode, 1, result.stderr)
                        self.assertIn('single-input rejections differ from the manifest', result.stderr)
                        self.assertFalse(report.exists())

    def test_formal_output_directory_isolation(self):
        # 本物の準備入口へ、.. とリンクを含む出力先を渡す。内容の字面は検査しない。
        with tempfile.TemporaryDirectory(prefix='benitoite-formal-paths-') as temporary:
            root, formal = fixture_roots(temporary)
            helper = formal / 'scripts/check/formal_interval.py'
            helper.parent.mkdir(parents=True)
            for name in ('formal_interval.py', 'interval_artifacts.py', 'repo_roots.py'):
                shutil.copy2(ROOT / 'scripts/check' / name, helper.with_name(name))
            interval = root / 'target/interval-diff/run'
            desugar = root / 'target/desugar-diff/run'
            coverage = root / 'target/coverage-diff/run'
            def prepare(path, other=desugar):
                return execute([sys.executable, '-B', str(helper), 'prepare', '--interval-dir', str(path),
                                '--desugar-dir', str(other), '--coverage-dir', str(coverage)], formal,
                               dict(os.environ, BENITOITE_REPO=str(root)))
            for path, other in [(interval, interval), (interval, interval/'nested'),
                                (interval, interval.parent), (root/'elsewhere', desugar),
                                (interval/'../../desugar-diff/run', desugar), (interval, formal/'target/desugar-diff/run')]:
                with self.subTest(path=path, other=other):
                    self.assertNotEqual(prepare(path, other).returncode, 0)
                    self.assertFalse(interval.exists())
            self.assertEqual(prepare(interval.relative_to(root)).returncode, 0)
            (root/'target/interval-diff/link').symlink_to(desugar, target_is_directory=True)
            self.assertNotEqual(prepare(root/'target/interval-diff/link').returncode, 0)
            (interval/'old-report.json').write_text('{}')
            self.assertNotEqual(prepare(interval).returncode, 0)

    def test_formal_input_manifest_rejects_changed_and_missing_files(self):
        # 実ファイルの同定を境界にする。比較器は起動せず、入力を実際に壊して検査する。
        helper = runpy.run_path(str(ROOT/'scripts/check/formal_interval.py'))
        with tempfile.TemporaryDirectory(prefix='benitoite-formal-inputs-') as temporary:
            root = Path(temporary).resolve()
            roots = {name: root/name for name in ('interval', 'desugar', 'coverage')}
            for directory in roots.values():
                directory.mkdir()
            source = roots['desugar']/'corpus.json'
            source.write_text('{"inputs":[1]}')
            report = roots['interval']/'report.json'
            report.write_text('{"matched":true}')
            artifacts = helper['inventory'](roots)
            helper['write'](roots['interval']/'input-manifest.json',
                            dict(kind='formal-interval-inputs', version=1, artifacts=artifacts))
            helper['verify_inputs'](roots)
            for path in (source, report):
                original = path.read_bytes()
                path.write_bytes(original + b' ')
                with self.assertRaisesRegex(AssertionError, 'hash differs'):
                    helper['verify_inputs'](roots)
                path.unlink()
                with self.assertRaisesRegex(AssertionError, 'missing'):
                    helper['verify_inputs'](roots)
                path.write_bytes(original)
            helper['verify_inputs'](roots)

    def test_formal_collect_preserves_shared_inputs_without_copying(self):
        helper = runpy.run_path(str(ROOT/'scripts/check/formal_interval.py'))
        with tempfile.TemporaryDirectory(prefix='benitoite-formal-shared-') as temporary:
            root = Path(temporary).resolve()
            roots = {name: root/name for name in ('interval', 'desugar', 'coverage')}
            for directory in roots.values():
                directory.mkdir()
            for stem in ('named-programs', 'independent-program'):
                directory = roots['desugar']/(stem+'-interval')
                directory.mkdir()
                row = dict(group='golden', name=stem, payload='x'*32768)
                helper['write'](roots['desugar']/(stem+'-corpus.json'), dict(inputs=[row]))
                for filename in helper['SOURCE_FILES']:
                    helper['write'](directory/filename, dict(kind=filename, inputs=[row]))
            helper['collect'](roots)
            for filename in helper['SOURCE_FILES']:
                shared = roots['interval']/'programs'/filename
                self.assertEqual(helper['read'](shared)['inputs'],
                                 [dict(group='golden', name=stem, payload='x'*32768)
                                  for stem in ('named-programs', 'independent-program')])
                self.assertEqual(list(helper['input_rows'](shared)), helper['read'](shared)['inputs'])
                self.assertLess(shared.stat().st_size, 1024)
            # 最終照合の要約とfuelの記録は配列であり、索引と取り違えない。
            summary = roots['interval']/'real-source-summary.json'
            helper['write'](summary, [dict(comparedBodies='1')])
            self.assertEqual(helper['read'](summary), [dict(comparedBodies='1')])
            helper['verify_inputs'](roots)
            source = roots['desugar']/'named-programs-interval/interval-material.json'
            source.write_text(source.read_text().replace('x', 'y'))
            with self.assertRaisesRegex(AssertionError, 'hash differs'):
                helper['verify_inputs'](roots)

    def test_formal_source_evidence_and_negative_requirements(self):
        # 外部成果物の関門。Bottom だけ・警告だけ・独立入力だけの根拠を区別する。
        helper = runpy.run_path(str(ROOT/'scripts/check/formal_interval.py'))
        sources, evidence = [], []
        for name in helper['SOURCE_DIRS']:
            returns = dict.fromkeys(helper['RETURN_COUNTS'], 0)
            sources.append(dict(nonBottomInformativeBodies=0, userWarnings=1,
                negativeCases=sorted(helper['NEGATIVE_ALL']-helper['NEGATIVE_ABSENT'][name]),
                independentCandidates=0, phaseStops=[], excluded=[],
                bodyReturns=returns.copy(), independentReturns=returns.copy()))
            evidence.append(dict(nonBottomInformativeBodies=0, userWarnings=1, nonTopIndependentInputs=0,
                bodyReturns=returns.copy(), independentReturns=returns.copy()))
        sources[0]['nonBottomInformativeBodies'] = evidence[0]['nonBottomInformativeBodies'] = 1
        for row in (sources[0], evidence[0]):
            row['bodyReturns']['unsupported'] = 1
        check = helper['require_source_evidence']
        with self.assertRaisesRegex(AssertionError, 'no non-Top return range'):
            check(sources, evidence)
        for row in (sources[0], evidence[0]):
            row['independentReturns']['nonTop'] = 1
        check(sources, evidence)
        sources[0]['nonBottomInformativeBodies'] = evidence[0]['nonBottomInformativeBodies'] = 0
        with self.assertRaisesRegex(AssertionError, 'across source collections'):
            check(sources, evidence)
        sources[0]['nonBottomInformativeBodies'] = evidence[0]['nonBottomInformativeBodies'] = 1
        sources[1]['userWarnings'] = evidence[1]['userWarnings'] = 0
        with self.assertRaisesRegex(AssertionError, 'identity: no non-Bottom'):
            check(sources, evidence)
        evidence[1]['nonTopIndependentInputs'] = 1
        check(sources, evidence)
        for index, source in enumerate(sources):
            for case in list(source['negativeCases']):
                with self.subTest(directory=helper['SOURCE_DIRS'][index], case=case):
                    source['negativeCases'].remove(case)
                    with self.assertRaisesRegex(AssertionError, 'required negative cases missing'):
                        check(sources, evidence)
                    source['negativeCases'].append(case)


class FormalProofReadbackTests(unittest.TestCase):
    def test_named_non_top_is_checked_against_fixed_input(self):
        # 両方の読者が変異後の件数を返しても、固定した入力の件数・位置との差を先に検出する。
        reader = runpy.run_path(str(ROOT / "exchange/desugar_export/check_named.py"))
        path_range = {"fixed": {"path": {"tree": ["data"]}}}
        bind = {"ty": {"data": {"args": [{"opaqueApp": {"ix": path_range}}]}}}
        definition = {"name": "project (fn:45)", "scope": {"inScope": {"surface": {"body": {"bind": bind}}}}}
        ranges = [path_range] * 16 + [{"fixed": "top"}]
        corpus = {"inputs": [{"definitions": [definition, {"name": "other (fn:46)", "ranges": ranges}],
                              "candidates": [{"ix": path_range}]}]}

        def check():
            return reader["check_named_ranges"](reader["without_candidates"](corpus), "named-declarations")

        self.assertEqual(check(), 17)
        ranges[0] = {"fixed": "top"}
        with self.assertRaisesRegex(AssertionError, "non-Top occurrences 16, expected 17"):
            check()
        ranges[0] = path_range
        bind["ty"]["data"]["args"][0]["opaqueApp"]["ix"] = {"fixed": "top"}
        with self.assertRaisesRegex(AssertionError, r"project: bind\.ty range differs"):
            check()
        ranges[-1] = path_range  # 別の出現で件数を埋め合わせても、位置の違いは残る。
        with self.assertRaisesRegex(AssertionError, r"project: bind\.ty range differs \(non-Top occurrences 17,"):
            check()

    def test_comparison_stop_disposition(self):
        sys.path.insert(0, str(ROOT / "scripts/check"))
        try:
            import formal_plan as plan
        finally:
            sys.path.pop(0)

        key = dict(group="fixture", input="proof-stop")
        config = dict(exchangeVersions=plan._DOCUMENT_VERSIONS, proofSteps=dict(value=7),
                      proofExchange=dict(maxRounds=2, proofMultiplier=10))
        basis = dict(key=dict(key, kind="program", name=None), entry=plan._ORIGINAL,
                     proofSteps=dict(value=7, source="--proof-steps"), proofMultiplier=10)
        occurrence = dict(path=[0, 0, 1, 0], index=0, candidate=dict(bindingMode="full", closeValues=False,
                                                           operatorRelations=True))
        query_row = dict(occurrence, premises=[], goal="g", sorts=[], productionLimit=7, comparisonLimit=70)
        for case, obligation, status, used, failure in (
            ("optional at limit", "branchFact", "stopped", 70, None),
            ("optional one before limit", "branchFact", "stopped", 69, None),
            ("optional two before limit", "branchFact", "stopped", 68, "exhausted comparison limit"),
            ("required", "required", "stopped", 70, "exhausted comparison limit"),
            ("mixed obligations", "required", "stopped", 70, "exhausted comparison limit"),
            ("proof over limit", "branchFact", "proved", 71, "exhausted comparison limit"),
            ("stop past limit", "branchFact", "stopped", 71, "exhausted comparison limit"),
            ("stop without count", "branchFact", "stopped", None, "exhausted comparison limit"),
            ("invalid certificate", "branchFact", "proved", 1, "rejected certificate"),
            ("certificate in stop", "branchFact", "stopped", 70, "invalid unsuccessful proof response"),
            ("unresolved", "required", "unproved", 1, "unfinished proof exchange"),
        ):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                query = root / "queries.json"
                plan._write(query, dict(version=5, basis=basis, round=1, queryRows=[query_row]))
                stop = "comparisonStepsExhausted"
                answer = dict(occurrence, status=status, usedOperations=used,
                              reason=None if status == "proved" else
                              stop if status == "stopped" else "counterexample",
                              certificate={} if status == "proved" or case == "certificate in stop" else None,
                              actions=[])
                response = root / "answers.json"
                plan._write(response, dict(version=5, basis=basis, round=1,
                                          queriesSha256=plan.digest(query), responses=[answer]))
                disposition = dict(occurrence, query=query_row, round=1, status=status,
                                   reason=stop, usedOperations=used)
                bad_proof = dict(disposition, status="rejectedCertificate", reason="invalid certificate")
                rejected = [bad_proof] if case == "invalid certificate" else []
                exceeded = [] if rejected or case == "unresolved" else [disposition]
                observation = dict(query=query_row, obligation=obligation, status="required")
                observations = [observation]
                if case == "mixed obligations":
                    observations.append(dict(observation, obligation="branchFact"))
                exchange = dict(basis=basis, round=1, stage="rechecked", reason=None, nextRound=None,
                                observations=[], responses=rejected or [disposition],
                                rejectedCertificates=rejected, aboveProductionLimit=[],
                                comparisonLimitExceeded=exceeded)
                if case == "unresolved":
                    exchange.update(stage="failed", reason="no progress", observations=observations)
                certs = root / "certificates.json"
                plan._write(certs, dict(logicCertificates=[]))
                final = root / "report-1.json"
                plan._write(final, dict(group=key["group"], input=key["input"], definition=None,
                                        proofExchange=exchange, result={"ok": True}))
                initial = root / "report-0.json"
                plan._write(initial, dict(group=key["group"], input=key["input"], definition=None,
                                          proofExchange=dict(basis=basis, stage="collected", reason=None,
                                                             observations=observations)))

                def ref(path):
                    return plan._reference(root, path)

                assessment = dict(status="complete", needed=1, proved=int(status == "proved"), used=0,
                                  unused=0, undetermined=0, unresolved=0, rejectedCertificates=len(rejected),
                                  candidateKeyVariants=0, aboveProductionLimit=int(used is not None and used > 7),
                                  comparisonLimitExceeded=len(exceeded), reason=None, p1Candidate=False)
                run = dict(key=key, entry=plan._ORIGINAL, final=ref(final), assessment=assessment,
                           rounds=[dict(round=1, issued=ref(initial), queries=ref(query), responses=ref(response),
                                        certificates=ref(certs), recheck=ref(final))])
                if failure is None:
                    plan._verify_proof_run(root, run, exchange, config, {}, {}, ([7], 0, {}, {}))
                    self.assertEqual(run["assessment"]["comparisonLimitExceeded"], 1)
                else:
                    with self.assertRaisesRegex(ValueError, failure):
                        plan._verify_proof_run(root, run, exchange, config, {}, {}, ([7], 0, {}, {}))

if __name__ == '__main__':
    unittest.main()
