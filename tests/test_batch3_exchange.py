"""corpus 21・table 10 の独立入力を六入口で比較する。"""
import copy
import json
from pathlib import Path
import sys
import runpy
import tempfile
import unittest

shared = runpy.run_path(str(Path(__file__).with_name('test_named_exchange.py')))
FILES, TOOLS = shared['FILES'], shared['TOOLS']
VERSIONS = shared['EXCHANGE_VERSIONS']
FIXTURES = Path(__file__).with_name('batch3-exchange')
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root
sys.path.pop(0)

RUST_MANIFEST = formal_root() / 'exchange/desugar_export/batch3/manifest.json'


def definition(data, key):
    return next(d['scope']['inScope'] for d in data['corpus']['inputs'][0]['definitions']
                if d['name'].endswith(f'({key})'))


class Batch3ExchangeTests(unittest.TestCase):
    def setUp(self):
        self.data = {f: json.loads((FIXTURES / f'{f}.json').read_text()) for f in FILES}
        self.tmp = tempfile.TemporaryDirectory(prefix='benitoite-batch3-exchange-')
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)

    def run_tool(self, tool, data=None, selected=None):
        return shared['ExchangeTests'].run_tool(self, tool, data, selected, 'independent-batch3')

    def test_six_entries(self):
        # 構築器を含まない既存11定義の意味は変えない。
        for tool in TOOLS:
            with self.subTest(tool=tool):
                result, report = self.run_tool(tool)
                self.assertEqual(result.returncode, 0, result.stderr + result.stdout + json.dumps(report))
                if tool == 'desugarDiff':
                    self.assertEqual(report['golden']['definitions'], dict(matched=11, mismatched=0, outside=0, excluded=0))
                    self.assertEqual(report['mismatches'], [])
                elif tool == 'builtinCheck':
                    self.assertEqual(report['errors'], [])
                    self.assertEqual(report['summaryMismatchCount'], 0)
                elif tool.startswith('coverage'):
                    self.assertEqual((report['matched'], report['mismatched'], report['fuelExhausted']), (3 if tool == 'coverageDiff' else 2, 0, 0))
                elif tool == 'surfaceCheck':
                    self.assertEqual(report['result'], {'ok': True})
                else:
                    self.assertEqual(report['counts'], dict(matched=11, mismatched=0, outOfScope=0,
                                     tailMatchNormalized=0, lazyRestriction=0, preparationFailure=0))

    def test_legacy_builder_fields_are_rejected(self):
        for tool in ('desugarDiff', 'builtinCheck', 'surfaceCheck', 'surfaceCheckAll'):
            data = copy.deepcopy(self.data)
            definition(data, 'fn:8')['surface']['refs'] = []
            result, _ = self.run_tool(tool, data)
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertIn('unsupported exchange field: refs', result.stderr)

    def test_old_versions_are_rejected(self):
        for tool, files in TOOLS.items():
            for field in files:
                for version in (range(8, 17) if field == 'corpus' else range(2, 8)):
                    # 旧の構築器の欄（refs）は版より先に断るので、版だけが誤りの入力で確かめる。
                    data = copy.deepcopy(self.data)
                    data[field]['version'] = version
                    with self.subTest(tool=tool, field=field, version=version):
                        result, _ = self.run_tool(tool, data)
                        self.assertEqual(result.returncode, 2, result.stdout)
                        self.assertIn('version', result.stderr)

    def test_monad2_wrong_super_and_error_type(self):
        for key, mutation in [('fn:220', 'super'), ('fn:223', 'error')]:
            data = copy.deepcopy(self.data)
            call = definition(data, key)['surface']['body']['last']['expr']['returnE']['inner']['call']
            if mutation == 'super': call['callee']['methName']['dict']['super']['cls'] = 'Missing'
            else: call['callee']['methName']['tys'][1] = {'base': {'name': 'Integer'}}
            result, report = self.run_tool('surfaceCheck', data, key)
            self.assertEqual(result.returncode, 1, result.stderr + json.dumps(report))
            self.assertFalse(report['result']['ok'])


    def test_missing_or_empty_rust_output_is_not_success(self):
        with self.assertRaises(FileNotFoundError):
            rust_inputs(self.directory / 'missing')
        for f, doc in self.data.items():
            (self.directory / f'{f}.json').write_text(json.dumps(dict(doc, version=VERSIONS[f])))
        (self.directory / 'corpus.json').write_text(json.dumps(dict(self.data['corpus'], version=VERSIONS['corpus'], inputs=[])))
        with self.assertRaisesRegex(AssertionError, 'definitions'):
            rust_inputs(self.directory)

    def test_rust_manifest_rejects_partial_exports(self):
        # 外部JSONの件数契約を確かめる。型の成否は同じ独立入力の六入口が持つ。
        data = copy.deepcopy(self.data)
        original = data['corpus']['inputs'][0]
        data['corpus']['inputs'] = [dict(original, name=name, definitions=original['definitions'][:3])
                                    for name in ('higher-order', 'super-paths', 'failure')]
        for f in ('builtins', 'stdlib', 'coverage-program'):
            data[f]['inputs'] = [dict(data[f]['inputs'][0], name=name) for name in ('higher-order', 'super-paths', 'failure')]
        data['coverage']['cases'] = data['coverage']['cases'][:1]
        for item in data['coverage-program']['inputs']:
            item['matches'], item['bindings'] = [], []
        data['coverage-program']['inputs'][0]['matches'] = self.data['coverage-program']['inputs'][0]['matches'][:1]
        for mutation in ('none', 'missing-definition', 'duplicate-input', 'outside', 'excluded', 'missing-table', 'coverage'):
            changed = copy.deepcopy(data)
            if mutation == 'missing-definition': changed['corpus']['inputs'][0]['definitions'].pop()
            elif mutation == 'duplicate-input': changed['corpus']['inputs'].append(changed['corpus']['inputs'][0])
            elif mutation == 'outside': changed['corpus']['inputs'][0]['definitions'][0]['scope'] = {'outOfScope': {'elements': ['bad']}}
            elif mutation == 'excluded': changed['corpus']['inputs'][0]['excluded'] = ['bad']
            elif mutation == 'missing-table': changed['builtins']['inputs'].pop()
            elif mutation == 'coverage': changed['coverage']['cases'] = []
            for f, doc in changed.items():
                doc['version'] = VERSIONS[f]
                (self.directory / f'{f}.json').write_text(json.dumps(doc))
            with self.subTest(mutation=mutation):
                if mutation == 'none':
                    _, expected = rust_inputs(self.directory, 't3')
                    self.assertEqual(expected['definitions'], 9)
                    stale = dict(changed['stdlib'], version=9)
                    (self.directory / 'stdlib.json').write_text(json.dumps(stale))
                    with self.assertRaisesRegex(AssertionError, 'corpus/sidecar version mismatch'):
                        rust_inputs(self.directory, 't3')
                    (self.directory / 'stdlib.json').write_text(json.dumps(changed['stdlib']))
                    with self.assertRaisesRegex(AssertionError, 'manifest'):
                        rust_inputs(self.directory, 'b3')
                else:
                    with self.assertRaises(AssertionError):
                        rust_inputs(self.directory, 't3')


def rust_inputs(directory, profile=None):
    """五形式と、実ソースごとの固定した期待件数を照合する。"""
    data = {f: json.loads((directory / f'{f}.json').read_text()) for f in FILES}
    for f, doc in data.items():
        if doc['version'] != VERSIONS[f]:
            raise AssertionError(f'{f}: corpus/sidecar version mismatch')
    inputs = data['corpus']['inputs']
    if not inputs or not any(i['definitions'] for i in inputs):
        raise AssertionError('Rust batch3 corpus must contain definitions')
    if any(i['excluded'] or i['group'] != 'golden' or not i['definitions'] for i in inputs):
        raise AssertionError('local batch3 inputs must be nonempty golden inputs without exclusions')
    if any(set(d['scope']) != {'inScope'} for i in inputs for d in i['definitions']):
        raise AssertionError('Rust definitions outside scope')
    manifest = json.loads(RUST_MANIFEST.read_text())
    counts = {i['name']: len(i['definitions']) for i in inputs}
    if len(counts) != len(inputs):
        raise AssertionError('duplicate Rust input names')
    # 入力を減らして別の集合へ見せ掛けても、この比較の成功にはしない。
    profile = profile or (directory.name if directory.name in manifest['profiles'] else 'b3')
    expected = manifest['profiles'][profile]
    if expected['inputs'] != counts:
        raise AssertionError(f'Rust input definitions differ from manifest: {counts}')
    keys = {('golden', name) for name in counts}
    for f in ('builtins', 'stdlib', 'coverage-program'):
        actual = [(i['group'], i['name']) for i in data[f]['inputs']]
        if len(actual) != len(keys) or set(actual) != keys:
            raise AssertionError(f'{f}: Rust input coverage differs')
    total = sum(counts.values())
    surface_total = sum(sum(d['scope']['inScope']['surface']['implementation'] is None for d in i['definitions'])
                        + len({d['scope']['inScope']['surface']['implementation'] for d in i['definitions']
                               if d['scope']['inScope']['surface']['implementation'] is not None}) for i in inputs)
    program_total = sum(len(i['matches']) + len(i['bindings']) for i in data['coverage-program']['inputs'])
    if (total, surface_total, len(data['coverage']['cases']), program_total) != (
            expected['definitions'], expected['surfaceChecks'], expected['coverageCases'], expected['programCoverageCases']):
        raise AssertionError('Rust aggregate counts differ from manifest')
    return data, expected


if __name__ == '__main__':
    unittest.main()
