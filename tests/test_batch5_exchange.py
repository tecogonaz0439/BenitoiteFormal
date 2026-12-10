"""corpus 22・table 10 の独立交換入力を六入口で検査する。Cargo は起動しない。

作成時の関門: 交換の版・必須欄・型と書式・固定署名・引数順が独立した契約である。
既存入力にはformattedがなく、指定の読み落としや精度省略の0への変換を捕まえない。
手書きの期待コアと本物の六CLIを使い、公開範囲や検査用フラグは増やさない。
"""
import argparse
import copy
import json
from pathlib import Path
import sys
import runpy
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root
sys.path.pop(0)

shared = runpy.run_path(str(Path(__file__).with_name('test_named_exchange.py')))
FILES, TOOLS = shared['FILES'], shared['TOOLS']
VERSIONS = shared['EXCHANGE_VERSIONS']
FIXTURES = Path(__file__).with_name('batch5-exchange')


def surface(data, index=0):
    return data['corpus']['inputs'][0]['definitions'][index]['scope']['inScope']['surface']


def interpolation(data, index=0):
    return surface(data, index)['body']['last']['expr']['returnE']['inner']['interpolation']


def spec(data, index=0):
    return interpolation(data, index)['parts'][1]['formatted']['spec']


class Batch5ExchangeTests(unittest.TestCase):
    def setUp(self):
        self.data = {f: json.loads((FIXTURES / f'{f}.json').read_text()) for f in FILES}
        self.tmp = tempfile.TemporaryDirectory(prefix='benitoite-batch5-exchange-')
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)

    def run_tool(self, tool, data=None, selected=None):
        return shared['ExchangeTests'].run_tool(self, tool, data, selected, 'independent-batch5')

    def test_six_entries(self):
        for tool in TOOLS:
            with self.subTest(tool=tool):
                result, report = self.run_tool(tool)
                self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
                if tool == 'desugarDiff':
                    self.assertEqual(report['golden']['definitions'],
                                     dict(matched=29, mismatched=0, outside=0, excluded=0))
                    self.assertEqual(report['mismatches'], [])
                elif tool == 'builtinCheck':
                    self.assertEqual(report['errors'], [])
                    self.assertEqual(report['summaryMismatchCount'], 0)
                elif tool.startswith('coverage'):
                    self.assertEqual((report['matched'], report['mismatched'], report['fuelExhausted']), (1, 0, 0))
                elif tool == 'surfaceCheck':
                    self.assertEqual(report['result'], {'ok': True})
                else:
                    self.assertEqual(report['counts'], dict(matched=29, mismatched=0, outOfScope=0,
                                     tailMatchNormalized=0, lazyRestriction=0, preparationFailure=0))
                    self.assertTrue(report['tailMatchAgrees'])

    def test_invalid_specs_and_types(self):
        cases = [dict(width=0), dict(width=65536), dict(precision=29, kind='f'),
                 dict(precision=0), dict(width=None), dict(align='left', width=None),
                 dict(align='right', zero=True), dict(alternate=True),
                 dict(kind='f'), dict(kind='s'), dict(kind='c'),
                 dict(kind='unknown'), dict(align='unknown'), dict(sign='unknown'),
                 dict(width=-1), dict(precision=-1, kind='f')]
        for changed in cases:
            data = copy.deepcopy(self.data)
            spec(data).update(changed)
            with self.subTest(changed=changed):
                result, _ = self.run_tool('surfaceCheck', data)
                self.assertEqual(result.returncode, 2, result.stdout)
                if changed.get('width') == -1 or changed.get('precision') == -1:
                    self.assertIn('Nat', result.stderr)
                else:
                    self.assertIn('invalid format', result.stderr)
        # 空指定、非数の符号・ゼロ埋め、Unit・型変数・構造型を受け入れない。
        for index, changed, ty in [(0, dict(width=None), None),
                                  (11, dict(sign='plus'), None), (13, dict(zero=True), None),
                                  (0, {}, {'base': {'name': 'Unit'}}),
                                  (0, {}, {'tvar': {'index': 0}}),
                                  (0, {}, {'list': {'elem': {'base': {'name': 'Integer'}}}})]:
            data = copy.deepcopy(self.data)
            spec(data, index).update(changed)
            if ty is not None:
                interpolation(data, index)['parts'][1]['formatted']['ty'] = ty
            result, _ = self.run_tool('surfaceCheck', data)
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertIn('invalid formatted interpolation', result.stderr)

    def test_required_fields(self):
        for key in ('kind', 'align', 'sign', 'alternate', 'zero', 'width', 'precision', 'extra'):
            data = copy.deepcopy(self.data)
            if key == 'extra': spec(data)[key] = None
            else: del spec(data)[key]
            with self.subTest(key=key):
                result, _ = self.run_tool('surfaceCheck', data)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn('format spec field', result.stderr)
        for key in ('ty', 'spec', 'extra', 'ambiguous'):
            data = copy.deepcopy(self.data)
            part = interpolation(data)['parts'][1]
            if key == 'ambiguous': part['stringExpr'] = None
            elif key == 'extra': part['formatted'][key] = None
            else: del part['formatted'][key]
            result, _ = self.run_tool('surfaceCheck', data)
            self.assertEqual(result.returncode, 2, result.stdout)

    def test_counts_and_direct_head(self):
        for changed in ('expression', 'converter', 'indirect'):
            data = copy.deepcopy(self.data)
            node = interpolation(data)
            if changed == 'expression': node['es'] = []
            elif changed == 'converter': node['converters'] = []
            else: node['converters'] = [{'local': {'index': 0}}]
            result, _ = self.run_tool('surfaceCheck', data)
            self.assertEqual(result.returncode, 2, result.stdout)
            self.assertIn('indirect interpolation converter' if changed == 'indirect' else 'count mismatch', result.stderr)

    def test_formatted_head_identity_and_membership(self):
        # 同じ署名を与えても別名や通常関数への差し替えを受理しない。
        for changed in ('wrong-type', 'alias', 'function', 'type-argument', 'missing'):
            data = copy.deepcopy(self.data)
            node = interpolation(data)
            if changed == 'missing':
                primitives = data['builtins']['inputs'][0]['primitives']
                index = next(i for i, p in enumerate(primitives) if p['name'] == '%Format.Integer')
                del primitives[index]
            elif changed == 'function':
                node['converters'][0] = {'funName': {'name': '%Format.Integer', 'tys': [], 'effs': [], 'ranges': []}}
            elif changed == 'type-argument':
                node['converters'][0]['primName']['tys'] = [{'base': {'name': 'Integer'}}]
            else:
                name = '%Format.String' if changed == 'wrong-type' else 'alias'
                node['converters'][0]['primName']['name'] = name
            with self.subTest(changed=changed):
                result, _ = self.run_tool('surfaceCheck', data, 'fn:500')
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn('missing format builtin' if changed == 'missing' else 'formatted interpolation', result.stderr)

    def test_format_builtin_references(self):
        cases = (
            ('name', '%Format.Unit', 'unknown builtin catalog key: %Format.Unit'),
            ('kind', 'operation', 'builtin reference kind mismatch: %Format.Integer'),
            ('owner', 'State', 'builtin reference owner mismatch: %Format.Integer'),
            ('names', ['value'], 'unexpected exchange field: names'),
            ('params', [], 'unexpected exchange field: params'),
            ('eff', [], 'unexpected exchange field: eff'),
            ('neffs', 1, 'unexpected exchange field: neffs'),
            ('ret', {'base': {'name': 'Integer'}}, 'unexpected exchange field: ret'),
        )
        for field, value, reason in cases:
            data = copy.deepcopy(self.data)
            data['builtins']['inputs'][0]['primitives'][0][field] = value
            with self.subTest(field=field):
                result, _ = self.run_tool('surfaceCheck', data)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn(reason, result.stderr)

    def test_old_versions_are_rejected(self):
        for tool, files in TOOLS.items():
            for field in files:
                lower = 8 if field == 'corpus' else 2
                for version in range(lower, VERSIONS[field]):
                    data = copy.deepcopy(self.data)
                    data[field]['version'] = version
                    with self.subTest(tool=tool, field=field, version=version):
                        result, _ = self.run_tool(tool, data)
                        self.assertEqual(result.returncode, 2, result.stdout)
                        self.assertIn('version', result.stderr)

    def test_catalog_identity_and_required_fields(self):
        for field in ('corpus', 'builtins', 'stdlib'):
            with self.subTest(field=field, mutation='digest'):
                data = copy.deepcopy(self.data)
                data[field]['standardTable']['digest'] = '0' * 64
                result, _ = self.run_tool('surfaceCheck', data)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn(f'{field} standard table identity mismatch', result.stderr)
            with self.subTest(field=field, mutation='missing identity'):
                data = copy.deepcopy(self.data)
                del data[field]['standardTable']
                result, _ = self.run_tool('surfaceCheck', data)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn('standardTable', result.stderr)
        for field, key in (('corpus', 'handlerObservations'),
                           ('builtins', 'primitives'), ('stdlib', 'standardRefs')):
            with self.subTest(field=field, mutation=key):
                data = copy.deepcopy(self.data)
                del data[field]['inputs'][0][key]
                result, _ = self.run_tool('surfaceCheck', data)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn(f'missing exchange field: {key}', result.stderr)


def check_rust(directory, report_path):
    """実ソースの書式を独立した期待表層・コアと六入口で照合する。"""
    checker = runpy.run_path(str(formal_root() / 'exchange/desugar_export/check_named.py'))
    require, run = checker['require'], checker['run']
    data = {f: json.loads((directory / f'{f}.json').read_text()) for f in FILES}
    manifest = json.loads((FIXTURES / 'rust-manifest.json').read_text())
    counts = {i['name']: len(i['definitions']) for i in data['corpus']['inputs']}
    require(counts == manifest['inputs'], 'batch5 Rust input counts')
    for f, doc in data.items():
        require(doc['version'] == VERSIONS[f], f'{f}: version')
    for item in data['corpus']['inputs']:
        require(not item['excluded'], f"{item['name']}: excluded")
        require(all(set(d['scope']) == {'inScope'} for d in item['definitions']), 'batch5 outside')
    for f in ('builtins', 'stdlib', 'coverage-program'):
        require([(i['group'], i['name']) for i in data[f]['inputs']] ==
                [('golden', name) for name in counts], f'{f}: input identity')
    independent = json.loads((FIXTURES / 'corpus.json').read_text())
    actual = data['corpus']['inputs'][0]['definitions']
    for index in range(25):
        got = copy.deepcopy(next(d['scope']['inScope'] for d in actual
                                if d['name'].startswith(f'format{index} (')))
        # 独立入力は範囲の位置を明示して書く。
        expected = copy.deepcopy(independent['inputs'][0]['definitions'][index]['scope']['inScope'])
        # 実入力は選択済みの値を、独立入力は継承を表す null を持つ。
        # 上限をそれぞれ検査してから、共通する表層とコアの全欄を比較する。
        steps = got['surface'].pop('effectiveProofSteps')
        require(type(steps) is int and steps == 100000, f'format{index}: effective proof steps')
        require(expected['surface'].pop('effectiveProofSteps') is None, f'format{index}: inherited proof steps')
        for key in ('package', 'coverageView'): expected['surface'][key] = got['surface'][key]
        # 末尾returnの継続型はRustではUnit。返す値とコアの比較は保持する。
        expected['surface']['body']['last']['expr']['returnE']['ret'] = {'base': {'name': 'Unit'}}
        require(got == expected, f'format{index}: independent surface/core differ')
    formatted, strings = [], 0
    def visit(value):
        nonlocal strings
        if isinstance(value, dict):
            if 'interpolation' in value:
                node = value['interpolation']
                strings += sum(p == 'stringExpr' for p in node['parts'])
                formatted.extend(p['formatted'] for p in node['parts'] if isinstance(p, dict) and 'formatted' in p)
            for child in value.values(): visit(child)
        elif isinstance(value, list):
            for child in value: visit(child)
    visit(data['corpus'])
    formatted_strings = sum(p['ty'] == {'base': {'name': 'String'}} for p in formatted)
    require(len(formatted) == manifest['formatted'] and formatted_strings == manifest['formattedString'],
            'formatted parts lost')
    # mixedの書式なしのStringだけがstringExprになる。
    formatted_string_fallback = strings - manifest['plainString']
    require(formatted_string_fallback == 0, 'formatted String fell back to stringExpr')
    heads = {p['name'] for p in data['builtins']['inputs'][0]['primitives'] if p['name'].startswith('%Format.')}
    expected_heads = {p['name'] for p in json.loads((FIXTURES / 'builtins.json').read_text())['inputs'][0]['primitives']
                      if p['name'].startswith('%Format.')}
    require(heads == expected_heads and len(heads) == 14, '14 exported format heads')
    # 合併済みの契約とNoFail・本体は個別宣言と同じままE2へ入る。
    file_input, individual = data['corpus']['inputs'][1:]
    for key in ('definitions', 'effects', 'ops', 'primOps', 'constants'):
        require(file_input[key] == individual[key], f'file uses: {key}')
    reports = {}
    for tool, files in TOOLS.items():
        selections = list(counts) if tool == 'surfaceCheck' else [None]
        reports[tool] = []
        for index, name in enumerate(selections):
            args = [directory / f'{f}.json' for f in files]
            if name is not None: args += ['golden', name]
            # 標準表との差で準備の段が断った入力は、原因の名前とともに分類して残す。全件の入口は、分類した拒否が
            # あっても残りの入力の照合を続ける（check_named.py の run_surface）。
            runner = checker['run_surface'] if tool.startswith('surface') else run
            report = runner(tool, args, directory / f'{tool}-{index}-report.json')
            if report is None:
                reports[tool].append({'preparationRejected': checker['PREPARATION_REJECTED'][-1]})
                continue
            if tool == 'desugarDiff':
                require(report['golden']['definitions'] == dict(matched=manifest['definitions'], mismatched=0,
                        outside=0, excluded=0) and not report['mismatches'], 'batch5 desugar')
            elif tool == 'builtinCheck':
                require(not report['errors'] and report['summaryMismatchCount'] == 0, 'batch5 builtins')
            elif tool.startswith('coverage'):
                require(report['matched'] == manifest[tool] and report['mismatched'] == 0 and
                        report['fuelExhausted'] == 0, f'{tool}: counts')
            elif tool == 'surfaceCheck': require(report['result'] == {'ok': True}, f'E2: {name}')
            else:
                expected, _ = checker['remaining_counts'](dict(matched=manifest['definitions'], mismatched=0,
                    outOfScope=0, tailMatchNormalized=0, lazyRestriction=0, preparationFailure=0), [], report, counts)
                require(report['counts'] == expected, 'batch5 E2 counts')
            reports[tool].append(report)
    if all('atoms' in reports['surfaceCheck'][i] for i in (1, 2)):
        require(reports['surfaceCheck'][1]['atoms'] == reports['surfaceCheck'][2]['atoms'],
                'file uses: E2 atoms differ')
    report_path.write_text(json.dumps(dict(inputs=counts, formatted=len(formatted), formattedString=formatted_strings,
        formattedStringFallback=formatted_string_fallback, formatHeads=sorted(heads), results=reports), indent=2) + '\n')
    print(f'batch5: {sum(counts.values())} definitions, {len(formatted)} formatted, '
          f'{formatted_strings} formatted String, {formatted_string_fallback} fallback; '
          f'six entries agree: {report_path}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust-dir', type=Path)
    parser.add_argument('--report', type=Path)
    args, rest = parser.parse_known_args()
    result = unittest.main(argv=[__file__, *rest], exit=False).result
    if not result.wasSuccessful(): raise SystemExit(1)
    if args.rust_dir:
        check_rust(args.rust_dir, args.report or args.rust_dir / 'exchange-results.json')
