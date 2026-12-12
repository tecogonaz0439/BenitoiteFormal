"""独立した拒否入力を Rust の診断と Lean の二つの検査入口へ対応付ける。

交換と期待値は手書きであり、Rust の出力も Lean の出力も生成元にしない。
必須判定の cover と、効果上限の型付けの拒否は別々に照合する。
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import sys
import runpy
import subprocess
import time


def require(ok, message):
    if not ok:
        raise AssertionError(message)


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/check"))
from repo_roots import formal_root, processor_root, redact_repository_paths
sys.path.pop(0)

ROOT = formal_root()
HELPERS = runpy.run_path(str(Path(__file__).with_name('test_range_exchange.py')))
BIN = ROOT/'.lake/build/bin'
TOP = 'top'
TREE = {'path': {'tree': ['data']}}
EXACT = {'path': {'exact': ['data', 'a']}}
ROOT_TREE = {'path': {'tree': []}}
BACKUP = {'path': {'tree': ['backup']}}
EP = {'endpoint': {'host': {'name': {'exact': ['api', 'example', 'com']}}, 'ports': {'lo': 443, 'hi': 443}}}
EP_WIDE = {'endpoint': {'host': {'name': {'many': ['example', 'com']}}, 'ports': {'lo': 80, 'hi': 443}}}
UNIT = HELPERS['UNIT']
STR = HELPERS['STR']
KEY = {'definition': 'fn:901', 'surfacePreorder': 0}
UNIT_CORE = {'ret': {'value': {'const': {'value': 'unit'}}}}


def atom(name, range_):
    return HELPERS['atom'](name, range_)


def path_case(contract, dynamic=False):
    return HELPERS['check_path_def']('fn:901', HELPERS['local'](1) if dynamic else '/data/**',
        [contract], ('pattern', 'raw') if dynamic else ('raw',), (STR, STR) if dynamic else (STR,))


def widen_case(source, target):
    opaque = HELPERS['opaque']
    ty = opaque(HELPERS['REQUEST_IN'], target)
    call = HELPERS['prim_call']('Http.widenRequestIn', [source, target], ['request'], [HELPERS['local'](0)])
    body = {'bind': {'shadow': False, 'ty': ty, 'expr': call, 'rest': {'last': {'expr': 'unit'}}}}
    bound = HELPERS['core_app']('Http.widenRequestIn', [source, target], [HELPERS['core_var'](0)])
    core = {'letIn': {'bound': bound, 'body': copy.deepcopy(UNIT_CORE)}}
    return HELPERS['definition']('fn:901', HELPERS['header'](['value'], [opaque(HELPERS['REQUEST_IN'], source)], UNIT), body, core)


def effect_case(need, upper, effect='File.Read'):
    callee = HELPERS['definition']('fn:900', HELPERS['header']([], [], UNIT, [atom(effect, need)]),
        {'last': {'expr': 'unit'}}, copy.deepcopy(UNIT_CORE))
    call = {'call': {'callee': {'funName': {'name': 'fn:900', 'tys': [], 'effs': [], 'ranges': []}},
                    'labels': [], 'positions': [], 'args': []}}
    core = {'app': {'callee': {'fnRef': {'name': 'fn:900', 'tys': [], 'effs': [], 'ranges': []}}, 'args': []}}
    sample = HELPERS['definition']('fn:901', HELPERS['header']([], [], UNIT, [atom(effect, r) for r in upper]),
        {'last': {'expr': call}}, core)
    return [callee, sample]


# 期待する非Top件数は表層・コアの型の添字と呼び出しの範囲の列を手で数えた値である。
# scopeAcceptance の pattern/host の定義や候補の一覧は、この件数へ混ぜない。
EXPECTATIONS = {
    'required-not-covered': {'comparison': 'required', 'reason': 'notCovered', 'index': TREE, 'contract': EXACT,
                             'definitions': 1, 'nonTopRanges': 3},
    'required-unknown': {'comparison': 'required', 'reason': 'unknownSource', 'index': TOP, 'contract': TREE,
                         'definitions': 1, 'nonTopRanges': 3},
    # 仕様 01-06 は、関数の引数や宣言した戻り値の狭い型注釈だけでは局所の由来を与えないと定める。
    # これは現在の射影・拡大の精度の制限である（docs/todo の TODO-341）。
    # Lean の実入口 CheckAccept.acceptDef は OpenScopeAccept で元の引数の宣言型の範囲を選ぶ。
    # この入力では処理系が拒否し Lean が受理する向きの差を許す。
    'request-widen-rejected': {'comparison': 'rust-rejects-lean-accepts', 'reason': 'unknownSource',
                              'index': TOP, 'contract': EP, 'definitions': 1, 'nonTopRanges': 7},
    'effect-not-covered': {'comparison': 'typing', 'rustReason': 'notCovered', 'definitions': 2, 'nonTopRanges': 4},
    'effect-atomic': {'comparison': 'typing', 'rustReason': 'atomicCoverOnly', 'definitions': 2, 'nonTopRanges': 6},
    'effect-top': {'comparison': 'typing', 'rustReason': 'unknownSource', 'definitions': 2, 'nonTopRanges': 2,
                   'atomReasonExpected': 'unknownSource'},
    'effect-top-exceeded': {'comparison': 'typing', 'rustReason': 'unknownSource', 'definitions': 2, 'nonTopRanges': 2,
                            'atomReasonExpected': 'budgetExceeded'},
    'required-not-covered-accepted': {'comparison': 'accepted', 'definitions': 1, 'nonTopRanges': 3},
    'required-unknown-accepted': {'comparison': 'accepted', 'definitions': 1, 'nonTopRanges': 0},
    'request-widen-rejected-accepted': {'comparison': 'accepted', 'definitions': 1, 'nonTopRanges': 0},
    'effect-not-covered-accepted': {'comparison': 'accepted', 'definitions': 2, 'nonTopRanges': 4},
    'effect-atomic-accepted': {'comparison': 'accepted', 'definitions': 2, 'nonTopRanges': 4},
    'effect-top-accepted': {'comparison': 'accepted', 'definitions': 2, 'nonTopRanges': 0},
    'atomic-union-rejected': {'comparison': 'typing', 'definitions': 2, 'nonTopRanges': 6,
                             'meaning': '0..9 を0..4と5..9の和で受理しない'},
    'atomic-left-accepted': {'comparison': 'accepted', 'definitions': 2, 'nonTopRanges': 6},
    'atomic-right-accepted': {'comparison': 'accepted', 'definitions': 2, 'nonTopRanges': 6},
}


def fixtures():
    ep = lambda lo, hi: {'endpoint': {'host': copy.deepcopy(EP['endpoint']['host']), 'ports': {'lo': lo, 'hi': hi}}}
    defs = {
        'required-not-covered': [path_case(EXACT)],
        'required-unknown': [path_case(TREE, True)],
        'request-widen-rejected': [widen_case(EP, EP_WIDE)],
        'effect-not-covered': effect_case(ROOT_TREE, [TREE]),
        'effect-atomic': effect_case(ROOT_TREE, [BACKUP, TREE]),
        'effect-top': effect_case(TOP, [ROOT_TREE]),
        'effect-top-exceeded': effect_case(TOP, [ROOT_TREE]),
        'required-not-covered-accepted': [path_case(TREE)],
        'required-unknown-accepted': [path_case(TOP, True)],
        'request-widen-rejected-accepted': [widen_case(TOP, TOP)],
        'effect-not-covered-accepted': effect_case(ROOT_TREE, [ROOT_TREE]),
        'effect-atomic-accepted': effect_case(ROOT_TREE, [ROOT_TREE]),
        'effect-top-accepted': effect_case(TOP, [TOP]),
        'atomic-union-rejected': effect_case(ep(0, 9), [ep(0, 4), ep(5, 9)], 'Http.Connect'),
        'atomic-left-accepted': effect_case(ep(0, 4), [ep(0, 4), ep(5, 9)], 'Http.Connect'),
        'atomic-right-accepted': effect_case(ep(5, 9), [ep(0, 4), ep(5, 9)], 'Http.Connect'),
    }
    inputs, tables, stdlib = [], [], []
    for name, definitions in defs.items():
        input_ = HELPERS['corpus_input'](name, {}, HELPERS['WIDE'])
        input_['definitions'] = definitions
        if name == 'effect-top-exceeded':
            input_['scopeAcceptance']['limits'] = copy.deepcopy(input_['scopeAcceptance']['limits'])
            input_['scopeAcceptance']['limits']['body']['operations'] = 0
        table = HELPERS['builtin_input'](name, ('Http.widenRequestIn',), ('File.Read', 'Http.Connect'))
        inputs.append(input_)
        tables.append(table)
        stdlib.append(HELPERS['stdlib_input'](name))
    standard = HELPERS['STANDARD_TABLE']
    return {'corpus': {'version': 23, 'standardTable': standard,
                       'annotations': {'tailMatch': [0, 0]}, 'inputs': inputs},
            'builtins': {'version': 10, 'standardTable': standard, 'inputs': tables},
            'stdlib': {'version': 10, 'standardTable': standard, 'inputs': stdlib}}



def write_inputs(directory):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    paths = {}
    for name, value in {**fixtures(), 'expected': EXPECTATIONS}.items():
        path = directory/(name+'.json')
        encoded = json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2)+'\n'
        if path.exists():
            require(path.read_text() == encoded, ('frozen input differs', name))
        else:
            path.write_text(encoded)
        paths[name] = path
    rows = [{'path': p.name, 'bytes': p.stat().st_size, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
            for p in paths.values()]
    (directory/'manifest.json').write_text(json.dumps({'basis': '比較前に独立に手書き。出力から生成しない',
        'keyCorrespondence': {'fn:901': 'sample', 'surfacePreorder': 0}, 'artifacts': rows}, ensure_ascii=False, indent=2)+'\n')
    return paths


def invoke(tool, paths, output, name, selected=False):
    report = output/(name+'-'+tool+'.json')
    # 前回の報告を読まないよう、起動の前に消す。入口が報告を書かずに終われば下の require で止まる。
    report.unlink(missing_ok=True)
    args = [str(paths[key]) for key in ('corpus', 'builtins', 'stdlib')]
    if tool == 'surfaceCheck':
        args.extend(['golden', name])
    args.append(str(report))
    if selected:
        args.append('fn:901')
    start = time.monotonic()
    process = subprocess.run([str(BIN/tool), *args], text=True, capture_output=True, timeout=30)
    elapsed = time.monotonic()-start
    log = redact_repository_paths(process.stdout+process.stderr)
    (output/(name+'-'+tool+'.log')).write_text(log.replace(str(Path.home()), '<home>'))
    require(report.exists(), (tool, name, process.returncode, process.stderr))
    return process.returncode, json.loads(report.read_text()), elapsed


def one_input(paths, name, output):
    directory = output/'inputs'/name
    directory.mkdir(parents=True, exist_ok=True)
    result = {}
    for field in ('corpus', 'builtins', 'stdlib'):
        value = json.loads(paths[field].read_text())
        value['inputs'] = [x for x in value['inputs'] if x['name'] == name]
        require(len(value['inputs']) == 1, 'test_range_rejections.py:171: requirement failed')
        target = directory/(field+'.json')
        target.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2)+'\n')
        result[field] = target
    return result


def compare_contract_counterparts(exports, output):
    """独立交換と実ソースの実行に関わる全欄を、明示の対応で照合する。"""
    sources = processor_root()/'crates/benitoite-cli/tests/desugar_export/range-sources'
    expected = json.loads((sources/'contract-counterparts/expected.json').read_text())
    results = []
    for case in expected['cases']:
        name = case['name']
        original = (sources/(name+'.bnt')).read_text()
        for before, after in case['changes']:
            require(original.count(before) == 1, (name, 'ambiguous contract edit'))
            original = original.replace(before, after)
        source = sources/'contract-counterparts'/case['file']
        require(source.read_text() == original and hashlib.sha256(source.read_bytes()).hexdigest() == case['sha256'],
                (name, 'counterpart changed outside its declared contract edits'))
        directory = Path(exports)/'contract-counterparts'/name
        corpus = json.loads((directory/'named-programs-corpus.json').read_text())
        sidecar = json.loads((directory/'named-programs-stdlib.json').read_text())
        require(corpus['version'] == 23 and sidecar['version'] == 10
                and corpus['standardTable'] == sidecar['standardTable'], name)
        require(len(corpus['inputs']) == 1 and len(corpus['inputs'][0]['definitions']) == 1, name)
        actual = corpus['inputs'][0]['definitions'][0]['scope']['inScope']
        independent = next(i for i in fixtures()['corpus']['inputs'] if i['name'] == name)
        hand = independent['definitions'][0]['scope']['inScope']
        refs, = sidecar['inputs']
        type_names = {local: key for row in refs['standardRefs'] if row['kind'] == 'data'
                      for local, key in [row['keys']]}

        def normalize(value):
            if isinstance(value, list):
                return [normalize(v) for v in value]
            if not isinstance(value, dict):
                return value
            if 'data' in value:
                ty = value['data']
                label = type_names.get(ty['name'], ty['name'])
                # 独立交換の ScopeError は標準の名前の data で置く。同じ標準の宣言へ対応させる。
                if label in ('ScopeError', HELPERS['SCOPE_ERROR_NAME']):
                    require(ty['args'] == [], (name, 'ScopeError type arguments'))
                    return {'declaredType': 'ScopeError'}
                return {'data': {**ty, 'name': label, 'args': normalize(ty['args'])}}
            if 'lastBind' in value:
                return normalize({'bind': {**value['lastBind'], 'rest': {'last': {'expr': 'unit'}}}})
            result = {}
            for key, child in value.items():
                if key == 'ix':
                    require(isinstance(child, dict) and set(child) == {'fixed'}, (name, 'unexpected range variable'))
                    result[key] = {'fixed': '<contract>'}
                elif key == 'ranges':
                    result[key] = ['<contract>']*len(child)
                else:
                    result[key] = normalize(child)
            return result

        # packageとcoverageViewは独立交換と実ソースで異なる環境のメタデータ。
        # 契約・宣言名の対応・lastBindのUnit展開以外は本体と型の全欄を比較する。
        fields = {'surface': ('header', 'body', 'dictParams', 'implementation', 'method', 'supers'),
                  'core': ('header', 'body', 'lambdaEffects', 'supers')}
        projected = lambda definition: {part: {field: normalize(definition[part][field])
                                               for field in wanted} for part, wanted in fields.items()}
        a, b = projected(actual), projected(hand)
        require(a == b, (name, 'contract-independent structure differs', a, b))
        (output/(name+'-contract-structure.json')).write_text(json.dumps(a, ensure_ascii=False, indent=2)+'\n')
        results.append(dict(name=name, matched=True, fields=fields, sourceSha256=case['sha256'],
            rustDefinition=corpus['inputs'][0]['definitions'][0]['name'], independentDefinition='fn:901'))
    return dict(status='passed', cases=results, comparisons=len(results),
        scope='型と本体の全欄。契約・宣言同一性・lastBindのUnit展開を正規化。package/coverageViewは環境メタデータとして対象外')


def check_source_only_rejections(rust):
    source_only = []
    source_expected = json.loads((processor_root()/'crates/benitoite-cli/tests/desugar_export/range-sources/expected.json').read_text())
    for case in source_expected['cases']:
        if case.get('comparison') != 'source-only-required':
            continue
        actual = rust[case['name']]
        require(actual['accepted'] is False and len(actual['diagnostics']) == 1, (case['name'], actual))
        diagnostic = actual['diagnostics'][0]
        require(diagnostic['code'] == 'E0519', (case['name'], diagnostic))
        scope = diagnostic['data']['scope']
        require(scope['reason'] == case['reason'], (case['name'], diagnostic))
        require(scope['known'] == [{'kind': 'all'}], (case['name'], diagnostic))
        source_only.append(dict(name=case['name'], rustCode='E0519', rustReason=case['reason'], requiredIndex='top', comparison='Rust実ソースの手書き拒否期待'))
    return source_only


def check_rust_rejection(name, expected, observed):
    require(observed['accepted'] is False, (name, observed))
    if expected['comparison'] == 'rust-rejects-lean-accepts':
        require(len(observed['diagnostics']) == 1, (name, observed['diagnostics']))
    diagnostics = [d for d in observed['diagnostics'] if d['code'] == 'E0519']
    require(len(diagnostics) == 1, (name, diagnostics))
    scope = diagnostics[0]['data']['scope']
    reason = expected['reason'] if 'reason' in expected else expected['rustReason']
    require(scope['reason'] == reason, (name, reason, diagnostics[0]))
    row = {'rustReason': scope['reason'], 'rustCode': 'E0519'}
    if expected['comparison'] in ('required', 'rust-rejects-lean-accepts'):
        definition, preorder = scope['definition'], scope['surfacePreorder']
        require(definition == 'sample' and 'definitionKind' not in scope
                and type(preorder) is int and preorder == KEY['surfacePreorder'], (name, scope))
        # 理由だけでなく、必須の判定で選んだ上限を照合する（設計書 02-10「Internal representation of diagnostics」）。
        # 独立交換の期待値を公開 JSON の構造へ写す。Top と上限の配列がない場合を区別する。
        index = expected['index']
        if index == TOP:
            bound = {'kind': 'all'}
        else:
            [(kind, parts)] = index['path'].items()
            bound = {'kind': {'tree': 'pathTree', 'exact': 'pathExact'}[kind], 'path': '/'+'/'.join(parts)}
        require(scope['known'] == [bound], (name, scope['known'], [bound]))
        row['sourceKey'] = {'definition': definition, 'surfacePreorder': preorder}
        row['requiredIndex'] = index
        row['contract'] = expected['contract']
    else:
        row['reasonComparison'] = 'E0519と型付け拒否の一致。cover理由の直接一致とは数えない'
        if name in ('effect-top', 'effect-top-exceeded'):
            row['leanAtomReasonExpected'] = expected['atomReasonExpected']
            row['leanAtomReasonObserved'] = None
            row['reasonNote'] = '入口の被覆不足の診断は、原子の由来や予算を区別しない'
    return row


def run_rejections(exports, output):
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    counterparts = compare_contract_counterparts(exports, output)
    paths = write_inputs(output/'independent')
    observed = json.loads((Path(exports)/'rust-observed.json').read_text())
    if isinstance(observed, dict):
        observed = observed.get('inputs', observed.get('cases'))
    rust = {row['name']: row for row in observed}
    source_only = check_source_only_rejections(rust)
    outcomes = []
    for name, expected in EXPECTATIONS.items():
        current = one_input(paths, name, output)
        exit_, dd, elapsed_dd = invoke('desugarDiff', current, output, name)
        count = expected['definitions']
        require(exit_ == 0, (name, dd))
        require(dd['golden']['definitions'] == dict(matched=count, mismatched=0, outside=0, excluded=0), (name, dd))
        require(dd['nonTopRanges'] == expected['nonTopRanges'], (name, 'desugar ranges', dd['nonTopRanges']))
        exit_, sa, elapsed_sa = invoke('surfaceCheckAll', current, output, name)
        # 標準表との差（分類の表の原因）で準備の段が断った入力は、原因とともに分類して残す。
        gaps = (runpy.run_path(str(Path(__file__).with_name('test_range_sources.py')))['classified_all'](
            sa, json.loads(current['corpus'].read_text())) if exit_ == 2 else None)
        if gaps is not None:
            outcomes.append({'name': name, 'comparison': expected['comparison'], 'preparationRejected': gaps,
                             'definitions': count, 'nonTopRanges': expected['nonTopRanges']})
            continue
        rejected = {'required': True, 'typing': True, 'accepted': False,
                    'rust-rejects-lean-accepts': False}[expected['comparison']]
        require(exit_ == int(rejected), (name, sa))
        require(sa['nonTopRanges'] == expected['nonTopRanges'], (name, 'surface ranges', sa['nonTopRanges']))
        counts = sa['counts']
        require(counts['matched'] == count-int(rejected) and counts['mismatched'] == int(rejected), (name, counts))
        require(all(counts[k] == 0 for k in ('tailMatchNormalized', 'outOfScope', 'lazyRestriction', 'preparationFailure')), (name, counts))
        exit_, sc, elapsed_sc = invoke('surfaceCheck', current, output, name, True)
        require(exit_ == int(rejected), (name, sc))
        actual = sc['result']
        if not rejected:
            require(actual == {'ok': True}, (name, actual))
        elif expected['comparison'] == 'required':
            require(actual == {'ok': False, 'cover': {'key': KEY, 'reason': expected['reason']}}, (name, actual))
            outcome = next(o for o in sa['outcomes'] if o['category'] == 'mismatched')
            text = json.dumps(outcome)
            require('required check is not covered:' in text and expected['reason'] in text, (name, outcome))
        else:
            require('cover' not in actual and actual['ok'] is False, (name, actual))
            # 各固定例は、同じ効果名の原子を宣言の範囲が覆えない。
            reason = 'declared effect range does not cover the inferred range'
            require(actual['error'] == {'reason': reason, 'path': [0, 1, 1]}, (name, actual))
            outcome = next(o for o in sa['outcomes'] if o['category'] == 'mismatched')
            require(outcome['error']['reason'] == reason and outcome['error']['path'] == [0, 1, 1],
                    (name, outcome))
        row = {'name': name, 'comparison': expected['comparison'], 'lean': actual,
               'definitions': count, 'nonTopRanges': expected['nonTopRanges'],
               'seconds': {'desugarDiff': elapsed_dd, 'surfaceCheckAll': elapsed_sa, 'surfaceCheck': elapsed_sc}}
        if expected['comparison'] == 'rust-rejects-lean-accepts':
            require(name in rust, (name, 'missing Rust diagnosis for the accepted difference'))
        if name in rust:
            row.update(check_rust_rejection(name, expected, rust[name]))
        if name == 'effect-top-exceeded':
            provenance = json.loads((Path(exports)/'effect-top-exceeded-provenance.json').read_text())
            require(provenance['numberingComplete'] and provenance['lastRunExceeded'], provenance)
            row['rustProvenance'] = provenance
            row['leanProvenance'] = {'bodyOperationsLimit': 0, 'lastRunExceededByDefinition': True,
                'atomFailureByDefinition': 'budgetExceeded', 'atomFailureObserved': None}
        outcomes.append(row)
    # 拒否の独立入力は標準表に合わせた固定入力なので、準備の段で分類される入力はない（あれば検査器の拒否を確かめていない）。
    require(not [o['name'] for o in outcomes if 'preparationRejected' in o],
            ('independent rejection inputs rejected at preparation', [o['name'] for o in outcomes if 'preparationRejected' in o]))
    require(sum(o['comparison'] == 'required' for o in outcomes) == 2, 'required rejection comparisons')
    require(sum(o['comparison'] == 'rust-rejects-lean-accepts' for o in outcomes) == 1, 'approved direction of difference')
    require(sum(o['comparison'] == 'typing' for o in outcomes) == 5, 'test_range_rejections.py:257: requirement failed')
    main = [o for o in outcomes if o['name'] in rust]
    require(len(main) == 7, 'test_range_rejections.py:259: requirement failed')
    summary = {'status': 'passed', 'contractCounterparts': counterparts, 'groups': len(outcomes), 'sourceRejections': 7+len(source_only), 'sourceOnlyRejections': source_only,
        'requiredIndependentExpectationComparisons': 2, 'requiredSameInputDirectComparisons': 0, 'typingRejectionComparisons': 4,
        'rustRejectsLeanAccepts': 1,
        'independentAtomicUnionRejections': 1, 'acceptedCounterparts': 8,
        'definitions': sum(o['definitions'] for o in outcomes), 'nonTopRanges': sum(o['nonTopRanges'] for o in outcomes),
        'preparationRejected': sum('preparationRejected' in o for o in outcomes), 'outcomes': outcomes}
    (output/'summary.json').write_text(json.dumps(summary, ensure_ascii=False, indent=2)+'\n')
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--freeze', type=Path)
    parser.add_argument('--exports', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.freeze:
        write_inputs(args.freeze)
    else:
        require(args.exports and args.output, 'test_range_rejections.py:278: requirement failed')
        print(json.dumps(run_rejections(args.exports, args.output), ensure_ascii=False))


if __name__ == '__main__':
    main()
