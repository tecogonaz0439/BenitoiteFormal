#!/usr/bin/env python3
"""全比較の区間出力を隔て、全入力・報告・件数を manifest で照合する。"""
import argparse
from collections import Counter
import hashlib
import json
import os
import re
import runpy
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from repo_roots import formal_root, processor_root, redact_repository_paths
from interval_artifacts import (read, read_interval_report, input_header, input_rows, source_files, comparison_evidence, exclusion_rows,
                                EXCLUSION_REASONS, RETURN_COUNTS)

FORMAL = formal_root()
SOURCE_FILES = ('interval-summary.json', 'interval-manifest.json', 'interval-material.json',
                'interval-manifest-corpus.json', 'interval-observations.json')
SOURCE_DIRS = ('programs', 'identity', 'manifest/manifest-interval', 'range/interval',
               'vm/original', 'vm/instrumented', 'vm/range/original', 'vm/range/instrumented',
               'vm/shifts/original', 'vm/shifts/instrumented')
PROFILES = {'base', 'flow', 'width', 'range', 'domain'}
TOOLS = {'coverageDiff', 'coverageProgramDiff', 'desugarDiff', 'builtinCheck',
         'surfaceCheck', 'surfaceCheckAll'}
NEGATIVE_COMMON = {'integer', 'returnedInteger', 'returnedWidths', 'after', 'context', 'next', 'warnings'}
# 除外は理由ごとに四つの観測欄を壊し、一覧に無い理由は除外として通さない。
NEGATIVE_FIELDS = ('candidates', 'integer', 'width', 'independent')
NEGATIVE_EXCLUSION = {reason+'-'+field for reason in EXCLUSION_REASONS for field in NEGATIVE_FIELDS}
NEGATIVE_UNKNOWN = {'unknownExclusionReason', 'unknownOutsideReason'}
NEGATIVE_ALL = NEGATIVE_COMMON | NEGATIVE_EXCLUSION | NEGATIVE_UNKNOWN | {'independent', 'userWarnings', 'phasePosition'}
# 入力に該当の形がない場合だけ免除する。07-04 の表と保存済み入力で確認する。
NEGATIVE_ABSENT = {
    'programs': {'phasePosition'},
    'identity': NEGATIVE_EXCLUSION | NEGATIVE_UNKNOWN | {'phasePosition'},
    'manifest/manifest-interval': {'independent'},
    'range/interval': NEGATIVE_EXCLUSION | NEGATIVE_UNKNOWN | {'phasePosition'},
    **{name: NEGATIVE_EXCLUSION | NEGATIVE_UNKNOWN | {'independent', 'phasePosition'} for name in SOURCE_DIRS[4:]},
}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, separators=(',', ':')) + '\n')


def digest(path):
    result = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024*1024), b''):
            result.update(block)
    return result.hexdigest()


def directories(args):
    base = processor_root()
    paths = dict(interval=args.interval_dir, desugar=args.desugar_dir, coverage=args.coverage_dir)
    roots = {name: base / path for name, path in paths.items()}
    for name, path in roots.items():
        require('..' not in paths[name].parts and path == path.resolve(),
                name + ': output must not contain links or parent components')
        require(base in path.parents, name + ': output must stay inside the processor repository')
    require(base / 'target/interval-diff' in roots['interval'].parents,
            'interval output must stay inside target/interval-diff')
    for name, path in roots.items():
        for other, target in roots.items():
            if name != other:
                require(not path.is_relative_to(target), 'output directories must be disjoint')
    return roots


def prepare(roots):
    # PID の再利用や明示した古い出力先から成功報告を拾わない。
    for path in roots.values():
        require(not path.exists() or not any(path.iterdir()), 'output directory must be fresh')
    roots['interval'].mkdir(parents=True, exist_ok=True)


def collect(roots):
    output, desugar = roots['interval'], roots['desugar']
    programs = output/'programs'
    programs.mkdir()
    legacy = []
    # 単独では全 Top になる独立 identity も、全件と同じ集合で比較する。
    # 元の二 corpus と入力順を照合し、旧六入口のファイルを動かさない。
    for filename in SOURCE_FILES:
        header = None
        names = []
        key = 'name' if filename in ('interval-material.json', 'interval-manifest-corpus.json',
                                     'interval-observations.json') else 'input'
        for stem in ('named-programs', 'independent-program'):
            directory = desugar/(stem+'-interval')
            pairs = []

            def visit(row):
                if filename == 'interval-manifest.json':
                    pairs.append((row['group'], row['name']))
                if filename != 'interval-summary.json':
                    names.append(row[key] if key in row else (row['group'], row['name']))

            for source in source_files(directory/filename):
                # 本文を保持すると入力全体のメモリを要する。照合に要る鍵だけを残す（設計書 07-03「Recording and citing results」）。
                fields = input_header(source, visit)
                if header is None:
                    header = fields
                require(fields == header, 'source headers differ')
            if filename == 'interval-manifest.json':
                before = [(i['group'], i['name']) for i in input_rows(desugar/(stem+'-corpus.json'))]
                require(pairs == before, stem + ': legacy inputs differ')
                legacy.extend(dict(group=group, name=name) for group, name in before)
        require(len(names) == len(set(names)), 'duplicate program input')
        # 元の逐次書き出しを索引から読む。本文を再整形・複写しない。
        write(programs/filename, dict(kind='interval-source-index', version=1,
              sources=[os.path.relpath(desugar/(stem+'-interval')/filename, programs)
                       for stem in ('named-programs', 'independent-program')]))
    # 旧入力の全本文はすでに desugar 側へ保存されている。ここでは対応の順序を残す。
    write(output/'program-inputs.json', dict(inputs=legacy))
    # 実行前に入力を固定し、比較器の起動後の取り違えや書き換えも拒む。
    exported = [row for row in inventory(roots) if Path(row['path']).suffix in ('.json', '.bnt')
                and 'report' not in Path(row['path']).name and 'results' not in Path(row['path']).name]
    write(output/'input-manifest.json', dict(kind='formal-interval-inputs', version=1, artifacts=exported))


def verify_inputs(roots):
    saved = read(roots['interval']/'input-manifest.json')
    require(saved['kind'] == 'formal-interval-inputs' and saved['version'] == 1, 'input manifest version differs')
    require(saved['artifacts'], 'empty input manifest')
    current = {(row['root'], row['path']): row for row in inventory(roots)}
    keys = [(row['root'], row['path']) for row in saved['artifacts']]
    require(len(keys) == len(set(keys)), 'duplicate input manifest entry')
    for row, key in zip(saved['artifacts'], keys):
        require(current.get(key) == row, 'export input missing or hash differs: '+key[0]+'/'+key[1])


def require_source_evidence(sources, evidence):
    require(len(sources) == len(evidence) == len(SOURCE_DIRS), 'missing source evidence')
    negatives = set()
    for name, source, actual in zip(SOURCE_DIRS, sources, evidence):
        for field in ('nonBottomInformativeBodies', 'userWarnings'):
            require(int(source[field]) == actual[field], name + ': source evidence differs: '+field)
        for field in ('bodyReturns', 'independentReturns'):
            require(source[field] == actual[field], name + ': source return evidence differs: '+field)
        require(actual['nonBottomInformativeBodies'] > 0 or actual['userWarnings'] > 0 or
                actual['nonTopIndependentInputs'] > 0,
                name + ': no non-Bottom informative body, user warning or non-Top independent input')
        cases = set(source['negativeCases'])
        require(len(cases) == len(source['negativeCases']), name + ': duplicate negative case')
        require(cases <= NEGATIVE_ALL, name + ': unknown negative case')
        require(NEGATIVE_COMMON <= cases and NEGATIVE_ALL-NEGATIVE_ABSENT[name] <= cases,
                name + ': required negative cases missing: '+str(sorted(NEGATIVE_ALL-NEGATIVE_ABSENT[name]-cases)))
        absent = NEGATIVE_ABSENT[name]
        require('independent' not in absent or source['independentCandidates'] == 0,
                name + ': independent exemption has warning candidates')
        require('phasePosition' not in absent or not any(p['phase'] == 'discovery' for p in source['phaseStops']),
                name + ': phasePosition exemption has discovery stop')
        require(not ((NEGATIVE_EXCLUSION | NEGATIVE_UNKNOWN) & absent) or not source['excluded'],
                name + ': exclusion exemption has excluded definitions')
        negatives.update(cases)
    require(sum(e['nonBottomInformativeBodies'] for e in evidence) > 0,
            'no non-Bottom informative body across source collections')
    require(sum(e['bodyReturns']['nonTop'] + e['independentReturns']['nonTop'] for e in evidence) > 0,
            'no non-Top return range across source collections')
    require(NEGATIVE_ALL <= negatives, 'negative case union incomplete: '+str(sorted(NEGATIVE_ALL-negatives)))


def counts(roots):
    directory, desugar = roots['interval'], roots['desugar']
    comparison = directory/'comparison'
    profiles = read(comparison/'profile-manifest.json')
    require(set(profiles['requiredProfiles']) == PROFILES, 'required profiles differ')
    require({(p['profile'], p['mode']) for p in profiles['profiles']} ==
            {(p, m) for p in PROFILES for m in ('analyze', 'eval')}, 'missing profile/mode')
    require(len(profiles['profiles']) == 10, 'duplicate profile/mode')
    for p in profiles['profiles']:
        require(int(p['comparedCount']) > 0, 'empty independent comparison')
        if p['mode'] == 'analyze':
            require(p['excludedCount'] == '0', 'independent analysis exclusion')
    sources = read(comparison/'real-source-summary.json')
    require(len(sources) == len(SOURCE_DIRS), 'missing real source comparison')
    evidence = []
    for index, (source, name) in enumerate(zip(sources, SOURCE_DIRS)):
        require(source['rustLeanMatched'] and int(source['comparedBodies']) > 0 and
                int(source['informativeBodies']) > 0, name + ': empty/allTop source comparison')
        require(source['depthExcluded'] == source['phaseDepth'] == '0', name + ': depth exclusion')
        require(source == read(comparison/('real-source-'+str(index))/'source-analysis-summary.json'),
                name + ': source summary differs')
        manifests = input_rows(directory/name/'interval-manifest.json')
        observations = input_rows(directory/name/'interval-observations.json')
        totals = dict(nonBottomInformativeBodies=0, informativeBottomBodies=0,
                      nonTopIndependentInputs=0, userWarnings=0)
        returns = {field: Counter(dict.fromkeys(RETURN_COUNTS, 0)) for field in ('bodyReturns', 'independentReturns')}
        reports = [p for p in (comparison/('real-source-'+str(index))).glob('source-analysis-*.report.json')
                   if re.fullmatch(r'source-analysis-[0-9]+\.report\.json', p.name)]
        require(len(reports) == source['inputs'], name + ': source reports missing')
        require(sum(int(read(p)['comparedCount']) for p in reports) == int(source['comparedBodies']),
                name + ': source report counts differ')
        succeeded_count = 0
        for expected in manifests:
            outside = exclusion_rows(expected)
            if expected['checker'] == 'failed':
                require(not outside, name + ': unchecked input has exclusions')
                continue
            require(expected['checker'] == 'succeeded', name + ': invalid checker status')
            number = succeeded_count
            succeeded_count += 1
            observation = next(observations)
            require(observation['name'] == expected['input'], name + ': observation order differs')
            log = comparison/('real-source-'+str(index))
            stem = 'source-analysis-'+str(number)
            report_path = log/(stem+'.report.json')
            if outside:
                report = read(report_path)
                require(report['kind'] == 'source-analysis-with-exclusions', name + ': expected report with exclusions')
                children = [f'{stem}-definition-{i}.report.json'
                            for i in range(len(expected['definitions'])-len(outside))]
                require(report['definitionReports'] == children, name + ': source definition reports differ')
                for child in children:
                    read_interval_report(log/child)
            else:
                report = read_interval_report(report_path)
            require(report['matched'] and report['inputs'][0]['name'] == expected['input'] and
                    report['inputs'][0]['manifest'] == expected['manifest'] and
                    int(report['comparedCount']) == int(expected['counts']['analyzedBodies'])-int(expected['counts']['excludedBodies']),
                    name + ': source report/manifest differs')
            actual = comparison_evidence(expected, report, observation)
            for field in totals:
                totals[field] += actual[field]
            for field, counter in returns.items():
                counter.update(actual[field])
        require(source['inputs'] == succeeded_count, name + ': source input count differs')
        require(next(observations, None) is None, name + ': extra source observation')
        evidence.append(dict(totals, **returns))
    require_source_evidence(sources, evidence)
    arithmetic = read(comparison/'vm/vm-summary.json')
    ranged = read(comparison/'vm/range/range-vm-summary.json')
    shifts = read(comparison/'vm/shifts/shift-vm-summary.json')
    for summary in (arithmetic, ranged):
        require(summary['compared'] == len(summary['runs']) > 0, 'empty VM comparison')
    require(arithmetic['excluded'] == ranged['evaluationExcluded'] == 0, 'VM evaluation exclusion')
    require(shifts['compared'] > 0 and shifts['independentOnly'] > 0 and
            shifts['compared']+shifts['independentOnly'] == shifts['vmRuns'] == len(shifts['runs']),
            'shift comparison counts differ')
    require(sum(shifts['evaluationExcluded'].values()) == shifts['independentOnly'],
            'shift independent-only counts differ')
    # Log の公開利用が実交換の本文と六入口の成功報告の両方にあることを調べる。
    log_corpus = read(desugar/'batch3/g2/corpus.json')
    log_input = next(i for i in log_corpus['inputs'] if i['name'] == 'log-standard')
    def nodes(value):
        yield value
        if isinstance(value, dict):
            for child in value.values():
                yield from nodes(child)
        elif isinstance(value, list):
            for child in value:
                yield from nodes(child)
    require(any(isinstance(n, dict) and 'call' in n and
                'Log.formatRecord' in json.dumps(n['call']['callee']) for n in nodes(log_input)),
            'Log.formatRecord direct call missing')
    log_report = read(desugar/'batch3/g2-exchange-results.json')
    require(log_report['inputs'] == ['log-standard'] and set(log_report['results']) == TOOLS,
            'Log six-entry report missing')
    for name, sha in log_report['files'].items():
        require(digest(desugar/'batch3/g2'/(name+'.json')) == sha, 'Log input hash differs')
    return dict(**range_counts(desugar),
                profiles=profiles['profiles'], sourceDirectories=list(SOURCE_DIRS), realSources=sources,
                sourceEvidence=evidence,
                vm=dict(arithmetic=arithmetic['compared'], range=ranged['compared'],
                        rangeSelectedOut=ranged['selectedOut'], shifts=shifts['compared'],
                        shiftsIndependentOnly=shifts['independentOnly'],
                        shiftsExcluded=shifts['evaluationExcluded']),
                log=dict(input='log-standard', entries=sorted(TOOLS), inputHashes=log_report['files']))


# 範囲の予算の Lean で比べるケースのうち、標準表との差で準備の段に断られると期待するケースと原因。実際の拒否の集合と
# 完全に一致することを要求し、比べていたケースが拒否へ移っても、拒否されていたケースが比べるケースに戻っても失敗にする。
# Scope.ScopeError.At が標準表と揃ったため、2件の準備の成功を要求する。
EXPECTED_BUDGET_REJECTIONS = {}


def range_source_paths():
    processor_exchange = processor_root() / 'crates/benitoite-cli/tests/desugar_export'
    formal_exchange = FORMAL / 'exchange/desugar_export'
    return dict(source_expected=processor_exchange / 'range-sources/expected.json',
                report_expected=formal_exchange / 'range-sources/report-expected.json',
                report_inputs=processor_exchange / 'range-sources/report-inputs',
                budget_expected=processor_exchange / 'range-budget/expected.json')


def range_counts(desugar):
    # 型表だけの一致や、範囲の群が全Topへ戻る退行を最終manifestでも拒む。
    range_sources = read(desugar/'range-source-comparison/summary.json')
    require(range_sources['status'] == 'passed' and range_sources['groups'] > 0 and
            range_sources['definitions'] > 0 and range_sources['rejections'] > 0 and
            range_sources['excluded'] > 0, 'range source comparison missing or incomplete')
    require(set(range_sources['sixEntries']) == TOOLS and len(range_sources['sixEntries']) == len(TOOLS),
            'range source six entries missing or duplicated')
    require(range_sources['nonTopRanges'] and all(count > 0 for count in range_sources['nonTopRanges'].values()),
            'range source group all Top or absent')
    fixed = range_source_paths()
    source_expected_path = fixed['source_expected']
    source_expected = read(source_expected_path)['cases']
    accepted = {case['name']: case for case in source_expected if case['exit'] == 0}
    expected_rejections = {name: case['preparationRejected'] for name, case in accepted.items()
                           if 'preparationRejected' in case}
    checked = {name: case for name, case in accepted.items() if name not in expected_rejections}
    surface = range_sources['surfaceCheck']
    require(surface['counts'] == dict(matched=len(checked), mismatched=0,
                                      preparationRejected=len(expected_rejections)),
            'range source surface counts differ from independent expectations')
    rejected = [entry for entry in surface['outcomes'] if entry['outcome'] == 'preparationRejected']
    require(len(rejected) == len(expected_rejections) and
            {entry['name']: entry['causes'] for entry in rejected} == expected_rejections,
            'range source preparation rejections differ from independent expectations')
    require(range_sources['groups'] == len(checked) and
            range_sources['definitions'] == sum(case['definitions'] for case in checked.values()),
            'range source groups or all definition counts differ from independent expectations')
    required_ranges = {name: case for name, case in accepted.items() if case['nonTopRangesMinimum'] > 0}
    top_ranges = {name: case for name, case in accepted.items() if case['nonTopRangesMinimum'] == 0}
    require(set(range_sources['nonTopRanges']) == set(required_ranges) and
            all(range_sources['nonTopRanges'][name] == case['nonTopRanges']
                for name, case in required_ranges.items()), 'range source nonTop groups differ')
    require(set(range_sources['topCompatibility']) == set(top_ranges) and
            all(range_sources['topCompatibility'][name] >= case['nonTopRangesMinimum'] and
                ('nonTopRanges' not in case or range_sources['topCompatibility'][name] == case['nonTopRanges'])
                for name, case in top_ranges.items()), 'range source all-Top compatibility groups differ')
    require([(case['name'], case['definitions'], case['allDefinitionsChecked'])
             for case in range_sources['successes']] ==
            [(name, case['definitions'], True) for name, case in checked.items()],
            'range source definition manifest incomplete')
    report_expected_path = fixed['report_expected']
    report_cases = read(report_expected_path)['cases']
    require(range_sources['reportSubset'] == dict(inputs=len(report_cases),
            commands=sum(1 if case['expected'].get('doc') else 2 for case in report_cases), status='passed'),
            'fixed reporting subset comparison incomplete')
    budget = read(desugar/'range-budget-comparison/summary.json')
    require(len(budget['cases']) == 3 and
            len({case['name'] for case in budget['cases']}) == 3,
            'range budget cases missing or duplicated')
    # Lean で比べるケース（番号付けを終えた2件）は、比べたか、標準表との差（分類の表の原因）で準備の段に断られたかの
    # どちらかである。断られたケースは数えず、名前と原因を manifest の rangeBudgetPreparationRejected に残す。
    # 断られると期待するケースは EXPECTED_BUDGET_REJECTIONS に固定する。
    lean_budget_cases = [case for case in budget['cases'] if 'key' in case]
    compared_budget = [case for case in lean_budget_cases if case.get('lean') == 'compared']
    rejected_budget = [case for case in lean_budget_cases if case.get('lean') == 'preparationRejected']
    require(budget['success'] is True and budget['rustOnlyCases'] == 1 and
            len(lean_budget_cases) == len(compared_budget) + len(rejected_budget) == 2 and
            budget['leanComparedCases'] == budget['requiredReasonComparisons'] == len(compared_budget) and
            budget['leanPreparationRejectedCases'] == len(rejected_budget),
            'range budget comparison incomplete')
    gaps = runpy.run_path(str(FORMAL/'tests/test_range_sources.py'))['preparation_gaps']
    budget_rejections = []
    for case in rejected_budget:
        require(re.fullmatch(r'[a-z0-9-]+', case['name']) is not None, 'range budget case name')
        surface = [r for r in case['reports'] if r['tool'] == 'surfaceCheck']
        # 要約の分類を信用せず、準備の段の拒否の文（保存した記録）を分類の表で読み直す。分類の外の拒否は失敗にする。
        log = (desugar/'range-budget-comparison'/case['name']/'surfaceCheck.log').read_text()
        found = gaps(log)
        require(len(surface) == 1 and surface[0]['returncode'] == 2 and found is not None and
                surface[0]['preparationRejected'] == found,
                'range budget preparation rejection outside the classified causes: '+case['name'])
        budget_rejections.append(dict(name=case['name'], **found))
    require({r['name']: r['causes'] for r in budget_rejections} == EXPECTED_BUDGET_REJECTIONS,
            'range budget preparation rejections differ from the expected cases and causes')
    require(all(case['nonTopRangesWithoutCandidates'] > 0 and case['definitions'] > 0
                for case in lean_budget_cases),
            'range budget comparison empty or all Top')
    # 初稿を保持し、定義から訂正した期待値だけを現在の受け入れに使う。
    budget_expected = read(fixed['budget_expected'])['cases']
    stops = {case['name']: case.get('firstStopPreorderCorrection', {}).get(
        'value', case.get('firstStopPreorder')) for case in budget_expected}
    mismatches = [dict(name=case['name'], expected=case.get('firstStopPreorder'), actual=stops[case['name']])
                  for case in budget_expected if case.get('firstStopPreorder') != stops[case['name']]]
    require(budget['auxiliaryFirstStops'] == stops, 'range budget auxiliary stop differs from corrected expectation')
    require(budget['auxiliaryExpectedMismatches'] == mismatches and
            budget['auxiliaryExpectedMismatchCount'] == len(mismatches),
            'range budget auxiliary mismatch set differs')
    known_differences = read(desugar/'range-known-differences/summary.json')
    require(known_differences['success'] is True and
            known_differences['exclusions'] == {'E0711': 1, 'leanStringPrecision': 1},
            'range known exclusions differ')
    require(len(known_differences['cases']) == 3 and
            len({case['name'] for case in known_differences['cases']}) == 3 and
            sum(case['exclusion'] is None for case in known_differences['cases']) == 1,
            'range known exclusions or accepted control missing')
    return dict(rangeSources=range_sources,
                rangeSourceExpectedHashes=dict(sources=digest(source_expected_path), reports=digest(report_expected_path)),
                rangeBudgets=budget, rangeBudgetPreparationRejected=budget_rejections,
                rangeKnownDifferences=known_differences)


def inventory(roots):
    result = []
    for label, directory in sorted(roots.items()):
        # 相対の出力先でも断らないよう、解決済みのパスどうしで比べる。
        resolved = directory.resolve()
        for path in sorted(directory.rglob('*')):
            if path == roots['interval']/'manifest.json':
                continue
            require(path.resolve().is_relative_to(resolved), 'artifact link leaves output directory')
            require(not (path.is_symlink() and path.is_dir()), 'artifact directory must not be a link')
            if path.is_dir():
                continue
            row = dict(root=label, path=path.relative_to(directory).as_posix(),
                       bytes=path.stat().st_size, sha256=digest(path))
            if path.is_symlink():
                row['link'] = path.readlink().as_posix()
            result.append(row)
    require(result, 'empty artifact inventory')
    return result


def manifest(roots):
    directory = roots['interval']
    verify_inputs(roots)
    checks = runpy.run_path(str(FORMAL/'exchange/desugar_export/interval/check-manifest.py'))
    sources = []
    for index, name in enumerate(SOURCE_DIRS):
        output = directory/'manifests'/str(index)
        output.mkdir(parents=True)
        sources.append(dict(directory=name, **checks['check_source'](directory/name, output,
                       FORMAL/'.lake/build/bin/intervalDiff')))
    write(directory/'manifest-comparison.json',
          dict(realSources=sources, independent=checks['check_independent'](directory/'comparison')))
    write(directory/'manifest.json', dict(kind='formal-interval-run', version=1,
          directories={name: path.relative_to(processor_root()).as_posix() for name, path in roots.items()},
          counts=counts(roots), artifacts=inventory(roots)))


def verify_manifest_comparison(roots):
    directory = roots['interval']
    saved = read(directory/'manifest-comparison.json')
    checks = runpy.run_path(str(FORMAL/'exchange/desugar_export/interval/check-manifest.py'))
    require(saved['independent'] == checks['check_independent'](directory/'comparison'),
            'independent manifest comparison differs')
    require([row['directory'] for row in saved['realSources']] == list(SOURCE_DIRS),
            'real source manifest comparison order differs')
    for index, (name, row) in enumerate(zip(SOURCE_DIRS, saved['realSources'])):
        expected = checks['check_source'](directory/name, directory/'manifests'/str(index), None, read_back=True)
        require({key: value for key, value in row.items() if key not in ('directory', 'seconds')} ==
                {key: value for key, value in expected.items() if key != 'seconds'},
                name + ': real source manifest comparison differs')


def verify(roots):
    saved = read(roots['interval']/'manifest.json')
    require(saved['kind'] == 'formal-interval-run' and saved['version'] == 1, 'manifest version differs')
    require(saved['directories'] == {name: p.relative_to(processor_root()).as_posix() for name, p in roots.items()},
            'manifest directories differ')
    require(saved['artifacts'] == inventory(roots), 'artifact missing, added or hash differs')
    verify_inputs(roots)
    verify_manifest_comparison(roots)
    require(saved['counts'] == counts(roots), 'manifest counts differ')
    print('interval manifest: all inputs, reports, hashes and counts agree')


def _test_collect():
    import tempfile
    import tracemalloc

    with tempfile.TemporaryDirectory(prefix='formal-interval-test-') as temporary:
        roots = {name: Path(temporary)/name for name in ('interval', 'desugar', 'coverage')}
        for root in roots.values():
            root.mkdir()
        fixtures = []
        expected = {}
        # inputs の前後の欄、分割索引、UTF-8、読み込み境界をまたぐ本文を同じ入力で確かめる
        # （設計書 07-03「Test design principles」）。
        for stem, tag in (('named-programs', '本'), ('independent-program', '別')):
            prefix = stem+'-interval/'
            (roots['desugar']/prefix).mkdir()
            pairs = [{'group': 'golden', 'name': tag+str(i)} for i in range(640)]
            fixtures.append(('desugar', stem+'-corpus.json', dict(inputs=pairs)))
            fixtures.append(('desugar', prefix+'interval-summary.json', dict(inputs=pairs, version=1)))
            fixtures.append(('desugar', prefix+'interval-manifest.json', dict(kind='fixture', inputs=pairs, version=1)))
            fixtures.append(('desugar', prefix+'interval-material.json', dict(inputs=pairs, version=1)))
            fixtures.append(('desugar', prefix+'interval-manifest-corpus.json', dict(inputs=pairs, version=1)))
            fixtures.append(('desugar', prefix+'interval-observations.json',
                             dict(kind='interval-source-index', version=1, sources=['observations.json'])))
            fixtures.append(('desugar', prefix+'observations.json',
                             dict(kind='fixture', inputs=[dict(row, body='x'*8192+'あ') for row in pairs], version=2)))
        for label, path, payload in fixtures:
            data = (json.dumps(payload, ensure_ascii=False, separators=(',', ':'))+'\n').encode('utf-8')
            (roots[label]/path).write_bytes(data)
            expected[label, path] = data
        produced = {
            'programs/'+name: ('{"kind":"interval-source-index","version":1,"sources":'
                               '["../../desugar/named-programs-interval/'+name+'",'
                               '"../../desugar/independent-program-interval/'+name+'"]}\n').encode('utf-8')
            for name in SOURCE_FILES
        }
        pairs = ','.join('{"group":"golden","name":"'+tag+str(i)+'"}'
                         for tag in ('本', '別') for i in range(640))
        produced['program-inputs.json'] = ('{"inputs":['+pairs+']}\n').encode('utf-8')
        expected.update({('interval', path): data for path, data in produced.items()})
        artifacts = ','.join(
            '{"root":"'+label+'","path":"'+path+'","bytes":'+str(len(data))+
            ',"sha256":"'+hashlib.sha256(data).hexdigest()+'"}'
            for (label, path), data in sorted(expected.items())
        )
        produced['input-manifest.json'] = ('{"kind":"formal-interval-inputs","version":1,"artifacts":['+
                                           artifacts+']}\n').encode('utf-8')

        tracemalloc.start()
        try:
            collect(roots)
            _, peak = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        actual = {p.relative_to(roots['interval']).as_posix(): p.read_bytes()
                  for p in roots['interval'].rglob('*') if p.is_file()}
        require(actual == produced, 'interval collect output bytes differ')
        require(peak < 4 * 1024**2, f'interval collect retained whole documents: {peak} bytes')
        print(f'interval collect: {len(produced)} output files byte-identical; traced peak {peak} bytes')

        source = roots['desugar']/'independent-program-interval/interval-summary.json'
        for suffix, reason in ((b',"version":2}', 'source headers differ'),
                               (b',"version":1} null', 'extra data after object')):
            source.write_bytes(b'{"inputs":[]'+b' '*4096+suffix)
            with tempfile.TemporaryDirectory(dir=roots['interval'].parent) as trial:
                try:
                    collect(dict(roots, interval=Path(trial)))
                except (AssertionError, ValueError) as error:
                    require(reason in str(error), f'interval collect rejected for the wrong reason: {error}')
                else:
                    raise AssertionError(f'interval collect accepted: {reason}')
        print('interval collect: mismatched trailing header and trailing JSON rejected')


def main():
    if sys.argv[1:] == ['--self-test']:
        _test_collect()
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('prepare', 'collect', 'manifest', 'verify'))
    for name in ('interval', 'desugar', 'coverage'):
        parser.add_argument('--'+name+'-dir', required=True, type=Path)
    args = parser.parse_args()
    try:
        globals()[args.action](directories(args))
    except (AssertionError, OSError, KeyError, ValueError, StopIteration) as error:
        # 記録へ手元のパスを残さず、準備・照合の失敗を成功と区別する。
        message = redact_repository_paths(str(error), processor_marker='<repo>')
        parser.exit(2 if args.action == 'prepare' else 1, 'interval manifest failed: '+message+'\n')


if __name__ == '__main__':
    main()
