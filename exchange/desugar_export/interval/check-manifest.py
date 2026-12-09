#!/usr/bin/env python3
"""独立期待値と実ソースを分け、関係定義の全列挙を Lean の実入口と照合する。

通常の予算での解析値・消費・警告および VM の観測は、manifest の照合とは別に比較する。
この検査の操作上限0の読者入力を解析比較の成功に数えない。
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import time
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[3]/"scripts/check"))
from repo_roots import formal_root
from interval_artifacts import (read, input_rows, source_files, exclusion_rows, exclusions,
                                observed_bodies, validate_coverage, read_interval_report)


def check_source(directory, output, executable, legacy=None, supplemental=(), *, read_back=False):
    manifests = input_rows(directory/'interval-manifest.json')
    materials = input_rows(directory/'interval-material.json')
    observations = input_rows(directory/'interval-observations.json')
    names, mirrored, expected, rejected = set(), [], [], []
    counts = Counter()
    for row in manifests:
        pair = (row['group'], row['name'])
        assert pair not in names, ('duplicate manifest input', pair)
        names.add(pair)
        if row['group'] not in supplemental:
            mirrored.append(pair)
        outside = exclusion_rows(row)
        counts.update({key: int(value) for key, value in row['counts'].items()})
        if row['checker'] == 'failed':
            assert not outside, ('unchecked input has exclusions', row['name'])
            continue
        assert row['checker'] == 'succeeded' and row['enumerationComplete'], ('incomplete enumeration', pair)
        material, observation = next(materials), next(observations)
        assert material['name'] == observation['name'] == row['input']
        excluded = exclusions(row, observation)
        excluded_names = {e['definition'] for e in excluded}
        roots = [definition for module in material['modules'] for definition in module['definitions']]
        assert [r['name'] for r in roots] == [r['source']['name'] for r in row['definitions'] if r['source']['name'] not in excluded_names]
        assert int(row['counts']['inputDefinitions']) == len(roots)+len(excluded)
        assert row['manifest'] == [body for definition in row['definitions'] for body in definition['manifest']], 'source body manifest order'
        assert len(row['manifest']) == len(set(row['manifest'])) == int(row['counts']['allBodies'])
        validate_coverage(row, observed_bodies(observation))
        for field, flag in [('topBodies', 'top'), ('bottomBodies', 'bottom'),
                            ('informativeBodies', 'informative'), ('depthBodies', 'depth')]:
            assert sum(body[flag] is True for body in row['bodies']) == int(row['counts'][field]), (row['name'], field)
        for body in row['bodies']:
            if body['valueAvailable']:
                # 除外した本体には交換できる型が無く、値の範囲の検査は exclusions が行う。
                is_excluded = any(body['definition'] in e['bodies'] for e in excluded)
                assert is_excluded or body['top'] is not None
            else:
                assert not body['informative']
        excluded_bodies = {b for e in excluded for b in e['bodies']}
        expected.append((row['input'], [b for b in row['manifest'] if b not in excluded_bodies], len(roots)))
        rejected.extend(dict(input=row['input'], **entry) for entry in excluded)
    assert next(materials, None) is None and next(observations, None) is None
    assert expected and counts['informativeBodies'] > 0, 'empty or allTop source observations'
    if legacy is not None:
        assert [(r['group'], r['name']) for r in input_rows(legacy)] == mirrored, 'legacy input manifest differs'

    # 索引の順に元の読者入力を渡す。全件の文書を一プロセスに読み込まない。
    inputs = list(source_files(directory/'interval-manifest-corpus.json'))
    seen = iter(expected)
    started = time.monotonic()
    for index, source in enumerate(inputs):
        filename = 'source-manifest.report.json' if len(inputs) == 1 else f'source-manifest-{index}.report.json'
        report_path = output/filename
        if not read_back:
            process = subprocess.run([str(executable), 'analyze', str(source), str(report_path)],
                                     capture_output=True, text=True, timeout=180)
            assert process.returncode == 1 and report_path.is_file(), (source, process.returncode, process.stderr)
        report = read_interval_report(report_path)
        assert report['matched'] is True and report['accepted'] is False, report
        assert report['comparedCount'] == '0' and report['informativeCount'] == '0'
        assert report['acceptanceReasons'] == ['emptyComparison', 'allTop']
        assert report['excludedCount'] == '0' and report['phaseDepthCount'] == '0'
        for actual in report['inputs']:
            name, bodies, roots = next(seen)
            assert actual['name'] == name
            assert bodies == actual['manifest'], (name, actual['manifest'])
            assert actual['bodies'] == []
            assert [body['definition'] for body in actual['unproducedBodies']] == bodies
            assert all(not body['mismatches'] for body in actual['unproducedBodies'])
            assert int(actual['counts']['inputDefinitions']) == roots
    assert next(seen, None) is None, 'missing manifest reader input'
    return dict(inputs=len(names), excluded=rejected, counts=dict(counts), manifestMatched=True,
                readerExit=1, seconds=round(time.monotonic()-started, 3),
                legacyInputCount=len(mirrored) if legacy is not None else None,
                supplementalSourceCount=sum(group in supplemental for group, _ in names),
                legacyInputsPreserved=True if legacy is not None else None,
                rustAnalysisCompared=False, vmCompared=False)


def check_independent(directory):
    results = []
    for selection in read(directory/'fuel-selection.json'):
        profile = selection['profile']
        attempt = len(selection['attempts'])-1
        label = profile+'-analyze-'+str(attempt)
        input_name = label+'.input.json'
        if profile == 'flow-containers':
            label, input_name = 'fuel-selected', 'fuel-selected.json'
        corpus = read(directory/input_name)
        report = read_interval_report(directory/(label+'.report.json'))
        assert report['matched'] and report['accepted'] and int(report['informativeCount']) > 0
        assert report['excludedCount'] == '0' and report['phaseDepthCount'] == '0'
        roots = bodies = 0
        for source, actual in zip(corpus['inputs'], report['inputs']):
            expected = [d['name'] for module in source['modules'] for d in module['definitions']]
            expected += [body['definition'] for body in source.get('expectedBodies', [])]
            assert len(expected) == len(set(expected))
            assert set(expected) == set(actual['manifest']), (profile, source['name'])
            roots += sum(len(module['definitions']) for module in source['modules'])
            bodies += len(expected)
        assert len(corpus['inputs']) == len(report['inputs'])
        assert str(roots) == report['profileManifest']['definitionCount']
        assert str(bodies) == report['profileManifest']['bodyCount'] == report['comparedCount']
        results.append(dict(profile=report['profile'], label=profile, inputs=len(corpus['inputs']), definitions=roots,
                            bodies=bodies, informative=int(report['informativeCount']), manifestMatched=True))
    assert {row['profile'] for row in results} == {'base', 'flow', 'width', 'range', 'domain'}
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-dir', required=True, type=Path)
    parser.add_argument('--independent-dir', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--legacy-corpus', type=Path)
    parser.add_argument('--supplemental-group', action='append', default=[])
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    executable = formal_root()/'.lake/build/bin/intervalDiff'
    result = dict(realSource=check_source(args.source_dir, args.output, executable, args.legacy_corpus, args.supplemental_group),
                  independent=check_independent(args.independent_dir))
    (args.output/'manifest-comparison.json').write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
    print(json.dumps(result, ensure_ascii=False))


if __name__ == '__main__':
    main()
