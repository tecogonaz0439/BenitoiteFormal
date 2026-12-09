#!/usr/bin/env python3
"""実ソースの区間比較で、分割前と保存物が同じことを確かめる。"""
import argparse
import gzip
import hashlib
import io
import json
import tempfile
from pathlib import Path

from interval_source_compare import exercise
from test_interval_exchange import FORMAL, INTERVAL_EXCHANGE_VERSION, Runner, read_interval_report


FIXTURES = Path(__file__).with_name('interval-source-validation')


def write(path, document):
    path.write_text(json.dumps(document, ensure_ascii=False, separators=(',', ':')), encoding='utf-8')


def prepare(root):
    large, small = (root/name for name in ('large', 'small'))
    for folder in (large, small):
        folder.mkdir()
    # 書き出しと同じくヘッダーは inputs の前後に置く。付加欄は照合値を変えず、
    # 複数の入力をまとめたときにだけ分割を必要とする（設計書 07-03「Test design principles」）。
    padding = [{'備考': '日本語、括弧 [ ] } と引用 "', '番号': number} for number in range(55_000)]
    for role in ('manifest', 'material', 'observations'):
        filename = f'interval-{role}.json'
        template = json.loads((FIXTURES/filename).read_bytes())
        for folder, numbers in ((large, (0, 1, 2)), (small, (3,))):
            rows = []
            for number in numbers:
                name = f'独立-{number}'
                row = dict(template['inputs'][0])
                if role == 'manifest':
                    row.update(name=name, input='golden:'+name)
                else:
                    row.update(name='golden:'+name)
                if role != 'material' and folder == large:
                    row['備考'] = padding
                rows.append(row)
            if folder == large and role == 'manifest':
                rows.append(dict(group='golden', name='検査失敗', checker='failed', excluded=[],
                                 counts=dict(excludedDefinitions='0', excludedBodies='0')))
            write(folder/filename, dict(template, inputs=rows))
        write(root/filename, dict(kind='interval-source-index', version=1,
                                  sources=[f'{folder.name}/{filename}' for folder in (large, small)]))
    return large/'interval-observations.json', large/'interval-manifest.json'


def previous_corpus_bytes(raw):
    # 固定指紋と比べる前に、この試料で変更した版と空の宣言だけを検査して戻す。
    doc = json.loads(raw)
    assert doc['kind'] == 'interval-corpus' and doc['version'] == INTERVAL_EXCHANGE_VERSION
    [entry] = doc['inputs']
    [module] = entry['modules']
    [definition] = module['definitions']
    assert definition['rangeParams'] == []
    version = f'"version":{INTERVAL_EXCHANGE_VERSION}'.encode()
    assert raw.count(version) == raw.count(b'"rangeParams":[],') == 1
    return raw.replace(version, b'"version":2', 1).replace(b'"rangeParams":[],', b'', 1)


def gzip_bytes(raw):
    output = io.BytesIO()
    with gzip.GzipFile(filename='', mode='wb', fileobj=output, mtime=0) as zipped:
        zipped.write(raw)
    return output.getvalue()


def snapshot(directory):
    # その他の欄・並び・出力の空白は元の指紋で照合する。
    result = []
    for p in sorted(directory.iterdir()):
        raw = p.read_bytes()
        if p.suffix == '.gz':
            contents = gzip.decompress(raw)
            assert raw == gzip_bytes(contents), p
            raw = gzip_bytes(previous_corpus_bytes(contents))
        elif p.name.endswith('.report.json'):
            read_interval_report(p)
            version = f'"version": {INTERVAL_EXCHANGE_VERSION}'.encode()
            assert raw.count(version) == 1
            raw = raw.replace(version, b'"version": 2', 1)
        elif p.name.startswith('source-mismatch-') and p.suffix == '.json':
            raw = previous_corpus_bytes(raw)
        result.append((p.name, hashlib.sha256(raw).hexdigest()))
    return result


def check_rejections(runner, observations, manifest, directory):
    cases = [
        (observations, b'"name":', b'"probe":1,"probe":2,"name":', 'duplicate JSON field: probe'),
        (observations, b'"version":2}', b'"version":2,"version":2}', 'duplicate JSON field: version'),
        (observations, b'"version":2}', b'"version":1}', 'unsupported source artifact version'),
        (manifest, b'"excludedDefinitions":"0","excludedBodies":"0"}}',
         b'"excludedDefinitions":"1","excludedBodies":"0"}}', 'excluded definition count differs'),
        (manifest, b'"version":1}', b'"version":1}null', 'extra data after object'),
    ]
    for path, old, new, reason in cases:
        before, found, after = path.read_bytes().rpartition(old)
        assert found, (path, old)
        broken = directory/path.name
        broken.write_bytes(before+new+after)
        try:
            runner.validate_source(broken if path == observations else observations,
                                   broken if path == manifest else manifest)
        except (AssertionError, ValueError) as error:
            assert reason in str(error), (reason, error)
        else:
            raise AssertionError(('invalid source accepted', reason))
    print(f'interval source validation: {len(cases)} invalid documents refused')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--executable', type=Path, default=FORMAL/'.lake/build/bin/intervalDiff')
    executable = parser.parse_args().executable.resolve()
    with tempfile.TemporaryDirectory(prefix='interval-source-test-') as temporary:
        root = Path(temporary)
        observations, manifest = prepare(root)
        output = root/'comparison'
        output.mkdir()
        runner = Runner(output, executable)
        summary = exercise(runner, root)
        assert summary['inputs'] == 4 and summary['checkerFailed'] == 1 and runner.calls == 12
        artifacts = snapshot(output)
        expected = json.loads((FIXTURES/'baseline.json').read_bytes())
        assert [list(row) for row in artifacts] == expected, artifacts
        print(f'interval source validation: {len(artifacts)} files match baseline after checking the format change')
        check_rejections(runner, observations, manifest, root)


if __name__ == '__main__':
    main()
