"""区間の共有入力を複写せず読み、決まった版の外の除外を Rust の観測で検査する。"""
import io
import json
import os
import re
from pathlib import Path


INTERVAL_EXCHANGE_VERSION = 3


def source_files(path):
    """索引をたどり、書き手が出した元のファイルを順に返す。"""
    path = Path(path)
    if path.stat().st_size < 4096:
        value = json.loads(path.read_text())
        if value.get('kind') == 'interval-source-index':
            assert value['version'] == 1 and value['sources'], 'invalid source index'
            for source in value['sources']:
                yield from source_files(path.parent / source)
            return
    yield path


def read(path):
    path = Path(path)
    value = json.loads(path.read_text())
    if not isinstance(value, dict) or value.get('kind') != 'interval-source-index':
        return value
    assert value['version'] == 1 and value['sources'], 'invalid source index'
    documents = [read(path.parent / source) for source in value['sources']]
    header = {k: v for k, v in documents[0].items() if k != 'inputs'}
    assert all({k: v for k, v in doc.items() if k != 'inputs'} == header for doc in documents)
    return dict(header, inputs=[row for doc in documents for row in doc['inputs']])


def read_interval_report(path):
    report = read(path)
    assert report['kind'] == 'interval-report' and report['version'] == INTERVAL_EXCHANGE_VERSION, (
        'unsupported interval report kind or version', path)
    return report


def input_header(path, visit, *, raw=False):
    """全 JSON を検査して各入力を渡す。raw では元の行とヘッダー欄の字面を返す。"""
    return array_header(path, 'inputs', visit, raw=raw)


def array_header(path, field, visit, *, raw=False, locate=None, object_pairs_hook=None, reset=None):
    """指定の配列を一行ずつ読み、配列以外の欄も末尾まで検査する。

    reset を渡す読者では、配列の欄が欠けている場合や配列でない場合の判定を呼び出し元に任せる。
    locate または reset がある場合だけ、配列の欄を読み込み順の位置に空の配列として残す。
    """
    newline = None if reset is not None and locate is None else ''
    with path.open(encoding='utf-8', newline=newline) as stream:
        return _array_header(path, stream, field, visit, raw=raw, locate=locate,
                             object_pairs_hook=object_pairs_hook, reset=reset)


def _array_header(path, stream, field, visit, *, raw=False, locate=None, object_pairs_hook=None,
                  reset=None, byte_offset=0, byte_encoding='utf-8', binary_json=False,
                  translate_newlines=False, observe_block=None):
    decoder = json.JSONDecoder(object_pairs_hook=object_pairs_hook)
    whitespace = re.compile(r'[ \t\n\r]*')
    buffer, cursor, eof = '', 0, False
    chunk_size = 256 * 1024
    measured = 0
    chars, lines, last_break = 0, 0, -1
    previous_cr = False
    pending_error = None

    def position(index):
        nonlocal byte_offset, measured
        if byte_encoding == 'utf-8' and buffer.isascii():
            byte_offset += index - measured
        else:
            byte_offset += len(buffer[measured:index].encode(byte_encoding, errors='surrogatepass'))
        measured = index
        return byte_offset

    def text_prefix(end):
        prefix = buffer[:end]
        if translate_newlines:
            if previous_cr and prefix.startswith('\n'):
                prefix = prefix[1:]
            prefix = prefix.replace('\r\n', '\n').replace('\r', '\n')
        return prefix

    def refill(size=chunk_size):
        nonlocal buffer, cursor, eof, measured, chars, lines, last_break, previous_cr
        if locate is not None:
            position(cursor)
            measured = 0
        if reset is not None:
            if translate_newlines:
                prefix = text_prefix(cursor)
                if cursor:
                    previous_cr = buffer[cursor - 1] == '\r'
                end = len(prefix)
            else:
                prefix, end = buffer, cursor
            lines += prefix.count('\n', 0, end)
            newline = prefix.rfind('\n', 0, end)
            if newline >= 0:
                last_break = chars + newline
            chars += end
        block = stream.read(size)
        if observe_block is not None:
            observe_block(block)
        buffer, cursor = buffer[cursor:] + block, 0
        eof = not block

    def peek(before_refill=None):
        nonlocal cursor
        while True:
            cursor = whitespace.match(buffer, cursor).end()
            if cursor < len(buffer) or eof:
                return buffer[cursor:cursor+1]
            if before_refill is not None:
                before_refill()
            refill()

    def syntax(message, index):
        # 逐次読込の途中で失敗しても、元の文書での位置を診断に出す
        # （設計書 07-03「Recording and citing results」）。
        if translate_newlines:
            index = len(text_prefix(index))
            text = text_prefix(len(buffer))
        else:
            text = buffer
        error = json.JSONDecodeError(message, text, index)
        error.pos += chars
        if error.lineno == 1:
            error.colno = error.pos - last_break
        error.lineno += lines
        error.args = (f'{error.msg}: line {error.lineno} column {error.colno} (char {error.pos})',)
        return error

    def take(expected, message="Expecting ',' delimiter"):
        nonlocal cursor
        if peek() != expected:
            if reset is not None:
                raise syntax(message, cursor)
            raise ValueError(f'{path.name}: expected {expected!r}')
        cursor += len(expected)

    def value(keep_text=False, keep_position=False):
        nonlocal cursor
        peek()
        while True:
            try:
                item, end = decoder.raw_decode(buffer, cursor)
            except json.JSONDecodeError as error:
                if eof:
                    if reset is not None:
                        raise syntax(error.msg, error.pos) from None
                    raise
            else:
                # 数値の途中で読み込みが切れると、raw_decode は手前の桁だけを返し得る。
                if eof or (end < len(buffer) and not
                           (type(item) in (int, float) and buffer[end] in '.eE')):
                    start, cursor = cursor, end
                    if keep_position:
                        offset = position(start)
                        return item, (offset, position(end) - offset)
                    return item, buffer[start:end] if keep_text else None
            # 大きい一件を途中まで何度も解釈しないよう、再試行までに読む量も増やす。
            refill(max(chunk_size, len(buffer) - cursor))

    def array_items(consume):
        take('[')
        if peek() != ']':
            while True:
                consume()
                if peek() == ']':
                    break
                take(',')
                if reset is not None:
                    after_comma(']', '[0,  ]')
        take(']')

    def after_comma(closing, example):
        # 末尾のカンマの文言は CPython の版（3.9 と 3.13 以降など）で異なる。
        # 全件を再展開せず、最小例で実行中の版が指す位置と文言を求める
        # （設計書 07-03「Recording and citing results」）。
        comma = cursor - 1
        saved = None

        def remember():
            nonlocal saved
            if saved is None:
                saved = syntax('', comma)

        if peek(remember) != closing:
            return
        try:
            json.loads(example)
        except json.JSONDecodeError as error:
            if error.pos == len(example) - 1:
                raise syntax(error.msg, cursor) from None
            delta = error.pos - example.index(',')
            if saved is None:
                raise syntax(error.msg, comma + delta) from None
            saved.msg = error.msg
            saved.pos += delta
            saved.colno += delta
            saved.args = (f'{saved.msg}: line {saved.lineno} column {saved.colno} (char {saved.pos})',)
            raise saved from None
        raise AssertionError('expected invalid JSON example')

    def consume_row():
        nonlocal pending_error
        if locate is not None:
            args = value(keep_position=True)
            receive = locate
        else:
            args = (value(True)[1] if raw else value()[0],)
            receive = visit
        if reset is None:
            receive(*args)
        elif pending_error is None:
            # 旧読者は文書全体を復号してから行を検査した。構文の誤りを先に返す
            # （設計書 07-04「Tools and locations」）。
            try:
                receive(*args)
            except (KeyError, TypeError, ValueError) as error:
                pending_error = error.with_traceback(None)

    header, members, found = {}, [], False
    duplicate_member = None
    if reset is not None and not binary_json:
        refill()
        if buffer.startswith('\ufeff'):
            json.loads('\ufeff')
    if reset is not None and peek() != '{':
        if peek() != '[':
            item, _ = value()
        else:
            # 欄のない最上位の配列も構文は検査し、本文は保持しない
            # （設計書 07-04「Tools and locations」）。
            item = []
            array_items(value)
        if peek():
            raise syntax('Extra data', cursor)
        return item
    take('{')
    while peek() != '}':
        if reset is not None and peek() != '"':
            raise syntax('Expecting property name enclosed in double quotes', cursor)
        key, key_text = value(raw)
        if not isinstance(key, str):
            raise ValueError(f'{path.name}: expected object key')
        take(':', "Expecting ':' delimiter")
        if object_pairs_hook is not None and key in header and duplicate_member is None:
            duplicate_member = key
        if key == field and reset is not None:
            # 通常の JSON の読者と同様、同名の欄が二度あれば最後の値を使う。
            # 重複を断る入口は、欄をすべて読んでから判定する（設計書 07-04「Tools and locations」）。
            reset()
            pending_error = None
        if key == field and (reset is None or peek() == '['):
            if found and reset is None:
                raise ValueError(f'{path.name}: duplicate {field} field')
            found = True
            if locate is not None or reset is not None:
                # 欄の位置も残す。選んだ文書を書き出すとき、JSON の欄順を変えない
                # （設計書 07-04「Tools and locations」）。
                header[key] = []
            array_items(consume_row)
        else:
            item, item_text = value(raw)
            if raw:
                # Lean の読者に渡すまで、inputs 以外の重複欄も原文のまま残す
                # （設計書 07-04「Standalone exchange reader for interval analysis」）。
                members.append((key_text, item_text))
            else:
                header[key] = item
        if peek() == '}':
            break
        take(',')
        if reset is not None:
            after_comma('}', '{"":0,  }')
        elif peek() == '}':
            raise ValueError(f'{path.name}: expected object key after comma')
    take('}')
    if duplicate_member is not None:
        object_pairs_hook([(duplicate_member, None), (duplicate_member, None)])
    if peek():
        if reset is not None:
            raise syntax('Extra data', cursor)
        raise ValueError(f'{path.name}: extra data after object')
    if not found and reset is None:
        raise ValueError(f'{path.name}: {field} missing')
    if pending_error is not None:
        raise pending_error
    return members if raw else header


class InputDocument:
    """全入力を検査し、元ファイル上の位置から必要な入力だけを再読込する。"""

    def __init__(self, path, *, object_pairs_hook=None, project=None, binary_json=False):
        self.path = path
        self.offsets = {}
        self.projected = {}
        self.duplicate = None
        self.encoding = 'utf-8'
        self.errors = 'surrogatepass' if binary_json else 'strict'
        self.is_utf8_text = True

        def index(row, span):
            key = row['group'], row['name']
            if key in self.offsets and self.duplicate is None:
                self.duplicate = key
            self.offsets[key] = span
            if project is not None:
                self.projected[key] = project(row)

        def reset():
            self.offsets.clear()
            self.projected.clear()
            self.duplicate = None

        def observe_block(block):
            if self.is_utf8_text and not block.isascii() and surrogates.search(block):
                self.is_utf8_text = False

        # P1 の旧読者に合わせてバイト入力の符号化を選ぶ。BOM を除いた後は、
        # 読み戻す行に BOM がなくても復号できるようバイト順を固定する
        # （設計書 07-04「Tools and locations」）。
        with path.open('rb') as source:
            self._identity = self._file_identity(source)
            offset = 0
            if binary_json:
                prefix = source.read(4)
                self.encoding = json.detect_encoding(prefix)
                if self.encoding == 'utf-8-sig':
                    self.encoding, offset = 'utf-8', 3
                elif self.encoding in ('utf-16', 'utf-32'):
                    offset = int(self.encoding[-2:]) // 8
                    self.encoding += '-le' if prefix[0] == 0xff else '-be'
                source.seek(offset)
                self.is_utf8_text = offset == 0 and self.encoding == 'utf-8'
            surrogates = re.compile(r'[\ud800-\udfff]') if binary_json else None
            with io.TextIOWrapper(source, encoding=self.encoding, errors=self.errors, newline='') as stream:
                self.header = _array_header(path, stream, 'inputs', None, locate=index,
                                            object_pairs_hook=object_pairs_hook, reset=reset,
                                            byte_offset=offset, byte_encoding=self.encoding,
                                            binary_json=binary_json, translate_newlines=not binary_json,
                                            observe_block=observe_block if self.is_utf8_text and binary_json else None)
                self._check_identity(source)

    @staticmethod
    def _file_identity(stream):
        info = os.fstat(stream.fileno())
        return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns

    def _check_identity(self, stream):
        if self._file_identity(stream) != self._identity:
            raise ValueError(f'{self.path.name}: indexed JSON file changed')

    def rows(self, keys=None):
        # パスの差し替えと、開いた後の変更の両方で、古い位置を使わない
        # （設計書 07-04「Tools and locations」）。
        with self.path.open('rb') as stream:
            self._check_identity(stream)
            for key in self.offsets if keys is None else keys:
                offset, size = self.offsets[key]
                stream.seek(offset)
                data = stream.read(size)
                self._check_identity(stream)
                row = json.loads(data.decode(self.encoding, errors=self.errors))
                del data
                if (row['group'], row['name']) != key:
                    raise ValueError(f'{self.path.name}: indexed JSON input key differs: {key}')
                yield row

    def row(self, key):
        row, = self.rows((key,))
        return row


def input_rows(path):
    """大きい書き出しの inputs と相対索引を、入力順に一件ずつ読む。"""
    path = Path(path)
    if path.stat().st_size < 4096:
        value = json.loads(path.read_text())
        if value.get('kind') == 'interval-source-index':
            assert value['version'] == 1 and value['sources'], 'invalid source index'
            for source in value['sources']:
                yield from input_rows(path.parent/source)
        else:
            yield from value['inputs']
        return
    with path.open() as stream:
        decoder, buffer = json.JSONDecoder(), ''
        while True:
            block = stream.read(1024*1024)
            assert block, ('inputs missing', path.name)
            buffer += block
            match = re.search(r'"inputs"\s*:\s*\[', buffer)
            if match:
                buffer = buffer[match.end():]
                break
        while True:
            buffer = buffer.lstrip()
            if buffer.startswith(']'):
                return
            if buffer.startswith(','):
                buffer = buffer[1:].lstrip()
            try:
                value, end = decoder.raw_decode(buffer)
            except json.JSONDecodeError:
                block = stream.read(1024*1024)
                assert block, ('truncated inputs', path.name)
                buffer += block
                continue
            buffer = buffer[end:]
            yield value


BOUNDS = {'integer': (-(2**63), 2**63-1), 'Integer8': (-128, 127),
          'Integer16': (-32768, 32767), 'Integer32': (-(2**31), 2**31-1),
          'UnsignedInteger16': (0, 65535), 'UnsignedInteger32': (0, 2**32-1),
          'UnsignedInteger64': (0, 2**64-1)}

# 交換の版の外の理由を、比較から外してよい除外の名前に変える。この一覧が除外の全体であり、
# 一覧に無い理由を含む入力は列挙が未完了のままにする。
OUTSIDE_REASONS = {
    'range variable outside the exchange version': 'outsideRangeVariable',
    'generated tester': 'outsideGeneratedTester',
}
EXCLUSION_REASONS = frozenset(OUTSIDE_REASONS.values())
SEPARATE_KEY = re.compile(r'(.+)%body:(?:0|[1-9][0-9]*):(?:0|[1-9][0-9]*)')


def exclusion_reasons(outside):
    """版の外の理由を、除外してよい名前の並びへ変える。一覧に無い理由があれば None。"""
    if not isinstance(outside, list):
        return None
    reasons = []
    for name in outside:
        reason = OUTSIDE_REASONS.get(name)
        if reason is None:
            return None
        reasons.append(reason)
    return sorted(set(reasons))

WARNING_CODES = frozenset('Some('+code+')' for code in ('W0401', 'W0402', 'W0404'))


def base_kind(ty):
    while isinstance(ty, dict) and 'refined' in ty:
        ty = ty['refined']['base']
    if isinstance(ty, dict):
        base = ty.get('base')
        if isinstance(base, dict):
            return base.get('name')
    return None


def non_top(value, ty):
    """比較済みの正常成分を、その入力の型で判定する。Bottom も非 Top である。"""
    if ty is None:
        return False
    kind = base_kind(ty)
    if kind == 'Boolean':
        return value['boolean'] != [True, True]
    if kind == 'Integer' or kind in BOUNDS:
        key = 'integer' if kind == 'Integer' else kind
        rng = value['integer'] if key == 'integer' else value['widths'][key]
        return rng not in ('top', {'closed': list(map(str, BOUNDS[key]))})
    return not value['nonIntegerOther']


def body_return_types(definition):
    """別本体の返却型を、所有位置を含む最も内側のラムダの宣言から読む。"""
    root, *separate = definition['bodyTypes']
    yield root['definition'], root['type']
    entries = definition['correspondence']
    for body in separate:
        key = body['definition']
        owner, _ = map(int, key.rsplit('%body:', 1)[1].split(':'))
        expression = entries[owner]['expression']
        result = body['type'] if 'lazyE' in expression else root['type']
        if 'lazyE' not in expression:
            for entry in entries[:owner+1]:
                node = entry['expression']
                if isinstance(node, dict) and 'lam' in node and owner < int(entry['end']):
                    result = node['lam']['ret']
        yield key, result


def return_comparison(value, ty):
    """整数幅ごとの返却域を、値と観測の理由から分類する。"""
    if value['coverage'] == 'unsupported':
        reason = 'unsupported'
    elif isinstance(value['coverage'], dict) and 'stopped' in value['coverage']:
        reason = 'stopped'
    else:
        reason = None
    if reason is not None:
        assert value['returnedInteger'] == 'top' and value['returnedWidths'] == {
            name: 'top' for name in BOUNDS if name != 'integer'
        }, ('conservative return range differs', value['coverage'])
        return reason
    kind = base_kind(ty)
    if kind == 'Integer':
        interval = value['returnedInteger']
    elif kind in BOUNDS:
        interval = value['returnedWidths'][kind]
    else:
        return 'otherType'
    return 'top' if interval == 'top' else 'nonTop'


RETURN_COUNTS = ('nonTop', 'top', 'unsupported', 'stopped', 'otherType')


def comparison_evidence(manifest, report, observation):
    """除外を数えず、比較した本体・警告・独立入力を関門の根拠へ射影する。"""
    excluded = {key for entry in exclusions(manifest, observation) for key in entry['bodies']}
    validate_coverage(manifest, observed_bodies(observation))
    bodies = [b for row in report['inputs'] for b in row['bodies'] if b['comparisonEligible']]
    names = {b['definition'] for b in bodies}
    assert len(names) == len(bodies) == int(report['comparedCount'])
    expected = {b['definition'] for b in manifest['bodies'] if b['analyzed']} - excluded
    assert names == expected, ('compared body inventory differs', manifest['input'])
    classified = [b for b in manifest['bodies'] if b['definition'] in names]
    informative = sum(b['informative'] is True for b in classified)
    bottom = sum(b['informative'] is True and b['bottom'] is True for b in classified)
    assert informative == int(report['informativeCount'])
    entries = {}
    returned_types = {}
    for definition in manifest['definitions']:
        if not definition['outside']:
            entries[definition['source']['name']] = definition['correspondence']
            entries.update({b['name']: b['correspondence'] for b in definition['embedded']})
            returned_types.update(body_return_types(definition))
    independent = 0
    body_returns = dict.fromkeys(RETURN_COUNTS, 0)
    independent_returns = dict.fromkeys(RETURN_COUNTS, 0)
    for body in bodies:
        return_type = returned_types[body['definition']]
        body_returns[return_comparison(body['actual'], return_type)] += 1
        for child in body['actual']['independent']:
            name, key = child['key']
            assert name == body['definition']
            entry = entries[name][int(key)]
            assert entry['preorder'] == key
            independent += non_top(child, entry['type'])
            independent_returns[return_comparison(child, return_type)] += 1
    return dict(nonBottomInformativeBodies=informative-bottom, informativeBottomBodies=bottom,
                nonTopIndependentInputs=independent,
                bodyReturns=body_returns, independentReturns=independent_returns,
                userWarnings=sum(w['code'] in WARNING_CODES for w in observation['warnings']))


def no_information(value):
    """除外を許す通常の整数区間は Top または Bottom である。"""
    intervals = dict(value['widths'], integer=value['integer'])
    return all(rng == 'bottom' or rng == {'closed': list(map(str, BOUNDS[kind]))}
               for kind, rng in intervals.items())


def observed_bodies(observation):
    """在庫の行を種別と所有キーで識別し、本体を元の順で返す。"""
    observed = {}
    rows = observation['bodies']
    assert isinstance(rows, list) and rows, 'missing observation inventory'
    for index, row in enumerate(rows):
        kind = row['kind']
        name = row['definition']
        assert isinstance(name, str), ('invalid observation key', name)
        if index == len(rows)-1:
            assert kind == 'whole' and name == '', ('invalid whole observation', kind, name)
        else:
            separate = SEPARATE_KEY.fullmatch(name)
            assert name and (kind == 'definition' and '%body:' not in name or
                             kind == 'separate' and separate and '%body:' not in separate[1]), (
                                 'invalid body kind or key', kind, name)
            assert name not in observed, ('duplicate observed body', name)
            coverage = row['coverage']
            assert isinstance(coverage, str) and (
                coverage == 'Prepared' or re.fullmatch(r'Stopped\(.+\)', coverage)
            ), ('invalid interval coverage', name, coverage)
            observed[name] = row
    return observed


def exclusion_rows(manifest):
    """空の除外にも明示の列と件数を要求する。"""
    rows = manifest['excluded']
    assert isinstance(rows, list), 'invalid excluded list'
    names = set()
    body_count = 0
    for row in rows:
        name, reasons, bodies = row['definition'], row['reasons'], row['bodies']
        assert row.keys() == {'definition', 'reasons', 'bodies'}, 'unexpected exclusion field'
        assert isinstance(name, str) and name and '%body:' not in name, ('invalid excluded definition', name)
        assert name not in names, ('duplicate exclusion', name)
        names.add(name)
        assert isinstance(reasons, list) and reasons and all(
            isinstance(reason, str) and reason in EXCLUSION_REASONS for reason in reasons
        ), ('unsupported exclusion reason', name, reasons)
        assert reasons == sorted(set(reasons)), ('unordered or duplicate exclusion reason', name)
        assert isinstance(bodies, list) and bodies and bodies[0] == name, ('missing excluded root', name)
        for key in bodies[1:]:
            separate = SEPARATE_KEY.fullmatch(key) if isinstance(key, str) else None
            assert separate and separate[1] == name, ('wrong excluded body owner', name, key)
        assert len(bodies) == len(set(bodies)), ('duplicate excluded body', name)
        body_count += len(bodies)
    assert manifest['counts']['excludedDefinitions'] == str(len(rows)), 'excluded definition count differs'
    assert manifest['counts']['excludedBodies'] == str(body_count), 'excluded body count differs'
    return rows


def unobserved_reason(name, whole):
    """取得していない本体の停止を、所有する定義と全体台帳から読む。"""
    owner = name.split('%body:', 1)[0]
    remaining = whole['remainingDefinitions'] + [
        definition for module in whole['remainingModules'] for definition in module
    ]
    if owner in remaining:
        reason = whole['stopped']
        assert isinstance(reason, str) and reason, ('missing whole stop', name)
        return reason
    phase = next((row for row in whole['phases'] if row['definition'] == owner), None)
    if phase is not None:
        for field in ('entry', 'discovery', 'queue'):
            status = phase[field]
            if isinstance(status, dict):
                reason = status['stopped']
                assert isinstance(reason, str) and reason, ('invalid phase stop', name, field)
                return reason
        reason = phase['embeddedStop']
        if reason is not None:
            assert isinstance(reason, str) and reason, ('invalid embedded stop', name)
            return reason
    raise AssertionError(('missing body without stop', name))


def validate_coverage(manifest, observed):
    whole = manifest['whole']
    rows = manifest['bodies']
    keys = [row['definition'] for row in rows]
    assert keys == manifest['manifest'] and len(keys) == len(set(keys)), 'body manifest differs'
    assert set(observed) <= set(keys), 'observation outside body manifest'
    assert manifest['counts']['analyzedBodies'] == str(len(observed)), 'analyzed body count differs'
    assert manifest['counts']['notAnalyzedBodies'] == str(len(rows)-len(observed)), 'unobserved body count differs'
    for body in rows:
        name = body['definition']
        coverage = body['coverage']
        assert body['analyzed'] is (name in observed), ('body observed status differs', name)
        if name in observed:
            assert coverage == observed[name]['coverage'], ('body coverage differs', name)
        else:
            assert coverage == 'notAnalyzed', ('unobserved body coverage differs', name)
            unobserved_reason(name, whole)


def exclusions(manifest, observation):
    excluded = exclusion_rows(manifest)
    definitions = {d['source']['name']: d for d in manifest['definitions']}
    assert len(definitions) == len(manifest['definitions']), 'duplicate source definition'
    names = [e['definition'] for e in excluded]
    assert set(names) == {name for name, d in definitions.items() if d['outside']}, 'unrecorded exclusion'
    observed = observed_bodies(observation)
    for exclusion in excluded:
        name = exclusion['definition']
        expected = exclusion_reasons(definitions[name]['outside'])
        assert expected is not None and exclusion['reasons'] == expected, (
            'unsupported exclusion reason', name, exclusion['reasons'],
            definitions[name]['outside'])
        bodies = [body for key, body in observed.items() if key == name or key.startswith(name+'%body:')]
        assert name in observed, ('excluded observation missing', name)
        for body in bodies:
            assert not body['candidates'], ('excluded candidates', name)
            assert isinstance(body['value'], dict) and no_information(body['value']), (
                'excluded informative interval', name)
            for child in body['independent']:
                assert not child['candidates'], ('excluded independent candidates', name)
        phase = next(p for p in manifest['whole']['phases'] if p['definition'] == name)
        assert phase['entry'] == phase['discovery'] == phase['queue'] == 'complete' and phase['embeddedStop'] is None
        assert not phase['pending'] and all(d['ready'] for d in phase['discovered']), 'excluded discovery incomplete'
        assert exclusion['bodies'] == [name]+[d['definition'] for d in phase['discovered']], 'excluded discovery inventory differs'
        assert exclusion['bodies'] == [b['definition'] for b in bodies], 'excluded body inventory differs'
    return excluded
