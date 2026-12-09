"""拒否ソースの契約・由来だけを、独立した受理対照の表層へ戻す。核は比較しない。"""
import copy

def nodes(value, tag):
    if isinstance(value, dict):
        if tag in value:
            yield value[tag]
        for v in value.values():
            yield from nodes(v, tag)
    elif isinstance(value, list):
        for v in value:
            yield from nodes(v, tag)

def mutate(corpus, mutation):
    if not mutation:
        return
    surfaces = [d['scope']['inScope']['surface'] for d in corpus['inputs'][0]['definitions'] if 'inScope' in d['scope']]
    def replace(v):
        if isinstance(v, dict):
            if v == {'fixed':'top'}:
                if 'replaceTop' in mutation:
                    return {'fixed': mutation['replaceTop']}
                if 'replaceTopIx' in mutation:
                    return mutation['replaceTopIx']
            return {k:replace(x) for k,x in v.items()}
        if isinstance(v,list):
            return [replace(x) for x in v]
        return v
    for surface in surfaces:
        updated = replace(surface)
        surface.clear()
        surface.update(updated)
    if 'replaceTopPath' in mutation:
        # Scope.PathIn の添字と、At・パスの射影・拡大の呼び出しの範囲の Top だけを戻す。
        # 効果の原子や File.Reader などほかの不透明型の Top は変えない（受理対照が使う資源の型を保つ）。
        # 定義の中の Top の Scope.PathIn は、元から Top のもの（Top の引数など）も含めて全て狭める。
        # したがって、定義の中の Top の Scope.PathIn が全て At の結果に由来する入力にだけ使う。
        top = {'fixed': 'top'}
        target = {'fixed': mutation['replaceTopPath']}
        names = {'Scope.checkPathInAt', 'Scope.pathInValue', 'Scope.widenPathIn'}
        def narrow(v):
            if isinstance(v, dict):
                app = v.get('opaqueApp')
                if isinstance(app, dict) and app.get('name') == 'Scope.PathIn' and app.get('ix') == top:
                    app['ix'] = copy.deepcopy(target)
                prim = v.get('primName')
                if isinstance(prim, dict) and prim.get('name') in names:
                    prim['ranges'] = [copy.deepcopy(target) if r == top else r for r in prim.get('ranges', [])]
                for x in v.values():
                    narrow(x)
            elif isinstance(v, list):
                for x in v:
                    narrow(x)
        for surface in surfaces:
            narrow(surface)
    if mutation.get('alias'):
        surface, = surfaces
        match, = nodes(surface, 'matchE')
        body = match['arms'][0]['mk']['body']
        original = copy.deepcopy(body)
        ty = copy.deepcopy(surface['body']['bind']['ty']['data']['args'][0])
        body.clear()
        body['bind'] = {'expr':{'local':{'index':0}}, 'ty':ty,'shadow':False,'rest':original}
    if mutation.get('clauseArgument'):
        sample = surfaces[-1]
        calls = [c for c in nodes(sample,'call') if c['callee'].get('primName',{}).get('name') == 'Scope.pathInValue']
        call, = calls
        assert call['args'] == [{'local':{'index':0}}]
        # 節の witness: 継続、checked、成功値の外側。
        call['args'] = [{'local':{'index':3}}]
    if mutation.get('legacyRelative'):
        for surface in surfaces:
            for call in nodes(surface,'call'):
                if call['callee'].get('primName',{}).get('name') == 'Scope.checkPathIn':
                    assert call['positions'] == [0,1]
                    call['args'][0] = {'literal':{'value':{'string':{'value':'relative/**'}}}}

    if mutation.get('atPattern'):
        replaced = 0
        for surface in surfaces:
            for call in nodes(surface, 'call'):
                if call['callee'].get('primName',{}).get('name') == 'Scope.checkPathInAt' and 'local' in call['args'][1]:
                    call['args'][1] = {'literal':{'value':{'string':{'value':mutation['atPattern']}}}}
                    replaced += 1
        assert replaced == 1, replaced
