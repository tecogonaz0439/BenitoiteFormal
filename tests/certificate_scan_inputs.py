"""Corpus 20 と table 10 の照会検査用入力。"""

import hashlib
import json
from pathlib import Path

GROUP = "certificate-scan"
CATALOG = Path(__file__).resolve().parents[1] / "Benitoite/Exchange/standard/catalog.json"

def tag(case, **fields):
    return {case: fields}

def base(name):
    return tag("base", name=name)

def integer(value):
    return tag("integer", value=value)

def var(index):
    return tag("var", index=index)

def local(index):
    return tag("local", index=index)

def ref(t, p):
    return tag("refined", base=t, predicate=p)

def lst(t):
    return tag("list", elem=t)

def rel(op, a, b):
    return tag(op, left=a, right=b)

def last(expr):
    return tag("last", expr=expr)

def ret(value):
    return tag("ret", value=value)

def escape(value):
    return tag("escape", value=value)

def finish(t, expr):
    return last(tag("returnE", ret=t, inner=expr))

def fname(name):
    return tag("funName", name=name, tys=[], effs=[], ranges=[])

def fnref(name):
    return tag("fnRef", name=name, tys=[], effs=[], ranges=[])

def header(names, params, result, ranges=(), steps=None):
    return dict(names=names, params=params, ret=result, eff=[], rangeParams=list(ranges),
                proofSteps=steps, tparams=[], tparamKinds=[], neffs=0, effParams=[])

def fn(name, h, body, core, impl=None, method=None):
    return dict(name=name, annotations={}, scope=tag("inScope",
        surface=dict(package="root", coverageView=[
                         "Benitoite.String.PatternErrorReason", "Benitoite.String.PatternError",
                         "Benitoite.IOErrorKind.IOErrorKind", "Benitoite.NetworkErrorKind.NetworkErrorKind",
                         "Benitoite.Json.ParseError", "Benitoite.Csv.ParseError", "Benitoite.Json.Codec.ConversionError"], header=h, body=body,
                     dictParams=[], implementation=impl, method=method, supers=[],
                     effectiveProofSteps=h["proofSteps"]),
        core=dict(header=h, body=core, lambdaEffects=[], supers=[])))

int_ty = base("Integer")
unit = base("Unit")
pos = ref(int_ty, rel("lt", integer(0), var(0)))
goal = rel("le", integer(0), var(0))
nonneg = ref(int_ty, goal)
unit_expr = tag("literal", value="unit")
unit_val = tag("const", value="unit")

def return_case(name, param=pos, ranges=(), certs=(), steps=None):
    h = header(["x"], [param], nonneg, ranges, steps)
    return row(name,[fn("probe (fn:0)", h, finish(nonneg, local(0)), escape(var(0)))],
               certs=certs)

def row(name, definitions, types=(), records=(), certs=(), classes=(), impls=()):
    return dict(group=GROUP, name=name, excluded=[], dataTypes=list(types), definitions=definitions,
                constants=[], candidates=[], ops=[], effects=[], primOps=[], classes=list(classes),
                impls=list(impls), aliases=[], records=list(records), testers=[], externals=[],
                issuerEffects=[], logicCertificates=list(certs), patternConstants=[], handlerObservations=[],
                scopeAcceptance=dict(patterns=[], hosts=[], limits={
                    "body": {"operations":1000000,"items":1000000},
                    "whole":{"operations":10000000,"items":10000000}}))

def record_pred(index):
    f = tag("field", ref=dict(owner="R", constructor="R", position=index, result="integer"), receiver=var(0))
    return rel("lt", integer(0), f)

record = dict(constructor="R", data="R", ntys=0, fields=[["a",pos],["b",pos]])
record_type = dict(builtin="ordinary", package="root", name="R", typeName="R", isRecord=True, extensible=False)
record_ctor = dict(name="R", constructorName="R", fields=["a","b"], args=[int_ty,int_ty])
record_data = dict(**record_type, ntys=0, ctors=[record_ctor], variances=[], requirements=[], publicBoundary=[])
record_ret = ref(tag("data", name="R", args=[]), rel("and", record_pred(0), rel("and", record_pred(1), "truth")))
record_h = header(["x","y"], [pos,pos], record_ret)
record_fn = fn("probe (fn:0)", record_h,
               finish(record_ret,tag("record", name="R", tys=[], positions=[0,1], args=[local(1),local(0)])),
               escape(tag("con",name="R",tys=[],args=[var(1),var(0)])))
record_row = row("record",[record_fn],[dict(**record_type,constructors=[["R","R"]])],[record])

need_h = header(["xs"], [lst(nonneg)], unit)
need = fn("need (fn:0)", need_h, finish(unit,unit_expr), escape(unit_val))
list_arg = tag("list",elem=pos,elems=[local(0)])
list_probe = fn("probe (fn:1)",header(["x"],[pos],unit),
                finish(unit,tag("call",callee=fname("fn:0"),labels=["xs"],positions=[0],args=[list_arg])),
                tag("letIn",bound=tag("app",callee=fnref("fn:0"),args=[tag("list",elems=[var(0)])]),body=escape(var(0))))

one = ref(lst(int_ty),rel("eq",tag("measure",operation="listLength",argument=var(0)),integer(1)))
join = fn("join (fn:0)",header(["xs","ys"],[one,lst(int_ty)],one),
          finish(one,local(1)),escape(var(1)))
spread_probe = fn("probe (fn:1)",header(["xs","x"],[lst(int_ty),int_ty],lst(int_ty)),
                  last(tag("listSpread",elem=int_ty,concat=fname("fn:0"),before=[local(0)],spread=local(1),after=[local(0)])),
                  tag("letIn",bound=tag("app",callee=fnref("fn:0"),args=[tag("list",elems=[var(0)]),var(1)]),
                      body=tag("app",callee=fnref("fn:0"),args=[var(0),tag("list",elems=[var(1)])])))

def bind(ty, expr, rest):
    return tag("bind", shadow=False, ty=ty, expr=expr, rest=rest)

def letin(value, rest):
    return tag("letIn", bound=ret(value), body=rest)

def scalar_proof():
    rule = tag("combine", terms=[[2,1],[3,1]],
               expected=dict(coefficients=[0,0,0,0],bound=-2))
    node = tag("derive", step=rule, next=tag("closeLinear", index=4))
    for _ in range(7):
        node = tag("consume", next=node)
    return tag("refute", proof=node)

chain_h = header(["x"],[pos],nonneg,steps=17)
chain_body = bind(nonneg,local(0),bind(nonneg,local(1),finish(nonneg,local(2))))
chain_core = letin(var(0),letin(var(1),escape(var(2))))
h = header(["x"],[pos],nonneg)
h_open = header(["x"],[pos],nonneg,ranges=["host"])
method = fn("impl (fn:3)",h,finish(nonneg,local(0)),escape(var(0)),"ProbeInt","value")
class_def = dict(name="Probe",argumentKind="value",supers=[],methods=[dict(name="value",header=h)])
impl_def = dict(name="ProbeInt",tparams=[],dictParams=[],cls="Probe",target=int_ty)
multi = row("multi",[
    fn("chain (fn:0)",chain_h,chain_body,chain_core),
    fn("second (fn:1)",h,finish(nonneg,local(0)),escape(var(0))),
    fn("opened (fn:2)",h_open,finish(nonneg,local(0)),escape(var(0))),
    method],classes=[class_def],impls=[impl_def])
formed_negative = return_case("formation",param=base("Boolean"))
closed_h = header([],[],nonneg)
auto = row("auto",[fn("closed (fn:0)",closed_h,
    finish(nonneg,tag("literal",value=integer(7))),escape(tag("const",value=integer(7))))])
cases = [return_case("return"),return_case("return-open", ranges=["host"], steps=73),
         record_row,row("list",[need,list_probe]),
         row("spread",[join,spread_probe]),multi,formed_negative,auto,return_case("saturation"),return_case("lean-default")]
def certificate_entry(path, index):
    return dict(path=path, index=index, certificate=scalar_proof(), actions=[])

def join_case(name, left, right, expected, ranges=()):
    # need(if b then x else y) は合流型を推論してから実引数の型を比較する。
    need_value = fn("need (fn:0)", header(["value"], [expected], unit),
                    finish(unit, unit_expr), escape(unit_val))
    branch = tag("ite", cond=local(2), yes=last(local(1)), no=last(local(0)))
    call = tag("call", callee=fname("fn:0"), labels=["value"], positions=[0], args=[branch])
    core = tag("letIn", bound=tag("ite", cond=var(2), yes=ret(var(1)), no=ret(var(0))),
               body=tag("app", callee=fnref("fn:0"), args=[var(0)]))
    probe = fn("probe (fn:1)", header(["b", "x", "y"], [base("Boolean"), left, right], unit, ranges),
               last(call), core)
    return row(name, [need_value, probe])

key = [0,0,1,0,0]
cases += [return_case("return-proof",certs=[certificate_entry(key,0)]),
          return_case("return-proof-open",ranges=["host"],steps=73,certs=[certificate_entry(key,0)]),
          return_case("return-wrong-index",certs=[certificate_entry(key,1)]),
          return_case("return-wrong-path",certs=[certificate_entry([0,0,1,0],0)]),
          return_case("return-wrong-index-open",ranges=["host"],steps=73,certs=[certificate_entry(key,1)]),
          join_case("join-reverse", int_ty, pos, int_ty),
          join_case("join-reverse-negative", int_ty, pos, nonneg, ranges=["host"]),
          join_case("join-pending", pos, nonneg, ref(int_ty, rel("le", integer(-1), var(0))))]


def write_inputs(out):
    standard = {"revision": 1, "profile": "default", "digest": hashlib.sha256(CATALOG.read_bytes()).hexdigest()}
    for k, version in [("corpus",29),("builtins",10),("stdlib",10)]:
        inputs = []
        for case in cases:
            identity = {key:case[key] for key in ["group","name"]}
            if k == "corpus":
                inputs.append(case)
            elif k == "builtins":
                inputs.append(dict(**identity,primitives=[],effects=[],dataDecls=[record_data] if case["name"]=="record" else []))
            else:
                inputs.append(dict(**identity,functions=[],impls=[],standardRefs=[]))
        (out/(k+".json")).write_text(json.dumps(dict(version=version,standardTable=standard,inputs=inputs),indent=2)+"\n")
