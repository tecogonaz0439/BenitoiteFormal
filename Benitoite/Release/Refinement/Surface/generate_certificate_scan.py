#!/usr/bin/env python3
"""Generate the comparison-only Lean rules from the strict checker and inference source."""
from pathlib import Path
import argparse
import re

SURFACE = Path(__file__).resolve().parent
HEADER = '\n\n/-! 証明書の照会専用の走査。元の検査・推論の関数は別のモジュールに保持する。\n対応する関数から生成する。generate_certificate_scan.py で生成する。 -/'

def require_count(actual, expected, target):
    if actual != expected:
        raise ValueError(f"{target!r}: expected {expected} matches, found {actual}")


def replace(expected, source, old, new, *, first=False):
    require_count(source.count(old), expected, old)
    return source.replace(old, new, 1) if first else source.replace(old, new)


def sub(expected, pattern, replacement, source, *, flags=0):
    result, actual = re.subn(pattern, replacement, source, flags=flags)
    require_count(actual, expected, pattern)
    return result


def read(name):
    return (SURFACE / f"{name}.lean").read_text(encoding="utf-8")

def extract(source, start, stop):
    begin = source.index(start)
    end = source.index(stop, begin + len(start))
    return source[begin:end].rstrip()

def draft(s, bool_count):
    return sub(bool_count, r'(?m)([→:] )Bool(?=\s*[:=\n])',r'\1Draft',s)
def draftChecks(s, bool_count, all_count):
    return replace(all_count, draft(s, bool_count), "allChecks", "Draft.all")
def proofDraft(s, expected):
    return sub(expected, r"(\(h\.proof 0\)|proof)\.checkAt (Γ'?|\(bindParams Γ as\)) (q\.proofSteps|limit)",
               r'proofDraft \2 \1 \3', s)
def dropTheorems(text):
    return sub(14, r"(?ms)^(?:private )?theorem .*?(?=^(?:private |def |theorem |local |mutual|end|/--|--)|\Z)", "", text)

def draft_check():
    lean = """import Benitoite.Release.Refinement.Surface.CertificateScanBase\nimport Benitoite.Release.Refinement.Surface.CheckOpen

namespace Benitoite.Release.Refinement.Surface.CertificateScan
open CheckSubtyping CheckCompare

noncomputable section
local infixr:35 " AND " => Draft.and

"""
    subtypes = extract(read("CheckSubtyping"),"mutual\n  def LeCertificate.check (","theorem LeCertificate.source_supported")
    subtypes = sub(4, r'\b(LeCertificate|TelCertificate|TelClosureCertificate|TypeArgsCertificate)\.check\b',r'\1Draft',subtypes)
    for var, f, expected in [("c", "LeCertificateDraft", 8), ("d", "LeCertificateDraft", 1),
                             ("t", "TelCertificateDraft", 2), ("cs", "TypeArgsCertificateDraft", 3)]:
        subtypes = sub(expected, rf'\b{var}\.check s P (Γ Φ|\(Γ\.extend c\.source\) \(Φ\.map Pred\.lift\)) limit',
                     lambda m: f'{f} s P {m[1]} limit {var}',subtypes)
    subtypes = replace(1, subtypes, '| .dependentFn c => LeCertificateDraft', '| .dependentFn c => TelClosureCertificateDraft')
    subtypes = replace(1, subtypes, 'rawTelEq s c.target t.source && LeCertificateDraft s P Γ Φ limit c',
                      'rawTelEq s c.target t.source && TelClosureCertificateDraft s P Γ Φ limit c')
    subtypes = replace(1, subtypes, 'proof.checkAt (Γ.extend a) limit', 'proofDraft (Γ.extend a) proof limit')
    # assumptions put the bound self before all the shifted outer slots.
    subtypes = replace(1, subtypes, 'proof.checkAt (Γ.extend c.source) limit', 'proofDraft (Γ.extend c.source) proof limit')
    lean += draftChecks(subtypes, 4, 0) + """
def subtypeDraftAs (s : List Atom) (P : Refinement.Program) (Γ : Ctx) (Φ : List Pred)
    (limit : Nat) (a b : Ty) (c : LeCertificate) : Draft :=
  rawTyEq s a c.source AND rawTyEq s b c.target AND LeCertificateDraft s P Γ Φ limit c

def subtype (q : Check.Input) (Γ : Ctx) (Φ : List Pred) (h : Check.Hints) (i : Nat) (a b : Ty) : Draft :=
  subtypeDraftAs q.formation.atoms q.D.core Γ Φ q.proofSteps a b (h.le i)

def joins (q : Check.Input) (Γ : Ctx) (Φ : List Pred) (cs : List LeCertificate) : Draft :=
  Draft.all (cs.map fun c =>
    let draft := LeCertificateDraft q.formation.atoms q.D.core Γ Φ q.proofSteps c
    let draft := {draft with obligations := draft.observations.map (·.query.key, .join)}
    if draft.progress == .pending then {draft with pendingJoins := draft.pendingKeys} else draft)

def factsEntailed (Γ : Ctx) (limit : Nat) (premise goals : List Pred) : List LogicCertificate → Draft
  | [] => (goals.isEmpty : Bool)
  | c :: cs => match goals with
    | [] => (false : Bool)
    | p :: ps => proofDraft Γ c limit premise p AND factsEntailed Γ limit premise ps cs

"""
    for prefix, target in [("", "Closed"), ("Open", "Opened")]:
        base = "Check" + prefix
        argBase = base+"Arguments"
        interpBase = base+"Interpolation"
        checkBase = (base if prefix else "CheckNoRangeClauses")
        args = read(argBase)
        lean += f"namespace {target}\nopen Check CheckArguments {argBase}\n\n"
        gs = extract(args,"mutual\n  def arg (", "mutual\n  theorem arg_sound")
        gs += "\n\n"+extract(args,"def valsTys (","theorem valsTys_sound")
        gs += "\n\n"+extract(args,"def valsTel (","theorem valsTel_sound")
        gs = replace(4, proofDraft(gs, 2), "LeCertificate.checkAs", "subtypeDraftAs")
        lean += draftChecks(gs, 5, 0) + "\n\nend " + target + "\n\n"
        lean += f"namespace {target}Interpolation\nopen Check CheckArguments\n\n"
        ints = read(interpBase)
        interp = extract(ints, "def checkSpreadAt (", "theorem checkSpreadAt_sound")
        interp = sub(4, r'\(h\.le 0\)\.checkAs ([^,\]]+)',r'subtypeDraftAs \1 (h.le 0)',interp,flags=re.S)
        interp = sub(10 if prefix else 0, r'(?m)\b'+argBase+r'(\.valsTys|\.valsTel|\.elems)\b',target+r'\1',interp)
        interp = sub(0 if prefix else 10, r"(?<!\.)\b(valsTys|valsTel|elems) (?=q\.formation)",target+r".\1 ",interp)
        if prefix:
            interp = sub(8, r"(?<!\.)\bannotation ", "CheckOpen.annotation ", interp)
        spread = extract(interp, "  | .node .Spread_middle", "/-- 中間の結果")
        scanned = replace(1, spread, "=> allChecks [", "=> Draft.after (allChecks [", first=True)
        scanned = sub(1,
            r"(effCovers q\.formation\.atoms e \(h\.eff 0\)),\n(\s*)(\w+\.valsTel[^(\n]*)",
            r"\1]) (allChecks [\n\2\3", scanned)
        scanned = sub(1, r"result\]\n(?=\s+\|)", "result])\n", scanned)
        interp = replace(1, interp, spread, scanned)
        lean += replace(4, draftChecks(interp, 4, 9), "(q : Input)", "(q : Check.Input)") + "\n\nend " + target + "Interpolation\n\n"
        lean += f"namespace {target}\nopen Check {base}Try\n\n"
        check_text = read(checkBase)
        check = extract(check_text,"def valsTys (", "mutual\n  def checkExprAt")
        check = extract(check,"def valsTys (","def covers (") if not prefix else check
        check = sub(2, rf'(?m)^def (vals(?:Tys|Tel)) \(', r'def hinted\1 (', check)
        check = sub(2, r'\b'+argBase+r'(\.valsTys|\.valsTel|\.elems)\b',target+r'\1',check)
        check += "\n\n"+extract(check_text, "mutual\n  def checkExprAt", "\nattribute [local simp]")
        check = sub(39, r'(?<!\.)\bvals(Tys|Tel) ',r'hintedvals\1 ',check)
        check = sub(2, r'(?<!\.)\b(check(?:Spread|Join|JoinParts|Interp)At) ',target+r'Interpolation.\1 ',check)
        check = replace(11, check, "factsEntailedAt (Γ.extend t)", "CertificateScan.factsEntailed (Γ.extend t)")
        # An if without else that passes its fact: the yes branch uses its facts, and q uses the facts of the false branch.
        check = sub(1,
            r"(CertificateScan\.factsEntailed [^\n]*\(h\.proofsAt 0\)),\n\s+"
            r"(CertificateScan\.factsEntailed [^\n]*\(h\.proofsAt 1\)),\n\s+"
            r"factsEntailedAt (Γ q\.proofSteps \(Γ\.facts \+\+ fn\) \[u\] \(h\.proofsAt 2\)), (annotation q C Γ path b),\n\s+"
            r"(checkBlockAt [^\n]* gy)\]",
            lambda m: f"Draft.after ({m[1]})\n              ({m[5]}),\n            Draft.after ({m[2]})\n"
                      f"              (CertificateScan.factsEntailed {m[3]}), {m[4]}]", check)
        if prefix:
            check = sub(88, r"(?<!\.)\b(annotation|head) (?=q )", r"CheckOpen.\1 ", check)
        check = sub(39, r"(?<!\.)\bsubtype (?=q )", "CertificateScan.subtype ", check)
        check = proofDraft(check, 4)
        # A branch uses only its own facts; keep those dependencies separate.
        def branch(match):
            yes, no, yes_body, no_body = match.groups()
            return f"Draft.after ({yes})\n              ({yes_body}),\n            Draft.after ({no})\n              ({no_body}),"
        check = sub(2, 
            r"(CertificateScan\.factsEntailed [^\n]*\(h\.proofsAt 0\)),\n\s+"
            r"(CertificateScan\.factsEntailed [^\n]*\(h\.proofsAt 1\)),\n\s+"
            r"(checkBlockAt [^\n]* gy),\n\s+"
            r"(check(?:Block|Expr)At [^\n]* gn),", branch, check)
        check = sub(1, 
            r"(CertificateScan\.factsEntailed [^\n]*\(h\.proofsAt 0\)),\n\s+"
            r"(check(?:Block|Expr)At [^\n]*(?: gy| gr)),?",
            lambda m: f"Draft.after ({m[1]})\n              ({m[2]})" + ("," if m[0].endswith(",") else ""), check)
        check = sub(4, 
            r"(checkExprAt [^\n]*\(child path 0\) e [^\n]* ε ge),\n\s+"
            r"(checkBlockAt q rows [^\n]*(?:\n[ ]+(?!\|)[^\n]*?)?\b(?:gr|gb)),",
            lambda m: f"Draft.after ({m[1]})\n          ({m[2]}),", check, flags=re.S)
        # The statements after an if that passes its fact use q only when its query and the branch facts hold,
        # so their queries depend on the pending queries of that statement.
        check = sub(1,
            r"(checkExprAt [^\n]*\(child path 0\) e \(\.refined \(\.base \.unit\) \(\(h\.pred 0\)\.shiftV 1 0\)\) ε ge),\n"
            r"(\s+)(decide \(¬ e\.Exits\)), (checkBlockAt q rows [^\n]* gr),",
            lambda m: f"Draft.after ({m[1]})\n{m[2]}  ({m[4]}),\n{m[2]}{m[3]},", check)
        # A join retains its subtype certificate and checks it in its original context.
        check = replace(2, check, "allChecks [checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc",
            "allChecks [joins q Γ Φ (h.subtypes.drop 1),\n"
            "            checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc")
        check = replace(1, check, "allChecks [checkBlockAt q rows Δ C Γ Φ R .other (child path 0) body a eb gb",
            "allChecks [joins q Γ Φ h.subtypes,\n"
            "            checkBlockAt q rows Δ C Γ Φ R .other (child path 0) body a eb gb")
        check = replace(9, draftChecks(check, 9, 75 if prefix else 74), "(q : Input)", "(q : Check.Input)")
        check = sub(2,
            r"Draft.all \[joins q Γ Φ \(h.subtypes.drop 1\),\n"
            r"[ ]+(checkExprAt[^\n]+ ε gc), (decide \(Ordinary t\)),\n"
            r"(\s+CertificateScan.subtype[^\n]+),\n"
            r"(\s+Draft.after .*?\n\s+CheckFormation.declaredTy[^\n]+)\]",
            r"Draft.afterJoins (\1) (Draft.all [\2,\3,\n"
            r"            Draft.afterJoins (joins q Γ Φ (h.subtypes.drop 1)) (Draft.all [\n\4])])",
            check, flags=re.S)
        # The branches of an if read the facts of the condition's refined versions. When a version falls back to
        # its query, the queries of the branches depend on that pending query.
        check = replace(2, check,
            "Draft.afterJoins (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc) (Draft.all [",
            "Draft.afterCondition (checkExprAt q rows Δ C Γ Φ R .other (child path 0) cond t ε gc) (Draft.all [")
        check = sub(2,
            r"Draft.all \[(rawTyEq q\.formation\.atoms [^\n]+ a),\n(\s+)"
            r"(checkExprAt q rows Δ C Γ Φ R \.other \(child path 0\) cond t ε gc), (decide \(Ordinary t\)),\n"
            r"(.*?)\]\n(?=\s+\| _, _ => false)",
            lambda m: f"Draft.afterVersions ({m[3]})\n{m[2]}(Draft.all [{m[1]}, {m[4]},\n{m[5]}])\n",
            check, flags=re.S)
        # The right operand of a refined version reads the left facts, and the version reads the left version.
        check = sub(2,
            r"Draft.all \[(checkExprAt q rows Δ C Γ Φ R \.other \(child path 0\) lhs t ε gl), (decide \(Ordinary t\)),\n"
            r"(\s+)(CertificateScan\.subtype [^\n]+),\n"
            r"\s+(CertificateScan\.factsEntailed [^\n]+\n\s+\(facts\.map \(Pred\.shiftV 1 0\)\) \(h\.proofsAt 0\)),\n"
            r"\s+(checkExprAt q rows Δ C Γ facts R p \(child path 1\) rhs a ε gr),\n"
            r"\s+(checkExprAt q rows Δ C Γ Φ R p \(child path 2\) [^\n]+),\n"
            r"\s+(CheckFormation\.declaredTy q\.formation q\.D\.core C Γ path a)\]",
            lambda m: f"Draft.afterVersions ({m[1]})\n{m[3]}(Draft.all [{m[2]}, {m[4]},\n"
                      f"{m[3]}Draft.after ({m[5]})\n{m[3]}  ({m[6]}),\n{m[3]}{m[7]},\n{m[3]}{m[8]}])",
            check)
        # The right operand of an ordinary and/or reads the facts of the left operand. When a fact falls back to
        # its query, the queries of the right operand depend on that pending query.
        check = sub(2,
            r"(CertificateScan\.factsEntailed [^\n]+\n\s+\(facts\.map \(Pred\.shiftV 1 0\)\) \(h\.proofsAt 0\)),\n\s+"
            r"(checkExprAt q rows Δ C Γ facts R p \(child path 1\) rhs \(\.base \.boolean\) ε gr)\]",
            lambda m: f"Draft.after ({m[1]})\n              ({m[2]})]", check)
        check = sub(1,
            r"Draft.all \[joins q Γ Φ h.subtypes,\n(\s+checkBlockAt[^\n]+\n[^]]+)\]",
            r"Draft.afterJoins (joins q Γ Φ h.subtypes) (Draft.all [\n\1])", check)
        check = sub(2,
            r"Draft.all \[(check(?:Expr|Block)At [^\n]+ \(h.ty 0\) \(h.eff 0\) g[eb]),\n"
            r"(\s+)(CertificateScan.subtype q Γ Φ h 0 \(h.ty 0\) a[^\n]+)\]",
            r"Draft.afterJoins (\1)\n\2(Draft.all [\3])", check)
        # The argument comparison uses the types inferred for the evaluated expressions.
        def argument_checks(match):
            children = match[1].strip().removesuffix(",")
            prior = f"Draft.all [{children}]" if "\n" in children else children
            indentation = match[1].split("\n")[-1]
            return f"Draft.afterJoins ({prior})\n{indentation}  (Draft.all [{match[2]}])]"
        check = sub(29,
            r"((?:check(?:Expr|Types|Fixed)At [^\n]+,\n[ ]+)+)"
            r"((?:hintedvals(?:Tys|Tel)|\w+Interpolation\.check\w+) .*?)"
            r"\](?=\n[ ]*\|)",
            argument_checks, check, flags=re.S)
        lean += check + "\n\nend " + target+"\n\n"
    lean = sub(143, r" &&(?=\s)", " AND", lean)
    lean += "end\nend Benitoite.Release.Refinement.Surface.CertificateScan\n"
    return lean

def draft_infer():
    lean = """import Benitoite.Release.Refinement.Surface.CertificateDraftCheck

namespace Benitoite.Release.Refinement.Surface.CertificateScan

noncomputable section
namespace Inference
open CheckInfer CheckArguments CheckSubtyping CheckCompare
"""
    src = read("CheckInferCertificates")
    lean += replace(2, extract(src, "mutual\n  private def tyNodes", "private def BinaryQueries"), "logicProofAt certs", "taggedProofWithAt certs")
    lean += "\n\n"
    lean += replace(2, extract(src, "mutual\n  private def valueDictionary", "/-- 位置ごとの期待型"), "logicProofAt certs", "taggedProofWithAt certs")
    lean += "\n\n"
    lean += extract(src,"def inferValsTys (","def argumentValuePath")
    lean = sub(1, r"(?ms)^/--(?:(?!-/).)*-/\s*\Z", "", lean)
    lean = replace(10, lean, "(certs : Certificates)", "(certs : Source)")
    lean += "\n\nend Inference\n\n"
    for name, ns in [("CheckInfer", "Closed"), ("CheckOpenInfer", "Opened")]:
        src = read(name)
        contents = extract(src,"open Check ", "/-- 従来の候補が独立検査を通る") if ns == "Closed" else extract(src,"open Check ", "theorem inferBlockExpected_legacy")
        contents = dropTheorems(contents)
        contents = sub(1, r"^open Check .*", "open Check CheckArguments CheckSubtyping CheckCompare", contents)
        contents = sub(1, r"(?m)^open CheckValueBinding$", "open CheckValueBinding\nopen CheckInfer hiding inferLe inferArg inferElems inferValsTys inferValsTel coerceExpr coerceBlock bindValue\nopen Inference", contents)
        contents = sub(6 if ns == "Closed" else 2, r"(?ms)^(private def inferExprCandidates|def inferExpr|private def inferBlockCandidates|def inferBlock|private def inferBlockExpectedCandidates|def inferBlockExpected) \(.*?(?=^\s*(?:/--|def |private def |end)|\Z)", "", contents)
        contents = sub(1, r"(?m)^(private def) inferBlockExpectedFuel ", r"def inferBlockExpectedFuel ", contents)
        contents = replace(7, contents, "logicProofAt certs","taggedProofWithAt certs")
        contents = replace(3, contents, "CheckInfer.Result (Ty × List LogicCertificate)",
                                    "CheckInfer.Result (Ty × List LeCertificate)")
        contents = replace(1, contents, "if LeCertificate.checkAs q.formation.atoms q.D.core Γ Φ q.proofSteps a b ab then .ok (b, [])",
            """let forward := subtypeDraftAs q.formation.atoms q.D.core Γ Φ q.proofSteps a b ab
  if forward.progress == .checked then .ok (b, [ab])""")
        contents = replace(1, contents, "if LeCertificate.checkAs q.formation.atoms q.D.core Γ Φ q.proofSteps b a ba then .ok (a, [])",
            """let reverse := subtypeDraftAs q.formation.atoms q.D.core Γ Φ q.proofSteps b a ba
    let observedForward := if certs.speculate && forward.hasQueryFailure then [ab] else []
    if reverse.progress == .checked then .ok (a, observedForward ++ [ba])""")
        contents = replace(1, contents, "if certs.bindingMode == .related && rawTyEq q.formation.atoms a.core b.core then .ok (a.core, []) else",
            """let observedReverse := if certs.speculate && reverse.hasQueryFailure then [ba] else []
      if certs.speculate && forward.progress == .pending then .ok (b, ab :: observedReverse)
      else if certs.speculate && reverse.progress == .pending then .ok (a, observedForward ++ [ba])
      else
      let observed := observedForward ++ observedReverse
      if certs.bindingMode == .related && rawTyEq q.formation.atoms a.core b.core then .ok (a.core, observed) else""")
        contents = replace(1, contents, "let observed := CheckDiagnostics.leQueries ab ++ CheckDiagnostics.leQueries ba",
            "")
        contents = replace(2, contents, "proofLists := hints.proofLists ++ [observed]",
                                     "subtypes := hints.subtypes ++ observed")
        contents = replace(2, contents, "proofLists := [observed]", "subtypes := observed")
        contents = replace(1, contents, "let c := proof goal index",
            "let c := taggedProofWithAt {certs with obligation := .branchFact} (Γ.extend t) premise path index (goal.shiftV 1 0)")
        contents = replace(1, contents, "| .rejected | .unknown (some .stepsExhausted) => if (certs.logic path index).isSome then facts ++ [(goal, c)] else facts",
            "| .rejected | .unknown (some .stepsExhausted) => if externalState c == .supplied || (certs.speculate && externalState c == .absent) then facts ++ [(goal, c)] else facts")
        contents = replace(1, contents, "| none => inferLe q certs Γ rf' (child path 3)",
            "| none => inferLe q ({certs with obligation := .andSubtype} : Source) Γ rf' (child path 3)")
        contents = sub(1, r"let subOk := LeCertificate.checkAs ([^\n]+) \|\|\n +(\(certs\.logic \(child path 3\) 0\)\.isSome)",
            r"let subDraft := subtypeDraftAs \1\n            let subOk := if certs.speculate then subDraft.canInspect else subDraft.progress == Progress.checked || \2", contents)
        contents = replace(1, contents, "| none => taggedProofWithAt certs Γ (Γ.facts ++ Φ) (child path 2) 0 falseGoal",
            "| none => taggedProofWithAt {certs with obligation := .andFalse} Γ (Γ.facts ++ Φ) (child path 2) 0 falseGoal")
        contents = replace(1, contents, "| .rejected | .unknown (some .stepsExhausted) => (certs.logic (child path 2) 0).isSome",
            "| .rejected | .unknown (some .stepsExhausted) => externalState falseProof == .supplied || (certs.speculate && externalState falseProof == .absent)")
        # 条件の位置の篩付きの or の版も、and の版と同じ印で照会を記録する。
        contents = replace(1, contents, "| none => inferLe q certs Γ rn (child path 3)",
            "| none => inferLe q ({certs with obligation := .andSubtype} : Source) Γ rn (child path 3)")
        contents = sub(1, r"let orSubOk := LeCertificate.checkAs ([^\n]+) \|\|\n +Option\.isSome (\(certs\.logic \(child path 3\) 0\))",
            r"let orSubDraft := subtypeDraftAs \1\n            let orSubOk := if certs.speculate then orSubDraft.canInspect else orSubDraft.progress == Progress.checked || \2.isSome", contents)
        contents = replace(1, contents, "| none => taggedProofWithAt certs Γ (Γ.facts ++ Φ) (child path 2) 0 trueGoal",
            "| none => taggedProofWithAt {certs with obligation := .andFalse} Γ (Γ.facts ++ Φ) (child path 2) 0 trueGoal")
        contents = replace(1, contents, "let trueOk : Bool := match trueProof.result q.proofSteps (Γ.facts ++ Φ) trueGoal with\n              | .rejected | .unknown (some .stepsExhausted) => Option.isSome (certs.logic (child path 2) 0)",
            "let trueOk : Bool := match trueProof.result q.proofSteps (Γ.facts ++ Φ) trueGoal with\n              | .rejected | .unknown (some .stepsExhausted) => externalState trueProof == .supplied || (certs.speculate && externalState trueProof == .absent)")
        # if だけの形の q の照会は、示せないときに事実を渡さない形へ戻る。走査では照会を記録するため推測で採る。
        contents = replace(1, contents, "let factOk : Bool := match proof.result q.proofSteps (Γ.facts ++ fn) u with\n              | .rejected | .unknown (some .stepsExhausted) => Option.isSome (certs.logic (child path 2) 0)",
            "let factOk : Bool := match proof.result q.proofSteps (Γ.facts ++ fn) u with\n              | .rejected | .unknown (some .stepsExhausted) => externalState proof == .supplied || (certs.speculate && externalState proof == .absent)")
        contents = replace(1, contents, "fun target allowed => .node rule\n",
                                     "fun target _allowed => .node rule\n", first=True)
        contents = sub(4, r"(?ms)^/--(?:(?!-/).)*-/\s*(?=(?:/--|end|\Z))", "", contents)
        contents += replace(1, """

def draftWith (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (path : List Nat)
    (body : Block) (a : Ty) (e : Eff) : CheckInfer.Result Draft := do
  let synth ← inferBlockExpectedFuel (4 * blockNodes body + 4) q certs rows [] C Γ Φ (some a) .tail path body a e
  return {checker}.checkBlockAt q rows [] C Γ Φ (some a) .tail path body a e
    (CheckFinite.guide q.formation.atoms synth.guide)
""", "{checker}", ns)
        contents = replace(34, contents, "(certs : Certificates)", "(certs : Source)")
        contents += """

def draft (q : Check.Input) (certs : Certificates) (rows : List Bool)
    (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (path : List Nat)
    (body : Block) (a : Ty) (e : Eff) : CheckInfer.Result Draft :=
  draftWith q {toCertificates := certs} rows C Γ Φ path body a e
"""
        lean += "namespace " + ns+"Infer\n\n" + contents.rstrip() + "\n\nend "+ns+"Infer\n\n"
    lean += "end\nend Benitoite.Release.Refinement.Surface.CertificateScan\n"
    return lean


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the generated files without writing")
    args = parser.parse_args()
    files = {"CertificateDraftCheck.lean": draft_check(), "CertificateDraftInfer.lean": draft_infer()}
    for name, source in files.items():
        path = SURFACE / name
        boundary = source.index("\n\n")
        source = source[:boundary] + HEADER + source[boundary:]
        source = "\n".join(line.rstrip() for line in source.splitlines()) + "\n"
        if args.check:
            if path.read_text(encoding="utf-8") != source:
                raise SystemExit(f"{path.name} differs from generated rules")
        else:
            path.write_text(source, encoding="utf-8")


if __name__ == "__main__":
    main()
