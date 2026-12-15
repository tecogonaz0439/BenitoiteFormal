import Benitoite.Release.Refinement.Surface.CheckAccept
import Benitoite.Release.Refinement.Surface.PredicateCalls
import Benitoite.Release.Refinement.SurfaceStandardSupport

/-! # 判定の真の枝の事実を篩付きの引数へ渡す実入口の局所確認

`if String.charactersIn(text: s, minimum: 'a', maximum: 'z') then need(text: s) …` のように、公開の判定の呼び出しを
条件に書き、真の枝で同じ局所を篩付きの引数を持つ利用者の関数へ渡す形を、実入口 `CheckAccept.checkProgramAccepted`
に通す。条件の呼び出しは準備の段（`CheckPreparation.prepare`）が判定の内部行へ解決し、結果の一致の篩
（`PredicateRows.Entry.result`）が真の枝に判定の述語を、偽の枝にその否定を与える（設計書 01-12「Surface checking and acceptance with refinements」）。
端がリテラルでない `String.charactersIn` と、pattern が相対形か値の局所である `Scope.pathMatches`・`Scope.hostMatches`
は内部行にならない（`PredicateCalls.identify`。篩の中の写しの `PublicNames.charactersInPredicate`・`memberPredicate`
と同じ条件）ので、呼び出しは篩の無い `Boolean` を返し、枝に事実を足さない。

後半は `String.fromCharacters`（p309、`StandardStringOrdinaryResponse.FromCharacters.signature`）の結果を、文字数の篩の
位置へ置く形である。全ての要素が値の文字のリテラル `['a', 'é', 'c']` は、引数の位置では値として渡り
（`Expr.argValueOf?`）、結果の篩は `List.length(listValue [...])` を開いた述語になる。

各入力は、検査する証明書を渡さない入力と、核（`Certificate.check`）が再検査した証明書だけを渡す入力の二通りで判断する。
宣言表・証明書の探索は `AndConditionEntryExamples` と `ListLiteralEntryExamples` に倣い、問い合わせは準備の段の後の
入力と本体から集める。
-/
namespace Benitoite.Release.Refinement.Surface.PredicateBranchEntryExamples
open CheckTables PredicateRows Scope.Domain
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 8000000

/-! ## 組込みの表と字面の簡約 -/

private theorem characters_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.charactersIn" =
      some (PredicateResponse.API.signature .characters) := rfl
private theorem path_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Scope.pathMatches" = some (PredicateResponse.API.signature .path) := rfl
private theorem host_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "Scope.hostMatches" = some (PredicateResponse.API.signature .host) := rfl
private theorem fromCharacters_lookup (P : Refinement.Program) :
    (StandardModel.builtins P).sig "String.fromCharacters" =
      some StandardStringOrdinaryResponse.FromCharacters.signature := rfl

/-- 公開の判定の名前の照合を、cbv が文字列の比較で辿らないよう先に示す（`StringFromCharactersEntryExamples` と同じ）。 -/
private theorem characters_api : PredicateCalls.apiOfName "String.charactersIn" = some .characters := by
  first | rfl | decide
private theorem path_api : PredicateCalls.apiOfName "Scope.pathMatches" = some .path := by
  first | rfl | decide
private theorem host_api : PredicateCalls.apiOfName "Scope.hostMatches" = some .host := by
  first | rfl | decide
private theorem fromCharacters_api : PredicateCalls.apiOfName "String.fromCharacters" = none := by
  first | rfl | decide

/-- 絶対形の `"/data/**"` は木のパターン。 -/
private theorem parsed_data : parseAtPattern .path (.const (.string "/data/**")) =
    some (.path (.tree ["data"])) := by decide +kernel

/-- 相対形の `"data/**"` は root からの形であり、絶対形のパスではない。 -/
private theorem parsed_relative : parseAtPattern .path (.const (.string "data/**")) =
    some (.based .root (.tree ["data"])) := by decide +kernel

private theorem parsed_host : parseAtPattern .host (.const (.string "example.com")) =
    some (.host (.name (.exact ["example", "com"]))) := by
  have lower : "example.com".toLower = "example.com" := by decide +kernel
  have input : parseAtInput .host (.const (.string "example.com")) =
      some (.absolute (.host (.name ["example", "com"]))) := by
    simp +decide [parseAtInput, parseTargetInput, parseHost, parseIPv4,
      splitText, splitChars, lower, NameWordWF, NameLabelWF, FourDigitLabels]
  have many : "example.com".startsWith "**." = false := by decide +kernel
  have one : "example.com".startsWith "*." = false := by decide +kernel
  have pieces : ("example.com".toList.splitOn '/').map String.ofList = ["example.com"] := by decide +kernel
  have pattern : parseHostPatternText "example.com" = some (.name (.exact ["example", "com"])) := by
    simp only [parseHostPatternText, many, one, Bool.false_eq_true, ↓reduceIte, pieces, input]
    decide +kernel
  simp only [parseAtPattern, parsePatternText, pattern, Option.map_some, Option.bind_some]
  decide +kernel

attribute [local cbv_opaque] StandardModel.builtins parseAtPattern
attribute [local cbv_eval] characters_lookup path_lookup host_lookup fromCharacters_lookup
  characters_api path_api host_api fromCharacters_api parsed_data parsed_relative parsed_host

/-! ## 入力の定義 -/

private def unit : Ty := .base .unit
private def str : Ty := .base .string
private def chr : Ty := .base .character
private def int : Ty := .base .integer

private def args (es : List Expr) : Exprs := es.foldr Exprs.cons .nil

private def definition (names : List String) (params : List Ty) (ret : Ty) (body : Block) : Def :=
  { tparams := [], neffs := 0, names := names, params := params, ret := ret, eff := .empty, body := body }

private def character (c : Char) : Expr := .literal (.character c)
private def text (s : String) : Expr := .literal (.string s)

/-- `function need(<label>: String{v | <predicate(v)>}) -> Unit`、本体は `()`。 -/
private def needDef (label : String) (predicate : Term → Pred) : Def :=
  definition [label] [.refined str (predicate (.var 0))] unit (.last .unit)

private def needCall (label : String) (e : Expr) : Expr :=
  .call (.funName "need" [] []) [some label] [0] (args [e])

/-- 一つの引数 `s: String`（局所 0）を受ける本体。 -/
private def probeDef (body : Block) : Def := definition ["s"] [str] unit body

/-- `if <condition> then <yes> else <no> end if` を本体の最後に置く。 -/
private def branches (condition : Expr) (yes no : Block) : Block := .last (.ite condition yes no)

/-! ### String.charactersIn -/

private def charactersPred (t : Term) : Pred := (Entry.characters 'a' 'z').predicate t

/-- `String.charactersIn(text: <target>, minimum: <lo>, maximum: <hi>)`。 -/
private def charactersCall (target lo hi : Expr) : Expr :=
  .call (.primName "String.charactersIn" [] [] []) [some "text", some "minimum", some "maximum"] [0, 1, 2]
    (args [target, lo, hi])

private def charactersCondition : Expr := charactersCall (.local 0) (character 'a') (character 'z')

private def charactersNeed : Def := needDef "text" charactersPred

/-- (a) 真の枝で篩付きの引数へ渡す。 -/
private def charactersTrueDef : Def :=
  probeDef (branches charactersCondition (.last (needCall "text" (.local 0))) (.last .unit))

/-- (b) 偽の枝で渡す。 -/
private def charactersFalseDef : Def :=
  probeDef (branches charactersCondition (.last .unit) (.last (needCall "text" (.local 0))))

/-- (c) 端がリテラルでない `function probe(s: String, m: Character) -> Unit`、
`if String.charactersIn(text: s, minimum: m, maximum: 'z') then need(text: s) else () end if`。局所は m が 0、s が 1。 -/
private def charactersDynamicDef : Def :=
  definition ["s", "m"] [str, chr] unit
    (branches (charactersCall (.local 1) (.local 0) (character 'z'))
      (.last (needCall "text" (.local 1))) (.last .unit))

/-- (d) 真の枝で束縛の注釈へ渡す `bind t: String{v | String.charactersIn(text: v, minimum: 'a', maximum: 'z')} <- s`。 -/
private def charactersBindDef : Def :=
  probeDef (branches charactersCondition
    (.bind .bind (.refined str (charactersPred (.var 0))) (.local 0) (.last .unit)) (.last .unit))

/-- (d 偽) 偽の枝で同じ束縛をする。 -/
private def charactersBindFalseDef : Def :=
  probeDef (branches charactersCondition (.last .unit)
    (.bind .bind (.refined str (charactersPred (.var 0))) (.local 0) (.last .unit)))

/-- (a 範囲違い) 真の枝の事実は `'a'..'z'` で、引数は `'a'..'y'` を要求する。 -/
private def charactersNarrowNeed : Def := needDef "text" fun t => (Entry.characters 'a' 'y').predicate t

/-! ### Scope.pathMatches・Scope.hostMatches -/

private def dataPred (t : Term) : Pred := (Entry.path (.tree ["data"])).predicate t
private def hostPred (t : Term) : Pred := (Entry.host (.name (.exact ["example", "com"]))).predicate t

/-- `Scope.pathMatches(pattern: <pattern>, path: <target>)`。 -/
private def pathCall (pattern target : Expr) : Expr :=
  .call (.primName "Scope.pathMatches" [] [] []) [some "pattern", some "path"] [0, 1] (args [pattern, target])

/-- `Scope.hostMatches(pattern: <pattern>, host: <target>)`。 -/
private def hostCall (pattern target : Expr) : Expr :=
  .call (.primName "Scope.hostMatches" [] [] []) [some "pattern", some "host"] [0, 1] (args [pattern, target])

private def pathNeed : Def := needDef "path" dataPred
private def hostNeed : Def := needDef "host" hostPred

private def pathTrueDef : Def :=
  probeDef (branches (pathCall (text "/data/**") (.local 0)) (.last (needCall "path" (.local 0))) (.last .unit))
private def pathFalseDef : Def :=
  probeDef (branches (pathCall (text "/data/**") (.local 0)) (.last .unit) (.last (needCall "path" (.local 0))))
/-- 相対形の pattern `"data/**"`。 -/
private def pathRelativeDef : Def :=
  probeDef (branches (pathCall (text "data/**") (.local 0)) (.last (needCall "path" (.local 0))) (.last .unit))
/-- pattern が局所 `function probe(s: String, pattern: String) -> Unit`。局所は pattern が 0、s が 1。 -/
private def pathDynamicDef : Def :=
  definition ["s", "pattern"] [str, str] unit
    (branches (pathCall (.local 0) (.local 1)) (.last (needCall "path" (.local 1))) (.last .unit))

private def hostTrueDef : Def :=
  probeDef (branches (hostCall (text "example.com") (.local 0)) (.last (needCall "host" (.local 0))) (.last .unit))
private def hostFalseDef : Def :=
  probeDef (branches (hostCall (text "example.com") (.local 0)) (.last .unit) (.last (needCall "host" (.local 0))))
private def hostDynamicDef : Def :=
  definition ["s", "pattern"] [str, str] unit
    (branches (hostCall (.local 0) (.local 1)) (.last (needCall "host" (.local 1))) (.last .unit))

/-! ### String.fromCharacters -/

private def countIs (bytes : Bool) (t : Term) (n : Int) : Pred :=
  .eq (.measure (if bytes then .stringBytes else .stringCharacters) t) (.integer n)

private def fromCharacters (cs : Expr) : Expr :=
  .call (.primName "String.fromCharacters" [] [] []) [some "cs"] [0] (args [cs])

/-- `é` を含む長さ3の文字のリテラルの列。文字数は3、UTF-8 のバイト数は4である。 -/
private def letters : Expr := .list chr (args [character 'a', character 'é', character 'c'])

private def charactersLength3 : Ty := .refined (.list chr) (.eq (.measure .listLength (.var 0)) (.integer 3))

/-- 結果の位置: `function make(<params>) -> String{s | <count>(s) = 3}`、`return String.fromCharacters(cs: <cs>)`。 -/
private def makeDef (bytes : Bool) (names : List String) (params : List Ty) (cs : Expr) : Def :=
  definition names params (.refined str (countIs bytes (.var 0) 3)) (.last (fromCharacters cs))

/-- 引数の位置: `function need(text: String{s | <count>(s) = 3}) -> Unit` へ `need(text: String.fromCharacters(cs: <cs>))`。 -/
private def countNeed (bytes : Bool) : Def := needDef "text" fun t => countIs bytes t 3
private def useDef (names : List String) (params : List Ty) (cs : Expr) : Def :=
  definition names params unit (.last (needCall "text" (fromCharacters cs)))

/-! ## 実入口の入力 -/

private def source (defs : List (String × Def)) : Program :=
  { ({} : Materials).program with
    defs := lookup defs
    cons := (StandardModel.program []).cons
    dataConstructors := fun name =>
      (StandardModel.constructors.filter (fun e => e.2.data == name)).map Prod.fst
    dataInfo := (StandardModel.program []).dataInfo }

private def primitive (name : String) : Bool :=
  name == "String.charactersIn" || name == "Scope.pathMatches" || name == "Scope.hostMatches" ||
    name == "String.fromCharacters"

private def input (defs : List (String × Def)) : Check.Input where
  D := (source defs).declarations
  builtinSource := .standard (StandardModel.program [])
  satDec := fun _ _ parameter => !parameter.equality && !parameter.key
  admitsDec := fun name _ ts => primitive name && ts.isEmpty
  opPrim := fun _ _ => none
  formation := { atoms := StandardSupport.atoms, ctors := (source defs).dataConstructors }
  proofSteps := 1000
  defs := defs.map Prod.fst

private def accept : CheckAccept.AcceptInput :=
  { ok := "Result.Ok", rules := fun _ => none,
    limits := ⟨⟨100, 100⟩, ⟨100, 100⟩⟩, methodKey := fun i m => i ++ "." ++ m }

/-! ## 証明書の探索

`AndConditionEntryExamples` の探索（係数1の事実の結合を三つまで、閉じた述語の葉 `closed`）に、
`ListLiteralEntryExamples` の登録済みの補題 `listValueLength` の葉を加えた。証明書は核の `Certificate.check` を
通ったものだけを渡す。 -/

private def combineConflict (keys : KeyTable) (facts : List NNF) (ids : List Nat) : Option Refutation := do
  let terms := ids.map (·, 1)
  let sum ← linearCombination keys.length facts terms
  if sum.coefficients == List.replicate keys.length 0 && decide (sum.bound < 0) then
    some (.derive (.combine terms sum) (.closeLinear facts.length))
  else none

private def linearConflict (keys : KeyTable) (facts : List NNF) : Option Refutation :=
  let pairs := facts.zipIdx.findSome? fun (_, i) => facts.zipIdx.findSome? fun (_, j) =>
    if CertificateKernel.closeAtom facts i j then some (.closeAtom i j)
    else if CertificateKernel.closeLinear facts i then some (.closeLinear i)
    else combineConflict keys facts [i, j]
  let closed := facts.zipIdx.findSome? fun (fact, i) => match fact with
    | .literal p true => if p.closedTrue then some (.builtin ⟨p, .closed, [], []⟩
        (.consume (.closeAtom facts.length i))) else none
    | .literal p false => if (Pred.not p).closedTrue then some (.builtin ⟨.not p, .closed, [], []⟩
        (.consume (.closeAtom i facts.length))) else none
    | _ => none
  match pairs.orElse (fun _ => closed) with
  | some proof => some proof
  | none =>
    let n := facts.length
    (List.range n).findSome? fun i => (List.range n).findSome? fun j =>
      if i < j then (List.range n).findSome? fun k =>
        if j < k then combineConflict keys facts [i, j, k] else none
      else none

private def nnfWeight : NNF → Nat
  | .and a b | .or a b => 1 + nnfWeight a + nnfWeight b
  | _ => 1

private def proofSearch (keys : KeyTable) : Nat → List NNF → List NNF → Option Refutation
  | 0, _, _ => none
  | fuel + 1, todo, facts =>
    match linearConflict keys facts with
    | some proof => some proof
    | none => match todo with
      | [] => none
      | .falsity :: _ => some (.consume (.closeAtom 0 0))
      | .truth :: rest => (proofSearch keys fuel rest facts).map Refutation.consume
      | .and a b :: rest => (proofSearch keys fuel (a :: b :: rest) facts).map Refutation.consume
      | .or a b :: rest => do
        return .cases (← proofSearch keys fuel (a :: rest) facts) (← proofSearch keys fuel (b :: rest) facts)
      | atom :: rest => (proofSearch keys fuel rest (facts ++ [atom])).map Refutation.consume

/-- 線形の鍵に現れる `List.length(listValue slots)` ごとの `listValueLength` の葉。 -/
private def literalLeaves (keys : KeyTable) : List PreparedLeaf :=
  let lists := keys.filterMap fun t => match t with
    | .measure .listLength (.listValue slots) => some slots
    | _ => none
  (lists.foldl (fun acc slots => if acc.any (· == slots) then acc else acc ++ [slots]) []).map fun slots =>
    ⟨.eq (.measure .listLength (.listValue slots)) (.integer slots.length), .listValueLength, [.listValue slots], []⟩

private def refuteWith (query : CheckSubtyping.LogicQuery) (leaves : List PreparedLeaf) : Option Certificate := do
  let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
  let keys := premise.linearKeys ++ query.goal.linearKeys ++ leaves.flatMap (·.predicate.linearKeys)
  let nnf ← normalize keys (.and premise (.not query.goal)) false
  let todo ← (leaves.reverse.mapM fun l => normalize keys l.predicate false).map (· ++ [nnf])
  let proof ← proofSearch keys (todo.foldl (fun n q => n + nnfWeight q) 1) todo []
  let c : Certificate := .refute (leaves.foldr Refutation.builtin proof)
  if c.check [] .empty [] query.premises query.goal then some c else none

/-- 葉を使わない反駁を先に試し、閉じなければ `listValueLength` の葉を加えて試す。 -/
private def queryCertificate (query : CheckSubtyping.LogicQuery) : Option Certificate :=
  (refuteWith query []).orElse fun _ =>
    let premise := Pred.ofConjuncts (query.premises.flatMap Pred.conjuncts)
    match literalLeaves (premise.linearKeys ++ query.goal.linearKeys) with
    | [] => none
    | leaves => refuteWith query leaves

private def bodyQueries (q : Check.Input) (certs : CheckInfer.Certificates) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (path : List Nat) : Tel → Block → List CheckSubtyping.LogicCertificate
  | .param _ a rest, body => bodyQueries q certs rows C (Γ.extend a) path rest body
  | .done a e, body =>
    match CheckInfer.inferBlockExpected q certs rows [] C Γ [] (some a) .tail path body a e with
    | .error _ => []
    | .ok s => CheckDiagnostics.guideQueries s.guide

/-- 問い合わせを集めるための仮の証明書（`AndConditionEntryExamples` と同じ）。核の検査を通らないので受理に使わない。 -/
private def probeLogic : List Nat → Nat → Option CheckSubtyping.ExchangeCertificate :=
  fun _ index => some { certificate := .use index, actions := [] }

/-- 準備の段の後の入力と本体で推論し、各論理の問い合わせを位置・番号とともに集める。 -/
private def probedQueries (defs : List (String × Def)) : List (List Nat × Nat × CheckSubtyping.LogicQuery) :=
  let ready := CheckPreparation.prepare (input defs) (source defs)
  (defs.zipIdx.flatMap fun ((name, _), i) => match ready.program.defs name with
    | none => []
    | some d => bodyQueries ready.input { logic := probeLogic } (CheckAdmissible.telQ d.neffs d.toFunDecl.tel)
        d.tparams [] [0, i, 1] d.toFunDecl.tel d.body).filterMap fun c => match c.certificate, c.query with
    | .use index, some query => some (query.path, index, query)
    | _, _ => none

private def requestedQueries (defs : List (String × Def)) : List CheckSubtyping.LogicQuery :=
  (probedQueries defs).map fun (_, _, query) => query

/-- 同じ位置と番号の全ての問い合わせで核の検査を通る証明書だけを渡し、無ければ none（検査器の既定の候補）にする。 -/
private def certifiedInput (defs : List (String × Def)) : Check.Input :=
  let q := input defs
  let queries := probedQueries defs
  { q with logicCertificates := fun path index =>
      let here := (queries.filter fun (p, k, _) => p == path && k == index).map fun (_, _, query) => query
      here.findSome? fun query => do
        let c ← queryCertificate query
        if here.all (fun other => c.check [] .empty [] other.premises other.goal) then
          some { certificate := c, actions := [] }
        else none }

private def entry (certified : Bool) (defs : List (String × Def)) : Except CheckAccept.EntryError Unit :=
  CheckAccept.checkProgramAccepted (if certified then certifiedInput defs else input defs) accept (source defs)

private def accepted (certified : Bool) (defs : List (String × Def)) : Bool := (entry certified defs).toBool

/-- 推論の成功の後の義務の再検査（`Check.proofFailure`）で断る。 -/
private def obligationRejected (certified : Bool) (defs : List (String × Def)) : Bool :=
  match entry certified defs with
  | .error (.typing e) => e.kind == .rejected && e.reason == "type or certificate check failed"
  | _ => false

/-- 証明書の有無のどちらでも義務の段で断り、推論が求めた問い合わせの中に核の検査を通る証明書を持たないものがある。 -/
private def proofRejected (defs : List (String × Def)) : Bool :=
  obligationRejected false defs && obligationRejected true defs &&
  (requestedQueries defs).any (fun query => (queryCertificate query).isNone)

/-- 準備の段が集めた判定の内部行の数（条件の呼び出しが内部行へ解決されたか）。 -/
private def collectedRows (defs : List (String × Def)) : Nat :=
  (PredicateRowCollection.collectAvoid (source defs) (CheckPreparation.sources (input defs) (source defs))
    (PredicateGeneratedNames.forbidden (input defs) (source defs))).length

/-- noncomputable な実入口を cbv で評価して #guard へ渡す（`AndConditionEntryExamples` と同じ形）。 -/
elab "predicate_branch% " label:str "(" e:term ")" : term => do
  let e ← Lean.Elab.Term.elabTermEnsuringType e (Lean.mkConst ``Bool)
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .rfl .. =>
    Lean.logInfo m!"{label.getString}: {e}"
    return e
  | .step value .. =>
    Lean.logInfo m!"{label.getString}: {value}"
    return value

elab "#predicate_branch_result " label:str "(" e:term ")" : command => do
  Lean.Elab.Command.liftTermElabM do
    let e ← Lean.Elab.Term.elabTerm e none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .rfl .. => Lean.logInfo m!"{label.getString}: {e}"
    | .step value .. => Lean.logInfo m!"{label.getString}: {value}"

/-! ## 判断

`collectedRows` は準備の段が集めた判定の内部行の数であり、条件の呼び出しが内部行に解決されたか（述語になったか）を示す。
拒否は全て、推論が成功した後の義務の再検査（`reason = "type or certificate check failed"`）での拒否である。 -/

/-! ### String.charactersIn -/

#guard predicate_branch% "(a) 内部行は一つ" (collectedRows [("need", charactersNeed), ("probe", charactersTrueDef)] == 1)
#guard predicate_branch% "(a) 真の枝で篩付きの引数へ渡す形の受理（証明書なし）" (accepted false [("need", charactersNeed), ("probe", charactersTrueDef)])
#guard predicate_branch% "(a) 受理（証明書あり）" (accepted true [("need", charactersNeed), ("probe", charactersTrueDef)])
#guard predicate_branch% "(b) 偽の枝で渡す形の拒否" (proofRejected [("need", charactersNeed), ("probe", charactersFalseDef)])
#guard predicate_branch% "(c) 端がリテラルでないと内部行にならない" (collectedRows [("need", charactersNeed), ("probe", charactersDynamicDef)] == 0)
#guard predicate_branch% "(c) 端がリテラルでない形の拒否" (proofRejected [("need", charactersNeed), ("probe", charactersDynamicDef)])
#guard predicate_branch% "(d) 真の枝で束縛の注釈へ渡す形の受理（証明書なし）" (accepted false [("probe", charactersBindDef)])
#guard predicate_branch% "(d) 受理（証明書あり）" (accepted true [("probe", charactersBindDef)])
#guard predicate_branch% "(d 偽) 偽の枝で束縛の注釈へ渡す形の拒否" (proofRejected [("probe", charactersBindFalseDef)])
#guard predicate_branch% "(a 範囲違い) 'a'..'z' の事実から 'a'..'y' を導かない" (proofRejected [("need", charactersNarrowNeed), ("probe", charactersTrueDef)])

/-! ### Scope.pathMatches・Scope.hostMatches -/

#guard predicate_branch% "(p) 内部行は一つ" (collectedRows [("need", pathNeed), ("probe", pathTrueDef)] == 1)
#guard predicate_branch% "(p) 真の枝の受理（証明書なし）" (accepted false [("need", pathNeed), ("probe", pathTrueDef)])
#guard predicate_branch% "(p) 受理（証明書あり）" (accepted true [("need", pathNeed), ("probe", pathTrueDef)])
#guard predicate_branch% "(p 偽) 偽の枝の拒否" (proofRejected [("need", pathNeed), ("probe", pathFalseDef)])
#guard predicate_branch% "(p 相対) 相対形の pattern は内部行にならない" (collectedRows [("need", pathNeed), ("probe", pathRelativeDef)] == 0)
#guard predicate_branch% "(p 相対) 拒否" (proofRejected [("need", pathNeed), ("probe", pathRelativeDef)])
#guard predicate_branch% "(p 局所) pattern が局所なら内部行にならない" (collectedRows [("need", pathNeed), ("probe", pathDynamicDef)] == 0)
#guard predicate_branch% "(p 局所) 拒否" (proofRejected [("need", pathNeed), ("probe", pathDynamicDef)])
#guard predicate_branch% "(h) 内部行は一つ" (collectedRows [("need", hostNeed), ("probe", hostTrueDef)] == 1)
#guard predicate_branch% "(h) 真の枝の受理（証明書なし）" (accepted false [("need", hostNeed), ("probe", hostTrueDef)])
#guard predicate_branch% "(h) 受理（証明書あり）" (accepted true [("need", hostNeed), ("probe", hostTrueDef)])
#guard predicate_branch% "(h 偽) 偽の枝の拒否" (proofRejected [("need", hostNeed), ("probe", hostFalseDef)])
#guard predicate_branch% "(h 局所) pattern が局所なら内部行にならない" (collectedRows [("need", hostNeed), ("probe", hostDynamicDef)] == 0)
#guard predicate_branch% "(h 局所) 拒否" (proofRejected [("need", hostNeed), ("probe", hostDynamicDef)])

/-! ### String.fromCharacters

受理は証明書を載せた入力に限る。証明書が無いと、結果の等号 `characterCount(r) = List.length(cs)` と長さの事実から
文字数3を導く含意が自動の候補で閉じない。リテラルの列の受理は、登録済みの補題 `listValueLength` の葉を要する。 -/

private def literalMake : List (String × Def) := [("make", makeDef false [] [] letters)]
private def parameterMake : List (String × Def) := [("make", makeDef false ["cs"] [charactersLength3] (.local 0))]
private def literalUse : List (String × Def) := [("need", countNeed false), ("use", useDef [] [] letters)]
private def parameterUse : List (String × Def) :=
  [("need", countNeed false), ("use", useDef ["cs"] [charactersLength3] (.local 0))]

#guard predicate_branch% "(r リテラル) 結果の位置の受理（証明書あり）" (accepted true literalMake)
#guard predicate_branch% "(r リテラル) 拒否（証明書なし）" (obligationRejected false literalMake)
#guard predicate_branch% "(r リテラル) 補題の葉が要る" ((requestedQueries literalMake).any
  fun query => (refuteWith query []).isNone && (queryCertificate query).isSome)
#guard predicate_branch% "(r リテラル バイト数) 拒否" (proofRejected [("make", makeDef true [] [] letters)])
#guard predicate_branch% "(r 引数) 結果の位置の受理（証明書あり）" (accepted true parameterMake)
#guard predicate_branch% "(r 引数) 拒否（証明書なし）" (obligationRejected false parameterMake)
#guard predicate_branch% "(r 引数 バイト数) 拒否" (proofRejected [("make", makeDef true ["cs"] [charactersLength3] (.local 0))])
#guard predicate_branch% "(u リテラル) 引数の位置の受理（証明書あり）" (accepted true literalUse)
#guard predicate_branch% "(u リテラル) 拒否（証明書なし）" (obligationRejected false literalUse)
#guard predicate_branch% "(u リテラル バイト数) 拒否" (proofRejected [("need", countNeed true), ("use", useDef [] [] letters)])
#guard predicate_branch% "(u 引数) 引数の位置の受理（証明書あり）" (accepted true parameterUse)
#guard predicate_branch% "(u 引数) 拒否（証明書なし）" (obligationRejected false parameterUse)
#guard predicate_branch% "(u 引数 バイト数) 拒否"
  (proofRejected [("need", countNeed true), ("use", useDef ["cs"] [charactersLength3] (.local 0))])

#print axioms certifiedInput
#print axioms accepted
#print axioms obligationRejected
#print axioms proofRejected
#print axioms collectedRows

end
end Benitoite.Release.Refinement.Surface.PredicateBranchEntryExamples
