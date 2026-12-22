import Benitoite.Release.Refinement.Surface.CheckFormationBase

/-!
# 組込みの記号の署名の型引数の列

組込みの論理関数の署名の照合（`LogicBuiltin.sigOk`）は、型引数の列（`SymbolSig.typeArgs`）が空であることを求める。
`listAt` は引数の形・結果が固定の sort であること・整形式を個別に確かめるので、型引数の列が空であることも個別に
確かめる。ほかの五つの行は署名の全体の等しさで確かめる。組込み以外の記号（`defined`・`param`）の適用の形成は、
署名の型引数の列を見ない（多相の `@reflect` の関数の適用は空でない型引数の列を持つ）。
-/
namespace Benitoite.Release.Refinement.Surface.ListAtSignatureExamples
open Benitoite.Release.Refinement
open CheckFormation

/-- 空でない型引数の列: 固定の sort、型変数、観測の無い位置、重複を含む複数。 -/
private def typeArgLists : List (List SortSlot) :=
  [[.fixed .integer], [.tvar 0], [.unobserved], [.fixed .integer, .fixed .integer, .tvar 0]]

private def boxSig : SymbolSig := listAtSig .data (some ("Box", .cons (.tvar 0) .nil))

/-! ## `LogicBuiltin.sigOk` -/

-- 型引数の列が空の `listAt` の署名は、結果の sort と `resultData` によらず今までどおり通る。
#guard LogicBuiltin.listAt.sigOk (listAtSig .integer)
#guard LogicBuiltin.listAt.sigOk (listAtSig .boolean)
#guard LogicBuiltin.listAt.sigOk boxSig
#guard LogicBuiltin.listAt.sigOk { listAtSig .integer with typeArgs := [] }
-- 空でない型引数の列を持つ `listAt` の署名だけが、新しく落ちる。
#guard typeArgLists.all fun ta => !LogicBuiltin.listAt.sigOk { listAtSig .integer with typeArgs := ta }
#guard typeArgLists.all fun ta => !LogicBuiltin.listAt.sigOk { boxSig with typeArgs := ta }
-- ほかの条件（引数の形、結果が固定の sort、整形式）は今までどおり。
#guard !LogicBuiltin.listAt.sigOk { listAtSig .integer with arguments := [.fixed .list] }
#guard !LogicBuiltin.listAt.sigOk { listAtSig .integer with result := .tvar 0 }
#guard !LogicBuiltin.listAt.sigOk { listAtSig .integer with resultData := some ("Box", .nil) }

-- ほかの五つの行は、既定の署名が通り、型引数の列を足した署名が落ちる（署名の全体の等しさ）。
private def others : List LogicBuiltin := [.intDiv, .intMod, .listSlice, .regexMatch, .regexPattern]
#guard others.all fun b => b.sigOk b.signature
#guard others.all fun b => typeArgLists.all fun ta => !b.sigOk { b.signature with typeArgs := ta }

/-! ## 適用の形成（`CheckFormation.termAppsFormed?`） -/

private def listAtApp (sig : SymbolSig) : Term :=
  .app (.builtin .listAt) sig [some (.listValue []), some (.integer 0)]

-- 項の中の `listAt` の適用は、型引数の列が空なら通り、空でなければ落ちる。入れ子の項でも同じ。
#guard termAppsFormed? [] (listAtApp (listAtSig .integer))
#guard typeArgLists.all fun ta => !termAppsFormed? [] (listAtApp { listAtSig .integer with typeArgs := ta })
#guard termAppsFormed? [] (.add (.integer 1) (listAtApp (listAtSig .integer)))
#guard typeArgLists.all fun ta =>
  !termAppsFormed? [] (.add (.integer 1) (listAtApp { listAtSig .integer with typeArgs := ta }))

-- 組込みの `intDiv` の適用も、型引数の列を足すと落ちる（前からの全体の等しさ）。
private def intDivApp (sig : SymbolSig) : Term := .app (.builtin .intDiv) sig [some (.integer 1), some (.integer 2)]
#guard termAppsFormed? [] (intDivApp LogicBuiltin.intDiv.signature)
#guard typeArgLists.all fun ta => !termAppsFormed? [] (intDivApp { LogicBuiltin.intDiv.signature with typeArgs := ta })

-- 組込み以外の記号の適用は、型引数の列によらず、引数の sort の照合だけで決まる（今までどおり）。
private def intSig : SymbolSig := { arguments := [.fixed .integer], result := .fixed .integer, resultData := none }
#guard ([.defined "f", .param 0] : List SymbolRef).all fun g => ([] :: typeArgLists).all fun ta =>
  termAppsFormed? [] (.app g { intSig with typeArgs := ta } [some (.integer 1)])
#guard ([.defined "f", .param 0] : List SymbolRef).all fun g => ([] :: typeArgLists).all fun ta =>
  !termAppsFormed? [] (.app g { intSig with typeArgs := ta } [some (.boolean true)])
-- 組込み以外の記号の適用の引数の中の `listAt` は、型引数の列が空でなければ落ちる。
#guard termAppsFormed? [] (.app (.defined "f") { intSig with typeArgs := [.fixed .integer] }
  [some (listAtApp (listAtSig .integer))])
#guard !termAppsFormed? [] (.app (.defined "f") { intSig with typeArgs := [.fixed .integer] }
  [some (listAtApp { listAtSig .integer with typeArgs := [.fixed .integer] })])

end Benitoite.Release.Refinement.Surface.ListAtSignatureExamples
