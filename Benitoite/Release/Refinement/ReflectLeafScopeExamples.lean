import Benitoite.Release.Refinement.ReflectLeafScope

/-! # 葉の健全性が読む行の条件の例

`LogicDef.rowTVarsBelow?` と `LogicDef.LeafRowOk` が断る行と、`LogicDef.rowTVarsBelow?` が調べない位置の例である。 -/
namespace Benitoite.Release.Refinement
namespace ReflectLeafScopeExamples

def row (sig : SymbolSig) (tparams : Nat) (params : List Ty) (ret : Ty) (refs : List Pred) (resRef : Pred) :
    LogicDef :=
  { sig := sig, tparams := tparams, params := params, ret := ret, argumentRefinements := refs, evalGuard := .truth,
    resultRefinement := resRef, clauses := [], component := 0, measure := .metric (.integer 0), obligations := [] }

-- 結果の型の型変数の番号が型パラメータの数以上の行は断る（署名の具体化が番号をずらすため）。
def hi : Pred := .compare .string .eq (.var 0) (.string "hi")
def retHigh : LogicDef := row ⟨[], .tvar 1, none, [.tvar 0]⟩ 1 [] (.refined (.tvar 1) hi) [] hi
def retLow : LogicDef := row ⟨[], .tvar 0, none, [.tvar 0]⟩ 1 [] (.refined (.tvar 0) hi) [] hi
#guard !retHigh.rowTVarsBelow?
#guard retLow.rowTVarsBelow?

-- 結果の篩の記号の適用の署名の data の型引数（`resultData`）の型変数の番号は調べない。実入口の受理はこの番号を
-- 調べず、葉の健全性は結果の篩の署名の引数・結果・型引数の位置だけを読む（それらが型変数でないことは
-- `LogicDef.declSigsClosed?` が与える）。
def boxRes : Pred :=
  .eq (.app (.defined "g") ⟨[], .fixed .integer, some ("Box", .cons (.tvar 99) .nil), []⟩ []) (.integer 0)
def resData : LogicDef := row ⟨[], .fixed .integer, none, []⟩ 0 [] (.refined (.base .integer) boxRes) [] boxRes
#guard resData.rowTVarsBelow?

-- 仮引数の型の型変数の適用は、消した型が観測の無い型に潰すので番号の条件では断れない。読む位置の条件で断る。
def nonNeg : Pred := .le (.integer 0) (.var 0)
def tappRow : LogicDef :=
  row ⟨[.unobserved], .fixed .integer, none, [.tvar 0]⟩ 1 [.tapp 0 [.base .integer]] (.refined (.base .integer) nonNeg)
    [.truth] nonNeg
#guard tappRow.rowTVarsBelow?

theorem tappRow_not_leafRowOk : ¬ tappRow.LeafRowOk := by
  intro h
  have hp := h.2.2.2.1 (.tapp 0 [.base .integer]) (by simp [tappRow, row])
  simp [Ty.ReadPredsAt] at hp

end ReflectLeafScopeExamples
end Benitoite.Release.Refinement
