import Benitoite.Exchange.CheckInput
import Benitoite.Release.Refinement.Surface.Aliases

/-! # 呼び出しの結果の各層を閉じる規則の表

この表は有限構文の写しを照合する。sortを持たない型のスロットを参照する述語も
構文として置くが、その型の形成や実入口での受理は主張しない。
-/
namespace Benitoite.Exchange.CallResultClosingExamples
open Benitoite.Release.Refinement
open Benitoite.Release.Refinement.Surface
open CheckOuterValues
set_option maxHeartbeats 4000000

private abbrev RTy := Benitoite.Release.Refinement.Ty

private def int : RTy := .base .integer
private def independent : Pred := .le (.integer 0) (.var 0)
private def scalar : Pred := .eq (.var 0) (.var 1)
private def measured : Pred := .eq (.var 0) (.measure .listLength (.var 1))
private def tagged : Pred := .constructorIs (.var 1) "C"
private def layered (p : Pred) : RTy := .refined (.refined int independent) p

private def declarations (cs : List String) : Declarations :=
  {funs := fun _ => none, cons := fun _ => none, dataConstructors := fun _ => cs}

-- CheckOuterValues.slots / Slot.retainable / ValueSlot.retainableAt:
-- 二層のうち自己だけの一層は残し、依存する一層だけを移すか落とす。
private def row (a : RTy) (cs : List String) (u : Option Term) (p : Pred) (expected : RTy) : Bool :=
  match outerValues? (declarations cs) 1 [a] [u] (layered p) with
  | none => false
  | some (actual,_) => CheckCompare.rawTyEq [] actual expected

-- Integer。入力二層、残す1・置き換える1・落とす0（値）、1・0・1（非値）。
#guard row int [] (some (.var 0)) scalar (layered scalar)
#guard row int [] (some (.integer 7)) scalar (layered (.eq (.var 0) (.integer 7)))
#guard row int [] none scalar (.refined int independent)
-- List。値の定数の代表は空のlistValue。構文を大きくしない。
#guard row (.list int) [] (some (.var 0)) measured (layered measured)
#guard row (.list int) [] (some (.listValue [])) measured
  (layered (.eq (.var 0) (.measure .listLength (.listValue []))))
#guard row (.list int) [] none measured (.refined int independent)
-- 構成子を持つdata。観測は同じ構成子の判定だけを移す。
#guard row (.data "D" []) ["C"] (some (.var 0)) tagged (layered tagged)
#guard row (.data "D" []) ["C"] (some (.dataValue "C" [])) tagged
  (layered (.constructorIs (.dataValue "C" []) "C"))
#guard row (.data "D" []) ["C"] none tagged (.refined int independent)
-- bindingRelationEnabled: 構成子列が空のdataは元の項があっても依存層を落とす。
#guard row (.data "D" []) [] (some (.var 0)) tagged (.refined int independent)
#guard row (.data "D" []) [] (some (.dataValue "C" [])) tagged (.refined int independent)
#guard row (.data "D" []) [] none tagged (.refined int independent)
-- targetは関係の生成対象外。以下の二組は構文判定だけを照合する。
#guard row (.scoped "Scope.PathIn" .path (.fixed .top)) [] (some (.var 0)) scalar (.refined int independent)
#guard row (.scoped "Scope.PathIn" .path (.fixed .top)) [] (some (.integer 7)) scalar (.refined int independent)
#guard row (.scoped "Scope.PathIn" .path (.fixed .top)) [] none scalar (.refined int independent)
-- 関数はsortを持たず、bindValueの項はnoneになる。
#guard row (.fn ["x"] [int] int Eff.empty) [] (some (.var 0)) scalar (.refined int independent)
#guard row (.fn ["x"] [int] int Eff.empty) [] (some (.integer 7)) scalar (.refined int independent)
#guard row (.fn ["x"] [int] int Eff.empty) [] none scalar (.refined int independent)

-- slots / replaceLayer: 名前付きの契約順[a,b]とソース順[b,a]を区別する。
-- ソースの一番目が元の局所0、二番目が7なら、r=a+bはr=7+元の局所0になる。
#guard match outerValues? (declarations []) 2 [int,int]
    [some (.var 0),some (.integer 7)]
    (.refined int (.eq (.var 0) (.add (.var 1) (.var 2)))) with
  | none => false
  | some (a,_) => CheckCompare.rawTyEq [] a
      (.refined int (.eq (.var 0) (.add (.integer 7) (.var 1))))

-- Expr.valueOf? / callValues?: Listのリテラルは値抽出の対象外である。
-- 上のlistValueの定数行はouterValues?の構文上の入力であり、実際のExpr.listとは区別する。
#guard (Benitoite.Release.Refinement.Surface.Expr.valueOf? (.list int .nil)).isNone
#guard (callValues? (.funName "id" [] []) (.cons (.local 0) .nil)).isSome
-- bindingAt?: 関数の局所はvalueOf?に成功しても、sortが無いため項を保持しない。
#guard (CheckValueBinding.bindingAt? (declarations []) [] [] [] (.local 0)
  (.fn ["x"] [int] int Eff.empty) Eff.empty .unknown).isNone

-- eligible / valueSlotsFree: 基の型の内部が引数スロットを参照すれば頂上だけの閉じ方は使わず、
-- closeOuter が全ての位置の極性で閉じる。正の位置の内側の層も元の局所0へ置き換える。
private def ineligible : RTy := .refined (.list (.refined int scalar)) scalar
#guard !eligible 1 [int] [some (.var 0)] ineligible
#guard match outerValues? (declarations []) 1 [int] [some (.var 0)] ineligible with
  | none => false
  | some (a,_) => CheckCompare.rawTyEq [] a (.refined (.list (.refined int scalar)) scalar)
-- 負の位置（関数の引数）でスロットを読む型は閉じない。
#guard (outerValues? (declarations []) 1 [int] [some (.var 0)]
  (.fn ["y"] [.refined int scalar] int Eff.empty)).isNone
-- dropBoundは頂上だけを辿る。極性で閉じられない型の旧来の候補（outerTypeAt の残りの分岐）。
#guard CheckCompare.rawTyEq [] (outerType 1 ineligible) (.list (.refined int scalar))

-- retainableAt: 同じsortでも欄の射影の下の参照は整数の置換位置に含まれない。
#guard !ValueSlot.retainableAt .integer [] 1
  (.eq (.field ⟨"D","C",0,.integer⟩ (.var 1)) (.integer 0))
-- 引数を参照しない層は、sortも項もなくても残る。
#guard retainableLayer [{index := 1, sort := none, constructors := [], value := none}] independent

-- CheckInfer.joinType / inferExprFuel: ifは包含が両方向とも失敗すると関連候補でcoreへ合流する。
private def emptyBuiltins : Builtins := {
  sig := fun _ => none, delta := fun _ _ _ _ _ => none,
  ioResponse := fun _ _ _ _ _ _ => False, releaseResponse := fun _ _ => False,
  isResource := fun _ => false, effects := fun _ => none, sat := fun _ _ _ => False,
  refGet := "get", refSet := "set" }
private def input : Check.Input := {
  D := declarations [], builtinSource := .custom emptyBuiltins,
  opPrim := fun _ _ => none, formation := {atoms := [], ctors := fun _ => []}, proofSteps := 1000 }
private def inferred (Γ : Ctx) (e : Benitoite.Release.Refinement.Surface.Expr) (expected : RTy) : Bool :=
  match Check.checkExpr input [] Γ [] none .other [] e with
  | .error _ => false
  | .ok (a,_) => CheckCompare.rawTyEq [] a expected

private def nonnegative : RTy := .refined int independent
private def negative : RTy := .refined int (.lt (.var 0) (.integer 0))
#guard inferred [some nonnegative, some negative]
  (.ite (.literal (.boolean true)) (.last (.local 0)) (.last (.local 1))) int
#guard inferred [some nonnegative]
  (.ite (.literal (.boolean true)) (.last (.local 0)) (.last (.local 0))) nonnegative

-- CheckInfer.inferExprFuel.matchE: result型は入力に明示し、腕はその型に検査する。
#guard inferred []
  (.matchE int (.literal (.boolean true))
    (.cons [⟨.wild,[]⟩] none (.last (.literal (.integer ⟨1,by decide⟩))) .nil)) int
-- E_ListRefined: 優先の推論型はList。長さの篩は期待型を与えた時だけ導入する。
#guard inferred [] (.list int (.cons (.literal (.integer ⟨1,by decide⟩)) .nil)) (.list int)

-- sizedPathAlias は値引数を一つ持つ。使用位置の二つ目の局所を読める型引数は、
-- その別名の型引数の形成を満たさない。自己だけを読む篩は値のスコープを満たす。
private def aliasUseSiteArgument : RTy := .refined int (.le (.var 0) (.var 2))

private theorem aliasUseSiteScope :
    aliasUseSiteArgument.WF 1 0 2 ∧ ¬ aliasUseSiteArgument.WF 1 0 sizedPathAlias.context.length := by
  simp [aliasUseSiteArgument, int, sizedPathAlias, AliasDecl.context, bindParams,
    Ty.WF, Ty.NotContCore, Ty.core, Pred.WF, Pred.VarsIn, Term.VarsIn]

private theorem aliasArgumentCannotCapture (P : Benitoite.Release.Refinement.Program) :
    ¬ AliasTypeArgs P [] sizedPathAlias [aliasUseSiteArgument] := by
  intro h
  exact aliasUseSiteScope.2 (h.wf _ (by simp))

private theorem aliasSelfRefinementScope :
    Ty.WF 1 0 sizedPathAlias.context.length (.refined int independent) := by
  simp [independent, int, sizedPathAlias, AliasDecl.context, bindParams,
    Ty.WF, Ty.NotContCore, Ty.core, Pred.WF, Pred.VarsIn, Term.VarsIn]

end Benitoite.Exchange.CallResultClosingExamples
