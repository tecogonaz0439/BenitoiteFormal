import Benitoite.Release.Refinement.Surface.AtScopeNumbering

/-! # At の走査の使用地点・境界・予算の例

規則の葉の例とは別に、表層の本体から得る記録を観測する。実入口の受理は別に検査する。
-/
namespace Benitoite.Release.Refinement.Surface.AtScopeLowerExamples
open AtScopeLower AtScopeState
open Benitoite.Scope.Inference (Key)

private def key : Key := ⟨"d3",0⟩
private def scope : Interval.BindingScope := ⟨[0],1⟩
private def limits : ScopeState.Limits := ⟨⟨1000,100⟩,⟨10000,1000⟩⟩
private def root : RangeIx := .fixed (.based .root (.exact ["data","a"]))
private def tree : RangeIx := .fixed (.based .root (.tree ["data"]))
private def checkCall (ix : RangeIx) : Expr :=
  .call (.primName "Scope.checkPathInAt" [] [] [ix]) [none,none,none] [0,1,2]
    (.cons (.local 0) (.cons (.literal (.string "{root}/data/a")) (.cons (.literal (.string "data/a")) .nil)))
private def project (i : Nat) : Expr :=
  .call (.primName "Scope.pathInValue" [] [] [root]) [none] [0] (.cons (.local i) .nil)
private def widen (dst : RangeIx) (i : Nat) : Expr :=
  .call (.primName "Scope.widenPathIn" [] [] [root,dst]) [none] [0] (.cons (.local i) .nil)
private def okBody (ix : RangeIx) (body : Block) : Block :=
  .bind .bind (.base .unit) (checkCall ix) (.last (.matchE (.base .unit) (.local 0)
    (.cons [⟨.con none "Result.Ok" [.var],[0]⟩] none body .nil)))

/-- primName が既に名前解決済みである小例の、同じ出現の解決表。 -/
private def resolver (body : Block) : Resolve := fun k => do
  let (_,e) ← (ScopeAccept.occurrences key body).find? (fun p => p.1 == k)
  match e with
  | .call (.primName name _ _ _) _ _ _ => some ⟨.standard,name⟩
  | _ => none

private def records (body : Block) (L := limits) : Records :=
  (analyzeBody "Result.Ok" (resolver body) L key scope body).2

/-- 射影・拡大の各使用地点で知られている添字。未知も列から消さずに観測する。 -/
private def observed (body : Block) (L := limits) : List (String × Option RangeIx) :=
  (records body L).filterMap fun rec => do
    let c ← call? (resolver body) rec.site
    if c.name = "Scope.pathInValue" ∨ c.name = "Scope.widenPathIn" then do
      let [.loc i] := c.args | none
      some (c.name,(rec.state.checked? i).map (·.index))
    else none

/- bind の明示拡大は新しい番号を持ち、保持対象の由来を保存する。別名は保存しない。 -/
#guard observed (okBody root (.bind .bind (.base .unit) (widen tree 0) (.last (project 0)))) ==
  [("Scope.widenPathIn",some root),("Scope.pathInValue",some tree)]
#guard observed (okBody root (.bind .bind (.base .unit) (.local 0) (.last (project 0)))) ==
  [("Scope.pathInValue",none)]

/- パイプは左辺の局所を位置0に補い、右辺の元の番号で射影・拡大を記録する。 -/
#guard observed (okBody root (.last (.conCall "Pair" [] (.cons
    (.pipe (.local 0) (.call (.primName "Scope.pathInValue" [] [] [root]) [] [] .nil))
    (.cons (.pipe (.local 0) (.call (.primName "Scope.widenPathIn" [] [] [root,.top]) [] [] .nil)) .nil))))) ==
  [("Scope.pathInValue",some root),("Scope.widenPathIn",some root)]

/- try の入力と die の説明は読むが、try の結果を新しい成功値にしない。 -/
#guard observed (okBody root (.last (.tryResult [] "Result.Ok" "Result.Error"
    (.conCall "Result.Ok" [] (.cons (project 0) .nil))))) == [("Scope.pathInValue",some root)]
#guard observed (okBody root (.last (.tryOptionDie (.base .unit) "Option.Some" "Option.None" "Process.exit"
    (.conCall "Option.Some" [] (.cons (project 0) .nil)) (some (project 0))))) ==
  [("Scope.pathInValue",some root),("Scope.pathInValue",some root)]
#guard observed (okBody root (.bind .bind (.base .unit)
    (.tryResult [] "Result.Ok" "Result.Error" (.local 0)) (.last (project 0)))) ==
  [("Scope.pathInValue",none)]

/- 式内ラムダは自分の At を追うが、外側の成功の事実を捕捉しない。 -/
#guard observed (.last (.list (.base .unit) (.cons
    (.lam [] [] (.base .unit) .empty (okBody root (.last (project 0)))) .nil))) ==
  [("Scope.pathInValue",some root)]
#guard observed (okBody root (.last (.lam [] [] (.base .unit) .empty (.last (project 0))))) ==
  [("Scope.pathInValue",none)]

/- 一般の式内本体では At の bind を追加しない。 -/
#guard observed (.last (.conCall "Box" [] (.cons (.block (okBody root (.last (project 0)))) .nil))) ==
  [("Scope.pathInValue",none)]

/- 節の新しい At は剛な範囲変数のままであり、節引数の型や外側の事実からは作らない。 -/
#guard observed (.last (.handleE (.last .unit)
    (.cons (.user "Op") 1 0 (okBody (.rvar 0) (.last (project 0))) .nil 0 1))) ==
  [("Scope.pathInValue",some (.rvar 0))]
#guard observed (okBody root (.last (.handleE (.last .unit)
    (.cons (.user "Op") 1 0 (.last (project 0)) .nil 0 1)))) == [("Scope.pathInValue",none)]

/- 未保存の直接 match と再包装には、成功の事実を作らない。 -/
#guard observed (.last (.matchE (.base .unit) (checkCall root)
    (.cons [⟨.con none "Result.Ok" [.var],[0]⟩] none (.last (project 0)) .nil))) ==
  [("Scope.pathInValue",none)]

/- 身元が異なる、引数が不足する、契約位置が重複する呼出しを At の規則にしない。 -/
#guard let k : Key := ⟨"d3",0⟩
  let std : Resolve := fun _ => some ⟨.standard,"Scope.checkPathInAt"⟩
  let usr : Resolve := fun _ => some ⟨.user "User","Scope.checkPathInAt"⟩
  bindAction usr k (checkCall root) == .unknown &&
  bindAction std k (.call (.primName "Scope.checkPathInAt" [] [] []) [] [] .nil) == .unknown &&
  bindAction std k (.call (.primName "Scope.checkPathInAt" [] [] [root]) [none,none,none] [0,0,2]
    (.cons .unit (.cons .unit (.cons .unit .nil)))) == .unknown

/- 同じ本体で超過した後、新しい At の bind で復活せず、全体超過は内側のラムダにも及ぶ。 -/
#guard let b := okBody root (.bind .bind (.base .unit) (checkCall root) (.last (project 0)))
  let L : ScopeState.Limits := ⟨⟨3,100⟩,⟨1000,1000⟩⟩
  observed b L == [("Scope.pathInValue",none)] &&
    (records b L).all (fun rec => !rec.exceeded.isSome || rec.state.facts.all Option.isNone)
#guard let b := okBody root (.last (.lam [] [] (.base .unit) .empty (okBody root (.last (project 0)))))
  let L : ScopeState.Limits := ⟨⟨1000,100⟩,⟨3,1000⟩⟩
  observed b L == [("Scope.pathInValue",none)] &&
    (records b L).all (fun rec => !rec.exceeded.isSome || rec.state.facts.all Option.isNone)

/- 使用地点の記録には追加費用を課さない。At=3、Ok=2、拡大=4 の九操作である。 -/
#guard let b := okBody root (.bind .bind (.base .unit) (widen tree 0) (.last (project 0)))
  (analyzeBody "Result.Ok" (resolver b) limits key scope b).1.budget.wholeOperations == 9

/- 式内の Ok 腕とラムダ内の拡大が由来を持たなくても、後続の At の予算を減らさない。
   五操作の上限を At=3 と成功の Ok=2 だけで使い切る小さな入力で確かめる。 -/
#guard let after := okBody root (.last (project 0))
  let noResult := .discard (.conCall "Box" [] (.cons
    (.matchE (.base .unit) (.local 0)
      (.cons [⟨.con none "Result.Ok" [.var],[0]⟩] none (.last .unit) .nil)) .nil)) after
  let noChecked := .last (.list (.base .unit) (.cons
    (.lam [] [.base .unit] (.base .unit) .empty
      (.bind .bind (.base .unit) (widen tree 0) after)) .nil))
  let L : ScopeState.Limits := ⟨⟨5,100⟩,⟨5,100⟩⟩
  observed noResult L == [("Scope.pathInValue",some root)] &&
    observed noChecked L == [("Scope.widenPathIn",none),("Scope.pathInValue",some root)]

/- 異なる節で同じ範囲番号0を使っても、一つ前の節の成功の事実を引き継がない。 -/
#guard observed (.last (.handleE (.last .unit)
    (.cons (.user "First") 1 0 (okBody (.rvar 0) (.last (project 0)))
      (.cons (.user "Second") 1 0 (.last (project 0)) .nil 0 1) 0 1))) ==
  [("Scope.pathInValue",some (.rvar 0)),("Scope.pathInValue",none)]

/- 本体だけの超過は、新しい本体では回復する。外側に戻ると停止を維持する。 -/
#guard let b := okBody root (.last (.lam [] [] (.base .unit) .empty
    (.bind .bind (.base .unit) (checkCall root) (.last (.literal (.string "recovered"))))))
  let L : ScopeState.Limits := ⟨⟨3,100⟩,⟨1000,1000⟩⟩
  (records b L).any (fun rec => match rec.site.expression with
    | .literal (.string "recovered") => rec.exceeded.isNone && rec.state.facts.any Option.isSome
    | _ => false) &&
  (analyzeBody "Result.Ok" (resolver b) L key scope b).1.exceeded.isSome

end Benitoite.Release.Refinement.Surface.AtScopeLowerExamples
