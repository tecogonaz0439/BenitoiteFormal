import Benitoite.Release.Refinement.Surface.Property1Calls
import Benitoite.Release.Refinement.TelTyping

/-!
# 元の値で依存列を具体化する小さな試行

通常の `desugarExpr`・表層の規則・検査器は変更しない。
既存の `callArgs` に値だけの計画を渡す候補を、核の既存規則に接続する。
-/

namespace Benitoite.Release.Refinement.Surface.ValueCallTrial
noncomputable section

/-- 全引数が値である場合だけを抽出する。本実装では脱糖と検査で共有する候補である。 -/
def values? : Exprs → Option (List Val)
  | .nil => some []
  | .cons e es => do
      let v ← e.valueOf?
      let vs ← values? es
      pure (v :: vs)

/-- 値だけの通常の直接呼出しの候補。現行の脱糖の入口には接続しない。 -/
def desugarCall? (op : OpPrim) (f : Expr) (positions : List Nat) (args : Exprs) : Option Comp := do
  let _ ← directCallee f
  let vs ← values? args
  pure (callArgs 0 f (desugarExpr op .other f) positions (vs.map ArgPlan.direct))

private theorem evals_direct (vs : List Val) : argEvals (vs.map ArgPlan.direct) = [] := by
  induction vs <;> simp_all [argEvals]

private theorem values_direct (vs : List Val) : argValues 0 (vs.map ArgPlan.direct) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change v.rename id :: argValues 0 (vs.map ArgPlan.direct) = v :: vs
    rw [Val.rename_identity, ih]

/-- 値の列は束縛を増やさず、辞書の後に宣言位置順で渡す。 -/
theorem desugarCall_eq {op f positions args vs func dicts}
    (hd : directCallee f = some (.app func dicts)) (hv : values? args = some vs) :
    desugarCall? op f positions args =
      some (.app func (dicts ++ recordFields positions.length positions vs (.const .unit))) := by
  simp only [desugarCall?, hd, hv, pure, callArgs, sequenceArgs,
    evals_direct, List.length_nil, Nat.add_zero, letChain, values_direct,
    CallHead.rename, CallHead.apply]
  change some (Comp.app (func.rename id)
    (Val.renameList id dicts ++ recordFields positions.length positions vs (.const .unit))) = _
  rw [Val.rename_identity, Val.renameList_identity]

/-- 表層の実値の依存列から、同じ型・効果を持つ核の適用と具体化の一致を得る。 -/
theorem desugarCall_typed {D P B Q C Γ Φ R L op f positions args vs func dicts t ds r e}
    (hh : CallHeadTy D B Q C Γ f t ds)
    (hd : directCallee f = some (.app func dicts)) (hv : values? args = some vs)
    (ht : ValsTel D B C Γ 0 Γ Φ
      (DictEv.toValList ds ++ recordFields positions.length positions vs (.const .unit)) t r e)
    (hn : t.Normal) (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) :
    ∃ m, desugarCall? op f positions args = some m ∧
      HasTypeCQ P B StoreTy.empty Q C Γ Φ R m r e L ∧
      Tel.instantiate t (dicts ++ recordFields positions.length positions vs (.const .unit)) = some (r, e) := by
  obtain ⟨hfunc, hdicts⟩ := hh.app_value (Φ := Φ) hd hR
  have hm : ShiftMap 0 0 Γ Γ :=
    ⟨by simp, by intro i a hi _; simpa only [shiftIndex_zero, id_eq, Ty.shiftV_zero] using hi⟩
  have hargs := ht.core (Q := Q) hR hA hm
  rw [← hdicts] at hargs
  exact ⟨_, desugarCall_eq hd hv, .C_DependentApp hfunc hargs, hargs.instantiate hn⟩

/-- 局所値一つの呼出し。後続の結果型・効果は、元の var j を代入したものになる。 -/
theorem local_argument_typed {D P B Q C Γ Φ R L op f func name a av result effect j r e}
    (hh : CallHeadTy D B Q C Γ f (.param name a (.done result effect)) [])
    (hd : directCallee f = some (.app func []))
    (hj : Γ[j]? = some (some av)) (ho : Ordinary av)
    (ha : Ty.Annotation D.core C Γ a) (hle : Ty.LeQ D.core [] .empty Γ Φ av a)
    (hr : r = result.bind (Tel.argumentsEnv (.var j)))
    (he : e = Eff.bind (Tel.argumentsEnv (.var j)) effect)
    (hout : Ty.Annotation D.core C Γ (.dependentFn (.done r e)))
    (hn : (Tel.param name a (.done result effect)).Normal)
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) :
    desugarCall? op f [0] (.cons (.local j) .nil) = some (.app func [.var j]) ∧
      HasTypeCQ P B StoreTy.empty Q C Γ Φ R (.app func [.var j]) r e L ∧
      Tel.instantiate (.param name a (.done result effect)) [.var j] = some (r, e) := by
  have htail : ValsTel D B C Γ 0 Γ Φ []
      (Tel.bind (Tel.argumentsEnv (.var j)) (.done result effect)) r e := by
    subst r; subst e
    exact .done hout
  have hargs : ValsTel D B C Γ 0 Γ Φ [.var j] (.param name a (.done result effect)) r e :=
    .param ha (.var hj ho) hle htail
  have hordered : recordFields 1 [0] [Val.var j] (.const .unit) = [.var j] := rfl
  obtain ⟨m, hm, htyped, hinst⟩ := desugarCall_typed (R := R) (L := L) (op := op) (Φ := Φ) (positions := [0]) hh hd
    (show values? (.cons (.local j) .nil) = some [.var j] from rfl)
    (by simpa only [DictEv.toValList, List.nil_append, List.length_singleton, hordered] using hargs)
    hn hR hA
  have hm' : m = .app func [.var j] := by
    have heq := desugarCall_eq (op := op) (positions := [0]) hd
      (show values? (.cons (.local j) .nil) = some [.var j] from rfl)
    rw [hm] at heq
    exact Option.some.inj heq
  subst m
  exact ⟨hm, htyped, by simpa only [List.nil_append, List.length_singleton, hordered] using hinst⟩

#print axioms desugarCall_typed
#print axioms local_argument_typed

end
end Benitoite.Release.Refinement.Surface.ValueCallTrial
