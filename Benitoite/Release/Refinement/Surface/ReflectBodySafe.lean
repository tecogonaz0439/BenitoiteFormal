import Benitoite.Release.Refinement.Surface.ReflectTypedAll

/-! # 一つの `@reflect` の関数の本体の写しの安全と結果の sort

閉じた view で検査し、型付けと同じ準備が恒等な入力で、一つの `@reflect` の関数の本体の写し（`Program.reflectBodyOut?`）の
場合の値が安全で、結果の型の位置にあることを示す。

- 初期の環境（`Program.reflectTermEnv`）の局所の列は引数の局所の列（`ReflectTermEnv.paramLocals`）で、引数の表について
  安全であり、型付けの依存列の末尾の文脈と sort の位置が対応する（`ReflectLocalsAgree.params`）。依存列の末尾の結果の型は
  宣言の結果の型である。
- 本体の再検査と検査の支持は `Program.reflectGuideFor?_support_of_identity` から、本体の言明は組み上げのブロックの言明
  （`Block.reflectTyped`）から得る。符号の反転と二項演算の言明は、組み上げと同じく仮定に置く。 -/

namespace Benitoite.Release.Refinement.Surface
open Check

/-- 依存列の末尾の結果の型は、署名の結果の型である。 -/
theorem telBodyEnd_signatureTel_ret : (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) → (Γ : Ctx) →
    (Φ : List Pred) → (telBodyEnd Γ Φ (signatureTel ns ps r e)).2.2.1 = r
  | [], _, _, _, _, _ => by simp [signatureTel, telBodyEnd]
  | _ :: _, [], _, _, _, _ => by simp [signatureTel, telBodyEnd]
  | _ :: ns, a :: ps, r, e, Γ, Φ => by
    simp only [signatureTel, telBodyEnd]
    exact telBodyEnd_signatureTel_ret ns ps r e (Γ.extend a) (Φ.map Pred.lift)

/-- 初期の環境は、引数の表について安全である。 -/
theorem Program.reflectTermEnv_safe (p : Program) (d : Def) :
    (p.reflectTermEnv d).Safe (ReflectTermEnv.paramTable d.params) := by
  intro x hx
  exact ReflectTermEnv.paramLocals_safe d.params hx

/-- 辞書の引数の無い定義の依存列は、引数の名前と型の署名の依存列である。 -/
theorem Def.tel_of_noDicts {d : Def} (h : d.dictParams = []) :
    d.toFunDecl.tel = signatureTel d.names d.params d.ret d.eff := by
  simp [FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, h, internalNames]

/-- 一つの `@reflect` の関数の本体の写しの安全と結果の sort: 準備が恒等で、プログラムの検査が通り、閉じた経路で検査する
定義 `d`（辞書の引数が無く、名前と引数の数が等しく、範囲の引数と節を持たない）の本体が写しの断片にあり、本体の再検査の
入力と写しの環境が対応すれば、`reflectGuideFor?` の案内で、本体の写しの場合は引数の表について安全で、結果の型の位置に
ある。 -/
theorem Program.reflectBodyOut?_typed_of_identity {q : Check.Input} {p : Program} {f : FunName} {i : Nat} {d : Def}
    {formation : CheckFormation.Input} {U : ReflectUniverse} {Renv : ReflectEnv}
    (hneg : ∀ (t : Ty) (x : Expr),
      x.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      (Expr.neg t x).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv)
    (hbin : ∀ (op : BinOp) (t : Ty) (l r : Expr),
      l.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      r.ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv →
      (Expr.binary op t l r).ReflectTyped (ReflectTermEnv.paramTable d.params) (p.reflectBodyEnv formation U f) Renv)
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hi : q.defs.idxOf? f = some i) (hd : p.defs f = some d)
    (hk : d.rangeParams = []) (hb : RangeClauseSource.block d.body = false)
    (hs : CheckDeclarations.DefSupport q d) (hq : q.formation.Sound q.D.core)
    (hdict : d.dictParams = []) (hlen : d.names.length = d.params.length)
    (hagree : ReflectInputsAgree
      (CheckDeclarations.definitionInput
        { q with D := q.D.withView (p.functionViews f), proofSteps := q.functionSteps f } d)
      (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) Renv)
    (hok : d.body.reflectOk Renv true = true) :
    ∃ g, p.reflectGuideFor? q f = some g ∧ ∀ out, p.reflectBodyOut? formation U f d g = some out →
      ∃ o, d.body.reflectCases? (p.reflectBodyEnv formation U f) (p.reflectTermEnv d) [] g = some o ∧
        ReflectTypedResult (ReflectTermEnv.paramTable d.params) d.ret o ∧ o.observed? = some out := by
  obtain ⟨g, hg, hr, hsup, hbs⟩ := Program.reflectGuideFor?_support_of_identity hid hc hi hd hk hb hs hq
  refine ⟨g, hg, fun out hout => ?_⟩
  unfold Program.reflectBodyOut? at hout
  split at hout
  · cases hout
  · obtain ⟨o, ho, hobs⟩ := Option.bind_eq_some_iff.mp hout
    refine ⟨o, ho, ?_, hobs⟩
    have htel := Def.tel_of_noDicts hdict
    have hV : ReflectVisibleLocalsAgree (telBodyEnd [] [] d.toFunDecl.tel).1 (p.reflectTermEnv d).locals := by
      exact (ReflectLocalsAgree.params p d hdict hlen).visible
    have hret : (telBodyEnd [] [] d.toFunDecl.tel).2.2.1 = d.ret := by
      rw [htel]
      exact telBodyEnd_signatureTel_ret _ _ _ _ _ _
    have h1 := Block.reflectTyped hneg hbin d.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ o hagree hV
      (Program.reflectTermEnv_safe p d) (by simpa using hok) hsup hbs (fun x hx => by cases hx) hr ho
    rw [hret] at h1
    exact h1

end Benitoite.Release.Refinement.Surface
