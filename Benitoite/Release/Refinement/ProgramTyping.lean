import Benitoite.Release.Refinement.Typing
import Benitoite.Release.Refinement.RangeTyping
import Benitoite.Release.Refinement.VarianceValidation

/-! # 定義・実装・プログラムの型付け（設計書 01-12「Typing rules」） -/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 依存列と非依存の呼出し側で、同じ行変数の条件を読む。 -/
theorem QTel_signatureTel (ns : List String) (ps : List Ty) (r : Ty) (e : Eff)
    (hn : NamesWF ns ps) :
    QTel (signatureTel ns ps r e) = Qsig ps r e := by
  induction ns generalizing ps with
  | nil =>
    have hp : ps = [] := List.eq_nil_of_length_eq_zero hn.1.symm
    subst ps
    funext i
    apply propext
    simp [signatureTel, QTel, Qsig, QTys, Qempty]
  | cons n ns ih =>
    cases ps with
    | nil => simp [NamesWF] at hn
    | cons a ps =>
      have hns : NamesWF ns ps := ⟨by simpa using hn.1, hn.2.tail⟩
      funext i
      apply propext
      simp only [signatureTel, QTel, ih ps hns, Qsig, QTys]
      exact or_assoc.symm

theorem Def.QTel_eq_Qsig (d : Def) (hn : NamesWF d.names d.params) :
    QTel d.tel = Qsig d.params d.ret d.eff :=
  QTel_signatureTel d.names d.params d.ret d.eff hn

theorem MethSig.QTel_eq_Qsig (ms : MethSig) (hn : NamesWF ms.names ms.params) :
    QTel ms.tel = Qsig ms.params ms.ret ms.eff :=
  QTel_signatureTel ms.names ms.params ms.ret ms.eff hn

/-- 各引数を順に束縛し、done の結果型を return 契約にする。 -/
def Def.WellTyped (P : Program) (B : Builtins) (d : Def) : Prop :=
  NamesWF d.names d.params ∧
  Ty.HasKind P (TypeCtx.kinds d.tparams) (.dependentFn d.tel) .value ∧
  Ty.AnnotationR P d.rkinds d.tparams [] (.dependentFn d.tel) ∧
  TelBodyTyR P B StoreTy.empty (QTel d.tel)
    d.rkinds d.tparams [] [] d.tel d.body

/-- 型クラスの引数の型代入の後、実装の辞書の個数だけ値参照を移す。実装の範囲パラメータは、種類の合う閉じた範囲の列の
全ての具体化 rsI で検査する（範囲パラメータを持つ関数の本体の `TelBodyTyR` と同じ扱い）。メソッドの本体は、実装の範囲変数
`m..m+k-1` を rsI で具体化した後に、メソッド自身の範囲パラメータについて `TelBodyTyR` で検査する。範囲パラメータを
持たない実装では rsI は空の列だけであり、従来の条件と同じである。 -/
def ImplDecl.WellTyped (P : Program) (B : Builtins) (id : ImplDecl) : Prop :=
  ∃ cd, P.classes id.cls = some cd ∧
    (∀ m, (id.methods m).isSome = (cd.methods m).isSome) ∧
    (∀ s, (id.supers s).isSome = decide (s ∈ cd.supers)) ∧
    (∀ rsI, RangesFit rsI id.rparams →
      Ty.HasKind P (TypeCtx.kinds (TypeCtx.values id.tparams)) (id.targetAt rsI) cd.argumentKind) ∧
    TypeAnnotations P (TypeCtx.values id.tparams) [] id.dictTys ∧
    (∀ m ms, cd.methods m = some ms → ∃ body, id.methods m = some body ∧
      NamesWF ms.names ms.params ∧
      ∀ rsI, RangesFit rsI id.rparams →
      let θ := typeEnvAt ms.tparams.length [id.targetAt rsI] []
      let t := Tel.bind θ ms.tel
      let C := ms.tparams ++ TypeCtx.values id.tparams
      let Γ := bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))
      let t' := Tel.shiftV id.dictTys.length 0 t
      TelBodyTyR P B StoreTy.empty (QTel ms.tel) ms.rkinds C Γ [] t' (body.substR ms.rkinds.length rsI)) ∧
    (∀ s ∈ cd.supers, ∃ u, id.supers s = some u ∧ ∀ rsI, RangesFit rsI id.rparams →
      HasTypeV P B StoreTy.empty (TypeCtx.values id.tparams) (bindParams [] id.dictTys) []
        (u.instR rsI) (.dict s (id.targetAt rsI)))

/-- 実装の本体を、メソッドの範囲パラメータの全ての具体化の判断（`TelBodyTyR`）として取り出す。 -/
theorem ImplDecl.WellTyped.method_body_ranges {P : Program} {B : Builtins} {id : ImplDecl}
    (h : id.WellTyped P B) {cd : ClassDecl} {m : MethName} {ms : MethSig}
    (hc : P.classes id.cls = some cd) (hm : cd.methods m = some ms)
    {rsI : List RangeExpr} (hI : RangesFit rsI id.rparams) :
    ∃ body, id.methods m = some body ∧ NamesWF ms.names ms.params ∧
      TelBodyTyR P B StoreTy.empty (Qsig ms.params ms.ret ms.eff) ms.rkinds
        (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))) []
        (Tel.shiftV id.dictTys.length 0
          (Tel.bind (typeEnvAt ms.tparams.length [id.targetAt rsI] []) ms.tel))
        (body.substR ms.rkinds.length rsI) := by
  obtain ⟨cd', hc', _, _, _, _, hb, _⟩ := h
  have he : cd' = cd := Option.some.inj (hc'.symm.trans hc)
  subst cd'
  obtain ⟨body, hbody, hn, ht⟩ := hb m ms hm
  exact ⟨body, hbody, hn, by simpa only [ms.QTel_eq_Qsig hn] using ht rsI hI⟩

/-- 適格な範囲列で具体化した実装メソッドの本体を取り出す。 -/
theorem ImplDecl.WellTyped.method_body_instR {P : Program} {B : Builtins} {id : ImplDecl}
    (h : id.WellTyped P B) {cd : ClassDecl} {m : MethName} {ms : MethSig}
    (hc : P.classes id.cls = some cd) (hm : cd.methods m = some ms)
    {rsI : List RangeExpr} (hI : RangesFit rsI id.rparams)
    {rs : List RangeExpr} (hr : RangesFit rs ms.rkinds) :
    ∃ body, id.methods m = some body ∧ NamesWF ms.names ms.params ∧
      TelBodyTy P B StoreTy.empty (Qsig ms.params ms.ret ms.eff)
        (ms.tparams ++ TypeCtx.values id.tparams)
        (rangeCtx rs (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0)))) []
        (rangeTel rs (Tel.shiftV id.dictTys.length 0
          (Tel.bind (typeEnvAt ms.tparams.length [id.targetAt rsI] []) ms.tel)))
        ((body.substR ms.rkinds.length rsI).instR rs) := by
  obtain ⟨body, hb, hn, ht⟩ := h.method_body_ranges hc hm hI
  exact ⟨body, hb, hn, ht.instR hr⟩

/-- 呼出し規則 C-Meth が読む代入前の Qsig で、範囲パラメータを持たないメソッドの実装の本体を取り出す。 -/
theorem ImplDecl.WellTyped.method_body {P : Program} {B : Builtins} {id : ImplDecl}
    (h : id.WellTyped P B) {cd : ClassDecl} {m : MethName} {ms : MethSig}
    (hc : P.classes id.cls = some cd) (hm : cd.methods m = some ms) (hk : ms.rkinds = [])
    (hik : id.rparams = []) :
    ∃ body, id.methods m = some body ∧ NamesWF ms.names ms.params ∧
      TelBodyTy P B StoreTy.empty (Qsig ms.params ms.ret ms.eff)
        (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))) []
        (Tel.shiftV id.dictTys.length 0
          (Tel.bind (typeEnvAt ms.tparams.length [id.target] []) ms.tel)) body := by
  obtain ⟨body, hb, hn, ht⟩ := h.method_body_instR hc hm (RangesFit.nil_iff.mpr hik)
    (RangesFit.nil_iff.mpr hk)
  exact ⟨body, hb, hn, by simpa only [rangeCtx, rangeTel, Comp.instR_nil, Comp.substR,
    ImplDecl.targetAt_nil] using ht⟩

/-- 変性と外部宣言の構造検証を、全 lookup の本体の型付けと同じ P に対して要求する。 -/
structure Program.WellTyped (P : Program) (B : Builtins) : Prop where
  variance : P.VarianceValid
  external : P.ExternalWF
  defs : ∀ f d, P.defs f = some d → Def.WellTyped P B d
  impls : ∀ i id, P.impls i = some id → ImplDecl.WellTyped P B id

end
end Benitoite.Release.Refinement
