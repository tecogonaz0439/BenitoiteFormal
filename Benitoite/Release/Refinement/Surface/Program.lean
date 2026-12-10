import Benitoite.Release.Refinement.Surface.Property1
import Benitoite.Release.Refinement.Surface.OpenSurfaceProperty1
import Benitoite.Release.Refinement.Surface.ImplRanges

/-!
# 表層のプログラムの型付けと、定義・実装の型の保存

関数の定義は宣言の依存列の引数を順に束縛した文脈で、本体を末尾位置で型付ける（設計書 01-12「Top-level functions」）。
実装のメソッドは型クラスの宣言を実装の型で具体化した依存列で、上位の辞書は実装の辞書の引数の文脈で型付ける
（同「Type classes」D-Impl）。フィールドを取り出す関数は脱糖が生成する。
-/

namespace Benitoite.Release.Refinement.Surface

variable {P : Refinement.Program} {B : Builtins}

/-- 依存列の引数を順に束縛し、done の結果型を戻り値型として本体を末尾位置で型付ける。 -/
inductive BodyTy (D : Declarations) (B : Builtins) (opPrim : OpPrim) (Q : NoFailCtx) :
    TypeCtx → Ctx → List Pred → Tel → Block → Prop
  | done {C Γ Φ a e body} : HasBlockQ D B opPrim Q [] C Γ Φ (some a) .tail body a e →
      BodyTy D B opPrim Q C Γ Φ (.done a e) body
  | param {C Γ Φ name a rest body} : BodyTy D B opPrim Q C (Γ.extend a) (Φ.map Pred.lift) rest body →
      BodyTy D B opPrim Q C Γ Φ (.param name a rest) body

/-- 範囲文脈が空なら旧判断と開いた判断の両方を受け、非空なら開いた有限な導出を使う。 -/
def BodyTyR (D : Declarations) (B : Builtins) (op : OpPrim) (Q : NoFailCtx)
    (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ : Ctx) (Φ : List Pred) (t : Tel) (body : Block) : Prop :=
  if ks = [] then
    BodyTy D B op Q C Γ Φ t body ∨ OpenSurface.BodyTy D B [] op Q C Γ Φ t body
  else OpenSurface.BodyTy D B ks op Q C Γ Φ t body

/-- 範囲パラメータのない本体も、旧判断か開いた有限な導出を持つ。 -/
@[simp] theorem bodyTyR_nil {D B op Q C Γ Φ t body} :
    BodyTyR D B op Q [] C Γ Φ t body ↔
      BodyTy D B op Q C Γ Φ t body ∨ OpenSurface.BodyTy D B [] op Q C Γ Φ t body := by
  simp [BodyTyR]


/-- 旧の閉じた本体の導出は、空の範囲文脈の左の枝で保つ。 -/
theorem BodyTy.toBodyTyR {D B op Q C Γ Φ t body}
    (h : BodyTy D B op Q C Γ Φ t body) : BodyTyR D B op Q [] C Γ Φ t body :=
  bodyTyR_nil.mpr (Or.inl h)

/-- 開いた有限な本体の導出は、範囲文脈の空・非空によらず使える。 -/
theorem BodyTyR.of_open {D B op Q ks C Γ Φ t body}
    (h : OpenSurface.BodyTy D B ks op Q C Γ Φ t body) : BodyTyR D B op Q ks C Γ Φ t body := by
  by_cases hk : ks = []
  · subst ks; exact bodyTyR_nil.mpr (Or.inr h)
  · simpa only [BodyTyR,hk,ite_false] using h

/-- 関数の定義の型付け。 -/
def Def.WellTyped (D : Declarations) (B : Builtins) (opPrim : OpPrim) (d : Def) : Prop :=
  NamesWF d.coreNames d.coreParams ∧
  Ty.HasKind D.core (TypeCtx.kinds d.tparams) (.dependentFn d.toFunDecl.tel) .value ∧
  Ty.AnnotationR D.core d.rangeParams d.tparams [] (.dependentFn d.toFunDecl.tel) ∧
  BodyTyR D B opPrim (QTel d.toFunDecl.tel) d.rangeParams d.tparams [] [] d.toFunDecl.tel d.body

/-- 本体のソース照合だけに使う view を替えた宣言の表。 -/
def Declarations.withView (D : Declarations) (view : CoverageView) : Declarations := { D with view := view }

/-- 上位の辞書の型付け。範囲パラメータを持つ実装では、実装の範囲パラメータを範囲文脈に置く。 -/
def ImplDecl.SuperTyped (D : Declarations) (B : Builtins) (id : ImplDecl) (u : DictEv) (s : ClassName) : Prop :=
  match id.rparams with
  | [] => DictEv.HasType D B (TypeCtx.values id.tparams) (bindParams [] id.dictTys) u (.dict s id.target)
  | ks => OpenSurface.DictEv.HasType D B ks (TypeCtx.values id.tparams) (bindParams [] id.dictTys) u (.dict s id.target)

/-- 実装の型付け。核の実装の型付けと同じ欄を、表層の本体と辞書の根拠で述べる。メソッドの本体はメソッドごとの
view で型付ける。範囲パラメータを持つ実装（`implement[range R: k] C[O[R]]`）では、メソッドの本体を、メソッド自身の範囲
パラメータの外側に実装の範囲パラメータを置いた範囲文脈で一度だけ型付ける。 -/
def ImplDecl.WellTyped (D : Declarations) (B : Builtins) (opPrim : OpPrim) (id : ImplDecl)
    (views : MethName → CoverageView := fun _ => D.view) : Prop :=
  ∃ cd, D.classes id.cls = some cd ∧
    (∀ m, (id.methods m).isSome = (cd.methods m).isSome) ∧
    (∀ s, (id.supers s).isSome = decide (s ∈ cd.supers)) ∧
    Ty.HasKind D.core (TypeCtx.kinds (TypeCtx.values id.tparams)) id.target cd.argumentKind ∧
    TypeAnnotations D.core (TypeCtx.values id.tparams) [] id.dictTys ∧
    (∀ m ms, cd.methods m = some ms → ∃ body, id.methods m = some body ∧
      NamesWF ms.names ms.params ∧
      BodyTyR (D.withView (views m)) B opPrim (QTel ms.tel) (implMethodRanges id.rparams ms)
        (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))) []
        (Tel.shiftV id.dictTys.length 0
          (Tel.bind (typeEnvAt ms.tparams.length [implMethodTarget id.rparams id.target ms] []) ms.tel)) body) ∧
    (∀ s ∈ cd.supers, ∃ u, id.supers s = some u ∧ id.SuperTyped D B u s)

/-- 選んだ実装の全メソッドが範囲を束縛しなければ、空文脈の二つの本体の判断へ戻る。 -/
theorem ImplDecl.wellTyped_no_ranges {D B op id views}
    (hkr : ∀ cd, D.classes id.cls = some cd → ∀ m ms, cd.methods m = some ms → ms.rkinds = [])
    (hik : id.rparams = []) :
    ImplDecl.WellTyped D B op id views ↔
  ∃ cd, D.classes id.cls = some cd ∧
    (∀ m, (id.methods m).isSome = (cd.methods m).isSome) ∧
    (∀ s, (id.supers s).isSome = decide (s ∈ cd.supers)) ∧
    Ty.HasKind D.core (TypeCtx.kinds (TypeCtx.values id.tparams)) id.target cd.argumentKind ∧
    TypeAnnotations D.core (TypeCtx.values id.tparams) [] id.dictTys ∧
    (∀ m ms, cd.methods m = some ms → ∃ body, id.methods m = some body ∧
      NamesWF ms.names ms.params ∧
      (BodyTy (D.withView (views m)) B op (QTel ms.tel) (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))) []
        (Tel.shiftV id.dictTys.length 0 (Tel.bind (typeEnvAt ms.tparams.length [id.target] []) ms.tel)) body ∨
      OpenSurface.BodyTy (D.withView (views m)) B [] op (QTel ms.tel) (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))) []
        (Tel.shiftV id.dictTys.length 0 (Tel.bind (typeEnvAt ms.tparams.length [id.target] []) ms.tel)) body)) ∧
    (∀ s ∈ cd.supers, ∃ u, id.supers s = some u ∧
      DictEv.HasType D B (TypeCtx.values id.tparams) (bindParams [] id.dictTys) u (.dict s id.target)) := by
  have hsup : ∀ u s, id.SuperTyped D B u s ↔
      DictEv.HasType D B (TypeCtx.values id.tparams) (bindParams [] id.dictTys) u (.dict s id.target) := by
    intro u s; simp only [ImplDecl.SuperTyped, hik]
  constructor
  · rintro ⟨cd, hc, hm, hs, hk, ht, hb, hsu⟩
    refine ⟨cd, hc, hm, hs, hk, ht, ?_, fun s hsm => (hsu s hsm).imp fun u hu => ⟨hu.1, (hsup u s).mp hu.2⟩⟩
    intro m ms hms
    obtain ⟨body, hbody, hn, hbt⟩ := hb m ms hms
    exact ⟨body, hbody, hn, by
      simpa only [implMethodRanges, implMethodTarget, hik, hkr cd hc m ms hms, bodyTyR_nil] using hbt⟩
  · rintro ⟨cd, hc, hm, hs, hk, ht, hb, hsu⟩
    refine ⟨cd, hc, hm, hs, hk, ht, ?_, fun s hsm => (hsu s hsm).imp fun u hu => ⟨hu.1, (hsup u s).mpr hu.2⟩⟩
    intro m ms hms
    obtain ⟨body, hbody, hn, hbt⟩ := hb m ms hms
    exact ⟨body, hbody, hn, by
      simpa only [implMethodRanges, implMethodTarget, hik, hkr cd hc m ms hms, bodyTyR_nil] using hbt⟩

theorem BodyTy.desugar {D op Q C Γ Φ t body} (h : BodyTy D B op Q C Γ Φ t body) (hR : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B) :
    TelBodyTy P B StoreTy.empty Q C Γ Φ t (desugarBlock op .tail body) := by
  induction h with
  | done hb => exact .done (hb.desugar hR hA)
  | param _ ih => exact .param ih

/-- 範囲のない定義は、名前・kind・注釈と、空文脈の二つの本体の判断を持つ。 -/
theorem Def.wellTyped_no_ranges {D op d} (hr : d.rangeParams = []) :
    Def.WellTyped D B op d ↔ NamesWF d.coreNames d.coreParams ∧
      Ty.HasKind D.core (TypeCtx.kinds d.tparams) (.dependentFn d.toFunDecl.tel) .value ∧
      Ty.Annotation D.core d.tparams [] (.dependentFn d.toFunDecl.tel) ∧
      (BodyTy D B op (QTel d.toFunDecl.tel) d.tparams [] [] d.toFunDecl.tel d.body ∨
        OpenSurface.BodyTy D B [] op (QTel d.toFunDecl.tel) d.tparams [] [] d.toFunDecl.tel d.body) := by
  simp only [Def.WellTyped, hr, Ty.annotationR_nil, bodyTyR_nil]

/-- 表層の本体の一度の導出から、核の全適格具体化の判断を得る。 -/
theorem BodyTyR.desugar {D op Q ks C Γ Φ t body} (h : BodyTyR D B op Q ks C Γ Φ t body)
    (hR : D.Realizes P) (hA : Builtins.ValueAssumptions P B) :
    TelBodyTyR P B StoreTy.empty Q ks C Γ Φ t (desugarBlock op .tail body) := by
  by_cases hk : ks = []
  · subst ks
    rcases bodyTyR_nil.mp h with hclosed | hopen
    · exact telBodyTyR_nil.mpr (hclosed.desugar hR hA)
    · exact hopen.desugar hR hA
  · exact (by simpa only [BodyTyR, hk, ite_false] using h : OpenSurface.BodyTy D B ks op Q C Γ Φ t body).desugar hR hA

theorem Def.WellTyped.desugar {D op d} (h : Def.WellTyped D B op d) (hR : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B) : Refinement.Def.WellTyped P B (desugarDef op d) := by
  obtain ⟨hn, hk, ha, hb⟩ := h
  exact ⟨hn, hk.sameTypes hR.types, ⟨ha.wf, ha.sorted, ha.declared.sameTypes hR.types⟩,
    hb.desugar hR hA⟩

private theorem desugar_targetAt (op : OpPrim) (id : ImplDecl) (rs : List RangeExpr) :
    (desugarImpl op id).targetAt rs = rangeTy rs id.target := by
  cases rs <;> rfl

theorem ImplDecl.WellTyped.desugar {D op id views} (h : ImplDecl.WellTyped D B op id views)
    (hR : ∀ v, (D.withView v).Realizes P) (hD : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B)
    (htg : id.target.RangesScoped id.rparams.length)
    (hcls : ∀ cd, D.classes id.cls = some cd → ∀ m ms, cd.methods m = some ms →
      ms.tel.RangesScoped ms.rkinds.length) :
    Refinement.ImplDecl.WellTyped P B (desugarImpl op id) := by
  obtain ⟨cd, hc, hm, hs, hk, ht, hb, hsup⟩ := h
  have hdt : (desugarImpl op id).dictTys = id.dictTys := rfl
  refine ⟨cd, hD.classes ▸ hc, fun m => by simpa [desugarImpl] using hm m, fun s => by simpa [desugarImpl] using hs s,
    ?_, ht.sameTypes hD.types, ?_, ?_⟩
  · intro rsI _
    rw [desugar_targetAt]
    have hk' := hk.sameTypes hD.types
    cases rsI with
    | nil => exact hk'
    | cons r rs => exact (hk'.rawMapRanges (rangeAt 0 (r :: rs))).norm
  · intro m ms hms
    obtain ⟨body, hbody, hn, hbt⟩ := hb m ms hms
    refine ⟨desugarBlock op Position.tail body, by simp [desugarImpl, hbody], hn, ?_⟩
    intro rsI hI
    rw [desugar_targetAt]
    exact implMethod_body_split (cid := desugarImpl op id) (hbt.desugar (hR (views m)) hA) hI
      (hcls cd hc m ms hms) htg
  · intro s hsm
    obtain ⟨u, hu, hut⟩ := hsup s hsm
    refine ⟨u.toVal, by simp [desugarImpl, hu], ?_⟩
    intro rsI hI
    rw [desugar_targetAt]
    unfold ImplDecl.SuperTyped at hut
    cases hik : id.rparams with
    | nil =>
      rw [hik] at hut
      have hI' : RangesFit rsI id.rparams := hI
      have h0 : rsI.length = 0 := by rw [hI'.1, hik]; rfl
      have hr : rsI = [] := List.eq_nil_of_length_eq_zero h0
      subst rsI
      have hc := DictEv.HasType.core (Ψ := StoreTy.empty) (Q := Qempty) (Φ := []) hut hD
      simp only [Val.instR_nil, rangeTy]
      exact hc
    | cons k ks =>
      rw [hik] at hut
      have hI' : RangesFit rsI id.rparams := hI
      rw [hik] at hI'
      have hc := OpenSurface.DictEv.HasType.core (Q := Qempty) (Φ := []) hut hD ⟨rsI, hI'⟩
      have hctx : rangeCtx rsI (bindParams [] id.dictTys) = bindParams [] id.dictTys :=
        implSuper_context_range_fixed (desugarImpl op id) rsI
      rw [hctx, OpenSurface.rangeTy_dict] at hc
      exact hc

/-- 空の範囲の互換入口。一般の脱糖の系として、従来の全宣言の空条件を受け取れる。 -/
theorem ImplDecl.WellTyped.desugar_no_ranges {D op id views} (h : ImplDecl.WellTyped D B op id views)
    (hR : ∀ v, (D.withView v).Realizes P) (hD : D.Realizes P)
    (hA : Builtins.ValueAssumptions P B)
    (htg : id.target.RangesScoped id.rparams.length)
    (hcls : ∀ cd, D.classes id.cls = some cd → ∀ m ms, cd.methods m = some ms →
      ms.tel.RangesScoped ms.rkinds.length)
    (_hkr : ∀ cl cd, D.classes cl = some cd → ∀ m ms, cd.methods m = some ms → ms.rkinds = []) :
    Refinement.ImplDecl.WellTyped P B (desugarImpl op id) := h.desugar hR hD hA htg hcls

end Benitoite.Release.Refinement.Surface
