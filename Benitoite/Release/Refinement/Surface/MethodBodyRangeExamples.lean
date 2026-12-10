import Benitoite.Release.Refinement.Surface.Program

/-! 範囲パラメータを持つ実装本体の局所の表層導出。プログラム全体の整形式は仮定しない。 -/
namespace Benitoite.Release.Refinement.Surface.MethodBodyRangeExamples

noncomputable section

def method : MethSig := ⟨[], 0, [], [], .base .unit, Eff.empty, [.path]⟩

def classDecl : ClassDecl := ⟨.value, [], fun m => if m = "run" then some method else none⟩

def declarations : Declarations where
  funs := fun _ => none
  cons := fun _ => none
  classes := fun c => if c = "Runner" then some classDecl else none

def implementation : ImplDecl where
  tparams := []
  dictParams := []
  cls := "Runner"
  target := .base .unit
  supers := fun _ => none
  methods := fun m => if m = "run" then some .empty else none

/-- 範囲を一つ束縛するメソッドの本体を、一度の有限な表層導出で型付ける。 -/
theorem body_typed (B : Builtins) (op : OpPrim) :
    BodyTyR declarations B op (QTel method.tel) method.rkinds [] [] [] method.tel .empty := by
  change OpenSurface.BodyTy declarations B [.path] op (QTel method.tel) [] [] []
    (.done (.base .unit) Eff.empty) .empty
  exact .done .B_Empty

/-- 型付けを仮定せず、非空の範囲パラメータを持つ実装の表層の型付けを構成する。 -/
theorem implementation_typed (B : Builtins) (op : OpPrim) :
    ImplDecl.WellTyped declarations B op implementation := by
  refine ⟨classDecl, by simp [declarations, implementation], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    by_cases hm : m = "run" <;> simp [implementation, classDecl, hm]
  · intro s
    simp [implementation, classDecl]
  · trivial
  · simp [TypeAnnotations, implementation, ImplSig.dictTys]
  · intro m ms hm
    have he : m = "run" ∧ ms = method := by
      simp only [classDecl] at hm
      split at hm
      · exact ⟨by assumption, (Option.some.inj hm).symm⟩
      · cases hm
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨.empty, by simp [implementation], by simp [method, NamesWF], ?_⟩
    simp only [implementation, ImplSig.dictTys, List.map_nil, bindParams, TypeCtx.values,
      List.nil_append, List.length_nil, Tel.shiftV_zero, method, MethSig.tel, signatureTel,
      Tel.bind, Tel.rawBind, Tel.norm, Ty.rawBind, Ty.norm, Eff.rawBind, typeEnvAt,
      instAtoms_nil, substAtoms_nil, rowFails, rawBindTys, List.nil_append,
      Eff.empty, Eff.norm]
    change OpenSurface.BodyTy (declarations.withView declarations.view) B [.path] op _ [] [] []
      (.done (.base .unit) Eff.empty) .empty
    exact .done .B_Empty
  · intro s hs
    simp [classDecl] at hs

/-- 同じ非空の範囲文脈で型付けた本体から、核の全具体化を得る。 -/
theorem body_desugar {P B op} (hR : declarations.Realizes P)
    (hA : Builtins.ValueAssumptions P B) :
    TelBodyTyR P B StoreTy.empty (QTel method.tel) method.rkinds [] [] [] method.tel
      (desugarBlock op .tail .empty) :=
  (body_typed B op).desugar hR hA

/-- 一般の実装の脱糖は、メソッドの範囲の種類が空という前提を要しない。 -/
theorem implementation_desugar {P B op}
    (hR : ∀ v, (declarations.withView v).Realizes P) (hD : declarations.Realizes P)
    (hA : Builtins.ValueAssumptions P B) :
    Refinement.ImplDecl.WellTyped P B (desugarImpl op implementation) := by
  refine (implementation_typed B op).desugar hR hD hA (by simp [implementation, Ty.RangesScoped]) ?_
  intro cd hcd m ms hms
  simp only [declarations, implementation, ite_true, Option.some.injEq] at hcd
  subst hcd
  simp only [classDecl] at hms
  split at hms
  · cases hms
    simp [method, MethSig.tel, signatureTel, Tel.RangesScoped, Ty.RangesScoped, Eff.RangesScoped, Eff.empty,
      rangesScopedTypes]
  · cases hms

end
end Benitoite.Release.Refinement.Surface.MethodBodyRangeExamples
