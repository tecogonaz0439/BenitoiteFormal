import Benitoite.Release.Refinement.ProgramTyping
import Benitoite.Release.Refinement.Context.WF
import Benitoite.Release.Refinement.SourceScope

/-! # 格納された宣言の適格性（設計書 07-04「Correspondence with 01-12」） -/
namespace Benitoite.Release.Refinement
noncomputable section

/-- 範囲パラメータを持つ依存列の四名前空間の上限。 -/
def SignatureScopedR (P : Program) (ks : List Scope.Domain.Kind) (C : TypeCtx) (ne : Nat) (t : Tel) : Prop :=
  (Ty.dependentFn t).SourceScoped ks.length C.length ne 0 ∧ t.RowsIn (· < ne) ∧
    Ty.HasKind P (TypeCtx.kinds C) (.dependentFn t) .value ∧ Ty.AnnotationR P ks C [] (.dependentFn t)

def Def.Scoped (P : Program) (d : Def) : Prop :=
  NamesWF d.names d.params ∧
    SignatureScopedR P d.rkinds d.tparams d.neffs d.tel ∧
    d.body.SourceScoped d.rkinds.length d.ntys d.neffs d.params.length

def ConDecl.Scoped (P : Program) (cd : ConDecl) : Prop :=
  ∀ a ∈ cd.args, a.SourceScoped 0 cd.ntys 0 0 ∧
    Ty.Annotation P (List.replicate cd.ntys TypeCtx.valueParam) [] a ∧
    Ty.HasKind P (List.replicate cd.ntys .value) a .value

def OpDecl.Scoped (P : Program) (od : OpDecl) : Prop :=
  NamesWF od.names od.params ∧
    (∀ p ∈ od.dictParams, p.2 < od.tparams.length) ∧
    od.params.take od.dictParams.length = od.dictParams.map (fun p => .dict p.1 (.tvar p.2)) ∧
    SignatureScopedR P od.rkinds (TypeCtx.values od.tparams) 0 od.tel

/-- 範囲パラメータを持たない操作の署名は従来の形成へ戻る。 -/
theorem OpDecl.Scoped.no_ranges {P : Program} {od : OpDecl}
    (h : od.Scoped P) (hk : od.rkinds = []) :
    NamesWF od.names od.params ∧
      (∀ p ∈ od.dictParams, p.2 < od.tparams.length) ∧
      od.params.take od.dictParams.length = od.dictParams.map (fun p => .dict p.1 (.tvar p.2)) ∧
      SignatureScoped P (TypeCtx.values od.tparams) 0 od.tel := by
  simpa only [OpDecl.Scoped, hk, SignatureScopedR, SignatureScoped,
    List.length_nil, Ty.annotationR_nil] using h

def MethSig.Scoped (P : Program) (argumentKind : TyKind) (ms : MethSig) : Prop :=
  NamesWF ms.names ms.params ∧
    SignatureScopedR P ms.rkinds (ms.tparams ++ [⟨{}, argumentKind⟩]) ms.neffs ms.tel

/-- 範囲パラメータを持たない署名は従来の形成へ戻る。 -/
theorem MethSig.Scoped.no_ranges {P : Program} {argumentKind : TyKind} {ms : MethSig}
    (h : ms.Scoped P argumentKind) (hk : ms.rkinds = []) :
    NamesWF ms.names ms.params ∧
      SignatureScoped P (ms.tparams ++ [⟨{}, argumentKind⟩]) ms.neffs ms.tel := by
  simpa only [MethSig.Scoped, hk, SignatureScopedR, SignatureScoped,
    List.length_nil, Ty.annotationR_nil] using h

def ClassDecl.Scoped (P : Program) (cl : ClassDecl) : Prop :=
  ∀ m ms, cl.methods m = some ms → ms.Scoped P cl.argumentKind

/-- 実装の対象型と上位の辞書は実装の範囲パラメータ（`0..k-1`）を読み、メソッドの本体はメソッド自身の範囲パラメータの外側に
実装の範囲パラメータを読む（`0..m+k-1`）。範囲パラメータを持たない実装では従来の上限と同じである。 -/
def ImplDecl.Scoped (P : Program) (id : ImplDecl) : Prop :=
  (∀ p ∈ id.dictParams, p.2 < id.tparams.length) ∧
    id.target.SourceScoped id.rparams.length id.tparams.length 0 0 ∧
    Ty.AnnotationR P id.rparams (TypeCtx.values id.tparams) [] id.target ∧
    TypeAnnotations P (TypeCtx.values id.tparams) [] id.dictTys ∧
    (∀ a ∈ id.dictTys, a.HasKind P (List.replicate id.tparams.length .value) .value) ∧
    (∀ s u, id.supers s = some u → u.SourceScoped id.rparams.length id.tparams.length 0 id.dictTys.length) ∧
    (∀ cd m ms body, P.classes id.cls = some cd → cd.methods m = some ms → id.methods m = some body →
      body.SourceScoped (ms.rkinds.length + id.rparams.length) (ms.tparams.length + id.tparams.length) ms.neffs
        (id.dictTys.length + ms.params.length))

/-- 格納済み metadata の検査。原ソースからの収集の完全性を表さない。 -/
def Program.MetadataScoped (P : Program) : Prop :=
  ∀ d info, P.dataInfo d = some info →
    info.variances.length = info.arity ∧
    (∀ c cd, P.cons c = some cd → cd.data = d → cd.ntys = info.arity) ∧
    (∀ a ∈ info.requirements ++ info.publicBoundary.map Prod.snd,
      a.SourceScoped 0 info.arity 0 0 ∧
      Ty.Annotation P (List.replicate info.arity TypeCtx.valueParam) [] a ∧
      Ty.HasKind P (List.replicate info.arity .value) a .value)

structure Program.WellFormed (P : Program) : Prop where
  defs : ∀ f d, P.defs f = some d → d.Scoped P
  cons : ∀ c cd, P.cons c = some cd → P.DataArity cd.data cd.ntys ∧ cd.Scoped P
  ops : ∀ o od, P.ops o = some od → od.Scoped P
  classes : ∀ cl cd, P.classes cl = some cd → cd.Scoped P
  impls : ∀ i id, P.impls i = some id → id.Scoped P
  metadata : P.MetadataScoped
  external : P.ExternalWF
  /-- 篩の論理の定義の表は空である（今の検査器は表を作らない）。 -/
  logic : P.logic = [] := by rfl

/-- 空の種類列を明示して、格納済み操作の従来の署名形成を取り出す。 -/
theorem Program.WellFormed.op_scoped_no_ranges {P : Program} (hP : P.WellFormed)
    {o : OpName} {od : OpDecl} (ho : P.ops o = some od) (hk : od.rkinds = []) :
    NamesWF od.names od.params ∧
      (∀ p ∈ od.dictParams, p.2 < od.tparams.length) ∧
      od.params.take od.dictParams.length = od.dictParams.map (fun p => .dict p.1 (.tvar p.2)) ∧
      SignatureScoped P (TypeCtx.values od.tparams) 0 od.tel :=
  (hP.ops o od ho).no_ranges hk


/-- 空の種類列を明示して、格納済みメソッドの従来の署名形成を取り出す。 -/
theorem Program.WellFormed.meth_scoped_no_ranges {P : Program} (hP : P.WellFormed)
    {cl : ClassName} {cd : ClassDecl} {m : MethName} {ms : MethSig}
    (hc : P.classes cl = some cd) (hm : cd.methods m = some ms) (hk : ms.rkinds = []) :
    NamesWF ms.names ms.params ∧
      SignatureScoped P (ms.tparams ++ [⟨{}, cd.argumentKind⟩]) ms.neffs ms.tel :=
  (hP.classes cl cd hc m ms hm).no_ranges hk


/-- 空の種類列を明示した操作に、非空の範囲列は適合しない。 -/
theorem Program.WellFormed.op_no_ranges {P : Program} (hP : P.WellFormed) {o : OpName} {od : OpDecl}
    {r : RangeExpr} {rs : List RangeExpr} (hl : P.ops o = some od) (hk : od.rkinds = []) (hf : RangesFit (r :: rs) od.rkinds) : False := by
  rw [hk] at hf
  exact RangesFit.not_cons_nil r rs hf

/-- 空の種類列を明示したメソッドに、非空の範囲列は適合しない。 -/
theorem Program.WellFormed.meth_no_ranges {P : Program} (hP : P.WellFormed) {cl : ClassName} {cd : ClassDecl}
    {m : MethName} {ms : MethSig} {r : RangeExpr} {rs : List RangeExpr}
    (hc : P.classes cl = some cd) (hm : cd.methods m = some ms) (hk : ms.rkinds = []) (hf : RangesFit (r :: rs) ms.rkinds) : False := by
  rw [hk] at hf
  exact RangesFit.not_cons_nil r rs hf

end
end Benitoite.Release.Refinement
