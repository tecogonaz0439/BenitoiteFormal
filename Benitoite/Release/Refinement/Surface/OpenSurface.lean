import Benitoite.Release.Refinement.Surface.Rules
import Benitoite.Release.Refinement.Surface.OpenBody
import Benitoite.Release.Refinement.Surface.OpenPatterns
import Benitoite.Release.Refinement.Surface.ClauseCoverage

/-! # 範囲文脈を持つ表層の有限な型付け

既存の表層規則の構文と条件を保ち、注釈の範囲の深さを明示する。
許容と署名の構文形成だけは全具体化を検査する。部分型・効果の被覆・論理の含意・網羅性は、
元の開いた型と文脈に対する条件であり、全具体化の核の本体の型付けを前提にはしない。
-/
namespace Benitoite.Release.Refinement.Surface.OpenSurface
noncomputable section

abbrev Instance := OpenBody.Instance

/-- 別名の適用と同じ開いた範囲の置換。引数なしでは元の宣言の表現を保つ。 -/
def openRangeTel (xs : List RangeIx) (t : Tel) : Tel :=
  match xs with | [] => t | _ => Tel.norm (Tel.rawMapRanges (aliasRangeEnv xs) t)

/-- 適合する範囲引数を閉じた具体化で読む。到達しない未束縛の枝は top として全域化する。 -/
def closeRange (rs : List RangeExpr) (ix : RangeIx) : RangeExpr :=
  match ix.inst rs with | .fixed r => r | .rvar _ => .top

def Annotations (P : Refinement.Program) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ : Ctx)
    (ts : List Ty) : Prop := ∀ t ∈ ts, Ty.AnnotationR P ks C Γ t

def RowAnnotations (P : Refinement.Program) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ : Ctx)
    (es : List Eff) : Prop := ∀ e ∈ es, Ty.AnnotationR P ks C Γ (.fn [] [] (.base .unit) e)

/-- 全具体化での制約の許容。 -/
def Satisfies (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx)
    (ts : List Ty) (ps : List TParam) : Prop :=
  ∀ σ : Instance ks, SatAll B C (ts.map (rangeTy σ.val)) ps

def Admits (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (nv : Nat)
    (ps : List TParam) (ne : Nat) (Qs Q : NoFailCtx) (ts : List Ty) (es : List Eff) (e : Eff) : Prop :=
  ∀ σ : Instance ks, Admissible B C nv ps ne Qs Q
    (ts.map (rangeTy σ.val)) (es.map (rangeEff σ.val)) e

def Primitive (ks : List Scope.Domain.Kind) (C : TypeCtx) (nv : Nat) (s : PrimSig)
    (Q : NoFailCtx) (ts : List Ty) (es : List Eff) : Prop :=
  ∀ σ : Instance ks, PrimitiveAdmissible C nv s Q
    (ts.map (rangeTy σ.val)) (es.map (rangeEff σ.val))

/-- 宣言側の依存列と呼出し側の像について、構文の形成条件だけを検査する。 -/
def Signature (P : Refinement.Program) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ : Ctx)
    (t : Tel) (kinds : List TyKind) (ts : List Ty) (es : List Eff) : Prop :=
  ∀ σ : Instance ks, SignatureInstance P C (rangeCtx σ.val Γ) (rangeTel σ.val t) kinds
    (ts.map (rangeTy σ.val)) (es.map (rangeEff σ.val))

def MethodRows (ks : List Scope.Domain.Kind) (C : TypeCtx) (nv : Nat) (Q : NoFailCtx)
    (ms : MethSig) (es : List Eff) : Prop :=
  ∀ σ : Instance ks, MethodRowsAdmissible C nv Q ms (es.map (rangeEff σ.val))

def ExternalAdmits (P : Refinement.Program) (B : Builtins) (ks : List Scope.Domain.Kind)
    (C : TypeCtx) (d : ExternalSignature) (ts : List Ty) : Prop :=
  ∀ σ : Instance ks, ExternalCallAdmissible P B C d (ts.map (rangeTy σ.val))

def RangesAdmit (B : Builtins) (ks : List Scope.Domain.Kind) (b : PrimName) (s : PrimSig)
    (xs : List RangeIx) : Prop :=
  ∀ σ : Instance ks, B.RangeAdmissible b s (xs.map (closeRange σ.val))

/-- 実装の対象型の範囲変数を、範囲の列 xs（呼出し元の範囲変数か閉じた範囲）で置き換える。別名の範囲の置換
（`openRangeTel`）と同じ写像を使う。空の列では対象型そのものである。 -/
def _root_.Benitoite.Release.Refinement.Surface.ImplSig.targetOpen (is : ImplSig) (xs : List RangeIx) : Ty :=
  match xs with | [] => is.target | _ => (is.target.rawMapRanges (aliasRangeEnv xs)).norm

@[simp] theorem _root_.Benitoite.Release.Refinement.Surface.ImplSig.targetOpen_nil (is : ImplSig) : is.targetOpen [] = is.target := rfl

mutual
  /-- 01-12「Type classes」: 型検査が決めた辞書の型付け。V-Dict・受け取った辞書・節の辞書・V-Super の写しである。
  実装の範囲パラメータへは、呼出し元の範囲変数か閉じた範囲を、宣言した種類に合わせて渡す。対象型は実装の範囲
  パラメータだけを読む。 -/
  inductive DictEv.HasType (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) : TypeCtx → Ctx → DictEv → Ty → Prop
    | impl {C Γ i ts ds is xs} :
        D.impls i = some is → Satisfies B ks C ts is.tparams → Annotations D.core ks C Γ ts →
        TypeArgsKinded D.core C ts (List.replicate is.tparams.length .value) →
        (∀ a ∈ is.dictTys, a.WF 0 is.tparams.length 0) → is.target.WF is.rparams.length is.tparams.length 0 →
        is.target.RangesScoped is.rparams.length →
        DictEv.HasTypes D B ks C Γ ds (is.dictTys.map (Ty.subst ts [])) →
        Ty.AnnotationR D.core ks C Γ (.dict is.cls ((is.targetOpen xs).subst ts [])) →
        RangeArguments ks xs is.rparams →
        DictEv.HasType D B ks C Γ (.impl i ts ds xs) (.dict is.cls ((is.targetOpen xs).subst ts []))
    | local {C Γ j cl τ} : Γ[j]? = some (some (.dict cl τ)) →
        DictEv.HasType D B ks C Γ (.local j) (.dict cl τ)
    | clause {C Γ s i depth cl τ} : Γ[depth + s.slot i]? = some (some (.dict cl τ)) →
        DictEv.HasType D B ks C Γ (.clause s i depth) (.dict cl τ)
    | super {C Γ d cl τ cd s} :
        DictEv.HasType D B ks C Γ d (.dict cl τ) → D.classes cl = some cd → s ∈ cd.supers →
        Ty.Declared D.core C Γ τ →
        DictEv.HasType D B ks C Γ (.super d s) (.dict s τ)

  inductive DictEv.HasTypes (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) : TypeCtx → Ctx → List DictEv → List Ty → Prop
    | nil {C Γ} : DictEv.HasTypes D B ks C Γ [] []
    | cons {C Γ d ds a as} :
        DictEv.HasType D B ks C Γ d a → DictEv.HasTypes D B ks C Γ ds as →
        DictEv.HasTypes D B ks C Γ (d :: ds) (a :: as)
end

mutual
  /-- 呼出しの実引数の値。脱糖が束縛した変数、元の文脈 Γ0 で型付けた辞書を k 個の束縛の下へ移した値、脱糖が置く定数、
  またはそれらを要素とするリストである。 -/
  inductive ArgVal (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
      Val → Ty → Prop
    | var {j a} : Γ[j]? = some (some a) → Ordinary a → ArgVal D B ks C Γ0 k Γ Φ (.var j) a
    | dict {d a} : DictEv.HasType D B ks C Γ0 d a →
        ArgVal D B ks C Γ0 k Γ Φ (d.toVal.rename (· + k)) (a.shiftV k 0)
    | const {c} : ConstOK B c → ArgVal D B ks C Γ0 k Γ Φ (.const c) c.type
    /-- 構成子の値も、値の抽出後に宣言・型引数・欄の型・注釈を検査する。欄の型は型引数で
    具体化し、各欄の値は自分の型から欄の型へ部分型で入る。record の構成子なら、欄の篩と欄の
    依存を写した record 全体の篩が値の項について事実から導けることを求める（`E_RecordRefined`
    と同じ義務）。その事実は型に付けない（型に篩が要るときは `refine` の枝が値の項で証明を求める）。 -/
    | con {c cd ts vs} : D.cons c = some cd → ts.length = cd.ntys →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) →
        (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) → (∀ t ∈ cd.args, t.RangesScoped 0) →
        Ty.AnnotationR D.core ks C Γ (.data cd.data ts) →
        ArgFields D B ks C Γ0 k Γ Φ vs (cd.args.map (Ty.subst ts [])) →
        (∀ rd, D.records c = some rd →
          Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) ((rd.refinement c).open (.dataValue c (Val.toTermSlots vs)))) →
        ArgVal D B ks C Γ0 k Γ Φ (.con c ts vs) (.data cd.data ts)
    | list {vs a} : Ty.AnnotationR D.core ks C Γ a → ArgElems D B ks C Γ0 k Γ Φ vs a →
        ArgVal D B ks C Γ0 k Γ Φ (.list vs) (.list a)
    /-- 値の観測から篩を導入する。値の項について篩が事実から導けることを求める（核の V-Refine）。 -/
    | refine {v a q t s} : ArgVal D B ks C Γ0 k Γ Φ v a → v.toTerm? = some t → a.HasSort s →
        Pred.Sorted Γ (some a) q → Pred.WF (Γ.length + 1) q → Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (q.open t) →
        Ty.Declared D.core C Γ a → Pred.Declared D.core C Γ (some a) q →
        ArgVal D B ks C Γ0 k Γ Φ v (.refined a q)

  /-- リストの要素の値。各要素は自分の型から要素の型へ部分型で入る。 -/
  inductive ArgElems (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
      List Val → Ty → Prop
    | nil {a} : ArgElems D B ks C Γ0 k Γ Φ [] a
    | cons {v b a vs} : ArgVal D B ks C Γ0 k Γ Φ v b → Ty.LeQ D.core Γ Φ b a → ArgElems D B ks C Γ0 k Γ Φ vs a →
        ArgElems D B ks C Γ0 k Γ Φ (v :: vs) a

  /-- 構成子の欄の値。各欄は自分の型から欄の型へ部分型で入る。 -/
  inductive ArgFields (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
      List Val → List Ty → Prop
    | nil : ArgFields D B ks C Γ0 k Γ Φ [] []
    | cons {v av a vs as} : Ty.AnnotationR D.core ks C Γ a → ArgVal D B ks C Γ0 k Γ Φ v av →
        Ty.LeQ D.core Γ Φ av a → ArgFields D B ks C Γ0 k Γ Φ vs as →
        ArgFields D B ks C Γ0 k Γ Φ (v :: vs) (a :: as)
end

/-- 実引数の値の列を依存列に沿って渡す。各値は自分の型から引数の型へ部分型で入り、後続の型は渡した値で具体化する。 -/
inductive ValsTel (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
    List Val → Tel → Ty → Eff → Prop
  | done {a e} : Ty.AnnotationR D.core ks C Γ (.dependentFn (.done a e)) →
      ValsTel D B ks C Γ0 k Γ Φ [] (.done a e) a e
  | param {name a rest v av vs r e} : Ty.AnnotationR D.core ks C Γ a → ArgVal D B ks C Γ0 k Γ Φ v av →
      Ty.LeQ D.core Γ Φ av a →
      ValsTel D B ks C Γ0 k Γ Φ vs (Tel.bind (Tel.argumentsEnv v) rest) r e →
      ValsTel D B ks C Γ0 k Γ Φ (v :: vs) (.param name a rest) r e

/-- 実引数の値の列を、依存しない型の列へ一つずつ部分型で渡す。 -/
inductive ValsTys (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
    List Val → List Ty → Prop
  | nil : ValsTys D B ks C Γ0 k Γ Φ [] []
  | cons {v av a vs as} : Ty.AnnotationR D.core ks C Γ a → ArgVal D B ks C Γ0 k Γ Φ v av → Ty.LeQ D.core Γ Φ av a →
      ValsTys D B ks C Γ0 k Γ Φ vs as → ValsTys D B ks C Γ0 k Γ Φ (v :: vs) (a :: as)

/-- 直接の呼出しの頭の型付け。頭の値を束縛せずに呼ぶ式（名前付き関数・組み込みの関数・操作・外部関数・メソッド）が、
辞書を含む全引数の依存列 t を持つ。辞書 ds は値の引数より前に渡す。 -/
inductive CallHeadTy (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind)
    (Q : NoFailCtx) (C : TypeCtx) (Γ : Ctx) : Expr → Tel → List DictEv → Prop
  | fn {f fd ts es xs} : D.funs f = some fd → fd.dictParams = [] → NamesWF fd.coreNames fd.coreParams →
      RangeArguments ks xs fd.rangeParams → fd.tel.RangesScoped fd.rangeParams.length →
      fd.tel.WF fd.rangeParams.length fd.tparams.length 0 →
      Admits B ks C Γ.length (TypeCtx.constraints fd.tparams) fd.neffs
        (Qsig fd.coreParams fd.ret fd.eff) Q ts es fd.eff →
      Signature D.core ks C Γ (openRangeTel xs fd.tel) (TypeCtx.kinds fd.tparams) ts es →
      CallHeadTy D B ks Q C Γ (.funName f ts es xs) (instantiatedTel (openRangeTel xs fd.tel) ts es) []
  | fnDicts {f fd ts es xs ds names ps rt et} : D.funs f = some fd → fd.dictParams ≠ [] →
      NamesWF fd.coreNames fd.coreParams → RangeArguments ks xs fd.rangeParams →
      fd.tel.RangesScoped fd.rangeParams.length →
      fd.tel.WF fd.rangeParams.length fd.tparams.length 0 →
      Admits B ks C Γ.length (TypeCtx.constraints fd.tparams) fd.neffs
        (Qsig fd.coreParams fd.ret fd.eff) Q ts es fd.eff →
      Signature D.core ks C Γ (openRangeTel xs fd.tel) (TypeCtx.kinds fd.tparams) ts es →
      CallHeadTy D B ks Q C Γ (.funDicts f ts es ds names ps rt et xs)
        (instantiatedTel (openRangeTel xs fd.tel) ts es) ds
  | prim {b s ts es xs} : B.sig b = some s → s.Scoped D.core →
      RangeArguments ks xs s.rkinds → RangesAdmit B ks b s xs →
      NamesWF s.names s.params → Primitive ks C Γ.length s Q ts es →
      Signature D.core ks C Γ (openRangeTel xs s.tel) (TypeCtx.kinds s.tparams) ts es →
      CallHeadTy D B ks Q C Γ (.primName b ts es xs)
        (instantiatedTel (openRangeTel xs s.tel) ts es) []
  | opRanges {o od ts xs} : D.ops o = some od → od.dictParams = [] → NamesWF od.names od.params →
      od.tel.RangesScoped od.rkinds.length → od.tel.WF od.rkinds.length od.tparams.length 0 →
      Satisfies B ks C ts od.tparams →
      Signature D.core ks C Γ (openRangeTel xs od.tel) (List.replicate od.tparams.length .value) ts [] → RangeArguments ks xs od.rkinds →
      CallHeadTy D B ks Q C Γ (.opName o ts xs) (instantiatedTel (openRangeTel xs od.tel) ts []) []
  | opDictsRanges {o od ts ds names ps rt et xs} : D.ops o = some od → od.dictParams ≠ [] → NamesWF od.names od.params →
      od.tel.RangesScoped od.rkinds.length → od.tel.WF od.rkinds.length od.tparams.length 0 →
      Satisfies B ks C ts od.tparams →
      Signature D.core ks C Γ (openRangeTel xs od.tel) (List.replicate od.tparams.length .value) ts [] → RangeArguments ks xs od.rkinds →
      CallHeadTy D B ks Q C Γ (.opDicts o ts ds names ps rt et xs) (instantiatedTel (openRangeTel xs od.tel) ts []) ds
  | methRanges {d cl τ cd m ms ss es us names ps rt et xs} :
      DictEv.HasType D B ks C Γ d (.dict cl τ) → D.classes cl = some cd → cd.methods m = some ms →
      NamesWF ms.names ms.params → Satisfies B ks C ss (TypeCtx.constraints ms.tparams) →
      ms.tel.RangesScoped ms.rkinds.length → ms.tel.WF ms.rkinds.length (ms.tparams.length + 1) 0 →
      Signature D.core ks C Γ (openRangeTel xs ms.tel) (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es →
      MethodRows ks C Γ.length Q ms es → RangeArguments ks xs ms.rkinds →
      CallHeadTy D B ks Q C Γ (.methName d m ss es us names ps rt et xs)
        (instantiatedTel (openRangeTel xs ms.tel) (ss ++ [τ]) es) us
  | external {f d ts} : D.core.externalFunction f = some d → d.parameters.RangesScoped 0 →
      ExternalAdmits D.core B ks C d ts →
      CallHeadTy D B ks Q C Γ (.externalName f ts) (Tel.bind (typeEnv ts) d.parameters) []

/-- 範囲パラメータを持たない操作の頭の空列の系。 -/
theorem CallHeadTy.op {D B ks Q C Γ o od ts}
    (ho : D.ops o = some od) (hd : od.dictParams = []) (hn : NamesWF od.names od.params)
    (hsc : od.tel.RangesScoped 0) (hw : od.tel.WF 0 od.tparams.length 0)
    (ha : Satisfies B ks C ts od.tparams)
    (hs : Signature D.core ks C Γ od.tel (List.replicate od.tparams.length .value) ts [])
    (hk : od.rkinds = []) :
    CallHeadTy D B ks Q C Γ (.opName o ts) (instantiatedTel od.tel ts []) [] :=
  .opRanges ho hd hn (by simpa only [hk, List.length_nil] using hsc)
    (by simpa only [hk, List.length_nil] using hw) ha hs
    ⟨by simp [hk], by intro i ix k hi; cases hi⟩

/-- 辞書付き操作の頭の空列の系。 -/
theorem CallHeadTy.opDicts {D B ks Q C Γ o od ts ds names ps rt et}
    (ho : D.ops o = some od) (hd : od.dictParams ≠ []) (hn : NamesWF od.names od.params)
    (hsc : od.tel.RangesScoped 0) (hw : od.tel.WF 0 od.tparams.length 0)
    (ha : Satisfies B ks C ts od.tparams)
    (hs : Signature D.core ks C Γ od.tel (List.replicate od.tparams.length .value) ts [])
    (hk : od.rkinds = []) :
    CallHeadTy D B ks Q C Γ (.opDicts o ts ds names ps rt et) (instantiatedTel od.tel ts []) ds :=
  .opDictsRanges ho hd hn (by simpa only [hk, List.length_nil] using hsc)
    (by simpa only [hk, List.length_nil] using hw) ha hs
    ⟨by simp [hk], by intro i ix k hi; cases hi⟩

/-- 範囲パラメータが空のメソッドは、元の頭の判断を構成する。 -/
theorem CallHeadTy.meth {D B ks Q C Γ d cl τ cd m ms ss es us names ps rt et}
    (hd : DictEv.HasType D B ks C Γ d (.dict cl τ))
    (hc : D.classes cl = some cd) (hm : cd.methods m = some ms)
    (hn : NamesWF ms.names ms.params) (hs : Satisfies B ks C ss (TypeCtx.constraints ms.tparams))
    (hsc : ms.tel.RangesScoped 0) (hw : ms.tel.WF 0 (ms.tparams.length + 1) 0)
    (hi : Signature D.core ks C Γ ms.tel (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es)
    (hr : MethodRows ks C Γ.length Q ms es) (hk : ms.rkinds = []) :
    CallHeadTy D B ks Q C Γ (.methName d m ss es us names ps rt et)
      (instantiatedTel ms.tel (ss ++ [τ]) es) us := by
  have hx : RangeArguments ks [] ms.rkinds := by
    rw [hk]
    exact ⟨rfl, by intro i ix k hi; cases hi⟩
  exact .methRanges hd hc hm hn hs (by simpa only [hk, List.length_nil] using hsc)
    (by simpa only [hk, List.length_nil] using hw) hi hr hx

/-- メソッドの頭から、辞書を選ぶ型と、その後の範囲具体化を別々に取り出す。 -/
theorem CallHeadTy.meth_ranges_view {D B ks Q C Γ d m ss es us names ps rt et xs t ds}
    (h : CallHeadTy D B ks Q C Γ (.methName d m ss es us names ps rt et xs) t ds) :
    ∃ cl τ cd ms,
      DictEv.HasType D B ks C Γ d (.dict cl τ) ∧ D.classes cl = some cd ∧ cd.methods m = some ms ∧
      NamesWF ms.names ms.params ∧ Satisfies B ks C ss (TypeCtx.constraints ms.tparams) ∧
      ms.tel.RangesScoped ms.rkinds.length ∧ ms.tel.WF ms.rkinds.length (ms.tparams.length + 1) 0 ∧
      Signature D.core ks C Γ (openRangeTel xs ms.tel)
        (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es ∧
      MethodRows ks C Γ.length Q ms es ∧ RangeArguments ks xs ms.rkinds ∧
      t = instantiatedTel (openRangeTel xs ms.tel) (ss ++ [τ]) es ∧ ds = us := by
  cases h with
  | methRanges hd hc hm hn hs hsc hw hi hr hx =>
    exact ⟨_, _, _, _, hd, hc, hm, hn, hs, hsc, hw, hi, hr, hx, rfl, rfl⟩

/-- 選ばれるメソッドの種類列が空なら、頭が保持する範囲実引数も空である。 -/
theorem CallHeadTy.meth_ranges_nil {D B ks Q C Γ d m ss es us names ps rt et xs t ds}
    (h : CallHeadTy D B ks Q C Γ (.methName d m ss es us names ps rt et xs) t ds)
    (hk : ∀ cl cd, D.classes cl = some cd → ∀ ms, cd.methods m = some ms → ms.rkinds = []) :
    xs = [] := by
  obtain ⟨cl, τ, cd, ms, _, hc, hm, _, _, _, _, _, _, hx, _, _⟩ := h.meth_ranges_view
  have hn := hx.1
  rw [hk cl cd hc ms hm, List.length_nil] at hn
  exact List.eq_nil_of_length_eq_zero hn

/-- 01-12「List spread」の連結の型付け。脱糖がすべての要素と展開の式を k 個の束縛にした文脈 Γ' で、展開の前の値・展開の
値・後の値から連結の結果を作る。空の側の連結は作らず、両側が非空なら最初の連結の結果を束縛して二度目を呼ぶ。
連結の頭 f は元の文脈 Γ で依存列 t と辞書 ds を持つ。 -/
inductive SpreadTy (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ : Ctx) (t : Tel) (ds : List DictEv) (k : Nat)
    (Γ' : Ctx) (Φ' : List Pred) : List Val → Val → List Val → Ty → Eff → Prop
  | only {s b0 b e} : ArgVal D B ks C Γ k Γ' Φ' s b0 → Ty.LeQ D.core Γ' Φ' b0 b → Ty.AnnotationR D.core ks C Γ' b →
      SpreadTy D B ks C Γ t ds k Γ' Φ' [] s [] b e
  | front {s x xs r e' b e} :
      ValsTel D B ks C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [s, .list (x :: xs)]) (Tel.shiftV k 0 t) r e' →
      Ty.LeQ D.core Γ' Φ' r b → Eff.Covers Γ' Φ' e e' → Ty.AnnotationR D.core ks C Γ' b →
      SpreadTy D B ks C Γ t ds k Γ' Φ' [] s (x :: xs) b e
  | back {y ys s r e' b e} :
      ValsTel D B ks C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), s]) (Tel.shiftV k 0 t) r e' →
      Ty.LeQ D.core Γ' Φ' r b → Eff.Covers Γ' Φ' e e' → Ty.AnnotationR D.core ks C Γ' b →
      SpreadTy D B ks C Γ t ds k Γ' Φ' (y :: ys) s [] b e
  | middle {y ys s x xs r1 e1 r2 e2 b e} :
      ValsTel D B ks C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), s]) (Tel.shiftV k 0 t)
        r1 e1 →
      Ordinary r1 → Ty.AnnotationR D.core ks C Γ' r1 → Eff.Covers Γ' Φ' e e1 →
      ValsTel D B ks C Γ (k + 1) (Γ'.extend r1) (Φ'.map Pred.lift)
        (ds.map (fun d => d.toVal.rename (· + (k + 1))) ++ [.var 0, .list (Val.renameList (· + 1) (x :: xs))])
        (Tel.shiftV (k + 1) 0 t) r2 e2 →
      Ty.LeQ D.core (Γ'.extend r1) (Φ'.map Pred.lift) r2 (b.shiftV 1 0) →
      Eff.Covers (Γ'.extend r1) (Φ'.map Pred.lift) (Eff.shiftV 1 0 e) e2 → Ty.AnnotationR D.core ks C Γ' b →
      SpreadTy D B ks C Γ t ds k Γ' Φ' (y :: ys) s (x :: xs) b e

/-- 01-12「String interpolation」の連結。左の値と、depth 個の中間の束縛の下へ移した右の値を、文字列の連結の組み込みの関数で
左から結ぶ。最後の連結だけを束縛しない。 -/
inductive JoinTy (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (tadd : Tel) :
    Nat → Ctx → List Pred → Nat → Val → List Val → Eff → Prop
  | last {k Γ' Φ' depth left right r e' e} :
      ValsTel D B ks C Γ0 k Γ' Φ' [left, right.rename (· + depth)] (Tel.shiftV k 0 tadd) r e' →
      Ty.LeQ D.core Γ' Φ' r (.base .string) → Eff.Covers Γ' Φ' e e' →
      JoinTy D B ks C Γ0 tadd k Γ' Φ' depth left [right] e
  | step {k Γ' Φ' depth left right x xs r e' e} :
      ValsTel D B ks C Γ0 k Γ' Φ' [left, right.rename (· + depth)] (Tel.shiftV k 0 tadd) r e' →
      Ordinary r → Ty.AnnotationR D.core ks C Γ' r → Eff.Covers Γ' Φ' e e' →
      JoinTy D B ks C Γ0 tadd (k + 1) (Γ'.extend r) (Φ'.map Pred.lift) (depth + 1) (.var 0) (x :: xs) (Eff.shiftV 1 0 e) →
      JoinTy D B ks C Γ0 tadd k Γ' Φ' depth left (right :: x :: xs) e

/-- 補間の部分の連結。部分が無ければ空の文字列、一つならその値、二つ以上なら連結の組み込みの関数で結ぶ。 -/
inductive JoinPartsTy (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (Q : NoFailCtx) (C : TypeCtx) (Γ0 : Ctx) (opPrim : OpPrim) :
    Nat → Ctx → List Pred → List Val → Eff → Prop
  | empty {k Γ' Φ' e} : JoinPartsTy D B ks Q C Γ0 opPrim k Γ' Φ' [] e
  | single {k Γ' Φ' v b0 e} : ArgVal D B ks C Γ0 k Γ' Φ' v b0 → Ty.LeQ D.core Γ' Φ' b0 (.base .string) →
      JoinPartsTy D B ks Q C Γ0 opPrim k Γ' Φ' [v] e
  | many {k Γ' Φ' v x xs b tadd e} : opPrim (.binary .add) (.base .string) = some (b, []) →
      CallHeadTy D B ks Q C Γ0 (.primName b [] [] []) tadd [] →
      JoinTy D B ks C Γ0 tadd k Γ' Φ' 0 v (x :: xs) e →
      JoinPartsTy D B ks Q C Γ0 opPrim k Γ' Φ' (v :: x :: xs) e

/-- 01-12「String interpolation」の部分の型付け。式の値は束縛済みで、変換の頭 fs を元の文脈 Γ0 で型付ける。変換の結果を一つずつ
束縛し、集めた部分 acc を最後に連結する。 -/
inductive InterpTy (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (Q : NoFailCtx) (C : TypeCtx) (Γ0 : Ctx) (opPrim : OpPrim) :
    Nat → Ctx → List Pred → List InterpPart → List Val → Exprs → List Val → Eff → Prop
  | done {k Γ' Φ' vs fs acc e} : JoinPartsTy D B ks Q C Γ0 opPrim k Γ' Φ' acc e →
      InterpTy D B ks Q C Γ0 opPrim k Γ' Φ' [] vs fs acc e
  | text {k Γ' Φ' s ps vs fs acc e} :
      InterpTy D B ks Q C Γ0 opPrim k Γ' Φ' ps vs fs (if s = "" then acc else acc ++ [.const (.string s)]) e →
      InterpTy D B ks Q C Γ0 opPrim k Γ' Φ' (.text s :: ps) vs fs acc e
  | stringExpr {k Γ' Φ' ps v vs fs acc e} :
      InterpTy D B ks Q C Γ0 opPrim k Γ' Φ' ps vs fs (acc ++ [v]) e →
      InterpTy D B ks Q C Γ0 opPrim k Γ' Φ' (.stringExpr :: ps) (v :: vs) fs acc e
  | converted {k Γ' Φ' c ps v vs f fs acc t ds r e' e} :
      CallHeadTy D B ks Q C Γ0 f t ds →
      ValsTel D B ks C Γ0 k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [v]) (Tel.shiftV k 0 t) r e' →
      Ordinary r → Ty.AnnotationR D.core ks C Γ' r → Eff.Covers Γ' Φ' e e' →
      InterpTy D B ks Q C Γ0 opPrim (k + 1) (Γ'.extend r) (Φ'.map Pred.lift) ps (Val.renameList (· + 1) vs) fs
        (Val.renameList (· + 1) acc ++ [.var 0]) (Eff.shiftV 1 0 e) →
      InterpTy D B ks Q C Γ0 opPrim k Γ' Φ' (.converted c :: ps) (v :: vs) (.cons f fs) acc e
  | formatted {k Γ' Φ' c spec ps v vs f fs acc t ds r e' e} :
      CallHeadTy D B ks Q C Γ0 f t ds →
      ValsTel D B ks C Γ0 k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ v :: spec.arguments) (Tel.shiftV k 0 t)
        r e' →
      Ordinary r → Ty.AnnotationR D.core ks C Γ' r → Eff.Covers Γ' Φ' e e' →
      InterpTy D B ks Q C Γ0 opPrim (k + 1) (Γ'.extend r) (Φ'.map Pred.lift) ps (Val.renameList (· + 1) vs) fs
        (Val.renameList (· + 1) acc ++ [.var 0]) (Eff.shiftV 1 0 e) →
      InterpTy D B ks Q C Γ0 opPrim k Γ' Φ' (.formatted c spec :: ps) (v :: vs) (.cons f fs) acc e

-- 同じ文脈を使う既存規則でも、範囲文脈を固定パラメータへ戻さない。
set_option inductive.autoPromoteIndices false in
mutual
  inductive HasTypeQ (D : Declarations) (B : Builtins) :
      (ks : List Scope.Domain.Kind) → (opPrim : OpPrim) → (Q : NoFailCtx) →
      BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Position → Expr → Ty → Eff → Prop
    /-- 専用位置は通常値の環境から読まず、通常引数の効果だけを残す。 -/
    | E_BuilderOp {ks opPrim Q Δ C Γ Φ R p op i args kind as ε} :
        Δ[i]? = some (some kind) → Ty.AnnotationR D.core ks C Γ kind.contents →
        TypeArgsKinded D.core C [kind.contents] [.value] →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ) (boundVars as.length)
          (op.parameters (renameKind (· + as.length) kind)) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.builderOp op i args kind) (op.resultType kind) ε
    /-- 01-12「Names and literals」: 局所の束縛の名前 x。 -/
    | E_Local {ks opPrim Q Δ C Γ Φ R p i a} :
        Γ[i]? = some (some a) → Ordinary a →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.local i) a Eff.empty
    /-- 01-06「Constant types (first release)」: 局所の値をすべて隠した同じ長さの文脈で本体を型付ける。 -/
    | E_Const {ks opPrim Q Δ C Γ Φ R p a body} :
        HasTypeQ D B ks opPrim Q [] C (Γ.map fun _ => none) [] R .other body a Eff.empty →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.constE a body) a Eff.empty
    /-- 01-12「Names and literals」: トップレベルの関数 f。辞書の引数を持たない関数に限る。 -/
    | E_Fun {ks opPrim Q Δ C Γ Φ R p f ts es rs t} :
        CallHeadTy D B ks Q C Γ (.funName f ts es rs) t [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.funName f ts es rs) (.dependentFn t) Eff.empty
    /-- 01-12「Type classes」の表の第 4 行: return λ(ȳ:Ā). f[T̄; Ē](Ū, ȳ)。Ā は値の引数だけ。
    仮引数の列 ps は依存列として読み（i 番目の型は先行する i 個の仮引数の下）、外側の文脈へ戻した列
    `outerParams ps 0` で型付ける。この規則は、先行する仮引数を参照しない列に適用する。
    呼び出しの頭としては仮引数の列を使わない（E_CallDirect）。同表第 2 行と操作の行も同じである。 -/
    | E_FunDicts {ks opPrim Q Δ C Γ Φ R p f ts es ds names ps rt et rs t r ε r' e'} :
        CallHeadTy D B ks Q C Γ (.funDicts f ts es ds names ps rt et rs) t ds →
        NamesWF names (outerParams ps 0) → Ty.AnnotationR D.core ks C Γ (.fn names (outerParams ps 0) r ε) →
        ValsTel D B ks C (hideConts Γ) (outerParams ps 0).length (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ)
          (ds.map (fun d => d.toVal.rename (· + (outerParams ps 0).length)) ++ boundVars (outerParams ps 0).length)
          (Tel.shiftV (outerParams ps 0).length 0 t) r' e' →
        Ty.LeQ D.core (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ) r' (r.shiftV (outerParams ps 0).length 0) →
        Eff.Covers (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ) (Eff.shiftV (outerParams ps 0).length 0 ε) e' →
        paramsIndependent ps 0 = true →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.funDicts f ts es ds names ps rt et rs) (.fn names (outerParams ps 0) r ε) Eff.empty
    /-- 同表第 2 行: return λ(ȳ:Ā). V.m[S̄; Ē](Ū, ȳ)。 -/
    | E_MethName {ks opPrim Q Δ C Γ Φ R p d m ss es us names ps rt et xs t r ε r' e'} :
        CallHeadTy D B ks Q C Γ (.methName d m ss es us names ps rt et xs) t us →
        NamesWF names (outerParams ps 0) → Ty.AnnotationR D.core ks C Γ (.fn names (outerParams ps 0) r ε) →
        ValsTel D B ks C (hideConts Γ) (outerParams ps 0).length (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ)
          (us.map (fun u => u.toVal.rename (· + (outerParams ps 0).length)) ++ boundVars (outerParams ps 0).length)
          (Tel.shiftV (outerParams ps 0).length 0 t) r' e' →
        Ty.LeQ D.core (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ) r' (r.shiftV (outerParams ps 0).length 0) →
        Eff.Covers (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ) (Eff.shiftV (outerParams ps 0).length 0 ε) e' →
        paramsIndependent ps 0 = true →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.methName d m ss es us names ps rt et xs) (.fn names (outerParams ps 0) r ε) Eff.empty
    /-- 01-12「Names and literals」: prelude の関数 M.g。型検査器が選んだ範囲の列で具体化する。 -/
    | E_Prim {ks opPrim Q Δ C Γ Φ R p b ts es rs t} :
        CallHeadTy D B ks Q C Γ (.primName b ts es rs) t [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.primName b ts es rs) (.dependentFn t) Eff.empty
    /-- 01-12「Handlers」: 標準 Fail.raise。 -/
    | E_Raise {ks opPrim Q Δ C Γ Φ R p t e} :
        Ty.AnnotationR D.core ks C Γ (.fn ["error"] [e] t (Eff.singleFail e)) →
        Ordinary t → Ordinary e → t.HasKind D.core (TypeCtx.kinds C) .value →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.raise t e) (.fn ["error"] [e] t (Eff.singleFail e)) Eff.empty
    /-- 型付け後の非再開の一節。C-Handle-Fail の写し。 -/
    | E_HandleFail {ks opPrim Q Δ C Γ Φ R p E t body clause eb rest ec} :
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R .other body t eb →
        Eff.Sub eb (Eff.union (Eff.singleFail E) rest) → NoFail Q rest →
        Ty.AnnotationR D.core ks C Γ E → Ty.AnnotationR D.core ks C Γ t → RowAnnotations D.core ks C Γ [ec] →
        HasBlockQ D B ks opPrim Q [] (TypeCtx.valueParam :: C) (failureContext Γ E) (liftMany 2 Φ)
          (R.map (fun r => (shiftTypes 1 0 r).shiftV 2 0)) .other clause
          ((shiftTypes 1 0 t).shiftV 2 0) ((shiftRowsTypes 1 0 ec).shiftV 2 0) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.handleFail E t body clause) t (Eff.union rest ec)
    /-- 01-12「Handlers」: 操作を値として使う。 -/
    | E_Op {ks opPrim Q Δ C Γ Φ R p o ts xs t} :
        CallHeadTy D B ks Q C Γ (.opName o ts xs) t [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.opName o ts xs) (.dependentFn t) Eff.empty
    /-- 01-12「Formalized operation constraints and clause dictionaries」: 辞書を値の作成時に捕え、公開の引数だけをラムダで受ける。 -/
    | E_OpDicts {ks opPrim Q Δ C Γ Φ R p o ts ds names ps rt et xs t r ε r' e'} :
        CallHeadTy D B ks Q C Γ (.opDicts o ts ds names ps rt et xs) t ds →
        NamesWF names (outerParams ps 0) → Ty.AnnotationR D.core ks C Γ (.fn names (outerParams ps 0) r ε) →
        ValsTel D B ks C (hideConts Γ) (outerParams ps 0).length (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ)
          (ds.map (fun d => d.toVal.rename (· + (outerParams ps 0).length)) ++ boundVars (outerParams ps 0).length)
          (Tel.shiftV (outerParams ps 0).length 0 t) r' e' →
        Ty.LeQ D.core (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ) r' (r.shiftV (outerParams ps 0).length 0) →
        Eff.Covers (bindParams (hideConts Γ) (outerParams ps 0)) (liftMany (outerParams ps 0).length Φ) (Eff.shiftV (outerParams ps 0).length 0 ε) e' →
        paramsIndependent ps 0 = true →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.opDicts o ts ds names ps rt et xs) (.fn names (outerParams ps 0) r ε) Eff.empty
    /-- 01-12「Type classes」の表の第 4 行・第 2 行と操作の行のうち、先行する仮引数を参照する列の値化:
    return λ(ȳ:Ā). h(Ū, ȳ)。仮引数の列 ps を依存列のまま束縛し、結果の型 ret と潜在効果 eff を全ての仮引数の下で読む
    依存する関数型で型付ける。頭 h は呼び出しの頭の型付け（CallHeadTy）が辞書 Ū とともに定める。 -/
    | E_DictValueDep {ks opPrim Q Δ C Γ Φ R p e names ps ret eff t ds r' e'} :
        dictValueSig e = some (names, ps, ret, eff) → CallHeadTy D B ks Q C Γ e t ds →
        NamesWF names ps → paramsIndependent ps 0 = false →
        Ty.AnnotationR D.core ks C Γ (.dependentFn (signatureTel names ps ret eff)) →
        Ty.AnnotationR D.core ks C ((hideConts Γ).extendMany ps) ret →
        ValsTel D B ks C Γ ps.length ((hideConts Γ).extendMany ps) (liftMany ps.length Φ)
          (ds.map (fun d => d.toVal.rename (· + ps.length)) ++ boundVars ps.length)
          (Tel.shiftV ps.length 0 t) r' e' →
        Ty.LeQ D.core ((hideConts Γ).extendMany ps) (liftMany ps.length Φ) r' ret →
        Eff.Covers ((hideConts Γ).extendMany ps) (liftMany ps.length Φ) eff e' →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e (.dependentFn (signatureTel names ps ret eff)) Eff.empty
    /-- 01-12「Core calculus formalization with refinements」: 外部関数を値として使う。 -/
    | E_ExternalName {ks opPrim Q Δ C Γ Φ R p f d ts} :
        D.core.externalFunction f = some d → d.parameters.RangesScoped 0 → ExternalAdmits D.core B ks C d ts →
        Signature D.core ks C Γ d.parameters d.kinds ts [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.externalName f ts)
          (.dependentFn (instantiatedTel d.parameters ts [])) Eff.empty
    /-- 01-12「Names and literals」: 引数のない構成子。 -/
    | E_NullCon {ks opPrim Q Δ C Γ Φ R p c cd ts} :
        D.cons c = some cd → ts.length = cd.ntys → cd.args = [] →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) →
        Ty.AnnotationR D.core ks C Γ (.data cd.data ts) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.nullCon c ts) (.data cd.data ts) Eff.empty
    /-- 01-12「Names and literals」: 引数を持つ構成子を値として使う。 -/
    | E_ConValue {ks opPrim Q Δ C Γ Φ R p c cd ts names ps} :
        D.cons c = some cd → ts.length = cd.ntys →
        names = D.constructorNames c cd → NamesWF names ps →
        ps = cd.args.map (Ty.subst ts []) → ps ≠ [] →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) → (∀ t ∈ cd.args, t.RangesScoped 0) →
        Ty.AnnotationR D.core ks C Γ (.fn names ps (.data cd.data ts) Eff.empty) →
        ValsTys D B ks C Γ ps.length (bindParams (hideConts Γ) ps) (liftMany ps.length Φ) (boundVars ps.length)
          (cd.args.map (Ty.subst (shiftTs ps.length ts) [])) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.conValue c ts names ps)
          (.fn names ps (.data cd.data ts) Eff.empty) Eff.empty
    /-- 篩の導入: 脱糖が値をそのまま返す式は、その値の項について篩が事実から導けるとき篩付きの型を持つ
    （核の V-Refine）。 -/
    | E_Refine {ks opPrim Q Δ C Γ Φ R p e a q v t s ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a ε → e.valueOf? = some v → v.toTerm? = some t → a.HasSort s →
        Pred.Sorted Γ (some a) q → Pred.WF (Γ.length + 1) q → Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (q.open t) →
        Ty.AnnotationR D.core ks C Γ a → Pred.Declared D.core C Γ (some a) q →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e (.refined a q) ε
    /-- 01-12「Names and literals」: リテラル。値域は核の定数の適格性で検査する。 -/
    | E_Literal {ks opPrim Q Δ C Γ Φ R p l} :
        ConstOK B l.toConst →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.literal l) l.toConst.type Eff.empty
    | E_NegInt {ks opPrim Q Δ C Γ Φ R p n} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.negInt n) (.base .integer) Eff.empty
    | E_NegFloat {ks opPrim Q Δ C Γ Φ R p x} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.negFloat x) (.base .float) Eff.empty
    | E_NegDecimal {ks opPrim Q Δ C Γ Φ R p n scale} :
        ConstOK B (.decimal (-n) scale) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.negDecimal n scale) (.base .decimal) Eff.empty
    | E_NegInteger8 {ks opPrim Q Δ C Γ Φ R p n} : ConstOK B (.integer8 (-Int.ofNat n)) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.negInteger8 n) (.base .integer8) Eff.empty
    | E_NegInteger16 {ks opPrim Q Δ C Γ Φ R p n} : ConstOK B (.integer16 (-Int.ofNat n)) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.negInteger16 n) (.base .integer16) Eff.empty
    | E_NegInteger32 {ks opPrim Q Δ C Γ Φ R p n} : ConstOK B (.integer32 (-Int.ofNat n)) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.negInteger32 n) (.base .integer32) Eff.empty
    | E_NegFloat32 {ks opPrim Q Δ C Γ Φ R p bits} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.negFloat32 bits) (.base .float32) Eff.empty
    | E_Unit {ks opPrim Q Δ C Γ Φ R p} : HasTypeQ D B ks opPrim Q Δ C Γ Φ R p .unit (.base .unit) Eff.empty
    | E_Block {ks opPrim Q Δ C Γ Φ R p body a ε} :
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p body a ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.block body) a ε
    | E_Paren {ks opPrim Q Δ C Γ Φ R p e a ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a ε → HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.paren e) a ε
    /-- 01-05「Records (first release)」: 評価は書いた順、型は各宣言の位置。位置の列は全ての欄をちょうど一度書き、値と
    同じ数である（`RecordBuildPositionsOk`）。 -/
    | E_Record {ks opPrim Q Δ C Γ Φ R p c cd ts positions args as ε} :
        D.cons c = some cd → ts.length = cd.ntys →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) → (∀ t ∈ cd.args, t.RangesScoped 0) →
        Ty.AnnotationR D.core ks C Γ (.data cd.data ts) →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ)
          (recordFields positions.length positions (boundVars as.length) (.const .unit))
          (cd.args.map (Ty.subst (shiftTs as.length ts) [])) →
        RecordBuildPositionsOk cd.args.length positions as.length →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.record c ts positions args) (.data cd.data ts) ε
    /-- 01-05「Records (first release)」: 型引数を base と共通にし、位置の列が空でなく、重複せず、範囲の中にあり、値と
    同じ数であることを求める（`RecordUpdatePositionsOk`）。 -/
    | E_RecordUpdate {ks opPrim Q Δ C Γ Φ R p c cd ts n positions base args as δ ε} : PatternRangesClosed D.core →
        D.cons c = some cd → ts.length = cd.ntys → n = cd.args.length → RecordUpdatePositionsOk n positions as.length →
        Ty.AnnotationR D.core ks C Γ (.data cd.data ts) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other base (.data cd.data ts) ε →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        AltsTy D.core [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
          ((Ty.data cd.data ts).shiftV (as.length + 1) 0) δ →
        ValsTys D B ks C (bindParams (bindParams Γ (.data cd.data ts :: as)) δ) 0
          (bindParams (bindParams Γ (.data cd.data ts :: as)) δ)
          (liftMany δ.length (liftMany (as.length + 1) Φ))
          (recordUpdateValues c n positions (boundVars as.length))
          (cd.args.map (Ty.subst (shiftTs (as.length + 1 + δ.length) ts) [])) →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) →
        Exhaustive D.core (.data cd.data ts) [recordUpdatePattern c n positions] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.recordUpdate c ts n positions base args) (.data cd.data ts) ε
    /-- 01-05「Records (first release)」の欄の依存: 欄の篩を record 全体の篩へ写した型で構築する。束縛した欄の値から作る
    構成子の項について全体の篩が導けることを求める。 -/
    | E_RecordRefined {ks opPrim Q Δ C Γ Φ R p c cd rd ts positions args as ε} :
        D.records c = some rd → D.cons c = some cd → ts.length = cd.ntys →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) → (∀ t ∈ cd.args, t.RangesScoped 0) →
        Ty.AnnotationR D.core ks C Γ (.refined (.data cd.data ts) (rd.refinement c)) →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ)
          (recordFields positions.length positions (boundVars as.length) (.const .unit))
          (cd.args.map (Ty.subst (shiftTs as.length ts) [])) →
        Entails [] .empty (bindParams Γ as).sortTable ((bindParams Γ as).facts ++ liftMany as.length Φ)
          ((liftRef as.length (rd.refinement c)).open
            (.dataValue c (Val.toTermSlots (recordFields positions.length positions (boundVars as.length) (.const .unit))))) →
        RecordBuildPositionsOk cd.args.length positions as.length →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.record c ts positions args) (.refined (.data cd.data ts) (rd.refinement c)) ε
    /-- 同じ欄の依存を持つ record の更新。書き換えた後の構成子の項について全体の篩が導けることを求める。 -/
    | E_RecordUpdateRefined {ks opPrim Q Δ C Γ Φ R p c cd rd ts n positions base args as δ ε} : PatternRangesClosed D.core →
        D.records c = some rd → D.cons c = some cd → ts.length = cd.ntys → n = cd.args.length →
        RecordUpdatePositionsOk n positions as.length →
        Ty.AnnotationR D.core ks C Γ (.refined (.data cd.data ts) (rd.refinement c)) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other base (.data cd.data ts) ε →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        AltsTy D.core [⟨recordUpdatePattern c n positions, List.range (recordUpdatePattern c n positions).binders⟩]
          ((Ty.data cd.data ts).shiftV (as.length + 1) 0) δ →
        ValsTys D B ks C (bindParams (bindParams Γ (.data cd.data ts :: as)) δ) 0
          (bindParams (bindParams Γ (.data cd.data ts :: as)) δ)
          (liftMany δ.length (liftMany (as.length + 1) Φ))
          (recordUpdateValues c n positions (boundVars as.length))
          (cd.args.map (Ty.subst (shiftTs (as.length + 1 + δ.length) ts) [])) →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) →
        Exhaustive D.core (.data cd.data ts) [recordUpdatePattern c n positions] →
        Entails [] .empty (bindParams (bindParams Γ (.data cd.data ts :: as)) δ).sortTable ((bindParams (bindParams Γ (.data cd.data ts :: as)) δ).facts ++
            liftMany δ.length (liftMany (as.length + 1) Φ))
          ((liftRef (as.length + 1 + δ.length) (rd.refinement c)).open
            (.dataValue c (Val.toTermSlots (recordUpdateValues c n positions (boundVars as.length))))) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.recordUpdate c ts n positions base args)
          (.refined (.data cd.data ts) (rd.refinement c)) ε
    /-- 01-12「Calls」: 構成子の呼び出し。 -/
    | E_ConCall {ks opPrim Q Δ C Γ Φ R p c cd ts args as ε} :
        D.cons c = some cd → ts.length = cd.ntys →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) → (∀ t ∈ cd.args, t.RangesScoped 0) →
        Ty.AnnotationR D.core ks C Γ (.data cd.data ts) →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ) (boundVars as.length)
          (cd.args.map (Ty.subst (shiftTs as.length ts) [])) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.conCall c ts args) (.data cd.data ts) ε
    /-- 01-12「Calls」: 直接の頭の呼び出し。非値の引数だけを書いた順に束縛し、元の値と参照を宣言の位置順に渡す。 -/
    | E_CallDirect {ks opPrim Q Δ C Γ Φ R p f labels positions args t ds as r e b ε} :
        CallHeadTy D B ks Q C Γ f t ds →
        callValues? f args = none → args.length = positions.length →
        CallOk ((t.names).drop ds.length) (telBinders t - ds.length) false labels positions →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args.evaluated as ε →
        ValsTel D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ)
          (ds.map (fun d => d.toVal.rename (· + as.length)) ++
            recordFields positions.length positions (argValues as.length args.argPlan) (.const .unit))
          (Tel.shiftV as.length 0 t) r e →
        Ty.LeQ D.core (bindParams Γ as) (liftMany as.length Φ) r (b.shiftV as.length 0) →
        Eff.Covers (bindParams Γ as) (liftMany as.length Φ) (Eff.shiftV as.length 0 ε) e →
        Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.call f labels positions args) b ε
    /-- 全引数が値の直接の頭は、元の値で依存列を具体化し、束縛を増やさない。 -/
    | E_CallDirectValues {ks opPrim Q Δ C Γ Φ R p f labels positions args t ds vs r e b ε} :
        CallHeadTy D B ks Q C Γ f t ds →
        callValues? f args = some vs → vs.length = positions.length →
        CallOk (t.names.drop ds.length) (telBinders t - ds.length) false labels positions →
        ValsTel D B ks C Γ 0 Γ Φ
          (DictEv.toValList ds ++ recordFields positions.length positions vs (.const .unit)) t r e →
        Ty.LeQ D.core Γ Φ r b → Eff.Covers Γ Φ ε e →
        Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.call f labels positions args) b ε
    /-- 値として観測できる判定の引数を、元の値の文脈のまま内部の組込みへ渡す。穴のない形は内部の呼出しの符号化である。 -/
    | E_PredicateCall {ks opPrim Q Δ C Γ Φ R p name ts es xs target v t r ec b ε} :
        CallHeadTy D B ks Q C Γ (.primName name ts es xs) t [] →
        target.valueOf? = some v →
        ValsTel D B ks C Γ 0 Γ Φ [v] t r ec →
        Ty.LeQ D.core Γ Φ r b → Eff.Covers Γ Φ ε ec → Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p
          (.partialCall (.primName name ts es xs) [] (.expr none 0 target .nil) b ε) b ε
    /-- 欄の判定の内部呼出し。元の取り出しの式を同じ契約で検査し、実行時には受け手の値を内部行へ直接渡す。 -/
    | E_PredicateProject {ks opPrim Q Δ C Γ Φ R p name ts es xs root v source input t r ec b ε} :
        CallHeadTy D B ks Q C Γ (.primName name ts es xs) t [] →
        root.valueOf? = some v →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other source input Eff.empty →
        ValsTel D B ks C Γ 0 Γ Φ [v] t r ec →
        Ty.LeQ D.core Γ Φ r b → Eff.Covers Γ Φ ε ec → Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p
          (.partialCall (.primName name ts es xs) [] (.expr none 0 root (.expr none 1 source .nil)) b ε) b ε
    /-- 01-12「Core calculus formalization with refinements」: 外部関数の直接の呼出し。非値の引数だけを書いた順に束縛し、宣言の位置順に渡す。 -/
    | E_CallExternal {ks opPrim Q Δ C Γ Φ R p f d ts labels positions args as r e b ε} :
        D.core.externalFunction f = some d → d.parameters.RangesScoped 0 → ExternalAdmits D.core B ks C d ts →
        callValues? (.externalName f ts) args = none → args.length = positions.length →
        CallOk (d.parameters.names) (telBinders d.parameters) false labels positions →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args.evaluated as ε →
        ValsTel D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ)
          (recordFields positions.length positions (argValues as.length args.argPlan) (.const .unit))
          (Tel.bind (typeEnv ts) d.parameters) r e →
        Ty.LeQ D.core (bindParams Γ as) (liftMany as.length Φ) r (b.shiftV as.length 0) →
        Eff.Covers (bindParams Γ as) (liftMany as.length Φ) (Eff.shiftV as.length 0 ε) e →
        Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.call (.externalName f ts) labels positions args) b ε
    /-- 外部の全値の呼び出し。許容条件を保ち、元の実値で依存列を具体化する。 -/
    | E_CallExternalValues {ks opPrim Q Δ C Γ Φ R p f d ts labels positions args vs r e b ε} :
        D.core.externalFunction f = some d → d.parameters.RangesScoped 0 → ExternalAdmits D.core B ks C d ts →
        callValues? (.externalName f ts) args = some vs → vs.length = positions.length →
        CallOk d.parameters.names (telBinders d.parameters) false labels positions →
        ValsTel D B ks C Γ 0 Γ Φ
          (recordFields positions.length positions vs (.const .unit))
          (Tel.bind (typeEnv ts) d.parameters) r e →
        Ty.LeQ D.core Γ Φ r b → Eff.Covers Γ Φ ε e → Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.call (.externalName f ts) labels positions args) b ε
    /-- 01-12「Calls」: そのほかの呼び出し。呼ぶ値を先に束縛する。 -/
    | E_Call {ks opPrim Q Δ C Γ Φ R p f labels positions args t as r e b ε} :
        directCallee f = none →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other f (.dependentFn t) ε →
        CallOk t.names (telBinders t) false labels positions →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        ValsTel D B ks C Γ (as.length + 1) (bindParams Γ (.dependentFn t :: as)) (liftMany (as.length + 1) Φ)
          (recordFields as.length positions (boundVars as.length) (.const .unit))
          (Tel.shiftV (as.length + 1) 0 t) r e →
        Ty.LeQ D.core (bindParams Γ (.dependentFn t :: as)) (liftMany (as.length + 1) Φ) r
          (b.shiftV (as.length + 1) 0) →
        Eff.Covers (bindParams Γ (.dependentFn t :: as)) (liftMany (as.length + 1) Φ)
          (Eff.shiftV (as.length + 1) 0 ε) e →
        Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.call f labels positions args) b ε
    /-- 01-02「Pipes」: 左辺を先に束縛し、構成子の最初の欄に渡す。 -/
    | E_PipeConCall {ks opPrim Q Δ C Γ Φ R p lhs c cd ts args tl as ε} :
        D.cons c = some cd → ts.length = cd.ntys →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) → (∀ t ∈ cd.args, t.RangesScoped 0) →
        Ty.AnnotationR D.core ks C Γ (.data cd.data ts) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs tl ε →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        ValsTys D B ks C Γ (as.length + 1) (bindParams Γ (tl :: as)) (liftMany (as.length + 1) Φ)
          (.var as.length :: boundVars as.length) (cd.args.map (Ty.subst (shiftTs (as.length + 1) ts) [])) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.pipe lhs (.conCall c ts args)) (.data cd.data ts) ε
    /-- 同規則の裸の構成子名: 左辺を一引数の構成子に渡す。 -/
    | E_PipeConValue {ks opPrim Q Δ C Γ Φ R p lhs c cd ts names ps tl ε} :
        D.cons c = some cd → ts.length = cd.ntys →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) → (∀ t ∈ cd.args, t.RangesScoped 0) →
        Ty.AnnotationR D.core ks C Γ (.data cd.data ts) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs tl ε →
        ValsTys D B ks C Γ 1 (bindParams Γ [tl]) (liftMany 1 Φ) [.var 0] (cd.args.map (Ty.subst (shiftTs 1 ts) [])) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.pipe lhs (.conValue c ts names ps)) (.data cd.data ts) ε
    /-- 同規則の直接の頭の呼出し。左辺を位置 0 に挿入し、残る引数を書いた順に束縛する。 -/
    | E_PipeCallDirect {ks opPrim Q Δ C Γ Φ R p lhs f labels positions args tl t ds as r e b ε} :
        CallHeadTy D B ks Q C Γ f t ds →
        CallOk ((t.names).drop ds.length) (telBinders t - ds.length) true labels positions →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs tl ε →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        ValsTel D B ks C Γ (as.length + 1) (bindParams Γ (tl :: as)) (liftMany (as.length + 1) Φ)
          (ds.map (fun d => d.toVal.rename (· + (as.length + 1))) ++
            recordFields (as.length + 1) (0 :: positions) (.var as.length :: boundVars as.length) (.const .unit))
          (Tel.shiftV (as.length + 1) 0 t) r e →
        Ty.LeQ D.core (bindParams Γ (tl :: as)) (liftMany (as.length + 1) Φ) r (b.shiftV (as.length + 1) 0) →
        Eff.Covers (bindParams Γ (tl :: as)) (liftMany (as.length + 1) Φ) (Eff.shiftV (as.length + 1) 0 ε) e →
        Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.pipe lhs (.call f labels positions args)) b ε
    /-- 同規則のそのほかの呼出し。左辺、呼ぶ値、引数の順に束縛する。 -/
    | E_PipeCall {ks opPrim Q Δ C Γ Φ R p lhs f labels positions args tl t as r e b ε} :
        directCallee f = none →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs tl ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other f (.dependentFn t) ε →
        CallOk t.names (telBinders t) true labels positions →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R args as ε →
        ValsTel D B ks C Γ (as.length + 2) (bindParams Γ (tl :: .dependentFn t :: as)) (liftMany (as.length + 2) Φ)
          (recordFields (as.length + 1) (0 :: positions) (.var (as.length + 1) :: boundVars as.length) (.const .unit))
          (Tel.shiftV (as.length + 2) 0 t) r e →
        Ty.LeQ D.core (bindParams Γ (tl :: .dependentFn t :: as)) (liftMany (as.length + 2) Φ) r
          (b.shiftV (as.length + 2) 0) →
        Eff.Covers (bindParams Γ (tl :: .dependentFn t :: as)) (liftMany (as.length + 2) Φ)
          (Eff.shiftV (as.length + 2) 0 ε) e →
        Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.pipe lhs (.call f labels positions args)) b ε
    /-- 同規則 2 の直接の頭: 左辺だけを渡す。 -/
    | E_PipeApplyDirect {ks opPrim Q Δ C Γ Φ R p lhs rhs tl t ds r e b ε} :
        rhs.PipeValue → CallHeadTy D B ks Q C Γ rhs t ds →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs tl ε →
        ValsTel D B ks C Γ 1 (bindParams Γ [tl]) (liftMany 1 Φ)
          (ds.map (fun d => d.toVal.rename (· + 1)) ++ [.var 0]) (Tel.shiftV 1 0 t) r e →
        Ty.LeQ D.core (bindParams Γ [tl]) (liftMany 1 Φ) r (b.shiftV 1 0) →
        Eff.Covers (bindParams Γ [tl]) (liftMany 1 Φ) (Eff.shiftV 1 0 ε) e →
        Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.pipe lhs rhs) b ε
    /-- 同規則 2: 呼ぶ値を左辺の後に束縛して、左辺だけを渡す。 -/
    | E_PipeApply {ks opPrim Q Δ C Γ Φ R p lhs rhs tl t r e b ε} :
        rhs.PipeValue → directCallee rhs = none →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs tl ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other rhs (.dependentFn t) ε →
        ValsTel D B ks C Γ 2 (bindParams Γ [tl, .dependentFn t]) (liftMany 2 Φ) [.var 1] (Tel.shiftV 2 0 t) r e →
        Ty.LeQ D.core (bindParams Γ [tl, .dependentFn t]) (liftMany 2 Φ) r (b.shiftV 2 0) →
        Eff.Covers (bindParams Γ [tl, .dependentFn t]) (liftMany 2 Φ) (Eff.shiftV 2 0 ε) e →
        Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.pipe lhs rhs) b ε
    /-- 01-12「Desugaring from the surface language」の前段: 直接の頭の部分適用 f(a1,…,_,…,an)。穴を引数とするラムダを作り、本体で固定の式を
    書いた順に束縛してから頭を宣言の位置順に呼ぶ。固定の式はラムダの本体の中で、継続を隠した元の文脈で型付ける。 -/
    | E_PartialCallDirect {ks opPrim Q Δ C Γ Φ R p f names args r ε t ds as r' e'} :
        args.holeTypes ≠ [] → CallHeadTy D B ks Q C Γ f t ds →
        CallOk ((t.names).drop ds.length) (telBinders t - ds.length) false args.labels args.positions →
        NamesWF (args.holeNames names) args.holeTypes →
        paramsIndependent args.holeTypes 0 = true →
        Ty.AnnotationR D.core ks C Γ (.fn (args.holeNames names) (outerParams args.holeTypes 0) r ε) →
        HasFixedQ D B ks opPrim Q [] C (hideConts Γ) Φ (some r) args as ε →
        ValsTel D B ks C Γ (args.holeTypes.length + as.length)
          (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany as.length (liftMany args.holeTypes.length Φ))
          (ds.map (fun d => d.toVal.rename (· + (args.holeTypes.length + as.length))) ++
            recordFields args.positions.length args.positions (args.argVals as.length) (.const .unit))
          (Tel.shiftV (args.holeTypes.length + as.length) 0 t) r' e' →
        Ty.LeQ D.core (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany as.length (liftMany args.holeTypes.length Φ)) r' (r.shiftV (args.holeTypes.length + as.length) 0) →
        Eff.Covers (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany as.length (liftMany args.holeTypes.length Φ))
          (Eff.shiftV (args.holeTypes.length + as.length) 0 ε) e' →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p
          (.partialCall f names args (r.shiftV args.holeTypes.length 0) (Eff.shiftV args.holeTypes.length 0 ε))
          (.fn (args.holeNames names) (outerParams args.holeTypes 0) r ε) Eff.empty
    /-- 同前段: 値の部分適用。呼ぶ値をラムダの本体で先に一度だけ評価する。 -/
    | E_PartialCall {ks opPrim Q Δ C Γ Φ R p f names args r ε t as r' e'} :
        directCallee f = none → args.holeTypes ≠ [] →
        HasTypeQ D B ks opPrim Q [] C (hideConts Γ) Φ (some r) .other f (.dependentFn t) ε →
        CallOk t.names (telBinders t) false args.labels args.positions →
        NamesWF (args.holeNames names) args.holeTypes →
        paramsIndependent args.holeTypes 0 = true →
        Ty.AnnotationR D.core ks C Γ (.fn (args.holeNames names) (outerParams args.holeTypes 0) r ε) →
        HasFixedQ D B ks opPrim Q [] C (hideConts Γ) Φ (some r) args as ε →
        ValsTel D B ks C Γ (args.holeTypes.length + (as.length + 1))
          (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0))
            ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ))
          (recordFields args.positions.length args.positions (args.argVals (as.length + 1)) (.const .unit))
          (Tel.shiftV (args.holeTypes.length + (as.length + 1)) 0 t) r' e' →
        Ty.LeQ D.core (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0))
            ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ)) r'
          (r.shiftV (args.holeTypes.length + (as.length + 1)) 0) →
        Eff.Covers (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0))
            ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ))
          (Eff.shiftV (args.holeTypes.length + (as.length + 1)) 0 ε) e' →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p
          (.partialCall f names args (r.shiftV args.holeTypes.length 0) (Eff.shiftV args.holeTypes.length 0 ε))
          (.fn (args.holeNames names) (outerParams args.holeTypes 0) r ε) Eff.empty
    /-- 同前段: 結果型か効果が穴の値を参照する直接の頭の部分適用。穴を引数とし、結果を穴の束縛の下で読む依存する
    ラムダを作る。固定の式は戻り値型を持たない継続を隠した元の文脈で型付け、その効果は結果の効果に被覆される。 -/
    | E_PartialCallDirectDep {ks opPrim Q Δ C Γ Φ R p f names args ret eff εf t ds as r' e'} :
        args.holeTypes ≠ [] → CallHeadTy D B ks Q C Γ f t ds →
        CallOk ((t.names).drop ds.length) (telBinders t - ds.length) false args.labels args.positions →
        NamesWF (args.holeNames names) args.holeTypes →
        lambdaIndependent args.holeTypes ret eff = false →
        Ty.AnnotationR D.core ks C Γ (.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff)) →
        Ty.AnnotationR D.core ks C ((hideConts Γ).extendMany args.holeTypes) ret →
        HasFixedQ D B ks opPrim Q [] C (hideConts Γ) Φ none args as εf →
        Eff.Covers ((hideConts Γ).extendMany args.holeTypes) (liftMany args.holeTypes.length Φ) eff
          (Eff.shiftV args.holeTypes.length 0 εf) →
        ValsTel D B ks C Γ (args.holeTypes.length + as.length)
          (bindParams ((hideConts Γ).extendMany args.holeTypes) (as.map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany as.length (liftMany args.holeTypes.length Φ))
          (ds.map (fun d => d.toVal.rename (· + (args.holeTypes.length + as.length))) ++
            recordFields args.positions.length args.positions (args.argVals as.length) (.const .unit))
          (Tel.shiftV (args.holeTypes.length + as.length) 0 t) r' e' →
        Ty.LeQ D.core (bindParams ((hideConts Γ).extendMany args.holeTypes) (as.map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany as.length (liftMany args.holeTypes.length Φ)) r' (ret.shiftV as.length 0) →
        Eff.Covers (bindParams ((hideConts Γ).extendMany args.holeTypes) (as.map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany as.length (liftMany args.holeTypes.length Φ)) (Eff.shiftV as.length 0 eff) e' →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.partialCall f names args ret eff)
          (.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff)) Eff.empty
    /-- 同前段: 結果型か効果が穴の値を参照する値の部分適用。 -/
    | E_PartialCallDep {ks opPrim Q Δ C Γ Φ R p f names args ret eff εf t as r' e'} :
        directCallee f = none → args.holeTypes ≠ [] →
        HasTypeQ D B ks opPrim Q [] C (hideConts Γ) Φ none .other f (.dependentFn t) εf →
        CallOk t.names (telBinders t) false args.labels args.positions →
        NamesWF (args.holeNames names) args.holeTypes →
        lambdaIndependent args.holeTypes ret eff = false →
        Ty.AnnotationR D.core ks C Γ (.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff)) →
        Ty.AnnotationR D.core ks C ((hideConts Γ).extendMany args.holeTypes) ret →
        HasFixedQ D B ks opPrim Q [] C (hideConts Γ) Φ none args as εf →
        Eff.Covers ((hideConts Γ).extendMany args.holeTypes) (liftMany args.holeTypes.length Φ) eff
          (Eff.shiftV args.holeTypes.length 0 εf) →
        ValsTel D B ks C Γ (args.holeTypes.length + (as.length + 1))
          (bindParams ((hideConts Γ).extendMany args.holeTypes)
            ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ))
          (recordFields args.positions.length args.positions (args.argVals (as.length + 1)) (.const .unit))
          (Tel.shiftV (args.holeTypes.length + (as.length + 1)) 0 t) r' e' →
        Ty.LeQ D.core (bindParams ((hideConts Γ).extendMany args.holeTypes)
            ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ)) r' (ret.shiftV (as.length + 1) 0) →
        Eff.Covers (bindParams ((hideConts Γ).extendMany args.holeTypes)
            ((Ty.dependentFn t :: as).map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany (as.length + 1) (liftMany args.holeTypes.length Φ)) (Eff.shiftV (as.length + 1) 0 eff) e' →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.partialCall f names args ret eff)
          (.dependentFn (signatureTel (args.holeNames names) args.holeTypes ret eff)) Eff.empty
    /-- 同前段: 構成子の部分適用 T.C(a1,…,_,…,an)。実引数は位置の順に構成子へ渡す。 -/
    | E_PartialCon {ks opPrim Q Δ C Γ Φ R p c cd ts args r ε as} :
        D.cons c = some cd → ts.length = cd.ntys → args.holeTypes ≠ [] → args.ConstructorOk cd.args.length →
        NamesWF (args.holeNames (positionalNames args.positions.length)) args.holeTypes →
        paramsIndependent args.holeTypes 0 = true →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) → (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) → (∀ t ∈ cd.args, t.RangesScoped 0) →
        Ty.AnnotationR D.core ks C Γ (.data cd.data ts) →
        Ty.AnnotationR D.core ks C Γ (.fn (args.holeNames (positionalNames args.positions.length)) (outerParams args.holeTypes 0) r ε) →
        HasFixedQ D B ks opPrim Q [] C (hideConts Γ) Φ (some r) args as ε →
        ValsTys D B ks C Γ (args.holeTypes.length + as.length)
          (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany as.length (liftMany args.holeTypes.length Φ)) (args.argVals as.length)
          (cd.args.map (Ty.subst (shiftTs (args.holeTypes.length + as.length) ts) [])) →
        Ty.LeQ D.core (bindParams (bindParams (hideConts Γ) (outerParams args.holeTypes 0)) (as.map (Ty.shiftV args.holeTypes.length 0)))
          (liftMany as.length (liftMany args.holeTypes.length Φ))
          (.data cd.data (shiftTs (args.holeTypes.length + as.length) ts))
          (r.shiftV (args.holeTypes.length + as.length) 0) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.partialCon c ts args)
          (.fn (args.holeNames (positionalNames args.positions.length)) (outerParams args.holeTypes 0) r ε) Eff.empty
    /-- 01-12「Operators」: e1 ⊕ e2。表の組み込みの関数を二つの束縛した値で呼ぶ。 -/
    | E_Binary {ks opPrim Q Δ C Γ Φ R p o t l u b s ts lhs rhs r e a ε} :
        (Operator.binary o).allowed t = true →
        opPrim (.binary o) t = some (b, ts) → ts = (Operator.binary o).typeArgs t →
        CallHeadTy D B ks Q C Γ (.primName b ts [] []) s [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs l ε → HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other rhs u ε →
        ValsTel D B ks C Γ 2 (bindParams Γ [l, u]) (liftMany 2 Φ) [.var 1, .var 0] (Tel.shiftV 2 0 s) r e →
        Ty.LeQ D.core (bindParams Γ [l, u]) (liftMany 2 Φ) r (a.shiftV 2 0) →
        Eff.Covers (bindParams Γ [l, u]) (liftMany 2 Φ) (Eff.shiftV 2 0 ε) e →
        Ty.AnnotationR D.core ks C Γ a →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.binary o t lhs rhs) a ε
    /-- 01-12「Operators」: -e。 -/
    | E_Neg {ks opPrim Q Δ C Γ Φ R p t l b s ts e0 r e a ε} :
        Operator.neg.allowed t = true → opPrim .neg t = some (b, ts) → ts = [] →
        CallHeadTy D B ks Q C Γ (.primName b ts [] []) s [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e0 l ε →
        ValsTel D B ks C Γ 1 (bindParams Γ [l]) (liftMany 1 Φ) [.var 0] (Tel.shiftV 1 0 s) r e →
        Ty.LeQ D.core (bindParams Γ [l]) (liftMany 1 Φ) r (a.shiftV 1 0) →
        Eff.Covers (bindParams Γ [l]) (liftMany 1 Φ) (Eff.shiftV 1 0 ε) e →
        Ty.AnnotationR D.core ks C Γ t → Ty.AnnotationR D.core ks C Γ a →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.neg t e0) a ε
    /-- 01-12「Operators」: not e。 -/
    | E_Not {ks opPrim Q Δ C Γ Φ R p e a ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e a ε →
        Ordinary a → Ty.LeQ D.core (Γ.extend a) (Φ.map Pred.lift) (a.shiftV 1 0) (.base .boolean) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.not e) (.base .boolean) ε
    /-- 01-12「Operators」: e1 and e2。右辺は左辺が真である事実の下で型付けてよい。結果の型 b は、脱糖
    let x ⇐ ⟦e1⟧ in if x then ⟦e2⟧ else return false の両方の枝の型であり、右辺と false がともに b を持つ。
    b を篩付きの Boolean にすると、条件の位置で両辺の事実を真の枝へ渡せる。 -/
    | E_And {ks opPrim Q Δ C Γ Φ R p lhs rhs a b Φr ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs a ε →
        Ordinary a → Ty.LeQ D.core (Γ.extend a) (Φ.map Pred.lift) (a.shiftV 1 0) (.base .boolean) →
        (∀ q ∈ Φr, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) true :: Φ.map Pred.lift) (q.shiftV 1 0)) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φr R p rhs b ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.literal (.boolean false)) b ε →
        Ty.Declared D.core C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.and lhs rhs) b ε
    /-- 01-12「Operators」: e1 or e2。右辺は左辺が偽である事実の下で型付けてよい。結果の型 b は true と右辺の型。 -/
    | E_Or {ks opPrim Q Δ C Γ Φ R p lhs rhs a b Φr ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs a ε →
        Ordinary a → Ty.LeQ D.core (Γ.extend a) (Φ.map Pred.lift) (a.shiftV 1 0) (.base .boolean) →
        (∀ q ∈ Φr, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) false :: Φ.map Pred.lift) (q.shiftV 1 0)) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φr R p rhs b ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.literal (.boolean true)) b ε →
        Ty.Declared D.core C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.or lhs rhs) b ε
    /-- 01-12「Lists, lambdas, conditionals, and match」: [e1,…,en]。 -/
    | E_List {ks opPrim Q Δ C Γ Φ R p a es as ε} :
        Ty.AnnotationR D.core ks C Γ a → HasTypesQ D B ks opPrim Q Δ C Γ Φ R es as ε →
        ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ) (boundVars as.length)
          (List.replicate as.length (a.shiftV as.length 0)) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.list a es) (.list a) ε
    /-- 同節の篩の導入: 要素を束縛した後のリストの値の項について篩が事実から導けるとき、篩付きのリストの型を持つ。 -/
    | E_ListRefined {ks opPrim Q Δ C Γ Φ R p a es as q ε} :
        Ty.AnnotationR D.core ks C Γ (.refined (.list a) q) → HasTypesQ D B ks opPrim Q Δ C Γ Φ R es as ε →
        ValsTys D B ks C Γ as.length (bindParams Γ as) (liftMany as.length Φ) (boundVars as.length)
          (List.replicate as.length (a.shiftV as.length 0)) →
        Entails [] .empty (bindParams Γ as).sortTable ((bindParams Γ as).facts ++ liftMany as.length Φ)
          ((liftRef as.length q).open (.listValue (Val.toTermSlots (boundVars as.length)))) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.list a es) (.refined (.list a) q) ε
    /-- 01-12「List spread」: 前の要素・展開の式・後の要素を書いた順に束縛し、連結の頭で結果のリストを作る。 -/
    | E_ListSpread {ks opPrim Q Δ C Γ Φ R p a f before s after bs ts as t ds ε} :
        CallHeadTy D B ks Q C Γ f t ds → Ty.AnnotationR D.core ks C Γ (.list a) →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R before bs ε → HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other s ts ε →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R after as ε →
        SpreadTy D B ks C Γ t ds (bs.length + (as.length + 1)) (bindParams Γ (bs ++ ts :: as))
          (liftMany (bs.length + (as.length + 1)) Φ)
          (Val.renameList (· + (as.length + 1)) (boundVars bs.length)) (.var as.length) (boundVars as.length)
          ((Ty.list a).shiftV (bs.length + (as.length + 1)) 0) (Eff.shiftV (bs.length + (as.length + 1)) 0 ε) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.listSpread a f before s after) (.list a) ε
    /-- 01-12「String interpolation」: 式を書いた順に束縛し、変換の結果を束縛してから部分を左から連結する。 -/
    | E_Interpolation {ks opPrim Q Δ C Γ Φ R p parts es fs as ε} :
        InterpPart.Allowed parts → as = InterpPart.exprTypes parts →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R es as ε →
        InterpTy D B ks Q C Γ opPrim as.length (bindParams Γ as) (liftMany as.length Φ) parts (boundVars as.length) fs []
          (Eff.shiftV as.length 0 ε) →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.interpolation parts es fs) (.base .string) ε
    /-- 01-12 同節: lambda(x̄) B。引数型は先行する引数の下、結果型と潜在効果は全引数の下で読む。 -/
    | E_Lam {ks opPrim Q Δ C Γ Φ R p names ps r ε body} :
        NamesWF names ps → Ty.AnnotationR D.core ks C Γ (lambdaTy names ps r ε) →
        HasBlockQ D B ks opPrim Q [] C ((hideConts Γ).extendMany ps) (liftMany ps.length Φ)
          (some r) .tail body r ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.lam names ps r ε body) (lambdaTy names ps r ε) Eff.empty
    /-- 01-12 同節: if e then B1 else B2。各枝は条件の真偽から導ける事実の下で型付けてよい。 -/
    | E_If {ks opPrim Q Δ C Γ Φ R p cond yes no a b Φy Φn ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other cond a ε →
        Ordinary a → Ty.LeQ D.core (Γ.extend a) (Φ.map Pred.lift) (a.shiftV 1 0) (.base .boolean) →
        (∀ q ∈ Φy, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) true :: Φ.map Pred.lift) (q.shiftV 1 0)) →
        (∀ q ∈ Φn, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) false :: Φ.map Pred.lift) (q.shiftV 1 0)) →
        HasBlockQ D B ks opPrim Q Δ C Γ Φy R p yes b ε → HasBlockQ D B ks opPrim Q Δ C Γ Φn R p no b ε →
        Ty.Declared D.core C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.ite cond yes no) b ε
    /-- 01-12 同節: else if。 -/
    | E_ElseIf {ks opPrim Q Δ C Γ Φ R p cond yes no a b Φy Φn ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other cond a ε →
        Ordinary a → Ty.LeQ D.core (Γ.extend a) (Φ.map Pred.lift) (a.shiftV 1 0) (.base .boolean) →
        (∀ q ∈ Φy, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) true :: Φ.map Pred.lift) (q.shiftV 1 0)) →
        (∀ q ∈ Φn, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) false :: Φ.map Pred.lift) (q.shiftV 1 0)) →
        HasBlockQ D B ks opPrim Q Δ C Γ Φy R p yes b ε → HasTypeQ D B ks opPrim Q Δ C Γ Φn R p no b ε →
        Ty.Declared D.core C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.elseIf cond yes no) b ε
    /-- 01-12 同節: else なし。 -/
    | E_IfOnly {ks opPrim Q Δ C Γ Φ R p cond yes a Φy ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other cond a ε →
        Ordinary a → Ty.LeQ D.core (Γ.extend a) (Φ.map Pred.lift) (a.shiftV 1 0) (.base .boolean) →
        (∀ q ∈ Φy, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) true :: Φ.map Pred.lift) (q.shiftV 1 0)) →
        HasBlockQ D B ks opPrim Q Δ C Γ Φy R p yes (.base .unit) ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.ifOnly cond yes) (.base .unit) ε
    /-- 01-12 同節: else なしで、偽の枝の事実から導ける q を文の後ろへ渡す。真の枝と暗黙の偽の枝（単位値）は
    篩付きの `Unit{u | q}` を持つ。q は篩の自己を読まない。 -/
    | E_IfOnlyFacts {ks opPrim Q Δ C Γ Φ R p cond yes a Φy Φn q ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other cond a ε →
        Ordinary a → Ty.LeQ D.core (Γ.extend a) (Φ.map Pred.lift) (a.shiftV 1 0) (.base .boolean) →
        (∀ r ∈ Φy, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) true :: Φ.map Pred.lift) (r.shiftV 1 0)) →
        (∀ r ∈ Φn, Entails [] .empty (Γ.extend a).sortTable ((Γ.extend a).facts ++ boolCond (.var 0) false :: Φ.map Pred.lift) (r.shiftV 1 0)) →
        Entails [] .empty Γ.sortTable (Γ.facts ++ Φn) q → Ty.AnnotationR D.core ks C Γ (.refined (.base .unit) (q.shiftV 1 0)) →
        HasBlockQ D B ks opPrim Q Δ C Γ Φy R p yes (.refined (.base .unit) (q.shiftV 1 0)) ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.ifOnly cond yes) (.refined (.base .unit) (q.shiftV 1 0)) ε
    /-- 01-05「Semantics of `match`」「Exhaustiveness checking」。照合する値を束縛した文脈の外で各腕を型付ける。 -/
    | E_Match {ks opPrim Q Δ C Γ Φ R p e arms a b ε} : PatternRangesClosed D.core →
        arms ≠ .nil → Ordinary a →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e a ε →
        HasArmsQ D B ks opPrim Q (localExtend 1 Δ) C (Γ.extend a) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p arms
          (a.shiftV 1 0) (b.shiftV 1 0) (Eff.shiftV 1 0 ε) →
        ViewExhaustive D D.view a arms.unguardedPatterns →
        Ty.AnnotationR D.core ks C Γ a → Ty.AnnotationR D.core ks C Γ b →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.matchE b e arms) b ε
    /-- 01-12「`return`」: 末尾位置。 -/
    | E_ReturnTail {ks opPrim Q Δ C Γ Φ r a e ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ (some r) .tail e r ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ (some r) .tail (.returnE a e) r ε
    /-- 01-12「`return`」: 末尾でない位置。任意の結果型。 -/
    | E_ReturnOther {ks opPrim Q Δ C Γ Φ r a e ε} :
        Ty.AnnotationR D.core ks C Γ a → Ordinary r → HasTypeQ D B ks opPrim Q Δ C Γ Φ (some r) .other e r ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ (some r) .other (.returnE a e) a ε
    /-- 01-12「Function boundaries and `escape`: mid-body `return` and `try`」: Result の try。照合の二つの腕のパターンの型付けを前提に持つ。 -/
    | E_TryResult {ks opPrim Q Δ C Γ Φ R p ok err d cde e t u e' t1 e1 ε} : PatternRangesClosed D.core →
        D.cons err = some cde → cde.ntys = 2 → cde.args = [.tvar 1] →
        cde.data = d → R = some (.data d [u, e']) →
        TypeArgsKinded D.core C [u, e'] [.value, .value] → Ty.AnnotationR D.core ks C Γ (.data d [u, e']) →
        Ty.AnnotationR D.core ks C Γ (.data d [t, e']) → Ordinary t1 → Ordinary e1 →
        PatTy D.core (.con ok [.var]) (.data d [t, e']) [t1] → t1.norm = t.norm →
        PatTy D.core (.con err [.var]) (.data d [t, e']) [e1] → e1.norm = e'.norm →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.data d [t, e']) ε →
        Exhaustive D.core (.data d [t, e']) [.con ok [.var], .con err [.var]] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.tryResult [u, e'] ok err e) t ε
    /-- 同節: Option の try。 -/
    | E_TryOption {ks opPrim Q Δ C Γ Φ R p someCon noneCon d cdn e t u t1 ε} : PatternRangesClosed D.core →
        D.cons noneCon = some cdn → cdn.ntys = 1 → cdn.args = [] →
        cdn.data = d → R = some (.data d [u]) →
        TypeArgsKinded D.core C [u] [.value] → Ty.AnnotationR D.core ks C Γ (.data d [u]) →
        Ty.AnnotationR D.core ks C Γ (.data d [t]) → Ordinary t1 →
        PatTy D.core (.con someCon [.var]) (.data d [t]) [t1] → t1.norm = t.norm →
        PatTy D.core (.con noneCon []) (.data d [t]) [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.data d [t]) ε →
        Exhaustive D.core (.data d [t]) [.con someCon [.var], .con noneCon []] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.tryOption [u] someCon noneCon e) t ε
    /-- 01-12「Model of `die`」: Result の or die。失敗側は誤りの値を表示のメソッドで String にし、終了の組み込みの
    関数を 1 で呼ぶ。表示は照合の束縛の下、終了はさらに原因の束縛の下で型付ける。 -/
    | E_TryResultDie {ks opPrim Q Δ C Γ Φ R p ok err d e t et t1 e1 ε dict showMethod exit ts rs es' tx r ex} : PatternRangesClosed D.core →
        Ty.AnnotationR D.core ks C Γ (.data d [t, et]) → Ordinary t1 →
        PatTy D.core (.con ok [.var]) (.data d [t, et]) [t1] → t1.norm = t.norm →
        PatTy D.core (.con err [.var]) (.data d [t, et]) [e1] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.data d [t, et]) ε →
        Exhaustive D.core (.data d [t, et]) [.con ok [.var], .con err [.var]] →
        CallHeadTy D B ks Q C Γ (.methName dict showMethod [] [] [] [] [] (.base .unit) Eff.empty) ts [] →
        ValsTel D B ks C Γ 2 (bindParams Γ [.data d [t, et], e1]) (liftMany 2 Φ) [.var 0] (Tel.shiftV 2 0 ts) rs es' →
        Ty.LeQ D.core (bindParams Γ [.data d [t, et], e1]) (liftMany 2 Φ) rs (.base .string) →
        Eff.Covers (bindParams Γ [.data d [t, et], e1]) (liftMany 2 Φ) (Eff.shiftV 2 0 ε) es' →
        CallHeadTy D B ks Q C Γ (.primName exit [t] [] []) tx [] →
        ValsTel D B ks C Γ 3 (bindParams Γ [.data d [t, et], e1, .base .string]) (liftMany 3 Φ)
          [.const (.integer ⟨1, by decide⟩)] (Tel.shiftV 3 0 tx) r ex →
        Ty.LeQ D.core (bindParams Γ [.data d [t, et], e1, .base .string]) (liftMany 3 Φ) r (t.shiftV 3 0) →
        Eff.Covers (bindParams Γ [.data d [t, et], e1, .base .string]) (liftMany 3 Φ) (Eff.shiftV 3 0 ε) ex →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.tryResultDie t ok err dict showMethod exit e none) t ε
    /-- 同規則の説明付き。説明は継続を隠した元の文脈で、戻り値型を持たない純粋な String として型付ける。 -/
    | E_TryResultDieMessage {ks opPrim Q Δ C Γ Φ R p ok err d e t et t1 e1 ε dict showMethod exit ts rs es' tx r ex m} : PatternRangesClosed D.core →
        Ty.AnnotationR D.core ks C Γ (.data d [t, et]) → Ordinary t1 →
        PatTy D.core (.con ok [.var]) (.data d [t, et]) [t1] → t1.norm = t.norm →
        PatTy D.core (.con err [.var]) (.data d [t, et]) [e1] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.data d [t, et]) ε →
        Exhaustive D.core (.data d [t, et]) [.con ok [.var], .con err [.var]] →
        HasTypeQ D B ks opPrim Q Δ C (hideConts Γ) Φ none .other m (.base .string) Eff.empty →
        CallHeadTy D B ks Q C Γ (.methName dict showMethod [] [] [] [] [] (.base .unit) Eff.empty) ts [] →
        ValsTel D B ks C Γ 3 (bindParams Γ [.data d [t, et], e1, .base .string]) (liftMany 3 Φ) [.var 1]
          (Tel.shiftV 3 0 ts) rs es' →
        Ty.LeQ D.core (bindParams Γ [.data d [t, et], e1, .base .string]) (liftMany 3 Φ) rs (.base .string) →
        Eff.Covers (bindParams Γ [.data d [t, et], e1, .base .string]) (liftMany 3 Φ) (Eff.shiftV 3 0 ε) es' →
        CallHeadTy D B ks Q C Γ (.primName exit [t] [] []) tx [] →
        ValsTel D B ks C Γ 4 (bindParams Γ [.data d [t, et], e1, .base .string, .base .string]) (liftMany 4 Φ)
          [.const (.integer ⟨1, by decide⟩)] (Tel.shiftV 4 0 tx) r ex →
        Ty.LeQ D.core (bindParams Γ [.data d [t, et], e1, .base .string, .base .string]) (liftMany 4 Φ) r
          (t.shiftV 4 0) →
        Eff.Covers (bindParams Γ [.data d [t, et], e1, .base .string, .base .string]) (liftMany 4 Φ)
          (Eff.shiftV 4 0 ε) ex →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.tryResultDie t ok err dict showMethod exit e (some m)) t ε
    /-- 同節: Option の or die。原因は固定の String である。 -/
    | E_TryOptionDie {ks opPrim Q Δ C Γ Φ R p someCon noneCon d e t t1 ε exit tx r ex} : PatternRangesClosed D.core →
        Ty.AnnotationR D.core ks C Γ (.data d [t]) → Ordinary t1 →
        PatTy D.core (.con someCon [.var]) (.data d [t]) [t1] → t1.norm = t.norm →
        PatTy D.core (.con noneCon []) (.data d [t]) [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.data d [t]) ε →
        Exhaustive D.core (.data d [t]) [.con someCon [.var], .con noneCon []] →
        CallHeadTy D B ks Q C Γ (.primName exit [t] [] []) tx [] →
        ValsTel D B ks C Γ 2 (bindParams Γ [.data d [t], .base .string]) (liftMany 2 Φ)
          [.const (.integer ⟨1, by decide⟩)] (Tel.shiftV 2 0 tx) r ex →
        Ty.LeQ D.core (bindParams Γ [.data d [t], .base .string]) (liftMany 2 Φ) r (t.shiftV 2 0) →
        Eff.Covers (bindParams Γ [.data d [t], .base .string]) (liftMany 2 Φ) (Eff.shiftV 2 0 ε) ex →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.tryOptionDie t someCon noneCon exit e none) t ε
    /-- 同規則の説明付き。 -/
    | E_TryOptionDieMessage {ks opPrim Q Δ C Γ Φ R p someCon noneCon d e t t1 ε exit tx r ex m} : PatternRangesClosed D.core →
        Ty.AnnotationR D.core ks C Γ (.data d [t]) → Ordinary t1 →
        PatTy D.core (.con someCon [.var]) (.data d [t]) [t1] → t1.norm = t.norm →
        PatTy D.core (.con noneCon []) (.data d [t]) [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.data d [t]) ε →
        Exhaustive D.core (.data d [t]) [.con someCon [.var], .con noneCon []] →
        HasTypeQ D B ks opPrim Q Δ C (hideConts Γ) Φ none .other m (.base .string) Eff.empty →
        CallHeadTy D B ks Q C Γ (.primName exit [t] [] []) tx [] →
        ValsTel D B ks C Γ 3 (bindParams Γ [.data d [t], .base .string, .base .string]) (liftMany 3 Φ)
          [.const (.integer ⟨1, by decide⟩)] (Tel.shiftV 3 0 tx) r ex →
        Ty.LeQ D.core (bindParams Γ [.data d [t], .base .string, .base .string]) (liftMany 3 Φ) r (t.shiftV 3 0) →
        Eff.Covers (bindParams Γ [.data d [t], .base .string, .base .string]) (liftMany 3 Φ) (Eff.shiftV 3 0 ε) ex →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.tryOptionDie t someCon noneCon exit e (some m)) t ε
    /-- 01-10「`with` syntax」: 本体は束縛の下で型付け、効果は State を含む。 -/
    | E_With {ks opPrim Q Δ C Γ Φ R p o e body a ε} :
        B.isResource o = true → HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.opaque o (.fixed .top)) ε →
        HasBlockQ D B ks opPrim Q (localExtend 1 Δ) C (Γ.extend (.opaque o (.fixed .top))) (Φ.map Pred.lift)
          (R.map (Ty.shiftV 1 0)) .other body (a.shiftV 1 0) (Eff.shiftV 1 0 ε) →
        (Eff.shiftV 1 0 ε).test (.name stateEff (.fixed .top)) = true →
        Ty.Declared D.core C Γ a →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.withE o e body) a ε
    /-- 01-06「Types of explicit laziness (first release)」: 純粋な本体。 -/
    | E_Lazy {ks opPrim Q Δ C Γ Φ R p body a} :
        HasBlockQ D B ks opPrim Q [] C (hideConts Γ) Φ none .other body a Eff.empty →
        Ty.AnnotationR D.core ks C Γ a →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.lazyE body) (.lazy a) Eff.empty
    /-- 01-12「Handlers」: C-Handle の宣言的な形。 -/
    | E_Handle {ks opPrim Q Δ C Γ Φ R p body cs t εbody ε} :
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R .other body t εbody →
        Eff.Sub εbody (Eff.union ε (handled D.core B cs.skeleton)) →
        HasClausesQ D B ks opPrim Q Δ C Γ Φ R εbody cs t ε →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.handleE body cs) t ε
    /-- 同節: C-Resume。 -/
    | E_Resume {ks opPrim Q Δ C Γ Φ R p k e b t ε} :
        Γ[k]? = some (some (.cont b t ε)) → Ordinary b → HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e b ε →
        Ty.Declared D.core C Γ t →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.resume k e) t ε
    /-- 01-06「Effect subsumption」: 部分型と一原子の被覆で広げる。 -/
    | E_Sub {ks opPrim Q Δ C Γ Φ R p e a a' ε ε'} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a ε → Ty.LeQ D.core Γ Φ a a' → Eff.Covers Γ Φ ε' ε →
        Ty.AnnotationR D.core ks C Γ a' →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a' ε'

  inductive HasTypesQ (D : Declarations) (B : Builtins) :
      (ks : List Scope.Domain.Kind) → (opPrim : OpPrim) → (Q : NoFailCtx) →
      BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Exprs → List Ty → Eff → Prop
    | nil {ks opPrim Q Δ C Γ Φ R ε} : HasTypesQ D B ks opPrim Q Δ C Γ Φ R .nil [] ε
    | cons {ks opPrim Q Δ C Γ Φ R e es a as ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e a ε → HasTypesQ D B ks opPrim Q Δ C Γ Φ R es as ε →
        HasTypesQ D B ks opPrim Q Δ C Γ Φ R (.cons e es) (a :: as) ε

  inductive HasEachQ (D : Declarations) (B : Builtins) :
      (ks : List Scope.Domain.Kind) → (opPrim : OpPrim) → (Q : NoFailCtx) →
      BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Exprs → Ty → Eff → Prop
    | nil {ks opPrim Q Δ C Γ Φ R a ε} : HasEachQ D B ks opPrim Q Δ C Γ Φ R .nil a ε
    | cons {ks opPrim Q Δ C Γ Φ R e es a ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e a ε → HasEachQ D B ks opPrim Q Δ C Γ Φ R es a ε →
        HasEachQ D B ks opPrim Q Δ C Γ Φ R (.cons e es) a ε

  /-- 穴を含む引数の固定の式を書いた順に型付ける。穴は型を持たず、ラムダの引数になる。 -/
  inductive HasFixedQ (D : Declarations) (B : Builtins) :
      (ks : List Scope.Domain.Kind) → (opPrim : OpPrim) → (Q : NoFailCtx) →
      BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → HoleArgs → List Ty → Eff → Prop
    | nil {ks opPrim Q Δ C Γ Φ R ε} : HasFixedQ D B ks opPrim Q Δ C Γ Φ R .nil [] ε
    | expr {ks opPrim Q Δ C Γ Φ R label position e rest a as ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e a ε → HasFixedQ D B ks opPrim Q Δ C Γ Φ R rest as ε →
        HasFixedQ D B ks opPrim Q Δ C Γ Φ R (.expr label position e rest) (a :: as) ε
    | hole {ks opPrim Q Δ C Γ Φ R label position t rest as ε} : HasFixedQ D B ks opPrim Q Δ C Γ Φ R rest as ε →
        HasFixedQ D B ks opPrim Q Δ C Γ Φ R (.hole label position t rest) as ε

  /-- 照合の分岐。腕の文脈 Γ の番号 0 は照合する値である。各腕の本体はパターンの束縛を加えた文脈で、照合の経路の
  事実（この腕の選択肢が照合したこと）、束縛した欄と欄の観測の等号の事実、ガードが真であることの事実の下で型付ける。
  後続の腕は、ガードのない腕の除外の事実を受け取る（核の腕の型付けと同じ事実）。 -/
  inductive HasArmsQ (D : Declarations) (B : Builtins) :
      (ks : List Scope.Domain.Kind) → (opPrim : OpPrim) → (Q : NoFailCtx) →
      BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Position → Arms → Ty → Ty → Eff → Prop
    | nil {ks opPrim Q Δ C Γ Φ R p a b ε} : HasArmsQ D B ks opPrim Q Δ C Γ Φ R p .nil a b ε
    | plain {ks opPrim Q Δ C Γ Φ R p alts body rest a b ε δ links} : PatternRangesClosed D.core →
        Alternative.Valid alts → AltsTy D.core (Alternative.toCoreList alts) a δ →
        LinksValid (Alternative.toCoreList alts) δ.length links →
        FactsWF D.core C (bindParams Γ δ) (fieldFacts δ.length (scrutObs Γ) links) →
        FactsWF D.core C Γ (pathFacts (scrutObs Γ)
          (matchedTests (Alternative.toCoreList alts) ++ excludedTests (Alternative.toCoreList alts))) →
        HasBlockQ D B ks opPrim Q (localExtend δ.length Δ) C (bindParams Γ δ)
          (fieldFacts δ.length (scrutObs Γ) links ++
            liftMany δ.length (pathFacts (scrutObs Γ) (matchedTests (Alternative.toCoreList alts)) ++ Φ))
          (R.map (Ty.shiftV δ.length 0)) p body (b.shiftV δ.length 0) (Eff.shiftV δ.length 0 ε) →
        HasArmsQ D B ks opPrim Q Δ C Γ (pathFacts (scrutObs Γ) (excludedTests (Alternative.toCoreList alts)) ++ Φ) R p
          rest a b ε →
        HasArmsQ D B ks opPrim Q Δ C Γ Φ R p (.cons alts none body rest) a b ε
    | guarded {ks opPrim Q Δ C Γ Φ R p alts guard body rest a b ε δ links q} : PatternRangesClosed D.core →
        Alternative.Valid alts → AltsTy D.core (Alternative.toCoreList alts) a δ →
        LinksValid (Alternative.toCoreList alts) δ.length links →
        FactsWF D.core C (bindParams Γ δ) (fieldFacts δ.length (scrutObs Γ) links) →
        FactsWF D.core C Γ (pathFacts (scrutObs Γ)
          (matchedTests (Alternative.toCoreList alts) ++ excludedTests (Alternative.toCoreList alts))) →
        Ty.AnnotationR D.core ks C (hideConts (bindParams Γ δ)) (.refined (.base .boolean) q) →
        HasTypeQ D B ks opPrim Q (localExtend δ.length Δ) C (hideConts (bindParams Γ δ))
          (fieldFacts δ.length (scrutObs Γ) links ++
            liftMany δ.length (pathFacts (scrutObs Γ) (matchedTests (Alternative.toCoreList alts)) ++ Φ))
          none .other guard (.refined (.base .boolean) q) Eff.empty →
        HasBlockQ D B ks opPrim Q (localExtend δ.length Δ) C (bindParams Γ δ)
          (q.open (.boolean true) :: (fieldFacts δ.length (scrutObs Γ) links ++
            liftMany δ.length (pathFacts (scrutObs Γ) (matchedTests (Alternative.toCoreList alts)) ++ Φ)))
          (R.map (Ty.shiftV δ.length 0)) p body (b.shiftV δ.length 0) (Eff.shiftV δ.length 0 ε) →
        HasArmsQ D B ks opPrim Q Δ C Γ Φ R p rest a b ε →
        HasArmsQ D B ks opPrim Q Δ C Γ Φ R p (.cons alts (some guard) body rest) a b ε

  /-- C-Handle の節と同じ環境。操作の型は保護本体の効果から選んだ節の添字で具体化する。 -/
  inductive HasClausesQ (D : Declarations) (B : Builtins) :
      (ks : List Scope.Domain.Kind) → (opPrim : OpPrim) → (Q : NoFailCtx) →
      BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Eff → Clauses → Ty → Eff → Prop
    | nil {ks opPrim Q Δ C Γ Φ R εb t ε} : HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb .nil t ε
    /-- 空の範囲文脈では、元の節列の全導出を受ける。 -/
    | closed {ks opPrim Q Δ C Γ Φ R εb cs t ε} :
        ks = [] → Surface.HasClausesQ D B opPrim Q Δ C Γ Φ R εb cs t ε →
        HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb cs t ε
    | cons {ks opPrim Q Δ C Γ Φ R εb o n ntys body cs t ε sg ndicts} :
        ClauseAllowed D B o → ClauseSig D.core B εb o sg → NamesWF sg.names sg.params → ndicts + n = sg.params.length →
        ntys = sg.tparams.length → sg.WF →
        ((∀ a ∈ sg.params, a.RangesScoped 0) ∧ sg.ret.RangesScoped 0) →
        HasBlockQ D B ks opPrim Q [] (sg.tparams ++ C) (sg.context Γ t ε)
          (liftMany (sg.params.length + 1) Φ)
          (R.map (fun r => (shiftTypes sg.tparams.length 0 r).shiftV (sg.params.length + 1) 0)) .other body
          ((shiftTypes sg.tparams.length 0 t).shiftV (sg.params.length + 1) 0)
          ((shiftRowsTypes sg.tparams.length 0 ε).shiftV (sg.params.length + 1) 0) →
        HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb cs t ε →
        HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb (.cons o n ntys body cs ndicts) t ε

    /-- 利用者の節は内側の範囲を先頭に束縛し、外の文脈をその個数だけ移す。 -/
    | consRanges {ks opPrim Q Δ C Γ Φ R εb o od nr n ntys body cs t ε δ ndicts} :
        D.ops o = some od → od.rkinds.length = nr + 1 →
        NamesWF od.names od.params → ndicts + n = od.params.length → ntys = od.tparams.length →
        od.tel.RangesScoped od.rkinds.length → od.tel.WF od.rkinds.length od.tparams.length 0 →
        (∀ (i : Nat) (a : Ty), Γ[i]? = some (some a) → a.WF ks.length C.length Γ.length) →
        (∀ a ∈ Γ, ∀ t, a = some t → t.RangesScoped ks.length) →
        (Ty.AnnotationR D.core ks C Γ t ∧ t.RangesScoped ks.length) →
        (RowAnnotations D.core ks C Γ [ε] ∧ ε.RangesScoped ks.length) →
        (∀ r, R = some r → Ty.AnnotationR D.core ks C Γ r ∧ r.RangesScoped ks.length) →
        HasBlockQ D B (od.rkinds ++ ks) opPrim Q [] ((od.sigR []).tparams ++ C)
          ((od.sigR []).context (Γ.mapRanges (fun i => .rvar (shiftIndex (nr + 1) 0 i)))
            (t.shiftR (nr + 1) 0) (Eff.shiftR (nr + 1) 0 ε))
          (liftMany (od.params.length + 1) Φ)
          (R.map (fun r => (shiftTypes od.tparams.length 0 (r.shiftR (nr + 1) 0)).shiftV (od.params.length + 1) 0))
          .other body ((shiftTypes od.tparams.length 0 (t.shiftR (nr + 1) 0)).shiftV (od.params.length + 1) 0)
          δ →
        ClauseCoverage.Covers (nr + 1)
          ((shiftRowsTypes od.tparams.length 0 (Eff.shiftR (nr + 1) 0 ε)).shiftV (od.params.length + 1) 0) δ →
        HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb cs t ε →
        HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb
          (.cons (.user o) n ntys body cs ndicts (nr + 1)) t ε

  inductive HasBlockQ (D : Declarations) (B : Builtins) :
      (ks : List Scope.Domain.Kind) → (opPrim : OpPrim) → (Q : NoFailCtx) →
      BuilderCtx → TypeCtx → Ctx → List Pred → Option Ty → Position → Block → Ty → Eff → Prop
    /-- 01-12「Local builder declarations and capture」: セルは通常値の位置を隠したまま束縛する。 -/
    | B_BuilderBind {ks opPrim Q Δ C Γ Φ R p k rest a ε} :
        Ty.AnnotationR D.core ks C Γ k.contents → TypeArgsKinded D.core C [k.contents] [.value] →
        HasBlockQ D B ks opPrim Q (LocalCtx.extend (some (renameKind (shiftIndex 1 0) k)) Δ) C Γ.extendNone
          (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p rest (a.shiftV 1 0) (Eff.shiftV 1 0 ε) →
        Ty.Declared D.core C Γ a →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.builderBind k rest) a ε
    | B_Empty {ks opPrim Q Δ C Γ Φ R p} : HasBlockQ D B ks opPrim Q Δ C Γ Φ R p .empty (.base .unit) Eff.empty
    | B_Last {ks opPrim Q Δ C Γ Φ R p e a ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a ε → HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.last e) a ε
    | B_LastBind {ks opPrim Q Δ C Γ Φ R p k t e ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e t ε →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.lastBind k t e) (.base .unit) ε
    | B_LastDiscard {ks opPrim Q Δ C Γ Φ R p e t ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e t ε →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.lastDiscard e) (.base .unit) ε
    | B_Bind {ks opPrim Q Δ C Γ Φ R p k t e rest a ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e t ε →
        HasBlockQ D B ks opPrim Q (localExtend 1 Δ) C (Γ.extend t) (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) p
          rest (a.shiftV 1 0) (Eff.shiftV 1 0 ε) →
        Ty.Declared D.core C Γ a →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.bind k t e rest) a ε
    | B_Discard {ks opPrim Q Δ C Γ Φ R p e rest t a ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e t ε → HasBlockQ D B ks opPrim Q Δ C Γ Φ R p rest a ε →
        Ty.Declared D.core C Γ a →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.discard e rest) a ε
    | B_Seq {ks opPrim Q Δ C Γ Φ R p e rest a ε} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.base .unit) ε → ¬ e.Exits →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p rest a ε →
        Ty.Declared D.core C Γ a →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.seq e rest) a ε
    /-- 文 e が篩付きの `Unit{u | q}` を持つとき、q と外側の事実から導ける事実の列 Φ' で後ろの文を型付ける。 -/
    | B_SeqFacts {ks opPrim Q Δ C Γ Φ R p e rest a ε q Φ'} :
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e (.refined (.base .unit) (q.shiftV 1 0)) ε → ¬ e.Exits →
        (∀ r ∈ Φ', Entails [] .empty Γ.sortTable (Γ.facts ++ q :: Φ) r) →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ' R p rest a ε →
        Ty.Declared D.core C Γ a →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.seq e rest) a ε
    | B_LastPat {ks opPrim Q Δ C Γ Φ R p k pat t e ε δ} : PatternRangesClosed D.core →
        pat.Nontrivial → pat.Valid → PatTy D.core pat.toCore t δ →
        ViewExhaustive D D.view t [pat.toCore] → Ty.AnnotationR D.core ks C Γ t → Ordinary t →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e t ε →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.lastPat k pat t e) (.base .unit) ε
    | B_BindPat {ks opPrim Q Δ C Γ Φ R p k pat t e rest a ε δ} : PatternRangesClosed D.core →
        pat.Nontrivial → pat.Valid → PatTy D.core pat.toCore t δ →
        ViewExhaustive D D.view t [pat.toCore] → Ty.AnnotationR D.core ks C Γ t → Ordinary t →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e t ε →
        HasBlockQ D B ks opPrim Q (localExtend δ.length Δ) C (bindParams Γ δ) (liftMany δ.length Φ)
          (R.map (Ty.shiftV δ.length 0)) p rest (a.shiftV δ.length 0) (Eff.shiftV δ.length 0 ε) →
        Ty.AnnotationR D.core ks C Γ a →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p (.bindPat k pat t e rest) a ε
    | B_Sub {ks opPrim Q Δ C Γ Φ R p body a a' ε ε'} :
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p body a ε → Ty.LeQ D.core Γ Φ a a' → Eff.Covers Γ Φ ε' ε →
        Ty.AnnotationR D.core ks C Γ a' →
        HasBlockQ D B ks opPrim Q Δ C Γ Φ R p body a' ε'
end


/-- 改造前の二項演算子の導出は、子の型をtにそろえた新規則の系である。 -/
theorem HasTypeQ.binary_legacy {D B opPrim Q ks Δ C Γ Φ R p o t b s ts lhs rhs r e a ε} :
        (Operator.binary o).allowed t = true →
        opPrim (.binary o) t = some (b, ts) → ts = (Operator.binary o).typeArgs t →
        CallHeadTy D B ks Q C Γ (.primName b ts [] []) s [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other lhs t ε → HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other rhs t ε →
        ValsTel D B ks C Γ 2 (bindParams Γ [t, t]) (liftMany 2 Φ) [.var 1, .var 0] (Tel.shiftV 2 0 s) r e →
        Ty.LeQ D.core (bindParams Γ [t, t]) (liftMany 2 Φ) r (a.shiftV 2 0) →
        Eff.Covers (bindParams Γ [t, t]) (liftMany 2 Φ) (Eff.shiftV 2 0 ε) e →
        Ty.AnnotationR D.core ks C Γ a →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.binary o t lhs rhs) a ε := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact .E_Binary h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- 改造前の負号の導出は、子と結果をtにそろえた新規則の系である。 -/
theorem HasTypeQ.neg_legacy {D B opPrim Q ks Δ C Γ Φ R p t b s ts e0 r e ε} :
        Operator.neg.allowed t = true → opPrim .neg t = some (b, ts) → ts = [] →
        CallHeadTy D B ks Q C Γ (.primName b ts [] []) s [] →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R .other e0 t ε →
        ValsTel D B ks C Γ 1 (bindParams Γ [t]) (liftMany 1 Φ) [.var 0] (Tel.shiftV 1 0 s) r e →
        Ty.LeQ D.core (bindParams Γ [t]) (liftMany 1 Φ) r (t.shiftV 1 0) →
        Eff.Covers (bindParams Γ [t]) (liftMany 1 Φ) (Eff.shiftV 1 0 ε) e →
        Ty.AnnotationR D.core ks C Γ t →
        HasTypeQ D B ks opPrim Q Δ C Γ Φ R p (.neg t e0) t ε := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact .E_Neg h0 h1 h2 h3 h4 h5 h6 h7 h8 h8

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasTypeQ.rebuild {D B ks opPrim Q Δ C Γ Φ R p e a ε}
    (h : HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a ε) : HasTypeQ D B ks opPrim Q Δ C Γ Φ R p e a ε := by
  cases h with
  | E_BuilderOp h0 h1 h2 h3 h4 => exact .E_BuilderOp h0 h1 h2 h3 h4
  | E_Local h0 h1 => exact .E_Local h0 h1
  | E_Const h0 => exact .E_Const h0
  | E_Fun h0 => exact .E_Fun h0
  | E_FunDicts h0 h1 h2 h3 h4 h5 h6 => exact .E_FunDicts h0 h1 h2 h3 h4 h5 h6
  | E_MethName h0 h1 h2 h3 h4 h5 h6 => exact .E_MethName h0 h1 h2 h3 h4 h5 h6
  | E_Prim h0 => exact .E_Prim h0
  | E_Raise h0 h1 h2 h3 => exact .E_Raise h0 h1 h2 h3
  | E_HandleFail h0 h1 h2 h3 h4 h5 h6 => exact .E_HandleFail h0 h1 h2 h3 h4 h5 h6
  | E_Op h0 => exact .E_Op h0
  | E_OpDicts h0 h1 h2 h3 h4 h5 h6 => exact .E_OpDicts h0 h1 h2 h3 h4 h5 h6
  | E_DictValueDep h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_DictValueDep h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_ExternalName h0 h1 h2 h3 => exact .E_ExternalName h0 h1 h2 h3
  | E_NullCon h0 h1 h2 h3 h4 => exact .E_NullCon h0 h1 h2 h3 h4
  | E_ConValue h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .E_ConValue h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | E_Refine h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_Refine h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_Literal h0 => exact .E_Literal h0
  | E_NegInt => exact .E_NegInt
  | E_NegFloat => exact .E_NegFloat
  | E_NegDecimal h0 => exact .E_NegDecimal h0
  | E_NegInteger8 h0 => exact .E_NegInteger8 h0
  | E_NegInteger16 h0 => exact .E_NegInteger16 h0
  | E_NegInteger32 h0 => exact .E_NegInteger32 h0
  | E_NegFloat32 => exact .E_NegFloat32
  | E_Unit => exact .E_Unit
  | E_Block h0 => exact .E_Block h0
  | E_Paren h0 => exact .E_Paren h0
  | E_Record h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_Record h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_RecordUpdate h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .E_RecordUpdate h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | E_RecordRefined h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .E_RecordRefined h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | E_RecordUpdateRefined h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => exact .E_RecordUpdateRefined h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | E_ConCall h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_ConCall h0 h1 h2 h3 h4 h5 h6 h7
  | E_CallDirect h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_CallDirect h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_CallDirectValues h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_CallDirectValues h0 h1 h2 h3 h4 h5 h6 h7
  | E_PredicateCall h0 h1 h2 h3 h4 h5 => exact .E_PredicateCall h0 h1 h2 h3 h4 h5
  | E_PredicateProject h0 h1 h2 h3 h4 h5 h6 => exact .E_PredicateProject h0 h1 h2 h3 h4 h5 h6
  | E_CallExternal h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .E_CallExternal h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | E_CallExternalValues h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .E_CallExternalValues h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | E_Call h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_Call h0 h1 h2 h3 h4 h5 h6 h7
  | E_PipeConCall h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_PipeConCall h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_PipeConValue h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_PipeConValue h0 h1 h2 h3 h4 h5 h6 h7
  | E_PipeCallDirect h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_PipeCallDirect h0 h1 h2 h3 h4 h5 h6 h7
  | E_PipeCall h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .E_PipeCall h0 h1 h2 h3 h4 h5 h6 h7 h8
  | E_PipeApplyDirect h0 h1 h2 h3 h4 h5 h6 => exact .E_PipeApplyDirect h0 h1 h2 h3 h4 h5 h6
  | E_PipeApply h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_PipeApply h0 h1 h2 h3 h4 h5 h6 h7
  | E_PartialCallDirect h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .E_PartialCallDirect h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | E_PartialCall h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .E_PartialCall h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | E_PartialCallDirectDep h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .E_PartialCallDirectDep h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  | E_PartialCallDep h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .E_PartialCallDep h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | E_PartialCon h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => exact .E_PartialCon h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  | E_Binary h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .E_Binary h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | E_Neg h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .E_Neg h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | E_Not h0 h1 h2 => exact .E_Not h0 h1 h2
  | E_And h0 h1 h2 h3 h4 h5 h6 => exact .E_And h0 h1 h2 h3 h4 h5 h6
  | E_Or h0 h1 h2 h3 h4 h5 h6 => exact .E_Or h0 h1 h2 h3 h4 h5 h6
  | E_List h0 h1 h2 => exact .E_List h0 h1 h2
  | E_ListRefined h0 h1 h2 h3 => exact .E_ListRefined h0 h1 h2 h3
  | E_ListSpread h0 h1 h2 h3 h4 h5 => exact .E_ListSpread h0 h1 h2 h3 h4 h5
  | E_Interpolation h0 h1 h2 h3 => exact .E_Interpolation h0 h1 h2 h3
  | E_Lam h0 h1 h2 => exact .E_Lam h0 h1 h2
  | E_If h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_If h0 h1 h2 h3 h4 h5 h6 h7
  | E_ElseIf h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_ElseIf h0 h1 h2 h3 h4 h5 h6 h7
  | E_IfOnly h0 h1 h2 h3 h4 => exact .E_IfOnly h0 h1 h2 h3 h4
  | E_IfOnlyFacts h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_IfOnlyFacts h0 h1 h2 h3 h4 h5 h6 h7
  | E_Match h0 h1 h2 h3 h4 h5 h6 h7 => exact .E_Match h0 h1 h2 h3 h4 h5 h6 h7
  | E_ReturnTail h0 => exact .E_ReturnTail h0
  | E_ReturnOther h0 h1 h2 => exact .E_ReturnOther h0 h1 h2
  | E_TryResult h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 => exact .E_TryResult h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  | E_TryOption h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => exact .E_TryOption h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | E_TryResultDie h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => exact .E_TryResultDie h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  | E_TryResultDieMessage h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 => exact .E_TryResultDieMessage h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  | E_TryOptionDie h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .E_TryOptionDie h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  | E_TryOptionDieMessage h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .E_TryOptionDieMessage h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | E_With h0 h1 h2 h3 h4 => exact .E_With h0 h1 h2 h3 h4
  | E_Lazy h0 h1 => exact .E_Lazy h0 h1
  | E_Handle h0 h1 h2 => exact .E_Handle h0 h1 h2
  | E_Resume h0 h1 h2 h3 => exact .E_Resume h0 h1 h2 h3
  | E_Sub h0 h1 h2 h3 => exact .E_Sub h0 h1 h2 h3

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasTypesQ.rebuild {D B ks opPrim Q Δ C Γ Φ R es as ε}
    (h : HasTypesQ D B ks opPrim Q Δ C Γ Φ R es as ε) : HasTypesQ D B ks opPrim Q Δ C Γ Φ R es as ε := by
  cases h with
  | nil => exact .nil
  | cons h0 h1 => exact .cons h0 h1

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasEachQ.rebuild {D B ks opPrim Q Δ C Γ Φ R es a ε}
    (h : HasEachQ D B ks opPrim Q Δ C Γ Φ R es a ε) : HasEachQ D B ks opPrim Q Δ C Γ Φ R es a ε := by
  cases h with
  | nil => exact .nil
  | cons h0 h1 => exact .cons h0 h1

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasFixedQ.rebuild {D B ks opPrim Q Δ C Γ Φ R args as ε}
    (h : HasFixedQ D B ks opPrim Q Δ C Γ Φ R args as ε) : HasFixedQ D B ks opPrim Q Δ C Γ Φ R args as ε := by
  cases h with
  | nil => exact .nil
  | expr h0 h1 => exact .expr h0 h1
  | hole h0 => exact .hole h0

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasArmsQ.rebuild {D B ks opPrim Q Δ C Γ Φ R p arms a b ε}
    (h : HasArmsQ D B ks opPrim Q Δ C Γ Φ R p arms a b ε) : HasArmsQ D B ks opPrim Q Δ C Γ Φ R p arms a b ε := by
  cases h with
  | nil => exact .nil
  | plain h0 h1 h2 h3 h4 h5 h6 h7 => exact .plain h0 h1 h2 h3 h4 h5 h6 h7
  | guarded h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .guarded h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasClausesQ.rebuild {D B ks opPrim Q Δ C Γ Φ R εb cs t ε}
    (h : HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb cs t ε) : HasClausesQ D B ks opPrim Q Δ C Γ Φ R εb cs t ε := by
  cases h with
  | nil => exact .nil
  | closed h0 h1 => exact .closed h0 h1
  | cons h0 h1 h2 h3 h4 h5 h6 h7 h8 => exact .cons h0 h1 h2 h3 h4 h5 h6 h7 h8
  | consRanges h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .consRanges h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

/-- 同じ範囲文脈・操作表・NoFail文脈で、既存の各規則を再構成する。 -/
theorem HasBlockQ.rebuild {D B ks opPrim Q Δ C Γ Φ R p body a ε}
    (h : HasBlockQ D B ks opPrim Q Δ C Γ Φ R p body a ε) : HasBlockQ D B ks opPrim Q Δ C Γ Φ R p body a ε := by
  cases h with
  | B_BuilderBind h0 h1 h2 h3 => exact .B_BuilderBind h0 h1 h2 h3
  | B_Empty => exact .B_Empty
  | B_Last h0 => exact .B_Last h0
  | B_LastBind h0 => exact .B_LastBind h0
  | B_LastDiscard h0 => exact .B_LastDiscard h0
  | B_Bind h0 h1 h2 => exact .B_Bind h0 h1 h2
  | B_Discard h0 h1 h2 => exact .B_Discard h0 h1 h2
  | B_Seq h0 h1 h2 h3 => exact .B_Seq h0 h1 h2 h3
  | B_SeqFacts h0 h1 h2 h3 h4 => exact .B_SeqFacts h0 h1 h2 h3 h4
  | B_LastPat h0 h1 h2 h3 h4 h5 h6 h7 => exact .B_LastPat h0 h1 h2 h3 h4 h5 h6 h7
  | B_BindPat h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .B_BindPat h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | B_Sub h0 h1 h2 h3 => exact .B_Sub h0 h1 h2 h3


/-- 元の依存列を一度だけ下り、表層の本体をその戻り値契約で検査する。 -/
inductive BodyTy (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind)
    (op : OpPrim) (Q : NoFailCtx) : TypeCtx → Ctx → List Pred → Tel → Block → Prop
  | done {C Γ Φ a e body} : HasBlockQ D B ks op Q [] C Γ Φ (some a) .tail body a e →
      BodyTy D B ks op Q C Γ Φ (.done a e) body
  | param {C Γ Φ name a rest body} : BodyTy D B ks op Q C (Γ.extend a) (Φ.map Pred.lift) rest body →
      BodyTy D B ks op Q C Γ Φ (.param name a rest) body

end
end Benitoite.Release.Refinement.Surface.OpenSurface
