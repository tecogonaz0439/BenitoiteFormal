import Benitoite.Release.Refinement.Surface.Rules
import Benitoite.Release.Refinement.Surface.OpenBody
import Benitoite.Release.Refinement.Surface.OpenPatterns
import Benitoite.Release.Refinement.Surface.ClauseCoverage

/-! # 範囲文脈を持つ表層の型付けの補助の定義と判断

範囲文脈を持つ表層の型付けの規則（`Surface/OpenSurface.lean` の `HasTypeQ`）が前提に使う補助の定義を置く。注釈・
許容・署名の条件、辞書の型付け、実引数の値の型付け、依存列と型の列の照合、呼出しの頭の型付け、展開・連結・補間の
型付けである。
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
    | cons {v b a vs} : ArgVal D B ks C Γ0 k Γ Φ v b → Ty.LeQ D.core [] .empty Γ Φ b a → ArgElems D B ks C Γ0 k Γ Φ vs a →
        ArgElems D B ks C Γ0 k Γ Φ (v :: vs) a

  /-- 構成子の欄の値。各欄は自分の型から欄の型へ部分型で入る。 -/
  inductive ArgFields (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
      List Val → List Ty → Prop
    | nil : ArgFields D B ks C Γ0 k Γ Φ [] []
    | cons {v av a vs as} : Ty.AnnotationR D.core ks C Γ a → ArgVal D B ks C Γ0 k Γ Φ v av →
        Ty.LeQ D.core [] .empty Γ Φ av a → ArgFields D B ks C Γ0 k Γ Φ vs as →
        ArgFields D B ks C Γ0 k Γ Φ (v :: vs) (a :: as)
end

/-- 実引数の値の列を依存列に沿って渡す。各値は自分の型から引数の型へ部分型で入り、後続の型は渡した値で具体化する。 -/
inductive ValsTel (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
    List Val → Tel → Ty → Eff → Prop
  | done {a e} : Ty.AnnotationR D.core ks C Γ (.dependentFn (.done a e)) →
      ValsTel D B ks C Γ0 k Γ Φ [] (.done a e) a e
  | param {name a rest v av vs r e} : Ty.AnnotationR D.core ks C Γ a → ArgVal D B ks C Γ0 k Γ Φ v av →
      Ty.LeQ D.core [] .empty Γ Φ av a →
      ValsTel D B ks C Γ0 k Γ Φ vs (Tel.bind (Tel.argumentsEnv v) rest) r e →
      ValsTel D B ks C Γ0 k Γ Φ (v :: vs) (.param name a rest) r e

/-- 実引数の値の列を、依存しない型の列へ一つずつ部分型で渡す。 -/
inductive ValsTys (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
    List Val → List Ty → Prop
  | nil : ValsTys D B ks C Γ0 k Γ Φ [] []
  | cons {v av a vs as} : Ty.AnnotationR D.core ks C Γ a → ArgVal D B ks C Γ0 k Γ Φ v av → Ty.LeQ D.core [] .empty Γ Φ av a →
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
  | only {s b0 b e} : ArgVal D B ks C Γ k Γ' Φ' s b0 → Ty.LeQ D.core [] .empty Γ' Φ' b0 b → Ty.AnnotationR D.core ks C Γ' b →
      SpreadTy D B ks C Γ t ds k Γ' Φ' [] s [] b e
  | front {s x xs r e' b e} :
      ValsTel D B ks C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [s, .list (x :: xs)]) (Tel.shiftV k 0 t) r e' →
      Ty.LeQ D.core [] .empty Γ' Φ' r b → Eff.Covers Γ' Φ' e e' → Ty.AnnotationR D.core ks C Γ' b →
      SpreadTy D B ks C Γ t ds k Γ' Φ' [] s (x :: xs) b e
  | back {y ys s r e' b e} :
      ValsTel D B ks C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), s]) (Tel.shiftV k 0 t) r e' →
      Ty.LeQ D.core [] .empty Γ' Φ' r b → Eff.Covers Γ' Φ' e e' → Ty.AnnotationR D.core ks C Γ' b →
      SpreadTy D B ks C Γ t ds k Γ' Φ' (y :: ys) s [] b e
  | middle {y ys s x xs r1 e1 r2 e2 b e} :
      ValsTel D B ks C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), s]) (Tel.shiftV k 0 t)
        r1 e1 →
      Ordinary r1 → Ty.AnnotationR D.core ks C Γ' r1 → Eff.Covers Γ' Φ' e e1 →
      ValsTel D B ks C Γ (k + 1) (Γ'.extend r1) (Φ'.map Pred.lift)
        (ds.map (fun d => d.toVal.rename (· + (k + 1))) ++ [.var 0, .list (Val.renameList (· + 1) (x :: xs))])
        (Tel.shiftV (k + 1) 0 t) r2 e2 →
      Ty.LeQ D.core [] .empty (Γ'.extend r1) (Φ'.map Pred.lift) r2 (b.shiftV 1 0) →
      Eff.Covers (Γ'.extend r1) (Φ'.map Pred.lift) (Eff.shiftV 1 0 e) e2 → Ty.AnnotationR D.core ks C Γ' b →
      SpreadTy D B ks C Γ t ds k Γ' Φ' (y :: ys) s (x :: xs) b e

/-- 01-12「String interpolation」の連結。左の値と、depth 個の中間の束縛の下へ移した右の値を、文字列の連結の組み込みの関数で
左から結ぶ。最後の連結だけを束縛しない。 -/
inductive JoinTy (D : Declarations) (B : Builtins) (ks : List Scope.Domain.Kind) (C : TypeCtx) (Γ0 : Ctx) (tadd : Tel) :
    Nat → Ctx → List Pred → Nat → Val → List Val → Eff → Prop
  | last {k Γ' Φ' depth left right r e' e} :
      ValsTel D B ks C Γ0 k Γ' Φ' [left, right.rename (· + depth)] (Tel.shiftV k 0 tadd) r e' →
      Ty.LeQ D.core [] .empty Γ' Φ' r (.base .string) → Eff.Covers Γ' Φ' e e' →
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
  | single {k Γ' Φ' v b0 e} : ArgVal D B ks C Γ0 k Γ' Φ' v b0 → Ty.LeQ D.core [] .empty Γ' Φ' b0 (.base .string) →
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
end
end Benitoite.Release.Refinement.Surface.OpenSurface
