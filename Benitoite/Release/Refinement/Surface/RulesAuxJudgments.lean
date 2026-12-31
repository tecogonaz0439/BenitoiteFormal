import Benitoite.Release.Refinement.Surface.Typing
import Benitoite.Release.Refinement.Surface.Desugar
import Benitoite.Release.Refinement.Surface.Transport

/-!
# 表層の型付けの補助の判断

表層の型付けの規則（`Surface/Rules.lean` の `HasTypeQ`）が前提に使う補助の定義を置く。辞書の型付け、実引数の値の
型付け（`ArgVal`・`ArgElems`・`ArgFields`）、依存列と型の列の照合（`ValsTel`・`ValsTys`）、呼出しの頭の型付け
（`CallHeadTy`）、展開・連結・補間の型付け（`SpreadTy`・`JoinTy`・`JoinPartsTy`・`InterpTy`）、照合する値の観測
（`scrutObs`）である。
-/

namespace Benitoite.Release.Refinement.Surface

/-- 実装の対象型を、実装の範囲パラメータへ渡す閉じた範囲の列で具体化する（核の `ImplDecl.targetAt` と同じ形）。 -/
noncomputable def ImplSig.targetAt (is : ImplSig) (rs : List RangeExpr) : Ty :=
  match rs with | [] => is.target | _ => is.target.instR rs

@[simp] theorem ImplSig.targetAt_nil (is : ImplSig) : is.targetAt [] = is.target := rfl

mutual
  /-- 01-12「Type classes」: 型検査が決めた辞書の型付け。V-Dict・受け取った辞書・節の辞書・V-Super の写しである。
  範囲文脈を持たないので、実装の範囲パラメータへは閉じた範囲の列を渡す。 -/
  inductive DictEv.HasType (D : Declarations) (B : Builtins) : TypeCtx → Ctx → DictEv → Ty → Prop
    | impl {C Γ i ts ds is rs} :
        D.impls i = some is → SatAll B C ts is.tparams → TypeAnnotations D.core C Γ ts →
        TypeArgsKinded D.core C ts (List.replicate is.tparams.length .value) →
        (∀ a ∈ is.dictTys, a.WF 0 is.tparams.length 0) → (is.targetAt rs).WF 0 is.tparams.length 0 →
        DictEv.HasTypes D B C Γ ds (is.dictTys.map (Ty.subst ts [])) →
        Ty.Annotation D.core C Γ (.dict is.cls ((is.targetAt rs).subst ts [])) →
        RangesFit rs is.rparams →
        DictEv.HasType D B C Γ (.impl i ts ds (rs.map RangeIx.fixed)) (.dict is.cls ((is.targetAt rs).subst ts []))
    | local {C Γ j cl τ} : Γ[j]? = some (some (.dict cl τ)) →
        DictEv.HasType D B C Γ (.local j) (.dict cl τ)
    | clause {C Γ s i depth cl τ} : Γ[depth + s.slot i]? = some (some (.dict cl τ)) →
        DictEv.HasType D B C Γ (.clause s i depth) (.dict cl τ)
    | super {C Γ d cl τ cd s} :
        DictEv.HasType D B C Γ d (.dict cl τ) → D.classes cl = some cd → s ∈ cd.supers →
        Ty.Declared D.core C Γ τ →
        DictEv.HasType D B C Γ (.super d s) (.dict s τ)

  inductive DictEv.HasTypes (D : Declarations) (B : Builtins) : TypeCtx → Ctx → List DictEv → List Ty → Prop
    | nil {C Γ} : DictEv.HasTypes D B C Γ [] []
    | cons {C Γ d ds a as} :
        DictEv.HasType D B C Γ d a → DictEv.HasTypes D B C Γ ds as →
        DictEv.HasTypes D B C Γ (d :: ds) (a :: as)
end

mutual
  /-- 呼出しの実引数の値。脱糖が束縛した変数、元の文脈 Γ0 で型付けた辞書を k 個の束縛の下へ移した値、脱糖が置く定数、
  またはそれらを要素とするリストである。 -/
  inductive ArgVal (D : Declarations) (B : Builtins) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
      Val → Ty → Prop
    | var {j a} : Γ[j]? = some (some a) → Ordinary a → ArgVal D B C Γ0 k Γ Φ (.var j) a
    | dict {d a} : DictEv.HasType D B C Γ0 d a →
        ArgVal D B C Γ0 k Γ Φ (d.toVal.rename (· + k)) (a.shiftV k 0)
    | const {c} : ConstOK B c → ArgVal D B C Γ0 k Γ Φ (.const c) c.type
    /-- 構成子の値も、値の抽出後に宣言・型引数・欄の型・注釈を検査する。欄の型は型引数で
    具体化し、各欄の値は自分の型から欄の型へ部分型で入る。record の構成子なら、欄の篩と欄の
    依存を写した record 全体の篩が値の項について事実から導けることを求める（`E_RecordRefined`
    と同じ義務）。その事実は型に付けない（型に篩が要るときは `refine` の枝が値の項で証明を求める）。 -/
    | con {c cd ts vs} : D.cons c = some cd → ts.length = cd.ntys →
        TypeArgsKinded D.core C ts (List.replicate cd.ntys .value) →
        (∀ t ∈ cd.args, t.WF 0 cd.ntys 0) →
        Ty.Annotation D.core C Γ (.data cd.data ts) →
        ArgFields D B C Γ0 k Γ Φ vs (cd.args.map (Ty.subst ts [])) →
        (∀ rd, D.records c = some rd →
          Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) ((rd.refinement c).open (.dataValue c (Val.toTermSlots vs)))) →
        ArgVal D B C Γ0 k Γ Φ (.con c ts vs) (.data cd.data ts)
    | list {vs a} : Ty.Annotation D.core C Γ a → ArgElems D B C Γ0 k Γ Φ vs a →
        ArgVal D B C Γ0 k Γ Φ (.list vs) (.list a)
    /-- 値の観測から篩を導入する。値の項について篩が事実から導けることを求める（核の V-Refine）。 -/
    | refine {v a q t s} : ArgVal D B C Γ0 k Γ Φ v a → v.toTerm? = some t → a.HasSort s →
        Pred.Sorted Γ (some a) q → Pred.WF (Γ.length + 1) q → Entails [] .empty Γ.sortTable (Γ.facts ++ Φ) (q.open t) →
        Ty.Declared D.core C Γ a → Pred.Declared D.core C Γ (some a) q →
        ArgVal D B C Γ0 k Γ Φ v (.refined a q)

  /-- リストの要素の値。各要素は自分の型から要素の型へ部分型で入る。 -/
  inductive ArgElems (D : Declarations) (B : Builtins) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
      List Val → Ty → Prop
    | nil {a} : ArgElems D B C Γ0 k Γ Φ [] a
    | cons {v b a vs} : ArgVal D B C Γ0 k Γ Φ v b → Ty.LeQ D.core [] .empty Γ Φ b a → ArgElems D B C Γ0 k Γ Φ vs a →
        ArgElems D B C Γ0 k Γ Φ (v :: vs) a

  /-- 構成子の欄の値。各欄は自分の型から欄の型へ部分型で入る。 -/
  inductive ArgFields (D : Declarations) (B : Builtins) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
      List Val → List Ty → Prop
    | nil : ArgFields D B C Γ0 k Γ Φ [] []
    | cons {v av a vs as} : Ty.Annotation D.core C Γ a → ArgVal D B C Γ0 k Γ Φ v av →
        Ty.LeQ D.core [] .empty Γ Φ av a → ArgFields D B C Γ0 k Γ Φ vs as →
        ArgFields D B C Γ0 k Γ Φ (v :: vs) (a :: as)
end

/-- 実引数の値の列を依存列に沿って渡す。各値は自分の型から引数の型へ部分型で入り、後続の型は渡した値で具体化する。 -/
inductive ValsTel (D : Declarations) (B : Builtins) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
    List Val → Tel → Ty → Eff → Prop
  | done {a e} : Ty.Annotation D.core C Γ (.dependentFn (.done a e)) →
      ValsTel D B C Γ0 k Γ Φ [] (.done a e) a e
  | param {name a rest v av vs r e} : Ty.Annotation D.core C Γ a → ArgVal D B C Γ0 k Γ Φ v av →
      Ty.LeQ D.core [] .empty Γ Φ av a →
      ValsTel D B C Γ0 k Γ Φ vs (Tel.bind (Tel.argumentsEnv v) rest) r e →
      ValsTel D B C Γ0 k Γ Φ (v :: vs) (.param name a rest) r e

/-- 実引数の値の列を、依存しない型の列へ一つずつ部分型で渡す。 -/
inductive ValsTys (D : Declarations) (B : Builtins) (C : TypeCtx) (Γ0 : Ctx) (k : Nat) (Γ : Ctx) (Φ : List Pred) :
    List Val → List Ty → Prop
  | nil : ValsTys D B C Γ0 k Γ Φ [] []
  | cons {v av a vs as} : Ty.Annotation D.core C Γ a → ArgVal D B C Γ0 k Γ Φ v av → Ty.LeQ D.core [] .empty Γ Φ av a →
      ValsTys D B C Γ0 k Γ Φ vs as → ValsTys D B C Γ0 k Γ Φ (v :: vs) (a :: as)

/-- view が将来の構成子を許す data 型へ、未知の構成子を加えたプログラム。 -/
structure ViewFutureExtension (view : CoverageView) (P P' : Refinement.Program) : Prop where
  keep : ∀ c cd, P.cons c = some cd → P'.cons c = some cd
  future : ∀ c cd, P'.cons c = some cd → P.cons c = none → view cd.data = true
  same : P' = { P with cons := P'.cons }

/-- ソースの照合の網羅性。view が将来の形を許す data 型に未知の構成子を加えたどのプログラムでも網羅する。
既定の `closedView` では核の網羅性と同値である。 -/
def ViewExhaustive (D : Declarations) (view : CoverageView) (a : Ty) (ps : List Pat) : Prop :=
  ∀ P' : Refinement.Program, ViewFutureExtension view D.core P' → Exhaustive P' a ps

/-- 直接の呼出しの頭の型付け。頭の値を束縛せずに呼ぶ式（名前付き関数・組み込みの関数・操作・外部関数・メソッド）が、
辞書を含む全引数の依存列 t を持つ。辞書 ds は値の引数より前に渡す。 -/
inductive CallHeadTy (D : Declarations) (B : Builtins) (Q : NoFailCtx) (C : TypeCtx) (Γ : Ctx) :
    Expr → Tel → List DictEv → Prop
  | fn {f fd ts es rs} : D.funs f = some fd → fd.dictParams = [] → NamesWF fd.coreNames fd.coreParams →
      RangesFit rs fd.rangeParams →
      Admissible B C Γ.length (TypeCtx.constraints fd.tparams) fd.neffs
        (Qsig fd.coreParams fd.ret fd.eff) Q ts es fd.eff →
      SignatureInstance D.core C Γ (rangeTel rs fd.tel) (TypeCtx.kinds fd.tparams) ts es →
      CallHeadTy D B Q C Γ (.funName f ts es (rs.map RangeIx.fixed)) (instantiatedTel (rangeTel rs fd.tel) ts es) []
  | fnDicts {f fd ts es ds names ps rt et rs} : D.funs f = some fd → fd.dictParams ≠ [] →
      NamesWF fd.coreNames fd.coreParams → RangesFit rs fd.rangeParams →
      Admissible B C Γ.length (TypeCtx.constraints fd.tparams) fd.neffs
        (Qsig fd.coreParams fd.ret fd.eff) Q ts es fd.eff →
      SignatureInstance D.core C Γ (rangeTel rs fd.tel) (TypeCtx.kinds fd.tparams) ts es →
      CallHeadTy D B Q C Γ (.funDicts f ts es ds names ps rt et (rs.map RangeIx.fixed))
        (instantiatedTel (rangeTel rs fd.tel) ts es) ds
  | prim {b s ts es rs} : B.sig b = some s → B.RangeAdmissible b s rs →
      NamesWF s.names s.params → PrimitiveAdmissible C Γ.length s Q ts es →
      SignatureInstance D.core C Γ (Tel.instR rs s.tel) (TypeCtx.kinds s.tparams) ts es →
      CallHeadTy D B Q C Γ (.primName b ts es (rs.map RangeIx.fixed))
        (instantiatedTel (Tel.instR rs s.tel) ts es) []
  | opRanges {o od ts rs} : D.ops o = some od → od.dictParams = [] → NamesWF od.names od.params →
      SatAll B C ts od.tparams →
      SignatureInstance D.core C Γ (od.instTel rs) (List.replicate od.tparams.length .value) ts [] → RangesFit rs od.rkinds →
      CallHeadTy D B Q C Γ (.opName o ts (rs.map RangeIx.fixed)) (instantiatedTel (od.instTel rs) ts []) []
  | opDictsRanges {o od ts ds names ps rt et rs} : D.ops o = some od → od.dictParams ≠ [] → NamesWF od.names od.params →
      SatAll B C ts od.tparams →
      SignatureInstance D.core C Γ (od.instTel rs) (List.replicate od.tparams.length .value) ts [] → RangesFit rs od.rkinds →
      CallHeadTy D B Q C Γ (.opDicts o ts ds names ps rt et (rs.map RangeIx.fixed)) (instantiatedTel (od.instTel rs) ts []) ds
  | methRanges {d cl τ cd m ms ss es us names ps rt et rs} :
      DictEv.HasType D B C Γ d (.dict cl τ) → D.classes cl = some cd → cd.methods m = some ms →
      NamesWF ms.names ms.params → SatAll B C ss (TypeCtx.constraints ms.tparams) →
      SignatureInstance D.core C Γ (ms.instTel rs) (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es →
      MethodRowsAdmissible C Γ.length Q ms es → RangesFit rs ms.rkinds →
      CallHeadTy D B Q C Γ (.methName d m ss es us names ps rt et (rs.map RangeIx.fixed)) (instantiatedTel (ms.instTel rs) (ss ++ [τ]) es) us
  /-- 01-12「Core calculus formalization with refinements」: 外部関数の名前。依存列は宣言の依存列を型引数で具体化したもので、辞書を持たない。 -/
  | external {f d ts} : D.core.externalFunction f = some d → ExternalCallAdmissible D.core B C d ts →
      CallHeadTy D B Q C Γ (.externalName f ts) (Tel.bind (typeEnv ts) d.parameters) []

/-- 範囲パラメータを持たない操作は、空列の一般規則を使う。 -/
theorem CallHeadTy.op {D B Q C Γ o od ts}
    (ho : D.ops o = some od) (hd : od.dictParams = []) (hn : NamesWF od.names od.params)
    (ha : SatAll B C ts od.tparams)
    (hs : SignatureInstance D.core C Γ od.tel (List.replicate od.tparams.length .value) ts [])
    (hk : od.rkinds = []) :
    CallHeadTy D B Q C Γ (.opName o ts) (instantiatedTel od.tel ts []) [] :=
  .opRanges (rs := []) ho hd hn ha hs (RangesFit.nil_iff.mpr hk)

/-- 辞書付き操作の空列の系。 -/
theorem CallHeadTy.opDicts {D B Q C Γ o od ts ds names ps rt et}
    (ho : D.ops o = some od) (hd : od.dictParams ≠ []) (hn : NamesWF od.names od.params)
    (ha : SatAll B C ts od.tparams)
    (hs : SignatureInstance D.core C Γ od.tel (List.replicate od.tparams.length .value) ts [])
    (hk : od.rkinds = []) :
    CallHeadTy D B Q C Γ (.opDicts o ts ds names ps rt et) (instantiatedTel od.tel ts []) ds :=
  .opDictsRanges (rs := []) ho hd hn ha hs (RangesFit.nil_iff.mpr hk)

/-- 範囲パラメータを持たないメソッドの頭は、空の範囲列で一般の規則を使う。 -/
theorem CallHeadTy.meth {D B Q C Γ d cl τ cd m ms ss es us names ps rt et}
    (hd : DictEv.HasType D B C Γ d (.dict cl τ)) (hc : D.classes cl = some cd)
    (hm : cd.methods m = some ms) (hn : NamesWF ms.names ms.params)
    (hs : SatAll B C ss (TypeCtx.constraints ms.tparams))
    (hi : SignatureInstance D.core C Γ ms.tel
      (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es)
    (hr : MethodRowsAdmissible C Γ.length Q ms es) (hkr : ms.rkinds = []) :
    CallHeadTy D B Q C Γ (.methName d m ss es us names ps rt et) (instantiatedTel ms.tel (ss ++ [τ]) es) us :=
  .methRanges (rs := []) hd hc hm hn hs hi hr (RangesFit.nil_iff.mpr hkr)

/-- メソッドの頭から、辞書の選択と具体化した署名を取り出す。 -/
theorem CallHeadTy.meth_ranges_view {D B Q C Γ d m ss es us names ps rt et xs t ds}
    (h : CallHeadTy D B Q C Γ (.methName d m ss es us names ps rt et xs) t ds) :
    ∃ cl τ cd ms rs,
      DictEv.HasType D B C Γ d (.dict cl τ) ∧ D.classes cl = some cd ∧ cd.methods m = some ms ∧
      NamesWF ms.names ms.params ∧ SatAll B C ss (TypeCtx.constraints ms.tparams) ∧
      SignatureInstance D.core C Γ (ms.instTel rs)
        (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es ∧
      MethodRowsAdmissible C Γ.length Q ms es ∧ RangesFit rs ms.rkinds ∧
      xs = rs.map RangeIx.fixed ∧ t = instantiatedTel (ms.instTel rs) (ss ++ [τ]) es ∧ ds = us := by
  cases h with
  | methRanges hd hc hm hn hs hi hr hfit =>
    exact ⟨_, _, _, _, _, hd, hc, hm, hn, hs, hi, hr, hfit, rfl, rfl, rfl⟩

/-- 選ばれるメソッドの種類列が空なら、頭の実引数列も空である。 -/
theorem CallHeadTy.meth_ranges_nil {D B Q C Γ d m ss es us names ps rt et xs t ds}
    (h : CallHeadTy D B Q C Γ (.methName d m ss es us names ps rt et xs) t ds)
    (hk : ∀ cl cd, D.classes cl = some cd → ∀ ms, cd.methods m = some ms → ms.rkinds = []) :
    xs = [] := by
  obtain ⟨cl, τ, cd, ms, rs, _, hc, hm, _, _, _, _, hfit, hxs, _, _⟩ := h.meth_ranges_view
  have hn := hfit.1
  rw [hk cl cd hc ms hm, List.length_nil] at hn
  have hrs := List.eq_nil_of_length_eq_zero hn
  simpa only [hrs, List.map_nil] using hxs

/-- 空の範囲列の頭は、元の署名と空の種類列を持つ。 -/
theorem CallHeadTy.meth_no_ranges_view {D B Q C Γ d m ss es us names ps rt et t ds}
    (h : CallHeadTy D B Q C Γ (.methName d m ss es us names ps rt et) t ds) :
    ∃ cl τ cd ms,
      DictEv.HasType D B C Γ d (.dict cl τ) ∧ D.classes cl = some cd ∧ cd.methods m = some ms ∧
      NamesWF ms.names ms.params ∧ SatAll B C ss (TypeCtx.constraints ms.tparams) ∧
      SignatureInstance D.core C Γ ms.tel
        (TypeCtx.kinds ms.tparams ++ [cd.argumentKind]) (ss ++ [τ]) es ∧
      MethodRowsAdmissible C Γ.length Q ms es ∧ ms.rkinds = [] ∧
      t = instantiatedTel ms.tel (ss ++ [τ]) es ∧ ds = us := by
  obtain ⟨cl, τ, cd, ms, rs, hd, hc, hm, hn, hs, hi, hr, hfit, hxs, ht, hds⟩ := h.meth_ranges_view
  have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by simpa only [List.length_nil, List.length_map] using
    (congrArg List.length hxs).symm)
  subst rs
  exact ⟨cl, τ, cd, ms, hd, hc, hm, hn, hs, hi, hr, RangesFit.nil_iff.mp hfit, ht, hds⟩

/-- 選んだ組込みの操作一覧に属する発行専用の関数を、処理する節として書かない。
利用者の操作一覧を選んだラベルと、それ以外の種類の組込みはこの条件で断らない。 -/
def ClauseAllowed (D : Declarations) (B : Builtins) (o : OpRef) : Prop :=
  ∀ b s l bs, o = .prim b → B.sig b = some s → D.effects l = none →
    B.effects l = some bs → b ∈ bs → s.kind ≠ .pathBases

/-- 穴を含む引数のうち、固定の式の個数。 -/
def HoleArgs.fixedCount : HoleArgs → Nat
  | .nil => 0
  | .expr _ _ _ rest => rest.fixedCount + 1
  | .hole _ _ _ rest => rest.fixedCount

/-- 穴のラムダの本体で、固定の式を全て束縛した後の実引数の値（ソース順）。固定の式は右に残る固定の式の個数の変数、
穴は m 個の固定の式の下へ移したラムダの引数である。 -/
def HoleArgs.argVals (m : Nat) : HoleArgs → List Val
  | .nil => []
  | .expr _ _ _ rest => .var rest.fixedCount :: rest.argVals m
  | .hole _ _ _ rest => .var (rest.holeTypes.length + m) :: rest.argVals m

/-- 01-12「List spread」の連結の型付け。脱糖がすべての要素と展開の式を k 個の束縛にした文脈 Γ' で、展開の前の値・展開の
値・後の値から連結の結果を作る。空の側の連結は作らず、両側が非空なら最初の連結の結果を束縛して二度目を呼ぶ。
連結の頭 f は元の文脈 Γ で依存列 t と辞書 ds を持つ。 -/
inductive SpreadTy (D : Declarations) (B : Builtins) (C : TypeCtx) (Γ : Ctx) (t : Tel) (ds : List DictEv) (k : Nat)
    (Γ' : Ctx) (Φ' : List Pred) : List Val → Val → List Val → Ty → Eff → Prop
  | only {s b0 b e} : ArgVal D B C Γ k Γ' Φ' s b0 → Ty.LeQ D.core [] .empty Γ' Φ' b0 b → Ty.Annotation D.core C Γ' b →
      SpreadTy D B C Γ t ds k Γ' Φ' [] s [] b e
  | front {s x xs r e' b e} :
      ValsTel D B C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [s, .list (x :: xs)]) (Tel.shiftV k 0 t) r e' →
      Ty.LeQ D.core [] .empty Γ' Φ' r b → Eff.Covers Γ' Φ' e e' → Ty.Annotation D.core C Γ' b →
      SpreadTy D B C Γ t ds k Γ' Φ' [] s (x :: xs) b e
  | back {y ys s r e' b e} :
      ValsTel D B C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), s]) (Tel.shiftV k 0 t) r e' →
      Ty.LeQ D.core [] .empty Γ' Φ' r b → Eff.Covers Γ' Φ' e e' → Ty.Annotation D.core C Γ' b →
      SpreadTy D B C Γ t ds k Γ' Φ' (y :: ys) s [] b e
  | middle {y ys s x xs r1 e1 r2 e2 b e} :
      ValsTel D B C Γ k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [.list (y :: ys), s]) (Tel.shiftV k 0 t)
        r1 e1 →
      Ordinary r1 → Ty.Annotation D.core C Γ' r1 → Eff.Covers Γ' Φ' e e1 →
      ValsTel D B C Γ (k + 1) (Γ'.extend r1) (Φ'.map Pred.lift)
        (ds.map (fun d => d.toVal.rename (· + (k + 1))) ++ [.var 0, .list (Val.renameList (· + 1) (x :: xs))])
        (Tel.shiftV (k + 1) 0 t) r2 e2 →
      Ty.LeQ D.core [] .empty (Γ'.extend r1) (Φ'.map Pred.lift) r2 (b.shiftV 1 0) →
      Eff.Covers (Γ'.extend r1) (Φ'.map Pred.lift) (Eff.shiftV 1 0 e) e2 → Ty.Annotation D.core C Γ' b →
      SpreadTy D B C Γ t ds k Γ' Φ' (y :: ys) s (x :: xs) b e

/-- 01-12「String interpolation」の連結。左の値と、depth 個の中間の束縛の下へ移した右の値を、文字列の連結の組み込みの関数で
左から結ぶ。最後の連結だけを束縛しない。 -/
inductive JoinTy (D : Declarations) (B : Builtins) (C : TypeCtx) (Γ0 : Ctx) (tadd : Tel) :
    Nat → Ctx → List Pred → Nat → Val → List Val → Eff → Prop
  | last {k Γ' Φ' depth left right r e' e} :
      ValsTel D B C Γ0 k Γ' Φ' [left, right.rename (· + depth)] (Tel.shiftV k 0 tadd) r e' →
      Ty.LeQ D.core [] .empty Γ' Φ' r (.base .string) → Eff.Covers Γ' Φ' e e' →
      JoinTy D B C Γ0 tadd k Γ' Φ' depth left [right] e
  | step {k Γ' Φ' depth left right x xs r e' e} :
      ValsTel D B C Γ0 k Γ' Φ' [left, right.rename (· + depth)] (Tel.shiftV k 0 tadd) r e' →
      Ordinary r → Ty.Annotation D.core C Γ' r → Eff.Covers Γ' Φ' e e' →
      JoinTy D B C Γ0 tadd (k + 1) (Γ'.extend r) (Φ'.map Pred.lift) (depth + 1) (.var 0) (x :: xs) (Eff.shiftV 1 0 e) →
      JoinTy D B C Γ0 tadd k Γ' Φ' depth left (right :: x :: xs) e

/-- 補間の部分の連結。部分が無ければ空の文字列、一つならその値、二つ以上なら連結の組み込みの関数で結ぶ。 -/
inductive JoinPartsTy (D : Declarations) (B : Builtins) (Q : NoFailCtx) (C : TypeCtx) (Γ0 : Ctx) (opPrim : OpPrim) :
    Nat → Ctx → List Pred → List Val → Eff → Prop
  | empty {k Γ' Φ' e} : JoinPartsTy D B Q C Γ0 opPrim k Γ' Φ' [] e
  | single {k Γ' Φ' v b0 e} : ArgVal D B C Γ0 k Γ' Φ' v b0 → Ty.LeQ D.core [] .empty Γ' Φ' b0 (.base .string) →
      JoinPartsTy D B Q C Γ0 opPrim k Γ' Φ' [v] e
  | many {k Γ' Φ' v x xs b tadd e} : opPrim (.binary .add) (.base .string) = some (b, []) →
      CallHeadTy D B Q C Γ0 (.primName b [] [] []) tadd [] →
      JoinTy D B C Γ0 tadd k Γ' Φ' 0 v (x :: xs) e →
      JoinPartsTy D B Q C Γ0 opPrim k Γ' Φ' (v :: x :: xs) e

/-- 01-12「String interpolation」の部分の型付け。式の値は束縛済みで、変換の頭 fs を元の文脈 Γ0 で型付ける。変換の結果を一つずつ
束縛し、集めた部分 acc を最後に連結する。 -/
inductive InterpTy (D : Declarations) (B : Builtins) (Q : NoFailCtx) (C : TypeCtx) (Γ0 : Ctx) (opPrim : OpPrim) :
    Nat → Ctx → List Pred → List InterpPart → List Val → Exprs → List Val → Eff → Prop
  | done {k Γ' Φ' vs fs acc e} : JoinPartsTy D B Q C Γ0 opPrim k Γ' Φ' acc e →
      InterpTy D B Q C Γ0 opPrim k Γ' Φ' [] vs fs acc e
  | text {k Γ' Φ' s ps vs fs acc e} :
      InterpTy D B Q C Γ0 opPrim k Γ' Φ' ps vs fs (if s = "" then acc else acc ++ [.const (.string s)]) e →
      InterpTy D B Q C Γ0 opPrim k Γ' Φ' (.text s :: ps) vs fs acc e
  | stringExpr {k Γ' Φ' ps v vs fs acc e} :
      InterpTy D B Q C Γ0 opPrim k Γ' Φ' ps vs fs (acc ++ [v]) e →
      InterpTy D B Q C Γ0 opPrim k Γ' Φ' (.stringExpr :: ps) (v :: vs) fs acc e
  | converted {k Γ' Φ' c ps v vs f fs acc t ds r e' e} :
      CallHeadTy D B Q C Γ0 f t ds →
      ValsTel D B C Γ0 k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ [v]) (Tel.shiftV k 0 t) r e' →
      Ordinary r → Ty.Annotation D.core C Γ' r → Eff.Covers Γ' Φ' e e' →
      InterpTy D B Q C Γ0 opPrim (k + 1) (Γ'.extend r) (Φ'.map Pred.lift) ps (Val.renameList (· + 1) vs) fs
        (Val.renameList (· + 1) acc ++ [.var 0]) (Eff.shiftV 1 0 e) →
      InterpTy D B Q C Γ0 opPrim k Γ' Φ' (.converted c :: ps) (v :: vs) (.cons f fs) acc e
  | formatted {k Γ' Φ' c spec ps v vs f fs acc t ds r e' e} :
      CallHeadTy D B Q C Γ0 f t ds →
      ValsTel D B C Γ0 k Γ' Φ' (ds.map (fun d => d.toVal.rename (· + k)) ++ v :: spec.arguments) (Tel.shiftV k 0 t)
        r e' →
      Ordinary r → Ty.Annotation D.core C Γ' r → Eff.Covers Γ' Φ' e e' →
      InterpTy D B Q C Γ0 opPrim (k + 1) (Γ'.extend r) (Φ'.map Pred.lift) ps (Val.renameList (· + 1) vs) fs
        (Val.renameList (· + 1) acc ++ [.var 0]) (Eff.shiftV 1 0 e) →
      InterpTy D B Q C Γ0 opPrim k Γ' Φ' (.formatted c spec :: ps) (v :: vs) (.cons f fs) acc e

/-- 照合する値（腕の文脈の番号 0）の観測。値の型が sort を持つときだけ観測する。 -/
noncomputable def scrutObs (Γ : Ctx) : Option Term :=
  open Classical in if ∃ s, (Term.var 0).HasSort Γ s then some (.var 0) else none
end Benitoite.Release.Refinement.Surface
