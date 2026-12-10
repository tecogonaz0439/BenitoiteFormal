import Benitoite.Release.Refinement.Surface.CheckSupport
import Benitoite.Release.Refinement.Surface.CheckInferCertificates
import Benitoite.Release.Refinement.Surface.CheckFinite
import Benitoite.Release.Refinement.Surface.CheckOpenFormation
import Benitoite.Release.Refinement.Surface.CheckTablesBase
import Benitoite.Release.Refinement.Surface.CheckOpenArguments

/-! 依存する引数の束縛と、関数・実装の署名の有限検査。 -/
noncomputable section

namespace Benitoite.Release.Refinement.Surface.CheckDeclarations
open Check CheckCompare CheckAdmissible

/-- 型注釈の四名前空間の上限。 -/
def typeScopedCheck (q : CheckFormation.Input) (nr nt ne nv : Nat) (a : Ty) : Bool :=
  CheckFormation.wfTy q nr nt nv a && rowsTyCheck q.atoms ne a &&
    OpenRangeFormationCheck.ty q.atoms nr a

theorem typeScopedCheck_sound {q nr nt ne nv a} (ha : a.Support (· ∈ q.atoms))
    (h : typeScopedCheck q nr nt ne nv a = true) :
    a.SourceScoped nr nt ne nv := by
  simp only [typeScopedCheck, Bool.and_eq_true] at h
  exact ⟨CheckFormation.wfTy_sound ha h.1.1, (rowsTyCheck_spec ne a ha).mp h.1.2,
    OpenRangeFormationCheck.ty_sound ha h.2⟩

/-- 本体の有無にかかわらず、格納する依存列の範囲・行・kind・注釈を検査する。 -/
def signatureScopedCheck (q : CheckFormation.Input) (P : Refinement.Program)
    (ks : List Scope.Domain.Kind) (C : TypeCtx) (ne : Nat) (t : Tel) : Bool :=
  rowsTelCheck q.atoms ne t && OpenRangeFormationCheck.tel q.atoms ks.length t &&
    CheckFormation.kindTy q P (TypeCtx.kinds C) (.dependentFn t) .value &&
    CheckOpenFormation.annotation q ks P C [] [] (.dependentFn t)

theorem signatureScopedCheck_sound {q P ks C ne t} (hq : q.Sound P)
    (ht : t.Support (· ∈ q.atoms)) (h : signatureScopedCheck q P ks C ne t = true) :
    SignatureScopedR P ks C ne t := by
  simp only [signatureScopedCheck, Bool.and_eq_true] at h
  have rows := (rowsTelCheck_spec ne t ht).mp h.1.1.1
  have ranges := OpenRangeFormationCheck.tel_sound ht h.1.1.2
  have kind := CheckFormation.kindTy_sound hq.ctors h.1.2
  have annotation := CheckOpenFormation.annotation_sound (a := .dependentFn t)
    hq (Check.CtxSupport.empty _) ht h.2
  exact ⟨⟨annotation.wf, rows, ranges⟩, rows, kind, annotation⟩

structure DefSupport (q : Check.Input) (d : Def) : Prop where
  signature : d.toFunDecl.tel.Support (· ∈ q.formation.atoms)
  body : Check.BlockSupport q d.body

structure ImplSupport (q : Check.Input) (id : ImplDecl) : Prop where
  target : id.target.Support (· ∈ q.formation.atoms)
  methods : ∀ m body, id.methods m = some body → Check.BlockSupport q body
  supers : ∀ s u, id.supers s = some u → CheckArguments.DictSupport q.formation.atoms u

/-- 検査対象の部分関数に実在する全ての欄が、有限の一覧に現れる。 -/
structure ImplNamesComplete (q : Check.Input) (id : ImplDecl) : Prop where
  methods : ∀ cd, q.D.classes id.cls = some cd → ∀ m,
    (id.methods m).isSome = true ∨ (cd.methods m).isSome = true → m ∈ q.methods
  supers : ∀ s u, id.supers s = some u → s ∈ q.supers

/-- メソッドの実名は、同じ宣言の契約名と位置ごとに一致する。 -/
def ContractsMatch (q : Check.Input) (i : ImplName) (id : ImplDecl) : Prop :=
  ∀ cd, q.D.classes id.cls = some cd → ∀ m ms, cd.methods m = some ms →
    q.methodParamNames i m = ms.names

abbrev BlockChecker := Check.Input → List Bool → TypeCtx → Ctx → List Pred → List Nat → Block → Ty → Eff → Bool

def BlockCheckerSound (check : BlockChecker) : Prop :=
  ∀ {q rows C Γ Φ path body a e}, q.Sound → CheckFormation.CtxSupport q.formation.atoms Γ →
    Check.BlockSupport q body → a.Support (· ∈ q.formation.atoms) → e.Support (· ∈ q.formation.atoms) →
    check q rows C Γ Φ path body a e = true →
    HasBlockQ q.D q.B q.opPrim (NoFailCtxOf rows) [] C Γ Φ (some a) .tail body a e

/-- 依存列の引数を宣言順に束縛し、結果の位置で本体を検査する。 -/
def checkBodyTel (check : BlockChecker) (q : Check.Input) (rows : List Bool) (C : TypeCtx)
    (Γ : Ctx) (Φ : List Pred) (path : List Nat) : Tel → Block → Bool
  | .done a e, body => check q rows C Γ Φ path body a e
  | .param _ a rest, body => checkBodyTel check q rows C (Γ.extend a) (Φ.map Pred.lift) path rest body

/-- 同じ依存列の末尾で一致する検査器は、引数の束縛下でも一致する。 -/
theorem checkBodyTel_congr {f g : BlockChecker} {q rows C path body}
    (he : ∀ Γ Φ a e, f q rows C Γ Φ path body a e = g q rows C Γ Φ path body a e)
    (t : Tel) (Γ : Ctx) (Φ : List Pred) :
    checkBodyTel f q rows C Γ Φ path t body = checkBodyTel g q rows C Γ Φ path t body := by
  cases t with
  | done a e => exact he Γ Φ a e
  | param n a rest => exact checkBodyTel_congr he rest (Γ.extend a) (Φ.map Pred.lift)

theorem checkBodyTel_sound {check : BlockChecker} (hs : BlockCheckerSound check) {q rows C Γ Φ path t body}
    (hq : q.Sound) (hΓ : CheckFormation.CtxSupport q.formation.atoms Γ)
    (ht : t.Support (· ∈ q.formation.atoms)) (hb : Check.BlockSupport q body)
    (h : checkBodyTel check q rows C Γ Φ path t body = true) :
    BodyTy q.D q.B q.opPrim (NoFailCtxOf rows) C Γ Φ t body := by
  cases t with
  | done a e => exact .done (hs hq hΓ hb ht.1 ht.2 h)
  | param name a rest => exact .param (checkBodyTel_sound hs hq (hΓ.extend ht.1) ht.2 hb h)

private theorem require_ok {path reason ok} (h : Check.require path reason ok = .ok ()) : ok = true := by
  unfold Check.require at h
  split at h
  · assumption
  · cases h

/-- 定義の名前・形成・署名の行と、本体の依存列を照合する。 -/
def checkDefWith (check : BlockChecker) (q : Check.Input) (path : List Nat) (d : Def) : Check.Result Unit :=
  Check.require path "function declaration or body is invalid"
    (decide (d.rangeParams = []) && (decide (NamesWF d.coreNames d.coreParams) &&
      (rowsTelCheck q.formation.atoms d.neffs d.toFunDecl.tel &&
        (CheckFormation.kindTy q.formation q.D.core (TypeCtx.kinds d.tparams) (.dependentFn d.toFunDecl.tel) .value &&
          (Check.annotation q d.tparams [] (path ++ [0]) (.dependentFn d.toFunDecl.tel) &&
            checkBodyTel check q (telQ d.neffs d.toFunDecl.tel) d.tparams [] [] (path ++ [1]) d.toFunDecl.tel d.body)))))

theorem checkDefWith_sound {check : BlockChecker} (hs : BlockCheckerSound check) {q path d}
    (hq : q.Sound) (hd : DefSupport q d)
    (h : checkDefWith check q path d = .ok ()) : d.WellTyped q.D q.B q.opPrim := by
  have hcheck := Bool.and_eq_true_iff.mp (require_ok h)
  have hnil : d.rangeParams = [] := of_decide_eq_true hcheck.1
  apply (Def.wellTyped_no_ranges hnil).mpr
  have hh := hcheck.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have hr := (rowsTelCheck_spec d.neffs d.toFunDecl.tel hd.signature).mp hh.2.1
  have hQ : NoFailCtxOf (telQ d.neffs d.toFunDecl.tel) = QTel d.toFunDecl.tel :=
    funext fun i => propext (telQ_scoped hr i)
  refine ⟨hh.1, CheckFormation.kindTy_sound hq.formation.ctors hh.2.2.1,
    Check.annotation_sound hq (Check.CtxSupport.empty _) hd.signature hh.2.2.2.1, ?_⟩
  apply Or.inl
  rw [← hQ]
  exact checkBodyTel_sound hs hq (Check.CtxSupport.empty _) hd.signature hd.body hh.2.2.2.2

/-- 型パラメータの挿入を有限支持で正規化する。 -/
def shiftType (q : Check.Input) (k : Nat) (a : Ty) : Ty := (shiftTypes k 0 a).normWith q.formation.atoms

private theorem shiftType_eq {q k a} (ha : a.Support (· ∈ q.formation.atoms)) : shiftType q k a = a.shift k 0 := by
  simp only [shiftType, Ty.shift, Ty.bind, Ty.rawBind_shiftTypes]
  exact Ty.normWith_eq_norm _ _ (Ty.rawShift_support _ _ _ ha)

/-- メソッドの自己型を具体化し、辞書の引数の下へ移す。 -/
def methodTel (q : Check.Input) (id : ImplDecl) (ms : MethSig) : Tel :=
  Tel.shiftV id.dictTys.length 0 (Tel.normWith q.formation.atoms
    (Tel.rawBind (typeEnvAt ms.tparams.length [id.target] []) ms.tel))

private theorem methodTel_checked {q id ms} (hi : id.target.Support (· ∈ q.formation.atoms))
    (hm : ms.tel.Support (· ∈ q.formation.atoms)) :
    methodTel q id ms = Tel.shiftV id.dictTys.length 0 (Tel.bind (typeEnvAt ms.tparams.length [id.target] []) ms.tel) ∧
      (methodTel q id ms).Support (· ∈ q.formation.atoms) := by
  have hr : (Tel.rawBind (typeEnvAt ms.tparams.length [id.target] []) ms.tel).Support (· ∈ q.formation.atoms) :=
    Tel.rawBind_support _ _ _ _ hm (typeEnvAt_support_of_imp _ _ _ (by intro a h; simp only [List.mem_singleton] at h; exact h ▸ hi)
      (by simp) (fun _ h => h))
  have he := Tel.normWith_eq_norm q.formation.atoms _ hr
  refine ⟨by simp only [methodTel, he, Tel.bind], ?_⟩
  simp only [methodTel, he]
  exact Check.tel_shift_support (Tel.norm_support _ hr) _ _

private theorem implDicts_support (q : Check.Input) (id : ImplDecl) : Ty.SupportList (· ∈ q.formation.atoms) id.dictTys := by
  apply Ty.SupportList.iff.mpr
  intro a ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  trivial

private theorem shiftedDicts_support (q : Check.Input) (id : ImplDecl) (k : Nat) :
    Ty.SupportList (· ∈ q.formation.atoms) (id.dictTys.map (shiftType q k)) := by
  apply Ty.SupportList.iff.mpr
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rw [shiftType_eq (Ty.SupportList.iff.mp (implDicts_support q id) b hb)]
  exact Ty.shift_support _ _ _ (Ty.SupportList.iff.mp (implDicts_support q id) b hb)

private theorem shiftedDicts_eq (q : Check.Input) (id : ImplDecl) (k : Nat) :
    id.dictTys.map (shiftType q k) = id.dictTys.map (Ty.shift k 0) :=
  List.map_congr_left fun a ha => shiftType_eq (Ty.SupportList.iff.mp (implDicts_support q id) a ha)

/-- メソッドの宣言した範囲文脈とview・証明上限を同じ入力に保つ。 -/
def methodInput (q : Check.Input) (i : ImplName) (m : MethName)
    (ms : MethSig) (view : CoverageView) (ks : List Scope.Domain.Kind := []) : Check.Input :=
  {q with
    D := q.D.withView view
    proofSteps := q.methodSteps i m
    formation := {q.formation with rangeKinds := implMethodRanges ks ms}}

theorem methodInput_sound {q i m ms view ks} (h : q.Sound) : (methodInput q i m ms view ks).Sound :=
  ⟨⟨h.formation.ctors, h.formation.fields⟩, (h.withView view).tables,
    h.sat, h.admits, h.ranges, h.operators⟩

/-- 各メソッドについて、存在の一致・実名・行・本体を検査する。 -/
def checkMethods (check : BlockChecker) (q : Check.Input) (i : ImplName) (path : List Nat)
    (id : ImplDecl) (cd : ClassDecl) (views : MethName → CoverageView) : Bool :=
  q.methods.all fun m => match cd.methods m, id.methods m with
  | none, none => true
  | some ms, some body =>
      let bodyQ := methodInput q i m ms (views m) id.rparams
      -- 範囲パラメータを持つ実装では、自身の範囲パラメータを持たないメソッドだけを検査する。
      decide (id.rparams = [] ∨ ms.rkinds = []) &&
      decide (q.methodParamNames i m = ms.names) &&
        (decide (NamesWF ms.names ms.params) &&
          (rowsTelCheck q.formation.atoms ms.neffs ms.tel &&
            checkBodyTel check bodyQ (telQ ms.neffs ms.tel) (ms.tparams ++ TypeCtx.values id.tparams)
              (bindParams [] (id.dictTys.map (shiftType q ms.tparams.length))) []
              (path ++ [q.methods.idxOf m]) (methodTel q id ms) body))
  | _, _ => false

/-- ソースの辞書から案内を計算する。失敗時の既定案内も独立の辞書検査を通らなければ受理しない。 -/
def superGuide (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (path : List Nat) (d : DictEv) : CheckArguments.DictGuide :=
  match CheckInfer.inferDict q C Γ path d with
  | none => .local
  | some (_, g) => CheckFinite.dictionaryGuide q.formation.atoms g

private theorem superGuide_support (q : Check.Input) (C : TypeCtx) (Γ : Ctx) (path : List Nat) (d : DictEv) :
    (superGuide q C Γ path d).Support q.formation.atoms := by
  unfold superGuide
  split
  · trivial
  · exact CheckFinite.dictionaryGuide_support _ _

/-- 上位の辞書を、範囲文脈の空の辞書の検査で検査する。範囲で量化した実装の辞書へ閉じた範囲の列を渡す形
（`implement[range R: k] C[O[R]]` の実装を上位の辞書に選んだ場合）も、この検査で型付ける。 -/
def superDict (q : Check.Input) (path : List Nat) (id : ImplDecl) (s : ClassName) (d : DictEv) : Bool :=
  let C := TypeCtx.values id.tparams
  let Γ := bindParams [] id.dictTys
  let g := superGuide q C Γ path d
  CheckArguments.dict q.formation q.D q.B q.satDec C Γ path d (.dict s id.target) g ||
    CheckOpenArguments.dict {q.formation with rangeKinds := []} q.D q.builtinSource q.satDec C Γ path d
      (.dict s id.target) g

/-- 上位の辞書の有無と、宣言された全ての辞書の型を検査する。 -/
def checkSupers (q : Check.Input) (path : List Nat) (id : ImplDecl) (cd : ClassDecl) : Bool :=
  -- 範囲パラメータを持つ実装は、上位の型クラスを持たない型クラスについてだけ検査する。
  (id.rparams.isEmpty || cd.supers.isEmpty) && ((q.supers.all fun s => decide ((id.supers s).isSome = decide (s ∈ cd.supers))) &&
    (cd.supers.all (fun s => q.supers.contains s) && cd.supers.all (fun s =>
      match id.supers s with
      | none => false
      | some d => superDict q (path ++ [q.supers.idxOf s]) id s d)))

def checkImplWith (check : BlockChecker) (q : Check.Input) (i : ImplName) (path : List Nat) (id : ImplDecl)
    (views : MethName → CoverageView) : Check.Result Unit :=
  Check.require path "implementation declaration or body is invalid" (match q.D.classes id.cls with
  | none => false
  | some cd =>
      CheckFormation.kindTy q.formation q.D.core (TypeCtx.kinds (TypeCtx.values id.tparams)) id.target cd.argumentKind &&
        (CheckFormation.annotations q.formation q.D.core (TypeCtx.values id.tparams) [] (path ++ [0]) id.dictTys &&
          (checkMethods check q i (path ++ [1]) id cd views && checkSupers q (path ++ [2]) id cd)))

/-- 本体検査器の同じ入力から、宣言した範囲文脈の有限導出を得る。 -/
def RangeBodyCheckerSound (check : BlockChecker) : Prop :=
  ∀ {q rows C Γ Φ path t body}, q.Sound → CheckVariance.CtorsComplete q.D.core q.ctorNames →
    CheckFormation.CtxSupport q.formation.atoms Γ → t.Support (· ∈ q.formation.atoms) →
    Check.BlockSupport q body → checkBodyTel check q rows C Γ Φ path t body = true →
    BodyTyR q.D q.B q.opPrim (NoFailCtxOf rows) q.formation.rangeKinds C Γ Φ t body

private theorem checkMethods_body {check : BlockChecker} (hs : RangeBodyCheckerSound check)
    {q i path id cd views m ms} (hq : q.Sound) (hi : ImplSupport q id)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames)
    (hcd : q.D.classes id.cls = some cd) (hm : cd.methods m = some ms) (hn : m ∈ q.methods)
    (h : checkMethods check q i path id cd views = true) :
    ∃ body, id.methods m = some body ∧ NamesWF ms.names ms.params ∧
      BodyTyR (q.D.withView (views m)) q.B q.opPrim (QTel ms.tel) (implMethodRanges id.rparams ms)
        (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))) []
        (Tel.shiftV id.dictTys.length 0
          (Tel.bind (typeEnvAt ms.tparams.length [implMethodTarget id.rparams id.target ms] []) ms.tel)) body := by
  have hc := List.all_eq_true.mp h m hn
  cases hb : id.methods m with
  | none => simp [hm, hb] at hc
  | some body =>
    simp only [hm, hb, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hA, hc1⟩, hc2⟩ := hc
    have hc := And.intro hc1 hc2
    rw [implMethodTarget_bind hA]
    have hmSupport := (hq.tables.methods _ _ _ _ hcd hm).2.2.2
    have ht := methodTel_checked hi.target hmSupport
    have hr := (rowsTelCheck_spec ms.neffs ms.tel hmSupport).mp hc.2.2.1
    have hQ : NoFailCtxOf (telQ ms.neffs ms.tel) = QTel ms.tel :=
      funext fun j => propext (telQ_scoped hr j)
    have hbody := hs (q := methodInput q i m ms (views m) id.rparams) (methodInput_sound hq) hcomplete
      (Check.CtxSupport.bind (Check.CtxSupport.empty _) (shiftedDicts_support q id ms.tparams.length))
      ht.2 (CheckSource.blockSupport_rangeKinds.mpr (hi.methods m body hb)) hc.2.2.2
    rw [ht.1, shiftedDicts_eq, hQ] at hbody
    exact ⟨body, rfl, hc.2.1, hbody⟩

private theorem checkMethods_body_closed {check : BlockChecker} (hs : BlockCheckerSound check)
    {q i path id cd views m ms} (hq : q.Sound) (hi : ImplSupport q id)
    (hk : ms.rkinds = []) (hik : id.rparams = []) (hcd : q.D.classes id.cls = some cd) (hm : cd.methods m = some ms)
    (hn : m ∈ q.methods)
    (h : checkMethods check q i path id cd views = true) :
    ∃ body, id.methods m = some body ∧ NamesWF ms.names ms.params ∧
      BodyTyR (q.D.withView (views m)) q.B q.opPrim (QTel ms.tel) (implMethodRanges id.rparams ms)
        (ms.tparams ++ TypeCtx.values id.tparams)
        (bindParams [] (id.dictTys.map (Ty.shift ms.tparams.length 0))) []
        (Tel.shiftV id.dictTys.length 0
          (Tel.bind (typeEnvAt ms.tparams.length [implMethodTarget id.rparams id.target ms] []) ms.tel)) body := by
  have hc := List.all_eq_true.mp h m hn
  cases hb : id.methods m with
  | none => simp [hm, hb] at hc
  | some body =>
    simp only [hm, hb, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hA, hc1⟩, hc2⟩ := hc
    have hc := And.intro hc1 hc2
    rw [implMethodTarget_bind hA]
    have hmSupport := (hq.tables.methods _ _ _ _ hcd hm).2.2.2
    have ht := methodTel_checked hi.target hmSupport
    have hr := (rowsTelCheck_spec ms.neffs ms.tel hmSupport).mp hc.2.2.1
    have hQ : NoFailCtxOf (telQ ms.neffs ms.tel) = QTel ms.tel :=
      funext fun j => propext (telQ_scoped hr j)
    have hbody := checkBodyTel_sound (check := check)
      (q := methodInput q i m ms (views m) id.rparams)
      hs (methodInput_sound hq)
      (Check.CtxSupport.bind (Check.CtxSupport.empty _) (shiftedDicts_support q id ms.tparams.length))
      ht.2 (CheckSource.blockSupport_rangeKinds.mpr (hi.methods m body hb)) hc.2.2.2
    rw [ht.1, shiftedDicts_eq, hQ] at hbody
    have hr : implMethodRanges id.rparams ms = [] := by simp [implMethodRanges, hik, hk]
    exact ⟨body, rfl, hc.2.1, by rw [hr]; exact hbody.toBodyTyR⟩

private theorem checkMethods_flags {check q i path id cd views}
    (hn : ImplNamesComplete q id) (hcd : q.D.classes id.cls = some cd)
    (h : checkMethods check q i path id cd views = true) :
    ∀ m, (id.methods m).isSome = (cd.methods m).isSome := by
  intro m
  cases hm : cd.methods m with
  | none =>
    cases hb : id.methods m with
    | none => rfl
    | some body =>
      have hc := List.all_eq_true.mp h m (hn.methods cd hcd m (Or.inl (by simp [hb])))
      simp [hm, hb] at hc
  | some ms =>
    cases hb : id.methods m with
    | none =>
      have hc := List.all_eq_true.mp h m (hn.methods cd hcd m (Or.inr (by simp [hm])))
      simp [hm, hb] at hc
    | some body => rfl

private theorem checkMethods_contracts {check q i path id cd views}
    (hn : ImplNamesComplete q id) (hcd : q.D.classes id.cls = some cd)
    (h : checkMethods check q i path id cd views = true) :
    ∀ m ms, cd.methods m = some ms → q.methodParamNames i m = ms.names := by
  intro m ms hm
  have hc := List.all_eq_true.mp h m (hn.methods cd hcd m (Or.inr (by simp [hm])))
  cases hb : id.methods m with
  | none => simp [hm, hb] at hc
  | some body =>
    simp only [hm, hb, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.2

private theorem checkSupers_checked {q path id cd} (hq : q.Sound) (hi : ImplSupport q id)
    (hn : ImplNamesComplete q id)
    (h : checkSupers q path id cd = true) :
    (∀ s, (id.supers s).isSome = decide (s ∈ cd.supers)) ∧
    (∀ s ∈ cd.supers, ∃ u, id.supers s = some u ∧ id.SuperTyped q.D q.B u s) := by
  have h0 := Bool.and_eq_true_iff.mp h
  have hh := Bool.and_eq_true_iff.mp h0.2
  have htail := Bool.and_eq_true_iff.mp hh.2
  constructor
  · intro s
    by_cases hm : s ∈ q.supers
    · exact of_decide_eq_true (List.all_eq_true.mp hh.1 s hm)
    · cases hu : id.supers s with
      | some u => exact False.elim (hm (hn.supers s u hu))
      | none =>
        have hn' : s ∉ cd.supers := by
          intro hs
          exact hm (List.contains_iff_mem.mp (List.all_eq_true.mp htail.1 s hs))
        simp [hn']
  · intro s hs
    have hik : id.rparams = [] := by
      cases hr : id.rparams with
      | nil => rfl
      | cons _ _ =>
        have he := h0.1
        simp only [hr, List.isEmpty_cons, Bool.false_or, List.isEmpty_iff] at he
        rw [he] at hs; cases hs
    have hc := List.all_eq_true.mp htail.2 s hs
    cases hu : id.supers s with
    | none => simp [hu] at hc
    | some u =>
      refine ⟨u, rfl, ?_⟩
      unfold ImplDecl.SuperTyped
      rw [hik]
      have hc' : superDict q (path ++ [q.supers.idxOf s]) id s u = true := by simpa only [hu] using hc
      have hΓ := Check.CtxSupport.bind (Check.CtxSupport.empty _) (implDicts_support q id)
      have hg := superGuide_support q (TypeCtx.values id.tparams) (bindParams [] id.dictTys) (path ++ [q.supers.idxOf s]) u
      unfold superDict at hc'
      rcases Bool.or_eq_true_iff.mp hc' with hclosed | hopen
      · exact CheckArguments.dict_sound (path := path ++ [q.supers.idxOf s]) hq.formation hq.tables.dictionaries hq.sat
          hΓ (hi.supers s u hu) hi.target hg hclosed
      · exact OpenSurface.DictEv.HasType.closed
          (CheckOpenArguments.dict_sound (q := {q.formation with rangeKinds := []})
            ⟨hq.formation.ctors, hq.formation.fields⟩ hq.tables.dictionaries hq.sat
            hΓ (hi.supers s u hu) hi.target hg hopen)

/-- 全てのメソッドと上位の辞書を量化した実装の型付けへ接続する。 -/
theorem checkImplWith_ranges_sound {check : BlockChecker} (hs : RangeBodyCheckerSound check) {q i path id views}
    (hq : q.Sound) (hi : ImplSupport q id) (hn : ImplNamesComplete q id)
    (hcomplete : CheckVariance.CtorsComplete q.D.core q.ctorNames)
    (h : checkImplWith check q i path id views = .ok ()) : id.WellTyped q.D q.B q.opPrim views := by
  have hh := require_ok h
  cases hcd : q.D.classes id.cls with
  | none => simp only [hcd, Bool.false_eq_true] at hh
  | some cd =>
    simp only [hcd, Bool.and_eq_true] at hh
    have hsup := checkSupers_checked hq hi hn hh.2.2.2
    refine ⟨cd, hcd, checkMethods_flags hn hcd hh.2.2.1, hsup.1,
      CheckFormation.kindTy_sound hq.formation.ctors hh.1,
      CheckFormation.annotations_sound hq.formation (Check.CtxSupport.empty _) (implDicts_support q id) hh.2.1,
      ?_, hsup.2⟩
    intro m ms hm
    exact checkMethods_body hs hq hi hcomplete hcd hm
      (hn.methods cd hcd m (Or.inr (by simp [hm]))) hh.2.2.1

theorem checkImplWith_sound {check : BlockChecker} (hs : BlockCheckerSound check) {q i path id views}
    (hq : q.Sound) (hi : ImplSupport q id) (hn : ImplNamesComplete q id)
    (hk : ∀ cd, q.D.classes id.cls = some cd → ∀ m ms, cd.methods m = some ms → ms.rkinds = [])
    (hik : id.rparams = [])
    (h : checkImplWith check q i path id views = .ok ()) : id.WellTyped q.D q.B q.opPrim views := by
  have hh := require_ok h
  cases hcd : q.D.classes id.cls with
  | none => simp only [hcd, Bool.false_eq_true] at hh
  | some cd =>
    simp only [hcd, Bool.and_eq_true] at hh
    have hsup := checkSupers_checked hq hi hn hh.2.2.2
    refine ⟨cd, hcd, checkMethods_flags hn hcd hh.2.2.1, hsup.1,
      CheckFormation.kindTy_sound hq.formation.ctors hh.1,
      CheckFormation.annotations_sound hq.formation (Check.CtxSupport.empty _) (implDicts_support q id) hh.2.1,
      ?_, hsup.2⟩
    intro m ms hm
    exact checkMethods_body_closed hs hq hi (hk cd hcd m ms hm) hik hcd hm
      (hn.methods cd hcd m (Or.inr (by simp [hm]))) hh.2.2.1

/-- 実名の一致は型付けの証明によらず、同じ検査結果から得られる。 -/
theorem checkImplWith_contracts {check q i path id views} (hn : ImplNamesComplete q id)
    (h : checkImplWith check q i path id views = .ok ()) : ContractsMatch q i id := by
  have hh := require_ok h
  intro cd hcd
  simp only [hcd, Bool.and_eq_true] at hh
  exact checkMethods_contracts hn hcd hh.2.2.1

end Benitoite.Release.Refinement.Surface.CheckDeclarations
