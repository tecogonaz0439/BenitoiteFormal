import Benitoite.Release.Refinement.MathReadingReflectCall
import Benitoite.Release.Refinement.MathReadingEraseRangesMeaning

/-!
# 依存列に引数を当てる呼出しの、仮引数の型の意味

依存列の検査（`CheckArguments.valsTel`）は、値を一つずつ当てながら、各値の型から依存列の先頭の仮引数の型への包摂を
確かめる。`i` 番目の値の検査の時の先頭の仮引数の型は、依存列の最初の `i` 個の仮引数を残して `i` 番目の仮引数の型を
結果にした依存列（`Tel.TruncAt`）に、前の `i` 個の値を当てた結果の型である。そのため、結果の型の段
（`Surface.bindValuesTel_subst_math`）を、切った依存列にそのまま使える。

- `Tel.TruncAt` と、生の代入・正規化・ずらし・値の当てとの入れ替え。
- `Surface.CheckArguments.valsTel_heads_math`: 依存列の検査が通り、各値が実引数の検査の型の意味を満たすなら、`i` 番目の
  値は、切った依存列に前の値を当てた結果の型の意味を満たす。
- `Surface.CheckArguments.valsTel_params_math`: それを、切った依存列の結果の型を前の値の解釈を引数に並べた環境で読む
  意味へ移す。
- `_effs` の付く補題: 依存列を効果の引数の列でも具体化した呼出しの形。数学の意味は効果を読まないので、効果の引数の無い形と
  同じ結論を持つ（`MathMeaning.instTel_result_subst_effs_iff`）。
- `Surface.CheckFormation.instRangeTel_signatureTel`・`MathMeaning.instRange_subst_iff`: 範囲の実引数で具体化した依存列は、
  各型を範囲の実引数で具体化した型の列から作る依存列で、具体化した型はもとの型と同じ数学の意味を持つ。
-/
namespace Benitoite.Release.Refinement

/-! ## 依存列を仮引数の位置で切る -/

/-- 依存列 `t` の最初の `i` 個の仮引数を残し、`i` 番目の仮引数の型を結果の型にした依存列が `u` である（効果は読まない）。 -/
inductive Tel.TruncAt : Tel → Nat → Tel → Prop where
  | zero {n : String} {a : Ty} {t : Tel} {e : Eff} : Tel.TruncAt (.param n a t) 0 (.done a e)
  | succ {n : String} {a : Ty} {t : Tel} {i : Nat} {u : Tel} :
      Tel.TruncAt t i u → Tel.TruncAt (.param n a t) (i + 1) (.param n a u)

theorem Tel.TruncAt.rawBind {t : Tel} {i : Nat} {u : Tel} (h : Tel.TruncAt t i u) :
    ∀ θ : SubstEnv, Tel.TruncAt (Tel.rawBind θ t) i (Tel.rawBind θ u) := by
  induction h with
  | zero => intro θ; simp only [Tel.rawBind]; exact .zero
  | succ _ ih => intro θ; simp only [Tel.rawBind]; exact .succ (ih θ.up)

theorem Tel.TruncAt.normWith {t : Tel} {i : Nat} {u : Tel} (h : Tel.TruncAt t i u) (s : List Atom) :
    Tel.TruncAt (Tel.normWith s t) i (Tel.normWith s u) := by
  induction h with
  | zero => simp only [Tel.normWith]; exact .zero
  | succ _ ih => simp only [Tel.normWith]; exact .succ ih

theorem Tel.TruncAt.shiftV {t : Tel} {i : Nat} {u : Tel} (h : Tel.TruncAt t i u) :
    ∀ k c : Nat, Tel.TruncAt (Tel.shiftV k c t) i (Tel.shiftV k c u) := by
  induction h with
  | zero => intro k c; simp only [Tel.shiftV]; exact .zero
  | succ _ ih => intro k c; simp only [Tel.shiftV]; exact .succ (ih k (c + 1))

theorem Tel.TruncAt.bindValueTel {t : Tel} {i : Nat} {u : Tel} (h : Tel.TruncAt t i u)
    (q : Surface.CheckFormation.Input) (v : Val) :
    Tel.TruncAt (Surface.CheckFormation.bindValueTel q v t) i (Surface.CheckFormation.bindValueTel q v u) := by
  unfold Surface.CheckFormation.bindValueTel
  exact (h.rawBind _).normWith _

theorem Tel.TruncAt.instTel {t : Tel} {i : Nat} {u : Tel} (h : Tel.TruncAt t i u)
    (q : Surface.CheckFormation.Input) (ts : List Ty) (es : List Eff) :
    Tel.TruncAt (Surface.CheckFormation.instTel q t ts es) i (Surface.CheckFormation.instTel q u ts es) := by
  unfold Surface.CheckFormation.instTel
  exact (h.rawBind _).normWith _

theorem Tel.TruncAt.paramCount {t : Tel} {i : Nat} {u : Tel} (h : Tel.TruncAt t i u) : u.paramCount = i := by
  induction h with
  | zero => rfl
  | succ _ ih => simp only [Tel.paramCount, ih]

theorem Tel.TruncAt.lt {t : Tel} {i : Nat} {u : Tel} (h : Tel.TruncAt t i u) : i < t.paramCount := by
  induction h with
  | zero => simp [Tel.paramCount]
  | succ _ ih => simp only [Tel.paramCount]; omega

/-- 仮引数の数より小さい位置では、効果を持たない（原子も失敗の型も無い）結果で切れる。切った依存列は、元の依存列の
支持・整形式・行の変数の範囲を保つ。 -/
theorem Tel.truncAt_exists : (t : Tel) → (i : Nat) → i < t.paramCount →
    ∃ u, Tel.TruncAt t i u ∧ (∀ p : Atom → Prop, t.Support p → u.Support p) ∧
      (∀ nr nt nv, Tel.WF nr nt nv t → Tel.WF nr nt nv u) ∧ (∀ pe : Nat → Prop, t.RowsIn pe → u.RowsIn pe)
  | .done _ _, _, h => by simp [Tel.paramCount] at h
  | .param _ a _, 0, _ => ⟨.done a (.mk (fun _ => false) []), .zero, fun _ h =>
      ⟨h.1, by simp [Eff.Support, Ty.SupportList]⟩, fun _ _ _ h => ⟨h.1, trivial, rfl⟩,
      fun _ h => ⟨h.1, by simp [Eff.RowsIn, Ty.RowsInList]⟩⟩
  | .param _ a t, i + 1, h => by
    obtain ⟨u, hu, hs, hw, hr⟩ := Tel.truncAt_exists t i (by simp only [Tel.paramCount] at h; omega)
    exact ⟨.param _ a u, .succ hu, fun p h => ⟨h.1, hs p h.2⟩, fun _ _ _ h => ⟨h.1, hw _ _ _ h.2⟩,
      fun p h => ⟨h.1, hr p h.2⟩⟩

/-- 切った依存列の結果の型（`i` 番目の仮引数の型）は、前の `i` 個の仮引数の分だけ多い値の変数で整形式である。 -/
theorem Tel.TruncAt.result_wf {t : Tel} {i : Nat} {u : Tel} (h : Tel.TruncAt t i u) :
    ∀ {nr nt nv : Nat}, Tel.WF nr nt nv u → u.result.WF nr nt (nv + i) := by
  induction h with
  | zero => intro _ _ _ hw; exact hw.1
  | succ _ ih =>
    intro _ _ _ hw
    have := ih hw.2
    simp only [Tel.result]
    rwa [Nat.add_assoc, Nat.add_comm 1] at this

theorem Tel.paramCount_signatureTel (r : Ty) (e : Eff) : (ns : List String) → (ps : List Ty) →
    (signatureTel ns ps r e).paramCount = min ns.length ps.length
  | [], _ => by simp [signatureTel, Tel.paramCount]
  | _ :: _, [] => by simp [signatureTel, Tel.paramCount]
  | _ :: ns, _ :: ps => by
    simp only [signatureTel, Tel.paramCount, Tel.paramCount_signatureTel r e ns ps, List.length_cons]
    omega

/-- 引数の名前と型の列から作る依存列を `i` で切った依存列の結果の型は、`i` 番目の引数の型である。 -/
theorem Tel.TruncAt.signatureTel_result (r : Ty) (e : Eff) : (ns : List String) → (ps : List Ty) → (i : Nat) →
    (u : Tel) → Tel.TruncAt (signatureTel ns ps r e) i u → ps[i]? = some u.result
  | _ :: _, _ :: _, 0, _, h => by
    simp only [signatureTel] at h
    cases h
    rfl
  | _ :: ns, _ :: ps, i + 1, _, h => by
    simp only [signatureTel] at h
    cases h with
    | succ h' =>
      simp only [List.getElem?_cons_succ, Tel.result]
      exact Tel.TruncAt.signatureTel_result r e ns ps i _ h'
  | [], _, _, _, h => by simp only [signatureTel] at h; cases h
  | _ :: _, [], _, _, h => by simp only [signatureTel] at h; cases h

/-- 効果の引数の列で具体化した依存列の結果の型の数学の意味は、効果の引数を問わない
（`MathMeaning.instTel_result_subst_iff` の効果の引数の版）。依存列の行は効果の引数の範囲にある。 -/
theorem MathMeaning.instTel_result_subst_effs_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    {q : Surface.CheckFormation.Input} {T : Tel} {as ts : List Ty} {es : List Eff} {nt nr' nt' nv' : Nat}
    (hT : T.Support (· ∈ q.atoms)) (has : Ty.SupportList (· ∈ q.atoms) as)
    (hesp : ∀ e ∈ es, e.Support (· ∈ q.atoms)) (hw : (Ty.dependentFn T).WF 0 nt 0)
    (hn : nt ≤ as.length) (hr : T.RowsIn (· < es.length)) (hts : ∀ t ∈ ts, t.WF 0 0 0)
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv') (hf : T.result.ReadPredsAt (fun _ _ => True))
    (η : ObservationEnvModel) (us : List (Option Observation)) (hpc : T.paramCount = us.length)
    (o : Option Observation) :
    MathMeaning cons ι (η.bindArgs us) ((Surface.CheckFormation.instTel q T as es).result.subst ts []) o ↔
      MathMeaning cons ι (η.bindArgs us) (T.result.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues η.closeEnv)) [])
        o := by
  rw [Surface.CheckFormation.instTel_eq hT has hesp, ← Tel.result_substAt_closed hts,
    instantiatedTel_subst_typeArgs hw hn hr ts, instantiatedTel_result, MathMeaning.norm_iff]
  refine ((MathMeaning.rawBind_sameTypesValues (n := Observation.optSizeOpt o) hread
    (θ := typeEnvAt 0 ((as.map (Ty.substAt 0 ts [])).map (Ty.shiftV T.paramCount 0))
      ((es.map (Eff.substAt 0 ts [])).map (Eff.shiftV T.paramCount 0)))
    (θ' := typeEnvAt 0 ((as.map (Ty.substAt 0 ts [])).map (Ty.shiftV T.paramCount 0)) []) rfl rfl T.result)
    o (Nat.le_refl _)).trans ?_
  rw [← MathMeaning.subst_iff_rawBind, hpc]
  have hm : as.map (Ty.substAt 0 ts []) = as.map (·.subst ts []) := rfl
  rw [hm]
  exact MathMeaning.subst_shiftV_closeValues_iff hread hpar (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hasw b hb) η us _ hf o

namespace Surface

/-! ## 依存列の検査の各値 -/

/-- 依存列の検査が通り、各値が実引数の検査の型の意味を満たすなら、`i` 番目の値は、依存列を `i` で切った依存列に前の
`i` 個の値を当てた結果の型の意味を満たす。 -/
theorem CheckArguments.valsTel_heads_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : CheckArguments.SatDec} {C : TypeCtx}
    {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} (hr : q.reading = .math)
    (hD : DataTransport cons ι D.core) {η : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) :
    (path : List Nat) → (vs : List Val) → (T : Tel) → (r : Ty) → (e : Eff) → (gs : List CheckArguments.ElemGuide) →
    T.Support (· ∈ q.atoms) → CheckArguments.ElemGuidesSupport q.atoms gs →
    (∀ v ∈ vs, ∀ path b g, b.Support (· ∈ q.atoms) → g.Support q.atoms →
      CheckArguments.arg q D B sat C Γ0 k Γ Φ limit path v b g = true →
      MathMeaning cons ι η (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι η))) →
    CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path vs T r e gs = true →
    ∀ i v u, vs[i]? = some v → Tel.TruncAt T i u →
      ∃ a' e', bindValuesTel q (vs.take i) u = some (a', e') ∧
        MathMeaning cons ι η (a'.subst ts []) ((v.toTerm?).bind (Term.interpret ι η))
  | _, [], _, _, _, _, _, _, _, _, i, _, _, hi, _ => by simp at hi
  | path, w :: ws, .param n a rest, r, e, .mk b g c :: gs, hT, hgs, hval, hv, i, v, u, hi, hu => by
    simp only [CheckArguments.valsTel, Bool.and_eq_true] at hv
    obtain ⟨-, harg, hcheck, hrest⟩ := hv
    cases hu with
    | @zero _ _ _ e0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨a, e0, by simp [bindValuesTel], ?_⟩
      have hm := hval _ List.mem_cons_self _ b g hgs.1.1 hgs.1.2.1 harg
      rw [hr] at hcheck
      exact LeCertificate.checkAs_math_transfer_subst hD hgs.1.1 hT.1 hgs.1.2.2 hcheck hη hΦ _ hm
    | @succ _ _ _ j u' hu' =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨a', e', hb, hm⟩ := CheckArguments.valsTel_heads_math hr hD hη hΦ (path ++ [2]) ws
        (CheckFormation.bindValueTel q w rest) r e gs (CheckFormation.bindValueTel_support (v := w) hT.2) hgs.2
        (fun x hx => hval x (List.mem_cons_of_mem _ hx)) hrest j v _ hi (hu'.bindValueTel q w)
      exact ⟨a', e', by simpa [bindValuesTel] using hb, hm⟩
  | _, _ :: _, .done .., _, _, _, _, _, _, hv, _, _, _, _, _ => by simp [CheckArguments.valsTel] at hv
  | _, _ :: _, .param .., _, _, [], _, _, _, hv, _, _, _, _, _ => by simp [CheckArguments.valsTel] at hv

/-- 依存列の検査の各値の、切った依存列の結果の型の意味: `i` 番目の値の解釈は、依存列を `i` で切った依存列の結果の型を、
前の `i` 個の値の解釈を引数に並べた環境で読む意味を満たす（全ての値が項に写る場合）。 -/
theorem CheckArguments.valsTel_params_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    (hts : ∀ t ∈ ts, t.WF 0 0 0)
    {q : CheckFormation.Input} {D : Declarations} {B : Builtins} {sat : CheckArguments.SatDec} {C : TypeCtx}
    {Γ0 : Ctx} {k : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat} (hr : q.reading = .math)
    (hD : DataTransport cons ι D.core) {η : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts η Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι η = true) {path : List Nat} {vs : List Val} {T : Tel} {r : Ty} {e : Eff}
    {gs : List CheckArguments.ElemGuide} (hT : T.Support (· ∈ q.atoms))
    (hgs : CheckArguments.ElemGuidesSupport q.atoms gs) (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    (hval : ∀ v ∈ vs, ∀ path b g, b.Support (· ∈ q.atoms) → g.Support q.atoms →
      CheckArguments.arg q D B sat C Γ0 k Γ Φ limit path v b g = true →
      MathMeaning cons ι η (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι η)))
    (hv : CheckArguments.valsTel q D B sat C Γ0 k Γ Φ limit path vs T r e gs = true)
    {i : Nat} {v : Val} {u : Tel} (hi : vs[i]? = some v) (hu : Tel.TruncAt T i u) (hus : u.Support (· ∈ q.atoms)) :
    MathMeaning cons ι (η.bindArgs ((vs.take i).map fun v => (v.toTerm?).bind (Term.interpret ι η)))
      (u.result.subst ts []) ((v.toTerm?).bind (Term.interpret ι η)) := by
  obtain ⟨a', e', hb, hm⟩ := CheckArguments.valsTel_heads_math hr hD hη hΦ path vs T r e gs hT hgs hval hv i v u hi hu
  exact (bindValuesTel_subst_math (cons := cons) (ι := ι) hts (vs.take i) u hus
    (fun x hx => hvs x (List.mem_of_mem_take hx)) hb η _).mp hm

/-- `Check.callTel_param_math` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の範囲にある。 -/
theorem Check.callTel_param_math_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val} {T : Tel}
    {as : List Ty} {es : List Eff} {hh : Check.Hints} {tys : List Ty} {nr' nt' nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hread : ConsFieldsReadable cons)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (hhs : hh.Support q.formation.atoms)
    (hT : T.Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (CheckFormation.instTel q.formation T as es)) (hh.ty 0) (hh.eff 0)
      hh 0 = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    (hval : ∀ v ∈ vs, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    {i : Nat} {v : Val} {uT : Tel} (hi : vs[i]? = some v) (hu : Tel.TruncAt T i uT)
    (hus : uT.Support (· ∈ q.formation.atoms)) {nt : Nat} (hw : (Ty.dependentFn uT).WF 0 nt 0) (hn : nt ≤ as.length)
    (hrw : uT.RowsIn (· < es.length)) (hf : uT.result.ReadPredsAt (fun _ _ => True)) :
    MathMeaning cons ι
      (ηΓ.bindArgs ((vs.take i).map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
      (uT.result.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) [])
      ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) := by
  have hts := hη.1
  have hl : os.length = tys.length := by simpa using hos.length_eq
  have hE := ObservationEnvModel.MathCtxSubst.bindParams hη hos
  have hΦ' : ∀ x ∈ liftMany tys.length Φ, x.interpret ι (ηΓ.bindArgs os) = true := by
    rw [← hl]; exact liftMany_interpret_bindArgs hΦ os
  have hv' : CheckArguments.valsTel q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
      (liftMany tys.length Φ) q.proofSteps path vs
      (Tel.shiftV os.length 0 (CheckFormation.instTel q.formation T as es)) (hh.ty 0) (hh.eff 0)
      (hh.args 0) = true := by
    rw [hl]; exact hv
  have hit := CheckFormation.instTel_support hT has hesp
  have hiu := CheckFormation.instTel_support hus has hesp
  have hu' := (hu.instTel q.formation as es).shiftV os.length 0
  have h1 := CheckArguments.valsTel_params_math hts hr hD hE hΦ' ((Tel.support_shiftV_iff _ _ _ _).mpr hit)
    (hhs.args 0) hvs hval hv' hi hu' ((Tel.support_shiftV_iff _ _ _ _).mpr hiu)
  have hilen : i < vs.length := (List.getElem?_eq_some_iff.mp hi).1
  have hpc : uT.paramCount =
      ((vs.take i).map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))).length := by
    rw [hu.paramCount, List.length_map, List.length_take]; omega
  rw [Tel.result_shiftV, Nat.zero_add, CheckFormation.paramCount_instTel, hpc] at h1
  have h2 := (MathMeaning.subst_shiftV_iff hts (ObservationEnvModel.bindArgs_bindArgs_shift ηΓ os _) _ _).mp h1
  exact (MathMeaning.instTel_result_subst_effs_iff hread hpar hus has hesp hw hn hrw hts hasw hf ηΓ _ hpc _).mp h2

/-- 依存列に引数を当てる名前付き関数の呼出しの、仮引数の型の意味の段: 呼出しの型引数 `as` で具体化した依存列の検査
（評価した引数を束縛した文脈）が通り、評価した引数の観測 `os` が引数の型の意味を満たし、各値が実引数の検査の型の
意味を満たすなら、`i` 番目の値の解釈は、宣言の依存列を `i` で切った依存列の結果の型（`i` 番目の仮引数の型）に閉じた
型引数の証人の列を代入した型の意味を、前の `i` 個の値の解釈を引数に並べた環境で満たす。 -/
theorem Check.callTel_param_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val} {T : Tel}
    {as : List Ty} {hh : Check.Hints} {tys : List Ty} {nr' nt' nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hread : ConsFieldsReadable cons)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (hhs : hh.Support q.formation.atoms)
    (hT : T.Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv')
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (CheckFormation.instTel q.formation T as [])) (hh.ty 0) (hh.eff 0)
      hh 0 = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    (hval : ∀ v ∈ vs, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    {i : Nat} {v : Val} {uT : Tel} (hi : vs[i]? = some v) (hu : Tel.TruncAt T i uT)
    (hus : uT.Support (· ∈ q.formation.atoms)) {nt : Nat} (hw : (Ty.dependentFn uT).WF 0 nt 0) (hn : nt ≤ as.length)
    (hrw : uT.RowsIn (· < 0)) (hf : uT.result.ReadPredsAt (fun _ _ => True)) :
    MathMeaning cons ι
      (ηΓ.bindArgs ((vs.take i).map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
      (uT.result.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) [])
      ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) :=
  Check.callTel_param_math_effs hr hD hread hpar hhs hT has hasw (by simp) hv hvs hη hΦ os hos hval hi hu hus hw hn hrw hf

/-- `Check.callTel_args_math` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の範囲にある。 -/
theorem Check.callTel_args_math_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val}
    {as : List Ty} {es : List Eff} {hh : Check.Hints} {tys : List Ty} {nr' nt' nv' : Nat} {ns : List String} {ps : List Ty} {r : Ty} {e : Eff}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hread : ConsFieldsReadable cons)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (hhs : hh.Support q.formation.atoms)
    (hT : (signatureTel ns ps r e).Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (CheckFormation.instTel q.formation (signatureTel ns ps r e) as es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    (hval : ∀ v ∈ vs, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    (hlen : ps.length = vs.length) (hnl : ps.length ≤ ns.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel ns ps r e)).WF 0 nt 0) (hn : nt ≤ as.length)
    (hrw : (signatureTel ns ps r e).RowsIn (· < es.length)) (hps : ∀ a ∈ ps, a.ReadPredsAt (fun _ _ => True))
    (hW : ∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv), t.WF 0 0 0) :
    MathArgs cons ι (ps.map (·.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []))
      (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) := by
  refine ⟨by simp [hlen], fun i a o ha ho => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at ha ho
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨v, hv1, rfl⟩ := ho
  have hi : i < ps.length := (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨uT, hu, hus, huw, hur⟩ := Tel.truncAt_exists (signatureTel ns ps r e) i
    (by rw [Tel.paramCount_signatureTel]; omega)
  have hpu : p = uT.result := by
    rw [Tel.TruncAt.signatureTel_result r e ns ps i uT hu] at hp
    exact (Option.some.inj hp).symm
  subst hpu
  have hwu : (Ty.dependentFn uT).WF 0 nt 0 := huw 0 nt 0 hw
  have hm := Check.callTel_param_math_effs hr hD hread hpar hhs hT has hasw hesp hv hvs hη hΦ os hos hval hv1 hu
    (hus _ hT) hwu hn (hur _ hrw) (hps _ (List.mem_of_getElem? hp))
  rw [List.map_take] at hm
  have hlt : i ≤ (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))).length := by
    rw [List.length_map]; omega
  refine (MathMeaning.subst_env_agree hpar hW (Tel.TruncAt.result_wf hu hwu) (fun j hj => ?_) _).mp hm
  rw [Nat.zero_add] at hj
  exact (ObservationEnvModel.ofArgs_agree_bindArgs ηΓ _ j (by rw [List.length_take]; omega)).symm

/-- 依存列に引数を当てる名前付き関数の呼出しの、引数の列の意味: 宣言の依存列が引数の名前と型の列 `ps` から作る依存列で、
値の数が仮引数の数と同じなら、値の解釈の列は、`ps` に閉じた型引数の証人の列を代入した型の列の数学の意味
（`MathArgs`。前の引数を引数の環境に置く）を満たす。 -/
theorem Check.callTel_args_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val}
    {as : List Ty} {hh : Check.Hints} {tys : List Ty} {nr' nt' nv' : Nat} {ns : List String} {ps : List Ty} {r : Ty} {e : Eff}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hread : ConsFieldsReadable cons)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) (hhs : hh.Support q.formation.atoms)
    (hT : (signatureTel ns ps r e).Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv')
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (CheckFormation.instTel q.formation (signatureTel ns ps r e) as []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    (hval : ∀ v ∈ vs, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    (hlen : ps.length = vs.length) (hnl : ps.length ≤ ns.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel ns ps r e)).WF 0 nt 0) (hn : nt ≤ as.length)
    (hrw : (signatureTel ns ps r e).RowsIn (· < 0)) (hps : ∀ a ∈ ps, a.ReadPredsAt (fun _ _ => True))
    (hW : ∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv), t.WF 0 0 0) :
    MathArgs cons ι (ps.map (·.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []))
      (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) :=
  Check.callTel_args_math_effs hr hD hread hpar hhs hT has hasw (by simp) hv hvs hη hΦ os hos hval hlen hnl hw hn hrw
    hps hW

end Surface

/-! ## 引数の篩 -/

/-- 整形式の型の最上位の篩の連言は、自己の分だけ多い値の変数で整形式である。 -/
theorem Ty.refinementPredicates_wf {nr nt : Nat} : (a : Ty) → {nv : Nat} → a.WF nr nt nv →
    ∀ q ∈ a.refinementPredicates, q.WF (nv + 1)
  | .refined a p, _, h, q, hq => by
    simp only [Ty.refinementPredicates, List.mem_append] at hq
    rcases hq with hq | hq
    · exact Ty.refinementPredicates_wf a h.1 q hq
    · exact Pred.wf_conjuncts h.2.1 q hq
  | .base _, _, _, _, hq | .opaque .., _, _, _, hq | .data .., _, _, _, hq | .list _, _, _, _, hq
  | .fn .., _, _, _, hq | .tvar _, _, _, _, hq | .reference _, _, _, _, hq | .lazy _, _, _, _, hq
  | .cont .., _, _, _, hq | .map .., _, _, _, hq | .set _, _, _, _, hq | .bytes, _, _, _, hq
  | .dict .., _, _, _, hq | .tapp .., _, _, _, hq | .ctor _, _, _, _, hq | .dependentFn _, _, _, _, hq
  | .external .., _, _, _, hq | .scoped .., _, _, _, hq | .pathBases, _, _, _, hq | .scopePattern _, _, _, _, hq => by
    simp [Ty.refinementPredicates] at hq

/-- 引数の列の数学の意味から、引数の篩（各引数の型の最上位の篩を全ての引数の範囲へ写した述語）が引数の環境で真である。
`i` 番目の引数の型の篩は、自己と前の `i` 個の引数だけを読む（`i` 番目の型が値の変数 `i` 個で整形式）。 -/
theorem MathArgs.argumentRefinements_interpret {cons : ConName → Option ConDecl} {ι : SymbolModel} {ps W : List Ty}
    {us : List (Option Observation)} (h : MathArgs cons ι (ps.map (·.subst W [])) us) {nr nt : Nat}
    (hw : ∀ (i : Nat) (a : Ty), ps[i]? = some a → a.WF nr nt i) :
    ∀ p ∈ ((List.range ps.length).zip ps).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (Surface.argumentRefinementEnv ps.length x.1)))),
      p.interpret ι (ObservationEnvModel.ofArgs us) = true := by
  intro p hp
  obtain ⟨⟨i, a⟩, hm, rfl⟩ := List.mem_map.mp hp

  obtain ⟨hi, ha⟩ : i < ps.length ∧ ps[i]? = some a := by
    obtain ⟨j, hj⟩ := List.getElem_of_mem hm
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hj
    obtain ⟨hj1, hj2⟩ := hj.2
    subst hj1
    have hjl : j < ps.length := by have := hj.1; simp only [List.length_zip, List.length_range] at this; omega
    exact ⟨hjl, by rw [← hj2]; exact List.getElem?_eq_getElem hjl⟩
  have hlen : ps.length = us.length := by simpa using h.1
  obtain ⟨o, ho⟩ : ∃ o, us[i]? = some o := ⟨us[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have hm' := h.2 i (a.subst W []) o (by simp [ha]) ho
  have hpr := MathMeaning.subst_preds hm'
  refine (Pred.interpret_ofConjuncts_eq_true_iff ι _ _).mpr fun q hq => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have hrw := Ty.refinementPredicates_wf a (hw i a ha) r hr
  rw [Pred.interpret_bind (Pred.readVarsIn_all (fun _ => rfl) r), ← hpr r hr]
  refine Pred.interpret_congr (Pred.varsIn_mono hrw (fun k hk => ?_))
  simp only [ObservationEnv.imageModel, Surface.argumentRefinementEnv, Option.bind_some, Term.interpret,
    ObservationEnvModel.ofArgs, ObservationEnvModel.withSelf]
  have hk' : k < i + 1 := by simpa using hk
  rcases k with _ | k
  · simp only [↓reduceIte]
    rw [List.getElem?_reverse (by omega), show us.length - 1 - (ps.length - 1 - i) = i by omega, ho]
    rfl
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by simp; omega), List.length_take,
      List.getElem?_take]
    simp only [show min i us.length - 1 - k < i from by omega, ↓reduceIte]
    congr 2
    omega

/-- 引数の名前と型の列から作る整形式の依存列の `i` 番目の引数の型は、前の `i` 個の引数の分の値の変数で整形式である。 -/
theorem Tel.signatureTel_param_wf {nr nt : Nat} {ns : List String} {ps : List Ty} {r : Ty} {e : Eff}
    (hw : Tel.WF nr nt 0 (signatureTel ns ps r e)) (hnl : ps.length ≤ ns.length) :
    ∀ (i : Nat) (a : Ty), ps[i]? = some a → a.WF nr nt i := by
  intro i a ha
  have hi : i < ps.length := (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨u, hu, -, huw, -⟩ := Tel.truncAt_exists (signatureTel ns ps r e) i
    (by rw [Tel.paramCount_signatureTel]; omega)
  rw [Tel.TruncAt.signatureTel_result r e ns ps i u hu, Option.some.injEq] at ha
  subst ha
  simpa using hu.result_wf (huw _ _ _ hw)

namespace Surface

/-- `Check.reflectCall_argsPre` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の範囲にある。 -/
theorem Check.reflectCall_argsPre_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val}
    {as : List Ty} {es : List Eff} {hh : Check.Hints} {tys : List Ty} {nv' : Nat} {ns : List String} {ps : List Ty} {r : Ty} {e : Eff}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms)
    (hT : (signatureTel ns ps r e).Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF 0 0 nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (CheckFormation.instTel q.formation (signatureTel ns ps r e) as es))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    (hval : ∀ v ∈ vs, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    (hlen : ps.length = vs.length) (hnl : ps.length ≤ ns.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel ns ps r e)).WF 0 nt 0) (hn : nt ≤ as.length)
    (hrw : (signatureTel ns ps r e).RowsIn (· < es.length)) (hps : ∀ a ∈ ps, a.ReadPredsAt (fun _ _ => True))
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {g : FunName} {d : LogicDef}
    (hd : L.lookup g = some d) (hap : ι.apply = L.standardModel.apply)
    (hdp : d.params = ps.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range ps.length).zip ps).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv ps.length x.1)))))
    (hl : (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams) :
    L.ArgsPre cons L.standardModel g
      ((((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
      (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) := by
  obtain ⟨hW, hWs, ho, -, -⟩ := reflectCallWitness_facts ι ηΓ hasw
  have hargs := Check.callTel_args_math_effs hr hD hread hpar hhs hT has hasw hesp hv hvs hη hΦ os hos hval hlen hnl hw hn
    hrw hps hW
  have hrefs := MathArgs.argumentRefinements_interpret hargs (Tel.signatureTel_param_wf hw hnl)
  rw [← hdr] at hrefs
  have hps' : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True) := by
    rw [hdp]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact Ty.readPredsAt_eraseRanges_true (hps b hb)
  exact LogicDefs.argsPre_closeSigs hcons hread hwf hd hap hl hWs ho hps'
    (by rw [hdp]; exact (MathArgs.eraseRanges_iff hread _ _ _).mpr hargs) hrefs

/-- 依存列に引数を当てる `@reflect` の関数の呼出しの、呼ばれる側の前提: 宣言の依存列が引数の名前と型の列 `ps` から作る
依存列で、表の行の仮引数の型が `ps` の範囲の変数を消した型（`Ty.eraseRanges`）、引数の篩が `ps` の篩を全ての引数の
範囲へ写した列なら、値の解釈の列は、署名を閉じた証人の列で呼ばれる側の前提（`LogicDefs.ArgsPre`）を満たす。範囲の変数を
消した型の意味は、もとの型の意味である（`MathArgs.eraseRanges_iff`）。 -/
theorem Check.reflectCall_argsPre {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val}
    {as : List Ty} {hh : Check.Hints} {tys : List Ty} {nv' : Nat} {ns : List String} {ps : List Ty} {r : Ty} {e : Eff}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hhs : hh.Support q.formation.atoms)
    (hT : (signatureTel ns ps r e).Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF 0 0 nv')
    (hv : Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (CheckFormation.instTel q.formation (signatureTel ns ps r e) as []))
      (hh.ty 0) (hh.eff 0) hh 0 = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    (hval : ∀ v ∈ vs, ∀ path b g, b.Support (· ∈ q.formation.atoms) → g.Support q.formation.atoms →
      CheckArguments.arg q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
        (liftMany tys.length Φ) q.proofSteps path v b g = true →
      MathMeaning cons ι (ηΓ.bindArgs os) (b.subst ts []) ((v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    (hlen : ps.length = vs.length) (hnl : ps.length ≤ ns.length) {nt : Nat}
    (hw : (Ty.dependentFn (signatureTel ns ps r e)).WF 0 nt 0) (hn : nt ≤ as.length)
    (hrw : (signatureTel ns ps r e).RowsIn (· < 0)) (hps : ∀ a ∈ ps, a.ReadPredsAt (fun _ _ => True))
    {L : LogicDefs} (hwf : LogicDefs.reflectWellFormedOk L = true) {g : FunName} {d : LogicDef}
    (hd : L.lookup g = some d) (hap : ι.apply = L.standardModel.apply)
    (hdp : d.params = ps.map Ty.eraseRanges)
    (hdr : d.argumentRefinements = ((List.range ps.length).zip ps).map (fun x : Nat × Ty =>
      Pred.ofConjuncts (x.2.refinementPredicates.map (predBind (argumentRefinementEnv ps.length x.1)))))
    (hl : (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams) :
    L.ArgsPre cons L.standardModel g
      ((((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
      (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))) :=
  Check.reflectCall_argsPre_effs hr hD hcons hread hpar hhs hT has hasw (by simp) hv hvs hη hΦ os hos hval hlen hnl hw
    hn hrw hps hwf hd hap hdp hdr hl

end Surface

/-! ## 引数の並べ替え -/

namespace Surface

/-- 辞書の引数を持たない宣言（`@reflect` の関数の署名の判定が求める形）のコアの依存列は、引数の名前と型の列から作る依存列である。 -/
theorem FunDecl.tel_of_dictParams_nil {d : FunDecl} (h : d.dictParams = []) :
    d.tel = signatureTel d.names d.params d.ret d.eff := by
  simp [FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames, h]

/-- 書いた位置の列 `js` で位置 `i` の値を引くことは、`i` が `js` の何番目かを引いてその番目の値を引くことである。 -/
theorem fieldAt_eq_idxOf? {α : Type} (i : Nat) : (js : List Nat) → (vs : List α) →
    fieldAt i js vs = (js.idxOf? i).bind (vs[·]?)
  | [], _ => by simp [fieldAt]
  | _ :: _, [] => by
    simp only [fieldAt, List.getElem?_nil, Option.bind_fun_none]
  | j :: js, v :: vs => by
    simp only [fieldAt]
    by_cases h : i = j
    · subst h; simp [List.idxOf?_cons]
    · have hj : (j == i) = false := by simp; omega
      simp only [h, ↓reduceIte, fieldAt_eq_idxOf? i js vs, List.idxOf?_cons, hj, Bool.false_eq_true]
      cases List.idxOf? i js <;> simp

/-- 一般の列の `mapM`: 全ての位置で値があれば、結果の写しは、各位置の値の写しの列である。 -/
theorem mapM_map_getD {α β γ : Type} (f : α → Option β) (F : β → γ) (fb : γ) :
    (l : List α) → {ys : List β} → l.mapM f = some ys → ys.map F = l.map fun a => ((f a).map F).getD fb
  | [], ys, h => by simp at h; subst h; rfl
  | a :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [hb, mapM_map_getD f F fb l hbs]

/-- 写しの引数の並べ替え（`reflectArgsInOrder`。宣言の順に、その位置に書いた実引数を引く）の写しは、宣言の順に並べた
値の列（`recordFields`）である。 -/
theorem reflectArgsInOrder_map {α β : Type} (F : α → β) (fb : β) {n : Nat} {positions : List Nat} {xs : List α}
    {ordered : List α} (h : reflectArgsInOrder n positions xs = some ordered) :
    ordered.map F = recordFields n positions (xs.map F) fb := by
  unfold reflectArgsInOrder at h
  split at h
  · rw [mapM_map_getD _ F fb _ h]
    unfold recordFields
    refine List.map_congr_left fun j _ => ?_
    rw [fieldAt_eq_idxOf?]
    cases List.idxOf? j positions with
    | none => rfl
    | some k => simp
  · cases h

end Surface

/-! ## 効果の引数で具体化した依存列の結果 -/

/-- `Surface.Check.callTel_result_math` の効果の引数の版: 依存列を効果の引数の列 `es` でも具体化し、依存列の行は `es` の
範囲にある。 -/
theorem Surface.Check.callTel_result_math_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Surface.Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val} {T : Tel}
    {as : List Ty} {es : List Eff} {a : Ty} {hh : Surface.Check.Hints} {tys : List Ty} {nt nr' nt' nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hread : ConsFieldsReadable cons)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hT : T.Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hw : (Ty.dependentFn T).WF 0 nt 0) (hn : nt ≤ as.length) (hrw : T.RowsIn (· < es.length))
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) (hf : T.result.ReadPredsAt (fun _ _ => True))
    (hv : Surface.Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (Surface.CheckFormation.instTel q.formation T as es)) (hh.ty 0) (hh.eff 0)
      hh 0 = true)
    (hsub : Surface.Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os) :
    ∀ w, MathMeaning cons ι
        (ηΓ.bindArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
        (T.result.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι ηΓ (a.subst ts []) w := by
  intro w hm
  have hts := hη.1
  have hl : os.length = tys.length := by simpa using hos.length_eq
  have hE := ObservationEnvModel.MathCtxSubst.bindParams hη hos
  have hΦ' : ∀ x ∈ liftMany tys.length Φ, x.interpret ι (ηΓ.bindArgs os) = true := by
    rw [← hl]; exact liftMany_interpret_bindArgs hΦ os
  have hts' : Ty.SupportList (· ∈ q.formation.atoms) as := has
  have hit := Surface.CheckFormation.instTel_support hT hts' hesp
  have hv' : Surface.CheckArguments.valsTel q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
      (liftMany tys.length Φ) q.proofSteps path vs
      (Tel.shiftV os.length 0 (Surface.CheckFormation.instTel q.formation T as es)) (hh.ty 0) (hh.eff 0)
      (hh.args 0) = true := by
    rw [hl]; exact hv
  obtain ⟨a', e', hb, -⟩ := Surface.CheckArguments.valsTel_bindValues path vs _ _ _ _ hv'
  have hpc0 := Surface.bindValuesTel_paramCount vs _ hb
  rw [Tel.paramCount_shiftV, Surface.CheckFormation.paramCount_instTel] at hpc0
  have hpc : T.paramCount = (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))).length := by
    rw [List.length_map, hpc0]
  have h1 := (MathMeaning.instTel_result_subst_effs_iff (q := q.formation) hread hpar hT has hesp hw hn hrw hts hasw hf ηΓ _
    hpc w).mpr hm
  have h2 := (Surface.valsTel_shift_subst_math (cons := cons) (ι := ι) hts os hv' hit (hhs.ty 0) hvs ηΓ w).mpr h1
  simp only [Surface.Check.subtype, hr] at hsub
  have ha'' : (a.shiftV tys.length 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have h3 := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha'' (hhs.le 0) hsub hE hΦ' _ h2
  rw [← hl] at h3
  exact (MathMeaning.subst_shiftV_iff hts (ObservationEnvModel.bindArgs_shift ηΓ os) a w).mp h3

/-- `Surface.Check.reflectCall_result_math` の効果の引数の版。 -/
theorem Surface.Check.reflectCall_result_math_effs {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Surface.Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val} {T : Tel}
    {as : List Ty} {es : List Eff} {a : Ty} {hh : Surface.Check.Hints} {tys : List Ty} {nt nr' nt' nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hT : T.Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hw : (Ty.dependentFn T).WF 0 nt 0) (hn : nt ≤ as.length) (hrw : T.RowsIn (· < es.length))
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv') (hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms))
    (hv : Surface.Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (Surface.CheckFormation.instTel q.formation T as es)) (hh.ty 0) (hh.eff 0)
      hh 0 = true)
    (hsub : Surface.Check.subtype q (bindParams Γ tys) (liftMany tys.length Φ) hh 0 (hh.ty 0)
      (a.shiftV tys.length 0) = true)
    (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (os : List (Option Observation))
    (hos : MathMeanings cons ι ηΓ (tys.map (·.subst ts [])) os)
    {L : LogicDefs} (hwf : Surface.LogicDefs.reflectWellFormedOk L = true) {g : FunName} {d : LogicDef}
    (hd : L.lookup g = some d) (hap : ι.apply = L.standardModel.apply) (hf : T.result.ReadPredsAt (fun _ _ => True))
    {nr nt₂ : Nat} (hretw : d.ret.WF nr nt₂ vs.length)
    (hl : (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).length = d.tparams)
    (hW : ∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv), t.WF 0 0 0)
    (hWs : ∀ t ∈ (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι), t.WF 0 0 0)
    (hps : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    (hargs : MathArgs cons ι (d.params.map (·.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []))
      (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    (hrefs : ∀ p ∈ d.argumentRefinements, p.interpret ι
      (ObservationEnvModel.ofArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os)))) = true)
    (hres : L.ResultHoldsAt cons L.standardModel g
      ((((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)).map (Ty.closeSigs ι))
      (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
    (hdecl : ∀ w, MathMeaning cons ι
        (ηΓ.bindArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
        (d.ret.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w →
      MathMeaning cons ι (ηΓ.bindArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))))
        (T.result.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)) []) w) :
    MathMeaning cons ι ηΓ (a.subst ts [])
      (ι.apply (.defined g) (Ty.typeArgSorts (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv)))
        (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os)))) := by
  have ho : ∀ t ∈ ((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues ηΓ.closeEnv), t.Ordinary := by
    intro t ht
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact Ty.closeValues_ordinary _ u
  have h1 := LogicDefs.ResultHoldsAt.closeSigs_math hcons hread hwf hd hap hres hl hWs ho hps hrr hargs hrefs
  have hlen : (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))).length = vs.length :=
    List.length_map _
  have h2 := (MathMeaning.subst_env_agree hpar hW hretw (fun i hi =>
    ObservationEnvModel.ofArgs_agree_bindArgs ηΓ _ i (by rw [hlen]; exact hi)) _).mp h1
  exact Surface.Check.callTel_result_math_effs hr hD hread hpar ha hhs hT has hw hn hrw hasw hesp hf hv hsub hvs hη hΦ os hos
    _ (hdecl _ h2)

/-! ## 範囲の実引数で具体化した依存列 -/

/-- 範囲の実引数で具体化した型（生の代入の後に台の原子で正規化した型）の、型引数を代入した型の数学の意味は、もとの型の
意味である（有限支持を問わない）。 -/
theorem MathMeaning.instRange_subst_iff {cons ι η} (hread : ConsFieldsReadable cons) (s : List Atom)
    (rs : List RangeExpr) (a : Ty) (ts : List Ty) (es : List Eff) (o : Option Observation) :
    MathMeaning cons ι η (((a.rawBind (SubstEnv.rangesOnly rs)).normWith s).subst ts es) o ↔
      MathMeaning cons ι η (a.subst ts es) o := by
  rw [MathMeaning.subst_normWith_iff hread, ← Ty.rawMapRanges_rangesOnly]
  exact MathMeaning.subst_rawMapRanges_iff hread _ a ts es o

/-- 範囲の実引数で具体化した、引数の名前と型の列から作る依存列は、各型を範囲の実引数で具体化した型の列から作る依存列で
ある。 -/
theorem Surface.CheckFormation.instRangeTel_signatureTel (q : Surface.CheckFormation.Input) (rs : List RangeExpr) :
    (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) →
    Surface.CheckFormation.instRangeTel q rs (signatureTel ns ps r e) =
      signatureTel ns (ps.map fun a => (a.rawBind (SubstEnv.rangesOnly rs)).normWith q.atoms)
        ((r.rawBind (SubstEnv.rangesOnly rs)).normWith q.atoms)
        ((Eff.rawBind (SubstEnv.rangesOnly rs) e).normWith q.atoms)
  | n :: ns, a :: ps, r, e => by
    have ih := Surface.CheckFormation.instRangeTel_signatureTel q rs ns ps r e
    simp only [Surface.CheckFormation.instRangeTel] at ih ⊢
    simp only [signatureTel, Tel.rawBind, SubstEnv.rangesOnly_up, Tel.normWith, List.map_cons, ih]
  | [], _, r, e => by
    simp [Surface.CheckFormation.instRangeTel, signatureTel, Tel.rawBind, Tel.normWith]
  | _ :: _, [], r, e => by
    simp [Surface.CheckFormation.instRangeTel, signatureTel, Tel.rawBind, Tel.normWith]

/-! ## 範囲の実引数の具体化と読む位置の条件 -/

mutual
  /-- 範囲の位置を写しても、読む位置に型変数の適用が無いことは保たれる。 -/
  theorem Ty.readPredsAt_true_rawMapRanges (ρ : Nat → RangeIx) :
      (a : Ty) → a.ReadPredsAt (fun _ _ => True) → (a.rawMapRanges ρ).ReadPredsAt (fun _ _ => True)
    | .refined a _, h => ⟨Ty.readPredsAt_true_rawMapRanges ρ a h.1, fun _ _ => trivial⟩
    | .list a, h => Ty.readPredsAt_true_rawMapRanges ρ a h
    | .data _ as, h => Ty.readPredsAtList_true_rawMapRanges ρ as h
    | .tapp _ _, h => h.elim
    | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
    | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
    | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial
  theorem Ty.readPredsAtList_true_rawMapRanges (ρ : Nat → RangeIx) :
      (as : List Ty) → Ty.ReadPredsAtList (fun _ _ => True) as →
        Ty.ReadPredsAtList (fun _ _ => True) (mapRangesTys ρ as)
    | [], _ => trivial
    | a :: as, h => ⟨Ty.readPredsAt_true_rawMapRanges ρ a h.1, Ty.readPredsAtList_true_rawMapRanges ρ as h.2⟩
end

/-- 篩を外した基の型も、読む位置に型変数の適用を持たない。 -/
theorem Ty.readPredsAt_true_core :
    (a : Ty) → a.ReadPredsAt (fun _ _ => True) → a.core.ReadPredsAt (fun _ _ => True)
  | .refined a _, h => Ty.readPredsAt_true_core a h.1
  | .list _, h => h
  | .data _ _, h => h
  | .tapp _ _, h => h
  | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
  | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .dependentFn _, _ | .external _ _, _
  | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial

/-- 篩の正規形（基の型に篩の連言を一つにまとめて付けた形）も、読む位置に型変数の適用を持たない。 -/
theorem Ty.readPredsAt_true_refineNorm {a : Ty} (h : a.ReadPredsAt (fun _ _ => True)) (p : Pred) :
    (Ty.refineNorm a p).ReadPredsAt (fun _ _ => True) := by
  unfold Ty.refineNorm Ty.packRefinements
  split
  · exact Ty.readPredsAt_true_core a h
  · exact ⟨Ty.readPredsAt_true_core a h, fun _ _ => trivial⟩

mutual
  /-- 台の原子で正規化しても、読む位置に型変数の適用が無いことは保たれる。 -/
  theorem Ty.readPredsAt_true_normWith (s : List Atom) :
      (a : Ty) → a.ReadPredsAt (fun _ _ => True) → (a.normWith s).ReadPredsAt (fun _ _ => True)
    | .refined a p, h => Ty.readPredsAt_true_refineNorm (Ty.readPredsAt_true_normWith s a h.1) p
    | .list a, h => Ty.readPredsAt_true_normWith s a h
    | .data _ as, h => Ty.readPredsAtList_true_normTysWith s as h
    | .tapp _ _, h => h.elim
    | .dependentFn t, _ => by
      show (Ty.foldFnWith s (Tel.normWith s t)).ReadPredsAt (fun _ _ => True)
      unfold Ty.foldFnWith
      split <;> trivial
    | .base _, _ | .opaque _ _, _ | .fn _ _ _ _, _ | .tvar _, _ | .reference _, _ | .lazy _, _ | .cont _ _ _, _
    | .map _ _, _ | .set _, _ | .bytes, _ | .dict _ _, _ | .ctor _, _ | .external _ _, _
    | .scoped _ _ _, _ | .pathBases, _ | .scopePattern _, _ => trivial
  theorem Ty.readPredsAtList_true_normTysWith (s : List Atom) :
      (as : List Ty) → Ty.ReadPredsAtList (fun _ _ => True) as →
        Ty.ReadPredsAtList (fun _ _ => True) (Ty.normTysWith s as)
    | [], _ => trivial
    | a :: as, h => ⟨Ty.readPredsAt_true_normWith s a h.1, Ty.readPredsAtList_true_normTysWith s as h.2⟩
end

/-- 範囲の実引数の具体化（`CheckArguments.functionRangeTel`）を引数の名前と型の列から作る依存列に当てた形は、各型を同じ
写像で写した列から作る依存列である。写した型に型引数を代入した型の数学の意味はもとの型の意味であり、読む位置の条件も
保たれる。範囲の実引数が空なら写像は恒等である。 -/
theorem Surface.CheckArguments.functionRangeTel_signatureTel_cases (q : Surface.CheckFormation.Input)
    (rs : List RangeExpr) (ns : List String) (ps : List Ty) (r : Ty) (e : Eff) :
    ∃ (g : Ty → Ty) (e' : Eff),
      Surface.CheckArguments.functionRangeTel q rs (signatureTel ns ps r e) = signatureTel ns (ps.map g) (g r) e' ∧
      (∀ {cons : ConName → Option ConDecl} {ι : SymbolModel}, ConsFieldsReadable cons →
        ∀ (η : ObservationEnvModel) (W : List Ty) (b : Ty) (o : Option Observation),
          MathMeaning cons ι η ((g b).subst W []) o ↔ MathMeaning cons ι η (b.subst W []) o) ∧
      (∀ b : Ty, b.ReadPredsAt (fun _ _ => True) → (g b).ReadPredsAt (fun _ _ => True)) := by
  cases rs with
  | nil =>
    exact ⟨id, e, by simp [Surface.CheckArguments.functionRangeTel], fun _ _ _ _ _ => Iff.rfl, fun _ h => h⟩
  | cons x xs =>
    refine ⟨fun a => (a.rawBind (SubstEnv.rangesOnly (x :: xs))).normWith q.atoms, _,
      Surface.CheckFormation.instRangeTel_signatureTel q (x :: xs) ns ps r e,
      fun hread η W b o => MathMeaning.instRange_subst_iff hread q.atoms (x :: xs) b W [] o, fun b h => ?_⟩
    apply Ty.readPredsAt_true_normWith
    rw [← Ty.rawMapRanges_rangesOnly]
    exact Ty.readPredsAt_true_rawMapRanges _ b h

/-- 範囲の実引数を具体化した依存列の整形式の事実: 宣言の依存列が台の原子に支持され、範囲の実引数の原子の像も台にあり、
範囲の実引数が宣言の範囲の仮引数に合えば（`rangesFit`）、具体化した依存列も台に支持され、範囲の変数を持たない整形式で、
行の条件も保つ。 -/
theorem Surface.CheckArguments.functionRangeTel_facts {q : Surface.CheckFormation.Input} {rs : List RangeExpr}
    {ks : List Scope.Domain.Kind} {t : Tel} {nt : Nat} {pe : Nat → Prop}
    (ht : t.Support (· ∈ q.atoms)) (hr : ∀ a ∈ q.atoms, a.instR rs ∈ q.atoms)
    (hfit : Surface.CheckArguments.rangesFit rs ks = true) (hw : (Ty.dependentFn t).WF ks.length nt 0)
    (hrw : t.RowsIn pe) :
    (Surface.CheckArguments.functionRangeTel q rs t).Support (· ∈ q.atoms) ∧
      (Ty.dependentFn (Surface.CheckArguments.functionRangeTel q rs t)).WF 0 nt 0 ∧
      (Surface.CheckArguments.functionRangeTel q rs t).RowsIn pe := by
  refine ⟨Surface.CheckArguments.functionRangeTel_support ht hr, ?_⟩
  rw [Surface.CheckArguments.functionRangeTel_eq ht hr]
  obtain ⟨hlen, -, hwf⟩ := Surface.CheckArguments.rangesFit_sound hfit
  cases rs with
  | nil =>
    have hks : ks = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hks
    exact ⟨hw, hrw⟩
  | cons x xs =>
    refine ⟨?_, Tel.rowsIn_instR hrw _⟩
    simp only [Ty.WF] at hw ⊢
    simp only [rangeTel, Tel.instR, Tel.substRAt, Tel.mapRanges]
    refine Tel.rawMapRanges_norm_wf t hw (fun ix hix => ?_)
    cases ix with
    | fixed r0 => exact hix
    | rvar i =>
      simp only [RangeIx.WF] at hix
      have hi : i < (x :: xs).length := by rw [hlen]; exact hix
      simp only [mapIx, rangeAt, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.getElem?_eq_getElem hi]
      exact hwf _ (List.getElem_mem hi)

/-- 引数の型の列の各型を、型引数を代入した型の意味を保つ写像で写しても、引数の列の数学の意味は変わらない。 -/
theorem MathArgs.map_subst_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {W : List Ty} {g : Ty → Ty}
    (hg : ∀ (η : ObservationEnvModel) (W' : List Ty) (b : Ty) (o : Option Observation),
      MathMeaning cons ι η ((g b).subst W' []) o ↔ MathMeaning cons ι η (b.subst W' []) o)
    (ps : List Ty) (os : List (Option Observation)) :
    MathArgs cons ι ((ps.map g).map (·.subst W [])) os ↔ MathArgs cons ι (ps.map (·.subst W [])) os := by
  unfold MathArgs
  simp only [List.length_map]
  refine and_congr Iff.rfl (forall_congr' fun i => ⟨fun h a o ha ho => ?_, fun h a o ha ho => ?_⟩)
  · cases hb : ps[i]? with
    | none => simp [hb] at ha
    | some b =>
      simp only [List.getElem?_map, hb, Option.map_some, Option.some.injEq] at ha
      subst ha
      exact (hg _ _ b o).mp (h _ o (by simp [List.getElem?_map, hb]) ho)
  · cases hb : ps[i]? with
    | none => simp [hb] at ha
    | some b =>
      simp only [List.getElem?_map, hb, Option.map_some, Option.some.injEq] at ha
      subst ha
      exact (hg _ _ b o).mpr (h _ o (by simp [List.getElem?_map, hb]) ho)

end Benitoite.Release.Refinement
