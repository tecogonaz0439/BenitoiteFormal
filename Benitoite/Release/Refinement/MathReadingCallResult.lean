import Benitoite.Release.Refinement.MathReadingCallWitness
import Benitoite.Release.Refinement.MathReadingCloseValues
import Benitoite.Release.Refinement.MathReadingCharacters
import Benitoite.Release.Refinement.MathReadingEraseRangesMeaning

/-!
# 依存列に引数を束縛する呼出しの、結果の型の数学の意味

名前付き関数の呼出しの検査は、評価した引数を新しい局所の変数に束縛した文脈で、呼出しの型引数で具体化した依存列に
値の列を順に当て（`CheckArguments.valsTel`）、当てた結果の型から検査の型への部分型を確かめる。この段では、その検査から
結果の型の数学の意味を次の形で取り出す。

- 値の列を依存列に順に当てた型（`bindValuesTel`）に閉じた型引数を代入した型の意味は、依存列の結果の型に代入した型を、
  値の項の解釈を引数に並べた環境で読む意味である（`Surface.bindValuesTel_subst_math`）。
- 呼出しの型引数で具体化した依存列の結果の型に呼ぶ側の閉じた型引数を代入した型の意味は、宣言の依存列の結果の型に、
  型引数の局所の値を項に置いて閉じた列を代入した型の意味である（`MathMeaning.instTel_result_subst_iff`）。
- 二つを組んで、宣言の依存列の結果の型に閉じた型引数の列を代入した型の意味を満たす値は、検査の型の意味を満たす
  （`Surface.Check.callTel_result_math`）。
-/

namespace Benitoite.Release.Refinement

/-- 依存列の仮引数の数。 -/
def Tel.paramCount : Tel → Nat
  | .done _ _ => 0
  | .param _ _ t => t.paramCount + 1

theorem SubstEnv.upN_succ (θ : SubstEnv) (k : Nat) : θ.upN (k + 1) = (θ.upN k).up := rfl

theorem SubstEnv.upN_up (θ : SubstEnv) : (k : Nat) → θ.up.upN k = θ.upN (k + 1)
  | 0 => rfl
  | k + 1 => by rw [SubstEnv.upN_succ, SubstEnv.upN_up θ k, ← SubstEnv.upN_succ]

theorem Tel.result_rawBind (θ : SubstEnv) : (t : Tel) → (Tel.rawBind θ t).result = t.result.rawBind (θ.upN t.paramCount)
  | .done _ _ => rfl
  | .param _ _ t => by
    simp only [Tel.rawBind, Tel.result, Tel.paramCount]
    rw [Tel.result_rawBind θ.up t, SubstEnv.upN_up]

theorem Tel.paramCount_rawBind (θ : SubstEnv) : (t : Tel) → (Tel.rawBind θ t).paramCount = t.paramCount
  | .done _ _ => rfl
  | .param _ _ t => by simp only [Tel.rawBind, Tel.paramCount, Tel.paramCount_rawBind θ.up t]

theorem Tel.result_norm : (t : Tel) → (Tel.norm t).result = t.result.norm
  | .done _ _ => by simp only [Tel.norm, Tel.result]
  | .param _ _ t => by simp only [Tel.norm, Tel.result]; exact Tel.result_norm t

theorem Tel.paramCount_normWith (s : List Atom) : (t : Tel) → (Tel.normWith s t).paramCount = t.paramCount
  | .done _ _ => by simp only [Tel.normWith, Tel.paramCount]
  | .param _ _ t => by simp only [Tel.normWith, Tel.paramCount]; rw [Tel.paramCount_normWith s t]

theorem Surface.CheckFormation.paramCount_bindValueTel (q : Surface.CheckFormation.Input) (v : Val) (t : Tel) :
    (Surface.CheckFormation.bindValueTel q v t).paramCount = t.paramCount := by
  unfold Surface.CheckFormation.bindValueTel
  rw [Tel.paramCount_normWith, Tel.paramCount_rawBind]

/-- 値の列を依存列に順に当てた結果が得られれば、依存列の仮引数の数は値の数である。 -/
theorem Surface.bindValuesTel_paramCount {q : Surface.CheckFormation.Input} :
    (vs : List Val) → (T : Tel) → {a : Ty} → {e : Eff} → Surface.bindValuesTel q vs T = some (a, e) →
      T.paramCount = vs.length
  | [], .done _ _, _, _, _ => rfl
  | v :: vs, .param _ _ rest, _, _, h => by
    simp only [Surface.bindValuesTel] at h
    have := Surface.bindValuesTel_paramCount vs _ h
    rw [Surface.CheckFormation.paramCount_bindValueTel] at this
    simp only [Tel.paramCount, List.length_cons, this]
  | [], .param .., _, _, h | _ :: _, .done .., _, _, h => by simp [Surface.bindValuesTel] at h

/-- 依存列の `k` 個の仮引数の下で最初の仮引数に値を当てた型の数学の意味は、元の型を、値の解釈を `k` 個の引数の下に置いた
環境で読む意味である。 -/
private theorem MathMeaning.rawBind_valEnv_upN_head_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {v : Val} {u : Term} (hv : v.toTerm? = some u) {σ : Nat → Val} (h0 : σ 0 = v) (hs : ∀ j, σ (j + 1) = .var j)
    (η : ObservationEnvModel) (us : List (Option Observation)) (X : Ty) (w : Option Observation) :
    MathMeaning cons ι (η.bindArgs us) (X.rawBind ((valEnv σ).upN us.length)) w ↔
      MathMeaning cons ι (η.bindArgs (u.interpret ι η :: us)) X w := by
  rw [← valEnv_upN, valEnv_upSubst]
  have hraw : ∀ ν : ObservationEnv, X.rawBind (SubstEnv.valuesOnly ν) = X.rawSubstV ν := by
    intro ν; rw [Ty.rawSubstV_eq_rawBind]; rfl
  rw [hraw]
  have hσ : ∀ i, ((σ i).toTerm?).isSome = true := by
    intro i
    cases i with
    | zero => simp [h0, hv]
    | succ j => simp [hs, Val.toTerm?]
  have htot : ∀ i, (upTerms us.length (valEnv σ).values i).isSome = true := by
    intro i
    simp only [upTerms]
    split
    · rfl
    · simp only [Option.isSome_map, valEnv]; exact hσ _
  refine (MathMeaning.rawSubstV_iff htot X w).trans ?_
  have hsh : (fun j => (η.bindArgs us) (j + us.length)) = η := by
    funext j
    have h := ObservationEnvModel.bindArgs_shift η us j
    simpa [shiftIndex] using h
  have hm : ObservationEnv.imageModel ι (η.bindArgs us) (upTerms us.length (valEnv σ).values) =
      η.bindArgs (u.interpret ι η :: us) := by
    funext i
    simp only [ObservationEnv.imageModel, upTerms]
    split
    · rename_i hi
      have hi1 : i < us.length + 1 := by omega
      simp only [Option.bind_some, Term.interpret, ObservationEnvModel.bindArgs, hi, hi1, List.length_cons,
        ↓reduceIte, List.reverse_cons]
      rw [List.getElem?_append_left (by simpa using hi)]
    · rename_i hi
      simp only [valEnv]
      rcases hk : i - us.length with _ | j
      · have hi' : i = us.length := by omega
        subst hi'
        simp only [h0, hv, Option.map_some, Option.bind_some, termBind]
        rw [Term.interpret_rename_model u (fun j => j + us.length) (η.bindArgs us), hsh]
        simp [ObservationEnvModel.bindArgs]
      · simp only [hs, Val.toTerm?, Option.map_some, Option.bind_some, termBind]
        rw [Term.interpret_rename_model (.var j) (fun j => j + us.length) (η.bindArgs us), hsh]
        have h1 : ¬ i < us.length + 1 := by omega
        simp only [Term.interpret, ObservationEnvModel.bindArgs, List.length_cons, h1, ↓reduceIte]
        congr 1
        omega
  rw [hm]

/-- 依存列の `k` 個の仮引数の下で最初の仮引数に値を当てた型の数学の意味は、元の型を、値の解釈を `k` 個の引数の下に置いた
環境で読む意味である。 -/
theorem MathMeaning.rawBind_argumentsEnv_upN_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {v : Val} {u : Term} (hv : v.toTerm? = some u) (η : ObservationEnvModel) (us : List (Option Observation))
    (X : Ty) (w : Option Observation) :
    MathMeaning cons ι (η.bindArgs us) (X.rawBind ((Tel.argumentsEnv v).upN us.length)) w ↔
      MathMeaning cons ι (η.bindArgs (u.interpret ι η :: us)) X w := by
  unfold Tel.argumentsEnv
  exact MathMeaning.rawBind_valEnv_upN_head_iff hv rfl (fun _ => rfl) η us X w

theorem Surface.bindValuesTel_support {q : Surface.CheckFormation.Input} :
    (vs : List Val) → (T : Tel) → T.Support (· ∈ q.atoms) → {a : Ty} → {e : Eff} →
      Surface.bindValuesTel q vs T = some (a, e) → a.Support (· ∈ q.atoms)
  | [], .done _ _, hT, _, _, h => by
    simp only [Surface.bindValuesTel, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hT.1
  | v :: vs, .param _ _ rest, hT, _, _, h => by
    simp only [Surface.bindValuesTel] at h
    exact Surface.bindValuesTel_support vs _ (Surface.CheckFormation.bindValueTel_support (v := v) hT.2) h
  | [], .param .., _, _, _, h | _ :: _, .done .., _, _, _, h => by simp [Surface.bindValuesTel] at h

theorem Tel.result_shiftV (k : Nat) : (c : Nat) → (t : Tel) →
    (Tel.shiftV k c t).result = t.result.shiftV k (c + t.paramCount)
  | _, .done _ _ => rfl
  | c, .param _ _ t => by
    simp only [Tel.shiftV, Tel.result, Tel.paramCount]
    rw [Tel.result_shiftV k (c + 1) t]
    congr 1
    omega

theorem Tel.paramCount_shiftV (k : Nat) : (c : Nat) → (t : Tel) → (Tel.shiftV k c t).paramCount = t.paramCount
  | _, .done _ _ => rfl
  | c, .param _ _ t => by simp only [Tel.shiftV, Tel.paramCount, Tel.paramCount_shiftV k (c + 1) t]

theorem Tel.support_shiftV_iff (p : Atom → Prop) (t : Tel) (k c : Nat) :
    (Tel.shiftV k c t).Support p ↔ t.Support p := by
  rw [Tel.shiftV_eq_renameValues]; exact Tel.support_renameValues_iff p t _

/-- 引数を束縛した環境で、束縛した引数の下に `n` 個の引数を足した環境は、`k` だけずらした読みで、束縛の無い環境に
`n` 個の引数を足した環境と対応する。 -/
theorem ObservationEnvModel.bindArgs_bindArgs_shift (η : ObservationEnvModel) (os us : List (Option Observation)) :
    ∀ i, ((η.bindArgs os).bindArgs us) (shiftIndex os.length us.length i) = (η.bindArgs us) i := by
  intro i
  simp only [shiftIndex, ObservationEnvModel.bindArgs]
  by_cases hi : i < us.length
  · simp [hi]
  · have h1 : ¬ i + os.length < us.length := by omega
    simp only [hi, ↓reduceIte, h1]
    have h3 : ¬ i + os.length - us.length < os.length := by omega
    simp only [h3, ↓reduceIte]
    congr 1
    omega

/-! ## 閉じた型引数の代入の下 -/

/-- 閉じた型引数の代入と、値の変数の生の置換は入れ替わる。 -/
theorem Ty.rawSubstV_rawBind_closed {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) (Y : Ty) (σ : ObservationEnv) :
    (Y.rawSubstV σ).rawBind (typeEnvAt 0 ts []) = (Y.rawBind (typeEnvAt 0 ts [])).rawSubstV σ := by
  rw [Ty.rawBind_substV Y (typeEnvAt 0 ts []) rfl σ, typeEnvAt_mapValues]
  congr 2
  · exact (List.map_congr_left (fun t ht => Ty.rawSubstV_of_wf_zero (hts t ht) σ) |>.trans (List.map_id _)).symm

/-- 閉じた型引数を代入した型の意味で、値の変数を全域の置換で置いた型は、元の型を置換の像の環境で読む。 -/
theorem MathMeaning.subst_rawSubstV_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) {ν : ObservationEnv} (hν : ∀ i, (ν i).isSome = true) (Y : Ty)
    (o : Option Observation) :
    MathMeaning cons ι η ((Y.rawSubstV ν).subst ts []) o ↔ MathMeaning cons ι (ν.imageModel ι η) (Y.subst ts []) o := by
  rw [MathMeaning.subst_iff_rawBind, MathMeaning.subst_iff_rawBind, Ty.rawSubstV_rawBind_closed hts]
  exact MathMeaning.rawSubstV_iff hν _ o

/-- 閉じた型引数を代入した型の意味は、値の変数のずらしを外の環境へ戻せる。 -/
theorem MathMeaning.subst_shiftV_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η η' : ObservationEnvModel}
    {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) {k c : Nat} (hη : ∀ i, η' (shiftIndex k c i) = η i) (Y : Ty)
    (o : Option Observation) :
    MathMeaning cons ι η' ((Y.shiftV k c).subst ts []) o ↔ MathMeaning cons ι η (Y.subst ts []) o := by
  rw [Ty.shiftV_eq_renameTy, renameTy_eq_rawSubstV, MathMeaning.subst_rawSubstV_iff hts (fun _ => rfl)]
  have he : ObservationEnv.imageModel ι η' (fun i => some (.var (shiftIndex k c i))) = η := by
    funext i
    simp only [ObservationEnv.imageModel, Option.bind_some, Term.interpret, hη]
  rw [he]

/-- 依存列の `k` 個の仮引数の下で最初の仮引数に値を当てた型に、閉じた型引数を代入した型の数学の意味（`k` 個の引数の下に
値の解釈を置いた環境で読む）。 -/
theorem MathMeaning.subst_rawBind_argumentsEnv_upN_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) {v : Val} {u : Term} (hv : v.toTerm? = some u)
    (η : ObservationEnvModel) (us : List (Option Observation)) (X : Ty) (w : Option Observation) :
    MathMeaning cons ι (η.bindArgs us) ((X.rawBind ((Tel.argumentsEnv v).upN us.length)).subst ts []) w ↔
      MathMeaning cons ι (η.bindArgs (u.interpret ι η :: us)) (X.subst ts []) w := by
  have h := MathMeaning.rawBind_argumentsEnv_upN_iff (cons := cons) (ι := ι) hv η us
    (X.rawBind (typeEnvAt 0 ts [])) w
  unfold Tel.argumentsEnv at h ⊢
  rw [← valEnv_upN, valEnv_upSubst] at h ⊢
  have hraw : ∀ (ν : ObservationEnv) (Z : Ty), Z.rawBind (SubstEnv.valuesOnly ν) = Z.rawSubstV ν := by
    intro ν Z; rw [Ty.rawSubstV_eq_rawBind]; rfl
  rw [hraw] at h ⊢
  rw [MathMeaning.subst_iff_rawBind, MathMeaning.subst_iff_rawBind, Ty.rawSubstV_rawBind_closed hts]
  exact h

/-- 値の列を依存列に順に当てた結果の型に閉じた型引数を代入した型の数学の意味は、依存列の結果の型に代入した型を、値の
解釈を引数に並べた環境で読む意味である（全ての値が項に写る場合）。 -/
theorem Surface.bindValuesTel_subst_math {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {q : Surface.CheckFormation.Input} {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) :
    (vs : List Val) → (T : Tel) → T.Support (· ∈ q.atoms) → (∀ v ∈ vs, (v.toTerm?).isSome = true) →
      {a : Ty} → {e : Eff} → Surface.bindValuesTel q vs T = some (a, e) →
      ∀ (η : ObservationEnvModel) (w : Option Observation),
        MathMeaning cons ι η (a.subst ts []) w ↔
          MathMeaning cons ι (η.bindArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι η)))
            (T.result.subst ts []) w
  | [], .done r _, _, _, _, _, h, η, w => by
    simp only [Surface.bindValuesTel, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb : η.bindArgs [] = η := by funext i; simp [ObservationEnvModel.bindArgs]
    simp only [List.map_nil, hb, Tel.result]
  | v :: vs, .param _ _ rest, hT, hvs, _, _, h, η, w => by
    simp only [Surface.bindValuesTel] at h
    have hrest : rest.Support (· ∈ q.atoms) := hT.2
    have hT' := Surface.CheckFormation.bindValueTel_support (v := v) hrest
    have ih := Surface.bindValuesTel_subst_math (cons := cons) (ι := ι) hts vs _ hT'
      (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) h η w
    rw [ih]
    have hpc := Surface.bindValuesTel_paramCount vs _ h
    rw [Surface.CheckFormation.paramCount_bindValueTel] at hpc
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hvs v List.mem_cons_self)
    rw [Surface.CheckFormation.bindValueTel_eq hrest, Tel.bind, Tel.result_norm, Tel.result_rawBind,
      Ty.subst_norm_source, hpc]
    have hlen : (vs.map fun v => (v.toTerm?).bind (Term.interpret ι η)).length = vs.length := List.length_map _
    rw [← hlen, MathMeaning.subst_rawBind_argumentsEnv_upN_iff hts hu]
    simp only [List.map_cons, hu, Option.bind_some, Tel.result]
  | [], .param .., _, _, _, _, h, _, _ | _ :: _, .done .., _, _, _, _, h, _, _ => by
    simp [Surface.bindValuesTel] at h

/-- `Surface.valsTel_shift_math` の、閉じた型引数を代入した型の版。 -/
theorem Surface.valsTel_shift_subst_math {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {q : Surface.CheckFormation.Input} {D : Surface.Declarations} {B : Builtins}
    {sat : Surface.CheckArguments.SatDec} {C : TypeCtx} {Γ0 : Ctx} {j : Nat} {Γ : Ctx} {Φ : List Pred} {limit : Nat}
    {path : List Nat} {vs : List Val} {t : Tel} {r : Ty} {e : Eff} {gs : List Surface.CheckArguments.ElemGuide}
    {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) (os : List (Option Observation))
    (hv : Surface.CheckArguments.valsTel q D B sat C Γ0 j Γ Φ limit path vs (Tel.shiftV os.length 0 t) r e gs = true)
    (ht : t.Support (· ∈ q.atoms)) (hr : r.Support (· ∈ q.atoms)) (hvs : ∀ v ∈ vs, (v.toTerm?).isSome = true)
    (η : ObservationEnvModel) (w : Option Observation) :
    MathMeaning cons ι (η.bindArgs os) (r.subst ts []) w ↔
      MathMeaning cons ι (η.bindArgs (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (η.bindArgs os))))
        (t.result.subst ts []) w := by
  obtain ⟨a', e', hb, heq⟩ := Surface.CheckArguments.valsTel_bindValues path vs _ r e gs hv
  have hT : (Tel.shiftV os.length 0 t).Support (· ∈ q.atoms) := (Tel.support_shiftV_iff _ t _ _).mpr ht
  have ha' := Surface.bindValuesTel_support vs _ hT hb
  have hty : a' = r := (Surface.CheckCompare.rawTyEq_spec ha' hr).mp heq
  subst hty
  rw [Surface.bindValuesTel_subst_math (cons := cons) (ι := ι) hts vs _ hT hvs hb (η.bindArgs os) w,
    Tel.result_shiftV, Nat.zero_add]
  have hpc := Surface.bindValuesTel_paramCount vs _ hb
  have hl : t.paramCount = (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (η.bindArgs os))).length := by
    rw [List.length_map, ← hpc, Tel.paramCount_shiftV]
  rw [hl]
  exact MathMeaning.subst_shiftV_iff hts (ObservationEnvModel.bindArgs_bindArgs_shift η os _) _ w

/-! ## 型引数を具体化した依存列の結果の型 -/

/-- 型引数の代入の環境を `n` 個の値の束縛の下へ持ち上げた環境は、型引数を `n` だけずらした代入の環境である。 -/
theorem typeEnvAt_upN (ts : List Ty) (es : List Eff) : (n : Nat) →
    (typeEnvAt 0 ts es).upN n = typeEnvAt 0 (ts.map (Ty.shiftV n 0)) (es.map (Eff.shiftV n 0))
  | 0 => by
    have h1 : ts.map (Ty.shiftV 0 0) = ts := (List.map_congr_left fun a _ => Ty.shiftV_zero a 0).trans (List.map_id _)
    have h2 : es.map (Eff.shiftV 0 0) = es :=
      (List.map_congr_left fun e _ => Eff.shiftV_zero e 0).trans (List.map_id _)
    rw [h1, h2]
    rfl
  | n + 1 => by
    rw [SubstEnv.upN_succ, typeEnvAt_upN ts es n, typeEnvAt_up, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun a _ => Ty.shiftV_add a n 1
    · exact List.map_congr_left fun e _ => Eff.shiftV_add e n 1

theorem Surface.CheckFormation.paramCount_instTel (q : Surface.CheckFormation.Input) (t : Tel) (ts : List Ty)
    (es : List Eff) : (Surface.CheckFormation.instTel q t ts es).paramCount = t.paramCount := by
  unfold Surface.CheckFormation.instTel
  rw [Tel.paramCount_normWith, Tel.paramCount_rawBind]

/-- 閉じた型引数の代入の環境は、値の束縛の下へ持ち上げても変わらない。 -/
theorem typeEnvAt_upN_closed {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) :
    (n : Nat) → (typeEnvAt 0 ts []).upN n = typeEnvAt 0 ts []
  | 0 => rfl
  | n + 1 => by rw [SubstEnv.upN_succ, typeEnvAt_upN_closed hts n, typeEnvAt_up_closed hts]

/-- 閉じた型引数を代入した依存列の結果の型は、結果の型に代入した型である。 -/
theorem Tel.result_substAt_closed {ts : List Ty} (hts : ∀ t ∈ ts, t.WF 0 0 0) (t : Tel) :
    (Tel.substAt 0 ts [] t).result = t.result.subst ts [] := by
  rw [Tel.substAt, Tel.bind, Tel.result_norm, Tel.result_rawBind, typeEnvAt_upN_closed hts, Ty.subst_eq_rawBind_norm]

/-- 型引数で具体化した依存列の結果の型は、宣言の依存列の結果の型に、仮引数の数だけずらした型引数を生で代入した型の
正規形である。 -/
theorem instantiatedTel_result (t : Tel) (ts : List Ty) (es : List Eff) :
    (instantiatedTel t ts es).result =
      (t.result.rawBind (typeEnvAt 0 (ts.map (Ty.shiftV t.paramCount 0)) (es.map (Eff.shiftV t.paramCount 0)))).norm := by
  rw [instantiatedTel, Tel.bind, Tel.result_norm, Tel.result_rawBind, typeEnvAt_upN]

/-- 位置ごとに意味の同値な型の列を代入した型の意味は同値である（`MathMeaning.subst_congr` の全ての大きさの版）。 -/
theorem MathMeaning.subst_congr_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    (hread : ConsFieldsReadable cons) {As Bs : List Ty} (hl : As.length = Bs.length)
    (h : ∀ (i : Nat) (A B : Ty), As[i]? = some A → Bs[i]? = some B →
      ∀ o, MathMeaning cons ι η A o ↔ MathMeaning cons ι η B o)
    (f : Ty) (hf : f.ReadPredsAt (fun _ _ => True)) (o : Option Observation) :
    MathMeaning cons ι η (f.subst As []) o ↔ MathMeaning cons ι η (f.subst Bs []) o :=
  MathMeaning.subst_congr hread _ ⟨hl, fun i A B hA hB o' _ => h i A B hA hB o'⟩ f hf o (Nat.le_refl _)

/-- 範囲の変数を消した型の数学の意味は、もとの型の数学の意味である（`MathMeaning.subst_eraseRanges_iff` の、型引数を
代入しない形）。 -/
theorem MathMeaning.eraseRanges_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    (hread : ConsFieldsReadable cons) (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η a.eraseRanges o ↔ MathMeaning cons ι η a o := by
  have h := MathMeaning.rawBind_eraseRanges (cons := cons) (ι := ι) (n := Observation.optSizeOpt o) (η := η) hread
    (θ := renEnv id) rfl a
  rw [Ty.rawBind_id, Ty.rawBind_id] at h
  exact (h o (Nat.le_refl _)).symm

/-- 型引数の列の sort の列は、型引数の範囲の変数を消しても変わらない。 -/
theorem Ty.typeArgSorts_eraseRanges (ts : List Ty) :
    Ty.typeArgSorts (ts.map Ty.eraseRanges) = Ty.typeArgSorts ts := by
  simp [Ty.typeArgSorts, Ty.sort?_eraseRanges]

/-- 引数を束縛した環境で、束縛の数だけずらした型引数の列を代入した型の意味は、型引数の範囲の変数を消し、局所の値を外の
環境の項に置いて閉じた列を代入した型の意味と同じである。型引数は、範囲の変数を消した型が整形式であればよい。 -/
theorem MathMeaning.subst_shiftV_closeValues_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {nr nt nv : Nat}
    {As : List Ty} (hw : ∀ a ∈ As, a.eraseRanges.WF nr nt nv) (η : ObservationEnvModel) (us : List (Option Observation))
    (f : Ty) (hf : f.ReadPredsAt (fun _ _ => True)) (o : Option Observation) :
    MathMeaning cons ι (η.bindArgs us) (f.subst (As.map (Ty.shiftV us.length 0)) []) o ↔
      MathMeaning cons ι (η.bindArgs us) (f.subst ((As.map Ty.eraseRanges).map (Ty.closeValues η.closeEnv)) []) o := by
  refine MathMeaning.subst_congr_iff hread (by simp) ?_ f hf o
  intro i A B hA hB o'
  simp only [List.getElem?_map] at hA hB
  cases hi : As[i]? with
  | none => simp [hi] at hA
  | some a =>
    simp only [hi, Option.map_some, Option.some.injEq] at hA hB
    subst hA hB
    rw [MathMeaning.shiftV_iff (ObservationEnvModel.bindArgs_shift η us), ← MathMeaning.eraseRanges_iff hread a]
    exact MathMeaning.closeValues_env_iff hread hpar (hw a (List.mem_of_getElem? hi)) η _ o'

/-- 呼出しの型引数 `as` で具体化した依存列の結果の型に呼ぶ側の閉じた型引数を代入した型の意味（引数を束縛した環境で
読む）は、宣言の依存列の結果の型に、型引数の局所の値を外の環境の項に置いて閉じた列を代入した型の意味である。 -/
theorem MathMeaning.instTel_result_subst_iff {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hread : ConsFieldsReadable cons) (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    {q : Surface.CheckFormation.Input} {T : Tel} {as ts : List Ty} {nt nr' nt' nv' : Nat}
    (hT : T.Support (· ∈ q.atoms)) (has : Ty.SupportList (· ∈ q.atoms) as) (hw : (Ty.dependentFn T).WF 0 nt 0)
    (hn : nt ≤ as.length) (hr : T.RowsIn (· < 0)) (hts : ∀ t ∈ ts, t.WF 0 0 0)
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv') (hf : T.result.ReadPredsAt (fun _ _ => True))
    (η : ObservationEnvModel) (us : List (Option Observation)) (hpc : T.paramCount = us.length)
    (o : Option Observation) :
    MathMeaning cons ι (η.bindArgs us) ((Surface.CheckFormation.instTel q T as []).result.subst ts []) o ↔
      MathMeaning cons ι (η.bindArgs us) (T.result.subst (((as.map (·.subst ts [])).map Ty.eraseRanges).map (Ty.closeValues η.closeEnv)) [])
        o := by
  rw [Surface.CheckFormation.instTel_eq hT has (by simp), ← Tel.result_substAt_closed hts,
    instantiatedTel_subst_typeArgs hw hn (by simpa using hr) ts, List.map_nil, instantiatedTel_result, List.map_nil,
    MathMeaning.norm_iff, ← MathMeaning.subst_iff_rawBind, hpc]
  have hm : as.map (Ty.substAt 0 ts []) = as.map (·.subst ts []) := rfl
  rw [hm]
  exact MathMeaning.subst_shiftV_closeValues_iff hread hpar (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hasw b hb) η us _ hf o

/-- 依存列に引数を束縛する規則での名前付き関数の呼出しの、結果の型の数学の意味の段: 呼出しの型引数 `as` で具体化した
依存列の検査（評価した引数を束縛した文脈）と部分型の検査が通り、評価した引数の観測 `os` が引数の型の意味を満たし、
依存列に当てた値が項に写るなら、宣言の依存列の結果の型に閉じた型引数の列を代入した型の意味（値の解釈を引数に並べた
環境で読む）を満たす値は、検査の型の意味（局所の環境で読む）を満たす。 -/
theorem Surface.Check.callTel_result_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Surface.Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {vs : List Val} {T : Tel}
    {as : List Ty} {a : Ty} {hh : Surface.Check.Hints} {tys : List Ty} {nt nr' nt' nv' : Nat}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hread : ConsFieldsReadable cons)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hT : T.Support (· ∈ q.formation.atoms)) (has : Ty.SupportList (· ∈ q.formation.atoms) as)
    (hw : (Ty.dependentFn T).WF 0 nt 0) (hn : nt ≤ as.length) (hrw : T.RowsIn (· < 0))
    (hasw : ∀ a ∈ as, ((a.subst ts []).eraseRanges).WF nr' nt' nv') (hf : T.result.ReadPredsAt (fun _ _ => True))
    (hv : Surface.Check.valsTel q C Γ tys.length (bindParams Γ tys) (liftMany tys.length Φ) path
      vs (Tel.shiftV tys.length 0 (Surface.CheckFormation.instTel q.formation T as [])) (hh.ty 0) (hh.eff 0)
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
  have hit := Surface.CheckFormation.instTel_support (es := []) hT hts' (by simp)
  have hv' : Surface.CheckArguments.valsTel q.formation q.D q.B q.satDec C Γ os.length (bindParams Γ tys)
      (liftMany tys.length Φ) q.proofSteps path vs
      (Tel.shiftV os.length 0 (Surface.CheckFormation.instTel q.formation T as [])) (hh.ty 0) (hh.eff 0)
      (hh.args 0) = true := by
    rw [hl]; exact hv
  obtain ⟨a', e', hb, -⟩ := Surface.CheckArguments.valsTel_bindValues path vs _ _ _ _ hv'
  have hpc0 := Surface.bindValuesTel_paramCount vs _ hb
  rw [Tel.paramCount_shiftV, Surface.CheckFormation.paramCount_instTel] at hpc0
  have hpc : T.paramCount = (vs.map fun v => (v.toTerm?).bind (Term.interpret ι (ηΓ.bindArgs os))).length := by
    rw [List.length_map, hpc0]
  have h1 := (MathMeaning.instTel_result_subst_iff (q := q.formation) hread hpar hT has hw hn hrw hts hasw hf ηΓ _
    hpc w).mpr hm
  have h2 := (Surface.valsTel_shift_subst_math (cons := cons) (ι := ι) hts os hv' hit (hhs.ty 0) hvs ηΓ w).mpr h1
  simp only [Surface.Check.subtype, hr] at hsub
  have ha'' : (a.shiftV tys.length 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  have h3 := LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha'' (hhs.le 0) hsub hE hΦ' _ h2
  rw [← hl] at h3
  exact (MathMeaning.subst_shiftV_iff hts (ObservationEnvModel.bindArgs_shift ηΓ os) a w).mp h3

/-- 閉じた型引数を代入した型の意味は、型の値の変数の範囲で一致する二つの局所の環境で同じである。 -/
theorem MathMeaning.subst_env_agree {cons : ConName → Option ConDecl} {ι : SymbolModel}
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none) {W : List Ty} (hW : ∀ t ∈ W, t.WF 0 0 0)
    {nr nt n : Nat} {X : Ty} (hX : X.WF nr nt n) {η₁ η₂ : ObservationEnvModel} (hag : ∀ i, i < n → η₁ i = η₂ i)
    (o : Option Observation) :
    MathMeaning cons ι η₁ (X.subst W []) o ↔ MathMeaning cons ι η₂ (X.subst W []) o := by
  let ν : ObservationEnv := fun i => if i < n then some (.var i) else some (Observation.termOf (η₂ i))
  have hfix : X.rawSubstV ν = X := Ty.rawSubstV_fixed hX ν (fun i hi => by simp [ν, hi])
  have htot : ∀ i, (ν i).isSome = true := by
    intro i; simp only [ν]; split <;> rfl
  have himg : ObservationEnv.imageModel ι η₁ ν = η₂ := by
    funext i
    simp only [ObservationEnv.imageModel, ν]
    split
    · rename_i hi
      simp [Term.interpret, hag i hi]
    · simp [Observation.interpret_termOf (ι := ι) hpar]
  have h := MathMeaning.subst_rawSubstV_iff (cons := cons) (ι := ι) (η := η₁) hW htot X o
  rw [hfix, himg] at h
  exact h

/-- 引数の環境（`ofArgs`）は、外の環境の前に引数を並べた環境と、引数の範囲で一致する。 -/
theorem ObservationEnvModel.ofArgs_agree_bindArgs (η : ObservationEnvModel) (us : List (Option Observation)) :
    ∀ i, i < us.length → ObservationEnvModel.ofArgs us i = (η.bindArgs us) i := by
  intro i hi
  simp [ObservationEnvModel.ofArgs, ObservationEnvModel.bindArgs, hi]

end Benitoite.Release.Refinement
