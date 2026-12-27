import Benitoite.Release.Refinement.MathReadingTesters
import Benitoite.Release.Refinement.Surface.AccessorCoverage

/-! # 欄の参照の関数の呼出しとパイプの数学の読み

欄の参照の関数（`p.accessors f = some (c, k)`。`@reflect` の関数でない）の呼出しの写しは、引数の写しの値の項 `t` の
欄の参照の項 `.field ⟨d, c, k, s⟩ t`（欄の型が観測を持たなければ値を持たない）である。数学の読みでは、data の型の
観測は宣言のどの構成子の値でもよいので、欄の参照の項の解釈を欄の値として読むには、その data の型の構成子が `c` だけで
あることが要る。

- 単一の構成子の条件（`ReflectTermEnv.AccessorSingleCon`）: 写しの環境の欄の参照の表の各行について、その data の型の
  構成子は欄の構成子だけである。プログラムの写しの環境では、整形式の欄の参照の関数の条件（`AccessorOk.singleCon`）から
  満たす（`Program.reflectTermEnv_accessorSingleCon`）。局所の束縛は欄の参照の表を変えない。
- 欄の参照の読み: 構成子が一つなら、data の型の観測の欄の参照は、型引数を代入した欄の型の意味を満たす
  （`MathMeaning.projectField_singleCon`）。欄の参照の関数の結果の篩（欄の関係）は、結果の観測が引数の観測の欄の参照の
  値なら成り立つ（`accessorPred_interpret`）。 -/
namespace Benitoite.Release.Refinement.Surface

/-- 写しの環境の欄の参照の表の各行について、構成子の表 `cons` で、その data の型の構成子は欄の構成子だけである。 -/
def ReflectTermEnv.AccessorSingleCon (cons : ConName → Option ConDecl) (E : ReflectTermEnv) : Prop :=
  ∀ f r dn n a, E.accessorOf f = some (r, dn, n, a) →
    ∀ c' cd', cons c' = some cd' → cd'.data = dn → c' = r.constructor

/-- 局所の束縛を一つ足しても、単一の構成子の条件は変わらない。 -/
theorem ReflectTermEnv.AccessorSingleCon.push {cons : ConName → Option ConDecl} {E : ReflectTermEnv}
    (h : E.AccessorSingleCon cons) (t : Option Term) (a : Ty) : (E.push t a).AccessorSingleCon cons :=
  h

/-- 局所の束縛の列を足しても、単一の構成子の条件は変わらない。 -/
theorem ReflectTermEnv.AccessorSingleCon.pushAll {cons : ConName → Option ConDecl} :
    ∀ {E : ReflectTermEnv}, E.AccessorSingleCon cons → ∀ bs : List (Option Term × Ty),
      (E.pushAll bs).AccessorSingleCon cons
  | _, h, [] => h
  | _, h, (t, a) :: bs => ReflectTermEnv.AccessorSingleCon.pushAll (h.push t a) bs

/-- 整形式のプログラムの写しの宣言の環境は、プログラムの構成子の表で単一の構成子の条件を満たす。 -/
theorem Program.reflectTermDecls_accessorSingleCon {p : Program} (hwf : p.WellFormed)
    (locals : List (Option Term × Ty)) : (p.reflectTermDecls locals).AccessorSingleCon p.cons := by
  intro f r dn n a ha c' cd' hc' hd'
  simp only [Program.reflectTermDecls, Program.reflectAccessorOf] at ha
  cases hdef : p.defs f with
  | some _ => rw [hdef] at ha; cases ha
  | none =>
    rw [hdef] at ha
    cases hacc : p.accessors f with
    | none => rw [hacc] at ha; cases ha
    | some ck =>
      obtain ⟨c, k⟩ := ck
      rw [hacc] at ha
      obtain ⟨cd, hcd, ha⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨a', -, ha⟩ := Option.map_eq_some_iff.mp ha
      simp only [Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, -, -⟩ := ha
      exact (hwf.accessors f c k hacc hdef cd hcd).singleCon c' cd' hc' hd'

/-- 整形式のプログラムの定義の写しの環境は、プログラムの構成子の表で単一の構成子の条件を満たす。 -/
theorem Program.reflectTermEnv_accessorSingleCon {p : Program} (hwf : p.WellFormed) (d : Def) :
    (p.reflectTermEnv d).AccessorSingleCon p.cons :=
  Program.reflectTermDecls_accessorSingleCon hwf (ReflectTermEnv.paramLocals d.params)

/-- data の型の意味を満たす観測は、宣言の構成子の値で、欄は型引数を代入した欄の型の意味を満たす。 -/
theorem MathMeaning.data_cases {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {d : DataName} {us : List Ty} {o : Option Observation} (hm : MathMeaning cons ι η (.data d us) o) :
    ∃ c cd fs, o = some (.dataValue c fs) ∧ cons c = some cd ∧ cd.data = d ∧
      MathMeanings cons ι η (cd.args.map (Ty.subst (us.map Ty.norm) [])) fs := by
  cases hm with
  | mk hs _ =>
    simp only [Ty.norm, Ty.core, Ty.normTys_eq_map] at hs
    generalize he : Ty.data d (us.map Ty.norm) = t at hs
    cases hs with
    | unobserved h0 => subst he; simp [Ty.sort?] at h0
    | sorted h0 hd _ _ => subst he; simp only [Ty.sort?, Option.some.injEq] at h0; exact absurd h0.symm hd
    | list => cases he
    | @data _ _ c fs cd hc hd hn hw hfs =>
      cases he
      exact ⟨c, cd, fs, rfl, hc, hd, hfs⟩

/-- 意味の列の位置ごとの読み。 -/
theorem MathMeanings.getElem? {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel} :
    ∀ {as : List Ty} {os : List (Option Observation)}, MathMeanings cons ι η as os →
      ∀ {k : Nat} {a : Ty}, as[k]? = some a → ∃ o, os[k]? = some o ∧ MathMeaning cons ι η a o
  | _, _, .nil, k, a, ha => by simp at ha
  | _, _, .cons hm hs, 0, a, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact ⟨_, rfl, hm⟩
  | _, _, .cons _ hs, k + 1, a, ha => by
    simp only [List.getElem?_cons_succ] at ha ⊢
    exact MathMeanings.getElem? hs ha

/-- 欄の参照の読み: data の型の構成子が欄の構成子 `c` だけなら、data の型の観測の欄の参照は、型引数を代入した欄の型の
意味を満たす（欄の型が欄の参照の sort を持つとき）。 -/
theorem MathMeaning.projectField_singleCon {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {c : ConName} {cd : ConDecl} {fa : Ty} {us : List Ty} {o : Option Observation}
    {r : FieldRef} (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hrc : r.constructor = c) (hk : cd.args[r.position]? = some fa)
    (hs : (fa.subst (us.map Ty.norm) []).sort? = some r.result)
    (hm : MathMeaning cons ι η (.data cd.data us) o) :
    MathMeaning cons ι η (fa.subst (us.map Ty.norm) []) (projectPath [r] o) := by
  obtain ⟨c', cd', fs, rfl, hc', hd', hfs⟩ := MathMeaning.data_cases hm
  obtain rfl := hsc c' cd' hc' hd'
  rw [hcd] at hc'
  cases hc'
  have hk' : (cd.args.map (Ty.subst (us.map Ty.norm) []))[r.position]? = some (fa.subst (us.map Ty.norm) []) := by
    simp [hk]
  obtain ⟨ok, hok, hmk⟩ := MathMeanings.getElem? hfs hk'
  obtain ⟨ob, rfl, hob⟩ := hmk.observed hs
  simp only [projectPath, Observation.projectField, hrc, ↓reduceIte, hok, hob]
  exact hmk

/-- 欄の参照の関数の結果の篩（欄の関係）は、結果の観測が引数の観測の欄の参照の値なら成り立つ。 -/
theorem accessorPred_interpret {ι : SymbolModel} (c : ConName) (cd : ConDecl) (k : Nat) (cs : List ConName)
    (η : ObservationEnvModel) (o : Option Observation) :
    (accessorPred c cd k cs).interpret ι
      ((η.withSelf o).withSelf (projectPath [accessorRef c cd k] o)) = true := by
  let ν : ObservationEnv := fun
    | 0 => some (.field (accessorRef c cd k) (.var 0))
    | 1 => some (.var 0)
    | i + 2 => some (.var (i + 1))
  have henv : ν.imageModel ι (η.withSelf o) = (η.withSelf o).withSelf (projectPath [accessorRef c cd k] o) := by
    funext i
    rcases i with _ | _ | i
    · simp only [ObservationEnv.imageModel, ν, Option.bind_some, Term.interpret, ObservationEnvModel.withSelf]
      rw [interpretPath_eq_projectPath]
      rfl
    · rfl
    · rfl
  rw [← henv, ← Pred.interpret_bind (Pred.readVarsIn_all (fun i => by rcases i with _ | _ | i <;> rfl) _)]
  unfold accessorPred
  rw [fieldRelation_bind]
  have h0 : termBind ν (.var 0) = .field (accessorRef c cd k) (.var 0) := rfl
  have h1 : termBind ν (.field (accessorRef c cd k) (.var 1)) = .field (accessorRef c cd k) (.var 0) := rfl
  rw [h0, h1]
  cases hm : accessorMeasure cd k with
  | none => exact fieldRelation_refl_interpret _ _ _ _
  | some m => simp [fieldRelation, Pred.interpret, Pred.atomValue]

end Benitoite.Release.Refinement.Surface
