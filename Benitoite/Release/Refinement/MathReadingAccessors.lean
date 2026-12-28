import Benitoite.Release.Refinement.MathReadingTesters
import Benitoite.Release.Refinement.Surface.AccessorCoverage

/-! # 欄の参照の関数の呼出しとパイプの数学の読み

欄の参照の関数（`p.accessors f = some (c, k)`。`@reflect` の関数でない）の呼出しの写しは、引数の写しの値の項 `t` の
欄の参照の項 `.field ⟨d, c, k, s⟩ t`（欄の型が観測を持たなければ欄の射影の項 `fieldProj`）である。数学の読みでは、data の型の
観測は宣言のどの構成子の値でもよいので、欄の参照の項の解釈を欄の値として読むには、その data の型の構成子が `c` だけで
あることが要る。

- 単一の構成子の条件（`ReflectTermEnv.AccessorSingleCon`）: 写しの環境の欄の参照の表の各行について、その data の型の
  構成子は欄の構成子だけである。プログラムの写しの環境では、整形式の欄の参照の関数の条件（`AccessorOk.singleCon`）から
  満たす（`Program.reflectTermEnv_accessorSingleCon`）。局所の束縛は欄の参照の表を変えない。
- 欄の参照の読み: 構成子が一つなら、data の型の観測の欄の参照は、型引数を代入した欄の型の意味を満たす
  （`MathMeaning.projectField_singleCon`）。欄の参照の関数の結果の篩（欄の関係）は、結果の観測が引数の観測の欄の参照の
  値なら成り立つ（`accessorPred_interpret`）。
- 呼出しの結果の型: 検査の頭は範囲も行の引数も持たず（`CheckArguments.head_funName_accessor`）、仮引数の型は型引数で
  具体化した data の型（`accessor_paramTy`）、結果の型は宣言の結果の型に型引数を代入した型である
  （`funRetTyAt_accessor_nil`）。外の型引数の代入との合成（`MathMeaning.accessorRet_subst_comp`）と欄の参照の読みから、
  欄の参照は結果の型の意味を満たす（`MathMeaning.accessorCall`）。写しの欄の参照の sort は、具体化した欄の型の sort で
  ある（`accessor_field_sort`）。観測を持たない欄は、写しが欄の射影 `fieldProj` の項で、その値（`LogicBuiltin.evalFieldProj`）が
  結果の型の意味を満たす（`MathMeaning.accessorCall_unobserved`）。検査の成功の形は `Check.checkExprAt_callAccessor1_math`。 -/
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

/-! ## 欄の参照の関数の呼出しの結果の型 -/

/-- 仮引数の束縛の下に一つ上げた型の仮引数を `.var 0` に束縛すると、生の型は元に戻る。 -/
theorem Ty.rawBind_argumentsEnv_var0_shiftV (Y : Ty) :
    (Y.shiftV 1 1).rawBind (Tel.argumentsEnv (.var 0)) = Y := by
  rw [Ty.shiftV_eq_renameTy, renameTy, renEnv, ← Ty.rawSubstV_eq_rawBind]
  have ha : Tel.argumentsEnv (.var 0) = ⟨Ty.tvar, [], [], fun i => some (.var (i - 1))⟩ := by
    simp only [Tel.argumentsEnv, valEnv]
    congr 1
    funext i
    cases i <;> rfl
  rw [ha, ← Ty.rawSubstV_eq_rawBind, Ty.rawSubstV_comp]
  have he : (fun i => (some (Term.var (shiftIndex 1 1 i))).bind (termBind? fun i => some (Term.var (i - 1)))) =
      fun i => some (Term.var i) := by
    funext i
    cases i <;> simp [shiftIndex, termBind?]
  rw [he, Ty.rawSubstV_id]

set_option maxHeartbeats 2000000 in
/-- 欄の参照の関数の宣言の結果の型を、型引数で具体化し、仮引数を `.var 0` に束縛した型（範囲の引数が無い場合）。 -/
theorem funRetTyAt_accessor_nil {q : CheckFormation.Input} {c : ConName} {cd : ConDecl} {k : Nat}
    {cs : List ConName} {ts : List Ty} {es : List Eff} {r : Ty}
    (hR : (accessorRet c cd k cs).Support (· ∈ q.atoms)) (hts : ∀ t ∈ ts, t.Support (· ∈ q.atoms))
    (hes : ∀ e ∈ es, e.Support (· ∈ q.atoms))
    (h : funRetTyAt q (accessorDecl c cd k cs) [] ts es 1 (.var 0) = some r) :
    r = ((accessorRet c cd k cs).rawBind (typeEnvAt 0 ts es).up).norm := by
  unfold funRetTyAt at h
  simp [accessorDecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames,
      signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel,
      CheckFormation.bindValueTel, Tel.rawBind, Tel.normWith, Tel.shiftV] at h
  rw [Ty.rawBind_argumentsEnv_var0_shiftV] at h
  have hZ := Ty.rawBind_support _ _ _ _ hR (SupportTransport.up (typeEnvAt_support_of_imp 0 ts es hts hes
    (fun _ h => h)))
  rw [Ty.normWith_eq_norm _ _ hZ, Ty.normWith_eq_norm _ _ (Ty.norm_support _ hZ), Ty.norm_idem] at h
  exact h.symm

/-- 型引数の代入の合成（欄の参照の関数の結果の型）: 呼出しの型引数 `as`（仮引数の束縛の下に一つ上げた形）を代入し、
さらに型引数 `ts` を代入した型の意味は、`as` に `ts` を代入した列を代入した型の意味である。 -/
theorem MathMeaning.accessorRet_subst_comp {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    {as ts : List Ty} {o : Option Observation}
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hr : fa.RowsIn (· < 0)) (hn : cd.ntys ≤ as.length) :
    MathMeaning cons ι η ((((accessorRet c cd k cs).rawBind (typeEnvAt 0 as [])).norm).subst ts []) o ↔
      MathMeaning cons ι η ((accessorRet c cd k cs).subst (as.map (·.subst ts [])) []) o := by
  have hb : accessorBase cd k = fa := by
    simp only [accessorBase, hk, Option.getD_some]
    exact Ty.shiftV_of_wf_zero hw 1 0
  have hfa : MathMeaning cons ι η (((fa.rawBind (typeEnvAt 0 as [])).rawBind (typeEnvAt 0 ts [])).norm) o ↔
      MathMeaning cons ι η (fa.subst (as.map (·.subst ts [])) []) o := by
    have he : (fa.subst as []).subst ts [] = fa.subst (as.map (·.subst ts [])) [] :=
      Ty.subst_substAt hw as [] hn hr 0 ts []
    rw [← he, ← Ty.norm_rawBind]
    simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]
  rw [MathMeaning.subst_iff_rawBind, ← MathMeaning.norm_iff, Ty.norm_rawBind]
  unfold accessorRet
  split
  · rw [MathMeaning.subst_refined_iff, hb, ← hfa]
    simp only [Ty.rawBind, typeEnvAt, upValues_id, predBind_id]
    rw [MathMeaning.norm_iff, MathMeaning.refined_iff, MathMeaning.norm_iff]
  · rw [hb, ← hfa, MathMeaning.norm_iff]

/-- 欄の参照の関数の結果の型に data の型引数を代入した型の意味: 構成子が一つの data の型の観測 `o` の欄の参照
（sort `so`。観測する欄では宣言の sort）は、仮引数を `o` に束縛した環境で、その型の意味を満たす。 -/
theorem MathMeaning.accessorRet_subst {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    {us : List Ty} {o : Option Observation} {so : «Sort»}
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0)
    (hs : (fa.subst (us.map Ty.norm) []).sort? = some so)
    (hso : accessorObserved cd k cs = true → so = accessorSort cd k)
    (hm : MathMeaning cons ι (η.withSelf o) (.data cd.data us) o) :
    MathMeaning cons ι (η.withSelf o) ((accessorRet c cd k cs).subst (us.map Ty.norm) [])
      (projectPath [⟨cd.data, c, k, so⟩] o) := by
  have hb : accessorBase cd k = fa := by
    simp only [accessorBase, hk, Option.getD_some]
    exact Ty.shiftV_of_wf_zero hw 1 0
  have hbase : MathMeaning cons ι (η.withSelf o) (fa.subst (us.map Ty.norm) [])
      (projectPath [⟨cd.data, c, k, so⟩] o) :=
    MathMeaning.projectField_singleCon (r := ⟨cd.data, c, k, so⟩) hsc hcd rfl hk hs hm
  unfold accessorRet
  split
  · next hob =>
    rw [MathMeaning.subst_refined_iff, hb]
    refine ⟨hbase, ?_⟩
    have hr : (⟨cd.data, c, k, so⟩ : FieldRef) = accessorRef c cd k := by
      rw [hso hob]; rfl
    rw [hr]
    exact (Pred.interpret_conjuncts _ _).mp (accessorPred_interpret c cd k cs η o)
  · rw [hb]
    exact hbase

/-- 観測を持たない欄の射影の読み: data の型の構成子が欄の構成子 `c` だけなら、data の型の観測の位置 `k` の欄の観測
（`LogicBuiltin.evalFieldProj`。欄の観測を濾さない）は、型引数を代入した欄の型の意味を満たす。欄の型の sort を問わない。 -/
theorem MathMeaning.evalFieldProj_singleCon {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {c : ConName} {cd : ConDecl} {k : Nat} {fa : Ty} {us : List Ty} {o : Option Observation}
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hm : MathMeaning cons ι η (.data cd.data us) o) :
    MathMeaning cons ι η (fa.subst (us.map Ty.norm) []) (LogicBuiltin.evalFieldProj c k [o]) := by
  obtain ⟨c', cd', fs, rfl, hc', hd', hfs⟩ := MathMeaning.data_cases hm
  obtain rfl := hsc c' cd' hc' hd'
  rw [hcd] at hc'
  cases hc'
  have hk' : (cd.args.map (Ty.subst (us.map Ty.norm) []))[k]? = some (fa.subst (us.map Ty.norm) []) := by
    simp [hk]
  obtain ⟨ok, hok, hmk⟩ := MathMeanings.getElem? hfs hk'
  simpa [LogicBuiltin.evalFieldProj, hok] using hmk

/-- 欄の型の位置を呼出しの型引数で具体化して観測を持たない（`unobserved`）なら、その欄は観測する欄でない。 -/
theorem accessorObserved_of_unobserved {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty} {as : List Ty}
    (hk : cd.args[k]? = some fa) (hu : fa.reflectSlot.instTypes as = .unobserved) :
    accessorObserved cd k cs = false := by
  unfold accessorObserved
  simp only [accessorBase, hk, Option.getD_some, Ty.sort?_shiftV]
  cases hs : fa.sort? with
  | none => rfl
  | some s =>
    rw [(Ty.reflectSlot_fixed_iff fa).mpr hs] at hu
    simp [SortSlot.instTypes, SortSlot.mapTVar] at hu

/-- 観測しない欄の参照の関数の結果の型に data の型引数を代入した型の意味: 構成子が一つの data の型の観測 `o` の
観測を持たない欄の射影の値は、その型の意味を満たす（結果の型は欄の型そのもので、篩を持たない）。 -/
theorem MathMeaning.accessorRet_subst_unobserved {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    {us : List Ty} {o : Option Observation}
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hob : accessorObserved cd k cs = false)
    (hm : MathMeaning cons ι η (.data cd.data us) o) :
    MathMeaning cons ι η ((accessorRet c cd k cs).subst (us.map Ty.norm) []) (LogicBuiltin.evalFieldProj c k [o]) := by
  have hb : accessorBase cd k = fa := by
    simp only [accessorBase, hk, Option.getD_some]
    exact Ty.shiftV_of_wf_zero hw 1 0
  unfold accessorRet
  simp only [hob, Bool.false_eq_true, ↓reduceIte, hb]
  exact MathMeaning.evalFieldProj_singleCon hsc hcd hk hm

/-- 観測する欄の基の型の sort は、宣言の欄の sort である。 -/
theorem accessorObserved_sort {cd : ConDecl} {k : Nat} {cs : List ConName} (h : accessorObserved cd k cs = true) :
    (accessorBase cd k).sort? = some (accessorSort cd k) := by
  unfold accessorObserved at h
  unfold accessorSort
  cases hs : (accessorBase cd k).sort? with
  | none => simp [hs] at h
  | some s => rfl

/-- 欄の参照の関数の呼出しの結果の意味: 引数の観測 `o` が、呼出しの型引数 `as`（仮引数の束縛の下に一つ上げる）で
具体化した data の型の意味を満たせば、その欄の参照は、結果の型に型引数を代入した型の意味を満たす。 -/
theorem MathMeaning.accessorCall {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    {as ts : List Ty} {o : Option Observation} {so : «Sort»}
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hr : fa.RowsIn (· < 0)) (hlen : as.length = cd.ntys)
    (hs : (fa.subst ((as.map (Ty.shiftV 1 0)).map (·.subst ts [])) []).sort? = some so)
    (hso : accessorObserved cd k cs = true → so = accessorSort cd k)
    (hm : MathMeaning cons ι (η.withSelf o) ((Ty.data cd.data (as.map fun t => t.norm.shiftV 1 0)).subst ts []) o) :
    MathMeaning cons ι (η.withSelf o)
      ((((accessorRet c cd k cs).rawBind (typeEnvAt 0 (as.map (Ty.shiftV 1 0)) [])).norm).subst ts [])
      (projectPath [⟨cd.data, c, k, so⟩] o) := by
  rw [MathMeaning.accessorRet_subst_comp hk hw hr (by simp [hlen])]
  have hn : ((as.map (Ty.shiftV 1 0)).map (·.subst ts [])).map Ty.norm =
      (as.map (Ty.shiftV 1 0)).map (·.subst ts []) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.norm_idem]
  have hm' : MathMeaning cons ι (η.withSelf o) (.data cd.data ((as.map (Ty.shiftV 1 0)).map (·.subst ts []))) o := by
    rw [Ty.subst_data_map] at hm
    have he : (as.map fun t => t.norm.shiftV 1 0).map (·.subst ts []) =
        (as.map (Ty.shiftV 1 0)).map (·.subst ts []) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, ← Ty.norm_shiftV, Ty.subst_norm_source]
    rwa [he] at hm
  have h := MathMeaning.accessorRet_subst (cs := cs) hsc hcd hk hw (by rwa [hn]) hso hm'
  rwa [hn] at h

/-- 観測しない欄の参照の関数の呼出しの結果の意味: 引数の観測 `o` が、呼出しの型引数 `as` で具体化した data の型の
意味を満たせば、観測を持たない欄の射影の値は、結果の型に型引数を代入した型の意味を満たす（`MathMeaning.accessorCall`
の観測を持たない欄の版）。 -/
theorem MathMeaning.accessorCall_unobserved {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    {as ts : List Ty} {o : Option Observation}
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hr : fa.RowsIn (· < 0)) (hlen : as.length = cd.ntys)
    (hob : accessorObserved cd k cs = false)
    (hm : MathMeaning cons ι (η.withSelf o) ((Ty.data cd.data (as.map fun t => t.norm.shiftV 1 0)).subst ts []) o) :
    MathMeaning cons ι (η.withSelf o)
      ((((accessorRet c cd k cs).rawBind (typeEnvAt 0 (as.map (Ty.shiftV 1 0)) [])).norm).subst ts [])
      (LogicBuiltin.evalFieldProj c k [o]) := by
  rw [MathMeaning.accessorRet_subst_comp hk hw hr (by simp [hlen])]
  have hn : ((as.map (Ty.shiftV 1 0)).map (·.subst ts [])).map Ty.norm =
      (as.map (Ty.shiftV 1 0)).map (·.subst ts []) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.norm_idem]
  have hm' : MathMeaning cons ι (η.withSelf o) (.data cd.data ((as.map (Ty.shiftV 1 0)).map (·.subst ts []))) o := by
    rw [Ty.subst_data_map] at hm
    have he : (as.map fun t => t.norm.shiftV 1 0).map (·.subst ts []) =
        (as.map (Ty.shiftV 1 0)).map (·.subst ts []) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, ← Ty.norm_shiftV, Ty.subst_norm_source]
    rwa [he] at hm
  have h := MathMeaning.accessorRet_subst_unobserved (cs := cs) hsc hcd hk hw hob hm'
  rwa [hn] at h

/-- 写しの欄の参照の sort: 宣言の欄の型の位置を呼出しの型引数で具体化して固定の sort `so` なら、欄の型に（一つ上げて
外の型引数を代入した）型引数を代入した型は sort `so` を持つ。 -/
theorem accessor_field_sort {fa : Ty} {as ts : List Ty} {so : «Sort»} (hna : fa.NoTopApp)
    (hfix : fa.reflectSlot.instTypes as = .fixed so) :
    (fa.subst ((as.map (Ty.shiftV 1 0)).map (·.subst ts [])) []).sort? = some so := by
  rw [← Ty.reflectSlot_fixed_iff]
  change ((fa.rawBind (typeEnvAt 0 ((as.map (Ty.shiftV 1 0)).map (·.subst ts [])) [])).norm).reflectSlot = _
  rw [Ty.reflectSlot_norm]
  rw [Ty.reflectSlot_rawBind _ fa hna]
  unfold SortSlot.instTypes at hfix
  cases hsl : fa.reflectSlot with
  | tvar i =>
    rw [hsl] at hfix
    simp only [SortSlot.mapTVar] at hfix ⊢
    cases ht : as[i]? with
    | none => simp [ht] at hfix
    | some t =>
      simp only [ht] at hfix
      have hi : i < as.length := (List.getElem?_eq_some_iff.mp ht).1
      have hs : t.sort? = some so := Ty.sort_of_reflectSlot t hfix
      have hu : ((t.shiftV 1 0).subst ts []).reflectSlot = .fixed so := by
        rw [Ty.reflectSlot_fixed_iff]
        exact Ty.sort?_subst_of (by rw [Ty.sort?_shiftV]; exact hs) ts
      simpa only [typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_map, hi, shiftTypes_zero,
        List.getElem?_map, ht, Option.map_some, Option.getD_some] using hu
  | fixed s =>
    rw [hsl] at hfix
    simpa [SortSlot.mapTVar] using hfix
  | unobserved =>
    rw [hsl] at hfix
    simp [SortSlot.mapTVar] at hfix

/-- 欄の参照の関数の名前の頭: 辞書も範囲も行の引数も無く、依存列は宣言の依存列を型引数で具体化したものである。 -/
theorem CheckArguments.head_funName_accessor {q : CheckFormation.Input} {D : Declarations} {B : Builtins}
    {sat : SatDec} {admits : AdmitsDec} {admitsR : RangeAdmitsDec} {caller : List Bool} {C : TypeCtx} {Γ : Ctx}
    {path : List Nat} {f : FunName} {ts : List Ty} {es : List Eff} {xs : List RangeIx} {g : HeadGuide} {t : Tel}
    {ds : List DictEv} {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName}
    (hf : D.funs f = some (accessorDecl c cd k cs))
    (h : CheckArguments.head q D B sat admits admitsR caller C Γ path (.funName f ts es xs) g = some (t, ds)) :
    ds = [] ∧ es = [] ∧
      t = CheckFormation.instTel q (CheckArguments.functionRangeTel q [] (accessorDecl c cd k cs).tel) ts [] := by
  cases g <;> simp only [CheckArguments.head, reduceCtorEq] at h
  cases hrs : closedRanges xs with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs, hf, Option.bind_eq_bind, Option.bind_some] at h
    have h2 : (if (_ : Bool) = true then some ((_ : Tel), ([] : List DictEv)) else none) = some (t, ds) := h
    split at h2
    · next hok =>
      cases h2
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hfit, -, -, -, hinst, -⟩ := hok
      have hrs0 : rs = [] := by
        cases rs with
        | nil => rfl
        | cons r rs =>
          simp [CheckArguments.rangesFit, CheckArguments.rangeKinds, accessorDecl] at hfit
      have hes0 : es = [] := by
        simp only [CheckAdmissible.instantiationCheck, Bool.and_eq_true, decide_eq_true_eq] at hinst
        exact List.eq_nil_of_length_eq_zero (by simpa [accessorDecl] using hinst.1.1.1.1.2)
      subst hrs0 hes0
      exact ⟨rfl, rfl, rfl⟩
    · cases h2

set_option maxHeartbeats 2000000 in
/-- 欄の参照の関数の具体化した依存列（仮引数の束縛の下に一つ上げる）の仮引数の型は、型引数で具体化した data の型である。 -/
theorem accessor_paramTy {q : CheckFormation.Input} {c : ConName} {cd : ConDecl} {k : Nat}
    {cs : List ConName} {ts : List Ty} {n : String} {a0 : Ty} {rest : Tel}
    (hts : ∀ t ∈ ts, t.Support (· ∈ q.atoms)) (hlen : ts.length = cd.ntys)
    (h : Tel.shiftV 1 0 (CheckFormation.instTel q (CheckArguments.functionRangeTel q [] (accessorDecl c cd k cs).tel)
      ts []) = .param n a0 rest) :
    a0 = .data cd.data (ts.map fun t => t.norm.shiftV 1 0) := by
  simp [accessorDecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames,
      signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel, Tel.rawBind, Tel.normWith, Tel.shiftV,
      Ty.rawBind, Ty.normWith, Ty.shiftV] at h
  rw [← h.2.1]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have hi : i < ts.length := by simpa [hlen] using h1
  have hm : ts[i] ∈ ts := List.getElem_mem hi
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Ty.rawBind, SubstEnv.typesOnly, hi,
    ↓reduceIte, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [Ty.normWith_eq_norm _ _ (hts _ hm)]

/-- 依存列に引数を束縛する規則での、欄の参照の関数の呼出しの数学の読みの検査の成功（直接の呼出しとパイプの規則に
共通）: 引数の観測 `o` が引数の型 `lt` の意味を満たし、宣言の欄の型の位置を呼出しの型引数で具体化して固定の sort `so`
なら、`o` の欄の参照（sort `so`）は検査の型の意味を満たす。具体化して観測を持たない（`unobserved`）なら、`o` の観測を
持たない欄の射影の値（`LogicBuiltin.evalFieldProj`）が検査の型の意味を満たす。 -/
theorem Check.accessorVals_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {path : List Nat} {ts' : List Ty}
    {a lt rt : Ty} {hh : Check.Hints} {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hrt : rt.Support (· ∈ q.formation.atoms))
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hrw : fa.RowsIn (· < 0)) (hna : fa.NoTopApp)
    (hR : (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms)) (hlen : ts'.length = cd.ntys)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hls : lt.Support (· ∈ q.formation.atoms))
    (hv : Check.valsTel q C Γ 1 (bindParams Γ [lt]) (liftMany 1 Φ) path [.var 0]
      (Tel.shiftV 1 0 (CheckFormation.instTel q.formation
        (CheckArguments.functionRangeTel q.formation [] (accessorDecl c cd k cs).tel) ts' [])) rt (hh.eff 0) hh 0 =
        true)
    (hsub : Check.subtype q (bindParams Γ [lt]) (liftMany 1 Φ) hh 0 rt (a.shiftV 1 0) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
      (∀ so, fa.reflectSlot.instTypes ts' = .fixed so →
        MathMeaning cons ι ηΓ (a.subst ts []) (projectPath [⟨cd.data, c, k, so⟩] o)) ∧
      (fa.reflectSlot.instTypes ts' = .unobserved →
        MathMeaning cons ι ηΓ (a.subst ts []) (LogicBuiltin.evalFieldProj c k [o])) := by
  unfold Check.valsTel at hv
  obtain ⟨n, a0, rest, bb, g, c1, a', e', path'', hT, hgs, harg, hcs, hbind, heq⟩ := CheckArguments.valsTel_one_args hv
  have hat : funRetTyAt q.formation (accessorDecl c cd k cs) [] ts' [] 1 (.var 0) = some a' := by
    simp only [funRetTyAt, hT, hbind]
  have ha' := funRetTyAt_accessor_nil hR hts' (by simp) hat
  rw [typeEnvAt_up, List.map_nil] at ha'
  have ha0 := accessor_paramTy hts' hlen hT
  have hΦ1 : ∀ o, ∀ x ∈ liftMany 1 Φ, x.interpret ι (ηΓ.withSelf o) = true := by
    intro o x hx'
    have hx2 : x ∈ Φ.map Pred.lift := hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx2
    rw [Pred.interpret_lift_withSelf]
    exact hΦ y hy
  intro o hm
  have hη' : ObservationEnvModel.MathCtxSubst cons ι ts (ηΓ.withSelf o) (bindParams Γ [lt]) := hη.extend hm
  have ha0s : a0.Support (· ∈ q.formation.atoms) := by
    rw [ha0]
    simp only [Ty.Support]
    refine Ty.SupportList.iff.mpr ?_
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact (Ty.support_shiftV_iff _ _ _ _).mpr (Ty.norm_support _ (hts' t0 ht0))
  -- 引数の観測は、具体化した data の型の意味を満たす
  have hm2 : MathMeaning cons ι (ηΓ.withSelf o) (a0.subst ts []) o := by
    have hctx' : CheckFormation.CtxSupport q.formation.atoms (bindParams Γ [lt]) := hctx.extend hls
    have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
      unfold Check.Hints.args
      cases h0 : hh.arguments[0]? with
      | none => simp [CheckArguments.ElemGuidesSupport]
      | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
    rw [hgs] at hga
    simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
    obtain ⟨⟨hbb, hg, hc1⟩, -⟩ := hga
    simp only [hr] at hcs
    have hm1 := CheckArguments.arg_var_math (cons := cons) (ts := ts) hr (by decide : 0 < 1) hctx' hη' (hΦ1 o) g _ bb
      hbb hg harg
    exact LeCertificate.checkAs_math_transfer_subst hD hbb ha0s hc1 hcs hη' (hΦ1 o) _ hm1
  rw [ha0] at hm2
  have hsa : a'.Support (· ∈ q.formation.atoms) := by
    rw [ha']
    refine Ty.norm_support _ (Ty.rawBind_support _ _ _ _ hR ?_)
    rw [← List.map_nil (f := Eff.shiftV 1 0), ← typeEnvAt_up]
    exact SupportTransport.up (typeEnvAt_support_of_imp 0 ts' [] hts' (by simp) (fun _ h => h))
  have hty' : a' = rt := (CheckCompare.rawTyEq_spec hsa hrt).mp heq
  simp only [Check.subtype, hr] at hsub
  have ha'' : (a.shiftV 1 0).Support (· ∈ q.formation.atoms) := (Ty.support_shiftV_iff _ _ _ _).mpr ha
  -- 結果の型 `a'` の意味から、包摂で検査の型 `a` の意味へ移す（値の観測に依らない）
  have hfin : ∀ v, MathMeaning cons ι (ηΓ.withSelf o) (a'.subst ts []) v → MathMeaning cons ι ηΓ (a.subst ts []) v := by
    intro v hval
    rw [hty'] at hval
    have hm' := LeCertificate.checkAs_math_transfer_subst hD hrt ha'' (hhs.le 0) hsub hη' (hΦ1 o) _ hval
    exact MathMeaning.unshift_withSelf_subst hη.1 hm'
  refine ⟨fun so hfix => ?_, fun hu => ?_⟩
  · have hso : accessorObserved cd k cs = true → so = accessorSort cd k := by
      intro hob
      have hs := accessorObserved_sort hob
      simp only [accessorBase, hk, Option.getD_some, Ty.sort?_shiftV] at hs
      rw [(Ty.reflectSlot_fixed_iff fa).mpr hs] at hfix
      simpa [SortSlot.instTypes, SortSlot.mapTVar] using hfix.symm
    have hval := MathMeaning.accessorCall (cs := cs) hsc hcd hk hw hrw hlen (accessor_field_sort hna hfix) hso hm2
    rw [← ha'] at hval
    exact hfin _ hval
  · have hval := MathMeaning.accessorCall_unobserved (cs := cs) hsc hcd hk hw hrw hlen
      (accessorObserved_of_unobserved hk hu) hm2
    rw [← ha'] at hval
    exact hfin _ hval

/-- 一つの評価する引数の欄の参照の関数の呼出し（`E_CallDirect`）の数学の読みの検査の成功: 引数は案内の型 `lt` で
検査され、引数の観測 `o` が `lt` の意味を満たせば、`Check.accessorVals_math` の二つの場合が成り立つ。 -/
theorem Check.checkExprAt_callAccessor1_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms) (hev : e.argValueOf? = none)
    (hfd : q.D.funs f = some (accessorDecl c cd k cs))
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hrw : fa.RowsIn (· < 0)) (hna : fa.NoTopApp)
    (hR : (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms)) (hlen : ts'.length = cd.ntys)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) a ε
      (.node .E_CallDirect hh gs) = true)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    ∃ ga lt, gs = [ga] ∧ hh.tys 0 = [lt] ∧
      Check.checkTypesAt q rows Δ C Γ Φ R (Check.child path 0) (.cons e .nil) [lt] ε ga = true ∧
      (lt.Support (· ∈ q.formation.atoms) → ∀ o, MathMeaning cons ι ηΓ (lt.subst ts []) o →
        (∀ so, fa.reflectSlot.instTypes ts' = .fixed so →
          MathMeaning cons ι ηΓ (a.subst ts []) (projectPath [⟨cd.data, c, k, so⟩] o)) ∧
        (fa.reflectSlot.instTypes ts' = .unobserved →
          MathMeaning cons ι ηΓ (a.subst ts []) (LogicBuiltin.evalFieldProj c k [o]))) := by
  obtain ⟨ga, t, ds, rfl, hhd, -, hty, hv, hsub⟩ := Check.checkExprAt_callDirect_vals hc
  unfold Check.head at hhd
  obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
  have hevl : (Exprs.cons e .nil).evaluated = .cons e .nil := by simp [hev]
  rw [hevl] at hty
  obtain ⟨lt, as', hh1, ge1, gs1, has, hg1, hce1, hrest⟩ := Check.checkTypesAt_cons hty
  obtain rfl := Check.checkTypesAt_nil_tys hrest
  rw [has] at hty hv hsub
  have hvals : (([] : List DictEv).map fun d => d.toVal.rename (· + [lt].length)) ++
      recordFields [0].length [0] (argValues [lt].length (Exprs.cons e .nil).argPlan) (.const .unit) = [.var 0] := by
    simp [Exprs.argPlan, hev, argValues, argEvals, recordFields, fieldAt]
  rw [hvals] at hv
  simp only [List.length_singleton] at hv hsub
  exact ⟨ga, lt, rfl, has, hty, fun hls => Check.accessorVals_math hr hD ha hhs (hhs.ty 0) hsc hcd hk hw hrw hna hR
    hts' hlen hctx hls hv hsub hη hΦ⟩

/-- 観測を持たない欄の射影の項の解釈は、受け手の観測の `LogicBuiltin.evalFieldProj` の値である。受け手の観測が data の
値でなければ（値が無いときを含む）、引数を data へそろえた既定値の構成子の名前は空なので、両辺とも値を持たない。 -/
theorem fieldProjTerm_interpret_eval {ι : SymbolModel} {η : ObservationEnvModel} {d : DataName} {c : ConName}
    {k : Nat} {s : Term} :
    (fieldProjTerm d c k s).interpret ι η = LogicBuiltin.evalFieldProj c k [s.interpret ι η] := by
  simp only [fieldProjTerm, fieldProjSig, Term.interpret, symArgs, SortSlot.resolve, Observation.alignTo,
    List.head?_cons, Option.bind_some, SortSlot.viewSort, SymbolModel.applyRef]
  cases h : s.interpret ι η with
  | none => simp [LogicBuiltin.evalFieldProj, Observation.default]
  | some o =>
    by_cases ho : o.sort = .data
    · cases o <;> simp [Observation.sort] at ho
      simp [Observation.sort]
    · cases o <;> simp_all [Observation.sort, LogicBuiltin.evalFieldProj, Observation.default]

/-- 欄の参照の関数の呼出しの写しの値の意味（写しの側の段）: 検査の側の二つの場合（固定の sort の欄の参照の値と、観測を
持たない欄の射影の値。`Check.checkExprAt_callAccessor1_math` の結論の形）が述語 `M` を満たせば、写しの欄の値
（`reflectFieldValue?`。具体化した欄の型 `res`）の解釈も `M` を満たす。型変数のままの欄は写さない。 -/
theorem reflectFieldValue?_accessor_meaning {ι : SymbolModel} {η : ObservationEnvModel} {M : Option Observation → Prop}
    {d : DataName} {c : ConName} {k : Nat} {fa : Ty} {ts' : List Ty} {res : ErasedTy} {b : Term} {v : Option Term}
    (hres : fa.erase.inst (ts'.map Ty.erase) = some res)
    (hfix : ∀ so, fa.reflectSlot.instTypes ts' = .fixed so → M (projectPath [⟨d, c, k, so⟩] (b.interpret ι η)))
    (hun : fa.reflectSlot.instTypes ts' = .unobserved → M (LogicBuiltin.evalFieldProj c k [b.interpret ι η]))
    (h : reflectFieldValue? d c k res b = some v) : M (v.bind (Term.interpret ι η)) := by
  have hs := Benitoite.Release.Refinement.Surface.ErasedTy.reflectSlot_of_inst hres
  unfold reflectFieldValue? at h
  revert h
  cases hsl : res.reflectSlot with
  | fixed so =>
    intro h; cases h
    simp only [Option.bind_some, Term.interpret, interpretPath_eq_projectPath]
    exact hfix so (by rw [← hs, hsl])
  | unobserved =>
    intro h; cases h
    simp only [Option.bind_some]
    rw [fieldProjTerm_interpret_eval]
    exact hun (by rw [← hs, hsl])
  | tvar _ => intro h; cases h

/-- 欄の参照の関数の呼出しの写しの分解: 写しが値を持てば、引数の位置は `[0]` で、値の列は観測を持つ受け手の一つで、
型引数の数は data の型パラメータの数で、値は具体化した欄の型 `res` の欄の値（`reflectFieldValue?`）である。 -/
theorem ReflectTermEnv.accessor?_some {E : ReflectTermEnv} {f : FunName} {ts : List Ty} {positions : List Nat}
    {xs : List ReflectValue} {v : ReflectValue} {r : FieldRef} {dn : DataName} {n : Nat} {fty : Ty}
    (ha : E.accessorOf f = some (r, dn, n, fty)) (h : E.accessor? f ts positions xs = some v) :
    ∃ b bty res v', positions = [0] ∧ xs = [(some b, bty)] ∧ ts.length = n ∧
      fty.erase.inst (ts.map Ty.erase) = some res ∧
      reflectFieldValue? r.owner r.constructor r.position res b = some v' ∧ v = (v', res) := by
  unfold ReflectTermEnv.accessor? at h
  rw [ha] at h
  rcases positions with _ | ⟨_ | p, _ | ⟨p', ps⟩⟩ <;> try (simp at h; done)
  rcases xs with _ | ⟨⟨_ | b, bty⟩, _ | ⟨y, ys⟩⟩ <;> try (simp at h; done)
  simp only at h
  split at h
  · rename_i hc
    split at h
    · obtain ⟨res, hres, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨b, bty, res, v', rfl, rfl, hc.1, hres, hv', rfl⟩
    · cases h
  · cases h

set_option maxHeartbeats 4000000 in
/-- 一つの評価する引数の欄の参照の関数の呼出し（`f(x)` の形。`E_CallDirect`）: 引数の式の言明から、呼出しの式の言明を
得る。写しの値は引数の写しの値の項の欄の値（`reflectFieldValue?`。固定の sort は欄の参照、観測を持たない欄は欄の射影）
で、その解釈は検査の側の二つの場合（`Check.checkExprAt_callAccessor1_math`）から検査の型の意味を満たす
（`reflectFieldValue?_accessor_meaning`）。宣言の対応と単一の構成子の条件は `ReflectInputsAgree.accessors`・
`ReflectTermEnv.AccessorSingleCon` から、型引数の数は写しの成功から得る。欄の型の整形式と結果の型の支持（`hdecl`）、
型引数の支持（`hts'`）は前提に置く。真偽値の型の欄は固定の sort なので、写しは欄の参照で、値は常に真偽値である。 -/
theorem Expr.MathMeaningAtIn.callAccessor1 {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hagree : ReflectInputsAgree q B E Renv) (hsingle : E.AccessorSingleCon cons)
    (hacc : E.accessorOf f = some (r, dn, n, fa))
    (hdecl : ∀ c cd k cs, q.D.funs f = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ) (hev : e.argValueOf? = none)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B e q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨hsig, htest, c, cd, k, cs, hcd, hfd, hk, rfl, rfl, rfl⟩ := hagree.accessors f r dn n fa hacc
  have hcd' : cons c = some cd := by rw [hcons]; exact hcd
  have hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c := fun c' cd' h1 h2 =>
    hsingle f _ _ _ _ hacc c' cd' h1 h2
  have hna : fa.NoTopApp := hagree.noTopApp.2 f _ _ _ _ hacc
  obtain ⟨hw, hrw, hR⟩ := hdecl c cd k cs hfd hcd hk
  have hwid : E.widening f = false := by
    cases hwf : E.widening f with
    | false => rfl
    | true =>
      have h0 := (hagree.widenings f hwf).2.1
      rw [hacc] at h0
      cases h0
  have hfun : ∀ xs v, E.funCall? f ts' [0] xs = some v → E.accessor? f ts' [0] xs = some v := by
    intro xs v hv
    unfold ReflectTermEnv.funCall? at hv
    have hcall : E.call? f ts' [0] xs = none := by
      unfold ReflectTermEnv.call?
      rw [hsig]; rfl
    rw [hcall] at hv
    dsimp only at hv
    split at hv
    · rename_i x hx
      cases hv
      exact hx
    · rw [hwid] at hv
      cases hv
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    simp [reflectArgPlans, Exprs.reflectList]
  rw [hpl] at hos
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv, rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r', hh, hr', hn, hl⟩
    · rw [hp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        have hc0 := hc
        obtain ⟨ga, t, ds, rfl, -, -, hty, -, -⟩ := Check.checkExprAt_callDirect_vals hc
        have hga : ga.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hg
          exact hg.2.1
        have hevl : (Exprs.cons e .nil).evaluated = .cons e .nil := by simp [hev]
        rw [hevl] at hty
        obtain ⟨lt, as', hh1, ge1, gs1, has, rfl, hce, hrest⟩ := Check.checkTypesAt_cons hty
        obtain rfl := Check.checkTypesAt_nil_tys hrest
        have hlts : lt.Support (· ∈ q.formation.atoms) := by
          have h1 := hhs.tys 0
          rw [has] at h1
          exact (Ty.SupportList.iff.mp h1) lt (by simp)
        have hge1 : ge1.Support q.formation.atoms := by
          simp only [Check.Guide.Support, Check.GuidesSupport] at hga
          exact hga.2.1
        have hch : (Check.Guide.node .Types_cons hh1 [ge1, gs1]).reflectChildren [.Types_cons, .Each_cons] 2 =
            some [ge1, gs1] := by rfl
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, reflectChild,
          List.getElem?_cons_zero, Option.getD_some, hch, Option.bind_some, ReflectArgPlan.headOf,
          List.getElem?_cons_succ] at hos
        obtain ⟨oe, hoe, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        have hme := ih (Check.child (Check.child path' 0) 0) ge1 lt ε oe hlts hge1 hce hoe
          (hObs.of_sub (reflectCallOut?_obligations_sub hout oe (by simp)))
          (by reflect_cov_child [hev])
        simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
        obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ (lt.subst ts [])]) (.cons hme .nil)
          (fun xs v hxs hv => ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hxs hv) ?_ hcs
        intro xs' v hx hv
        obtain ⟨b, bty, res, v', -, rfl, hlen, hres, hv', rfl⟩ := ReflectTermEnv.accessor?_some hacc (hfun _ _ hv)
        obtain ⟨ga', lt', -, htys', -, hfin⟩ := Check.checkExprAt_callAccessor1_math (cs := cs) (ts := ts) hr hD ha
          hhs hev hfd hsc hcd' hk hw hrw hna hR hts' hlen hctx hc0 hη hΦ
        rw [has] at htys'
        simp only [List.cons.injEq, and_true] at htys'
        subst htys'
        simp only [accessorRef] at hv'
        cases hx with
        | cons hx1 _ =>
        have hb := hfin hlts (b.interpret ι η) (by simpa using hx1)
        refine ⟨reflectFieldValue?_accessor_meaning hres hb.1 hb.2 hv', ?_⟩
        intro hbool t ht
        have hres' : res = .sort .boolean := by simpa using hbool
        subst hres'
        unfold reflectFieldValue? at hv'
        simp only [ErasedTy.reflectSlot] at hv'
        cases hv'
        cases ht
        obtain ⟨x, hx, hxs⟩ := projectPath_sort (rs := [⟨cd.data, c, k, .boolean⟩]) (by simp) (b.interpret ι η)
        simp only [fieldPathLastResult] at hxs
        cases x <;> simp [Observation.sort] at hxs
        exact ⟨_, by simp only [Term.interpret, interpretPath_eq_projectPath]; exact hx⟩
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · unfold Exprs.reflectCasesList? at hos
    simp [hev, reflectChild, Check.Guide.reflectChildren, Check.Guide.reflectPeel] at hos
  · cases hf
  · cases hf


/-! ## 値で読んだ欄の参照の関数の結果の型

値だけの直接の呼出しの規則（`E_CallDirectValues`）では、依存列の仮引数に値を束縛せずに当てる（`funRetTyAt … 0 w`）。
結果の型は、宣言の結果の型を型引数で具体化し（仮引数の束縛の下に一つ上げる）、仮引数を値の項に置き換えた型である。 -/

/-- 一つ上げた型の仮引数（番号 0）を値で置き換えると、元の型に戻る。 -/
theorem Ty.rawBind_argumentsEnv_shiftV0 (w : Val) (Y : Ty) :
    (Y.shiftV 1 0).rawBind (Tel.argumentsEnv w) = Y := by
  rw [Ty.shiftV_eq_renameTy, renameTy, renEnv, ← Ty.rawSubstV_eq_rawBind]
  rw [show Tel.argumentsEnv w = ⟨Ty.tvar, [], [], (Tel.argumentsEnv w).values⟩ from rfl, ← Ty.rawSubstV_eq_rawBind,
    Ty.rawSubstV_comp]
  have he : (fun i => (some (Term.var (shiftIndex 1 0 i))).bind (termBind? (Tel.argumentsEnv w).values)) =
      fun i => some (Term.var i) := by
    funext i
    simp [shiftIndex, termBind?, Tel.argumentsEnv, valEnv, Val.toTerm?]
  rw [he, Ty.rawSubstV_id]

/-- 値を当てる代入の環境は、型の支持を変えない（型と行の代入を持たない）。 -/
theorem SupportTransport.argumentsEnv (p : Atom → Prop) (w : Val) : SupportTransport p p (Tel.argumentsEnv w) := by
  refine ⟨fun i => ?_, by simp [Tel.argumentsEnv, valEnv], fun a ha => ?_⟩
  · simp [Tel.argumentsEnv, valEnv, Ty.Support]
  · simp [Tel.argumentsEnv, valEnv, Eff.rawBind, Eff.Support, instAtoms_nil, substAtoms_nil, ha,
      show ∀ f, rowFails [] f = [] from fun _ => rfl, Ty.SupportList]

set_option maxHeartbeats 2000000 in
/-- 欄の参照の関数の宣言の結果の型を値 `w` で読んだ型（範囲の引数が無い場合）。 -/
theorem funRetTyAt_accessor_value {q : CheckFormation.Input} {c : ConName} {cd : ConDecl} {k : Nat}
    {cs : List ConName} {ts : List Ty} {es : List Eff} {r : Ty} {w : Val}
    (hR : (accessorRet c cd k cs).Support (· ∈ q.atoms)) (hts : ∀ t ∈ ts, t.Support (· ∈ q.atoms))
    (hes : ∀ e ∈ es, e.Support (· ∈ q.atoms))
    (h : funRetTyAt q (accessorDecl c cd k cs) [] ts es 0 w = some r) :
    r = (((accessorRet c cd k cs).rawBind (typeEnvAt 0 ts es).up).rawBind (Tel.argumentsEnv w)).norm := by
  unfold funRetTyAt at h
  simp [accessorDecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames,
      signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel,
      CheckFormation.bindValueTel, Tel.rawBind, Tel.normWith, Tel.shiftV] at h
  rw [Ty.shiftV_zero] at h
  have hZ := Ty.rawBind_support _ _ _ _ hR (SupportTransport.up (typeEnvAt_support_of_imp 0 ts es hts hes
    (fun _ h => h)))
  rw [Ty.normWith_eq_norm _ _ hZ] at h
  have hZ2 := Ty.rawBind_support _ _ _ _ (Ty.norm_support _ hZ) (SupportTransport.argumentsEnv _ w)
  rw [Ty.normWith_eq_norm _ _ hZ2, Ty.norm_rawBind] at h
  exact h.symm

/-- 正規化した型に型を代入した型の意味は、正規化しない型に代入した型の意味と同じである。 -/
theorem MathMeaning.norm_subst_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    (X : Ty) (ts : List Ty) (x : Option Observation) :
    MathMeaning cons ι η (X.norm.subst ts []) x ↔ MathMeaning cons ι η (X.subst ts []) x := by
  rw [MathMeaning.subst_iff_rawBind, ← MathMeaning.norm_iff, Ty.norm_rawBind, MathMeaning.norm_iff,
    ← MathMeaning.subst_iff_rawBind]

/-- 欄の型に型引数の列 `as` を代入して正規化し、さらに `ts` を代入した型の意味は、`as` に `ts` を代入した列を代入した型の
意味である（欄の型は値の変数と行の変数を持たない）。 -/
theorem MathMeaning.accessorField_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {fa : Ty} {as ts : List Ty} {n : Nat} {x : Option Observation}
    (hw : fa.WF 0 n 0) (hr : fa.RowsIn (· < 0)) (hn : n ≤ as.length) :
    MathMeaning cons ι η (((fa.rawBind (typeEnvAt 0 as [])).norm).subst ts []) x ↔
      MathMeaning cons ι η (fa.subst (as.map (·.subst ts [])) []) x := by
  rw [MathMeaning.subst_iff_rawBind, ← MathMeaning.norm_iff, Ty.norm_rawBind]
  have he : (fa.subst as []).subst ts [] = fa.subst (as.map (·.subst ts [])) [] :=
    Ty.subst_substAt hw as [] hn hr 0 ts []
  rw [← he, ← Ty.norm_rawBind]
  simp only [Ty.subst, Ty.substAt, substTypeAt, Ty.bind]

/-- 値を当てる代入の環境を自己の束縛の下へ移した置換は、`valueSelfEnv` である。 -/
theorem upValues_argumentsEnv {w : Val} {u : Term} (hu : w.toTerm? = some u) :
    upValues (Tel.argumentsEnv w).values = valueSelfEnv u := by
  funext i
  rcases i with _ | _ | i
  · rfl
  · simp [upValues, Tel.argumentsEnv, valEnv, hu, valueSelfEnv]
  · simp [upValues, Tel.argumentsEnv, valEnv, valueSelfEnv, Val.toTerm?, termBind, termBind?]

/-- 欄の参照の関数の結果の型を値の項 `u` で読むと、基の型は欄の型に型引数を代入した型で、篩は欄の関係の仮引数の位置に
`u` を置いた述語である。 -/
theorem accessorRet_rawBind_value {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    {as : List Ty} {w : Val} {u : Term} (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0)
    (hu : w.toTerm? = some u) :
    ((accessorRet c cd k cs).rawBind (typeEnvAt 0 as []).up).rawBind (Tel.argumentsEnv w) =
      if accessorObserved cd k cs then
        .refined (fa.rawBind (typeEnvAt 0 as [])) (predBind (valueSelfEnv u) (accessorPred c cd k cs))
      else fa.rawBind (typeEnvAt 0 as []) := by
  have hb : accessorBase cd k = fa := by
    simp only [accessorBase, hk, Option.getD_some]
    exact Ty.shiftV_of_wf_zero hw 1 0
  have hfab : (fa.rawBind (typeEnvAt 0 as []).up).rawBind (Tel.argumentsEnv w) = fa.rawBind (typeEnvAt 0 as []) := by
    have h0 : fa.rawBind (typeEnvAt 0 as []).up = (fa.shiftV 1 0).rawBind (typeEnvAt 0 as []).up := by
      rw [Ty.shiftV_of_wf_zero hw 1 0]
    rw [h0, Ty.rawBind_up, Ty.rawBind_argumentsEnv_shiftV0]
  unfold accessorRet
  split
  · simp only [Ty.rawBind, hb, hfab, SubstEnv.up_values, upValues_argumentsEnv hu]
    simp [typeEnvAt, upValues_id, predBind_id]
  · rw [hb, hfab]

/-- 値で読んだ欄の参照の関数の結果の型の意味: 値の項 `u` の観測が、型引数 `as` で具体化した data の型の意味を満たし、
欄の型の位置を具体化して固定の sort `so` なら、`u` の観測の欄の参照は、値で読んだ結果の型の意味を満たす。 -/
theorem MathMeaning.accessorValue {cons : ConName → Option ConDecl} {ι : SymbolModel} {η : ObservationEnvModel}
    {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty} {as ts : List Ty} {w : Val} {u : Term}
    {so : «Sort»}
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hr : fa.RowsIn (· < 0)) (hlen : as.length = cd.ntys)
    (hs : (fa.subst (as.map (·.subst ts [])) []).sort? = some so)
    (hso : accessorObserved cd k cs = true → so = accessorSort cd k) (hu : w.toTerm? = some u)
    (hm : MathMeaning cons ι η (.data cd.data (as.map (·.subst ts []))) (u.interpret ι η)) :
    MathMeaning cons ι η
      (((((accessorRet c cd k cs).rawBind (typeEnvAt 0 as []).up).rawBind (Tel.argumentsEnv w)).norm).subst ts [])
      (projectPath [⟨cd.data, c, k, so⟩] (u.interpret ι η)) := by
  have hn : (as.map (·.subst ts [])).map Ty.norm = as.map (·.subst ts []) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.norm_idem]
  have hbase : MathMeaning cons ι η (fa.subst (as.map (·.subst ts [])) [])
      (projectPath [⟨cd.data, c, k, so⟩] (u.interpret ι η)) := by
    have h := MathMeaning.projectField_singleCon (us := as.map (·.subst ts [])) (r := ⟨cd.data, c, k, so⟩) hsc hcd rfl
      hk (by rwa [hn]) hm
    rwa [hn] at h
  have hb' := (MathMeaning.accessorField_iff (cons := cons) (ι := ι) (η := η) (ts := ts) hw hr (by omega)).mpr hbase
  rw [accessorRet_rawBind_value hk hw hu]
  split
  · next hob =>
    rw [MathMeaning.norm_subst_iff, MathMeaning.subst_refined_iff]
    refine ⟨(MathMeaning.norm_subst_iff _ _ _).mp hb', ?_⟩
    refine (Pred.interpret_conjuncts _ _).mp ?_
    rw [Pred.interpret_valueSelfEnv]
    have hr' : (⟨cd.data, c, k, so⟩ : FieldRef) = accessorRef c cd k := by rw [hso hob]; rfl
    rw [hr']
    exact accessorPred_interpret c cd k cs η (u.interpret ι η)
  · exact hb'

/-- 値で読んだ観測しない欄の参照の関数の結果の型の意味（`MathMeaning.accessorValue` の観測を持たない欄の版）。 -/
theorem MathMeaning.accessorValue_unobserved {cons : ConName → Option ConDecl} {ι : SymbolModel}
    {η : ObservationEnvModel} {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty}
    {as ts : List Ty} {w : Val} {u : Term}
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hr : fa.RowsIn (· < 0)) (hlen : as.length = cd.ntys)
    (hob : accessorObserved cd k cs = false) (hu : w.toTerm? = some u)
    (hm : MathMeaning cons ι η (.data cd.data (as.map (·.subst ts []))) (u.interpret ι η)) :
    MathMeaning cons ι η
      (((((accessorRet c cd k cs).rawBind (typeEnvAt 0 as []).up).rawBind (Tel.argumentsEnv w)).norm).subst ts [])
      (LogicBuiltin.evalFieldProj c k [u.interpret ι η]) := by
  have hn : (as.map (·.subst ts [])).map Ty.norm = as.map (·.subst ts []) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, Ty.subst, Ty.substAt, substTypeAt, Ty.bind, Ty.norm_idem]
  have hbase : MathMeaning cons ι η (fa.subst (as.map (·.subst ts [])) [])
      (LogicBuiltin.evalFieldProj c k [u.interpret ι η]) := by
    have h := MathMeaning.evalFieldProj_singleCon (us := as.map (·.subst ts [])) hsc hcd hk hm
    rwa [hn] at h
  rw [accessorRet_rawBind_value hk hw hu]
  simp only [hob, Bool.false_eq_true, ↓reduceIte]
  exact (MathMeaning.accessorField_iff (cons := cons) (ι := ι) (η := η) (ts := ts) hw hr (by omega)).mpr hbase


set_option maxHeartbeats 2000000 in
/-- 欄の参照の関数の具体化した依存列（ずらさない形）の仮引数の型は、型引数で具体化した data の型である。 -/
theorem accessor_paramTy0 {q : CheckFormation.Input} {c : ConName} {cd : ConDecl} {k : Nat}
    {cs : List ConName} {ts : List Ty} {n : String} {a0 : Ty} {rest : Tel}
    (hts : ∀ t ∈ ts, t.Support (· ∈ q.atoms)) (hlen : ts.length = cd.ntys)
    (h : CheckFormation.instTel q (CheckArguments.functionRangeTel q [] (accessorDecl c cd k cs).tel) ts [] =
      .param n a0 rest) :
    a0 = .data cd.data (ts.map Ty.norm) := by
  simp [accessorDecl, FunDecl.tel, FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames,
      signatureTel, CheckFormation.instTel, CheckArguments.functionRangeTel, Tel.rawBind, Tel.normWith,
      Ty.rawBind, Ty.normWith] at h
  rw [← h.2.1]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have hi : i < ts.length := by simpa [hlen] using h1
  have hm : ts[i] ∈ ts := List.getElem_mem hi
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Ty.rawBind, SubstEnv.typesOnly, hi,
    ↓reduceIte, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [Ty.normWith_eq_norm _ _ (hts _ hm)]

/-- 写しの欄の参照の sort（ずらさない形）: 宣言の欄の型の位置を呼出しの型引数で具体化して固定の sort `so` なら、欄の型に
（外の型引数を代入した）型引数を代入した型は sort `so` を持つ。 -/
theorem accessor_field_sort0 {fa : Ty} {as ts : List Ty} {so : «Sort»} (hna : fa.NoTopApp)
    (hfix : fa.reflectSlot.instTypes as = .fixed so) :
    (fa.subst (as.map (·.subst ts [])) []).sort? = some so := by
  rw [← Ty.reflectSlot_fixed_iff]
  change ((fa.rawBind (typeEnvAt 0 (as.map (·.subst ts [])) [])).norm).reflectSlot = _
  rw [Ty.reflectSlot_norm]
  rw [Ty.reflectSlot_rawBind _ fa hna]
  unfold SortSlot.instTypes at hfix
  cases hsl : fa.reflectSlot with
  | tvar i =>
    rw [hsl] at hfix
    simp only [SortSlot.mapTVar] at hfix ⊢
    cases ht : as[i]? with
    | none => simp [ht] at hfix
    | some t =>
      simp only [ht] at hfix
      have hi : i < as.length := (List.getElem?_eq_some_iff.mp ht).1
      have hs : t.sort? = some so := Ty.sort_of_reflectSlot t hfix
      have hu : (t.subst ts []).reflectSlot = .fixed so := by
        rw [Ty.reflectSlot_fixed_iff]
        exact Ty.sort?_subst_of hs ts
      simpa only [typeEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_map, hi, shiftTypes_zero,
        List.getElem?_map, ht, Option.map_some, Option.getD_some] using hu
  | fixed s =>
    rw [hsl] at hfix
    simpa [SortSlot.mapTVar] using hfix
  | unobserved =>
    rw [hsl] at hfix
    simp [SortSlot.mapTVar] at hfix

/-- 一つの値の引数の欄の参照の関数の呼出し（`E_CallDirectValues`）の数学の読みの検査の成功: 値（局所の変数か定数。値の項
`u`）は依存列の仮引数に束縛せずに当て、宣言の欄の型の位置を呼出しの型引数で具体化して固定の sort `so` なら、`u` の観測の
欄の参照は検査の型の意味を満たす。観測を持たない（`unobserved`）なら、`u` の観測の欄の射影の値が検査の型の意味を満たす。 -/
theorem Check.checkExprAt_callAccessorValue_math {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty}
    {p : Position} {path : List Nat} {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx}
    {labels : List (Option String)} {e : Expr} {a : Ty} {ε : Eff} {hh : Check.Hints} {gs : List Check.Guide}
    {c : ConName} {cd : ConDecl} {k : Nat} {cs : List ConName} {fa : Ty} {v : Val} {u : Term}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core)
    (ha : a.Support (· ∈ q.formation.atoms)) (hhs : hh.Support q.formation.atoms)
    (hfd : q.D.funs f = some (accessorDecl c cd k cs))
    (hsc : ∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) (hcd : cons c = some cd)
    (hk : cd.args[k]? = some fa) (hw : fa.WF 0 cd.ntys 0) (hrw : fa.RowsIn (· < 0)) (hna : fa.NoTopApp)
    (hR : (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms)) (hlen : ts'.length = cd.ntys)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hc : Check.checkExprAt q rows Δ C Γ Φ R p path (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) a ε
      (.node .E_CallDirectValues hh gs) = true)
    (hcv : callValues? (.funName f ts' es xs) (.cons e .nil) = some [v])
    (hvv : (∃ j, v = .var j) ∨ (∃ c, v = .const c)) (hu : v.toTerm? = some u)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) :
    (∀ so, fa.reflectSlot.instTypes ts' = .fixed so →
      MathMeaning cons ι ηΓ (a.subst ts []) (projectPath [⟨cd.data, c, k, so⟩] (u.interpret ι ηΓ))) ∧
    (fa.reflectSlot.instTypes ts' = .unobserved →
      MathMeaning cons ι ηΓ (a.subst ts []) (LogicBuiltin.evalFieldProj c k [u.interpret ι ηΓ])) := by
  obtain ⟨-, t, ds, vs, hhd, hcv', hvt, hsub⟩ := Check.checkExprAt_callDirectValues_vals hc
  rw [hcv] at hcv'
  cases hcv'
  unfold Check.head at hhd
  obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
  have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
    simp [DictEv.toValList, recordFields, fieldAt]
  rw [hvals] at hvt
  unfold Check.valsTel at hvt
  obtain ⟨n, a0, rest, bb, g, c1, a', e', path'', hT, hgs, harg, hcs, hbind, heq⟩ :=
    CheckArguments.valsTel_one_args hvt
  have hat : funRetTyAt q.formation (accessorDecl c cd k cs) [] ts' [] 0 v = some a' := by
    simp only [funRetTyAt, Tel.shiftV_zero, hT, hbind]
  have ha' := funRetTyAt_accessor_value hR hts' (by simp) hat
  have ha0 := accessor_paramTy0 hts' hlen hT
  have ha0s : a0.Support (· ∈ q.formation.atoms) := by
    rw [ha0]
    simp only [Ty.Support]
    refine Ty.SupportList.iff.mpr ?_
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact Ty.norm_support _ (hts' t0 ht0)
  -- 値の項の観測は、具体化した data の型の意味を満たす
  have hm2 : MathMeaning cons ι ηΓ (a0.subst ts []) (u.interpret ι ηΓ) := by
    have hga : CheckArguments.ElemGuidesSupport q.formation.atoms (hh.args 0) := by
      unfold Check.Hints.args
      cases h0 : hh.arguments[0]? with
      | none => simp [CheckArguments.ElemGuidesSupport]
      | some gs0 => exact hhs.arguments gs0 (List.mem_of_getElem? h0)
    rw [hgs] at hga
    simp only [CheckArguments.ElemGuidesSupport, CheckArguments.ElemGuide.Support] at hga
    obtain ⟨⟨hbb, hg, hc1⟩, -⟩ := hga
    simp only [hr] at hcs
    have hm1 := CheckArguments.arg_value0_math (cons := cons) (ts := ts) hr hctx hη hΦ g _ v bb hvv hbb hg harg u hu
    exact LeCertificate.checkAs_math_transfer_subst hD hbb ha0s hc1 hcs hη hΦ _ hm1
  rw [ha0, Ty.subst_data_map] at hm2
  have he : (ts'.map Ty.norm).map (·.subst ts []) = ts'.map (·.subst ts []) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, Ty.subst_norm_source]
  rw [he] at hm2
  have hsa : a'.Support (· ∈ q.formation.atoms) := by
    rw [ha']
    exact Ty.norm_support _ (Ty.rawBind_support _ _ _ _ (Ty.rawBind_support _ _ _ _ hR
      (SupportTransport.up (typeEnvAt_support_of_imp 0 ts' [] hts' (by simp) (fun _ h => h))))
      (SupportTransport.argumentsEnv _ v))
  have hty' : a' = hh.ty 0 := (CheckCompare.rawTyEq_spec hsa (hhs.ty 0)).mp heq
  simp only [Check.subtype, hr] at hsub
  have hfin : ∀ x, MathMeaning cons ι ηΓ (a'.subst ts []) x → MathMeaning cons ι ηΓ (a.subst ts []) x := by
    intro x hx
    rw [hty'] at hx
    exact LeCertificate.checkAs_math_transfer_subst hD (hhs.ty 0) ha (hhs.le 0) hsub hη hΦ _ hx
  refine ⟨fun so hfix => ?_, fun hun => ?_⟩
  · have hso : accessorObserved cd k cs = true → so = accessorSort cd k := by
      intro hob
      have hs := accessorObserved_sort hob
      simp only [accessorBase, hk, Option.getD_some, Ty.sort?_shiftV] at hs
      rw [(Ty.reflectSlot_fixed_iff fa).mpr hs] at hfix
      simpa [SortSlot.instTypes, SortSlot.mapTVar] using hfix.symm
    have hval := MathMeaning.accessorValue (cs := cs) (as := ts') hsc hcd hk hw hrw hlen
      (accessor_field_sort0 hna hfix) hso hu hm2
    rw [← ha'] at hval
    exact hfin _ hval
  · have hval := MathMeaning.accessorValue_unobserved (cs := cs) (as := ts') hsc hcd hk hw hrw hlen
      (accessorObserved_of_unobserved hk hun) hu hm2
    rw [← ha'] at hval
    exact hfin _ hval

/-- 署名を持たず、広げる関数でもない関数の呼出しの写しが値を持てば、それは欄の参照の関数の呼出しの写しである。 -/
theorem ReflectTermEnv.funCall?_accessor {E : ReflectTermEnv} {f : FunName} {ts : List Ty} {positions : List Nat}
    {xs : List ReflectValue} {v : ReflectValue} (hsig : E.sigOf f = none) (hwid : E.widening f = false)
    (h : E.funCall? f ts positions xs = some v) : E.accessor? f ts positions xs = some v := by
  unfold ReflectTermEnv.funCall? at h
  have hcall : E.call? f ts positions xs = none := by
    unfold ReflectTermEnv.call?
    rw [hsig]; rfl
  rw [hcall] at h
  dsimp only at h
  split at h
  · rename_i x hx
    cases h
    exact hx
  · rw [hwid] at h
    cases h

/-- 欄の参照の関数の宣言の対応: 写しの環境の欄の参照の関数は、署名も判定の関数も持たず、広げる関数でなく、欄の型は頭に
型の適用を持たず、宣言の表の欄の参照の関数の宣言に対応し、その data の型の構成子は一つである。 -/
theorem ReflectInputsAgree.accessor_setup {cons : ConName → Option ConDecl} {q : Check.Input} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {f : FunName} {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hcons : cons = q.D.core.cons) (hagree : ReflectInputsAgree q B E Renv) (hsingle : E.AccessorSingleCon cons)
    (hacc : E.accessorOf f = some (r, dn, n, fa)) :
    E.sigOf f = none ∧ B.testerOf f = none ∧ E.widening f = false ∧ fa.NoTopApp ∧
      ∃ c cd k cs, q.D.cons c = some cd ∧ q.D.funs f = some (accessorDecl c cd k cs) ∧ cd.args[k]? = some fa ∧
        cons c = some cd ∧ (∀ c' cd', cons c' = some cd' → cd'.data = cd.data → c' = c) ∧
        r = accessorRef c cd k ∧ dn = cd.data ∧ n = cd.ntys := by
  have hwid : E.widening f = false := by
    cases hwf : E.widening f with
    | false => rfl
    | true =>
      have h0 := (hagree.widenings f hwf).2.1
      rw [hacc] at h0
      cases h0
  have hna : fa.NoTopApp := hagree.noTopApp.2 f _ _ _ _ hacc
  obtain ⟨hsig, htest, c, cd, k, cs, hcd, hfd, hk, rfl, rfl, rfl⟩ := hagree.accessors f r dn n fa hacc
  exact ⟨hsig, htest, hwid, hna, c, cd, k, cs, hcd, hfd, hk, by rw [hcons]; exact hcd,
    fun c' cd' h1 h2 => hsingle f _ _ _ _ hacc c' cd' h1 h2, rfl, rfl, rfl⟩

/-- 真偽値の型の欄の写しは欄の参照の項で、その解釈は常に真偽値である。 -/
theorem reflectFieldValue?_boolean {ι : SymbolModel} {η : ObservationEnvModel} {d : DataName} {c : ConName}
    {k : Nat} {b : Term} {v : Option Term} (h : reflectFieldValue? d c k (.sort .boolean) b = some v) :
    ∀ t, v = some t → ∃ x, t.interpret ι η = some (.boolean x) := by
  intro t ht
  unfold reflectFieldValue? at h
  simp only [ErasedTy.reflectSlot] at h
  cases h
  cases ht
  obtain ⟨x, hx, hxs⟩ := projectPath_sort (rs := [⟨d, c, k, .boolean⟩]) (by simp) (b.interpret ι η)
  simp only [fieldPathLastResult] at hxs
  cases x <;> simp [Observation.sort] at hxs
  exact ⟨_, by simp only [Term.interpret, interpretPath_eq_projectPath]; exact hx⟩

/-- 欄の参照の関数の呼出しの写しの値の意味と真偽値の条件（`reflectCombine_meaning` の値の前提の形）。 -/
theorem reflectFieldValue?_accessor_combine {ι : SymbolModel} {η : ObservationEnvModel}
    {M : Option Observation → Prop} {d : DataName} {c : ConName} {k : Nat} {fa : Ty} {ts' : List Ty}
    {res : ErasedTy} {b : Term} {v : Option Term}
    (hres : fa.erase.inst (ts'.map Ty.erase) = some res)
    (hfix : ∀ so, fa.reflectSlot.instTypes ts' = .fixed so → M (projectPath [⟨d, c, k, so⟩] (b.interpret ι η)))
    (hun : fa.reflectSlot.instTypes ts' = .unobserved → M (LogicBuiltin.evalFieldProj c k [b.interpret ι η]))
    (h : reflectFieldValue? d c k res b = some v) :
    M (v.bind (Term.interpret ι η)) ∧
      ((res == ErasedTy.sort .boolean) = true → ∀ t, v = some t → ∃ x, t.interpret ι η = some (.boolean x)) := by
  refine ⟨reflectFieldValue?_accessor_meaning hres hfix hun h, fun hbool => ?_⟩
  have hres' : res = .sort .boolean := by simpa using hbool
  subst hres'
  exact reflectFieldValue?_boolean h

set_option maxHeartbeats 4000000 in
/-- 右辺が欄の参照の関数の名前のパイプ（`l |> f`。`E_PipeApplyDirect`）: 左辺の式の言明から、パイプの式の言明を得る。
写しの値と前提は `Expr.MathMeaningAtIn.callAccessor1` と同じ形で、検査の側は `Check.accessorVals_math` による。 -/
theorem Expr.MathMeaningAtIn.pipeAccessor {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {l : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hagree : ReflectInputsAgree q B E Renv) (hsingle : E.AccessorSingleCon cons)
    (hacc : E.accessorOf f = some (r, dn, n, fa))
    (hdecl : ∀ c cd k cs, q.D.funs f = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ := by
  obtain ⟨hsig, htest, hwid, hna, c, cd, k, cs, hcd, hfd, hk, hcd', hsc, rfl, rfl, rfl⟩ :=
    ReflectInputsAgree.accessor_setup hcons hagree hsingle hacc
  obtain ⟨hw, hrw, hR⟩ := hdecl c cd k cs hfd hcd hk
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, hout⟩ := Option.bind_eq_some_iff.mp ho
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r', hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeApplyDirect_vals hc
    unfold Check.head at hhd
    obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
    simp only [List.map_nil, List.nil_append] at hv
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hme := ih (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp)))
          (by reflect_cov_child)
    simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
    obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hme .nil)
      (fun xs v hxs hv => ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hxs hv) ?_ hcs
    intro xs' v hx hfv
    obtain ⟨b, bty, res, v', -, rfl, hlen, hres, hv', rfl⟩ :=
      ReflectTermEnv.accessor?_some hacc (ReflectTermEnv.funCall?_accessor hsig hwid hfv)
    have hfin := Check.accessorVals_math (cs := cs) hr hD ha hhs (hhs.ty 1) hsc hcd' hk hw hrw hna hR hts' hlen hctx
      (hhs.ty 0) hv hsub hη hΦ
    simp only [accessorRef] at hv'
    cases hx with
    | cons hx1 _ =>
    have hb := hfin (b.interpret ι η) (by simpa using hx1)
    exact reflectFieldValue?_accessor_combine hres hb.1 hb.2 hv'

set_option maxHeartbeats 4000000 in
/-- 右辺が引数の無い欄の参照の関数の呼出しのパイプ（`l |> f()`。`E_PipeCallDirect`）: 左辺の式の言明から、パイプの式の
言明を得る（`Expr.MathMeaningAtIn.pipeAccessor` と同じ形）。 -/
theorem Expr.MathMeaningAtIn.pipeCallAccessor {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {l : Expr} {labels : List (Option String)} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hagree : ReflectInputsAgree q B E Renv) (hsingle : E.AccessorSingleCon cons)
    (hacc : E.accessorOf f = some (r, dn, n, fa))
    (hdecl : ∀ c cd k cs, q.D.funs f = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (ih : Expr.MathMeaningAtIn Obs cons ι ts η Q B l q rows Δ C Γ Φ R .other E path ηΓ) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.pipe l (.call (.funName f ts' es xs) labels [] .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨hsig, htest, hwid, hna, c, cd, k, cs, hcd, hfd, hk, hcd', hsc, rfl, rfl, rfl⟩ :=
    ReflectInputsAgree.accessor_setup hcons hagree hsingle hacc
  obtain ⟨hw, hrw, hR⟩ := hdecl c cd k cs hfd hcd hk
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_pipe B _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨ol, hol, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hnil : os = [] := by
    unfold Exprs.reflectCasesList? at hos
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos
    rfl
  subst hnil
  rcases Check.Guide.reflectChildren_eq_some hgs with hu | ⟨r', hh, hr', hn, hl⟩
  · rw [hp] at hu
    subst hu
    rw [Check.checkExprAt.eq_def] at hc
    simp at hc
  · rw [hp] at hn
    subst hn
    simp only [List.mem_singleton] at hr'
    subst hr'
    have hhs : hh.Support q.formation.atoms := by
      simp only [Check.Guide.Support] at hg
      exact hg.1
    obtain ⟨gl, ga, t, ds, rfl, hhd, hcl, hv, hsub⟩ := Check.checkExprAt_pipeCallDirectNil_vals hc
    unfold Check.head at hhd
    obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
    simp only [List.map_nil, List.nil_append] at hv
    have hgl : gl.Support q.formation.atoms := by
      simp only [Check.Guide.Support, Check.GuidesSupport] at hg
      exact hg.2.1
    have hme := ih (Check.child path' 0) gl (hh.ty 0) ε ol (hhs.ty 0) hgl hcl hol
      (hObs.of_sub (reflectCallOut?_obligations_sub hout ol (by simp)))
          (by reflect_cov_child)
    simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
    obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
    refine reflectCombine_meaning (Ms := [MathMeaning cons ι ηΓ ((hh.ty 0).subst ts [])]) (.cons hme .nil)
      (fun xs v hxs hv => ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hxs hv) ?_ hcs
    intro xs' v hx hfv
    obtain ⟨b, bty, res, v', -, rfl, hlen, hres, hv', rfl⟩ :=
      ReflectTermEnv.accessor?_some hacc (ReflectTermEnv.funCall?_accessor hsig hwid hfv)
    have hfin := Check.accessorVals_math (cs := cs) hr hD ha hhs (hhs.ty 1) hsc hcd' hk hw hrw hna hR hts' hlen hctx
      (hhs.ty 0) hv hsub hη hΦ
    simp only [accessorRef] at hv'
    cases hx with
    | cons hx1 _ =>
    have hb := hfin (b.interpret ι η) (by simpa using hx1)
    exact reflectFieldValue?_accessor_combine hres hb.1 hb.2 hv'


set_option maxHeartbeats 4000000 in
/-- 一つの値の引数の欄の参照の関数の呼出し（`f(x)` の `x` が局所の変数か定数の形。`E_CallDirectValues`）: 局所の列の対応の
下で、呼出しの式の言明が成り立つ。結果の型は宣言の結果の型を値の項で読んだ型（`funRetTyAt_accessor_value`）で、写しの
値は値の項の写しの欄の値である。値が局所の変数か定数であること（`hvv`）は前提に置く。 -/
theorem Expr.MathMeaningAtIn.callAccessor1Value {Obs : MetricObligation → Prop} {cons : ConName → Option ConDecl} {ι : SymbolModel} {ts : List Ty}
    {η : ObservationEnvModel} {Q : CallCond} {B : ReflectBodyEnv}
    {E : ReflectTermEnv} {Renv : ReflectEnv} {path : List Pred} {f : FunName} {ts' : List Ty}
    {es : List Eff} {xs : List RangeIx} {labels : List (Option String)} {e : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {r : FieldRef} {dn : DataName} {n : Nat} {fa : Ty}
    (hr : q.reading = .math) (hD : DataTransport cons ι q.D.core) (hcons : cons = q.D.core.cons)
    (hagree : ReflectInputsAgree q B E Renv) (hsingle : E.AccessorSingleCon cons)
    (hacc : E.accessorOf f = some (r, dn, n, fa))
    (hdecl : ∀ c cd k cs, q.D.funs f = some (accessorDecl c cd k cs) → q.D.cons c = some cd → cd.args[k]? = some fa →
      fa.WF 0 cd.ntys 0 ∧ fa.RowsIn (· < 0) ∧ (accessorRet c cd k cs).Support (· ∈ q.formation.atoms))
    (hts' : ∀ t ∈ ts', t.Support (· ∈ q.formation.atoms))
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    {v : Val} (hev : e.argValueOf? = some v) (hvv : (∃ j, v = .var j) ∨ (∃ c, v = .const c))
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hL : E.MathLocals ι η ηΓ Γ) (hQ : E.LocalsCallsAll ι η Q path) (hp : ∀ x ∈ path, x.interpret ι η = true) :
    Expr.MathMeaningAtIn Obs cons ι ts η Q B (.call (.funName f ts' es xs) labels [0] (.cons e .nil)) q rows Δ C Γ Φ R p E
      path ηΓ := by
  obtain ⟨hsig, htest, hwid, hna, c, cd, k, cs, hcd, hfd, hk, hcd', hsc, rfl, rfl, rfl⟩ :=
    ReflectInputsAgree.accessor_setup hcons hagree hsingle hacc
  obtain ⟨hw, hrw, hR⟩ := hdecl c cd k cs hfd hcd hk
  intro path'
  refine Expr.reflectCases?_mathMeaning_of_peeled hr hD hη hΦ (Expr.reflectReadsPeeled_call B _ labels _ _)
    (fun v t g o hv => by simp [Expr.valueOf?] at hv) ?_
  intro g a ε o hgp ha hg hc ho hObs hcvr
  unfold Expr.reflectCases? at ho
  obtain ⟨gs, hgs, ho⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨os, hos, hout⟩ := Option.bind_eq_some_iff.mp ho
  have hpl : reflectArgPlans (.funName f ts' es xs) [0] (Exprs.cons e .nil).reflectList = [.translate] := by
    simp [reflectArgPlans, Exprs.reflectList]
  rw [hpl] at hos
  have hcv : callValues? (.funName f ts' es xs) (.cons e .nil) = some [v] := by
    simp [callValues?, directCallee, Exprs.values?, Exprs.argPlan, hev, planValues?]
  rcases reflectCallGuide?_cases hgs with hd | ⟨_, hv', rfl⟩ | ⟨ts0, effs, rs, hh, hf, hpc, rfl⟩ |
      ⟨ts0, effs, rs, hh, gt, hf, hpc, rfl⟩
  · rcases Check.Guide.reflectChildren_eq_some hd with hu | ⟨r', hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hnone := Check.checkExprAt_callDirect_callValues_none hc
        rw [hcv] at hnone
        cases hnone
      · rw [Check.checkExprAt_call_external (.inl rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · obtain ⟨gs0, hgs0⟩ := Option.isSome_iff_exists.mp hv'
    rcases Check.Guide.reflectChildren_eq_some hgs0 with hu | ⟨r', hh, hr', hn, hl⟩
    · rw [hgp] at hu
      subst hu
      rw [Check.checkExprAt.eq_def] at hc
      simp at hc
    · rw [hgp] at hn
      subst hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · have hhs : hh.Support q.formation.atoms := by
          simp only [Check.Guide.Support] at hg
          exact hg.1
        have hc0 := hc
        obtain ⟨-, t, ds, vs, hhd, hcv', hvt, -⟩ := Check.checkExprAt_callDirectValues_vals hc
        rw [hcv] at hcv'
        cases hcv'
        unfold Check.head at hhd
        obtain ⟨rfl, rfl, rfl⟩ := CheckArguments.head_funName_accessor hfd hhd
        have hvals : DictEv.toValList [] ++ recordFields [0].length [0] [v] (.const .unit) = [v] := by
          simp [DictEv.toValList, recordFields, fieldAt]
        rw [hvals] at hvt
        unfold Check.valsTel at hvt
        obtain ⟨n, a0, rest, bb, g', c', a', e', path'', hT, -, harg, -, hbind, heq⟩ :=
          CheckArguments.valsTel_one_args hvt
        have hfv := Expr.fieldValueOf_eq_of_argValueOf e hev
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Expr.fieldValueOf_toTerm_isSome e hfv)
        have hlv : v.LocalsIn Γ := CheckArguments.arg_localsIn0 g' _ v bb harg
        unfold Exprs.reflectCasesList? at hos
        simp only [hev, Option.isSome_some, Bool.and_self, ↓reduceIte, ReflectArgPlan.headOf] at hos
        obtain ⟨o1, ho1, hos⟩ := Option.bind_eq_some_iff.mp hos
        obtain ⟨os', hos', rfl⟩ := Option.map_eq_some_iff.mp hos
        have hnil : os' = [] := by
          unfold Exprs.reflectCasesList? at hos'
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hos'
          rfl
        subst hnil
        unfold reflectTermOut? at ho1
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ho1
        have hxi : x.1.bind (Term.interpret ι η) = u.interpret ι ηΓ := by
          rw [Expr.reflectValue?_argValue_interpret hL hev hx hlv, hu, Option.bind_some]
        have hme : ReflectCasesMeaning ι η Q (· = u.interpret ι ηΓ) (reflectTermCases .truth x) := by
          refine ⟨reflectTermCases_callsAll (by simp [Pred.CallsAll, Pred.atomCallsAll])
            (fun _ t ht => Expr.reflectValue?_callsAll_of_fieldValue (hQ hp) e
              (Expr.fieldValueOf_isSome_of_argValueOf e (by simp [hev])) x hx t ht), ?_⟩
          have hmt := reflectTermCases_meaning (ι := ι) (η := η) (M := (· = u.interpret ι ηΓ)) (g := .truth) (x := x)
            (fun _ => ⟨hxi, fun hb t ht =>
              Expr.reflectValue?_fieldValue_boolean hη hL e hfv hx hlv (by simpa using hb) t ht⟩)
          exact ⟨hmt.1 rfl, hmt.2⟩
        simp only [reflectCallOut?, reflectOuts, htest, hsig, List.map_cons, List.map_nil] at hout
        obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hout
        refine reflectCombine_meaning (Ms := [(· = u.interpret ι ηΓ)]) (.cons hme .nil)
          (fun xs v hxs hv => ReflectTermEnv.funCall?_callsAll_of_sigOf_none hsig hxs hv) ?_ hcs
        intro xs' w hx' hfw
        obtain ⟨b, bty, res, v', -, rfl, hlen, hres, hv', rfl⟩ :=
          ReflectTermEnv.accessor?_some hacc (ReflectTermEnv.funCall?_accessor hsig hwid hfw)
        have hfin := Check.checkExprAt_callAccessorValue_math (cs := cs) (ts := ts) hr hD ha hhs hfd hsc hcd' hk hw hrw
          hna hR hts' hlen hctx hc0 hcv hvv hu hη hΦ
        simp only [accessorRef] at hv'
        cases hx' with
        | cons hx1 _ =>
        have hmo : b.interpret ι η = u.interpret ι ηΓ := by simpa using hx1
        exact reflectFieldValue?_accessor_combine hres (fun so hfix => by rw [hmo]; exact hfin.1 so hfix)
          (fun hun => by rw [hmo]; exact hfin.2 hun) hv'
      · rw [Check.checkExprAt_call_external (.inr rfl) (.inl ⟨_, _, _, _, rfl⟩)] at hc
        cases hc
  · cases hf
  · cases hf

end Benitoite.Release.Refinement.Surface
