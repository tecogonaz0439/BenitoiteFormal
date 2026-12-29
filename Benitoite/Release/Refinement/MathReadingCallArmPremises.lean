import Benitoite.Release.Refinement.MathReadingReflectCallBody
import Benitoite.Release.Refinement.MathReadingArmsMeaning
import Benitoite.Release.Refinement.MathReadingConsFields
import Benitoite.Release.Refinement.Surface.CheckProgramSound
import Benitoite.Release.Refinement.MathReadingObligations

/-!
# 本体の中の呼出しの腕の前提の出どころ

本体の中の `@reflect` の関数の直接の呼出しの腕（`Surface.Expr.MathMeaningAtIn.callReflect_inBody_ofDecl`）と
パイプの腕が受ける前提を、検査の入力の健全性・式の有限支持・宣言の検査・プログラムの検査から出す。

- 呼ばれる側の依存列の有限支持（`hT`）は、検査の入力の表の有限支持（`Check.Input.Sound` の `tables`）と、辞書の引数が
  無いこと（`FunDecl.tel_of_dictParams_nil`）から出す（`Surface.Check.Input.Sound.funs_signatureTel_support`）。
- 書いた型引数・効果の引数・範囲の引数・引数の式の有限支持（`has`・`hesp`・`hxs`・`hes`）は、呼出しの式の有限支持から
  出す（`Surface.Check.ExprSupport.callFunName_inputs`）。
- 呼ばれる側の宣言の前提（`hnl`・`hw`・`hrw`・`hps`・`hf`・`hretw`）は、宣言の型付け（`Def.WellTyped`）の名前の条件・
  kind・注釈の整形式と、宣言の検査の行の条件（`CheckDeclarations.checkDef_rows`）から出す
  （`Surface.FunDecl.callArmFacts`・`Surface.Program.callArmFacts_of_checkProgram`）。
- 呼ばれる側が表の行を持てば、その定義は辞書の引数を持たず、型パラメータは全て値の kind である
  （`Surface.Program.reflectDefsWith_callee_def`）。
- 構成子の表の条件（`hcons`・`hread`・`hD`）は、プログラムの検査の型の宣言の検査と構成子の一覧の網羅
  （`NamesComplete` の `ctorNames`）から出す（`Surface.Program.consFacts_of_checkProgram`）。
-/

namespace Benitoite.Release.Refinement

/-- 仮引数の名前の数が型の数以上の宣言の依存列が整形式なら、結果の型は、仮引数の数だけ値の変数を足した深さで整形式で
ある。 -/
theorem Tel.signatureTel_ret_wf {nr nt : Nat} : {nv : Nat} → (ns : List String) → (ps : List Ty) → (r : Ty) →
    (e : Eff) → ps.length ≤ ns.length → Tel.WF nr nt nv (signatureTel ns ps r e) → r.WF nr nt (nv + ps.length)
  | _, _ :: ns, _ :: ps, r, e, hl, h => by
    simp only [signatureTel, Tel.WF] at h
    have ih := Tel.signatureTel_ret_wf ns ps r e (by simp at hl; omega) h.2
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih
  | _, [], [], r, e, _, h => by
    have h' : Tel.WF nr nt _ (.done r e) := h
    simpa [Tel.WF] using h'.1
  | _, _ :: _, [], r, e, _, h => by
    have h' : Tel.WF nr nt _ (.done r e) := h
    simpa [Tel.WF] using h'.1
  | _, [], _ :: _, _, _, hl, _ => by simp at hl

/-- 値の kind だけの文脈で値の kind を持つ宣言の依存列の仮引数と結果の型は、読む位置に型変数の適用を持たない
（`Ty.readPredsAt_of_signatureTel` の、kind の判断の版）。 -/
theorem Ty.readPredsAt_of_signatureTel_hasKind {P : Program} {n : Nat} :
    (ns : List String) → (ps : List Ty) → (r : Ty) → (e : Eff) → ps.length ≤ ns.length →
    Ty.HasKind P (List.replicate n .value) (.dependentFn (signatureTel ns ps r e)) .value →
      (∀ a ∈ ps, a.ReadPredsAt (fun _ _ => True)) ∧ r.ReadPredsAt (fun _ _ => True)
  | _ :: ns, a :: ps, r, e, hl, h => by
    simp only [signatureTel, Ty.HasKind, kindsTel] at h
    have ih := Ty.readPredsAt_of_signatureTel_hasKind ns ps r e (by simp at hl; omega)
      (by simp only [Ty.HasKind]; exact h.2)
    refine ⟨fun b hb => ?_, ih.2⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Ty.readPredsAt_of_hasKind h.1
    · exact ih.1 b hb
  | [], [], r, e, _, h => by
    have h' : kindsTel P (List.replicate n .value) (.done r e) := h
    exact ⟨(fun b hb => by cases hb), Ty.readPredsAt_of_hasKind h'.1⟩
  | _ :: _, [], r, e, _, h => by
    have h' : kindsTel P (List.replicate n .value) (.done r e) := h
    exact ⟨(fun b hb => by cases hb), Ty.readPredsAt_of_hasKind h'.1⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl

end Benitoite.Release.Refinement

namespace Benitoite.Release.Refinement.Surface

/-- 呼ばれる側の宣言の前提: 辞書の引数が無く、型パラメータが全て値の kind である宣言で、名前の条件・依存列の kind・
依存列の整形式・行の条件・依存列の有限支持が成り立てば、本体の中の呼出しの腕が呼ばれる側の宣言に置く前提
（依存列の有限支持・名前の数・依存列の整形式・行の条件・仮引数と結果の型の読む位置・結果の型の整形式）が成り立つ。 -/
theorem FunDecl.callArmFacts {P : Refinement.Program} {atoms : List Atom} {fd : FunDecl}
    (hdict : fd.dictParams = []) (hv : ∀ x ∈ fd.tparams, x.kind = .value)
    (hnames : NamesWF fd.coreNames fd.coreParams)
    (hkind : Ty.HasKind P (TypeCtx.kinds fd.tparams) (.dependentFn fd.tel) .value)
    (hwf : (Ty.dependentFn fd.tel).WF fd.rangeParams.length fd.tparams.length 0)
    (hrows : fd.tel.RowsIn (· < fd.neffs)) (hsup : fd.tel.Support (· ∈ atoms)) :
    (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ atoms) ∧
      fd.params.length ≤ fd.names.length ∧
      (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length fd.tparams.length 0 ∧
      (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs) ∧
      (∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True)) ∧ fd.ret.ReadPredsAt (fun _ _ => True) ∧
      fd.ret.WF fd.rangeParams.length fd.tparams.length fd.params.length := by
  rw [FunDecl.tel_of_dictParams_nil hdict] at hkind hwf hrows hsup
  have hnl : fd.params.length ≤ fd.names.length := by
    have h := hnames.1
    simp [FunDecl.coreNames, FunDecl.coreParams, FunDecl.dictTys, internalNames, hdict] at h
    omega
  rw [TypeCtx.kinds_eq_replicate_of_values hv] at hkind
  obtain ⟨hps, hf⟩ := Ty.readPredsAt_of_signatureTel_hasKind _ _ _ _ hnl hkind
  have hretw := Tel.signatureTel_ret_wf _ _ _ _ hnl (by simpa only [Ty.WF] using hwf)
  rw [Nat.zero_add] at hretw
  exact ⟨hsup, hnl, hwf, hrows, hps, hf, hretw⟩

/-- 宣言の型付けと行の条件と依存列の有限支持から、`FunDecl.callArmFacts` の結論を得る。 -/
theorem Def.callArmFacts_of_wellTyped {D : Declarations} {B : Builtins} {op : OpPrim} {atoms : List Atom} {d : Def}
    (hdict : d.dictParams = []) (hv : ∀ x ∈ d.tparams, x.kind = .value) (hwt : d.WellTyped D B op)
    (hrows : d.toFunDecl.tel.RowsIn (· < d.neffs)) (hsup : d.toFunDecl.tel.Support (· ∈ atoms)) :
    (signatureTel d.names d.params d.ret d.eff).Support (· ∈ atoms) ∧
      d.params.length ≤ d.names.length ∧
      (Ty.dependentFn (signatureTel d.names d.params d.ret d.eff)).WF d.rangeParams.length d.tparams.length 0 ∧
      (signatureTel d.names d.params d.ret d.eff).RowsIn (· < d.neffs) ∧
      (∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True)) ∧ d.ret.ReadPredsAt (fun _ _ => True) ∧
      d.ret.WF d.rangeParams.length d.tparams.length d.params.length :=
  FunDecl.callArmFacts (fd := d.toFunDecl) hdict hv hwt.1 hwt.2.1 hwt.2.2.1.wf hrows hsup

/-- 呼ばれる側の依存列の有限支持: 検査の入力の表の有限支持から、辞書の引数の無い宣言の依存列の有限支持を得る。 -/
theorem Check.Input.Sound.funs_signatureTel_support {q : Check.Input} (hq : q.Sound) {f : FunName} {fd : FunDecl}
    (hfd : q.D.funs f = some fd) (hdict : fd.dictParams = []) :
    (signatureTel fd.names fd.params fd.ret fd.eff).Support (· ∈ q.formation.atoms) := by
  rw [← FunDecl.tel_of_dictParams_nil hdict]
  exact (hq.tables.funs f fd hfd).2.2.2

/-- 呼出しの式の有限支持から、書いた型引数・効果の引数・範囲の引数・引数の式の有限支持を得る。 -/
theorem Check.ExprSupport.callFunName_inputs {q : Check.Input} {f : FunName} {ts : List Ty} {es : List Eff}
    {xs : List RangeIx} {labels : List (Option String)} {positions : List Nat} {args : Exprs}
    (h : Check.ExprSupport q (.call (.funName f ts es xs) labels positions args)) :
    Ty.SupportList (· ∈ q.formation.atoms) ts ∧ (∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) ∧
      CheckArguments.RangeSupport q.formation.atoms xs ∧ Check.ExprsSupport q args :=
  ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

/-- パイプの式の有限支持から、左辺の式と、右辺の書いた型引数・効果の引数・範囲の引数の有限支持を得る。 -/
theorem Check.ExprSupport.pipeFunName_inputs {q : Check.Input} {l : Expr} {f : FunName} {ts : List Ty}
    {es : List Eff} {xs : List RangeIx} (h : Check.ExprSupport q (.pipe l (.funName f ts es xs))) :
    Check.ExprSupport q l ∧ Ty.SupportList (· ∈ q.formation.atoms) ts ∧
      (∀ e ∈ es, e.Support (· ∈ q.formation.atoms)) ∧ CheckArguments.RangeSupport q.formation.atoms xs :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

namespace CheckDeclarations

private theorem require_ok_arm {path : List Nat} {reason : String} {ok : Bool}
    (h : Check.require path reason ok = .ok ()) : ok = true := by
  unfold Check.require at h
  split at h
  · assumption
  · cases h

private theorem except_bind_ok_arm {α : Type} {r : Check.Result α} {k : α → Check.Result Unit}
    (h : Except.bind r k = .ok ()) : ∃ v, r = .ok v := by
  cases r with
  | error e => cases h
  | ok v => exact ⟨v, rfl⟩

/-- 定義の検査の成功は、閉じた経路でも開いた経路でも、署名の依存列の行の条件の検査の成功を含む。 -/
theorem checkDef_rows {q : Check.Input} {path : List Nat} {d : Def} (h : checkDef q path d = .ok ()) :
    CheckAdmissible.rowsTelCheck q.formation.atoms d.neffs d.toFunDecl.tel = true := by
  by_cases hk : d.rangeParams = [] ∧ RangeClauseSource.block d.body = false
  · have hw := require_ok_arm (checkDef_ok hk.1 hk.2 h)
    simp only [Bool.and_eq_true] at hw
    exact hw.2.2.1
  · unfold checkDef at h
    generalize hv : Check.require path "proof step limit must be positive" _ = guard at h
    cases guard with
    | error err => simp only [Except.bind] at h; cases h
    | ok value =>
      have h' : CheckOpenDeclarations.checkDef q path d = .ok () := by
        simpa only [Except.bind, hk, ite_false] using h
      unfold CheckOpenDeclarations.checkDef at h'
      dsimp only at h'
      obtain ⟨v, hr⟩ := except_bind_ok_arm h'
      cases v
      have hw := require_ok_arm hr
      simp only [Bool.and_eq_true] at hw
      exact hw.2.2.1

end CheckDeclarations

private theorem bind_ok_arm {r s : Check.Result Unit} (h : (r >>= fun _ => s) = .ok ()) :
    r = .ok () ∧ s = .ok () := by
  cases r with
  | error e => cases h
  | ok u => cases u; exact ⟨rfl, h⟩

private theorem require_ok_prog {path : List Nat} {reason : String} {ok : Bool}
    (h : Check.require path reason ok = .ok ()) : ok = true := by
  unfold Check.require at h
  split at h
  · assumption
  · cases h

/-- プログラムの検査の成功（準備が恒等な場合）は、型の宣言の検査と、全ての定義の、関数の view と証明の上限を入れた
入力での定義の検査の成功を含む。 -/
theorem Program.checkProgram_parts {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ()) :
    CheckVariance.check q.formation q.D.core q.dataNames q.ctorNames = true ∧
      ∀ n d, n ∈ q.defs → p.defs n = some d → ∃ path,
        CheckDeclarations.checkDef { q with D := q.D.withView (p.functionViews n), proofSteps := q.functionSteps n }
          path d = .ok () := by
  have hp : CheckTables.checkPreparedProgram (CheckPreparation.prepare q p).input
      (CheckPreparation.prepare q p).program = .ok () := hc
  rw [hid] at hp
  unfold CheckTables.checkPreparedProgram at hp
  obtain ⟨hv, hp⟩ := bind_ok_arm hp
  obtain ⟨_, hp⟩ := bind_ok_arm hp
  obtain ⟨hdefs, _⟩ := bind_ok_arm hp
  exact ⟨require_ok_prog hv, fun n d hn hd => CheckTables.checkNamed_sound hdefs n hn d hd⟩

/-- 呼ばれる側の宣言の前提の出どころ（プログラムの検査）: 準備が恒等で、プログラムの検査が成功し、入力が健全で、一覧が
完全で、定義の支持があれば、辞書の引数が無く型パラメータが全て値の kind である定義 `f` の宣言について、本体の中の
呼出しの腕が呼ばれる側の宣言に置く前提が成り立つ。 -/
theorem Program.callArmFacts_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    {f : FunName} {d : Def} (hf : p.defs f = some d) (hdict : d.dictParams = [])
    (hv : ∀ x ∈ d.tparams, x.kind = .value) :
    (signatureTel d.names d.params d.ret d.eff).Support (· ∈ q.formation.atoms) ∧
      d.params.length ≤ d.names.length ∧
      (Ty.dependentFn (signatureTel d.names d.params d.ret d.eff)).WF d.rangeParams.length d.tparams.length 0 ∧
      (signatureTel d.names d.params d.ret d.eff).RowsIn (· < d.neffs) ∧
      (∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True)) ∧ d.ret.ReadPredsAt (fun _ _ => True) ∧
      d.ret.WF d.rangeParams.length d.tparams.length d.params.length := by
  obtain ⟨-, hdefs⟩ := Program.checkProgram_parts hid hc
  obtain ⟨path, hcd⟩ := hdefs f d (hn.defs f d hf) hf
  have hwt := CheckDeclarations.checkDef_sound ((hq.withView (p.functionViews f)).withProofSteps (q.functionSteps f))
    ⟨(hds f d hf).signature, (hds f d hf).body⟩ hn.ctorNames hcd
  have hr0 := CheckDeclarations.checkDef_rows hcd
  have hrows := (CheckAdmissible.rowsTelCheck_spec d.neffs d.toFunDecl.tel (hds f d hf).signature).mp hr0
  exact Def.callArmFacts_of_wellTyped hdict hv hwt hrows (hds f d hf).signature

/-- 構成子の表の条件の出どころ（プログラムの検査）: 準備が恒等で、プログラムの検査が成功し、入力が健全で、一覧が完全なら、
入力の型の宣言の構成子の表は、欄の型が読める条件と欄の型が型変数を持たない条件を満たし、全ての記号のモデルでデータの
移し（`DataTransport`）が成り立つ。 -/
theorem Program.consFacts_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p) :
    ConsFieldsReadable q.D.core.cons ∧ ConsFieldsNoTVar q.D.core.cons ∧
      ∀ ι, DataTransport q.D.core.cons ι q.D.core := by
  obtain ⟨hv, -⟩ := Program.checkProgram_parts hid hc
  exact ⟨ConsFieldsReadable.of_check hn.ctorNames hv, ConsFieldsNoTVar.of_check hn.ctorNames hv,
    fun _ => DataTransport.of_valid rfl (CheckVariance.check_sound hq.formation hn.dataNames hn.ctorNames hv)⟩

/-- 表の行を持つ関数の定義は、辞書の引数を持たず、型パラメータは全て値の kind である。 -/
theorem Program.reflectDefsWith_callee_def {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) :
    ∃ d, p.defs f = some d ∧ d.dictParams = [] ∧ ∀ x ∈ d.tparams, x.kind = .value := by
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  have hadm : p.reflectAdmitted U R choice f = true := by
    unfold Program.reflectDefRow? at hrow
    split at hrow
    · cases hrow
    · rename_i h; simpa using h
  obtain ⟨d, hd, -⟩ := Program.reflectDefRow?_sig hrow
  obtain ⟨-, hdict, -⟩ := Program.reflectAdmitted_def_ok hadm hd
  exact ⟨d, hd, hdict, Program.reflectDefsWith_tparams_value hl hd⟩

/-- プログラムの宣言の表の関数の検索は、定義のある名前で、その定義の宣言を返す。 -/
theorem Program.declarations_funs_of_defs {p : Program} {g : FunName} {d : Def} (hd : p.defs g = some d) :
    p.declarations.funs g = some d.toFunDecl := by
  simp [Program.declarations, Program.declarationsFor, Program.lookupFun, hd]

/-- 呼ばれる側の宣言の事実の出どころ（表の行を持つ呼ばれる側）: 準備が恒等で、プログラムの検査が成功し、入力が健全で、
一覧が完全で、定義の支持があり、入力の宣言の表がプログラムの宣言の表を含めば、表の行を持つ関数 `f` の入力の宣言は、
辞書の引数を持たず、本体の中の呼出しの腕が呼ばれる側の宣言に置く前提を満たす。 -/
theorem Program.calleeFacts_of_checkProgram {q : Check.Input} {p : Program}
    (hid : CheckPreparation.prepare q p = ⟨q, p⟩) (hc : CheckTables.checkProgram q p = .ok ())
    (hq : q.Sound) (hn : CheckTables.NamesComplete q p)
    (hds : ∀ n d, p.defs n = some d → CheckDeclarations.DefSupport q d)
    (hext : CheckTables.Extends q.D p.declarations) {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {f : FunName} {r : LogicDef}
    (hl : (p.reflectDefsWith formation guideOf U R choice).lookup f = some r) {fd : FunDecl}
    (hfd : q.D.funs f = some fd) :
    fd.dictParams = [] ∧ fd.params.length ≤ fd.names.length ∧
      (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length fd.tparams.length 0 ∧
      (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs) ∧
      (∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True)) ∧ fd.ret.ReadPredsAt (fun _ _ => True) ∧
      fd.ret.WF fd.rangeParams.length fd.tparams.length fd.params.length := by
  obtain ⟨d, hd, hdict, hv⟩ := Program.reflectDefsWith_callee_def hl
  have h1 := hext.1 f d.toFunDecl (Program.declarations_funs_of_defs hd)
  rw [hfd] at h1
  cases h1
  exact ⟨hdict, (Program.callArmFacts_of_checkProgram hid hc hq hn hds hd hdict hv).2⟩

/-- 本体の中の呼出しの腕（前提の出どころをまとめた形）: `Expr.MathMeaningAtIn.callReflect_inBody_ofDecl` の、呼ばれる側の
依存列の有限支持・書いた型引数と効果と範囲の引数と引数の式の有限支持・呼ばれる側の宣言の前提・構成子の表の条件を、
検査の入力の健全性（`hq`）、呼出しの式の有限支持（`hsup`）、呼ばれる側の宣言の事実（`hfacts`。
`Program.callArmFacts_of_checkProgram` の結論と辞書の引数が無いこと）、構成子の表の事実（`hcf`。
`Program.consFacts_of_checkProgram` の結論）から出す形。依存列の整形式の型変数の数は宣言の型パラメータの数である。 -/
theorem Expr.MathMeaningAtIn.callReflect_inBody_ofFacts {cons : ConName → Option ConDecl}
    {formation formation' : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {prog : Program}
    {U : ReflectUniverse} {Rd : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    {ι : SymbolModel} (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    {η : ObservationEnvModel} (hη0 : η = ObservationEnvModel.ofArgs osB)
    {ts : List Ty} {E : ReflectTermEnv} (hE : E.sigOf = prog.reflectCallSig)
    {Renv : ReflectEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {q : Check.Input} {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx}
    {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position} {fd : FunDecl} {nv' : Nat}
    (huse : f ∈ dd.body.reflectUses.funs)
    (hr : q.reading = .math)
    (hcf : ConsFieldsReadable q.D.core.cons ∧ ConsFieldsNoTVar q.D.core.cons ∧ ∀ ι, DataTransport q.D.core.cons ι q.D.core)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hagree : ReflectInputsAgree q (prog.reflectBodyEnv formation' U fB) E Renv)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd)
    (hq : q.Sound) (hsup : Check.ExprSupport q (.call (.funName f ts' es xs) labels positions args))
    (hfacts : fd.dictParams = [] ∧ fd.params.length ≤ fd.names.length ∧
      (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length fd.tparams.length 0 ∧
      (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs) ∧
      (∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True)) ∧ fd.ret.ReadPredsAt (fun _ _ => True) ∧
      fd.ret.WF fd.rangeParams.length fd.tparams.length fd.params.length)
    (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true) (hL : E.MathLocals ι η ηΓ Γ)
    (hQL : E.LocalsCallsAll ι η (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) path)
    (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hcq : cons = q.D.core.cons)
    (hlv : ∀ e ∈ args.reflectList, ∀ v, e.argValueOf? = some v → v.LocalsIn Γ)
    (ih : ∀ e ∈ args.reflectList, e.argValueOf? = none →
      Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
        (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
        e q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig)
    (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply)
    (hts : ts = tsB) (hCd : C = dd.tparams) :
    Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      (.call (.funName f ts' es xs) labels positions args) q rows Δ C Γ Φ R p E path ηΓ := by
  obtain ⟨hcr, hcn, hcd⟩ := hcf
  obtain ⟨hdict, hnl, hw, hrw, hps, hf, hretw⟩ := hfacts
  obtain ⟨has, hesp, hxs, hes⟩ := Check.ExprSupport.callFunName_inputs hsup
  subst hcq
  exact Expr.MathMeaningAtIn.callReflect_inBody_ofDecl hLt hdB hdd hdec hev hlB hwB hoB hargsB hrefsB IH hι hη0 hE huse
    hr (hcd ι) hcn hcr hpar hagree hctx hfd (Check.Input.Sound.funs_signatureTel_support hq hfd hdict) has hasw hesp hxs
    hnl hw (Nat.le_refl _) hrw hps hη hΦ hL hQL hp rfl hq.formation hes hlv ih hsig hwf hd hap hts hCd hf hretw


set_option maxHeartbeats 4000000 in
/-- 本体の中のパイプの腕（右辺が `@reflect` の関数の名前。前提の出どころをまとめた形）: `Expr.MathMeaningAtIn.pipeReflect` の、
宣言の対応・表の行の作り方・本体の関数の行の前提と帰納法の仮定から出せる前提を、`Expr.MathMeaningAtIn.callReflect_inBody`・
`Expr.MathMeaningAtIn.callReflect_inBody_ofDecl` と同じく出し、呼ばれる側の依存列と書いた引数の有限支持・宣言の前提・
構成子の表の条件を `Expr.MathMeaningAtIn.callReflect_inBody_ofFacts` と同じく出す形。 -/
theorem Expr.MathMeaningAtIn.pipeReflect_inBody_ofFacts {cons : ConName → Option ConDecl}
    {formation formation' : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {prog : Program}
    {U : ReflectUniverse} {Rd : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    {ι : SymbolModel} (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    {η : ObservationEnvModel} (hη0 : η = ObservationEnvModel.ofArgs osB)
    {ts : List Ty} {E : ReflectTermEnv} (hE : E.sigOf = prog.reflectCallSig)
    {Renv : ReflectEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {fd : FunDecl} {nv' : Nat}
    (huse : f ∈ dd.body.reflectUses.funs)
    (hr : q.reading = .math)
    (hcf : ConsFieldsReadable q.D.core.cons ∧ ConsFieldsNoTVar q.D.core.cons ∧ ∀ ι, DataTransport q.D.core.cons ι q.D.core)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hagree : ReflectInputsAgree q (prog.reflectBodyEnv formation' U fB) E Renv)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd) (hq : q.Sound)
    (hsup : Check.ExprSupport q (.pipe l (.funName f ts' es xs)))
    (hfacts : fd.dictParams = [] ∧ fd.params.length ≤ fd.names.length ∧
      (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length fd.tparams.length 0 ∧
      (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs) ∧
      (∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True)) ∧ fd.ret.ReadPredsAt (fun _ _ => True) ∧
      fd.ret.WF fd.rangeParams.length fd.tparams.length fd.params.length)
    (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hQL : E.LocalsCallsAll ι η (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) path)
    (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hcq : cons = q.D.core.cons)
    (ihl : Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      l q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig)
    (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply)
    (hts : ts = tsB) (hCd : C = dd.tparams) :
    Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      (.pipe l (.funName f ts' es xs)) q rows Δ C Γ Φ R p E path ηΓ := by
  obtain ⟨-, has, hesp, hxs⟩ := Check.ExprSupport.pipeFunName_inputs hsup
  obtain ⟨hcr, hcn, hcd⟩ := hcf
  obtain ⟨hdict, hnl, hw, hrw, hps, hf, hretw⟩ := hfacts
  subst hcq hLt
  obtain ⟨fd', hfd', htp, hpp, hdret, harg⟩ := Program.reflectDefsWith_declAgree hagree.decls hE hsig hd
  rw [hfd] at hfd'
  cases hfd'
  obtain ⟨fd'', hfd'', -, hsp, hsr⟩ := hagree.decls.sigs f sig hsig
  rw [hfd] at hfd''
  cases hfd''
  have hnaR : d.ret.NoTopApp := by
    rw [hdret, Ty.noTopApp_eraseRanges, hsr]
    exact hagree.noTopApp.1 f sig hsig
  have hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < fd.tparams.length := by
    intro i hs
    rw [hdret, Ty.reflectSlot_eraseRanges] at hs
    have hwT : Tel.WF fd.rangeParams.length fd.tparams.length 0 (signatureTel fd.names fd.params fd.ret fd.eff) := by
      simpa only [Ty.WF] using hw
    obtain ⟨k, hk⟩ := Tel.result_wf_exists _ hwT
    rw [Tel.result_signatureTel] at hk
    exact Ty.lt_of_reflectSlot_tvar _ hk hs
  have hrr : d.ret.ReadPredsAt (fun _ _ => True) := by
    rw [hdret]
    exact Ty.readPredsAt_eraseRanges_true hf
  have hLc : E.LocalsCallsAll ι η ((prog.reflectDefsWith formation guideOf U Rd choice).CallCovered dB ι η) path :=
    fun hpp' x hx t ht => Term.CallsAll.mono₂ (fun _ _ _ h _ => h.2) t (hQL hpp' x hx t ht) (hQL hpp' x hx t ht)
  refine Expr.MathMeaningAtIn.pipeReflect hr (hcd ι) hcn hcr hpar hctx hfd
    (Check.Input.Sound.funs_signatureTel_support hq hfd hdict) has hasw hesp hxs hnl hw (Nat.le_refl _) hrw hps hη hΦ ihl
    hsig hsp.symm hsr.symm hwf hd hap hpp hdret harg htp
    (Program.reflectDefsWith_params_noTopApp hagree.decls hE hsig hd hfd) hnaR hptR
    (by rw [hCd]; exact Program.reflectDefsWith_tparams_value hdB hdd)
    (fun hτN _ _ => by rw [Ty.typeArgSorts_closeValues, Ty.typeArgSorts_eraseRanges, hι, hts, reflectInstSig_resolvedTypeArgs_subst _ _ _ _ _ hτN])
    hf hrr (fun _ _ h1 h2 => ⟨h1, h2⟩) (nr := 0) (by rw [hdret]; exact Ty.wf_eraseRanges _ hretw)
    (fun g₀ o₀ ho₀ hobs => Expr.reflectCases?_callCovered_of_obligationsIn hdB hE hLc ho₀ hobs hp) ?_
    (fun _ _ h => by rw [hdret] at h; exact (MathMeaning.subst_eraseRanges_iff hcr _ _ _).mp h)
  subst hι hη0
  exact LogicDefs.resultHoldsAt_of_callCovered hdec hev hdB hlB hwB hoB hargsB hrefsB IH hd
    (Program.reflectDefsWith_component_le_of_body hdB hd hdd huse)

set_option maxHeartbeats 4000000 in
/-- 本体の中のパイプの腕（右辺が `@reflect` の関数の呼出し。前提の出どころをまとめた形）: `Expr.MathMeaningAtIn.pipeCallReflect` の
前提を `Expr.MathMeaningAtIn.pipeReflect_inBody_ofFacts` と同じく出す形。 -/
theorem Expr.MathMeaningAtIn.pipeCallReflect_inBody_ofFacts {cons : ConName → Option ConDecl}
    {formation formation' : CheckFormation.Input} {guideOf : FunName → Option Check.Guide} {prog : Program}
    {U : ReflectUniverse} {Rd : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {L : LogicDefs} (hLt : L = prog.reflectDefsWith formation guideOf U Rd choice)
    {fB : FunName} {dB : LogicDef} {dd : Def} (hdB : L.lookup fB = some dB) (hdd : prog.defs fB = some dd)
    (hdec : L.ObligationsDecrease cons) (hev : L.EvalGuardOk)
    {tsB : List Ty} {osB : List (Option Observation)} (hlB : tsB.length = dB.tparams)
    (hwB : ∀ t ∈ tsB, t.WF 0 0 0) (hoB : ∀ t ∈ tsB, t.Ordinary)
    (hargsB : MathArgs cons (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (dB.params.map (·.subst tsB [])) osB)
    (hrefsB : ∀ p ∈ dB.argumentRefinements,
      p.interpret (L.standardModel.withTypeArgs (Ty.typeArgSorts tsB)) (ObservationEnvModel.ofArgs osB) = true)
    (IH : ∀ g ts' os', RankLt (L.fuelRank g (Ty.typeArgSorts ts') os') (L.fuelRank fB (Ty.typeArgSorts tsB) osB) →
      (L.ArgsPre cons L.standardModel g ts' os' → ∃ N o, L.evalFuel N g (Ty.typeArgSorts ts') os' = some o) ∧
        L.ResultHoldsAt cons L.standardModel g ts' os')
    {ι : SymbolModel} (hι : ι = L.standardModel.withTypeArgs (Ty.typeArgSorts tsB))
    {η : ObservationEnvModel} (hη0 : η = ObservationEnvModel.ofArgs osB)
    {ts : List Ty} {E : ReflectTermEnv} (hE : E.sigOf = prog.reflectCallSig)
    {Renv : ReflectEnv} {path : List Pred}
    {f : FunName} {ts' : List Ty} {es : List Eff} {xs : List RangeIx} {l : Expr} {labels : List (Option String)}
    {positions : List Nat} {args : Exprs} {q : Check.Input}
    {rows : List Bool} {Δ : BuilderCtx} {C : TypeCtx} {Γ : Ctx} {Φ : List Pred} {R : Option Ty} {p : Position}
    {fd : FunDecl} {nv' : Nat}
    (huse : f ∈ dd.body.reflectUses.funs)
    (hr : q.reading = .math)
    (hcf : ConsFieldsReadable q.D.core.cons ∧ ConsFieldsNoTVar q.D.core.cons ∧ ∀ ι, DataTransport q.D.core.cons ι q.D.core)
    (hpar : ∀ τs os, ι.apply (.param 0) τs os = none)
    (hagree : ReflectInputsAgree q (prog.reflectBodyEnv formation' U fB) E Renv)
    (hctx : CheckFormation.CtxSupport q.formation.atoms Γ)
    (hfd : q.D.funs f = some fd) (hq : q.Sound)
    (hsup : Check.ExprSupport q (.pipe l (.call (.funName f ts' es xs) labels positions args)))
    (hfacts : fd.dictParams = [] ∧ fd.params.length ≤ fd.names.length ∧
      (Ty.dependentFn (signatureTel fd.names fd.params fd.ret fd.eff)).WF fd.rangeParams.length fd.tparams.length 0 ∧
      (signatureTel fd.names fd.params fd.ret fd.eff).RowsIn (· < fd.neffs) ∧
      (∀ a ∈ fd.params, a.ReadPredsAt (fun _ _ => True)) ∧ fd.ret.ReadPredsAt (fun _ _ => True) ∧
      fd.ret.WF fd.rangeParams.length fd.tparams.length fd.params.length)
    (hasw : ∀ a ∈ ts', ((a.subst ts []).eraseRanges).WF 0 0 nv')
    {ηΓ : ObservationEnvModel} (hη : ObservationEnvModel.MathCtxSubst cons ι ts ηΓ Γ)
    (hΦ : ∀ x ∈ Φ, x.interpret ι ηΓ = true)
    (hQL : E.LocalsCallsAll ι η (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) path)
    (hp : ∀ x ∈ path, x.interpret ι η = true)
    (hcq : cons = q.D.core.cons)
    (ihl : Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      l q rows Δ C Γ Φ R .other E path ηΓ)
    (ih : ∀ e ∈ args.reflectList, Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      e q rows Δ C Γ Φ R .other E path ηΓ)
    {sig : ReflectCallSig} (hsig : E.sigOf f = some sig)
    (hwf : LogicDefs.reflectWellFormedOk L = true) {d : LogicDef} (hd : L.lookup f = some d)
    (hap : ι.apply = L.standardModel.apply)
    (hts : ts = tsB) (hCd : C = dd.tparams) :
    Expr.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ dB.obligations) cons ι ts η
      (fun g s a => L.CallArgsPre cons ι η g s a ∧ L.CallCovered dB ι η g s a) (prog.reflectBodyEnv formation' U fB)
      (.pipe l (.call (.funName f ts' es xs) labels positions args)) q rows Δ C Γ Φ R p E path ηΓ := by
  have has : Ty.SupportList (· ∈ q.formation.atoms) ts' := hsup.2.1.1
  have hesp : ∀ e ∈ es, e.Support (· ∈ q.formation.atoms) := hsup.2.1.2.1
  have hxs : CheckArguments.RangeSupport q.formation.atoms xs := hsup.2.1.2.2
  obtain ⟨hcr, hcn, hcd⟩ := hcf
  obtain ⟨hdict, hnl, hw, hrw, hps, hf, hretw⟩ := hfacts
  subst hcq hLt
  obtain ⟨fd', hfd', htp, hpp, hdret, harg⟩ := Program.reflectDefsWith_declAgree hagree.decls hE hsig hd
  rw [hfd] at hfd'
  cases hfd'
  obtain ⟨fd'', hfd'', -, hsp, hsr⟩ := hagree.decls.sigs f sig hsig
  rw [hfd] at hfd''
  cases hfd''
  have hnaR : d.ret.NoTopApp := by
    rw [hdret, Ty.noTopApp_eraseRanges, hsr]
    exact hagree.noTopApp.1 f sig hsig
  have hptR : ∀ i, d.ret.reflectSlot = .tvar i → i < fd.tparams.length := by
    intro i hs
    rw [hdret, Ty.reflectSlot_eraseRanges] at hs
    have hwT : Tel.WF fd.rangeParams.length fd.tparams.length 0 (signatureTel fd.names fd.params fd.ret fd.eff) := by
      simpa only [Ty.WF] using hw
    obtain ⟨k, hk⟩ := Tel.result_wf_exists _ hwT
    rw [Tel.result_signatureTel] at hk
    exact Ty.lt_of_reflectSlot_tvar _ hk hs
  have hrr : d.ret.ReadPredsAt (fun _ _ => True) := by
    rw [hdret]
    exact Ty.readPredsAt_eraseRanges_true hf
  have hLc : E.LocalsCallsAll ι η ((prog.reflectDefsWith formation guideOf U Rd choice).CallCovered dB ι η) path :=
    fun hpp' x hx t ht => Term.CallsAll.mono₂ (fun _ _ _ h _ => h.2) t (hQL hpp' x hx t ht) (hQL hpp' x hx t ht)
  refine Expr.MathMeaningAtIn.pipeCallReflect hr (hcd ι) hcn hcr hpar hctx hfd
    (Check.Input.Sound.funs_signatureTel_support hq hfd hdict) has hasw hesp hxs hnl hw (Nat.le_refl _) hrw hps hη hΦ ihl
    ih hsig hsp.symm hsr.symm hwf hd hap hpp hdret harg htp
    (Program.reflectDefsWith_params_noTopApp hagree.decls hE hsig hd hfd) hnaR hptR
    (by rw [hCd]; exact Program.reflectDefsWith_tparams_value hdB hdd)
    (fun hτN _ _ => by rw [Ty.typeArgSorts_closeValues, Ty.typeArgSorts_eraseRanges, hι, hts, reflectInstSig_resolvedTypeArgs_subst _ _ _ _ _ hτN])
    hf hrr (fun _ _ h1 h2 => ⟨h1, h2⟩) (nr := 0) (by rw [hdret]; exact Ty.wf_eraseRanges _ hretw)
    (fun g₀ o₀ ho₀ hobs => Expr.reflectCases?_callCovered_of_obligationsIn hdB hE hLc ho₀ hobs hp) ?_
    (fun _ _ h => by rw [hdret] at h; exact (MathMeaning.subst_eraseRanges_iff hcr _ _ _).mp h)
  subst hι hη0
  exact LogicDefs.resultHoldsAt_of_callCovered hdec hev hdB hlB hwB hoB hargsB hrefsB IH hd
    (Program.reflectDefsWith_component_le_of_body hdB hd hdd huse)

/-! ## 本体の入口

本体の帰納法の入口の文脈（`Def.ReflectRechecked`）は、仮引数の型を順に足した文脈である。表の行を持つ関数の仮引数は
観測を持つので、引数の文脈の写しの局所の列は、引数の環境で値を読む（`ReflectTermEnv.MathLocals`）。 -/

/-- 名前の数が仮引数の数以上のとき、署名の依存列の末尾の文脈は、仮引数の型を順に足した文脈で、事実の列は空、結果の型と
効果は署名の型と効果である。 -/
theorem telBodyEnd_signatureTel_nil (r : Ty) (e : Eff) :
    (ns : List String) → (ps : List Ty) → (Γ : Ctx) → ps.length ≤ ns.length →
      telBodyEnd Γ [] (signatureTel ns ps r e) = (ps.foldl Ctx.extend Γ, [], r, e)
  | ns, [], Γ, _ => by cases ns <;> rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: ns, p :: ps, Γ, h => by
    simp only [signatureTel, telBodyEnd, List.map_nil, List.foldl_cons]
    exact telBodyEnd_signatureTel_nil r e ns ps (Γ.extend p) (by simpa using h)

/-- 仮引数の型を順に足した文脈の各位置の型の `reflectSlot` は、仮引数の列を逆にした列の各位置の型の `reflectSlot` である。 -/
theorem Ctx.foldl_extend_slots (ps : List Ty) :
    (ps.foldl Ctx.extend []).map (Option.map Ty.reflectSlot) = ps.reverse.map (fun a => some a.reflectSlot) := by
  have h := telBodyEnd_signatureTel_slots (.base .unit) Eff.empty ps (List.replicate ps.length "") [] [] (by simp)
  rw [telBodyEnd_signatureTel_nil _ _ _ _ _ (by simp)] at h
  simpa using h

/-- 辞書の引数を持たず、名前の数が仮引数の数以上の定義の本体の再検査は、仮引数の型を順に足した文脈、空の事実の列、
宣言の結果の型と効果での検査である。 -/
theorem Def.ReflectRechecked.checkBlockAt_foldl {q : Check.Input} {path : List Nat} {d : Def} {g : Check.Guide}
    (hd : d.dictParams = []) (hn : d.params.length ≤ d.names.length) (h : Def.ReflectRechecked q path d g) :
    Check.checkBlockAt (CheckDeclarations.definitionInput q d) (CheckAdmissible.telQ d.neffs d.toFunDecl.tel) [] d.tparams
      (d.params.foldl Ctx.extend []) [] (some d.ret) .tail (path ++ [1]) d.body d.ret d.eff g = true := by
  have he : telBodyEnd [] [] d.toFunDecl.tel = (d.params.foldl Ctx.extend [], [], d.ret, d.eff) := by
    rw [Def.tel_of_noDicts hd]
    exact telBodyEnd_signatureTel_nil _ _ _ _ _ hn
  unfold Def.ReflectRechecked at h
  rw [he] at h
  exact h

/-- 写しの定義の表の行を持つ関数は、辞書の引数を持たず、仮引数の型は観測を持つ（`reflectSlot` が `.unobserved` でない）。 -/
theorem Program.reflectDefRow?_signature {formation : CheckFormation.Input} {guideOf : FunName → Option Check.Guide}
    {p : Program} {U : ReflectUniverse} {R : ReflectEnv} {choice : FunName → Option DefaultMeasureChoice}
    {f : FunName} {r : LogicDef} (h : p.reflectDefRow? formation guideOf U R choice f = some r) {dd : Def}
    (hd : p.defs f = some dd) :
    dd.dictParams = [] ∧ ∀ a ∈ dd.params, a.reflectSlot ≠ .unobserved := by
  unfold Program.reflectDefRow? at h
  split at h
  · cases h
  · rename_i hadm
    have ha : p.reflectAdmitted U R choice f = true := by simpa using hadm
    unfold Program.reflectAdmitted at ha
    rw [hd] at ha
    simp only [Bool.and_eq_true] at ha
    have hok := ha.1.1.1.2
    simp only [Def.reflectOk, FunDecl.reflectSignatureOk, Bool.and_eq_true] at hok
    refine ⟨by simpa using hok.1.1.1.1.2, fun a ha' => ?_⟩
    have hall := List.all_eq_true.mp hok.1.1.2 a ha'
    simpa using hall

/-- 引数の文脈の写しの環境の局所の列は、仮引数が観測を持つなら、仮引数の型を順に足した文脈の値を引数の環境で読む。 -/
theorem Program.reflectTermEnv_mathLocals (p : Program) (d : Def)
    (hobs : ∀ a ∈ d.params, a.reflectSlot ≠ .unobserved) (ι : SymbolModel) (η : ObservationEnvModel) :
    (p.reflectTermEnv d).MathLocals ι η η (d.params.foldl Ctx.extend []) := by
  intro i a hi
  have h1 : ((d.params.foldl Ctx.extend []).map (Option.map Ty.reflectSlot))[i]? = some (some a.reflectSlot) := by
    simp [List.getElem?_map, hi]
  rw [Ctx.foldl_extend_slots] at h1
  simp only [List.getElem?_map, Option.map_eq_some_iff, Option.some.injEq] at h1
  obtain ⟨b, hb, hba⟩ := h1
  have hlt : i < d.params.length := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    simpa using this
  have hbm : b ∈ d.params := List.mem_reverse.mp (List.mem_of_getElem? hb)
  have hz : ((List.range d.params.length).zip d.params.reverse)[i]? = some (i, b) :=
    List.getElem?_zip_eq_some.mpr ⟨by simp [hlt], hb⟩
  refine ⟨(some (.var i), b), ?_, hba, rfl⟩
  simp only [Program.reflectTermEnv, Program.reflectTermDecls, ReflectTermEnv.paramLocals, List.getElem?_map, hz,
    Option.map_some]
  simp [hobs b hbm]

/-- 本体の意味の閉じた経路の入口: 定義の表の各行で、本体の再検査（`Def.ReflectRechecked`）が通り、結果の型と案内が
有限支持で、案内で写しが網羅され、入口の文脈（仮引数の型を順に足した文脈を、型引数を代入して引数の環境で読む）で本体の
ブロックの言明が成り立てば、表の本体の意味が成り立つ。ブロックの言明の呼出しの条件は、呼ばれる側の前提と同じ成分の
呼出しの対応の連言で、義務の条件は行の停止の義務の列にあることである。範囲の仮引数を持つか本体が範囲の節を持つ定義は、
開いた経路（`Def.ReflectRecheckedOpen`）で再検査するので、この入口の前提 `hentry` を満たさない。 -/
theorem Program.reflectDefsWith_bodyMeaning_of_entry {formation : CheckFormation.Input}
    {guideOf : FunName → Option Check.Guide} {p : Program} {U : ReflectUniverse} {R : ReflectEnv}
    {choice : FunName → Option DefaultMeasureChoice} {cons : ConName → Option ConDecl}
    (hread : ConsFieldsReadable cons)
    (hentry : ∀ f r dd g, (p.reflectDefsWith formation guideOf U R choice).lookup f = some r → p.defs f = some dd →
      guideOf f = some g → ∃ (q : Check.Input) (path : List Nat), Def.ReflectRechecked q path dd g ∧
        dd.params.length ≤ dd.names.length ∧
        dd.ret.Support (· ∈ (CheckDeclarations.definitionInput q dd).formation.atoms) ∧
        g.Support (CheckDeclarations.definitionInput q dd).formation.atoms ∧
        dd.body.reflectCoveredWith (CheckDeclarations.definitionInput q dd) g = true)
    (hblock : ∀ f ts os r dd g q path, (p.reflectDefsWith formation guideOf U R choice).lookup f = some r →
      p.defs f = some dd → guideOf f = some g → Def.ReflectRechecked q path dd g →
      ts.length = r.tparams → (∀ t ∈ ts, t.WF 0 0 0) → (∀ t ∈ ts, t.Ordinary) →
      MathArgs cons ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (r.params.map (·.subst ts [])) os →
      (∀ x ∈ r.argumentRefinements,
        x.interpret ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
          (ObservationEnvModel.ofArgs os) = true) →
      (∀ g' ts' os', RankLt ((p.reflectDefsWith formation guideOf U R choice).fuelRank g' (Ty.typeArgSorts ts') os')
          ((p.reflectDefsWith formation guideOf U R choice).fuelRank f (Ty.typeArgSorts ts) os) →
        ((p.reflectDefsWith formation guideOf U R choice).ArgsPre cons
            (p.reflectDefsWith formation guideOf U R choice).standardModel g' ts' os' →
          ∃ N o, (p.reflectDefsWith formation guideOf U R choice).evalFuel N g' (Ty.typeArgSorts ts') os' = some o) ∧
        (p.reflectDefsWith formation guideOf U R choice).ResultHoldsAt cons
          (p.reflectDefsWith formation guideOf U R choice).standardModel g' ts' os') →
      ObservationEnvModel.MathCtxSubst cons
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      (p.reflectTermEnv dd).MathLocals
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
        (ObservationEnvModel.ofArgs os) (ObservationEnvModel.ofArgs os) (dd.params.foldl Ctx.extend []) →
      Block.MathMeaningAtIn (fun ob => ob.eraseRanges ∈ r.obligations) cons
        ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts)) ts
        (ObservationEnvModel.ofArgs os)
        (fun g' s a =>
          (p.reflectDefsWith formation guideOf U R choice).CallArgsPre cons
            ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a ∧
          (p.reflectDefsWith formation guideOf U R choice).CallCovered r
            ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
            (ObservationEnvModel.ofArgs os) g' s a)
        (p.reflectBodyEnv formation U f) dd.body (CheckDeclarations.definitionInput q dd)
        (CheckAdmissible.telQ dd.neffs dd.toFunDecl.tel) [] dd.tparams (dd.params.foldl Ctx.extend []) [] (some dd.ret) .tail
        (p.reflectTermEnv dd) [] (ObservationEnvModel.ofArgs os)) :
    (p.reflectDefsWith formation guideOf U R choice).BodyMeaning cons := by
  apply Program.reflectDefsWith_bodyMeaning_of_cases
  intro f ts os r hl hlen hw ho hargs hrefs IH dd g o hd hg hoc
  obtain ⟨q, path, hre, hnl, hsr, hsg, hcov⟩ := hentry f r dd g hl hd hg
  obtain ⟨-, hrow⟩ := Program.reflectDefsWith_lookup_component hl
  obtain ⟨dd', g', o', out, hd', hg', hoc', hobs, -, hob⟩ := Program.reflectDefRow?_body hrow
  rw [hd] at hd'
  cases hd'
  rw [hg] at hg'
  cases hg'
  rw [hoc] at hoc'
  cases hoc'
  obtain ⟨d0, -, -, hd0, -, -, -, hpr, hrr, -⟩ := Program.reflectDefRow?_types hrow
  rw [hd] at hd0
  cases hd0
  obtain ⟨hdict, hobsd⟩ := Program.reflectDefRow?_signature hrow hd
  have hη := ObservationEnvModel.MathCtxSubst.ofArgs_eraseRanges hread hw (ps := dd.params)
    (by rw [← hpr]; exact hargs)
  have hL := Program.reflectTermEnv_mathLocals p dd hobsd
    ((p.reflectDefsWith formation guideOf U R choice).standardModel.withTypeArgs (Ty.typeArgSorts ts))
    (ObservationEnvModel.ofArgs os)
  have hB := hblock f ts os r dd g q path hl hd hg hre hlen hw ho hargs hrefs IH hη hL
  have hm := hB (path ++ [1]) g dd.ret dd.eff o hsr hsg (Def.ReflectRechecked.checkBlockAt_foldl hdict hnl hre) hoc
    (fun ob hob' => by
      rw [hob, ReflectSlotOut.observed?_obligations hobs]
      exact List.mem_map.mpr ⟨ob, hob', rfl⟩)
    hcov
  rw [hrr]
  exact (hm.mono_calls (fun _ _ _ h => h.1)).mono (fun v h => (MathMeaning.subst_eraseRanges_iff hread _ _ _).mpr h)

end Benitoite.Release.Refinement.Surface
