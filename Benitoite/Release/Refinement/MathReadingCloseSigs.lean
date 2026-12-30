import Benitoite.Release.Refinement.MathReadingCallResult
import Benitoite.Release.Refinement.Surface.ReflectBody

/-!
# 呼出しの型引数の証人の、篩の記号の署名を閉じる写し

呼出しの型引数は、呼ぶ側の型変数を署名に持つ記号の適用を篩に持ちうる（`id[Integer{v | [g[S](x: s)] == [s]}]`）。
型の代入は篩の記号の署名の型変数を代入しないので、閉じた型引数の証人の篩を呼ばれる側の型引数の割当で読むと、署名の
`S` が呼ばれる側の型変数の sort で読まれる。そこで証人の篩の署名を、呼ぶ側の記号の意味 `ι` で閉じる
（`Ty.closeSigs`。署名の結果と型引数の位置を `ι` の sort で固定の位置に替える `SymbolSig.closeWith` を全ての篩に
当てる）。閉じた型の意味は、`ι` で読む限り元の型の意味と同じで（`MathMeaning.closeSigs_iff`）、どの割当で読んでも
同じである（篩の述語が署名の型変数を持たない族 `Ty.AllPredsNoTVar` に入る）。

- `Ty.closeSigs`・`Ty.sort?_closeSigs`・`Ty.closeSigs_predsNoTVar`。
- `MathMeaning.closeSigs_iff`: 同じ代入の環境で二つの写しを比べる `MathMeaning.rawBind_same_iff` から。
- 証人（局所の値を閉じた型 `Ty.closeValues`）の版: 閉じた型は関数の型を持たない（`Ty.closeRefinements` が固定の
  代わりの型に替える）ので、篩の写しが整形式を保つ（`Ty.closeSigs_closeValues_wf`）。
- `MathMeaning.subst_closeSigs_iff`: 証人の列の全てを閉じても、代入した型の意味は同じである。
- `LogicDef.declSigsClosed_facts`: 行の判定 `LogicDef.declSigsClosed?` から、行の仮引数と結果の型が族に入り、引数の
  篩が署名の型変数を持たないこと。`LogicDefs.declSigsClosed_of_lookup` は表の構文の整形式から読む形である。
- 割当の橋（`LogicDefs.argsPre_closeSigs_of`・`LogicDefs.ResultHoldsAt.closeSigs_math_of`）: 呼ぶ側の記号の意味で読む
  引数の意味から、閉じた証人の列での呼ばれる側の前提を作り、`ResultHoldsAt` の結論を呼ぶ側の記号の意味の読みへ戻す。
  行の判定を受ける。表の構文の整形式から読む形は `LogicDefs.argsPre_closeSigs`・`LogicDefs.ResultHoldsAt.closeSigs_math`。

どれも、`@reflect` の関数の呼出しの腕にはまだつないでいない。
-/
namespace Benitoite.Release.Refinement

/-! ## 写しの定義と一般の性質 -/

/-- 型の中の全ての篩の述語の記号の適用の署名を、記号の意味 `ι` で閉じる。 -/
def Ty.closeSigs (ι : SymbolModel) (a : Ty) : Ty := a.mapPreds (Pred.mapSigs (SymbolSig.closeWith ι))

theorem Pred.mapsConjuncts_mapSigs (F : SymbolSig → SymbolSig) : Pred.MapsConjuncts (Pred.mapSigs F) :=
  fun p => Pred.conjuncts_mapSigs F p

/-- 篩の写しは sort を変えない。 -/
theorem Ty.sort?_mapPreds (F : Pred → Pred) : (a : Ty) → (a.mapPreds F).sort? = a.sort?
  | .refined a _ => by simp only [Ty.mapPreds, Ty.sort?]; exact Ty.sort?_mapPreds F a
  | .base b => by cases b <;> rfl
  | .opaque .. | .data .. | .external .. | .tapp .. | .list _ | .set _ | .reference _ | .lazy _ | .dict .. | .map ..
  | .fn .. | .cont .. | .dependentFn _ | .tvar _ | .bytes | .ctor _ | .scoped .. | .pathBases | .scopePattern _ => rfl

theorem Ty.sort?_closeSigs (ι : SymbolModel) (a : Ty) : (a.closeSigs ι).sort? = a.sort? := Ty.sort?_mapPreds _ a

theorem Ty.typeArgSorts_closeSigs (ι : SymbolModel) (ts : List Ty) :
    Ty.typeArgSorts (ts.map (Ty.closeSigs ι)) = Ty.typeArgSorts ts := by
  simp only [Ty.typeArgSorts, List.map_map]
  exact List.map_congr_left fun a _ => Ty.sort?_closeSigs ι a

/-- 篩の写しは、核の型が継続の型でないことを保つ。 -/
theorem Ty.notContCore_mapPreds (F : Pred → Pred) : (a : Ty) → a.NotContCore → (a.mapPreds F).NotContCore
  | .refined a _, h => by
    intro b t e he
    simp only [Ty.mapPreds, Ty.core] at he
    exact Ty.notContCore_mapPreds F a (fun b t e h' => h b t e (by simpa [Ty.core] using h')) b t e he
  | .cont b t e, h => absurd rfl (h b t e)
  | .base _, _ | .opaque .., _ | .data .., _ | .external .., _ | .tapp .., _ | .list _, _ | .set _, _
  | .reference _, _ | .lazy _, _ | .dict .., _ | .map .., _ | .fn .., _ | .dependentFn _, _ | .tvar _, _
  | .bytes, _ | .ctor _, _ | .scoped .., _ | .pathBases, _ | .scopePattern _, _ => by
    intro b t e he; simp [Ty.mapPreds, Ty.core] at he

theorem Ty.closeSigs_ordinary (ι : SymbolModel) {a : Ty} (h : a.Ordinary) : (a.closeSigs ι).Ordinary :=
  Ty.notContCore_mapPreds _ a h

/-- 閉じた署名は、結果と型引数の位置に型変数を持たない。 -/
theorem SymbolSig.noTVar_closeWith (ι : SymbolModel) (sig : SymbolSig) : (sig.closeWith ι).NoTVar := by
  have hs : ∀ (s : SortSlot) i, s.closeWith ι ≠ .tvar i := by
    intro s i
    cases s with
    | tvar j =>
      simp only [SortSlot.closeWith]
      cases ι.tvarSort j <;> simp
    | fixed _ => simp [SortSlot.closeWith]
    | unobserved => simp [SortSlot.closeWith]
  refine ⟨fun i => hs sig.result i, fun i hi => ?_⟩
  simp only [SymbolSig.closeWith, List.mem_map] at hi
  obtain ⟨s, _, he⟩ := hi
  exact hs s i he

mutual
  theorem Term.allSigs_true {P : SymbolSig → Prop} (hP : ∀ sig, P sig) : (t : Term) → t.AllSigs P
    | .var _ | .integer _ | .character _ | .float64 _ | .float32 _ | .decimal _ _ | .boolean _
    | .unitValue | .string _ | .bytesValue _ | .targetValue _ _ => trivial
    | .listValue xs => Term.allSigsSlots_true hP xs
    | .mapValue ks vs => ⟨Term.allSigsSlots_true hP ks, Term.allSigsSlots_true hP vs⟩
    | .setValue xs => Term.allSigsSlots_true hP xs
    | .dataValue _ xs => Term.allSigsSlots_true hP xs
    | .field _ a => Term.allSigs_true hP a
    | .measure _ a => Term.allSigs_true hP a
    | .add a b => ⟨Term.allSigs_true hP a, Term.allSigs_true hP b⟩
    | .neg a => Term.allSigs_true hP a
    | .scale _ a => Term.allSigs_true hP a
    | .app _ sig xs => ⟨hP sig, Term.allSigsSlots_true hP xs⟩
  theorem Term.allSigsSlots_true {P : SymbolSig → Prop} (hP : ∀ sig, P sig) :
      (xs : List (Option Term)) → Term.AllSigsSlots P xs
    | [] => trivial
    | none :: xs => Term.allSigsSlots_true hP xs
    | some t :: xs => ⟨Term.allSigs_true hP t, Term.allSigsSlots_true hP xs⟩
end

theorem Pred.allSigs_true {P : SymbolSig → Prop} (hP : ∀ sig, P sig) : (p : Pred) → p.AllSigs P
  | .truth | .falsity => trivial
  | .eq a b | .le a b | .lt a b | .compare _ _ a b | .obsEq _ a b => ⟨Term.allSigs_true hP a, Term.allSigs_true hP b⟩
  | .floatClass _ _ a | .decimalRepresented a | .charactersIn a _ _ | .member _ a _ | .constructorIs a _ =>
    Term.allSigs_true hP a
  | .and p q | .or p q => ⟨Pred.allSigs_true hP p, Pred.allSigs_true hP q⟩
  | .not p => Pred.allSigs_true hP p

/-- 閉じた述語の全ての署名は、結果と型引数の位置に型変数を持たない。 -/
theorem Pred.allSigs_noTVar_closeWith (ι : SymbolModel) (p : Pred) :
    (p.mapSigs (SymbolSig.closeWith ι)).AllSigs SymbolSig.NoTVar :=
  Pred.allSigs_mapSigs p (Pred.allSigs_true (fun sig => SymbolSig.noTVar_closeWith ι sig) p)

mutual
  /-- 閉じた型の全ての篩の述語は、署名の型変数を持たない。 -/
  theorem Ty.closeSigs_predsNoTVar (ι : SymbolModel) : (a : Ty) → (a.closeSigs ι).PredsNoTVar
    | .data _ as | .tapp _ as | .external _ as => by
      simp only [Ty.closeSigs, Ty.mapPreds, Ty.PredsNoTVar]; exact Ty.closeSigsTys_predsNoTVar ι as
    | .list a | .reference a | .lazy a | .set a | .dict _ a => by
      simp only [Ty.closeSigs, Ty.mapPreds, Ty.PredsNoTVar]; exact Ty.closeSigs_predsNoTVar ι a
    | .refined a p => by
      simp only [Ty.closeSigs, Ty.mapPreds, Ty.PredsNoTVar]
      exact ⟨Ty.closeSigs_predsNoTVar ι a, Pred.allSigs_noTVar_closeWith ι p⟩
    | .fn _ ps r e => by
      simp only [Ty.closeSigs, Ty.mapPreds, Ty.PredsNoTVar]
      exact ⟨Ty.closeSigsTys_predsNoTVar ι ps, Ty.closeSigs_predsNoTVar ι r, Eff.closeSigs_predsNoTVar ι e⟩
    | .cont a b e => by
      simp only [Ty.closeSigs, Ty.mapPreds, Ty.PredsNoTVar]
      exact ⟨Ty.closeSigs_predsNoTVar ι a, Ty.closeSigs_predsNoTVar ι b, Eff.closeSigs_predsNoTVar ι e⟩
    | .map a b => by
      simp only [Ty.closeSigs, Ty.mapPreds, Ty.PredsNoTVar]
      exact ⟨Ty.closeSigs_predsNoTVar ι a, Ty.closeSigs_predsNoTVar ι b⟩
    | .dependentFn t => by
      simp only [Ty.closeSigs, Ty.mapPreds, Ty.PredsNoTVar]; exact Tel.closeSigs_predsNoTVar ι t
    | .base _ | .opaque _ _ | .tvar _ | .bytes | .ctor _ | .scoped _ _ _ | .pathBases | .scopePattern _ => by
      simp [Ty.closeSigs, Ty.mapPreds, Ty.PredsNoTVar]
  theorem Ty.closeSigsTys_predsNoTVar (ι : SymbolModel) :
      (as : List Ty) → Ty.PredsNoTVarList (Ty.mapPredsTys (Pred.mapSigs (SymbolSig.closeWith ι)) as)
    | [] => by simp [Ty.mapPredsTys, Ty.PredsNoTVarList]
    | a :: as => by
      simp only [Ty.mapPredsTys, Ty.PredsNoTVarList]
      exact ⟨Ty.closeSigs_predsNoTVar ι a, Ty.closeSigsTys_predsNoTVar ι as⟩
  theorem Eff.closeSigs_predsNoTVar (ι : SymbolModel) :
      (e : Eff) → Eff.PredsNoTVar (Eff.mapPreds (Pred.mapSigs (SymbolSig.closeWith ι)) e)
    | .mk _ fs => by simp only [Eff.mapPreds, Eff.PredsNoTVar]; exact Ty.closeSigsTys_predsNoTVar ι fs
  theorem Tel.closeSigs_predsNoTVar (ι : SymbolModel) :
      (t : Tel) → Tel.PredsNoTVar (Tel.mapPreds (Pred.mapSigs (SymbolSig.closeWith ι)) t)
    | .done r e => by
      simp only [Tel.mapPreds, Tel.PredsNoTVar]
      exact ⟨Ty.closeSigs_predsNoTVar ι r, Eff.closeSigs_predsNoTVar ι e⟩
    | .param _ a t => by
      simp only [Tel.mapPreds, Tel.PredsNoTVar]
      exact ⟨Ty.closeSigs_predsNoTVar ι a, Tel.closeSigs_predsNoTVar ι t⟩
end

theorem Ty.closeSigs_allPredsNoTVar (ι : SymbolModel) (a : Ty) : (a.closeSigs ι).AllPredsNoTVar :=
  Ty.allPredsNoTVar_of_predsNoTVar (Ty.closeSigs_predsNoTVar ι a)

/-! ## 閉じた型の意味 -/

/-- 閉じた型の意味は、閉じた記号の意味 `ι` で読む限り、元の型の意味である。 -/
theorem MathMeaning.closeSigs_iff {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons)
    {ι : SymbolModel} {η : ObservationEnvModel} (a : Ty) (o : Option Observation) :
    MathMeaning cons ι η (a.closeSigs ι) o ↔ MathMeaning cons ι η a o := by
  have hA : a.ReadPredsAtT (BindPredsAgree cons ι η id (Pred.mapSigs (SymbolSig.closeWith ι)) (renEnv id)
      (renEnv id)) := by
    refine Ty.ReadPredsAtT.mono (fun b q _ o _ => ?_) a (Ty.readPredsAtT_true a)
    show q.interpret ι _ = true ↔ (q.mapSigs (SymbolSig.closeWith ι)).interpret ι _ = true
    rw [Pred.interpret_mapSigs (SigMapAgrees.closeWith (ι := ι) (ι' := ι) rfl)]
  have h := MathMeaning.rawBind_same_iff hread Pred.mapsConjuncts_id
    (Pred.mapsConjuncts_mapSigs (SymbolSig.closeWith ι)) (θ := renEnv id) rfl a hA o
  rw [Ty.mapPreds_of_id (F := id) (fun _ => rfl), Ty.rawBind_id, Ty.rawBind_id] at h
  exact h.symm

/-- 型引数の列の全てを閉じても、読む位置に型変数の適用を持たない型に代入した型の意味は同じである。 -/
theorem MathMeaning.subst_closeSigs_iff {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons)
    {ι : SymbolModel} {η : ObservationEnvModel} (W : List Ty) (f : Ty) (hf : f.ReadPredsAt (fun _ _ => True))
    (o : Option Observation) :
    MathMeaning cons ι η (f.subst (W.map (Ty.closeSigs ι)) []) o ↔ MathMeaning cons ι η (f.subst W []) o := by
  refine MathMeaning.subst_congr_iff hread (by simp) (fun i A B hA hB o' => ?_) f hf o
  rw [List.getElem?_map] at hA
  obtain ⟨B', hB', rfl⟩ := Option.map_eq_some_iff.mp hA
  rw [hB'] at hB
  cases hB
  exact MathMeaning.closeSigs_iff hread B o'

/-! ## 証人の版: 局所の値を閉じた型 -/

mutual
  /-- 篩を深く消した型は、篩の写しで変わらない。 -/
  theorem Ty.mapPreds_closeRefinements (F : Pred → Pred) : (a : Ty) → (Ty.closeRefinements a).mapPreds F =
      Ty.closeRefinements a
    | .refined a _ => by simp only [Ty.closeRefinements]; exact Ty.mapPreds_closeRefinements F a
    | .data d as => by
      simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPredsCloseRefinementsList F as]
    | .external f as => by
      simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPredsCloseRefinementsList F as]
    | .tapp i as => by
      simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPredsCloseRefinementsList F as]
    | .list a => by simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPreds_closeRefinements F a]
    | .set a => by simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPreds_closeRefinements F a]
    | .reference a => by simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPreds_closeRefinements F a]
    | .lazy a => by simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPreds_closeRefinements F a]
    | .dict c a => by simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPreds_closeRefinements F a]
    | .map a b => by
      simp only [Ty.closeRefinements, Ty.mapPreds, Ty.mapPreds_closeRefinements F a, Ty.mapPreds_closeRefinements F b]
    | .fn .. | .cont .. | .dependentFn _ => by
      simp only [Ty.closeRefinements, Ty.closedStandIn, Ty.mapPreds, Ty.mapPredsTys, Eff.empty, Eff.mapPreds]
    | .base _ | .opaque _ _ | .tvar _ | .bytes | .ctor _ | .scoped _ _ _ | .pathBases | .scopePattern _ => by
      simp only [Ty.closeRefinements, Ty.mapPreds]
  theorem Ty.mapPredsCloseRefinementsList (F : Pred → Pred) :
      (as : List Ty) → Ty.mapPredsTys F (Ty.closeRefinementsList as) = Ty.closeRefinementsList as
    | [] => rfl
    | a :: as => by
      simp only [Ty.closeRefinementsList, Ty.mapPredsTys, Ty.mapPreds_closeRefinements F a,
        Ty.mapPredsCloseRefinementsList F as]
end

mutual
  /-- 局所の値を閉じた型は、篩の写しの後も整形式である（閉じた型は関数の型を持たない）。 -/
  theorem Ty.closeValues_mapPreds_wf (F : Pred → Pred) (hF : ∀ p n, (F p).WF n ↔ p.WF n) {ν : ObservationEnv}
      {nr nt : Nat} : (a : Ty) → (a.closeValues ν).WF nr nt 0 → ((a.closeValues ν).mapPreds F).WF nr nt 0
    | .refined a _, h => by
      simp only [Ty.closeValues, Ty.mapPreds, Ty.WF] at h ⊢
      exact ⟨Ty.closeValues_mapPreds_wf F hF a h.1, (hF _ _).mpr h.2.1, Ty.notContCore_mapPreds F _ h.2.2⟩
    | .list a, h => by
      simp only [Ty.closeValues, Ty.mapPreds, Ty.WF] at h ⊢; exact Ty.closeValues_mapPreds_wf F hF a h
    | .data _ as, h => by
      simp only [Ty.closeValues, Ty.mapPreds, Ty.WF] at h ⊢; exact Ty.closeValuesList_mapPreds_wf F hF as h
    | .base _, h | .opaque .., h | .fn .., h | .tvar _, h | .reference _, h | .lazy _, h | .cont .., h | .map .., h
    | .set _, h | .bytes, h | .dict .., h | .tapp .., h | .ctor _, h | .dependentFn _, h | .external .., h
    | .scoped .., h | .pathBases, h | .scopePattern _, h => by
      simp only [Ty.closeValues, Ty.mapPreds_closeRefinements] at h ⊢; exact h
  theorem Ty.closeValuesList_mapPreds_wf (F : Pred → Pred) (hF : ∀ p n, (F p).WF n ↔ p.WF n)
      {ν : ObservationEnv} {nr nt : Nat} : (as : List Ty) → Ty.WFList nr nt 0 (Ty.closeValuesList ν as) →
        Ty.WFList nr nt 0 (Ty.mapPredsTys F (Ty.closeValuesList ν as))
    | [], _ => trivial
    | a :: as, h => by
      simp only [Ty.closeValuesList, Ty.mapPredsTys, Ty.WFList] at h ⊢
      exact ⟨Ty.closeValues_mapPreds_wf F hF a h.1, Ty.closeValuesList_mapPreds_wf F hF as h.2⟩
end

theorem Ty.closeSigs_closeValues_wf (ι : SymbolModel) {ν : ObservationEnv} {nr nt : Nat} {a : Ty}
    (h : (a.closeValues ν).WF nr nt 0) : ((a.closeValues ν).closeSigs ι).WF nr nt 0 :=
  Ty.closeValues_mapPreds_wf _ (fun p n => Pred.wf_mapSigs _ n p) a h

/-! ## 表の構文の整形式から -/

/-- 行の判定 `LogicDef.declSigsClosed?` が真なら、行の仮引数と結果の型は篩の述語が署名の型変数を持たない族に入り、引数の
篩は署名の型変数を持たない。 -/
theorem LogicDef.declSigsClosed_facts {d : LogicDef} (hx : d.declSigsClosed? = true) :
    (∀ a ∈ d.params, a.AllPredsNoTVar) ∧ d.ret.AllPredsNoTVar ∧
      ∀ p ∈ d.argumentRefinements, p.AllSigs SymbolSig.NoTVar := by
  simp only [LogicDef.declSigsClosed?, Bool.and_eq_true, List.all_eq_true] at hx
  exact ⟨fun a ha => Ty.allPredsNoTVar_of_predsNoTVar (Surface.CheckVariance.tySigsClosed_sound a (hx.1.1 a ha)),
    Ty.allPredsNoTVar_of_predsNoTVar (Surface.CheckVariance.tySigsClosed_sound _ hx.1.2),
    fun p hp => Surface.CheckVariance.predSigsClosed_sound p (hx.2 p hp)⟩

namespace Surface

/-- 表の構文の整形式は、表で引いた行の判定 `LogicDef.declSigsClosed?` を与える。 -/
theorem LogicDefs.declSigsClosed_of_wellFormed {L : LogicDefs} (h : LogicDefs.reflectWellFormedOk L = true)
    {g : FunName} {d : LogicDef} (hd : L.lookup g = some d) : d.declSigsClosed? = true := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp hd
  have hm : (g, d) ∈ L := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  simp only [LogicDefs.reflectWellFormedOk, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.2 (g, d) hm).2

/-- 表で引いた行の仮引数と結果の型は、篩の述語が署名の型変数を持たない族に入る。 -/
theorem LogicDefs.declSigsClosed_of_lookup {L : LogicDefs} (h : LogicDefs.reflectWellFormedOk L = true) {g : FunName}
    {d : LogicDef} (hd : L.lookup g = some d) :
    (∀ a ∈ d.params, a.AllPredsNoTVar) ∧ d.ret.AllPredsNoTVar ∧
      ∀ p ∈ d.argumentRefinements, p.AllSigs SymbolSig.NoTVar :=
  LogicDef.declSigsClosed_facts (LogicDefs.declSigsClosed_of_wellFormed h hd)

end Surface

/-! ## 外の割当と呼出しの型引数の割当の橋

呼ぶ側の記号の意味 `ι`（標準のモデルに外の関数の型引数の割当を置いたもの）で読む引数と結果の意味と、呼ばれる側の
`ResultHoldsAt`・`ArgsPre`（閉じた証人の列 `W'` の割当で読む）の間を往復する。表の行の仮引数と結果の型と引数の篩が
署名の型変数を持たず（`LogicDefs.declSigsClosed_of_lookup`）、証人の列の篩の署名を `ι` で閉じれば
（`W' = W.map (Ty.closeSigs ι)`）、代入した型は族 `Ty.AllPredsNoTVar` に入るので、型変数の割当に依らずに読める。 -/

/-- 引数の列の意味は、位置ごとに意味の同値な型の列へ移る。 -/
theorem MathArgs.of_iff {cons : ConName → Option ConDecl} {ι : SymbolModel} {as bs : List Ty}
    {os : List (Option Observation)} (hl : as.length = bs.length)
    (h : ∀ (i : Nat) (a b : Ty), as[i]? = some a → bs[i]? = some b →
      ∀ η o, MathMeaning cons ι η a o → MathMeaning cons ι η b o)
    (ha : MathArgs cons ι as os) : MathArgs cons ι bs os := by
  refine ⟨hl ▸ ha.1, fun i b o hb ho => ?_⟩
  have hi : i < as.length := by
    rw [hl]; exact (List.getElem?_eq_some_iff.mp hb).1
  exact h i _ b (List.getElem?_eq_getElem hi) hb _ o (ha.2 i _ o (List.getElem?_eq_getElem hi) ho)

/-- 閉じた証人の列の版の、代入した仮引数の型の列の意味。 -/
theorem MathArgs.subst_closeSigs_iff {cons : ConName → Option ConDecl} (hread : ConsFieldsReadable cons)
    {ι : SymbolModel} {W : List Ty} {ps : List Ty} (hps : ∀ a ∈ ps, a.ReadPredsAt (fun _ _ => True))
    {os : List (Option Observation)} :
    MathArgs cons ι (ps.map (·.subst (W.map (Ty.closeSigs ι)) [])) os ↔ MathArgs cons ι (ps.map (·.subst W [])) os := by
  have key : ∀ (i : Nat) (a b : Ty), (ps.map (·.subst (W.map (Ty.closeSigs ι)) []))[i]? = some a →
      (ps.map (·.subst W []))[i]? = some b →
      ∀ η o, MathMeaning cons ι η a o ↔ MathMeaning cons ι η b o := by
    intro i a b ha hb η o
    rw [List.getElem?_map] at ha hb
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [hp] at hp'
    cases hp'
    exact MathMeaning.subst_closeSigs_iff hread W p (hps p (List.mem_of_getElem? hp)) o
  exact ⟨MathArgs.of_iff (by simp) (fun i a b ha hb η o h => (key i a b ha hb η o).mp h),
    MathArgs.of_iff (by simp) (fun i a b ha hb η o h => (key i b a hb ha η o).mpr h)⟩

/-- 引数の側の橋: 呼ぶ側の記号の意味で読む引数の意味と引数の篩から、閉じた証人の列での呼ばれる側の前提を得る。 -/
theorem LogicDefs.argsPre_closeSigs_of {cons : ConName → Option ConDecl} {L : LogicDefs} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) {g : FunName} {d : LogicDef} (hd : L.lookup g = some d)
    (hdc : d.declSigsClosed? = true) {ι : SymbolModel} (hap : ι.apply = L.standardModel.apply)
    {W : List Ty} {os : List (Option Observation)} (hl : W.length = d.tparams)
    (hw : ∀ t ∈ W.map (Ty.closeSigs ι), t.WF 0 0 0) (ho : ∀ t ∈ W, t.Ordinary)
    (hps : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True))
    (hargs : MathArgs cons ι (d.params.map (·.subst W [])) os)
    (hrefs : ∀ p ∈ d.argumentRefinements, p.interpret ι (ObservationEnvModel.ofArgs os) = true) :
    L.ArgsPre cons L.standardModel g (W.map (Ty.closeSigs ι)) os := by
  obtain ⟨hpar, -, hrs⟩ := LogicDef.declSigsClosed_facts hdc
  have hG := Ty.allPredsNoTVar_family hcons
  have hap' : ι.apply = (L.standardModel.withTypeArgs (Ty.typeArgSorts (W.map (Ty.closeSigs ι)))).apply := hap
  refine ⟨d, hd, by simpa using hl, hw, fun t ht => ?_, ?_, fun p hp => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact Ty.closeSigs_ordinary ι (ho u hu)
  · refine MathArgs.tvarIrrel hG hap' (fun a ha => ?_) ((MathArgs.subst_closeSigs_iff hread hps).mpr hargs)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    refine Ty.allPredsNoTVar_subst (hpar b hb) (fun t ht => ?_)
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact Ty.closeSigs_allPredsNoTVar ι u
  · rw [← Pred.interpret_tvarIrrel hap' (hrs p hp)]
    exact hrefs p hp

/-- 表の構文の整形式から行の判定を読む形。 -/
theorem LogicDefs.argsPre_closeSigs {cons : ConName → Option ConDecl} {L : LogicDefs} (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons) (hwf : Surface.LogicDefs.reflectWellFormedOk L = true) {g : FunName}
    {d : LogicDef} (hd : L.lookup g = some d) {ι : SymbolModel} (hap : ι.apply = L.standardModel.apply)
    {W : List Ty} {os : List (Option Observation)} (hl : W.length = d.tparams)
    (hw : ∀ t ∈ W.map (Ty.closeSigs ι), t.WF 0 0 0) (ho : ∀ t ∈ W, t.Ordinary)
    (hps : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True))
    (hargs : MathArgs cons ι (d.params.map (·.subst W [])) os)
    (hrefs : ∀ p ∈ d.argumentRefinements, p.interpret ι (ObservationEnvModel.ofArgs os) = true) :
    L.ArgsPre cons L.standardModel g (W.map (Ty.closeSigs ι)) os :=
  LogicDefs.argsPre_closeSigs_of hcons hread hd (Surface.LogicDefs.declSigsClosed_of_wellFormed hwf hd) hap hl hw ho
    hps hargs hrefs

/-- 結果の側の橋: 閉じた証人の列での `ResultHoldsAt` から、呼ぶ側の記号の意味で読む結果の型の意味を得る。行の判定
`LogicDef.declSigsClosed?` を受ける。 -/
theorem LogicDefs.ResultHoldsAt.closeSigs_math_of {cons : ConName → Option ConDecl} {L : LogicDefs}
    (hcons : ConsFieldsNoTVar cons) (hread : ConsFieldsReadable cons) {g : FunName} {d : LogicDef}
    (hd : L.lookup g = some d) (hdc : d.declSigsClosed? = true) {ι : SymbolModel} (hap : ι.apply = L.standardModel.apply) {W : List Ty} {os : List (Option Observation)}
    (hres : L.ResultHoldsAt cons L.standardModel g (W.map (Ty.closeSigs ι)) os) (hl : W.length = d.tparams)
    (hw : ∀ t ∈ W.map (Ty.closeSigs ι), t.WF 0 0 0) (ho : ∀ t ∈ W, t.Ordinary)
    (hps : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    (hargs : MathArgs cons ι (d.params.map (·.subst W [])) os)
    (hrefs : ∀ p ∈ d.argumentRefinements, p.interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.subst W [])
      (ι.apply (.defined g) (Ty.typeArgSorts W) os) := by
  obtain ⟨d', hd', hl', hw', ho', hargs', hrefs'⟩ :=
    LogicDefs.argsPre_closeSigs_of hcons hread hd hdc hap hl hw ho hps hargs hrefs
  rw [hd] at hd'
  cases hd'
  obtain ⟨-, hret, -⟩ := LogicDef.declSigsClosed_facts hdc
  have hG := Ty.allPredsNoTVar_family hcons
  have h := hres d hd hl' hw' ho' hargs' hrefs'
  have hap' : (L.standardModel.withTypeArgs (Ty.typeArgSorts (W.map (Ty.closeSigs ι)))).apply = ι.apply := hap.symm
  have hGr : (d.ret.subst (W.map (Ty.closeSigs ι)) []).AllPredsNoTVar := by
    refine Ty.allPredsNoTVar_subst hret (fun t ht => ?_)
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact Ty.closeSigs_allPredsNoTVar ι u
  have h2 := MathMeaning.tvarIrrel hG hap' hGr h
  rw [Ty.typeArgSorts_closeSigs, ← hap] at h2
  exact (MathMeaning.subst_closeSigs_iff hread W d.ret hrr _).mp h2

/-- 表の構文の整形式から行の判定を読む形。 -/
theorem LogicDefs.ResultHoldsAt.closeSigs_math {cons : ConName → Option ConDecl} {L : LogicDefs}
    (hcons : ConsFieldsNoTVar cons) (hread : ConsFieldsReadable cons)
    (hwf : Surface.LogicDefs.reflectWellFormedOk L = true) {g : FunName} {d : LogicDef} (hd : L.lookup g = some d)
    {ι : SymbolModel} (hap : ι.apply = L.standardModel.apply) {W : List Ty} {os : List (Option Observation)}
    (hres : L.ResultHoldsAt cons L.standardModel g (W.map (Ty.closeSigs ι)) os) (hl : W.length = d.tparams)
    (hw : ∀ t ∈ W.map (Ty.closeSigs ι), t.WF 0 0 0) (ho : ∀ t ∈ W, t.Ordinary)
    (hps : ∀ a ∈ d.params, a.ReadPredsAt (fun _ _ => True)) (hrr : d.ret.ReadPredsAt (fun _ _ => True))
    (hargs : MathArgs cons ι (d.params.map (·.subst W [])) os)
    (hrefs : ∀ p ∈ d.argumentRefinements, p.interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.subst W [])
      (ι.apply (.defined g) (Ty.typeArgSorts W) os) :=
  LogicDefs.ResultHoldsAt.closeSigs_math_of hcons hread hd (Surface.LogicDefs.declSigsClosed_of_wellFormed hwf hd) hap
    hres hl hw ho hps hrr hargs hrefs

/-! ## 例 -/

namespace CloseSigsExamples
open _root_.Benitoite.Release.Refinement.Surface

private def int : Ty := .base .integer
/-- `g[T](x: T) -> T` の適用の署名（型変数 0 で具体化）。 -/
private def gSig : SymbolSig := { arguments := [.tvar 0], result := .tvar 0, resultData := none, typeArgs := [.tvar 0] }
/-- 篩 `[g[T](x: x)] == [x]`（`x` が番号 `k`）。 -/
private def gPred (k : Nat) : Pred :=
  .obsEq .list (.listValue [some (.app (.defined "g") gSig [some (.var k)])]) (.listValue [some (.var k)])
private def declOf (k : Nat) (params : List Ty) (ret : Ty) : FunDecl :=
  { tparams := List.replicate k TypeCtx.valueParam, neffs := 0, names := params.map fun _ => "x", params := params,
    ret := ret, eff := Eff.empty }
private def rowOf (sig : SymbolSig) (k : Nat) (params : List Ty) (ret : Ty) (result : Term) (c : Nat) : LogicDef :=
  let d := declOf k params ret
  { sig := sig, tparams := k, params := params, ret := ret, argumentRefinements := d.argumentRefinements,
    evalGuard := d.allArgumentGuard, resultRefinement := Pred.ofConjuncts ret.refinementPredicates,
    clauses := [⟨.truth, result⟩], component := c, measure := .metric (.integer 0), obligations := [] }
private def gRow : LogicDef := rowOf gSig 1 [.tvar 0] (.tvar 0) (.var 0) 0
private def hSig (res : SortSlot) (n : Nat) : SymbolSig :=
  { arguments := (List.range n).map fun _ => .tvar 0, result := res, resultData := none, typeArgs := [.tvar 0] }
private def withG (r : LogicDef) : LogicDefs := [("g", gRow), ("h", r)]

/-! ### 断る形: `@reflect` の関数の篩で、署名に型変数を持つ記号を適用する

どれも、型変数の位置の照合（`declTVarArgsSafe?`）には通り、署名の条件（`declSigsClosed?`）だけで断る。 -/

/-- 結果の篩: `h[T](x: T) -> Integer{v | [g[T](x: x)] == [x]}`。 -/
private def hResult : LogicDef := rowOf (hSig (.fixed .integer) 1) 1 [.tvar 0] (.refined int (gPred 1)) (.integer 0) 1
/-- 引数の篩: `h[T](x: T, n: Integer{v | [g[T](x: x)] == [x]}) -> Integer`。 -/
private def hArgument : LogicDef :=
  rowOf (hSig (.fixed .integer) 2) 1 [.tvar 0, .refined int (gPred 1)] int (.integer 0) 1
/-- 入れ子の型の篩: `h[T](x: T) -> List[Integer{v | [g[T](x: x)] == [x]}]`。 -/
private def hNested : LogicDef :=
  rowOf (hSig (.fixed .list) 1) 1 [.tvar 0] (.list (.refined int (gPred 1))) (.listValue []) 1

#guard gRow.declSigsClosed? && LogicDefs.reflectWellFormedOk [("g", gRow)]
#guard hResult.declTVarArgsSafe? && !hResult.declSigsClosed? && !LogicDefs.reflectWellFormedOk (withG hResult)
#guard hArgument.declTVarArgsSafe? && !hArgument.declSigsClosed? && !LogicDefs.reflectWellFormedOk (withG hArgument)
#guard hNested.declTVarArgsSafe? && !hNested.declSigsClosed? && !LogicDefs.reflectWellFormedOk (withG hNested)

/-! ### 書ける形

多相の測度の定義 `depth[T](t: Tree[T]) -> Integer{v | 0 <= v}`、単相の関数の篩の中の `depth[Integer](t: t)`、
組込みの measure の多相の利用 `nonEmpty[T](xs: List[T]{v | 0 < List.length(v)}) -> Integer`。 -/

private def depthSig : SymbolSig :=
  { arguments := [.fixed .data], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }
private def depthIntSig : SymbolSig :=
  { arguments := [.fixed .data], result := .fixed .integer, resultData := none, typeArgs := [.fixed .integer] }
private def depthRow : LogicDef :=
  rowOf depthSig 1 [.data "Tree" [.tvar 0]] (.refined int (.le (.integer 0) (.var 0))) (.integer 0) 0
/-- `small(t: Tree[Integer]{t | depth[Integer](t: t) <= 10}) -> Integer`。 -/
private def smallRow : LogicDef :=
  rowOf { arguments := [.fixed .data], result := .fixed .integer, resultData := none, typeArgs := [] } 0
    [.refined (.data "Tree" [int]) (.le (.app (.defined "depth") depthIntSig [some (.var 0)]) (.integer 10))] int
    (.integer 0) 1
private def nonEmptyRow : LogicDef :=
  rowOf (hSig (.fixed .integer) 1) 1 [.refined (.list (.tvar 0)) (.lt (.integer 0) (.measure .listLength (.var 0)))]
    int (.integer 0) 0

#guard depthRow.declSigsClosed? && LogicDefs.reflectWellFormedOk [("depth", depthRow)]
#guard smallRow.declSigsClosed? && LogicDefs.reflectWellFormedOk [("depth", depthRow), ("small", smallRow)]
#guard nonEmptyRow.declSigsClosed? && LogicDefs.reflectWellFormedOk [("nonEmpty", nonEmptyRow)]

/-! ### 証人の署名を閉じる

呼ぶ側 `f[S]` の割当 `S := Boolean` で、型引数 `Integer{v | [g[S](x: s)] == [s]}` の篩の署名を閉じる。閉じた署名の結果と
型引数の位置は `Boolean` に固定され、引数の位置は変わらない。閉じた篩は、どの割当で読んでも、閉じる前の篩を呼ぶ側の
割当で読んだ値である。 -/

private def outer : SymbolModel := SymbolModel.empty.withTypeArgs [some .boolean]
#guard (SymbolSig.closeWith outer gSig).typeArgs == [.fixed .boolean]
#guard (SymbolSig.closeWith outer gSig).result == .fixed .boolean
#guard (SymbolSig.closeWith outer gSig).arguments == [.tvar 0]

example (τs : List (Option «Sort»)) (η : ObservationEnvModel) :
    ((gPred 1).mapSigs (SymbolSig.closeWith outer)).interpret (outer.withTypeArgs τs) η = (gPred 1).interpret outer η :=
  Pred.interpret_mapSigs (SigMapAgrees.closeWith (ι := outer) (ι' := outer.withTypeArgs τs) rfl) η _

example : (Ty.closeSigs outer (.refined int (gPred 1))).AllPredsNoTVar := Ty.closeSigs_allPredsNoTVar outer _

end CloseSigsExamples

end Benitoite.Release.Refinement
