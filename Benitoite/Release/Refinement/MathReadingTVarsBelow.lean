import Benitoite.Release.Refinement.MathReadingSubstMeaning
import Benitoite.Release.Refinement.Surface.ReflectBody

/-!
# 宣言の篩の署名の型変数の番号の検査

定義の表の構文の整形式（`Surface.LogicDefs.reflectWellFormedOk`）は、行ごとに、宣言の引数の篩の記号の適用の署名の
型変数の番号が行の型パラメータの数より小さいこと（`LogicDef.declTVarsBelow?`）を調べる。この判定から、入れ子の呼出しの
外の読みの補題が求める番号の条件（`SymbolSig.TVarsBelow d.tparams`）を導き、補題を検査器の判定から呼ぶ形を置く。
表層の宣言の篩の署名は名前の解決で宣言の型パラメータから作るので、この検査は表層の文法で書けるプログラムを断らない。
-/
namespace Benitoite.Release.Refinement

theorem SortSlot.tvarBelow_of_check {n : Nat} {s : SortSlot} (h : s.tvarBelow? n = true) : s.TVarBelow n := by
  intro i hi
  subst hi
  simpa [SortSlot.tvarBelow?] using h

/-- 署名の判定は、結果と型引数の位置の番号の条件（`SymbolSig.TVarsBelow`）を与える。 -/
theorem SymbolSig.tvarsBelow_of_check {n : Nat} {sig : SymbolSig} (h : sig.tvarsBelow? n = true) :
    sig.TVarsBelow n := by
  simp only [SymbolSig.tvarsBelow?, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨SortSlot.tvarBelow_of_check h.1.1.1, fun s hs => SortSlot.tvarBelow_of_check (h.1.1.2 s hs)⟩

mutual
  theorem Term.allSigs_of_check {P : SymbolSig → Bool} : (t : Term) → t.allSigs? P = true →
      t.AllSigs (fun s => P s = true)
    | .listValue xs, h => Term.allSigsSlots_of_check xs h
    | .setValue xs, h => Term.allSigsSlots_of_check xs h
    | .dataValue _ xs, h => Term.allSigsSlots_of_check xs h
    | .mapValue ks vs, h => by
      simp only [Term.allSigs?, Bool.and_eq_true] at h
      exact ⟨Term.allSigsSlots_of_check ks h.1, Term.allSigsSlots_of_check vs h.2⟩
    | .field _ a, h => Term.allSigs_of_check a h
    | .measure _ a, h => Term.allSigs_of_check a h
    | .neg a, h => Term.allSigs_of_check a h
    | .scale _ a, h => Term.allSigs_of_check a h
    | .add a b, h => by
      simp only [Term.allSigs?, Bool.and_eq_true] at h
      exact ⟨Term.allSigs_of_check a h.1, Term.allSigs_of_check b h.2⟩
    | .app _ sig xs, h => by
      simp only [Term.allSigs?, Bool.and_eq_true] at h
      exact ⟨h.1, Term.allSigsSlots_of_check xs h.2⟩
    | .var _, _ | .integer _, _ | .character _, _ | .float64 _, _ | .float32 _, _ | .decimal _ _, _ | .boolean _, _
    | .unitValue, _ | .string _, _ | .bytesValue _, _ | .targetValue _ _, _ => trivial
  theorem Term.allSigsSlots_of_check {P : SymbolSig → Bool} : (xs : List (Option Term)) →
      Term.allSigsSlots? P xs = true → Term.AllSigsSlots (fun s => P s = true) xs
    | [], _ => trivial
    | none :: xs, h => Term.allSigsSlots_of_check xs h
    | some t :: xs, h => by
      simp only [Term.allSigsSlots?, Bool.and_eq_true] at h
      exact ⟨Term.allSigs_of_check t h.1, Term.allSigsSlots_of_check xs h.2⟩
end

theorem Pred.allSigs_of_check {P : SymbolSig → Bool} : (p : Pred) → p.allSigs? P = true →
    p.AllSigs (fun s => P s = true)
  | .truth, _ | .falsity, _ => trivial
  | .eq a b, h | .le a b, h | .lt a b, h | .compare _ _ a b, h | .obsEq _ a b, h => by
    simp only [Pred.allSigs?, Bool.and_eq_true] at h
    exact ⟨Term.allSigs_of_check a h.1, Term.allSigs_of_check b h.2⟩
  | .floatClass _ _ a, h | .decimalRepresented a, h | .charactersIn a _ _, h | .member _ a _, h
  | .constructorIs a _, h => Term.allSigs_of_check a h
  | .and p q, h | .or p q, h => by
    simp only [Pred.allSigs?, Bool.and_eq_true] at h
    exact ⟨Pred.allSigs_of_check p h.1, Pred.allSigs_of_check q h.2⟩
  | .not p, h => Pred.allSigs_of_check p h

/-- 行の判定は、引数の篩の全ての署名の番号の条件を与える。 -/
theorem LogicDef.argumentRefinements_tvarsBelow_of_check {r : LogicDef} (h : r.declTVarsBelow? = true) :
    ∀ p ∈ r.argumentRefinements, p.AllSigs (SymbolSig.TVarsBelow r.tparams) := by
  intro p hp
  have hc := (List.all_eq_true.mp h) p hp
  exact Pred.allSigs_mono (fun _ hs => SymbolSig.tvarsBelow_of_check hs) p (Pred.allSigs_of_check p hc)

namespace Surface

/-- 構文の整形式に通る表の全ての行は、宣言の引数の篩の署名の番号の検査に通る。 -/
theorem LogicDefs.declTVarsBelow_of_wellFormed {L : LogicDefs} (h : LogicDefs.reflectWellFormedOk L = true) :
    ∀ f r, (f, r) ∈ L → r.declTVarsBelow? = true := by
  intro f r hm
  simp only [LogicDefs.reflectWellFormedOk, Bool.and_eq_true, List.all_eq_true] at h
  exact (h.2 (f, r) hm).1.2

/-- 表で引いた行は、構文の整形式から、引数の篩の署名の番号の条件を満たす。 -/
theorem LogicDefs.argumentRefinements_tvarsBelow_of_lookup {L : LogicDefs}
    (h : LogicDefs.reflectWellFormedOk L = true) {g : FunName} {d : LogicDef} (hd : L.lookup g = some d) :
    ∀ p ∈ d.argumentRefinements, p.AllSigs (SymbolSig.TVarsBelow d.tparams) := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp hd
  have hm : (g, d) ∈ L := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  exact LogicDef.argumentRefinements_tvarsBelow_of_check (LogicDefs.declTVarsBelow_of_wellFormed h g d hm)

/-- 実入口の表の検査に通るプログラムの定義の表の行は、引数の篩の署名の番号の条件を満たす。 -/
theorem Program.argumentRefinements_tvarsBelow_of_tableOk {q : Check.Input} {p : Program}
    (h : p.reflectTableOk q = true) {g : FunName} {d : LogicDef} (hd : (p.reflectDefs q).lookup g = some d) :
    ∀ x ∈ d.argumentRefinements, x.AllSigs (SymbolSig.TVarsBelow d.tparams) :=
  LogicDefs.argumentRefinements_tvarsBelow_of_lookup (Bool.and_eq_true_iff.mp h).2 hd

end Surface

/-- 入れ子の呼出しの外の読みの補題（`nested_substWithSigs_outer_gen_of_below`）を、定義の表の構文の整形式から呼ぶ形。
番号の条件 `hb` を検査器の判定から得る。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer_gen_of_wellFormed {cons L ι η A g d ts os}
    (hL : Surface.LogicDefs.reflectWellFormedOk L = true) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons L ι η A) (hg : g ∈ A.allowed)
    (hd : L.lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → (p.substWithSigs ts).AllPredsNoTVar ∧
      p.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs (os.take i)) ts))
    (ha : MathArgs cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  ScopeHoldsAt.nested_substWithSigs_outer_gen_of_below hcons hread hA hg hd hl hw ho hGr hret hps ha
    (Surface.LogicDefs.argumentRefinements_tvarsBelow_of_lookup hL hd) hra hr

/-- 実入口の表の検査（`Program.reflectTableOk`）から呼ぶ形。 -/
theorem ScopeHoldsAt.nested_substWithSigs_outer_gen_of_tableOk {q : Surface.Check.Input} {p : Surface.Program}
    {cons ι η A g d ts os}
    (hT : p.reflectTableOk q = true) (hcons : ConsFieldsNoTVar cons)
    (hread : ConsFieldsReadable cons)
    (hA : ScopeHoldsAt cons (p.reflectDefs q) ι η A) (hg : g ∈ A.allowed)
    (hd : (p.reflectDefs q).lookup g = some d) (hl : ts.length = d.tparams) (hw : ∀ t ∈ ts, t.WF 0 0 0)
    (ho : ∀ t ∈ ts, t.Ordinary)
    (hGr : (d.ret.substWithSigs ts).AllPredsNoTVar)
    (hret : d.ret.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs os) ts))
    (hps : ∀ (i : Nat) (p : Ty), d.params[i]? = some p → (p.substWithSigs ts).AllPredsNoTVar ∧
      p.ReadPredsAt (SubstWithSigsAligned cons ι (ObservationEnvModel.ofArgs (os.take i)) ts))
    (ha : MathArgs cons ι (d.params.map (Ty.substWithSigs ts)) os)
    (hra : ∀ p ∈ d.argumentRefinements, p.TVarArgsAligned 0 (ts.map Ty.erase) (ι.withTypeArgs (Ty.typeArgSorts ts))
      (ObservationEnvModel.ofArgs os))
    (hr : ∀ p ∈ d.argumentRefinements,
      (p.substTypeAt 0 (ts.map Ty.erase)).interpret ι (ObservationEnvModel.ofArgs os) = true) :
    MathMeaning cons ι (ObservationEnvModel.ofArgs os) (d.ret.substWithSigs ts)
      (ι.apply (.defined g) (Ty.typeArgSorts ts) os) :=
  ScopeHoldsAt.nested_substWithSigs_outer_gen_of_wellFormed (Bool.and_eq_true_iff.mp hT).2 hcons hread hA hg hd hl hw
    ho hGr hret hps ha hra hr

/-! ## 例 -/

namespace TVarsBelowExample

open ArgRefinementExample

/-- 番号が型パラメータの数を超える署名（`h[T₁]()`。型パラメータは一つ）を引数の篩に持つ行は、番号の検査で断られる。 -/
example : (rowWith highPred).declTVarsBelow? = false := by decide

/-! その行だけの表は、番号の検査のほかの構文の整形式（宣言の篩の型変数の位置の照合を含む）には通るが、整形式には
通らない。 -/
#guard (rowWith highPred).declTVarArgsSafe?
#guard !Surface.LogicDefs.reflectWellFormedOk [("h", rowWith highPred)]

/-- 型変数 0 だけを型引数に持つ署名 `h[T]()`。 -/
def lowSig : SymbolSig := { arguments := [], result := .fixed .integer, resultData := none, typeArgs := [.tvar 0] }

/-- 引数の篩 `h[T]() = 1`。 -/
def lowPred : Pred := .eq (.app (.defined "h") lowSig []) (.integer 1)

/-! 番号が型パラメータの数より小さい署名の行は、番号の検査に通る。この行は引数の篩で署名に型変数を持つ記号を
適用するので、表の整形式は署名の条件（`LogicDef.declSigsClosed?`）で断る。 -/
example : (rowWith lowPred).declTVarsBelow? = true := by decide
#guard !(rowWith lowPred).declSigsClosed? && !Surface.LogicDefs.reflectWellFormedOk [("h", rowWith lowPred)]

/-- 引数の位置と結果の data の型引数の番号も調べる。 -/
example : SymbolSig.tvarsBelow? 1 { arguments := [.tvar 1], result := .fixed .integer, resultData := none } = false := by
  decide
example : SymbolSig.tvarsBelow? 1
    { arguments := [], result := .fixed .data, resultData := some ("Box", .cons (.tvar 1) .nil) } = false := by
  decide
example : SymbolSig.tvarsBelow? 2
    { arguments := [.tvar 1], result := .fixed .data, resultData := some ("Box", .cons (.list (.tvar 0)) .nil),
      typeArgs := [.tvar 0, .tvar 1] } = true := by
  decide

end TVarsBelowExample

end Benitoite.Release.Refinement
