import Benitoite.Release.Refinement.Surface.CheckBuiltinSource
import Benitoite.Release.Refinement.Surface.PredicateRowCollection
import Benitoite.Release.Refinement.ModelConstraints

/-! # 生成した内部行の lookup と、値の改名・置換の四条件

検査器の表と完成側の表が、同じ内部行を同じ鍵で引くことを述べる。完成側の登録に要るのは、生成名が既存の
区分の名前と交わらないこと（`Rows.Fresh`）だけであり、行の形成の条件（`RowValid`）は読まない。

値の改名・置換の四条件（`Builtins.ValueAssumptions`）は、型の制約が要約の表の骨格（`carrier`）だけを読み、
各署名の型パラメータの許容も型引数の骨格だけを読む表（`CarrierTable`）で成り立つ。値の改名と置換は骨格を
変えないからである。内部行の許容は型引数の個数だけを読むので、内部行を重ねても同じ形を保つ。
-/
namespace Benitoite.Release.Refinement.Surface.PredicateProjection.Table
open StandardKeyTyping
noncomputable section

/-! ## 同じ内部行の lookup -/

/-- 生成した鍵は、標準の名前の一覧のどの区分とも交わらない（`Rows.Valid` の第二の欄）。 -/
def Rows.Fresh (rows : Rows) : Prop :=
  ∀ name entry, (name, entry) ∈ rows →
    name ∉ StandardModel.nameLists.composed ∧ name ∉ StandardModel.nameLists.io ∧
      name ∉ StandardModel.nameLists.state ∧ name ∉ StandardModel.nameLists.outside ∧
      name ∉ StandardModel.nameLists.delta

theorem Rows.Valid.fresh {P : Refinement.Program} {rows : Rows} (valid : rows.Valid P) : rows.Fresh :=
  valid.2

/-- 入力の本体から収集した表は、生成名の形だけで非衝突を満たす。 -/
theorem collectAvoid_fresh (program : Program) (sources : List Expr) (forbidden : List PrimName) :
    (PredicateRowCollection.collectAvoid program sources forbidden).Fresh :=
  fun _ _ member => PredicateRowCollection.collectAvoid_standard_fresh member

/-- 非衝突だけから、同じ行を加えた名前の一覧の整形式を得る（`names_wf` の行の形成を読まない版）。 -/
theorem names_wf_of_fresh {rows : Rows} (fresh : rows.Fresh) : (names rows).WF := by
  have hw := StandardModel.nameLists_wf
  refine ⟨hw.composedAll, ?_, ?_, hw.ioDisjoint, ?_, hw.effects, hw.resources⟩
  · intro name hm ha
    simp only [names, StandardModel.NameLists.assumed, List.mem_append] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact hw.disjoint name hm (by simp [StandardModel.NameLists.assumed, ha])
    · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp ha
      exact (fresh _ _ he).1 hm
    · exact hw.disjoint name hm (by simp [StandardModel.NameLists.assumed, ha])
    · exact hw.disjoint name hm (by simp [StandardModel.NameLists.assumed, ha])
  · intro name hm
    simp only [names, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hw.deltaDisjoint name hm
    · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hm
      exact ⟨(fresh _ _ he).2.1, (fresh _ _ he).2.2.1⟩
  · intro name hm
    refine ⟨(hw.outside name hm).1, ?_⟩
    intro ha
    simp only [names, StandardModel.NameLists.assumed, List.mem_append] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact (hw.outside name hm).2 (by simp [StandardModel.NameLists.assumed, ha])
    · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp ha
      exact (fresh _ _ he).2.2.2.1 hm
    · exact (hw.outside name hm).2 (by simp [StandardModel.NameLists.assumed, ha])
    · exact (hw.outside name hm).2 (by simp [StandardModel.NameLists.assumed, ha])

/-- 非衝突の行は、完成側の表でも同じ鍵で同じ署名を引く（`lookup_signature` の行の形成を読まない版）。 -/
theorem lookup_signature_of_fresh {P : Refinement.Program} (T : StandardModel.DataTable P) {rows : Rows}
    (fresh : rows.Fresh) {name : PrimName} {entry : Row} (h : lookup rows name = some entry) :
    (builtins T rows).sig name = some entry.signature := by
  have member : (name, entry) ∈ rows := ScopeSignatures.lookup_mem h
  have hnc : name ∉ (names rows).composed := (fresh _ _ member).1
  have hm : name ∈ (names rows).assumed := by
    have hm := List.mem_map_of_mem (f := Prod.fst) member
    simp only [names, StandardModel.NameLists.assumed, List.mem_append]
    exact Or.inl (Or.inl (Or.inr hm))
  simp only [builtins, StandardModel.complete, ExternalModel.builtins, StandardModel.completeBase,
    ite_eq_right hnc, ite_eq_left hm, assumed, h, Option.map_some]

/-- 内部行を重ねた検査器の表は、行のある鍵で行の署名を、ない鍵で元の表の署名を引く。 -/
theorem overlay_lookup (base : Builtins) (rows : Rows) (name : PrimName) :
    (Check.predicateOverlay base rows).sig name =
      match lookup rows name with
      | some row => some row.signature
      | none => base.sig name := rfl

/-! ## 値の改名・置換の四条件 -/

mutual
  private theorem carrier_rawBind_values (a : Ty) (θ : SubstEnv)
      (ht : ∀ i, θ.types i = .tvar i) : carrier (a.rawBind θ) = carrier a := by
    cases a <;> simp only [Ty.rawBind,carrier,carrier_rawBind_values _ θ ht,carriers_rawBind_values _ θ ht,ht,rawApply]
  private theorem carriers_rawBind_values (as : List Ty) (θ : SubstEnv)
      (ht : ∀ i, θ.types i = .tvar i) : carriers (rawBindTys θ as) = carriers as := by
    cases as <;> simp only [rawBindTys,carriers,carrier_rawBind_values _ θ ht,carriers_rawBind_values _ θ ht]
end

/-- 値変数の改名は、型引数の列の骨格を変えない。 -/
theorem carriers_rename (ts : List Ty) (ξ : Nat → Nat) : carriers (ts.map (renameTy ξ)) = carriers ts := by
  induction ts with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, carriers, ih, renameTy, carrier_rawBind_values a (renEnv ξ) (fun _ => rfl)]

/-- 値の置換も、型引数の列の骨格を変えない。 -/
theorem carriers_values (ts : List Ty) (ν : Nat → Val) : carriers (ts.map (substTyValues ν)) = carriers ts := by
  induction ts with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, carriers, ih, substTyValues, Ty.bind, carrier_norm,
      carrier_rawBind_values a (valEnv ν) (fun _ => rfl)]

private theorem carriers_length (ts : List Ty) : (carriers ts).length = ts.length := by
  induction ts <;> simp_all [carriers]

/-- 型の制約は要約の表の骨格を読み、各署名の許容は型引数の骨格だけを読む表。 -/
structure CarrierTable (B : Builtins) : Prop where
  summaries : ∃ S, B.sat = ModelConstraints.sat S
  admits : ∀ name sg, B.sig name = some sg →
    ∃ admit : List TParam → List Benitoite.Release.Ty → Prop, ∀ C ts, sg.admits C ts ↔ admit C (carriers ts)

/-- 骨格だけを読む表は、どの核プログラムについても値の改名・置換の四条件を満たす。 -/
theorem CarrierTable.values {B : Builtins} (h : CarrierTable B) (P : Refinement.Program) :
    Builtins.ValueAssumptions P B where
  sat_rename := by
    intro C Γ Δ a p ξ _ _ _ allowed
    obtain ⟨S, same⟩ := h.summaries
    rw [same] at allowed ⊢
    exact (ModelConstraints.sat_rename S _ a p ξ).mpr allowed
  admits_rename := by
    intro name signature C Γ Δ types ξ found _ _ _ allowed
    obtain ⟨admit, reads⟩ := h.admits name signature found
    rw [reads] at allowed ⊢
    rwa [carriers_rename]
  sat_values := by
    intro Ψ Q C Γ Δ Ξ ν a p _ _ allowed
    obtain ⟨S, same⟩ := h.summaries
    rw [same] at allowed ⊢
    exact (ModelConstraints.sat_values S _ a p ν).mpr allowed
  admits_values := by
    intro name signature Ψ Q C Γ Δ Ξ ν types found _ _ allowed
    obtain ⟨admit, reads⟩ := h.admits name signature found
    rw [reads] at allowed ⊢
    rwa [carriers_values]

theorem row_admits_length (row : Row) (C : List TParam) (types : List Ty) :
    row.signature.admits C types ↔ types.length = row.signature.tparams.length := by
  cases row
  · simp [Row.signature, PredicateRows.Entry.signature, List.length_eq_zero_iff]
  · simp [Row.signature, Projection.signature]

/-- 内部行の許容は型引数の個数だけを読むので、内部行を重ねても骨格だけを読む表のままである。 -/
theorem CarrierTable.overlay {base : Builtins} (h : CarrierTable base) (rows : Rows) :
    CarrierTable (Check.predicateOverlay base rows) where
  summaries := h.summaries
  admits := by
    intro name signature found
    rw [overlay_lookup] at found
    cases selected : lookup rows name with
    | some row =>
      simp only [selected, Option.some.injEq] at found
      subst signature
      refine ⟨fun _ carried => carried.length = row.signature.tparams.length, fun C types => ?_⟩
      simp only [row_admits_length, carriers_length]
    | none =>
      simp only [selected] at found
      exact h.admits name signature found

end
end Benitoite.Release.Refinement.Surface.PredicateProjection.Table
