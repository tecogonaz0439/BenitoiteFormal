import Benitoite.Release.Refinement.Surface.LetBindingCompletion
import Benitoite.Release.Refinement.Surface.CheckValueBinding
import Benitoite.Release.Refinement.Surface.Program
import Benitoite.Release.Refinement.RangeScopeAlgebra

namespace Benitoite.Release.Refinement.Surface.LetBindingSource

/-- 補完は範囲を持つ基部をそのまま保つ。 -/
theorem completeLetType_ranges (cs info a e nr) :
    (completeLetType cs info a e).RangesScoped nr ↔ a.RangesScoped nr := by
  unfold completeLetType
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  exact Ty.refineNorm_rangesScoped_iff _ _ _

theorem completeLetType_support (cs info a e atoms) (h : a.Support atoms) :
    (completeLetType cs info a e).Support atoms := by
  unfold completeLetType
  split <;> try exact h
  split <;> try exact h
  split <;> try exact h
  exact (Ty.support_refineNorm_iff _ _ _).mpr h

/-- 実際の元の値・項・sortだけから生成された関係である。 -/
theorem relation_spec {cs a e p} (h : relation? cs a e = some p) :
    ∃ v u s, e.valueOf? = some v ∧ v.toTerm? = some u ∧ a.HasSort s ∧
      p = fieldRelation s (match a.core with | .data d _ => cs d | _ => []) none
        (.var 0) (termBind (fun i => some (.var (i+1))) u) := by
  unfold relation? at h
  split at h
  · rename_i v sort hv hs
    split at h
    · rename_i u hu
      let constructors := match a.core with | .data d _ => cs d | _ => []
      change (if bindingRelationEnabled sort constructors then
        some (fieldRelation sort constructors none (.var 0) (termBind (fun i => some (.var (i+1))) u)) else none) = some p at h
      by_cases enabled : bindingRelationEnabled sort constructors = true
      · rw [ite_eq_left enabled] at h
        exact ⟨v,u,sort,hv,hu,hs,(Option.some.inj h).symm⟩
      · rw [ite_eq_right enabled] at h
        cases h
    · cases h
  · cases h

theorem relation_from_value {cs a e p v u sort} (h : relation? cs a e = some p)
    (hv : e.valueOf? = some v) (hu : v.toTerm? = some u) (hs : a.HasSort sort) :
    p = fieldRelation sort (match a.core with | .data d _ => cs d | _ => []) none
      (.var 0) (termBind (fun i => some (.var (i+1))) u) := by
  obtain ⟨v',u',s',hv',hu',hs',hp⟩ := relation_spec h
  have hveq : v' = v := Option.some.inj (hv'.symm.trans hv)
  subst v'
  have hueq : u' = u := Option.some.inj (hu'.symm.trans hu)
  subst u'
  have hse := Ty.hasSort_unique hs' hs
  subst s'
  exact hp

private theorem sorted_self_iff (Γ : Ctx) (a : Ty) (p : Pred) : p.Sorted Γ (some a) ↔ p.Sorted (some a :: Γ) none := by
  induction p <;> simp_all [Pred.Sorted]

private theorem declared_self_iff (P : Refinement.Program) (C : TypeCtx) (Γ : Ctx) (a : Ty) (p : Pred) : p.Declared P C Γ (some a) ↔ p.Declared P C (Γ.extend a) none := by
  induction p <;> simp_all [Pred.Declared, Ctx.declarationSelf]

/-- 元の項とselfのsortを使って、生成した関係のSortedとWFを構成する。 -/
theorem relation_sorted_wf {cs a e p v u sort Γ} (h : relation? cs a e = some p)
    (hv : e.valueOf? = some v) (hu : v.toTerm? = some u) (hs : a.HasSort sort)
    (ht : u.HasSort Γ sort) : p.Sorted Γ (some a) ∧ p.WF (Γ.length+1) := by
  have hx : (Term.var 0).HasSort (some a :: Γ) sort := ⟨⟨a,rfl,hs.ordinary⟩,a,rfl,hs⟩
  have hy := Term.hasSort_lift ht (some a)
  rw [relation_from_value h hv hu hs]
  have hp := CheckValueBinding.bindingRelation_sorted (cs := match a.core with | .data d _ => cs d | _ => []) hx hy
  exact ⟨(sorted_self_iff _ _ _).mpr hp, by simpa using hp.wf_none⟩

/-- dataの各構成子の所有元と実際の二項の宣言照合を要求する。 -/
theorem relation_declared {P C Γ cs a e p v u sort} (h : relation? cs a e = some p)
    (hv : e.valueOf? = some v) (hu : v.toTerm? = some u) (hs : a.HasSort sort)
    (hd : (termBind (fun i => some (.var (i+1))) u).Declared P C (Γ.extend a))
    (constructors : ∀ c ∈ (match a.core with | .data d _ => cs d | _ => []),
      (Pred.constructorIs (.var 0) c).Declared P C (Γ.extend a) none ∧
      (Pred.constructorIs (termBind (fun i => some (.var (i+1))) u) c).Declared P C (Γ.extend a) none) :
    p.Declared P C Γ (some a) := by
  rw [relation_from_value h hv hu hs]
  apply (declared_self_iff _ _ _ _ _).mpr
  exact CheckValueBinding.bindingRelation_declared _ _ _ _
    (by exact ⟨a.shiftV 1 0,rfl,((Ty.hasSort_shiftV a 1 0 sort).mpr hs).ordinary⟩) hd constructors

theorem relation_entails {cs a e p v u} (h : relation? cs a e = some p)
    (hv : e.valueOf? = some v) (hu : v.toTerm? = some u) (Φ : List Pred) : Entails [] .empty [] Φ (p.open u) := by
  obtain ⟨v',u',sort,hv',hu',hs,hp⟩ := relation_spec h
  have hveq : v' = v := Option.some.inj (hv'.symm.trans hv)
  subst v'
  have hueq : u' = u := Option.some.inj (hu'.symm.trans hu)
  subst u'
  rw [hp, fieldRelation_open_binding]
  exact CheckValueBinding.bindingReflCertificate_entails _ _ _ _

/-- 形成の前提は生成された述語自身の既存判断であり、由来の真偽ではない。 -/
theorem completeLetType_formation {P C Γ cs info a e} (ha : Ty.Annotation P C Γ a)
    (formed : ∀ p, relation? cs a e = some p →
      p.Sorted Γ (some a) ∧ p.WF (Γ.length+1) ∧ p.Declared P C Γ (some a)) :
    Ty.Annotation P C Γ (completeLetType cs info a e) := by
  unfold completeLetType
  split <;> try exact ha
  split <;> try exact ha
  rename_i p hp
  split <;> try exact ha
  obtain ⟨v,u,sort,hv,hu,hs,he⟩ := relation_spec hp
  have hf := formed p hp
  exact ⟨Ty.wf_refineNorm ha.wf hf.2.1 hs.notContCore,
    Ty.sorted_refineNorm ha.sorted hf.1, Ty.declared_refineNorm ha.declared hf.2.2⟩

theorem completeLetType_formation_open {P ks C Γ cs info a e} (ha : Ty.AnnotationR P ks C Γ a)
    (formed : ∀ p, relation? cs a e = some p →
      p.Sorted Γ (some a) ∧ p.WF (Γ.length+1) ∧ p.Declared P C Γ (some a)) :
    Ty.AnnotationR P ks C Γ (completeLetType cs info a e) := by
  unfold completeLetType
  split <;> try exact ha
  split <;> try exact ha
  rename_i p hp
  split <;> try exact ha
  obtain ⟨v,u,sort,hv,hu,hs,he⟩ := relation_spec hp
  have hf := formed p hp
  exact ⟨Ty.wf_refineNorm ha.wf hf.2.1 hs.notContCore,
    Ty.sorted_refineNorm ha.sorted hf.1, Ty.declared_refineNorm ha.declared hf.2.2⟩

theorem completeLetType_typed {D B op Q Δ C Γ Φ R pos cs info a e ε}
    (he : HasTypeQ D B op Q Δ C Γ Φ R pos e a ε) (ha : Ty.Annotation D.core C Γ a)
    (formed : ∀ p, relation? cs a e = some p →
      p.Sorted Γ (some a) ∧ p.WF (Γ.length+1) ∧ p.Declared D.core C Γ (some a)) :
    HasTypeQ D B op Q Δ C Γ Φ R pos e (completeLetType cs info a e) ε := by
  unfold completeLetType
  split <;> try exact he
  split <;> try exact he
  rename_i p hp
  split <;> try exact he
  obtain ⟨v,u,sort,hv,hu,hs,hp'⟩ := relation_spec hp
  have hf := formed p hp
  have ht : Ty.Annotation D.core C Γ (a.refineNorm p) :=
    ⟨Ty.wf_refineNorm ha.wf hf.2.1 hs.notContCore,
      Ty.sorted_refineNorm ha.sorted hf.1, Ty.declared_refineNorm ha.declared hf.2.2⟩
  apply HasTypeQ.E_Sub (.E_Refine he hv hu hs hf.1 hf.2.1 (relation_entails hp hv hu _) ha hf.2.2)
    (.convert (Ty.norm_refineNorm a p).symm) _ ht
  constructor
  · intro atom h; exact ⟨atom,h,Atom.Covers.refl _⟩
  · intro t h; exact h

theorem completeLetType_open_typed {D B ks op Q Δ C Γ Φ R pos cs info a e ε}
    (he : OpenSurface.HasTypeQ D B ks op Q Δ C Γ Φ R pos e a ε) (ha : Ty.AnnotationR D.core ks C Γ a)
    (formed : ∀ p, relation? cs a e = some p →
      p.Sorted Γ (some a) ∧ p.WF (Γ.length+1) ∧ p.Declared D.core C Γ (some a)) :
    OpenSurface.HasTypeQ D B ks op Q Δ C Γ Φ R pos e (completeLetType cs info a e) ε := by
  unfold completeLetType
  split <;> try exact he
  split <;> try exact he
  rename_i p hp
  split <;> try exact he
  obtain ⟨v,u,sort,hv,hu,hs,hp'⟩ := relation_spec hp
  have hf := formed p hp
  have ht : Ty.AnnotationR D.core ks C Γ (a.refineNorm p) :=
    ⟨Ty.wf_refineNorm ha.wf hf.2.1 hs.notContCore,
      Ty.sorted_refineNorm ha.sorted hf.1, Ty.declared_refineNorm ha.declared hf.2.2⟩
  apply OpenSurface.HasTypeQ.E_Sub (.E_Refine he hv hu hs hf.1 hf.2.1 (relation_entails hp hv hu _) ha hf.2.2)
    (.convert (Ty.norm_refineNorm a p).symm) _ ht
  constructor
  · intro atom h; exact ⟨atom,h,Atom.Covers.refl _⟩
  · intro t h; exact h

/-- 続きは、補完した同じ型を持つ文脈で型付ける。 -/
theorem completeLet_typed {D B op Q Δ C Γ Φ R pos cs info seed e rest result ε k}
    (he : HasTypeQ D B op Q Δ C Γ Φ R .other e (completeLetType cs info seed e) ε)
    (hr : HasBlockQ D B op Q (localExtend 1 Δ) C (Γ.extend (completeLetType cs info seed e))
      (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) pos rest (result.shiftV 1 0) (Eff.shiftV 1 0 ε))
    (hd : result.Declared D.core C Γ) :
    HasBlockQ D B op Q Δ C Γ Φ R pos (completeLet cs info k seed e rest) result ε := .B_Bind he hr hd

theorem completeLastLet_typed {D B op Q Δ C Γ Φ R pos cs info seed e ε k}
    (he : HasTypeQ D B op Q Δ C Γ Φ R .other e (completeLetType cs info seed e) ε) :
    HasBlockQ D B op Q Δ C Γ Φ R pos (completeLastLet cs info k seed e) (.base .unit) ε := .B_LastBind he

theorem completeLet_open_typed {D B ks op Q Δ C Γ Φ R pos cs info seed e rest result ε k}
    (he : OpenSurface.HasTypeQ D B ks op Q Δ C Γ Φ R .other e (completeLetType cs info seed e) ε)
    (hr : OpenSurface.HasBlockQ D B ks op Q (localExtend 1 Δ) C (Γ.extend (completeLetType cs info seed e))
      (Φ.map Pred.lift) (R.map (Ty.shiftV 1 0)) pos rest (result.shiftV 1 0) (Eff.shiftV 1 0 ε))
    (hd : result.Declared D.core C Γ) :
    OpenSurface.HasBlockQ D B ks op Q Δ C Γ Φ R pos (completeLet cs info k seed e rest) result ε := .B_Bind he hr hd

theorem completeLastLet_open_typed {D B ks op Q Δ C Γ Φ R pos cs info seed e ε k}
    (he : OpenSurface.HasTypeQ D B ks op Q Δ C Γ Φ R .other e (completeLetType cs info seed e) ε) :
    OpenSurface.HasBlockQ D B ks op Q Δ C Γ Φ R pos (completeLastLet cs info k seed e) (.base .unit) ε := .B_LastBind he

theorem completeExprs_length (cs table path es) :
    (completeExprs cs table path es).length = es.length := by
  cases es with
  | nil => rfl
  | cons e es => simpa only [completeExprs, Exprs.length] using congrArg Nat.succ (completeExprs_length cs table _ es)

theorem completeHoles_types (cs table path args) :
    (completeHoles cs table path args).holeTypes = args.holeTypes := by
  cases args with
  | nil => rfl
  | expr l i e rest => exact completeHoles_types cs table _ rest
  | hole l i t rest => exact congrArg (t :: ·) (completeHoles_types cs table _ rest)

theorem completeHoles_positions (cs table path args) :
    (completeHoles cs table path args).positions = args.positions := by
  cases args with
  | nil => rfl
  | expr l i e rest => exact congrArg (i :: ·) (completeHoles_positions cs table _ rest)
  | hole l i t rest => exact congrArg (i :: ·) (completeHoles_positions cs table _ rest)

theorem completeHoles_names (cs table path args names) :
    (completeHoles cs table path args).holeNames names = args.holeNames names := by
  cases args with
  | nil => rfl
  | expr l i e rest => exact completeHoles_names cs table _ rest names
  | hole l i t rest => simp only [completeHoles, HoleArgs.holeNames]; rw [completeHoles_names]

theorem completeExprs_values (cs table path es) :
    (completeExprs cs table path es).values? = es.values? := by
  cases es with
  | nil => rfl
  | cons e es => simp only [completeExprs, Exprs.values_nil, Exprs.values_cons, completeExpr_argValueOf, completeExprs_values cs table _ es]
termination_by structural es

theorem completeExpr_callComp (cs table path shift inserted e callee positions values) :
    callComp shift inserted (completeExpr cs table path e) callee positions values =
      callComp shift inserted e callee positions values := by
  simp only [callComp, completeExpr_directCallee]

theorem completeExpr_callArgs (cs table path shift e callee positions values) :
    callArgs shift (completeExpr cs table path e) callee positions values =
      callArgs shift e callee positions values := by
  simp only [callArgs, completeExpr_directCallee]

theorem completeExprs_compilePlan (cs table path es values) :
    (completeExprs cs table path es).compilePlan values = es.compilePlan values := by
  cases es with
  | nil => rfl
  | cons e es =>
    cases values with
    | nil => simp only [Exprs.compilePlan,List.zipWith_nil_left,List.zipWith_nil_right]
    | cons v vs =>
      simp only [completeExprs,Exprs.compilePlan,Exprs.argPlan,completeExpr_argValueOf,List.zipWith_cons_cons]
      cases he : e.argValueOf? <;> simp only [he]
      all_goals
        congr 1
        exact completeExprs_compilePlan cs table _ es vs
termination_by structural es

theorem completeExpr_desugarCall (cs table path headPath e callee positions args values) :
    desugarCall (completeExpr cs table headPath e) callee positions (completeExprs cs table path args) values =
      desugarCall e callee positions args values := by
  simp only [desugarCall, callValues?, completeExpr_directCallee, completeExprs_values,
    completeExpr_callArgs, completeExpr_callComp, completeExprs_compilePlan]

theorem completeExprs_heads (cs table path es) :
    directHeads (completeExprs cs table path es) = directHeads es := by
  cases es with
  | nil => rfl
  | cons e es => simp only [completeExprs, directHeads, completeExpr_directCallee, completeExprs_heads]

theorem complete_directValueCall (cs table path e hp args) :
    directValueCall? (completeExpr cs table path e) (completeHoles cs table hp args) = directValueCall? e args := by
  cases e <;> try rfl
  case tryResultDie t ok err d m exit e message => cases message <;> rfl
  case tryOptionDie t sc nc exit e message => cases message <;> rfl
  case primName b ts es rs =>
    cases args with
    | nil => rfl
    | hole _ _ _ _ => rfl
    | expr l i e rest =>
      cases l with
      | some _ => rfl
      | none =>
        cases i with
        | succ _ => rfl
        | zero =>
          cases rest with
          | nil => simp only [completeHoles, completeExpr, directValueCall?, completeExpr_valueOf]
          | hole _ _ _ _ => rfl
          | expr l i e rest =>
            cases l with
            | some _ => rfl
            | none =>
              cases i with
              | zero => rfl
              | succ i =>
                cases i with
                | succ _ => rfl
                | zero => cases rest <;> simp only [completeHoles, completeExpr, directValueCall?, completeExpr_valueOf]

set_option maxHeartbeats 2400000 in
mutual
  theorem completeExpr_desugar_eq (cs table path prim p e) :
      desugarExpr prim p (completeExpr cs table path e) = desugarExpr prim p e := by
    cases e with
    | constE a e =>
      simp only [completeExpr, desugarExpr]
    | paren e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeExpr, desugarExpr, h0]
    | block b =>
      have h0 (position : Position) := completeBlock_desugar_eq cs table (path ++ [0]) prim position b
      simp only [completeExpr, desugarExpr, h0]
    | builderOp op i es k =>
      have h0 := completeExprs_desugar_eq cs table (path ++ [0]) prim es
      simp only [completeExpr, desugarExpr, h0]
    | conCall c ts es =>
      have h0 := completeExprs_desugar_eq cs table (path ++ [0]) prim es
      simp only [completeExpr, desugarExpr, h0, completeExprs_length, completeExprs_fieldValues]
    | record c ts positions es =>
      have h0 := completeExprs_desugar_eq cs table (path ++ [0]) prim es
      simp only [completeExpr, desugarExpr, h0, completeExprs_length, completeExprs_fieldValues]
    | recordUpdate c ts n positions e es =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 := completeExprs_desugar_eq cs table (path ++ [1]) prim es
      simp only [completeExpr, desugarExpr, h0, h1, completeExprs_length]
    | call f labels positions es =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position f
      have h1 := completeExprs_desugar_eq cs table (path ++ [1]) prim es
      simp only [completeExpr, desugarExpr, h0, h1, completeExpr_desugarCall]
    | pipe e f =>
      have hl (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have hr (position : Position) := completeExpr_desugar_eq cs table (path ++ [1]) prim position f
      have hd :
          Comp.letIn (desugarExpr prim .other (completeExpr cs table (path ++ [0]) e))
            (callComp 1 [.var 0] (completeExpr cs table (path ++ [1]) f)
              (desugarExpr prim .other (completeExpr cs table (path ++ [1]) f)) [] []) =
          Comp.letIn (desugarExpr prim .other e)
            (callComp 1 [.var 0] f (desugarExpr prim .other f) [] []) := by
        rw [hl, completeExpr_callComp, hr]
      cases f with
      | conCall c ts args =>
        have ha := completeExprs_desugar_eq cs table (path ++ [1] ++ [0]) prim args
        simp only [completeExpr, desugarExpr, hl, ha]
      | call f labels positions args =>
        have hf (position : Position) := completeExpr_desugar_eq cs table (path ++ [1] ++ [0]) prim position f
        have ha := completeExprs_desugar_eq cs table (path ++ [1] ++ [1]) prim args
        simp only [completeExpr, desugarExpr, hl, hf, ha, completeExpr_callComp]
      | conValue c ts ns ps => simp only [completeExpr, desugarExpr, hl]
      | tryResultDie t ok err d m exit e message =>
        cases message <;> exact hd
      | tryOptionDie t sc nc exit e message =>
        cases message <;> exact hd
      | _ => exact hd
    | partialCall f names args ret eff =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position f
      have h1 (count : Nat) := completeHoles_desugar_eq cs table (path ++ [1]) prim count args
      simp only [completeExpr, desugarExpr, h0, h1, completeHoles_types, completeHoles_positions, completeHoles_names, completeExpr_callArgs, complete_directValueCall]
    | partialCon c ts args =>
      have h0 (count : Nat) := completeHoles_desugar_eq cs table (path ++ [0]) prim count args
      simp only [completeExpr, desugarExpr, h0, completeHoles_types, completeHoles_positions, completeHoles_names]
    | binary op t e f =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeExpr_desugar_eq cs table (path ++ [1]) prim position f
      simp only [completeExpr, desugarExpr, h0, h1]
    | neg t e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeExpr, desugarExpr, h0]
    | not e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeExpr, desugarExpr, h0]
    | and e f =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeExpr_desugar_eq cs table (path ++ [1]) prim position f
      simp only [completeExpr, desugarExpr, h0, h1]
    | or e f =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeExpr_desugar_eq cs table (path ++ [1]) prim position f
      simp only [completeExpr, desugarExpr, h0, h1]
    | list t es =>
      have h0 := completeExprs_desugar_eq cs table (path ++ [0]) prim es
      simp only [completeExpr, desugarExpr, h0]
    | listSpread t f before e after =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position f
      have h1 := completeExprs_desugar_eq cs table (path ++ [1]) prim before
      have h2 (position : Position) := completeExpr_desugar_eq cs table (path ++ [2]) prim position e
      have h3 := completeExprs_desugar_eq cs table (path ++ [3]) prim after
      simp only [completeExpr, desugarExpr, h1, h2, h3, completeExpr_directCallee, completeExprs_length]
    | interpolation parts es fs =>
      have h0 := completeExprs_desugar_eq cs table (path ++ [0]) prim es
      have h1 := completeExprs_desugar_eq cs table (path ++ [1]) prim fs
      simp only [completeExpr, desugarExpr, h0, completeExprs_heads]
    | lam ns ps r ef b =>
      have h0 (position : Position) := completeBlock_desugar_eq cs table (path ++ [0]) prim position b
      simp only [completeExpr, desugarExpr, h0]
    | ite e b c =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position b
      have h2 (position : Position) := completeBlock_desugar_eq cs table (path ++ [2]) prim position c
      simp only [completeExpr, desugarExpr, h0, h1, h2]
    | elseIf e b f =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position b
      have h2 (position : Position) := completeExpr_desugar_eq cs table (path ++ [2]) prim position f
      simp only [completeExpr, desugarExpr, h0, h1, h2]
    | ifOnly e b =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position b
      simp only [completeExpr, desugarExpr, h0, h1]
    | matchE t e arms =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeArms_desugar_eq cs table (path ++ [1]) prim position arms
      simp only [completeExpr, desugarExpr, h0, h1]
    | returnE t e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeExpr, desugarExpr, h0]
    | tryResult ts ok err e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeExpr, desugarExpr, h0]
    | tryOption ts someCon noneCon e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeExpr, desugarExpr, h0]
    | tryResultDie t ok err d m exit e message =>
      cases message with
      | none =>
        have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
        simp only [completeExpr, desugarExpr, h0]
      | some m =>
        have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
        have h1 (position : Position) := completeExpr_desugar_eq cs table (path ++ [1]) prim position m
        simp only [completeExpr, desugarExpr, h0, h1]
    | tryOptionDie t someCon noneCon exit e message =>
      cases message with
      | none =>
        have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
        simp only [completeExpr, desugarExpr, h0]
      | some m =>
        have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
        have h1 (position : Position) := completeExpr_desugar_eq cs table (path ++ [1]) prim position m
        simp only [completeExpr, desugarExpr, h0, h1]
    | withE o e b =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position b
      simp only [completeExpr, desugarExpr, h0, h1]
    | lazyE b =>
      have h0 (position : Position) := completeBlock_desugar_eq cs table (path ++ [0]) prim position b
      simp only [completeExpr, desugarExpr, h0]
    | handleE b clauses =>
      have h0 (position : Position) := completeBlock_desugar_eq cs table (path ++ [0]) prim position b
      have h1 := completeClauses_desugar_eq cs table (path ++ [1]) prim clauses
      simp only [completeExpr, desugarExpr, h0, h1]
    | handleFail t r b c =>
      have h0 (position : Position) := completeBlock_desugar_eq cs table (path ++ [0]) prim position b
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position c
      simp only [completeExpr, desugarExpr, h0, h1]
    | resume k e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeExpr, desugarExpr, h0]
    | _ => rfl
  termination_by sizeOf e
  decreasing_by all_goals simp_wf <;> omega

  theorem completeExprs_desugar_eq (cs table path prim es) :
      desugarExprs prim (completeExprs cs table path es) = desugarExprs prim es := by
    cases es with
    | nil => rfl
    | cons e es =>
      have he := completeExpr_desugar_eq cs table (path ++ [0]) prim .other e
      have hr := completeExprs_desugar_eq cs table (path ++ [1]) prim es
      simp only [completeExprs, desugarExprs, he, hr]
  termination_by sizeOf es
  decreasing_by all_goals simp_wf <;> omega

  theorem completeHoles_desugar_eq (cs table path prim n args) :
      desugarHoleArgs prim n (completeHoles cs table path args) = desugarHoleArgs prim n args := by
    cases args with
    | nil => rfl
    | expr l i e rest =>
      have he := completeExpr_desugar_eq cs table (path ++ [0]) prim .other e
      have hr := completeHoles_desugar_eq cs table (path ++ [1]) prim n rest
      simp only [completeHoles, desugarHoleArgs, he, hr]
    | hole l i t rest =>
      have hr := completeHoles_desugar_eq cs table (path ++ [0]) prim n rest
      simp only [completeHoles, desugarHoleArgs, completeHoles_types, hr]
  termination_by sizeOf args
  decreasing_by all_goals simp_wf <;> omega

  theorem completeArms_desugar_eq (cs table path prim p arms) :
      desugarArms prim p (completeArms cs table path arms) = desugarArms prim p arms := by
    cases arms with
    | nil => rfl
    | cons alts guard body rest =>
      cases guard with
      | none =>
        have hb := completeBlock_desugar_eq cs table (path ++ [0]) prim p body
        have hr := completeArms_desugar_eq cs table (path ++ [1]) prim p rest
        simp only [completeArms, desugarArms, hb, hr]
      | some e =>
        have he := completeExpr_desugar_eq cs table (path ++ [0]) prim .other e
        have hb := completeBlock_desugar_eq cs table (path ++ [1]) prim p body
        have hr := completeArms_desugar_eq cs table (path ++ [2]) prim p rest
        simp only [completeArms, desugarArms, he, hb, hr]
  termination_by sizeOf arms
  decreasing_by all_goals simp_wf <;> omega

  theorem completeClauses_desugar_eq (cs table path prim clauses) :
      desugarClauses prim (completeClauses cs table path clauses) = desugarClauses prim clauses := by
    cases clauses with
    | nil => rfl
    | cons op n nt body rest nd nr =>
      have hb := completeBlock_desugar_eq cs table (path ++ [0]) prim .other body
      have hr := completeClauses_desugar_eq cs table (path ++ [1]) prim rest
      simp only [completeClauses, desugarClauses, hb, hr]
  termination_by sizeOf clauses
  decreasing_by all_goals simp_wf <;> omega

  theorem completeBlock_desugar_eq (cs table path prim p body) :
      desugarBlock prim p (completeBlock cs table path body) = desugarBlock prim p body := by
    cases body with
    | builderBind k rest =>
      have h0 (position : Position) := completeBlock_desugar_eq cs table (path ++ [0]) prim position rest
      simp only [completeBlock, desugarBlock , h0]
    | empty =>
      simp only [completeBlock, desugarBlock]
    | last e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeBlock, desugarBlock , h0]
    | lastBind k a e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeBlock, desugarBlock , h0]
    | lastDiscard e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeBlock, desugarBlock , h0]
    | bind k a e rest =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position rest
      simp only [completeBlock, desugarBlock , h0, h1]
    | discard e rest =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position rest
      simp only [completeBlock, desugarBlock , h0, h1]
    | seq e rest =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position rest
      simp only [completeBlock, desugarBlock , h0, h1]
    | lastPat k pat a e =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      simp only [completeBlock, desugarBlock , h0]
    | bindPat k pat a e rest =>
      have h0 (position : Position) := completeExpr_desugar_eq cs table (path ++ [0]) prim position e
      have h1 (position : Position) := completeBlock_desugar_eq cs table (path ++ [1]) prim position rest
      simp only [completeBlock, desugarBlock , h0, h1]
  termination_by sizeOf body
  decreasing_by all_goals simp_wf <;> omega
end

theorem completeProgram_lookup (prim info p f) :
    (completeProgram info p).lookupFun (desugarDef prim) (@accessorDef) testerDef f =
      p.lookupFun (desugarDef prim) (@accessorDef) testerDef f := by
  cases h : p.defs f <;> simp [completeProgram, Program.lookupFun, h, desugarDef, completeBlock_desugar_eq]

theorem completeImpl_desugar_eq (cs : DataName → List ConName) (info : ProgramSource) (i : ImplName) (prim : OpPrim) (d : ImplDecl) :
    desugarImpl prim {d with methods := fun m => (d.methods m).map (completeBlock cs (info.methods i m) [])} =
      desugarImpl prim d := by
  unfold desugarImpl
  congr 1
  funext m
  cases h : d.methods m <;> simp [h, completeBlock_desugar_eq]

theorem completeProgram_desugar_eq (info p prim) :
    desugarProgram prim (completeProgram info p) = desugarProgram prim p := by
  have hf := funext (completeProgram_lookup prim info p)
  have hi : (fun i => ((completeProgram info p).impls i).map (desugarImpl prim)) =
      (fun i => (p.impls i).map (desugarImpl prim)) := by
    funext i
    cases h : p.impls i <;> simp [completeProgram, h, completeImpl_desugar_eq]
  unfold desugarProgram
  rw [hf, hi]
  rfl

end Benitoite.Release.Refinement.Surface.LetBindingSource
