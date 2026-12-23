import Benitoite.Release.Refinement.Surface.ScopedProof
import Benitoite.Release.Refinement.Surface.OpenSurface

/-! # 範囲文脈を持つ表層の脱糖の有効範囲の保存 -/
namespace Benitoite.Release.Refinement.Surface.OpenSurface

variable {B : Builtins} {nr : Nat} {ks : List Scope.Domain.Kind}

private theorem clause_extendMany_length (Γ : Ctx) (ps : List Ty) :
    (Γ.extendMany ps).length = Γ.length + ps.length := by
  induction ps generalizing Γ with
  | nil => simp [Ctx.extendMany]
  | cons a ps ih => simp [Ctx.extendMany, ih, Ctx.extend, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem clause_context_length (sg : OpSig) (Γ : Ctx) (t : Ty) (e : Eff) :
    (sg.context Γ t e).length = Γ.length + sg.params.length + 1 := by
  simp [OpSig.context, Ctx.extend, clause_extendMany_length, Ctx.shiftE, Ctx.shiftEAt]

theorem CallHeadTy.direct {D Q C Γ f t ds} (h : CallHeadTy D B ks Q C Γ f t ds) :
    ∃ hd, directCallee f = some hd := by
  cases h <;> exact ⟨_, rfl⟩

theorem HasTypesQ.length {D op Q Δ C Γ Φ R} : ∀ {es as ε}, HasTypesQ D B ks op Q Δ C Γ Φ R es as ε → es.length = as.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h => by simp [Exprs.length, HasTypesQ.length h]

theorem JoinTy.scoped {nr : Nat} {D Γ0 tadd k Γ' Φ' depth left rest e b} {op : OpPrim} {nt ne : Nat}
    (h : JoinTy D B ks C Γ0 tadd k Γ' Φ' depth left rest e) (hop : op (.binary .add) (.base .string) = some (b, [])) :
    ∀ {n m : Nat}, left.SourceScoped nr nt ne m → scopedValues nr nt ne n rest → n + depth = m →
      (joinStringFrom op depth left rest).SourceScoped nr nt ne m := by
  induction h with
  | last _ _ _ =>
    intro n m hl hr hm
    rw [joinStringFrom, hop]
    exact ⟨⟨trivial, trivial, fun _ h => by cases h⟩, hl, hm ▸ valShift_scoped _ hr.1, trivial⟩
  | step _ _ _ _ _ ih =>
    intro n m hl hr hm
    rw [joinStringFrom, hop]
    exact ⟨⟨⟨trivial, trivial, fun _ h => by cases h⟩, hl, hm ▸ valShift_scoped _ hr.1, trivial⟩,
      ih var0_scoped hr.2 (by omega)⟩

theorem JoinPartsTy.scoped {nr : Nat} {D Γ0 op k Γ' Φ' acc e} {nt ne m : Nat} (h : JoinPartsTy D B ks Q C Γ0 op k Γ' Φ' acc e)
    (hacc : scopedValues nr nt ne m acc) : (joinStringParts op acc).SourceScoped nr nt ne m := by
  cases h with
  | empty => trivial
  | single _ _ => exact hacc.1
  | many hop _ hj => exact hj.scoped hop hacc.1 hacc.2 (Nat.add_zero _)

theorem InterpTy.scoped {nr : Nat} {D Γ0 op k Γ' Φ' ps vs fs acc e} {nt ne nv : Nat}
    (h : InterpTy D B ks Q C Γ0 op k Γ' Φ' ps vs fs acc e) :
    fs.Scoped nt ne nv (nr := nr) → scopedValues nr nt ne (nv + k) vs → scopedValues nr nt ne (nv + k) acc →
      (interpolate op ps vs ((directHeads fs).map (CallHead.rename (· + k))) acc).SourceScoped nr nt ne (nv + k) := by
  induction h with
  | done hj => intro _ _ hacc; exact hj.scoped hacc
  | @text k Γ' Φ' s ps vs fs acc e _ ih =>
    intro hf hvs hacc
    refine ih hf hvs ?_
    split
    · exact hacc
    · exact scopedValues_append hacc ⟨trivial, trivial⟩
  | stringExpr _ ih =>
    intro hf hvs hacc
    exact ih hf hvs.2 (scopedValues_append hacc ⟨hvs.1, trivial⟩)
  | converted hh _ _ _ _ _ ih =>
    intro hf hvs hacc
    obtain ⟨hd, hdc⟩ := hh.direct
    simp only [directHeads, hdc, Option.getD_some, List.map_cons, interpolate]
    rw [heads_rename]
    refine ⟨directCallee_scoped_ranges hf.1 hdc ⟨hvs.1, trivial⟩, ?_⟩
    have := ih hf.2 (by simpa [Nat.add_assoc] using renameOne_scoped hvs.2)
      (by simpa [Nat.add_assoc] using scopedValues_append (vs := Val.renameList (· + 1) _) (ws := [.var 0]) (renameOne_scoped hacc) ⟨var0_scoped, trivial⟩)
    simpa [Nat.add_assoc] using this
  | formatted hh _ _ _ _ _ ih =>
    intro hf hvs hacc
    obtain ⟨hd, hdc⟩ := hh.direct
    simp only [directHeads, hdc, Option.getD_some, List.map_cons, interpolate]
    rw [heads_rename]
    refine ⟨directCallee_scoped_ranges hf.1 hdc ⟨hvs.1, formatArguments_scoped _⟩, ?_⟩
    have := ih hf.2 (by simpa [Nat.add_assoc] using renameOne_scoped hvs.2)
      (by simpa [Nat.add_assoc] using scopedValues_append (vs := Val.renameList (· + 1) _) (ws := [.var 0]) (renameOne_scoped hacc) ⟨var0_scoped, trivial⟩)
    simpa [Nat.add_assoc] using this

attribute [local simp] Ctx.extend Ctx.extendNone bindParams hideConts failureContext OpSig.context
  Ctx.extendMany_length Ctx.shiftE Ctx.shiftEAt

set_option maxHeartbeats 400000 in
theorem HasTypeQ.scoped {nr : Nat} {D op Q Δ C Γ Φ R p e a ε ne}
      (h : HasTypeQ D B ks op Q Δ C Γ Φ R p e a ε) (hs : e.Scoped C.length ne Γ.length (nr := nr)) :
      (desugarExpr op p e).SourceScoped nr C.length ne Γ.length := by
    exact HasTypeQ.rec
      (motive_1 := fun ks op Q Δ C Γ Φ R p e a ε _ => ∀ {nr ne : Nat}, e.Scoped C.length ne Γ.length (nr := nr) → (desugarExpr op p e).SourceScoped nr C.length ne Γ.length)
      (motive_2 := fun ks op Q Δ C Γ Φ R es as ε _ => ∀ {nr ne : Nat}, es.Scoped C.length ne Γ.length (nr := nr) → ∀ m ∈ desugarExprs op es, m.SourceScoped nr C.length ne Γ.length)
      (motive_3 := fun ks op Q Δ C Γ Φ R es a ε _ => True)
      (motive_4 := fun ks op Q Δ C Γ Φ R args as ε _ => ∀ {nr ne : Nat} {holes : Option Nat}, args.Scoped C.length ne Γ.length (nr := nr) (holes := holes) → ∀ m ∈ fixedComps op args, m.SourceScoped nr C.length ne Γ.length)
      (motive_5 := fun ks op Q Δ C Γ Φ R p arms a b ε _ => ∀ {nr ne : Nat}, arms.Scoped C.length ne Γ.length (nr := nr) → scopedArms nr C.length ne Γ.length (desugarArms op p arms))
      (motive_6 := fun ks op Q Δ C Γ Φ R εb cs t ε _ => ∀ {nr ne : Nat}, cs.Scoped C.length ne Γ.length (nr := nr) → scopedClauses nr C.length ne Γ.length (desugarClauses op cs))
      (motive_7 := fun ks op Q Δ C Γ Φ R p body a ε _ => ∀ {nr ne : Nat}, body.Scoped C.length ne Γ.length (nr := nr) → (desugarBlock op p body).SourceScoped nr C.length ne Γ.length)
      (fun {ks op Q Δ C Γ Φ R p builderOp i args kind as ε} _ _ _ hargs _ ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs.2.2
        have hl := (desugarExprs_length op _).trans (HasTypesQ.length hargs)
        simp only [desugarExpr, sequence]
        refine letChain_scoped _ 0 _ hms ?_
        rw [show (fun x => x + (desugarExprs op _).length) = shiftIndex (desugarExprs op _).length 0 from
          (shiftIndex_add _).symm]
        exact ⟨hs.2.1.shiftV _ 0, (show _ < _ by have := hs.1; omega), by simpa using boundVars_scoped _ Γ.length⟩)
      (fun {ks op Q Δ C Γ Φ R p i a} _ _ => by
        intro nr ne hs
        exact hs)
      (fun {ks op Q Δ C Γ Φ R p a body} hb ih_hb => by
        intro nr ne hs
        simpa [desugarExpr] using ih_hb (nr := nr) (by simpa [Expr.Scoped] using hs))
      (fun {ks op Q Δ C Γ Φ R p f ts es rs t} _ => by
        intro nr ne hs
        exact hs)
      (fun {ks op Q Δ C Γ Φ R p f ts es ds names ps rt et rs t r ε r' e'} _ hn _ _ _ _ hi => by
        intro nr ne hs
        simp only [desugarExpr, dictLam, hi, ite_true]
        refine ⟨hn, outerParams_scoped ps 0 hs.2.2.2.2.1 hi, ⟨scopedTypes_shiftTs _ hs.1, scopedRows_shiftEs _ hs.2.1, hs.2.2.2.2.2.1⟩,
          scopedValues_append ?_ (boundVars_scoped _ _)⟩
        have := scopedValues.shift (k := (outerParams ps 0).length) (c := 0) (Nat.zero_le _) (DictEv.ScopedList.toValList_ranges (nr := nr) hs.2.2.1)
        simpa only [shiftIndex_add] using this)
      (fun {ks op Q Δ C Γ Φ R p d m ss es us names ps rt et xs t r ε r' e'} _ hn _ _ _ _ hi => by
        intro nr ne hs
        simp only [desugarExpr, dictLam, hi, ite_true]
        refine ⟨hn, outerParams_scoped ps 0 hs.2.2.2.2.2.1 hi, ?_, scopedTypes_shiftTs _ hs.2.1, scopedRows_shiftEs _ hs.2.2.1,
          scopedValues_append ?_ (boundVars_scoped _ _), hs.2.2.2.2.2.2.1⟩
        · have := Val.SourceScoped.shift (k := (outerParams ps 0).length) (c := 0) (Nat.zero_le _) (DictEv.Scoped.toVal_ranges (nr := nr) hs.1)
          simpa only [shiftIndex_add] using this
        · have := scopedValues.shift (k := (outerParams ps 0).length) (c := 0) (Nat.zero_le _) (DictEv.ScopedList.toValList_ranges (nr := nr) hs.2.2.2.1)
          simpa only [shiftIndex_add] using this)
      (fun {ks op Q Δ C Γ Φ R p b ts es rs t} _ => by
        intro nr ne hs
        exact hs)
      (fun {ks op Q Δ C Γ Φ R p t e} _ _ _ _ => by
        intro nr ne hs
        exact hs)
      (fun {ks op Q Δ C Γ Φ R p E t body clause eb rest ec} hb _ _ _ _ _ hcl ih_hb ih_hcl => by
        intro nr ne hs
        exact ⟨ih_hb (nr := nr) hs.2.1, hs.1, by simpa using ih_hcl (nr := nr) (by simpa using hs.2.2), trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p o ts xs t} _ => by
        intro nr ne hs
        exact hs)
      (fun {ks op Q Δ C Γ Φ R p o ts ds names ps rt et xs t r ε r' e'} _ hn _ _ _ _ hi => by
        intro nr ne hs
        simp only [desugarExpr, dictLam, hi, ite_true]
        refine ⟨hn, outerParams_scoped ps 0 hs.2.2.2.1 hi, ⟨scopedTypes_shiftTs _ hs.1, hs.2.2.2.2.1⟩, scopedValues_append ?_ (boundVars_scoped _ _)⟩
        have := scopedValues.shift (k := (outerParams ps 0).length) (c := 0) (Nat.zero_le _) (DictEv.ScopedList.toValList_ranges (nr := nr) hs.2.1)
        simpa only [shiftIndex_add] using this)
      (fun {ks op Q Δ C Γ Φ R p e names ps ret eff t ds r' e'} hsig hh hn hdep _ _ _ _ _ => by
        intro nr ne hs
        obtain ⟨_, hdc⟩ := hh.direct
        rw [desugarExpr_dictValue hsig hdc, dictLam, if_neg (by simp [hdep])]
        exact ⟨hs.dictValue hsig hdep, by
          rw [telBinders_signatureTel _ _ _ _ hn.1]
          exact directCallee_scoped_ranges hs hdc (boundVars_scoped _ _)⟩)
      (fun {ks op Q Δ C Γ Φ R p f d ts} _ _ _ _ => by
        intro nr ne hs
        exact hs)
      (fun {ks op Q Δ C Γ Φ R p c cd ts} _ _ _ _ _ => by
        intro nr ne hs
        exact ⟨hs, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p c cd ts names ps} _ _ _ _ _ _ _ _ _ _ _ => by
        intro nr ne hs
        exact ⟨hs.2.1, hs.2.2, scopedTypes_shiftTs _ hs.1, boundVars_scoped _ _⟩)
      (fun {ks op Q Δ C Γ Φ R p e a q v t s ε} he _ _ _ _ _ _ _ _ ih_he => by
        intro nr ne hs
        exact ih_he (nr := nr) hs)
      (fun {ks op Q Δ C Γ Φ R p l} _ => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p n}  => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p x}  => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p n scale} _ => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p n} _ => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p n} _ => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p n} _ => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p bits}  => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p}  => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p body a ε} hb ih_hb => by
        intro nr ne hs
        exact ih_hb (nr := nr) hs)
      (fun {ks op Q Δ C Γ Φ R p e a ε} he ih_he => by
        intro nr ne hs
        simp only [desugarExpr]; exact ih_he (nr := nr) (by simpa [Expr.Scoped] using hs))
      (fun {ks op Q Δ C Γ Φ R p c cd ts positions args as ε} _ _ _ _ _ _ hargs _ _ ih_hargs => by
        intro nr ne hs
        cases hfv : args.fieldValues? with
        | some vs =>
          simp only [desugarExpr, hfv]
          exact ⟨hs.1, recordFields_scoped (Exprs.fieldValues_scoped hs.2 hfv)⟩
        | none =>
          have hms := ih_hargs (nr := nr) hs.2
          simp only [desugarExpr, hfv, sequence]
          have hl : args.length = (desugarExprs op args).length := (desugarExprs_length op _).symm
          refine letChain_scoped _ 0 _ hms (show Comp.SourceScoped _ _ _ _ (.ret (.con _ _ _)) from
            ⟨by rw [hl]; simpa using scopedTypes_shiftTs _ hs.1,
              recordFields_scoped (by simpa using boundVars_scoped _ Γ.length)⟩))
      (fun {ks op Q Δ C Γ Φ R p c cd ts n positions base args as δ ε} _ _ _ _ hpos _ hbase hargs _ _ _ _ _ ih_hbase ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs.2.2
        have hl : args.length = (desugarExprs op args).length := (desugarExprs_length op _).symm
        have hl2 : positions.length = (desugarExprs op args).length := hpos.length_eq.trans (HasTypesQ.length hargs).symm
          |>.trans (desugarExprs_length op _).symm
        simp only [desugarExpr]
        refine ⟨ih_hbase (nr := nr) hs.2.1, ?_⟩
        refine letChain_scoped _ 1 _ hms ?_
        simp only [Comp.SourceScoped, scopedArms, mkArm, Val.SourceScoped, Benitoite.Release.Arm.bindersOf]
        refine ⟨show _ < _ by omega, trivial, ⟨?_, ?_⟩, trivial⟩
        · exact scopedTypes_shiftTs' (by omega) hs.1
        · exact recordUpdateValues_scoped'_ranges (nv := Γ.length + 1) (hl2.trans hl.symm) (by omega))
      (fun {ks op Q Δ C Γ Φ R p c cd rd ts positions args as ε} _ _ _ _ _ _ _ hargs _ _ _ ih_hargs => by
        intro nr ne hs
        cases hfv : args.fieldValues? with
        | some vs =>
          simp only [desugarExpr, hfv]
          exact ⟨hs.1, recordFields_scoped (Exprs.fieldValues_scoped hs.2 hfv)⟩
        | none =>
          have hms := ih_hargs (nr := nr) hs.2
          simp only [desugarExpr, hfv, sequence]
          have hl : args.length = (desugarExprs op args).length := (desugarExprs_length op _).symm
          refine letChain_scoped _ 0 _ hms (show Comp.SourceScoped _ _ _ _ (.ret (.con _ _ _)) from
            ⟨by rw [hl]; simpa using scopedTypes_shiftTs _ hs.1,
              recordFields_scoped (by simpa using boundVars_scoped _ Γ.length)⟩))
      (fun {ks op Q Δ C Γ Φ R p c cd rd ts n positions base args as δ ε} _ _ _ _ _ hpos _ hbase hargs _ _ _ _ _ _ ih_hbase ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs.2.2
        have hl : args.length = (desugarExprs op args).length := (desugarExprs_length op _).symm
        have hl2 : positions.length = (desugarExprs op args).length := hpos.length_eq.trans (HasTypesQ.length hargs).symm
          |>.trans (desugarExprs_length op _).symm
        simp only [desugarExpr]
        refine ⟨ih_hbase (nr := nr) hs.2.1, ?_⟩
        refine letChain_scoped _ 1 _ hms ?_
        simp only [Comp.SourceScoped, scopedArms, mkArm, Val.SourceScoped, Benitoite.Release.Arm.bindersOf]
        refine ⟨show _ < _ by omega, trivial, ⟨?_, ?_⟩, trivial⟩
        · exact scopedTypes_shiftTs' (by omega) hs.1
        · exact recordUpdateValues_scoped'_ranges (nv := Γ.length + 1) (hl2.trans hl.symm) (by omega))
      (fun {ks op Q Δ C Γ Φ R p c cd ts args as ε} _ _ _ _ _ _ hargs _ ih_hargs => by
        intro nr ne hs
        cases hfv : args.fieldValues? with
        | some vs =>
          simp only [desugarExpr, hfv]
          exact ⟨hs.1, Exprs.fieldValues_scoped hs.2 hfv⟩
        | none =>
          have hms := ih_hargs (nr := nr) hs.2
          simp only [desugarExpr, hfv, sequence]
          have hl : args.length = (desugarExprs op args).length := (desugarExprs_length op _).symm
          refine letChain_scoped _ 0 _ hms (show Comp.SourceScoped _ _ _ _ (.ret (.con _ _ _)) from
            ⟨by rw [hl]; simpa using scopedTypes_shiftTs _ hs.1,
              by simpa using boundVars_scoped _ Γ.length⟩))
      (fun {ks op Q Δ C Γ Φ R p f labels positions args t ds as r e b ε} hh hlegacy _ _ hargs _ _ _ _ ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) (Exprs.evaluated_scoped hs.2)
        have hl := HasTypesQ.length hargs
        obtain ⟨hd, hdc⟩ := hh.direct
        rw [desugarExpr, MixedCallPlan.desugar hdc hlegacy hl]
        refine letChain_scoped _ 0 _ hms ?_
        have hk : (argEvals args.argPlan).length ≤ as.length := by
          rw [← MixedCallPlan.source_length, hl]
          exact Nat.le_refl _
        have hv := Exprs.argValues_scoped hs.2 as.length hk
        rw [(desugarExprs_length op args.evaluated).trans hl]
        simpa using directCallee_scoped_ranges hs.1 hdc (recordFields_scoped hv))
      (fun {ks op Q Δ C Γ Φ R p f labels positions args t ds vs r e b ε} _ hvalues _ _ _ _ _ _ => by
        intro nr ne hs
        obtain ⟨head, hd, hv⟩ := callValues_eq_some hvalues
        simp only [desugarExpr, desugarCall_head_values hd hvalues]
        have hout := directCallee_scoped_ranges (k := 0) hs.1 hd (by simpa only [Nat.add_zero] using recordFields_scoped (n := positions.length) (ps := positions) (Exprs.values_scoped hs.2 hv))
        rw [show (fun x : Nat => x + 0) = id from rfl] at hout
        simpa only [CallHead.rename, CallHead.apply, Val.rename_identity, Val.renameList_identity, Nat.add_zero] using hout)
      (fun {ks op Q Δ C Γ Φ R p name ts es xs target v t r ec b ε} _ hvalue _ _ _ _ => by
        intro nr ne hs
        rw [desugar_predicateCall hvalue]
        exact ⟨hs.1, Expr.valueOf_scoped hs.2.1.1 hvalue, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p name ts es xs root v source input t r ec b ε} _ hvalue hchild2 _ _ _ _ ih_hchild2 => by
        intro nr ne hs
        rw [desugar_predicateProject hvalue]
        exact ⟨hs.1, Expr.valueOf_scoped hs.2.1.1 hvalue, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p f d ts labels positions args as r e b ε} _ _ _ hlegacy _ _ hargs _ _ _ _ ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) (Exprs.evaluated_scoped hs.2)
        have hl := HasTypesQ.length hargs
        rw [desugarExpr, MixedCallPlan.desugar rfl hlegacy hl]
        simp only [CallHead.rename, CallHead.apply]
        refine letChain_scoped _ 0 _ hms ?_
        have hk : (argEvals args.argPlan).length ≤ as.length := by
          rw [← MixedCallPlan.source_length, hl]
          exact Nat.le_refl _
        have hv := Exprs.argValues_scoped hs.2 as.length hk
        rw [(desugarExprs_length op args.evaluated).trans hl]
        exact ⟨by simpa [shiftIndex_add] using (scopedTypes_shiftV (k := as.length) (c := 0) hs.1), recordFields_scoped hv⟩)
      (fun {ks op Q Δ C Γ Φ R p f d ts labels positions args vs r e b ε} _ _ _ hvalues _ _ _ _ _ _ => by
        intro nr ne hs
        simp only [desugarExpr, desugarCall_head_values rfl hvalues, CallHead.rename, CallHead.apply,
          renameTy_identity, List.map_id]
        exact ⟨hs.1, recordFields_scoped (Exprs.values_scoped hs.2 (by simpa only [callValues?, directCallee] using hvalues))⟩)
      (fun {ks op Q Δ C Γ Φ R p f labels positions args t as r e b ε} hnd hf _ hargs _ _ _ _ ih_hf ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs.2
        simp only [desugarExpr, desugarCall_legacy hnd, callComp, hnd, Nat.zero_add, List.length_nil, List.range_zero, List.nil_append,
          Val.renameList]
        refine ⟨by
          have e : (fun x : Nat => x + 0) = id := funext fun x => rfl
          rw [e, Comp.rename_identity]; exact ih_hf (nr := nr) hs.1, ?_⟩
        have hbv := boundVars_scoped (nr := nr) (nt := C.length) (ne := ne) (desugarExprs op args).length (Γ.length + 1)
        have hvar : (Val.var (desugarExprs op args).length).SourceScoped nr C.length ne
            (Γ.length + 1 + (desugarExprs op args).length) := by
          show _ < _; omega
        exact letChain_scoped (nv := Γ.length) _ 1 _ hms
          (show Comp.SourceScoped _ _ _ _ (.app _ _) from ⟨hvar, recordFields_scoped hbv⟩))
      (fun {ks op Q Δ C Γ Φ R p lhs c cd ts args tl as ε} _ _ _ _ _ _ hl hargs _ ih_hl ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs.2.2
        have hbv := boundVars_scoped (nr := nr) (nt := C.length) (ne := ne) (desugarExprs op args).length (Γ.length + 1)
        have hvar : (Val.var (desugarExprs op args).length).SourceScoped nr C.length ne
            (Γ.length + 1 + (desugarExprs op args).length) := by
          show _ < _; omega
        have hts := scopedTypes_shiftTs ((desugarExprs op args).length + 1) hs.2.1
        have hbody : (Comp.ret (.con c (shiftTs ((desugarExprs op args).length + 1) ts)
            (.var (desugarExprs op args).length :: boundVars (desugarExprs op args).length))).SourceScoped nr C.length ne
            (Γ.length + 1 + (desugarExprs op args).length) :=
          ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using hts, hvar, hbv⟩
        simp only [desugarExpr]
        exact ⟨ih_hl (nr := nr) hs.1, letChain_scoped (nv := Γ.length) _ 1 _ hms hbody⟩)
      (fun {ks op Q Δ C Γ Φ R p lhs c cd ts names ps tl ε} _ _ _ _ _ _ hl _ ih_hl => by
        intro nr ne hs
        simp only [desugarExpr]
        exact ⟨ih_hl (nr := nr) hs.1, scopedTypes_shiftTs 1 hs.2.1, var0_scoped, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p lhs f labels positions args tl t ds as r e b ε} hh _ hl hargs _ _ _ _ ih_hl ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs.2.2
        obtain ⟨hd, hdc⟩ := hh.direct
        have hbv := boundVars_scoped (nr := nr) (nt := C.length) (ne := ne) (desugarExprs op args).length (Γ.length + 1)
        have hvar : (Val.var (desugarExprs op args).length).SourceScoped nr C.length ne
            (Γ.length + 1 + (desugarExprs op args).length) := by
          show _ < _; omega
        simp only [desugarExpr, callComp, hdc, List.length_cons, List.length_nil, List.range_one, List.singleton_append,
          Val.renameList, Val.rename, Nat.zero_add]
        refine ⟨ih_hl (nr := nr) hs.1, letChain_scoped (nv := Γ.length) _ 1 _ hms ?_⟩
        have hw0 : scopedValues nr C.length ne (Γ.length + 1 + (desugarExprs op args).length)
            (.var (desugarExprs op args).length :: boundVars (desugarExprs op args).length) := ⟨hvar, hbv⟩
        have hw := recordFields_scoped (n := 1 + (desugarExprs op args).length) (ps := 0 :: positions) hw0
        have hg := directCallee_scoped_ranges (k := 1 + (desugarExprs op args).length) hs.2.1 hdc
          (by simpa [Nat.add_assoc] using hw)
        simpa [Nat.add_assoc] using hg)
      (fun {ks op Q Δ C Γ Φ R p lhs f labels positions args tl t as r e b ε} hnd hl hf _ hargs _ _ _ _ ih_hl ih_hf ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs.2.2
        have hbv := boundVars_scoped (nr := nr) (nt := C.length) (ne := ne) (desugarExprs op args).length (Γ.length + 2)
        have hvar : (Val.var ((desugarExprs op args).length + 1)).SourceScoped nr C.length ne
            (Γ.length + 2 + (desugarExprs op args).length) := by
          show _ < _; omega
        have hvar2 : (Val.var (desugarExprs op args).length).SourceScoped nr C.length ne
            (Γ.length + 2 + (desugarExprs op args).length) := by
          show _ < _; omega
        simp only [desugarExpr, desugarCall_legacy hnd, callComp, hnd, List.length_cons, List.length_nil, List.range_one, List.singleton_append,
          Val.renameList, Val.rename, Nat.zero_add]
        refine ⟨ih_hl (nr := nr) hs.1, shift1_scoped (ih_hf (nr := nr) hs.2.1), ?_⟩
        have hw0 : scopedValues nr C.length ne (Γ.length + 2 + (desugarExprs op args).length)
            (.var ((desugarExprs op args).length + 1) :: boundVars (desugarExprs op args).length) := ⟨hvar, hbv⟩
        exact letChain_scoped (nv := Γ.length) _ 2 _ hms
          (show Comp.SourceScoped _ _ _ _ (.app _ _) from ⟨hvar2, recordFields_scoped hw0⟩))
      (fun {ks op Q Δ C Γ Φ R p lhs rhs tl t ds r e b ε} hpv hh hl _ _ _ _ ih_hl => by
        intro nr ne hs
        obtain ⟨hd, hdc⟩ := hh.direct
        rw [desugarExpr_pipe_value hpv]
        simp only [callComp, hdc, letChain, List.length_cons, List.length_nil, List.range_one, List.append_nil,
          Val.renameList, Val.rename, Nat.zero_add, Nat.add_zero, boundVars, List.range_zero, List.reverse_nil,
          List.map_nil, recordFields, fieldAt]
        exact ⟨ih_hl (nr := nr) hs.1, by
          simpa using directCallee_scoped_ranges (k := 1) hs.2 hdc (show scopedValues nr C.length ne _ [_] from ⟨var0_scoped, trivial⟩)⟩)
      (fun {ks op Q Δ C Γ Φ R p lhs rhs tl t r e b ε} hpv hnd hl hf _ _ _ _ ih_hl ih_hf => by
        intro nr ne hs
        rw [desugarExpr_pipe_value hpv]
        simp only [callComp, hnd, letChain, List.length_cons, List.length_nil, List.range_one, List.append_nil,
          Val.renameList, Val.rename, Nat.zero_add, Nat.add_zero, boundVars, List.range_zero, List.reverse_nil,
          List.map_nil, recordFields, fieldAt]
        exact ⟨ih_hl (nr := nr) hs.1, shift1_scoped (ih_hf (nr := nr) hs.2), var0_scoped,
          show 1 < Γ.length + 1 + 1 by omega, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p f names args r ε t ds as r' e'} hholes hh _ hn hp _ hfix _ _ _ ih_hfix => by
        intro nr ne hs
        obtain ⟨hd, hdc⟩ := hh.direct
        have hfx := ih_hfix (nr := nr) (holes := some 0) (by simpa [hideConts] using hs.2.1)
        simp only [hideConts, List.length_map] at hfx
        have hl : (fixedComps op args).length = args.fixedCount := fixedComps_length op args
        have hv := argVals_scoped_ranges (nr := nr) (nt := C.length) (ne := ne) args Γ.length args.fixedCount (Nat.le_refl _)
        have hfin := directCallee_scoped_ranges (k := args.holeTypes.length + args.fixedCount) hs.1 hdc
          (recordFields_scoped (n := args.positions.length) (ps := args.positions) (by simpa [Nat.add_assoc] using hv))
        have hc := letChain_scoped (nv := Γ.length + args.holeTypes.length) _ 0 _
          (fixedShift_scoped_ranges args.holeTypes.length hfx) (by simpa [List.length_map, hl, Nat.add_assoc] using hfin)
        simp only [desugarExpr, hholes, ite_false, callArgs, hdc, sequenceArgs, argEvals_desugarHoleArgs, argValues_desugarHoleArgs,
          List.length_map, hl, Nat.zero_add]
        rw [holeLam_shift _ _ _ _ _ hp]
        exact ⟨⟨by simpa using hn.1, hn.2⟩, outerHoleTypes_scoped args 0 hs.2.1 hp, by simpa using hc⟩)
      (fun {ks op Q Δ C Γ Φ R p f names args r ε t as r' e'} hnd hholes hf _ hn hp _ hfix _ _ _ ih_hf ih_hfix => by
        intro nr ne hs
        have hfx := ih_hfix (nr := nr) (holes := some 0) (by simpa [hideConts] using hs.2.1)
        simp only [hideConts, List.length_map] at hfx
        have hf' := ih_hf (nr := nr) (by simpa [hideConts] using hs.1)
        simp only [hideConts, List.length_map] at hf'
        have hl : (fixedComps op args).length = args.fixedCount := fixedComps_length op args
        have hv := argVals_scoped_ranges (nr := nr) (nt := C.length) (ne := ne) args Γ.length (1 + args.fixedCount) (by omega)
        have hbody : (Comp.app (.var args.fixedCount) (recordFields args.positions.length args.positions
            (args.argVals (1 + args.fixedCount)) (.const .unit))).SourceScoped nr C.length ne
            (Γ.length + args.holeTypes.length + 1 + args.fixedCount) :=
          ⟨show _ < _ by omega, recordFields_scoped (by simpa [Nat.add_assoc] using hv)⟩
        have hc := letChain_scoped (nv := Γ.length + args.holeTypes.length) _ 1 _
          (fixedShift_scoped_ranges args.holeTypes.length hfx) (by simpa [List.length_map, hl] using hbody)
        simp only [desugarExpr, hholes, ite_false, callArgs, hnd, sequenceArgs, argEvals_desugarHoleArgs, argValues_desugarHoleArgs,
          List.length_map, hl]
        rw [holeLam_shift _ _ _ _ _ hp]
        exact ⟨⟨by simpa using hn.1, hn.2⟩, outerHoleTypes_scoped args 0 hs.2.1 hp, (by simpa only [outerParams_length] using shiftk_scoped args.holeTypes.length hf'), by simpa [Nat.add_comm 1] using hc⟩)
      (fun {ks op Q Δ C Γ Φ R p f names args ret eff εf t ds as r' e'} hholes hh _ hn hdep _ _ hfix _ _ _ _ ih_hfix => by
        intro nr ne hs
        obtain ⟨hd, hdc⟩ := hh.direct
        have hfx := ih_hfix (nr := nr) (holes := some 0) (by simpa [hideConts] using hs.2.1)
        simp only [hideConts, List.length_map] at hfx
        have hl : (fixedComps op args).length = args.fixedCount := fixedComps_length op args
        have hv := argVals_scoped_ranges (nr := nr) (nt := C.length) (ne := ne) args Γ.length args.fixedCount (Nat.le_refl _)
        have hfin := directCallee_scoped_ranges (k := args.holeTypes.length + args.fixedCount) hs.1 hdc
          (recordFields_scoped (n := args.positions.length) (ps := args.positions) (by simpa [Nat.add_assoc] using hv))
        have hc := letChain_scoped (nv := Γ.length + args.holeTypes.length) _ 0 _
          (fixedShift_scoped_ranges args.holeTypes.length hfx) (by simpa [List.length_map, hl, Nat.add_assoc] using hfin)
        simp only [desugarExpr, hholes, ite_false, callArgs, hdc, sequenceArgs, argEvals_desugarHoleArgs, argValues_desugarHoleArgs,
          List.length_map, hl, Nat.zero_add]
        rw [holeLam_dependent hdep]
        exact ⟨hs.2.2, by rw [telBinders_signatureTel _ _ _ _ hn.1]; simpa using hc⟩)
      (fun {ks op Q Δ C Γ Φ R p f names args ret eff εf t as r' e'} hnd hholes hf _ hn hdep _ _ hfix _ _ _ _ ih_hf ih_hfix => by
        intro nr ne hs
        have hfx := ih_hfix (nr := nr) (holes := some 0) (by simpa [hideConts] using hs.2.1)
        simp only [hideConts, List.length_map] at hfx
        have hf' := ih_hf (nr := nr) (by simpa [hideConts] using hs.1)
        simp only [hideConts, List.length_map] at hf'
        have hl : (fixedComps op args).length = args.fixedCount := fixedComps_length op args
        have hv := argVals_scoped_ranges (nr := nr) (nt := C.length) (ne := ne) args Γ.length (1 + args.fixedCount) (by omega)
        have hbody : (Comp.app (.var args.fixedCount) (recordFields args.positions.length args.positions
            (args.argVals (1 + args.fixedCount)) (.const .unit))).SourceScoped nr C.length ne
            (Γ.length + args.holeTypes.length + 1 + args.fixedCount) :=
          ⟨show _ < _ by omega, recordFields_scoped (by simpa [Nat.add_assoc] using hv)⟩
        have hc := letChain_scoped (nv := Γ.length + args.holeTypes.length) _ 1 _
          (fixedShift_scoped_ranges args.holeTypes.length hfx) (by simpa [List.length_map, hl] using hbody)
        simp only [desugarExpr, hholes, ite_false, callArgs, hnd, sequenceArgs, argEvals_desugarHoleArgs, argValues_desugarHoleArgs,
          List.length_map, hl]
        rw [holeLam_dependent hdep]
        exact ⟨hs.2.2, by rw [telBinders_signatureTel _ _ _ _ hn.1]; exact ⟨shiftk_scoped _ hf', by simpa [Nat.add_comm 1] using hc⟩⟩)
      (fun {ks op Q Δ C Γ Φ R p c cd ts args r ε as} _ _ _ _ hnames hi _ _ _ _ _ hfix _ _ ih_hfix => by
        intro nr ne hs
        have hfx := ih_hfix (nr := nr) (holes := some 0) (by simpa [hideConts] using hs.2)
        simp only [hideConts, List.length_map] at hfx
        have hl : (fixedComps op args).length = args.fixedCount := fixedComps_length op args
        have hv := argVals_scoped_ranges (nr := nr) (nt := C.length) (ne := ne) args Γ.length args.fixedCount (Nat.le_refl _)
        have hbody : (Comp.ret (.con c (shiftTs (args.holeTypes.length + args.fixedCount) ts)
            (args.argVals args.fixedCount))).SourceScoped nr C.length ne
            (Γ.length + args.holeTypes.length + args.fixedCount) :=
          ⟨by simpa [Nat.add_assoc] using scopedTypes_shiftTs (args.holeTypes.length + args.fixedCount) hs.1, hv⟩
        have hc := letChain_scoped (nv := Γ.length + args.holeTypes.length) _ 0 _
          (fixedShift_scoped_ranges args.holeTypes.length hfx) (by simpa [List.length_map, hl] using hbody)
        simp only [desugarExpr, sequenceArgs, argEvals_desugarHoleArgs, argValues_desugarHoleArgs,
          List.length_map, hl, Nat.zero_add]
        exact ⟨⟨by simpa only [outerParams_length] using hnames.1, hnames.2⟩,
          outerHoleTypes_scoped args 0 hs.2 hi, by simpa only [outerParams_length, Nat.add_zero] using hc⟩)
      (fun {ks op Q Δ C Γ Φ R p o t l u b s ts lhs rhs r e a ε} _ hop hts _ hl hr _ _ _ _ ih_hl ih_hr => by
        intro nr ne hs
        simp only [desugarExpr, hop, sequence]
        refine letChain_scoped _ 0 _ ?_ ⟨⟨?_, trivial, by simp⟩, by simpa using boundVars_scoped 2 Γ.length⟩
        · intro m hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact ih_hl (nr := nr) hs.2.1
          · exact ih_hr (nr := nr) hs.2.2
        · have : scopedTypes nr C.length ne Γ.length ((Operator.binary o).typeArgs t) := by
            cases o <;> simp [Operator.typeArgs, scopedTypes, hs.1]
          rw [hts]; simpa using scopedTypes_shiftTs 2 this)
      (fun {ks op Q Δ C Γ Φ R p t l b s ts e0 r e a ε} _ hop hts _ he _ _ _ _ _ ih_he => by
        intro nr ne hs
        simp only [desugarExpr, hop, hts]
        exact ⟨ih_he (nr := nr) hs, ⟨by simp [shiftTs, scopedTypes], trivial, by simp⟩, var0_scoped, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p e a ε} he _ _ ih_he => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs, var0_scoped, trivial, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p lhs rhs a b Φr ε} hl _ _ _ hr _ _ ih_hl ih_hr _ => by
        intro nr ne hs
        exact ⟨ih_hl (nr := nr) hs.1, var0_scoped, by simpa using shift1_scoped (ih_hr (nr := nr) hs.2), trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p lhs rhs a b Φr ε} hl _ _ _ hr _ _ ih_hl ih_hr _ => by
        intro nr ne hs
        exact ⟨ih_hl (nr := nr) hs.1, var0_scoped, trivial, by simpa using shift1_scoped (ih_hr (nr := nr) hs.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p a es as ε} _ hargs _ ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs
        simp only [desugarExpr, sequence]
        exact letChain_scoped _ 0 _ hms (show Comp.SourceScoped _ _ _ _ (.ret (.list _)) from
          boundVars_scoped _ Γ.length))
      (fun {ks op Q Δ C Γ Φ R p a es as q ε} _ hargs _ _ ih_hargs => by
        intro nr ne hs
        have hms := ih_hargs (nr := nr) hs
        simp only [desugarExpr, sequence]
        exact letChain_scoped _ 0 _ hms (show Comp.SourceScoped _ _ _ _ (.ret (.list _)) from
          boundVars_scoped _ Γ.length))
      (fun {ks op Q Δ C Γ Φ R p a f before s after bs ts as t ds ε} hh _ hb hsp hae _ ih_hb ih_hsp ih_hae => by
        intro nr ne hs
        obtain ⟨hd, hdc⟩ := hh.direct
        have hmb := ih_hb (nr := nr) hs.2.1
        have hms := ih_hsp (nr := nr) hs.2.2.1
        have hma := ih_hae (nr := nr) hs.2.2.2
        have hlb : (desugarExprs op before).length = before.length := desugarExprs_length op before
        have hall' : ∀ m ∈ desugarExprs op before ++ desugarExpr op .other s :: desugarExprs op after,
            m.SourceScoped nr C.length ne Γ.length := by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hmb m hm
          · rcases List.mem_cons.mp hm with rfl | hm
            · exact hms
            · exact hma m hm
        have hn : (desugarExprs op before ++ desugarExpr op .other s :: desugarExprs op after).length =
            before.length + ((desugarExprs op after).length + 1) := by simp [hlb]
        have hall := boundVars_scoped (nr := nr) (nt := C.length) (ne := ne)
          (before.length + ((desugarExprs op after).length + 1)) Γ.length
        rw [boundVars_add, boundVars_succ] at hall
        obtain ⟨h1, h2⟩ := scopedValues_of_append hall
        have hfin := spreadFinish_scoped_ranges (k := before.length + ((desugarExprs op after).length + 1)) hs.1 hdc h1 h2.1 h2.2
        rw [← spreadValues_boundVars, ← hn] at hfin
        have hc := letChain_scoped (nv := Γ.length) _ 0 _ hall' (by simpa using hfin)
        simp only [desugarExpr, sequence, hdc]
        simpa using hc)
      (fun {ks op Q Δ C Γ Φ R p parts es fs as ε} _ _ hes hi ih_hes => by
        intro nr ne hs
        have hms := ih_hes (nr := nr) hs.1
        have hl : (desugarExprs op es).length = es.length := desugarExprs_length op es
        have hl2 := (HasTypesQ.length hes)
        have hbody := hi.scoped hs.2 (boundVars_scoped (nr := nr) (nt := C.length) (ne := ne) _ Γ.length) trivial
        rw [← hl2, ← hl] at hbody
        have hc := letChain_scoped (nv := Γ.length) _ 0 _ hms (by simpa using hbody)
        simp only [desugarExpr, sequence]
        simpa using hc)
      (fun {ks op Q Δ C Γ Φ R p names ps r ε body} _ _ hb ih_hb => by
        intro nr ne hs
        exact holeLam_scoped hs.1 hs.2.1
          (by simpa [Nat.add_comm] using ih_hb (nr := nr) (by simpa [Nat.add_comm] using hs.2.2)))
      (fun {ks op Q Δ C Γ Φ R p cond yes no a b Φy Φn ε} hc _ _ _ _ hy hn _ ih_hc ih_hy ih_hn => by
        intro nr ne hs
        exact ⟨ih_hc (nr := nr) hs.1, var0_scoped, by simpa using shift1_scoped (ih_hy (nr := nr) hs.2.1),
          by simpa using shift1_scoped (ih_hn (nr := nr) hs.2.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p cond yes no a b Φy Φn ε} hc _ _ _ _ hy hn _ ih_hc ih_hy ih_hn => by
        intro nr ne hs
        exact ⟨ih_hc (nr := nr) hs.1, var0_scoped, by simpa using shift1_scoped (ih_hy (nr := nr) hs.2.1),
          by simpa using shift1_scoped (ih_hn (nr := nr) hs.2.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p cond yes a Φy ε} hc _ _ _ hy ih_hc ih_hy => by
        intro nr ne hs
        exact ⟨ih_hc (nr := nr) hs.1, var0_scoped, by simpa using shift1_scoped (ih_hy (nr := nr) hs.2), trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p cond yes a Φy Φn q ε} hc _ _ _ _ _ _ hy ih_hc ih_hy => by
        intro nr ne hs
        exact ⟨ih_hc (nr := nr) hs.1, var0_scoped, by simpa using shift1_scoped (ih_hy (nr := nr) hs.2), trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p e arms a b ε} _ _ _ he harms _ _ _ ih_he ih_harms => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.1, var0_scoped, by simpa using ih_harms (nr := nr) (by simpa using hs.2)⟩)
      (fun {ks op Q Δ C Γ Φ r a e ε} he ih_he => by
        intro nr ne hs
        simpa [desugarExpr] using ih_he (nr := nr) hs)
      (fun {ks op Q Δ C Γ Φ r a e ε} _ _ he ih_he => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs, var0_scoped⟩)
      (fun {ks op Q Δ C Γ Φ R p ok err d cde e t u e' t1 e1 ε} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he _ ih_he => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.2, var0_scoped, ⟨trivial, var0_scoped, trivial, ⟨scopedTypes_shiftTs 2 hs.1, var0_scoped, trivial⟩,
          trivial⟩⟩)
      (fun {ks op Q Δ C Γ Φ R p someCon noneCon d cdn e t u t1 ε} _ _ _ _ _ _ _ _ _ _ _ _ _ he _ ih_he => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.2, var0_scoped, ⟨trivial, var0_scoped, trivial, ⟨scopedTypes_shiftTs 1 hs.1, trivial⟩,
          trivial⟩⟩)
      (fun {ks op Q Δ C Γ Φ R p ok err d e t et t1 e1 ε dict showMethod exit ts rs es' tx r ex} _ _ _ _ _ _ he _ _ _ _ _ _ _ _ _ ih_he => by
        intro nr ne hs
        simp only [desugarExpr, mkArm, dieFailure]
        exact ⟨ih_he (nr := nr) hs.2.2.1, var0_scoped, ⟨trivial, var0_scoped, trivial,
          ⟨⟨by simpa [Arm.bindersOf, Pat.binders, Pat.bindersList, Nat.add_assoc] using valShift_scoped 2 (DictEv.Scoped.toVal_ranges (nr := nr) hs.2.1), trivial, trivial,
            ⟨by simpa [Arm.bindersOf, Pat.binders, Pat.bindersList, Nat.add_assoc] using (var0_scoped (nr := nr) (nt := C.length) (ne := ne) (n := Γ.length + 1)),
              trivial⟩, by intro _ h; cases h⟩,
            exitCall_scoped_ranges 3 hs.1 (by simp only [Arm.bindersOf, Pat.binders]; rfl)⟩, trivial⟩⟩)
      (fun {ks op Q Δ C Γ Φ R p ok err d e t et t1 e1 ε dict showMethod exit ts rs es' tx r ex m} _ _ _ _ _ _ he _ hmsg _ _ _ _ _ _ _ _ ih_he ih_hmsg => by
        intro nr ne hs
        have hm' := ih_hmsg (nr := nr) (ne := ne) (by simpa [hideConts] using hs.2.2.2)
        simp only [hideConts, List.length_map] at hm'
        have hcause : (Comp.meth (dict.toVal.rename (· + 2)) showMethod [] [] [.var 0]).SourceScoped nr C.length ne
            (Γ.length + 2) :=
          ⟨valShift_scoped 2 (DictEv.Scoped.toVal_ranges (nr := nr) hs.2.1), trivial, trivial, ⟨var0_scoped, trivial⟩, by intro _ h; cases h⟩
        simp only [desugarExpr, mkArm, dieFailure]
        exact ⟨ih_he (nr := nr) hs.2.2.1, var0_scoped, ⟨trivial, var0_scoped, trivial,
          ⟨by simpa [Arm.bindersOf, Pat.binders, Pat.bindersList, Nat.add_assoc] using shiftk_scoped 2 hm',
            by simpa [Arm.bindersOf, Pat.binders, Pat.bindersList, Nat.add_assoc] using shift1_scoped hcause,
            exitCall_scoped_ranges 4 hs.1 (by simp only [Arm.bindersOf, Pat.binders]; rfl)⟩, trivial⟩⟩)
      (fun {ks op Q Δ C Γ Φ R p someCon noneCon d e t t1 ε exit tx r ex} _ _ _ _ _ _ he _ _ _ _ _ ih_he => by
        intro nr ne hs
        simp only [desugarExpr, mkArm, dieFailure]
        exact ⟨ih_he (nr := nr) hs.2.1, var0_scoped, ⟨trivial, var0_scoped, trivial,
          ⟨trivial, exitCall_scoped_ranges 2 hs.1 (by simp only [Arm.bindersOf, Pat.binders]; rfl)⟩, trivial⟩⟩)
      (fun {ks op Q Δ C Γ Φ R p someCon noneCon d e t t1 ε exit tx r ex m} _ _ _ _ _ _ he _ hmsg _ _ _ _ ih_he ih_hmsg => by
        intro nr ne hs
        have hm' := ih_hmsg (nr := nr) (ne := ne) (by simpa [hideConts] using hs.2.2)
        simp only [hideConts, List.length_map] at hm'
        simp only [desugarExpr, mkArm, dieFailure]
        exact ⟨ih_he (nr := nr) hs.2.1, var0_scoped, ⟨trivial, var0_scoped, trivial,
          ⟨by simpa [Arm.bindersOf, Pat.binders, Pat.bindersList, Nat.add_assoc] using shiftk_scoped 1 hm',
            by simp [Comp.rename, Val.rename, Comp.SourceScoped, Val.SourceScoped],
            exitCall_scoped_ranges 3 hs.1 (by simp only [Arm.bindersOf, Pat.binders]; rfl)⟩, trivial⟩⟩)
      (fun {ks op Q Δ C Γ Φ R p o e body a ε} _ he hb _ _ ih_he ih_hb => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.1, var0_scoped, by simpa using ih_hb (nr := nr) (by simpa using hs.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p body a} hb _ ih_hb => by
        intro nr ne hs
        have := ih_hb (nr := nr) (ne := ne) (by simpa [hideConts, Expr.Scoped] using hs)
        simp only [desugarExpr, Comp.SourceScoped]
        simpa [hideConts] using this)
      (fun {ks op Q Δ C Γ Φ R p body cs t εbody ε} hb _ hcs ih_hb ih_hcs => by
        intro nr ne hs
        exact ⟨ih_hb (nr := nr) hs.1, ih_hcs (nr := nr) hs.2⟩)
      (fun {ks op Q Δ C Γ Φ R p k e b t ε} _ _ he _ ih_he => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.2, (show _ < _ by have := hs.1; omega), var0_scoped⟩)
      (fun {ks op Q Δ C Γ Φ R p e a a' ε ε'} he _ _ _ ih_he => by
        intro nr ne hs
        exact ih_he (nr := nr) hs)
      (fun {ks op Q Δ C Γ Φ R ε}  => by
        intro nr ne hs
        intro m hm; cases hm)
      (fun {ks op Q Δ C Γ Φ R e es a as ε} he hes ih_he ih_hes => by
        intro nr ne hs
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ih_he (nr := nr) hs.1
        · exact ih_hes (nr := nr) hs.2 m hm)
      (fun {ks opPrim Q Δ C Γ Φ R a ε}  => True.intro)
      (fun {ks opPrim Q Δ C Γ Φ R e es a ε} _ _ _ _ => True.intro)
      (fun {ks op Q Δ C Γ Φ R ε}  => by
        intro nr ne holes hs
        intro m hm; cases hm)
      (fun {ks op Q Δ C Γ Φ R label position e rest a as ε} he hr ih_he ih_hr => by
        intro nr ne holes hs
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ih_he (nr := nr) hs.1
        · exact ih_hr (nr := nr) (holes := holes) hs.2 m hm)
      (fun {ks op Q Δ C Γ Φ R label position t rest as ε} hr ih_hr => by
        intro nr ne holes hs
        have ih := ih_hr (nr := nr) (holes := holes.map (· + 1)) hs.2
        exact ih)
      (fun {ks op Q Δ C Γ Φ R p a b ε}  => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p alts body rest a b ε δ links} _ _ hal _ _ _ hb hrest ih_hb ih_hrest => by
        intro nr ne hs
        have hbn := hal.2.1
        refine ⟨trivial, ?_, ih_hrest (nr := nr) hs.2⟩
        have ih := ih_hb (nr := nr) (ne := ne) (by simpa [hbn, Nat.add_comm] using hs.1)
        rw [← hbn, Nat.add_comm]; simpa using ih)
      (fun {ks op Q Δ C Γ Φ R p alts guard body rest a b ε δ links q} _ _ hal _ _ _ _ hg hb hrest ih_hg ih_hb ih_hrest => by
        intro nr ne hs
        have hbn := hal.2.1
        refine ⟨?_, ?_, ih_hrest (nr := nr) hs.2.2⟩
        · have ih := ih_hg (nr := nr) (ne := ne) (by simpa [hbn, Nat.add_comm] using hs.1)
          rw [← hbn, Nat.add_comm]; simpa using ih
        · have ih := ih_hb (nr := nr) (ne := ne) (by simpa [hbn, Nat.add_comm] using hs.2.1)
          rw [← hbn, Nat.add_comm]; simpa using ih)
      (fun {ks op Q Δ C Γ Φ R εb t ε}  => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R εb cs t ε} _ h => by
        intro nr ne hs
        exact Surface.HasClausesQ.scoped_ranges h hs)
      (fun {ks op Q Δ C Γ Φ R εb o n ntys body cs t ε sg ndicts} _ _ _ hcount hk _ _ hb hrest ih_hb ih_hrest => by
        intro nr ne hs
        refine ⟨?_, ih_hrest (nr := nr) hs.2⟩
        have ih := ih_hb (nr := nr) (by simpa [hcount, hk, Nat.add_comm] using hs.1)
        simpa [hcount, hk, Nat.add_comm, Nat.add_assoc] using ih)
      (fun {ks op Q Δ C Γ Φ R εb o od inner n ntys body cs t ε δ ndicts}
          _ hnr _ hcount hk _ _ _ _ _ _ _ hb _ hrest ih_hb ih_hrest => by
        intro nr ne hs
        refine ⟨?_, ih_hrest (nr := nr) hs.2⟩
        have ih := ih_hb (nr := nr + (inner + 1)) (ne := ne)
          (by simpa [hcount, hk, OpDecl.sigR_tparams, OpDecl.sigR_params_length,
            clause_context_length, Ctx.mapRanges, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs.1)
        simpa [hcount, hk, OpDecl.sigR_tparams, Ctx.mapRanges, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih)
      (fun {ks op Q Δ C Γ Φ R p k rest a ε} _ _ hrest _ ih_hrest => by
        intro nr ne hs
        exact ⟨hs.1, by simpa using ih_hrest (nr := nr) (by simpa using hs.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p}  => by
        intro nr ne hs
        trivial)
      (fun {ks op Q Δ C Γ Φ R p e a ε} he ih_he => by
        intro nr ne hs
        exact ih_he (nr := nr) hs)
      (fun {ks op Q Δ C Γ Φ R p k t e ε} he ih_he => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p e t ε} he ih_he => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p k t e rest a ε} he hrest _ ih_he ih_hrest => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.1, by simpa using ih_hrest (nr := nr) (by simpa using hs.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p e rest t a ε} he hrest _ ih_he ih_hrest => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.1, shift1_scoped (ih_hrest (nr := nr) hs.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p e rest a ε} he _ hrest _ ih_he ih_hrest => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.1, shift1_scoped (ih_hrest (nr := nr) hs.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p e rest a ε q Φ'} he _ _ hrest _ ih_he ih_hrest => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs.1, shift1_scoped (ih_hrest (nr := nr) hs.2)⟩)
      (fun {ks op Q Δ C Γ Φ R p k pat t e ε δ} _ _ _ _ _ _ _ he ih_he => by
        intro nr ne hs
        exact ⟨ih_he (nr := nr) hs, var0_scoped, trivial, trivial, trivial⟩)
      (fun {ks op Q Δ C Γ Φ R p k pat t e rest a ε δ} _ _ _ hp _ _ _ he hrest _ ih_he ih_hrest => by
        intro nr ne hs
        have hbn := (MatchFacts.PatTy.binders_length hp)
        refine ⟨ih_he (nr := nr) hs.1, var0_scoped, trivial, ?_, trivial⟩
        have ih := ih_hrest (nr := nr) (ne := ne) (by simpa [hbn, Nat.add_comm] using hs.2)
        have ih' : (desugarBlock op p rest).SourceScoped nr C.length ne (Γ.length + pat.toCore.binders) := by
          rw [← hbn, Nat.add_comm]; simpa using ih
        simpa [mkArm, Benitoite.Release.Arm.bindersOf] using shiftArm_scoped ih')
      (fun {ks op Q Δ C Γ Φ R p body a a' ε ε'} hb _ _ _ ih_hb => by
        intro nr ne hs
        exact ih_hb (nr := nr) hs)
      h hs

theorem HasBlockQ.scoped {nr : Nat} {D op Q Δ C Γ Φ R p body a ε ne}
      (h : HasBlockQ D B ks op Q Δ C Γ Φ R p body a ε) (hs : body.Scoped C.length ne Γ.length (nr := nr)) :
      (desugarBlock op p body).SourceScoped nr C.length ne Γ.length := by
  simpa only [desugarExpr] using (HasTypeQ.scoped (nr := nr) (.E_Block h) hs)

theorem HasTypesQ.scoped {nr : Nat} {D op Q Δ C Γ Φ R es as ε ne}
    (h : HasTypesQ D B ks op Q Δ C Γ Φ R es as ε) (hs : es.Scoped C.length ne Γ.length (nr := nr)) :
    ∀ m ∈ desugarExprs op es, m.SourceScoped nr C.length ne Γ.length := by
  match h with
  | .nil => intro m hm; cases hm
  | .cons he hes =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact HasTypeQ.scoped (nr := nr) he hs.1
    · exact HasTypesQ.scoped (nr := nr) hes hs.2 m hm

theorem HasFixedQ.scoped {nr : Nat} {D op Q Δ C Γ Φ R args as ε ne}
    (h : HasFixedQ D B ks op Q Δ C Γ Φ R args as ε) (hs : args.Scoped C.length ne Γ.length (nr := nr)) :
    ∀ m ∈ fixedComps op args, m.SourceScoped nr C.length ne Γ.length := by
  match h with
  | .nil => intro m hm; cases hm
  | .expr he hr =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact HasTypeQ.scoped (nr := nr) he hs.1
    · exact HasFixedQ.scoped (nr := nr) hr hs.2 m hm
  | .hole hr =>
    have ih := HasFixedQ.scoped (nr := nr) hr hs.2
    exact ih

theorem HasArmsQ.scoped {nr : Nat} {D op Q Δ C Γ Φ R p arms a b ε ne}
    (h : HasArmsQ D B ks op Q Δ C Γ Φ R p arms a b ε) (hs : arms.Scoped C.length ne Γ.length (nr := nr)) :
    scopedArms nr C.length ne Γ.length (desugarArms op p arms) := by
  match h with
  | .nil => trivial
  | .plain (alts := alts) (body := body) _ _ hal _ _ _ hb hrest =>
    have hbn := hal.2.1
    refine ⟨trivial, ?_, HasArmsQ.scoped (nr := nr) hrest hs.2⟩
    have ih := HasBlockQ.scoped (nr := nr) (ne := ne) hb (by simpa [hbn, Nat.add_comm] using hs.1)
    rw [← hbn, Nat.add_comm]; simpa using ih
  | .guarded (alts := alts) (body := body) (guard := guard) _ _ hal _ _ _ _ hg hb hrest =>
    have hbn := hal.2.1
    refine ⟨?_, ?_, HasArmsQ.scoped (nr := nr) hrest hs.2.2⟩
    · have ih := HasTypeQ.scoped (nr := nr) (ne := ne) hg (by simpa [hbn, Nat.add_comm] using hs.1)
      rw [← hbn, Nat.add_comm]; simpa using ih
    · have ih := HasBlockQ.scoped (nr := nr) (ne := ne) hb (by simpa [hbn, Nat.add_comm] using hs.2.1)
      rw [← hbn, Nat.add_comm]; simpa using ih

theorem HasClausesQ.scoped {nr : Nat} {D op Q Δ C Γ Φ R εb cs t ε ne}
    (h : HasClausesQ D B ks op Q Δ C Γ Φ R εb cs t ε) (hs : cs.Scoped C.length ne Γ.length (nr := nr)) :
    scopedClauses nr C.length ne Γ.length (desugarClauses op cs) := by
  match h with
  | .nil => trivial
  | .closed _ h => exact Surface.HasClausesQ.scoped_ranges h hs
  | .cons _ _ _ hcount hk _ _ hb hrest =>
    refine ⟨?_, HasClausesQ.scoped (nr := nr) hrest hs.2⟩
    have ih := HasBlockQ.scoped (nr := nr) hb (by simpa [hcount, hk, Nat.add_comm] using hs.1)
    simpa [hcount, hk, Nat.add_comm, Nat.add_assoc] using ih
  | .consRanges _ hnr _ hcount hk _ _ _ _ _ _ _ hb _ hrest =>
    refine ⟨?_, HasClausesQ.scoped (nr := nr) hrest hs.2⟩
    have ih := HasBlockQ.scoped (nr := nr + _) hb
      (by simpa [clause_context_length, Ctx.mapRanges, OpDecl.sigR_tparams,
        OpDecl.sigR_params_length, hcount, hk, hnr, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs.1)
    simpa [hcount, hk, hnr, Ctx.mapRanges, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih



theorem BodyTy.scoped {nr : Nat} {D op Q C Γ Φ t body ne}
    (h : BodyTy D B ks op Q C Γ Φ t body)
    (hs : body.Scoped C.length ne (Γ.length + telBinders t) (nr := nr)) :
    (desugarBlock op .tail body).SourceScoped nr C.length ne (Γ.length + telBinders t) := by
  match h with
  | .done hb => simpa [telBinders] using HasBlockQ.scoped hb hs
  | .param hb =>
    have hi := BodyTy.scoped (nr := nr) hb
      (by simpa [telBinders, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs)
    simpa [telBinders, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

end Benitoite.Release.Refinement.Surface.OpenSurface
