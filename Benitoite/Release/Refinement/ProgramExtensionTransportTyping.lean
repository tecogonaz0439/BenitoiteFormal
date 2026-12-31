import Benitoite.Release.Refinement.ProgramExtensionTransportDecls

/-! # 旧宣言の移送: 型付けと網羅性

型付けの判断を移す補題と、宣言済みの型の網羅性と住む値の逆向きの移送を置く。
-/

namespace Benitoite.Release.Refinement
noncomputable section
variable {P P' : Program}

/-! ## 型付けの14判断の移送

照合の規則 `C_Match` の網羅性だけは P について単調でない（P に構成子の無い型は P で住む値を持たない）。ここでは
照合の型の宣言と `P.WellFormed` から網羅性を移し、全ての規則を移す。 -/

theorem Eff.Sub.union_right {e f g : Eff} (h : Eff.Sub f g) {m : Eff} (hm : Eff.Sub m (e.union f)) :
    Eff.Sub m (e.union g) := by
  refine ⟨fun a ha => ?_, fun t ht => ?_⟩
  · rcases (Eff.mem_union_iff _ _ _).mp (hm.1 a ha) with ha | ha
    · exact (Eff.mem_union_iff _ _ _).mpr (Or.inl ha)
    · exact (Eff.mem_union_iff _ _ _).mpr (Or.inr (h.1 a ha))
  · rcases (Eff.memFail_union_iff _ _ _).mp (hm.2 t ht) with ht | ht
    · exact (Eff.memFail_union_iff _ _ _).mpr (Or.inl ht)
    · exact (Eff.memFail_union_iff _ _ _).mpr (Or.inr (h.2 t ht))

/-! ## 宣言済みの型の網羅性

網羅性は住む値の全称なので、P' の住む値が P でも住むことが要る。住む値の構成子は型の data 型の構成子であり、
その data 型が P に名前を持てば `consClosed` で P の構成子になる。型の中の全ての data 型が名前の集合 N に入る
ことを `Ty.DataIn N` で表し、代入・正規化で保たれることを示す。 -/

mutual
  /-- 型の中の全ての data 型の名前が N に入る（篩の述語は読まない）。 -/
  def Ty.DataIn (N : DataName → Prop) : Ty → Prop
    | .data d as => N d ∧ Ty.DataInTys N as
    | .ctor (.data d) => N d
    | .list a | .reference a | .lazy a | .set a | .dict _ a | .refined a _ => a.DataIn N
    | .fn _ ps r e => Ty.DataInTys N ps ∧ r.DataIn N ∧ Eff.DataIn N e
    | .cont b t e => b.DataIn N ∧ t.DataIn N ∧ Eff.DataIn N e
    | .map a b => a.DataIn N ∧ b.DataIn N
    | .tapp _ as | .external _ as => Ty.DataInTys N as
    | .dependentFn t => Tel.DataIn N t
    | _ => True
  def Tel.DataIn (N : DataName → Prop) : Tel → Prop
    | .done r e => r.DataIn N ∧ Eff.DataIn N e
    | .param _ a t => a.DataIn N ∧ Tel.DataIn N t
  def Ty.DataInTys (N : DataName → Prop) : List Ty → Prop
    | [] => True
    | a :: as => a.DataIn N ∧ Ty.DataInTys N as
  def Eff.DataIn (N : DataName → Prop) : Eff → Prop
    | .mk _ fs => Ty.DataInTys N fs
end

theorem Ty.dataInTys_iff {N : DataName → Prop} : ∀ {as : List Ty}, Ty.DataInTys N as ↔ ∀ a ∈ as, a.DataIn N
  | [] => by simp [Ty.DataInTys]
  | a :: as => by simp [Ty.DataInTys, Ty.dataInTys_iff (as := as)]

mutual
  theorem Ty.dataIn_shiftV {N : DataName → Prop} (k c : Nat) {a : Ty} :
      (a.shiftV k c).DataIn N ↔ a.DataIn N := by
    match a with
    | .data d as => simp only [Ty.shiftV, Ty.DataIn, Ty.dataInTys_shiftV]
    | .list a | .reference a | .lazy a | .set a | .dict _ a => simp only [Ty.shiftV, Ty.DataIn, Ty.dataIn_shiftV]
    | .refined a _ => simp only [Ty.shiftV, Ty.DataIn, Ty.dataIn_shiftV]
    | .fn _ ps r e =>
      simp only [Ty.shiftV, Ty.DataIn, Ty.dataInTys_shiftV, Ty.dataIn_shiftV, Eff.dataIn_shiftV]
    | .cont b t e => simp only [Ty.shiftV, Ty.DataIn, Ty.dataIn_shiftV, Eff.dataIn_shiftV]
    | .map a b => simp only [Ty.shiftV, Ty.DataIn, Ty.dataIn_shiftV]
    | .tapp _ as | .external _ as => simp only [Ty.shiftV, Ty.DataIn, Ty.dataInTys_shiftV]
    | .dependentFn t => simp only [Ty.shiftV, Ty.DataIn, Tel.dataIn_shiftV]
    | .ctor _ | .base _ | .opaque _ _ | .tvar _ | .bytes | .scoped _ _ _ | .pathBases | .scopePattern _ =>
      simp only [Ty.shiftV]
  theorem Tel.dataIn_shiftV {N : DataName → Prop} (k c : Nat) {t : Tel} :
      (Tel.shiftV k c t).DataIn N ↔ t.DataIn N := by
    match t with
    | .done r e => simp only [Tel.shiftV, Tel.DataIn, Ty.dataIn_shiftV, Eff.dataIn_shiftV]
    | .param _ a t => simp only [Tel.shiftV, Tel.DataIn, Ty.dataIn_shiftV, Tel.dataIn_shiftV]
  theorem Ty.dataInTys_shiftV {N : DataName → Prop} (k c : Nat) {as : List Ty} :
      Ty.DataInTys N (shiftVTys k c as) ↔ Ty.DataInTys N as := by
    match as with
    | [] => simp only [shiftVTys]
    | a :: as => simp only [shiftVTys, Ty.DataInTys, Ty.dataIn_shiftV, Ty.dataInTys_shiftV]
  theorem Eff.dataIn_shiftV {N : DataName → Prop} (k c : Nat) {e : Eff} :
      (Eff.shiftV k c e).DataIn N ↔ e.DataIn N := by
    match e with
    | .mk _ fs => simp only [Eff.shiftV, Eff.DataIn, Ty.dataInTys_shiftV]
end

theorem Eff.dataIn_iff {N : DataName → Prop} {e : Eff} : e.DataIn N ↔ ∀ t ∈ e.fails, t.DataIn N := by
  cases e; simp only [Eff.DataIn, Eff.fails, Ty.dataInTys_iff]

theorem Ty.dataIn_core {N : DataName → Prop} : ∀ {a : Ty}, a.DataIn N → a.core.DataIn N
  | .refined a _, h => Ty.dataIn_core (a := a) h
  | .base _, h | .opaque _ _, h | .data _ _, h | .list _, h | .fn _ _ _ _, h | .tvar _, h | .reference _, h
  | .lazy _, h | .cont _ _ _, h | .map _ _, h | .set _, h | .bytes, h | .dict _ _, h | .tapp _ _, h
  | .ctor _, h | .dependentFn _, h | .external _ _, h | .scoped _ _ _, h | .pathBases, h
  | .scopePattern _, h => h

theorem Ty.dataIn_toTel {N : DataName → Prop} : ∀ {ns : List String} {ps : List Ty} {r : Ty} {e : Eff},
    ns.length = ps.length → (Ty.toTel ns ps r e).DataIn N → Ty.DataInTys N ps ∧ r.DataIn N ∧ e.DataIn N
  | [], [], r, e, _, h => ⟨trivial, h.1, h.2⟩
  | _ :: ns, a :: ps, r, e, hl, h => by
    simp only [Ty.toTel, Tel.DataIn] at h
    have hlen : ns.length = (shiftVTys 1 0 ps).length := by
      rw [Nat.succ.inj hl]; clear hl h; induction ps with
      | nil => rfl
      | cons _ _ ih => simp only [shiftVTys, List.length_cons, ih]
    obtain ⟨hps, hr, he⟩ := Ty.dataIn_toTel (ns := ns) hlen h.2
    exact ⟨⟨h.1, (Ty.dataInTys_shiftV 1 0).mp hps⟩, (Ty.dataIn_shiftV 1 0).mp hr, (Eff.dataIn_shiftV 1 0).mp he⟩

mutual
  theorem Ty.dataIn_norm {N : DataName → Prop} {a : Ty} (h : a.DataIn N) : a.norm.DataIn N := by
    match a with
    | .data d as => exact ⟨h.1, Ty.dataInTys_norm h.2⟩
    | .list a | .reference a | .lazy a | .set a | .dict _ a => exact Ty.dataIn_norm (a := a) h
    | .fn _ ps r e => exact ⟨Ty.dataInTys_norm h.1, Ty.dataIn_norm h.2.1, Eff.dataIn_norm h.2.2⟩
    | .cont b t e => exact ⟨Ty.dataIn_norm h.1, Ty.dataIn_norm h.2.1, Eff.dataIn_norm h.2.2⟩
    | .map a b => exact ⟨Ty.dataIn_norm h.1, Ty.dataIn_norm h.2⟩
    | .tapp _ as | .external _ as => exact Ty.dataInTys_norm (as := as) h
    | .refined a p =>
      have hc := Ty.dataIn_core (Ty.dataIn_norm (a := a) h)
      simp only [Ty.norm, Ty.refineNorm]
      cases (a.norm.refinementPredicates ++ p.conjuncts) with
      | nil => exact hc
      | cons _ _ => exact hc
    | .dependentFn t =>
      have ht := Tel.dataIn_norm (t := t) h
      simp only [Ty.norm]
      unfold Ty.foldFn
      split
      · rename_i f hf
        have he := (Tel.fnView?_eq_some_iff _ _).mp hf
        rw [← he] at ht
        exact Ty.dataIn_toTel f.names_wf.1 ht
      · exact ht
    | .ctor _ | .base _ | .opaque _ _ | .tvar _ | .bytes | .scoped _ _ _ | .pathBases | .scopePattern _ => exact h
  theorem Tel.dataIn_norm {N : DataName → Prop} {t : Tel} (h : t.DataIn N) : (Tel.norm t).DataIn N := by
    match t with
    | .done r e => exact ⟨Ty.dataIn_norm h.1, Eff.dataIn_norm h.2⟩
    | .param _ a t => exact ⟨Ty.dataIn_norm h.1, Tel.dataIn_norm h.2⟩
  theorem Ty.dataInTys_norm {N : DataName → Prop} {as : List Ty} (h : Ty.DataInTys N as) :
      Ty.DataInTys N (Ty.normTys as) := by
    match as with
    | [] => trivial
    | a :: as => exact ⟨Ty.dataIn_norm h.1, Ty.dataInTys_norm h.2⟩
  theorem Eff.dataIn_norm {N : DataName → Prop} {e : Eff} (h : e.DataIn N) : (Eff.norm e).DataIn N := by
    match e with
    | .mk _ fs =>
      have hn := Ty.dataInTys_norm (as := fs) h
      simp only [Eff.norm, Eff.DataIn, Ty.dataInTys_iff] at hn ⊢
      exact fun t ht => hn t (Order.mem_sortUnique.mp ht)
end

/-- 型と行の像が全て N に入る置換の環境。 -/
def SubstEnv.DataIn (N : DataName → Prop) (θ : SubstEnv) : Prop :=
  (∀ i, (θ.types i).DataIn N) ∧ ∀ e ∈ θ.rows, e.DataIn N

theorem SubstEnv.DataIn.up {N : DataName → Prop} {θ : SubstEnv} (h : θ.DataIn N) : θ.up.DataIn N := by
  refine ⟨fun i => (Ty.dataIn_shiftV 1 0).mpr (h.1 i), fun e he => ?_⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact (Eff.dataIn_shiftV 1 0).mpr (h.2 e' he')

theorem Ty.dataIn_rawApply {N : DataName → Prop} : ∀ {t : Ty} {as : List Ty}, t.DataIn N → Ty.DataInTys N as →
    (rawApply t as).DataIn N
  | .ctor (.data d), as, ht, has => ⟨ht, has⟩
  | .ctor .list, as, _, has | .ctor .set, as, _, has | .ctor .reference, as, _, has
  | .ctor .lazy, as, _, has => by
    cases as with
    | nil => trivial
    | cons a _ => exact has.1
  | .ctor .map, as, _, has => by
    match as with
    | [] => exact ⟨trivial, trivial⟩
    | [a] => exact ⟨has.1, trivial⟩
    | a :: b :: _ => exact ⟨has.1, has.2.1⟩
  | .tvar _, _, _, has => has
  | .refined a _, as, ht, has => Ty.dataIn_rawApply (t := a) ht has
  | .base _, _, ht, _ | .opaque _ _, _, ht, _ | .data _ _, _, ht, _ | .list _, _, ht, _
  | .fn _ _ _ _, _, ht, _ | .reference _, _, ht, _ | .lazy _, _, ht, _ | .cont _ _ _, _, ht, _
  | .map _ _, _, ht, _ | .set _, _, ht, _ | .bytes, _, ht, _ | .dict _ _, _, ht, _
  | .tapp _ _, _, ht, _ | .dependentFn _, _, ht, _ | .external _ _, _, ht, _
  | .scoped _ _ _, _, ht, _ | .pathBases, _, ht, _ | .scopePattern _, _, ht, _ => ht

mutual
  theorem Ty.dataIn_rawBind {N : DataName → Prop} {θ : SubstEnv} (hθ : θ.DataIn N) {a : Ty} (h : a.DataIn N) :
      (a.rawBind θ).DataIn N := by
    match a with
    | .data d as => exact ⟨h.1, Ty.dataInTys_rawBind hθ h.2⟩
    | .list a | .reference a | .lazy a | .set a | .dict _ a => exact Ty.dataIn_rawBind hθ (a := a) h
    | .refined a _ => exact Ty.dataIn_rawBind hθ (a := a) h
    | .fn _ ps r e => exact ⟨Ty.dataInTys_rawBind hθ h.1, Ty.dataIn_rawBind hθ h.2.1, Eff.dataIn_rawBind hθ h.2.2⟩
    | .cont b t e => exact ⟨Ty.dataIn_rawBind hθ h.1, Ty.dataIn_rawBind hθ h.2.1, Eff.dataIn_rawBind hθ h.2.2⟩
    | .map a b => exact ⟨Ty.dataIn_rawBind hθ h.1, Ty.dataIn_rawBind hθ h.2⟩
    | .tvar i => exact hθ.1 i
    | .tapp i as => exact Ty.dataIn_rawApply (hθ.1 i) (Ty.dataInTys_rawBind hθ (as := as) h)
    | .external _ as => exact Ty.dataInTys_rawBind hθ (as := as) h
    | .dependentFn t => exact Tel.dataIn_rawBind hθ (t := t) h
    | .ctor _ | .base _ | .opaque _ _ | .bytes | .scoped _ _ _ | .pathBases | .scopePattern _ => exact h
  theorem Tel.dataIn_rawBind {N : DataName → Prop} {θ : SubstEnv} (hθ : θ.DataIn N) {t : Tel} (h : t.DataIn N) :
      (Tel.rawBind θ t).DataIn N := by
    match t with
    | .done r e => exact ⟨Ty.dataIn_rawBind hθ h.1, Eff.dataIn_rawBind hθ h.2⟩
    | .param _ a t => exact ⟨Ty.dataIn_rawBind hθ h.1, Tel.dataIn_rawBind hθ.up h.2⟩
  theorem Ty.dataInTys_rawBind {N : DataName → Prop} {θ : SubstEnv} (hθ : θ.DataIn N) {as : List Ty}
      (h : Ty.DataInTys N as) : Ty.DataInTys N (rawBindTys θ as) := by
    match as with
    | [] => trivial
    | a :: as => exact ⟨Ty.dataIn_rawBind hθ h.1, Ty.dataInTys_rawBind hθ h.2⟩
  theorem Eff.dataIn_rawBind {N : DataName → Prop} {θ : SubstEnv} (hθ : θ.DataIn N) {e : Eff} (h : e.DataIn N) :
      (Eff.rawBind θ e).DataIn N := by
    match e with
    | .mk a fs =>
      have hfs := Ty.dataInTys_rawBind hθ (as := fs) h
      simp only [Eff.rawBind, Eff.DataIn, Ty.dataInTys_iff, List.mem_append] at hfs ⊢
      rintro t (ht | ht)
      · exact hfs t ht
      · simp only [rowFails, List.mem_flatMap] at ht
        obtain ⟨i, -, ht⟩ := ht
        cases hi : θ.rows[i]? with
        | none => simp [hi] at ht
        | some e =>
          simp only [hi] at ht
          exact Eff.dataIn_iff.mp (hθ.2 e (List.mem_of_getElem? hi)) t ht
end

theorem Ty.dataIn_subst {N : DataName → Prop} {a : Ty} {ts : List Ty} (ha : a.DataIn N)
    (hts : ∀ t ∈ ts, t.DataIn N) : (a.subst ts []).DataIn N := by
  refine Ty.dataIn_norm (Ty.dataIn_rawBind ⟨fun i => ?_, fun e he => by simp [typeEnvAt] at he⟩ ha)
  simp only [typeEnvAt, Nat.not_lt_zero, ite_false, Nat.sub_zero, shiftTypes_zero]
  split
  · rename_i hi
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact hts _ (List.getElem_mem hi)
  · trivial

mutual
  theorem Ty.Declared.dataIn {P : Program} {C Γ} {a : Ty} (hd : Ty.Declared P C Γ a) : a.DataIn P.HasData := by
    match a with
    | .data d as =>
      obtain ⟨⟨n, hn, -⟩, has⟩ := hd
      exact ⟨Or.inl hn.1, declaredTys_dataIn has⟩
    | .ctor (.data d) =>
      obtain ⟨n, hn⟩ := hd
      exact Or.inl hn.1
    | .list a | .reference a | .lazy a | .set a | .dict _ a => exact Ty.Declared.dataIn (a := a) hd
    | .refined a _ => exact Ty.Declared.dataIn (a := a) hd.1
    | .fn _ ps r e => exact ⟨declaredTys_dataIn hd.1, Ty.Declared.dataIn hd.2.1, declaredEff_dataIn hd.2.2⟩
    | .cont b t e => exact ⟨Ty.Declared.dataIn hd.1, Ty.Declared.dataIn hd.2.1, declaredEff_dataIn hd.2.2⟩
    | .map a b => exact ⟨Ty.Declared.dataIn hd.1, Ty.Declared.dataIn hd.2⟩
    | .tapp _ as => exact declaredTys_dataIn hd.2
    | .external _ as => exact declaredTys_dataIn hd.2
    | .dependentFn t => exact Tel.Declared.dataIn (t := t) hd
    | .ctor .list | .ctor .set | .ctor .map | .ctor .reference | .ctor .lazy | .base _ | .opaque _ _ | .tvar _
    | .bytes | .scoped _ _ _ | .pathBases | .scopePattern _ => trivial
  theorem Tel.Declared.dataIn {P : Program} {C Γ} {t : Tel} (hd : Tel.Declared P C Γ t) : t.DataIn P.HasData := by
    match t with
    | .done r e => exact ⟨Ty.Declared.dataIn hd.1, declaredEff_dataIn hd.2⟩
    | .param _ a t => exact ⟨Ty.Declared.dataIn hd.1, Tel.Declared.dataIn hd.2⟩
  theorem declaredTys_dataIn {P : Program} {C Γ} {as : List Ty} (hd : declaredTys P C Γ as) :
      Ty.DataInTys P.HasData as := by
    match as with
    | [] => trivial
    | a :: as => exact ⟨Ty.Declared.dataIn hd.1, declaredTys_dataIn hd.2⟩
  theorem declaredEff_dataIn {P : Program} {C Γ} {e : Eff} (hd : declaredEff P C Γ e) : e.DataIn P.HasData := by
    match e with
    | .mk _ fs => exact declaredTys_dataIn hd
end

/-! ### 住む値の逆向きの移送 -/

theorem Program.Extends.dataArity_rev (h : P.Extends P') {d n} (hd : P'.DataArity d n) (hn : P.HasData d) :
    P.DataArity d n := by
  obtain ⟨⟨c, cd, hc, he⟩, hall⟩ := hd
  exact ⟨⟨c, cd, h.consData hc he hn, he⟩, fun c' cd' hc' he' => hall c' cd' (h.cons _ _ hc') he'⟩

/-- 公開の欄の型が読む data 型の名前。 -/
def ScopePublic.PublicTy.dataNames : ScopePublic.PublicTy → List DataName
  | .string | .integer | .bytes => []
  | .list a => a.dataNames
  | .option a => "Option" :: a.dataNames
  | .data d => [d]

theorem ScopePublic.PublicTy.dataNames_of_dataIn {N : DataName → Prop} :
    ∀ {a : ScopePublic.PublicTy}, a.ty.DataIn N → ∀ d ∈ a.dataNames, N d
  | .string, _, _, hd | .integer, _, _, hd | .bytes, _, _, hd => by simp [dataNames] at hd
  | .list a, h, d, hd => dataNames_of_dataIn (a := a) h d hd
  | .option a, h, d, hd => by
    simp only [dataNames, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact h.1
    · exact dataNames_of_dataIn (a := a) h.2.1 d hd
  | .data e, h, d, hd => by
    simp only [dataNames, List.mem_singleton] at hd
    exact hd ▸ h.1

/-- 公開の宣言の一段の到達。名前の列の data 型の公開の構成子の欄が読む名前を足す。 -/
def ScopePublic.reachStep (R : List DataName) : List DataName :=
  (R ++ (ScopePublic.constructors.filter (fun c => c.2.1 ∈ R)).flatMap
    (fun c => c.2.2.flatMap ScopePublic.PublicTy.dataNames)).eraseDups

def ScopePublic.reach : Nat → List DataName → List DataName
  | 0, R => R
  | n + 1, R => ScopePublic.reach n (ScopePublic.reachStep R)

/-- At の誤り型から、公開の宣言の全ての data 型と Option へ届く。 -/
theorem ScopePublic.reach_all :
    (∀ d ∈ ScopePublic.all, d.name ∈ ScopePublic.reach 5 ["Scope.ScopeError"]) ∧
      "Option" ∈ ScopePublic.reach 5 ["Scope.ScopeError"] := by
  decide

/-- 公開の構成子を P' が持ち、P がその data 型に名前を持てば、欄の型が読む名前も P に名前を持つ。 -/
theorem ScopePublic.reach_sound (h : P.Extends P') (hwf : P.WellFormed) (hp : P'.HasScopePublic) :
    ∀ n R, (∀ d ∈ R, P.HasData d) → ∀ d ∈ ScopePublic.reach n R, P.HasData d := by
  intro n
  induction n with
  | zero => intro R hR; exact hR
  | succ n ih =>
    intro R hR
    apply ih
    intro d hd
    simp only [ScopePublic.reachStep, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hd
    rcases hd with hd | ⟨⟨c, e, as⟩, ⟨hc, he⟩, a, ha, hda⟩
    · exact hR d hd
    · have hP' := hp.cons c e as hc
      have hPc : P.cons c = some ⟨e, 0, as.map ScopePublic.PublicTy.ty⟩ := h.consData hP' rfl (hR e he)
      have hs := (hwf.cons c _ hPc).2 a.ty (List.mem_map_of_mem ha)
      exact ScopePublic.PublicTy.dataNames_of_dataIn hs.2.1.declared.dataIn d hda

theorem Program.HasScopePublic.ofExtends_rev (h : P.Extends P') (hwf : P.WellFormed) (hp : P'.HasScopePublic)
    (hd : P.HasData "Scope.ScopeError") : P.HasScopePublic := by
  have hr := ScopePublic.reach_sound h hwf hp 5 ["Scope.ScopeError"] (by simp [hd])
  have hopt := hr _ ScopePublic.reach_all.2
  refine ⟨fun d hm => h.dataArity_rev (hp.arity d hm) (hr _ (ScopePublic.reach_all.1 d hm)),
    fun c d as hc => ?_, h.dataArity_rev hp.optionArity hopt, h.consData hp.optionSome rfl hopt,
    h.consData hp.optionNone rfl hopt⟩
  have hdm : d ∈ ScopePublic.all.map ScopePublic.PublicData.name := by
    simp only [ScopePublic.constructors, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨dd, hdd, _, _, he⟩ := hc
    cases he
    exact List.mem_map_of_mem hdd
  obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdm
  exact h.consData (hp.cons c _ as hc) rfl (hr _ (ScopePublic.reach_all.1 dd hdd))

theorem ResultShape.StandardError.ofExtends_rev (h : P.Extends P') (hwf : P.WellFormed) {shape : ResultShape}
    (hs : shape.StandardError P') (hd : P.HasData "Scope.ScopeError") : shape.StandardError P := by
  obtain ⟨he, ha, ⟨cd, hc, hcd, rest⟩, hp⟩ := hs
  exact ⟨he, h.dataArity_rev ha hd, ⟨cd, h.consData hc hcd hd, hcd, rest⟩, hp.ofExtends_rev h hwf hd⟩

mutual
  theorem Inhabits.ofExtends (h : P.Extends P') {a v} (hi : Inhabits P a v) : Inhabits P' a v := by
    match hi with
    | .const => exact .const
    | .con hc hn hw hargs => exact .con (h.cons _ _ hc) hn hw (hargs.ofExtends h)
    | .atError hs => exact .atError (hs.ofExtends h)
    | .list he => exact .list (he.ofExtends h)
    | .refined hi hr => exact .refined (hi.ofExtends h) hr
    | .fn => exact .fn
    | .dependentFn => exact .dependentFn
    | .tvar => exact .tvar
    | .reference => exact .reference
    | .lazy => exact .lazy
    | .cont => exact .cont
    | .map => exact .map
    | .set => exact .set
    | .bytes => exact .bytes
    | .dict => exact .dict
    | .tapp => exact .tapp
    | .ctor => exact .ctor
    | .external => exact .external
    | .scoped => exact .scoped
    | .pathBases => exact .pathBases
    | .scopePattern => exact .scopePattern
    | .checked => exact .checked
    | .checkedRequest => exact .checkedRequest
    | .checkedAtOpaque => exact .checkedAtOpaque
  theorem InhabitsAll.ofExtends (h : P.Extends P') {as vs} (hi : InhabitsAll P as vs) : InhabitsAll P' as vs := by
    match hi with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (hv.ofExtends h) (hs.ofExtends h)
  theorem InhabitsEach.ofExtends (h : P.Extends P') {a vs} (hi : InhabitsEach P a vs) : InhabitsEach P' a vs := by
    match hi with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (hv.ofExtends h) (hs.ofExtends h)
end

mutual
  /-- P で名前を持つ data 型だけを読む型の P' の住む値は、P の住む値である。 -/
  theorem Inhabits.ofExtends_rev (h : P.Extends P') (hwf : P.WellFormed) {a v} (hi : Inhabits P' a v)
      (ha : a.DataIn P.HasData) : Inhabits P a v := by
    match hi with
    | .const => exact .const
    | .con (ts := ts) (cd := cd) hc hn hw hargs =>
      have hP := h.consData hc rfl ha.1
      have hts := Ty.dataInTys_iff.mp ha.2
      refine .con hP hn hw (hargs.ofExtends_rev h hwf (Ty.dataInTys_iff.mpr fun x hx => ?_))
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact Ty.dataIn_subst ((hwf.cons _ cd hP).2 b hb).2.1.declared.dataIn hts
    | .atError hs => exact .atError (hs.ofExtends_rev h hwf ha.1)
    | .list he => exact .list (he.ofExtends_rev h hwf ha)
    | .refined hi hr => exact .refined (hi.ofExtends_rev h hwf ha) hr
    | .fn => exact .fn
    | .dependentFn => exact .dependentFn
    | .tvar => exact .tvar
    | .reference => exact .reference
    | .lazy => exact .lazy
    | .cont => exact .cont
    | .map => exact .map
    | .set => exact .set
    | .bytes => exact .bytes
    | .dict => exact .dict
    | .tapp => exact .tapp
    | .ctor => exact .ctor
    | .external => exact .external
    | .scoped => exact .scoped
    | .pathBases => exact .pathBases
    | .scopePattern => exact .scopePattern
    | .checked => exact .checked
    | .checkedRequest => exact .checkedRequest
    | .checkedAtOpaque => exact .checkedAtOpaque
  theorem InhabitsAll.ofExtends_rev (h : P.Extends P') (hwf : P.WellFormed) {as vs} (hi : InhabitsAll P' as vs)
      (ha : Ty.DataInTys P.HasData as) : InhabitsAll P as vs := by
    match hi with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (hv.ofExtends_rev h hwf ha.1) (hs.ofExtends_rev h hwf ha.2)
  theorem InhabitsEach.ofExtends_rev (h : P.Extends P') (hwf : P.WellFormed) {a vs} (hi : InhabitsEach P' a vs)
      (ha : a.DataIn P.HasData) : InhabitsEach P a vs := by
    match hi with
    | .nil => exact .nil
    | .cons hv hs => exact .cons (hv.ofExtends_rev h hwf ha) (hs.ofExtends_rev h hwf ha)
end

/-- P で宣言済みの型の網羅性は、P と P' で同じである。 -/
theorem Program.extends_exhaustive {P P' : Program} : Program.ExtendsExhaustiveStatement P P' := by
  intro h hwf C Γ a ps hd
  have hn : a.norm.DataIn P.HasData := hd.norm.dataIn
  exact ⟨fun hex v hv => hex v (hv.ofExtends_rev h hwf hn), fun hex v hv => hex v (hv.ofExtends h)⟩

end
end Benitoite.Release.Refinement
