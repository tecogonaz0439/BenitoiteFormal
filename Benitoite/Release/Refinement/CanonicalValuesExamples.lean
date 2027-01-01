import Benitoite.Release.Refinement.CanonicalValues

/-! # 閉じた文脈の値の構文の例

閉じた文脈の型付きの値の構文（Boolean・List・data・空の篩・外部の参照など）を、逆転の補題から読む例。
-/

namespace Benitoite.Release.Refinement

/-- 型付きの Boolean は実際の if の二つの値のどちらかである。 -/
example {P B Ψ Q C Φ v T} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .base .boolean) :
    v = .const (.boolean true) ∨ v = .const (.boolean false) := by
  obtain ⟨b,rfl⟩ := h.canonical_boolean ht
  cases b <;> simp
/-- List の実要素を宣言された到達要素型へ渡す。 -/
example {P B Ψ Q C Φ v T a} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.listCore = some a) :
    ∃ vs, v = .list vs ∧ ∀ w ∈ vs, ∃ b,
      HasTypeVQ P B Ψ Q C [] Φ w b ∧ Ty.LeQ P [] .empty [] Φ b a := by
  obtain ⟨vs,b,hv,hb,⟨_,_,le⟩⟩ := h.canonical_list ht
  exact ⟨vs,hv,fun w hw => ⟨b,hb.member hw,le.stripScope_nil⟩⟩
/-- data の二つの導入経路を分け、AtError の同じ一欄の宣言を保持する。 -/
example {P B Ψ Q C Φ v T d ts} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .data d ts) :
    (∃ c us vs cd, v = .con c us vs ∧ P.cons c = some cd ∧
      HasTypeVsQ P B Ψ Q C [] Φ vs (cd.args.map (Ty.subst us []))) ∨
    (∃ detail, ∃ shape : ResultShape, v = .atError detail ∧ shape.Declared P ∧
      T.norm.core = shape.errorType.norm.core ∧ detail.values.length = 1) := by
  rcases h.canonical_data ht with ⟨c,us,vs,hv⟩ | ⟨detail,hv⟩
  · obtain ⟨cd,hc,_,_,_,hs,_⟩ := h.inv_con hv
    exact Or.inl ⟨c,us,vs,cd,hv,hc,hs⟩
  · obtain ⟨sh,hs,he⟩ := h.inv_atError hv
    exact Or.inr ⟨detail,sh,hv,hs,he,rfl⟩
/-- 空篩の不在を空の網羅性の前提へ供給する。 -/
example {P a v} : ¬ Inhabits P (.refined a .falsity) v := fun h => h.not_falsity
/-- ハンドルの名目IDから同じcomponent/resourceを持つ宣言を得る。 -/
example {P B Ψ Q C Γ Φ v T h ts}
    (typed : HasTypeVQ P B Ψ Q C Γ Φ v T) (hv : v = .externalHandle h ts) :
    ∃ td : ExternalTypeDecl, P.externalType h.typeId = some td ∧
      td.component = h.component ∧ td.resource = h.resource ∧ ts.length = td.arity := by
  obtain ⟨td,hd,hc,hr,hn,_,_⟩ := typed.inv_externalHandle hv
  exact ⟨td,hd,hc,hr,hn⟩
/-- 不正なsnapshotを型付きの発行値として受け付けない。 -/
example {P B Ψ Q C Γ Φ T snapshot} (bad : ¬ snapshot.Valid) :
    ¬ HasTypeVQ P B Ψ Q C Γ Φ (.pathBases snapshot) T := by
  intro typed
  exact bad (typed.inv_pathBases rfl).1
/-- 同じ範囲の形成・正規形・kindを取り出す。 -/
example {P B Ψ Q C Γ Φ T range}
    (typed : HasTypeVQ P B Ψ Q C Γ Φ (.scopePattern range) T) :
    range.WF ∧ range.Canonical ∧ ∃ kind, range.FitsKind kind := by
  obtain ⟨kind,hw,hc,hk,_⟩ := typed.inv_scopePattern rfl
  exact ⟨hw,hc,kind,hk⟩
example {P B Ψ Q C Φ v T t}
    (h : HasTypeVQ P B Ψ Q C [] Φ v T) (ht : T.fnCore = some t)
    (hempty : ∀ f ts es rs, v = .fnRef f ts es rs → rs = [])
    (hemptyOp : ∀ o ts rs, v = .op o ts rs → rs = []) :=
  h.canonical_function_no_ranges ht hempty hemptyOp
/-- 関数の八構文から、同じ到達列へ至る元契約の注釈を供給する。 -/
example {P B Ψ Q C Φ v T u} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.fnCore = some u) :
    ∃ t, Ty.Annotation P C [] (.dependentFn t) ∧ TelClosure P [] .empty [] Φ t u := by
  have strip : ∀ {t u}, TelClosure.Scoped P B C [] Φ t u → TelClosure P [] .empty [] Φ t u :=
    fun ⟨_, _, l⟩ => l.stripScope_nil
  rcases h.canonical_function ht with ⟨f,ts,es,rs,hv⟩ | ⟨b,ts,es,rs,hv⟩ |
    ⟨o,ts,rs,hv⟩ | ⟨ns,ps,body,hv⟩ | ⟨t,body,hv⟩ | ⟨runtime,body,hv⟩ |
    ⟨a,e,hv⟩ | ⟨f,ts,hv⟩
  · obtain ⟨d,w,rs',hrs,_,_,_,_,hi,hw,rel⟩ := h.inv_fnRef_ranges hv
    cases Option.some.inj (hw.symm.trans ht)
    exact ⟨_,hi.result,strip rel⟩
  · obtain ⟨sg,w,_,_,_,_,hi,hw,rel⟩ := h.inv_prim hv
    cases Option.some.inj (hw.symm.trans ht)
    exact ⟨_,hi.result,strip rel⟩
  · obtain ⟨od,w,_,_,_,_,hi,hw,rel⟩ := h.inv_op_ranges hv
    cases Option.some.inj (hw.symm.trans ht)
    exact ⟨_,hi.result,strip rel⟩
  · obtain ⟨r,e,w,_,hwf,hs,_,hd,hw,rel⟩ := h.inv_lam hv
    cases Option.some.inj (hw.symm.trans ht)
    exact ⟨_,(show Ty.Annotation P C [] (.fn ns ps r e) from ⟨hwf,hs,hd⟩).toTel,strip rel⟩
  · obtain ⟨w,ha,_,hw,rel⟩ := h.inv_dependentLam hv
    cases Option.some.inj (hw.symm.trans ht)
    exact ⟨_,ha,strip rel⟩
  · obtain ⟨t,w,ha,_,_,hw,rel⟩ := h.inv_closure hv
    cases Option.some.inj (hw.symm.trans ht)
    exact ⟨t,ha,strip rel⟩
  · obtain ⟨w,ha,_,_,_,hw,rel⟩ := h.inv_raise hv
    cases Option.some.inj (hw.symm.trans ht)
    exact ⟨_,ha.toTel,strip rel⟩
  · obtain ⟨d,w,_,_,_,hi,hw,rel⟩ := h.inv_externalRef hv
    cases Option.some.inj (hw.symm.trans ht)
    exact ⟨_,hi.result,strip rel⟩
/-- Mapの構文と二列の型付け・同長を同じ導出から返す。 -/
example {P B Ψ Q C Φ v T a b} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .map a b) :
    ∃ ks vs k w, v = .mapV ks vs ∧ ks.length = vs.length ∧
      HasTypeEachQ P B Ψ Q C [] Φ ks k ∧ HasTypeEachQ P B Ψ Q C [] Φ vs w := by
  obtain ⟨ks,vs,hv⟩ := h.canonical_map ht
  obtain ⟨k,w,_,_,hk,hw,hlen,_⟩ := h.inv_mapV hv
  exact ⟨ks,vs,k,w,hv,hlen,hk,hw⟩
example {P B Ψ Q C Φ v T a} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .set a) :
    ∃ vs k, v = .setV vs ∧ HasTypeEachQ P B Ψ Q C [] Φ vs k ∧ k.norm = a.norm := by
  obtain ⟨vs,hv⟩ := h.canonical_set ht
  obtain ⟨k,w,hk,_,_,hw,he⟩ := h.inv_setV hv
  cases Ty.set.inj (hw.symm.trans ht)
  exact ⟨vs,k,hv,hk,he⟩
example {P B Ψ Q C Φ v T} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .bytes) :
    ∃ bs, v = .bytesV bs ∧ ∀ b ∈ bs, b ≤ 255 := by
  obtain ⟨bs,hv⟩ := h.canonical_bytes ht
  exact ⟨bs,hv,(h.inv_bytesV hv).1⟩
example {P B Ψ Q C Φ v T cl a} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .dict cl a) :
    (∃ i ts vs xs id, v = .dict i ts vs xs ∧ P.impls i = some id) ∨
    (∃ w super cl' a' cd, v = .super w super ∧ P.classes cl' = some cd ∧
      super ∈ cd.supers ∧ HasTypeVQ P B Ψ Q C [] Φ w (.dict cl' a')) := by
  rcases h.canonical_dict ht with ⟨i,ts,vs,xs,hv⟩ | ⟨w,super,hv⟩
  · obtain ⟨id,_,hi,_⟩ := h.inv_dict hv
    exact Or.inl ⟨i,ts,vs,xs,id,hv,hi⟩
  · obtain ⟨cl',a',cd,hw,hc,hs,_⟩ := h.inv_super hv
    exact Or.inr ⟨w,super,cl',a',cd,hv,hc,hs,hw⟩
example {P B Ψ Q C Φ v T id ts} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .external id ts) :
    ∃ handle us td, v = .externalHandle handle us ∧
      P.externalType handle.typeId = some td ∧ td.component = handle.component ∧
      td.resource = handle.resource ∧ us.length = td.arity := by
  obtain ⟨handle,us,hv⟩ := h.canonical_external ht
  obtain ⟨td,hd,hc,hr,hn,_,_⟩ := h.inv_externalHandle hv
  exact ⟨handle,us,td,hv,hd,hc,hr,hn⟩
example {P B Ψ Q C Φ v T} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .pathBases) :
    ∃ snapshot, v = .pathBases snapshot ∧ snapshot.Valid := by
  obtain ⟨snapshot,hv⟩ := h.canonical_pathBases ht
  exact ⟨snapshot,hv,(h.inv_pathBases hv).1⟩
example {P B Ψ Q C Φ v T kind} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.norm.core = .scopePattern kind) :
    ∃ range, v = .scopePattern range ∧ range.WF ∧ range.Canonical ∧ ∃ k, range.FitsKind k := by
  obtain ⟨range,hv⟩ := h.canonical_scopePattern ht
  obtain ⟨k,hw,hc,hk,_⟩ := h.inv_scopePattern hv
  exact ⟨range,hv,hw,hc,k,hk⟩
/-- 保持要求をconstや対象だけの値へ取り違えず、同じ要求の端点を返す。 -/
example {P B Ψ Q C Φ v T o kind ix} (h : HasTypeVQ P B Ψ Q C [] Φ v T)
    (ht : T.Holds o kind ix) :
    (∃ name payload, v = .const (.opaque name payload)) ∨
    (∃ target, v = .checked target) ∨
    (∃ target req, v = .checkedRequest target req ∧ req.reqTarget = some target) ∨
    (∃ r snapshot target req name k, v = .checkedAt r snapshot target req ∧
      CheckedWitness P B Ψ name k r snapshot target req) := by
  rcases h.canonical_held ht with hc | hp | ⟨target,req,hv⟩ | ⟨r,snapshot,target,req,hv⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hp)
  · obtain ⟨_,_,_,_,_,_,_,_,he,_⟩ := h.inv_checkedRequest hv
    exact Or.inr (Or.inr (Or.inl ⟨target,req,hv,he⟩))
  · obtain ⟨name,k,_,hw,_⟩ := h.inv_checkedAt hv
    exact Or.inr (Or.inr (Or.inr ⟨r,snapshot,target,req,name,k,hv,hw⟩))
/-- 閉じた値の導出では、変数型・型適用・型構成子・継続の型から値を作れない。 -/
example {P B Ψ Q C Φ v T} (h : HasTypeVQ P B Ψ Q C [] Φ v T) :
    (∀ i, T.norm.core ≠ .tvar i) ∧ (∀ i ts, T.norm.core ≠ .tapp i ts) ∧
    (∀ name, T.norm.core ≠ .ctor name) ∧ (∀ a b e, T.norm.core ≠ .cont a b e) := by
  have hf := valueForm_typed h rfl
  constructor
  · intro i he
    have hh := congrArg typeCode he
    simp only [typeCode_core,typeCode_norm,typeCode] at hh
    rw [hh] at hf
    exact hf
  constructor
  · intro i ts he
    have hh := congrArg typeCode he
    simp only [typeCode_core,typeCode_norm,typeCode] at hh
    rw [hh] at hf
    exact hf
  constructor
  · intro name he
    have hh := congrArg typeCode he
    simp only [typeCode_core,typeCode_norm,typeCode] at hh
    rw [hh] at hf
    exact hf
  · intro a b e he
    have hh := congrArg typeCode he
    simp only [typeCode_core,typeCode_norm,typeCode] at hh
    rw [hh] at hf
    exact hf

end Benitoite.Release.Refinement
