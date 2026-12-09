import Benitoite.Release.Refinement.Surface.CheckSubtyping
import Benitoite.Release.Refinement.Surface.Basic
import Benitoite.Release.Refinement.ValueTermSubstitution
import Benitoite.Release.Refinement.Surface.CheckValueBinding

/-! # 呼び出しの結果の頂上の篩を、元の値の項で外へ戻す

保持は元の各層と各スロットに対する構文判定だけで決める。条件外の層は先に除く。
-/
namespace Benitoite.Release.Refinement.Surface.CheckOuterValues
open CheckSubtyping

structure Slot where
  index : Nat
  sort : Option «Sort»
  constructors : List ConName
  value : Option Term

def Slot.retainable (slot : Slot) (p : Pred) : Bool :=
  match slot.sort, slot.value with
  | some s, some _ =>
      if bindingRelationEnabled s slot.constructors then
        ValueSlot.retainableAt s slot.constructors slot.index p
      else ValueSlot.predFree slot.index p
  | _, _ => ValueSlot.predFree slot.index p

def retainableLayer (slots : List Slot) (p : Pred) : Bool :=
  slots.all (fun slot => slot.retainable p)

/-- 元の束縛後の番号の昇順。値の項は元の文脈からn+1だけ持ち上げる。 -/
def slots (D : Declarations) (n : Nat) (types : List Ty) (terms : List (Option Term)) : List Slot :=
  types.reverse.zipIdx.map fun (a,i) =>
    { index := i+1, sort := a.sort?,
      constructors := match a.core with | .data d _ => D.dataConstructors d | _ => [],
      value := ((terms.reverse[i]?).join).map (termBind (fun j => some (.var (j+n+1)))) }

mutual
  def valueSlotsFree (n c : Nat) : Ty → Bool
    | .refined a p => valueSlotsFree n c a && decide (p.VarsIn (fun i => i < c+1 ∨ c+n+1 ≤ i))
    | .data _ as | .tapp _ as | .external _ as => typesSlotsFree n c as
    | .list a | .reference a | .lazy a | .set a | .dict _ a => valueSlotsFree n c a
    | .fn _ ps r e => typesSlotsFree n c ps && valueSlotsFree n c r && effectSlotsFree n c e
    | .cont b t e => valueSlotsFree n c b && valueSlotsFree n c t && effectSlotsFree n c e
    | .map a b => valueSlotsFree n c a && valueSlotsFree n c b
    | .dependentFn t => telSlotsFree n c t
    | _ => true
  def typesSlotsFree (n c : Nat) : List Ty → Bool
    | [] => true
    | a :: as => valueSlotsFree n c a && typesSlotsFree n c as
  def effectSlotsFree (n c : Nat) : Eff → Bool
    | .mk _ fs => typesSlotsFree n c fs
  def telSlotsFree (n c : Nat) : Tel → Bool
    | .done r e => valueSlotsFree n c r && effectSlotsFree n c e
    | .param _ a t => valueSlotsFree n c a && telSlotsFree n (c+1) t
end

def dropBound (n : Nat) : Ty → Ty
  | .refined a p =>
      if decide (p.VarsIn (fun i => i = 0 ∨ n < i)) then .refined (dropBound n a) p else dropBound n a
  | a => a

def outerType (n : Nat) (a : Ty) : Ty := (dropBound n a).renameValues (unshiftValue n 0)

def transferred (slot : Slot) (p : Pred) : Pred :=
  match slot.sort, slot.value with
  | some s, some u =>
      if bindingRelationEnabled s slot.constructors then ValueSlot.replacePred slot.index u p else p
  | _, _ => p

/-- 全ての像を元の文脈で確定してから、一度だけ同時置換する。 -/
def simultaneousImage (slots : List Slot) (i : Nat) : Option Term :=
  match slots.find? (fun slot => slot.index == i) with
  | some slot => match slot.sort, slot.value with
    | some s, some u => if bindingRelationEnabled s slot.constructors then some u else some (.var i)
    | _, _ => some (.var i)
  | none => some (.var i)

def replaceLayer (slots : List Slot) (p : Pred) : Pred := predBind (simultaneousImage slots) p

def transferActions (p : Pred) : List StepAccounting.Action :=
  let n := 1 + p.conjuncts.length
  List.replicate n (.work .writeCertificate .node) ++ List.replicate n (.work .checkCertificate .node)

def identityProof (p : Pred) : LogicCertificate :=
  {certificate := .leaf ⟨p, .valueSlotTransfer .unit [] 0 p, [.var 0], []⟩, actions := transferActions p}

def retainedLayerCertificate (slot : Slot) (p : Pred) : LogicCertificate :=
  match slot.sort, slot.value with
  | some s, some u =>
      {certificate := .leaf ⟨ValueSlot.replacePred slot.index u p,
        .valueSlotTransfer s slot.constructors slot.index p, [u], []⟩, actions := transferActions p}
  | _, _ => identityProof p

def transferLayer (a : Ty) (p : Pred) : List Slot → Pred × LeCertificate
  | [] => (p, .refl (.refined a p))
  | slot :: rest =>
      let q := transferred slot p
      let (r,tail) := transferLayer a q rest
      let step := if ValueSlot.predFree slot.index p then
          LeCertificate.convert (.refined a p) (.refined a q)
        else LeCertificate.refine (.refl a) p q (retainedLayerCertificate slot p)
      (r, .trans step tail)

def closeLayers (slots : List Slot) : Ty → Ty × LeCertificate
  | .refined a p =>
      let (b,inner) := closeLayers slots a
      if retainableLayer slots p then
        let (sequential,moved) := transferLayer b p slots
        let q := replaceLayer slots p
        let agreement := LeCertificate.convert (.refined b sequential) (.refined b q)
        (.refined b q, .trans (.refine inner p p (identityProof p)) (.trans moved agreement))
      else (b, .trans (.forget a p) inner)
  | a => (a, .refl a)

def eligible (n : Nat) (types : List Ty) (terms : List (Option Term)) (a : Ty) : Bool :=
  decide (n = types.length ∧ n = terms.length) && valueSlotsFree n 0 a.core

/-- 型とその同じ外側への証明書を、一つの計算から返す。 -/
def outerValues? (D : Declarations) (n : Nat) (types : List Ty)
    (terms : List (Option Term)) (a : Ty) : Option (Ty × LeCertificate) :=
  if eligible n types terms a then
    let (b,c) := closeLayers (slots D n types terms) a
    let result := b.renameValues (unshiftValue n 0)
    some (result, .trans c (.convert b (result.shiftV n 0)))
  else none

def outerTypeWithValues (D : Declarations) (n : Nat) (types : List Ty)
    (terms : List (Option Term)) (a : Ty) : Ty :=
  ((outerValues? D n types terms a).map Prod.fst).getD (outerType n a)

/-- 内部生成の証拠の診断。外部の(path,index)の表を読まない。 -/
def certificateQueries (Γ : Ctx) (Φ : List Pred) (path : List Nat)
    (c : LeCertificate) (limits : Option (Nat × Nat) := none) : LeCertificate :=
  match c with
  | .trans a b => .trans (certificateQueries Γ Φ path a limits) (certificateQueries Γ Φ path b limits)
  | .refine c p q proof =>
      let premises := p :: assumptions Γ Φ c.source
      .refine (certificateQueries Γ Φ path c limits) p q
        {proof.inContext (Γ.extend c.source) premises q with
          query := some ⟨path, premises, q⟩, constantLimits := limits}
  | .introduce a p proof =>
      let premises := assumptions Γ Φ a
      .introduce a p {proof.inContext (Γ.extend a) premises p with
        query := some ⟨path, premises, p⟩, constantLimits := limits}
  | c => c

/-- 新候補、A2Lの候補、ordinaryの順で実際のcheckerへ渡す。 -/
def preferClosing {ε α : Type} (test : α → Bool) (preferred : Except ε α)
    (middle legacy : Unit → Except ε α) : Except ε α :=
  CheckValueBinding.preferChecked test preferred
    (fun _ => CheckValueBinding.preferChecked test (middle ()) legacy)

theorem preferClosing_legacy {ε α : Type} (test : α → Bool) (preferred : Except ε α)
    (middle legacy : Unit → Except ε α) (v : α)
    (hl : legacy () = .ok v) (hc : test v = true) :
    ∃ result, preferClosing test preferred middle legacy = .ok result ∧ test result = true := by
  obtain ⟨m,hm,ht⟩ := CheckValueBinding.preferChecked_legacy test (middle ()) legacy v hl hc
  exact CheckValueBinding.preferChecked_legacy test preferred _ m hm ht

theorem preferClosing_middle {ε α : Type} (test : α → Bool) (preferred : Except ε α)
    (middle legacy : Unit → Except ε α) (v : α)
    (hm : middle () = .ok v) (hc : test v = true) :
    ∃ result, preferClosing test preferred middle legacy = .ok result ∧ test result = true := by
  have hi : CheckValueBinding.preferChecked test (middle ()) legacy = .ok v := by
    simp only [hm, CheckValueBinding.preferChecked, hc, ↓reduceIte]
  exact CheckValueBinding.preferChecked_legacy test preferred _ v hi hc

end Benitoite.Release.Refinement.Surface.CheckOuterValues
