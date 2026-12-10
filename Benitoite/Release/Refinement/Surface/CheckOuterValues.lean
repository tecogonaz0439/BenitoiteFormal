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

/-! ## 極性付きの閉じ方（設計書 02-05「Closing call result types」）

内側の位置の篩の層も、その位置の全体の極性で閉じる。telescope の深さ `d` の位置では、
番号 0 が篩の束縛、1..d が telescope の引数、d+1..d+n がスロットである。

- 全体が正の位置: スロットを読む層は、頂上の `closeLayers` と同じく値の項で置き換えて残すか除く。
- 全体が負か両方の位置: スロットを読む層があれば `none`。読まない層はそのまま残す。

証明書は枠の極性で向きを変える。正の枠は元の型から閉じた型へ、負の枠は閉じた型から
元の型へ向く。関数の引数と反変の型引数へ降りるときに枠を反転するので、
`TelCertificate.param` と `TypeArgsCertificate.contravariant` がそのまま使える。
証明書は検査器が再検査するので、この組み立ては信頼しない。 -/

/-- スロットの番号と値の項を telescope の深さ `d` だけ持ち上げる。 -/
def Slot.lift (d : Nat) (slot : Slot) : Slot :=
  {slot with index := slot.index + d, value := slot.value.map (termBind (fun j => some (.var (j+d))))}

/-- 深さ `d` の位置の述語が、n 個のスロットのどれかを読むか。 -/
def readsSlots (n d : Nat) (p : Pred) : Bool :=
  !decide (p.VarsIn (fun i => i < d+1 ∨ d+n+1 ≤ i))

/-- 正の枠の層の閉じ方。`closeLayers` の一段と同じ。 -/
def closePositiveLayer (slots : List Slot) (a b : Ty) (inner : LeCertificate) (p : Pred) :
    Ty × LeCertificate :=
  if retainableLayer slots p then
    let (sequential,moved) := transferLayer b p slots
    let q := replaceLayer slots p
    let agreement := LeCertificate.convert (.refined b sequential) (.refined b q)
    (.refined b q, .trans (.refine inner p p (identityProof p)) (.trans moved agreement))
  else (b, .trans (.forget a p) inner)

mutual
  /-- 型の節の数。値の番号を数えないので、番号の移動で変わらない。閉じ方の燃料に使う。 -/
  def nodesTy : Ty → Nat
    | .data _ ts | .tapp _ ts | .external _ ts => 1 + nodesTys ts
    | .list a | .reference a | .lazy a | .set a | .dict _ a | .refined a _ => 1 + nodesTy a
    | .fn _ ps a e => 1 + nodesTys ps + nodesTy a + nodesEff e
    | .cont a b e => 1 + nodesTy a + nodesTy b + nodesEff e
    | .map a b => 1 + nodesTy a + nodesTy b
    | .dependentFn t => 1 + nodesTel t
    | _ => 1
  def nodesTys : List Ty → Nat
    | [] => 1
    | a :: as => 1 + nodesTy a + nodesTys as
  def nodesTel : Tel → Nat
    | .done a e => 1 + nodesTy a + nodesEff e
    | .param _ a t => 1 + nodesTy a + nodesTel t
  def nodesEff : Eff → Nat
    | .mk _ fs => 1 + nodesTys fs
end

mutual
  /-- 枠の極性 `pos`（真が正）で、深さ `d` の型を閉じる。燃料が尽きたら `none`。 -/
  def closeAt (P : Refinement.Program) (slots : List Slot) (n : Nat) :
      Nat → Nat → Bool → Ty → Option (Ty × LeCertificate)
    | 0, _, _, _ => none
    | fuel+1, d, pos, a =>
      if valueSlotsFree n d a then some (a, .refl a) else
      match a with
      | .refined b p => do
          let (c, inner) ← closeAt P slots n fuel d pos b
          if readsSlots n d p then
            if pos then some (closePositiveLayer (slots.map (Slot.lift d)) b c inner p) else none
          else some (.refined c p, .refine inner p p (identityProof p))
      | .list b => do
          let (c, inner) ← closeAt P slots n fuel d pos b
          some (.list c, .list inner)
      | .lazy b => do
          let (c, inner) ← closeAt P slots n fuel d pos b
          some (.lazy c, .lazy inner)
      | .map k b =>
          if valueSlotsFree n d k then do
            let (c, inner) ← closeAt P slots n fuel d pos b
            some (.map k c, .mapValue k inner)
          else none
      | .data x bs => do
          let (cs, inner) ← closeArgs P slots n fuel d pos (P.varianceFor x bs.length) bs
          some (.data x cs, .data x inner)
      | .fn ns ps r e => do
          let t := Ty.toTel ns ps r e
          let (u, inner) ← closeTel P slots n fuel d pos t
          if pos then
            some (.dependentFn u, .trans (.convert a (.dependentFn t)) (.dependentFn (.tail (.refl t) inner)))
          else
            some (.dependentFn u, .trans (.dependentFn (.tail (.refl u) inner)) (.convert (.dependentFn t) a))
      | .dependentFn t => do
          let (u, inner) ← closeTel P slots n fuel d pos t
          if pos then some (.dependentFn u, .dependentFn (.tail (.refl t) inner))
          else some (.dependentFn u, .dependentFn (.tail (.refl u) inner))
      | _ => none
  /-- 型の telescope を閉じる。引数へ降りるときは枠を反転し、深さを一つ増やす。
  効果（失敗の型）は両方の位置なので、スロットを読めば `none`。 -/
  def closeTel (P : Refinement.Program) (slots : List Slot) (n : Nat) :
      Nat → Nat → Bool → Tel → Option (Tel × TelCertificate)
    | 0, _, _, _ => none
    | fuel+1, d, pos, .done r e =>
        if effectSlotsFree n d e then do
          let (c, inner) ← closeAt P slots n fuel d pos r
          some (.done c e, .done inner e e)
        else none
    | fuel+1, d, pos, .param name b rest => do
        let (c, argument) ← closeAt P slots n fuel d (!pos) b
        let (u, tail) ← closeTel P slots n fuel (d+1) pos rest
        some (.param name c u, .param name argument tail)
  /-- data の型引数を宣言の変性で閉じる。不変の位置はスロットを読めば `none`。 -/
  def closeArgs (P : Refinement.Program) (slots : List Slot) (n : Nat) :
      Nat → Nat → Bool → List Variance → List Ty → Option (List Ty × TypeArgsCertificate)
    | 0, _, _, _, _ => none
    | _+1, _, _, [], [] => some ([], .nil)
    | fuel+1, d, pos, .covariant :: ks, b :: bs => do
        let (c, head) ← closeAt P slots n fuel d pos b
        let (cs, tail) ← closeArgs P slots n fuel d pos ks bs
        some (c :: cs, .covariant head tail)
    | fuel+1, d, pos, .contravariant :: ks, b :: bs => do
        let (c, head) ← closeAt P slots n fuel d (!pos) b
        let (cs, tail) ← closeArgs P slots n fuel d pos ks bs
        some (c :: cs, .contravariant head tail)
    | fuel+1, d, pos, .invariant :: ks, b :: bs =>
        if valueSlotsFree n d b then do
          let (cs, tail) ← closeArgs P slots n fuel d pos ks bs
          some (b :: cs, .invariant b b tail)
        else none
    | _+1, _, _, _, _ => none
end

/-- 呼出しの結果型を、全ての位置の極性で閉じる。頂上の層だけがスロットを読む型では
`closeLayers` と同じ結果になる（`CheckOuterValuesSound.closeAt_eligible`）。 -/
def closeOuter (P : Refinement.Program) (slots : List Slot) (n : Nat) (a : Ty) :
    Option (Ty × LeCertificate) :=
  closeAt P slots n (4 * (nodesTy a + 1)) 0 true a

/-- 型とその同じ外側への証明書を、一つの計算から返す。全体が負か両方の位置で
スロットを読む層があれば `none`。 -/
def outerValues? (D : Declarations) (n : Nat) (types : List Ty)
    (terms : List (Option Term)) (a : Ty) : Option (Ty × LeCertificate) :=
  if eligible n types terms a then
    let (b,c) := closeLayers (slots D n types terms) a
    let result := b.renameValues (unshiftValue n 0)
    some (result, .trans c (.convert b (result.shiftV n 0)))
  else if decide (n = types.length ∧ n = terms.length) then
    match closeOuter D.core (slots D n types terms) n a with
    | some (b,c) =>
        let result := b.renameValues (unshiftValue n 0)
        -- 組み立ては信頼しないので、両端を変換の証明書で元の型と閉じた型に留める。
        some (result, .trans (.convert a c.source) (.trans c (.convert c.target (result.shiftV n 0))))
    | none => none
  else none

/-- 値の項を持たない n 個のスロット（ブロックの出口と、値を残さない呼出しの閉じ方）。 -/
def emptySlots (n : Nat) : List Slot :=
  (List.range n).map fun i => {index := i+1, sort := none, constructors := [], value := none}

/-- 束縛した n 個の値を読む層を、極性付きで除いた外側の型。負か両方の位置で読む層が
あれば `none`。 -/
def outerType? (P : Refinement.Program) (n : Nat) (a : Ty) : Option Ty :=
  (closeOuter P (emptySlots n) n a).map fun (b,_) => b.renameValues (unshiftValue n 0)

/-- 束縛した値を除いた外側の文脈の型（ブロックの出口と旧来の呼出しの候補）。
極性付きで閉じられない型は、従来どおり頂上の層だけを除いて番号を戻し、
再検査の部分型の証明に判定を任せる。 -/
def outerTypeAt (P : Refinement.Program) (n : Nat) (a : Ty) : Ty :=
  (outerType? P n a).getD (outerType n a)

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
