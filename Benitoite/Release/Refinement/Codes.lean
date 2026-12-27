import Benitoite.Release.Refinement.TermSyntax

namespace Benitoite.Release.Refinement
open Benitoite.Release.Order
private theorem natPair_eq_iff {a b c d : Nat} : natPair a b = natPair c d ↔ a = c ∧ b = d :=
  ⟨natPair_injective, fun ⟨h, h'⟩ => by cases h; cases h'; rfl⟩

/-- 有限構文の欄を区別する自然数の符号。言語の鍵の等値とは別である。 -/
class NatCode (α : Type) where
  encode : α → Nat
  injective : Function.Injective encode

def code {α : Type} [NatCode α] : α → Nat := NatCode.encode
theorem code_injective {α : Type} [NatCode α] {a b : α} (h : code a = code b) : a = b :=
  NatCode.injective h
@[simp] theorem code_eq_iff {α : Type} [NatCode α] {a b : α} : code a = code b ↔ a = b :=
  ⟨code_injective, congrArg code⟩

instance : NatCode Nat := ⟨id, fun _ _ h => h⟩
@[simp] theorem code_nat (n : Nat) : code n = n := rfl
instance : NatCode String := ⟨stringCode, fun _ _ h => stringCode_injective h⟩
instance : NatCode Char := ⟨Char.toNat, fun _ _ h => Char.toNat_inj.mp h⟩
instance : NatCode UInt32 := ⟨UInt32.toNat, fun _ _ h => UInt32.toNat_inj.mp h⟩
instance : NatCode UInt64 := ⟨UInt64.toNat, fun _ _ h => UInt64.toNat_inj.mp h⟩
instance : NatCode (Fin n) := ⟨Fin.val, fun _ _ h => Fin.ext h⟩

private def listCode {α} [NatCode α] : List α → Nat
  | [] => 0
  | a :: as => natPair (code a) (listCode as) + 1
private theorem listCode_inj {α} [NatCode α] {as bs : List α}
    (h : listCode as = listCode bs) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [listCode]
  | cons a as ih =>
    cases bs with
    | nil => simp [listCode] at h
    | cons b bs =>
      have hp := natPair_injective (Nat.add_right_cancel h)
      have ha := code_injective hp.1
      have hb := ih hp.2
      cases ha; cases hb; rfl
instance {α} [NatCode α] : NatCode (List α) := ⟨listCode, fun _ _ h => listCode_inj h⟩

private def optionCode {α} [NatCode α] : Option α → Nat
  | none => 0
  | some a => code a + 1
instance {α} [NatCode α] : NatCode (Option α) where
  encode := optionCode
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [optionCode, code_eq_iff]

private def intCode : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1
instance : NatCode Int where
  encode := intCode
  injective := by
    intro a b h
    cases a <;> cases b <;> simp only [intCode] at h <;> first | omega | congr 1 <;> omega

instance : NatCode Scope.Domain.PathPattern := ⟨pathCode, fun _ _ h => pathCode_injective h⟩
instance : NatCode Scope.Domain.Range := ⟨rangeCode, fun _ _ h => rangeCode_injective h⟩
instance : NatCode Scope.Domain.IPAddr := ⟨ipAddrCode, fun _ _ h => ipAddrCode_injective h⟩

private def encode0 : Bool → Nat
  | .false  => natPair 0 (0)
  | .true  => natPair 1 (0)
instance : NatCode Bool where
  encode := encode0
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode0, natPair_eq_iff]

private def encode1 : Scope.Domain.Kind → Nat
  | .path  => natPair 0 (0)
  | .host  => natPair 1 (0)
  | .endpoint  => natPair 2 (0)
instance : NatCode Scope.Domain.Kind where
  encode := encode1
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode1, natPair_eq_iff]

private def encode2 : Scope.Domain.HostTarget → Nat
  | .name x0 => natPair 0 (natPair (code x0) (0))
  | .ip x0 => natPair 1 (natPair (code x0) (0))
instance : NatCode Scope.Domain.HostTarget where
  encode := encode2
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode2, natPair_eq_iff]

private def encode3 : Scope.Domain.Endpoint → Nat
  | .mk x0 x1 => natPair 0 (natPair (code x0) (natPair (code x1) (0)))
instance : NatCode Scope.Domain.Endpoint where
  encode := encode3
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode3, natPair_eq_iff]

private def encode4 : Scope.Domain.Target → Nat
  | .path x0 => natPair 0 (natPair (code x0) (0))
  | .host x0 => natPair 1 (natPair (code x0) (0))
  | .endpoint x0 => natPair 2 (natPair (code x0) (0))
instance : NatCode Scope.Domain.Target where
  encode := encode4
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode4, natPair_eq_iff]

private def encode5 : PathBase → Nat
  | .root  => natPair 0 (0)
  | .cwd  => natPair 1 (0)
  | .home  => natPair 2 (0)
  | .work  => natPair 3 (0)
  | .tmp  => natPair 4 (0)
instance : NatCode PathBase where
  encode := encode5
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode5, natPair_eq_iff]

private def encode6 : PathEnv → Nat
  | .mk x0 x1 x2 x3 x4 x5 => natPair 0 (natPair (code x0) (natPair (code x1) (natPair (code x2) (natPair (code x3) (natPair (code x4) (natPair (code x5) (0)))))))
instance : NatCode PathEnv where
  encode := encode6
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode6, natPair_eq_iff]

private def encode7 : RangeExpr → Nat
  | .absolute x0 => natPair 0 (natPair (code x0) (0))
  | .based x0 x1 => natPair 1 (natPair (code x0) (natPair (code x1) (0)))
  | .secrets  => natPair 2 (0)
instance : NatCode RangeExpr where
  encode := encode7
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode7, natPair_eq_iff]

private def encode8 : RangeIx → Nat
  | .fixed x0 => natPair 0 (natPair (code x0) (0))
  | .rvar x0 => natPair 1 (natPair (code x0) (0))
instance : NatCode RangeIx where
  encode := encode8
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode8, natPair_eq_iff]

private def encode9 : «Sort» → Nat
  | .integer  => natPair 0 (0)
  | .character  => natPair 1 (0)
  | .float64  => natPair 2 (0)
  | .float32  => natPair 3 (0)
  | .decimal  => natPair 4 (0)
  | .boolean  => natPair 5 (0)
  | .unit  => natPair 6 (0)
  | .string  => natPair 7 (0)
  | .list  => natPair 8 (0)
  | .bytes  => natPair 9 (0)
  | .map  => natPair 10 (0)
  | .set  => natPair 11 (0)
  | .data  => natPair 12 (0)
  | .target x0 => natPair 13 (natPair (code x0) (0))
instance : NatCode «Sort» where
  encode := encode9
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode9, natPair_eq_iff]

private def encode10 : FieldRef → Nat
  | .mk x0 x1 x2 x3 => natPair 0 (natPair (code x0) (natPair (code x1) (natPair (code x2) (natPair (code x3) (0)))))
instance : NatCode FieldRef where
  encode := encode10
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode10, natPair_eq_iff]

private def encode11 : Measure → Nat
  | .stringBytes  => natPair 0 (0)
  | .stringCharacters  => natPair 1 (0)
  | .listLength  => natPair 2 (0)
  | .bytesLength  => natPair 3 (0)
  | .mapSize  => natPair 4 (0)
  | .setSize  => natPair 5 (0)
  | .characterCode  => natPair 6 (0)
instance : NatCode Measure where
  encode := encode11
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode11, natPair_eq_iff]

private def encode12 : Comparison → Nat
  | .eq  => natPair 0 (0)
  | .ne  => natPair 1 (0)
  | .lt  => natPair 2 (0)
  | .le  => natPair 3 (0)
  | .gt  => natPair 4 (0)
  | .ge  => natPair 5 (0)
instance : NatCode Comparison where
  encode := encode12
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode12, natPair_eq_iff]

private def encode13 : FloatWidth → Nat
  | .binary32  => natPair 0 (0)
  | .binary64  => natPair 1 (0)
instance : NatCode FloatWidth where
  encode := encode13
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode13, natPair_eq_iff]

private def encode14 : FloatClass → Nat
  | .finite  => natPair 0 (0)
  | .nan  => natPair 1 (0)
  | .positiveInfinity  => natPair 2 (0)
  | .negativeInfinity  => natPair 3 (0)
  | .positiveZero  => natPair 4 (0)
  | .negativeZero  => natPair 5 (0)
instance : NatCode FloatClass where
  encode := encode14
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode14, natPair_eq_iff]

instance : NatCode ExternalId := ⟨fun x => match x with | .mk n => n, by intro a b h; cases a; cases b; cases h; rfl⟩

private def atomCode : Atom → Nat
  | .name l ix => natPair 0 (natPair (code l) (code ix))
  | .rho i => natPair 1 i
instance : NatCode Atom where
  encode := atomCode
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [atomCode, natPair_eq_iff]


private def sortSlotCode : SortSlot → Nat
  | .fixed s => natPair 0 (code s)
  | .tvar i => natPair 1 i
  | .unobserved => natPair 2 0
instance : NatCode SortSlot where
  encode := sortSlotCode
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [sortSlotCode, natPair_eq_iff]

mutual
  private def erasedCode : ErasedTy → Nat
    | .sort s => natPair 0 (code s)
    | .data d as => natPair 1 (natPair (code d) (erasedListCode as))
    | .list a => natPair 2 (erasedCode a)
    | .map k v => natPair 3 (natPair (erasedCode k) (erasedCode v))
    | .set a => natPair 4 (erasedCode a)
    | .tvar i => natPair 5 i
    | .other => natPair 6 0
  private def erasedListCode : ErasedTyList → Nat
    | .nil => 0
    | .cons a as => natPair (erasedCode a) (erasedListCode as) + 1
end

mutual
  private theorem erasedCode_inj : (a b : ErasedTy) → erasedCode a = erasedCode b → a = b
    | .sort s, .sort t, h => by simp_all [erasedCode, natPair_eq_iff]
    | .data d as, .data e bs, h => by
      simp only [erasedCode, natPair_eq_iff, true_and] at h
      rw [code_injective h.1, erasedListCode_inj as bs h.2]
    | .list a, .list b, h => by
      simp only [erasedCode, natPair_eq_iff, true_and] at h
      rw [erasedCode_inj a b h]
    | .map k v, .map k' v', h => by
      simp only [erasedCode, natPair_eq_iff, true_and] at h
      rw [erasedCode_inj k k' h.1, erasedCode_inj v v' h.2]
    | .set a, .set b, h => by
      simp only [erasedCode, natPair_eq_iff, true_and] at h
      rw [erasedCode_inj a b h]
    | .tvar i, .tvar j, h => by simp_all [erasedCode, natPair_eq_iff]
    | .other, .other, _ => rfl
    | .sort _, .data _ _, h | .sort _, .list _, h | .sort _, .map _ _, h | .sort _, .set _, h
    | .sort _, .tvar _, h | .sort _, .other, h
    | .data _ _, .sort _, h | .data _ _, .list _, h | .data _ _, .map _ _, h | .data _ _, .set _, h
    | .data _ _, .tvar _, h | .data _ _, .other, h
    | .list _, .sort _, h | .list _, .data _ _, h | .list _, .map _ _, h | .list _, .set _, h
    | .list _, .tvar _, h | .list _, .other, h
    | .map _ _, .sort _, h | .map _ _, .data _ _, h | .map _ _, .list _, h | .map _ _, .set _, h
    | .map _ _, .tvar _, h | .map _ _, .other, h
    | .set _, .sort _, h | .set _, .data _ _, h | .set _, .list _, h | .set _, .map _ _, h
    | .set _, .tvar _, h | .set _, .other, h
    | .tvar _, .sort _, h | .tvar _, .data _ _, h | .tvar _, .list _, h | .tvar _, .map _ _, h
    | .tvar _, .set _, h | .tvar _, .other, h
    | .other, .sort _, h | .other, .data _ _, h | .other, .list _, h | .other, .map _ _, h
    | .other, .set _, h | .other, .tvar _, h => by
      simp [erasedCode, natPair_eq_iff] at h
  private theorem erasedListCode_inj : (as bs : ErasedTyList) → erasedListCode as = erasedListCode bs → as = bs
    | .nil, .nil, _ => rfl
    | .nil, .cons _ _, h | .cons _ _, .nil, h => by simp [erasedListCode] at h
    | .cons a as, .cons b bs, h => by
      have hp := natPair_injective (Nat.add_right_cancel h)
      rw [erasedCode_inj a b hp.1, erasedListCode_inj as bs hp.2]
end

instance : NatCode ErasedTyList := ⟨erasedListCode, fun a b h => erasedListCode_inj a b h⟩

/-- 署名の符号。型引数の sort の列（`typeArgs`）も含め、`typeArgs` の列だけが違う署名を区別する。引数・結果・結果の data の
三つの欄の符号 `old` を先に作り、その外側で型引数の列と組にする。型引数の列が空なら符号は `natPair old 0` で、
`old` について狭義に増えるので、型引数の無い署名どうしの大小は三つの欄の符号の大小と同じである（符号の大小は、
篩型の比較と効果の Fail の列の並べ替えが読む）。 -/
private def symbolSigCode (sig : SymbolSig) : Nat :=
  let old :=
    natPair (code sig.arguments) (natPair (code sig.result)
      (code (sig.resultData.map fun (d, as) => natPair (code d) (code as))))
  natPair old (code sig.typeArgs)
instance : NatCode SymbolSig where
  encode := symbolSigCode
  injective := by
    intro a b h
    rcases a with ⟨aa, ar, ad, ats⟩
    rcases b with ⟨ba, br, bd, bts⟩
    simp only [symbolSigCode, natPair_eq_iff, code_eq_iff] at h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    subst h1; subst h2; subst h4
    cases ad with
    | none => cases bd with
      | none => rfl
      | some y => simp at h3
    | some x => cases bd with
      | none => simp at h3
      | some y =>
        rcases x with ⟨xd, xs⟩
        rcases y with ⟨yd, ys⟩
        simp only [Option.map_some, Option.some.injEq, natPair_eq_iff, code_eq_iff] at h3
        rw [h3.1, h3.2]

instance : NatCode LogicBuiltin where
  encode
    | .intDiv => natPair 0 0
    | .intMod => natPair 1 0
    | .listAt => natPair 2 0
    | .listSlice => natPair 3 0
    | .regexMatch => natPair 4 0
    | .regexPattern => natPair 5 0
    | .dataSize => natPair 6 0
    | .fieldProj d c k => natPair 7 (natPair (code d) (natPair (code c) k))
  injective := by
    intro a b h
    cases a <;> cases b <;> simp [natPair_eq_iff] at h ⊢
    all_goals first | exact h | omega

private def symbolRefCode : SymbolRef → Nat
  | .defined f => natPair 0 (code f)
  | .param i => natPair 1 i
  | .builtin b => natPair 2 (code b)
instance : NatCode SymbolRef where
  encode := symbolRefCode
  injective := by
    intro a b h
    cases a <;> cases b <;> simp_all [symbolRefCode, natPair_eq_iff]


end Benitoite.Release.Refinement
