import Benitoite.Release.Refinement.StandardFactBranchExamples

/-! # if と guard の本体の実行と、組み込みの応答の例

選択した本体へ進む if、guard の真と偽の捕捉値の歩み、算術と丸めの応答の条件、数値の部分表の等価の応答、
Option の構成子の変換の例を置く。
-/

namespace Benitoite.Release.Refinement.StandardFactExamples
noncomputable section

/-- 同じ捕捉で型付けた if は、選択した同じ本体へ実際に一歩進む。 -/
example (P : Program) (B : Builtins) (Ψ : StoreTy) (σ : PathEnv) (μ : Store) (b : Bool) :
    ClosureTy P B Ψ [] none (.mk (booleanCapture b) falseIf)
      ((booleanCapture b).closeTy falseType) ((booleanCapture b).closeEff Eff.empty) ∧
    Step P B σ (.run (.mk (booleanCapture b) falseIf) [] μ) none
      (.run (.mk (booleanCapture b) (if b then .ret (.const (.boolean false)) else falseBody)) [] μ) := by
  refine ⟨false_if_closed (boolean_capture P B Ψ b),?_⟩
  cases b
  · exact .E_IfF rfl
  · exact .E_IfT rfl

/-- guard が true を返した同じ捕捉へ契約を足し、Not を読む本体を閉じる。 -/
private theorem guard_true_body_closed (P : Program) (B : Builtins) (Ψ : StoreTy) :
    ClosureTy P B Ψ [] none (.mk (booleanCapture false) falseBody)
      ((booleanCapture false).closeTy falseType) ((booleanCapture false).closeEff Eff.empty) := by
  exact ClosureTy.capture ((boolean_capture P B Ψ false).addEvaluated
    ((guard_annotation P).open_boolean true) (by decide))
    (guard_body_typing P B Ψ) ((false_annotation P _).done_empty) rfl (by intro r h; cases h)

/-- 偽の捕捉値に対する guard の二歩と、同じ body の型付けを同時に保持する。 -/
example (P : Program) (B : Builtins) (Ψ : StoreTy) (σ : PathEnv) (μ : Store) :
    ∃ mid, Step P B σ
      (.run (.mk (booleanCapture false) guardCode)
        [.guardF (.const (.boolean true)) (booleanCapture false) guardArms 1 (.mk (booleanCapture false) falseBody)] μ)
      none mid ∧
      Step P B σ mid none (.run (.mk (booleanCapture false) falseBody) [] μ) ∧
      ClosureTy P B Ψ [] none (.mk (booleanCapture false) falseBody)
        ((booleanCapture false).closeTy falseType) ((booleanCapture false).closeEff Eff.empty) :=
  ⟨_,.E_IfF rfl,.E_GuardT rfl,guard_true_body_closed P B Ψ⟩

/-- 真の捕捉値では guard は false を返し、後続腕へ進む。 -/
example (P : Program) (B : Builtins) (σ : PathEnv) (μ : Store) :
    ∃ mid, Step P B σ
      (.run (.mk (booleanCapture true) guardCode)
        [.guardF (.const (.boolean true)) (booleanCapture true) guardArms 1 (.mk (booleanCapture true) falseBody)] μ)
      none mid ∧
      Step P B σ mid none (.matchRun (.const (.boolean true)) (booleanCapture true) guardArms 1 [] μ) :=
  ⟨_,.E_IfT rfl,.E_GuardF rfl⟩

private theorem constant_reply {P B Ψ c} (ws : List Val) (ok : ConstOK B c) :
    Outcome.Typed P B Ψ (.val (.const c)) c.type ∧ AdequateResult ws (.val (.const c)) ∧
      ∀ n, (Outcome.val (.const c)) ≠ .exit n :=
  ⟨⟨.V_Const ok,trivial⟩,(by intro σ hσ inputs; trivial),(by intro n h; cases h)⟩

/-- 同じ実算術の応答に、型・Ground・AdequateResult・exit の排除をそろえる。 -/
theorem arithmetic_reply_contract (P : Program) (B : Builtins) (Ψ : StoreTy)
    (k : Benitoite.Interval.IntKind) (op : Benitoite.Interval.WidthBinary)
    (a b v : Benitoite.Interval.IntegerValue k)
    (supported : op = .add ∨ op = .sub ∨ op = .mul)
    (normal : op.apply k a b = .normal (.ofInteger k v)) :
    ∃ out, StandardScalar.integerBinaryDelta k op a b = out ∧
      Outcome.Typed P B Ψ out (embedConst (Benitoite.Interval.IntegerValue.toConst k v)).type ∧
      AdequateResult [.const (embedConst (Benitoite.Interval.IntegerValue.toConst k a)),
        .const (embedConst (Benitoite.Interval.IntegerValue.toConst k b))] out ∧
      ∀ n, out ≠ .exit n := by
  have ht := StandardScalar.integer_result_typed P B Ψ Qempty [] [] [] k v
  exact ⟨_,(StandardScalar.integerBinary_reply k op a b v supported normal).1,
    constant_reply _ (ht.inv_const rfl).1⟩

/-- 実際の丸め応答にも同じ三条件を供給する。 -/
theorem decimal_reply_contract (P : Program) (B : Builtins) (Ψ : StoreTy)
    (c d : Int) (s t : Nat) (places : Benitoite.Release.Integer64Value)
    (mode : StandardScalar.DecimalRounding)
    (normal : StandardScalar.decimalRound c s places.toInt mode = .normal d t) :
    ∃ out, StandardScalar.decimalRoundReply c s places.toInt mode = out ∧
      Outcome.Typed P B Ψ out (.base .decimal) ∧
      AdequateResult [.const (.decimal c s),.const (.integer places)] out ∧
      ∀ n, out ≠ .exit n := by
  have represented := StandardScalar.decimalRound_represented c s places.toInt mode d t normal
  exact ⟨_,by rw [StandardScalar.decimalRoundReply,normal],constant_reply (c := .decimal d t) _ represented⟩

example (P : Program) (B : Builtins) (Ψ : StoreTy) :
    ∃ out, StandardScalar.integerBinaryDelta .integer8 .add ⟨2,by decide⟩ ⟨3,by decide⟩ = out ∧
      Outcome.Typed P B Ψ out (.base .integer8) ∧
      AdequateResult [.const (.integer8 2),.const (.integer8 3)] out ∧ ∀ n, out ≠ .exit n :=
  arithmetic_reply_contract P B Ψ .integer8 .add ⟨2,by decide⟩ ⟨3,by decide⟩ ⟨5,by decide⟩ (Or.inl rfl) rfl
example (P : Program) (B : Builtins) (Ψ : StoreTy) :
    ∃ out, StandardScalar.decimalRoundReply 25 1 0 .halfToEven = out ∧
      Outcome.Typed P B Ψ out (.base .decimal) ∧
      AdequateResult [.const (.decimal 25 1),.const (.integer ⟨0,by decide⟩)] out ∧ ∀ n, out ≠ .exit n :=
  decimal_reply_contract P B Ψ 25 2 1 0 ⟨0,by decide⟩ .halfToEven rfl

end
open StandardScalar

/-- 数値の部分表を合成し、同じ呼出しに応答した行をすべて残す。 -/
private def scalarReplies (name : PrimName) (ts : List Ty) (es : List Eff)
    (rs : List RangeExpr) (ws : List Val) : List Outcome :=
  ([integerDelta,byteDelta,characterDelta,float32Delta,float64Delta,decimalDelta] :
      List (PrimName → List Ty → List Eff → List RangeExpr → List Val → Option Outcome)).filterMap
    (fun delta => delta name ts es rs ws)

/-- 空・重複・異なる基本型、余分な行・範囲の引数を全ての表で拒否する。 -/
private def equalityCalls (name : PrimName) (t : Ty) (wrong : Ty) (ws : List Val) : List (List Outcome) :=
  [scalarReplies name [t] [] [] ws,
   scalarReplies name [.refined t (.le (.integer 0) (.integer 0))] [] [] ws,
   scalarReplies name [] [] [] ws,
   scalarReplies name [t,t] [] [] ws,
   scalarReplies name [wrong] [] [] ws,
   scalarReplies name [t] [Eff.empty] [] ws,
   scalarReplies name [t] [] [.top] ws]

example : equalityCalls "%eq" (.base .integer8) (.base .float) [.const (.integer8 7),.const (.integer8 7)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .integer8) (.base .float) [.const (.integer8 7),.const (.integer8 7)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .integer16) (.base .float) [.const (.integer16 7),.const (.integer16 7)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .integer16) (.base .float) [.const (.integer16 7),.const (.integer16 7)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .integer32) (.base .float) [.const (.integer32 7),.const (.integer32 7)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .integer32) (.base .float) [.const (.integer32 7),.const (.integer32 7)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .integer) (.base .float) [.const (.integer ⟨7,by decide⟩),.const (.integer ⟨7,by decide⟩)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .integer) (.base .float) [.const (.integer ⟨7,by decide⟩),.const (.integer ⟨7,by decide⟩)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .unsignedInteger16) (.base .float) [.const (.unsignedInteger16 7),.const (.unsignedInteger16 7)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .unsignedInteger16) (.base .float) [.const (.unsignedInteger16 7),.const (.unsignedInteger16 7)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .unsignedInteger32) (.base .float) [.const (.unsignedInteger32 7),.const (.unsignedInteger32 7)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .unsignedInteger32) (.base .float) [.const (.unsignedInteger32 7),.const (.unsignedInteger32 7)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .unsignedInteger64) (.base .float) [.const (.unsignedInteger64 7),.const (.unsignedInteger64 7)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .unsignedInteger64) (.base .float) [.const (.unsignedInteger64 7),.const (.unsignedInteger64 7)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .byte) (.base .float) [.const (.byte 7),.const (.byte 7)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .byte) (.base .float) [.const (.byte 7),.const (.byte 7)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .character) (.base .float) [.const (.character 'a'),.const (.character 'a')] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .character) (.base .float) [.const (.character 'a'),.const (.character 'a')] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .float32) (.base .float) [.const (.float32 0x3f800000),.const (.float32 0x3f800000)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .float32) (.base .float) [.const (.float32 0x3f800000),.const (.float32 0x3f800000)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .float) (.base .character) [.const (.float64 0x3ff0000000000000),.const (.float64 0x3ff0000000000000)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .float) (.base .character) [.const (.float64 0x3ff0000000000000),.const (.float64 0x3ff0000000000000)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl
example : equalityCalls "%eq" (.base .decimal) (.base .float) [.const (.decimal 1 0),.const (.decimal 1 0)] =
    [[.val (.const (.boolean true))],[.val (.const (.boolean true))],[],[],[],[],[]] := by rfl
example : equalityCalls "%ne" (.base .decimal) (.base .float) [.const (.decimal 1 0),.const (.decimal 1 0)] =
    [[.val (.const (.boolean false))],[.val (.const (.boolean false))],[],[],[],[],[]] := by rfl

/-- Option の実宣言と同じ二構成子だけを持つ適用例のプログラム。 -/
private def optionProgram : Program where
  defs := fun _ => none
  cons := fun c => if c = "Option.Some" then some ⟨"Option",1,[.tvar 0]⟩
    else if c = "Option.None" then some ⟨"Option",1,[]⟩ else none
  ops := fun _ => none
  effects := fun _ => none
  classes := fun _ => none
  impls := fun _ => none

private theorem optionArity : optionProgram.DataArity "Option" 1 := by
  refine ⟨⟨"Option.Some",⟨"Option",1,[.tvar 0]⟩,rfl,rfl⟩,?_⟩
  intro c cd hc _
  dsimp only [optionProgram] at hc
  split at hc
  · cases hc; rfl
  · split at hc
    · cases hc; rfl
    · cases hc

example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .integer8 ⟨0,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .integer8 ⟨128,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .integer16 ⟨0,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .integer16 ⟨32768,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .integer32 ⟨0,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .integer32 ⟨2147483648,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .unsignedInteger16 ⟨0,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .unsignedInteger16 ⟨-1,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .unsignedInteger32 ⟨0,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .unsignedInteger32 ⟨-1,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .unsignedInteger64 ⟨0,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  integerDelta_fromInteger_typed optionProgram B Ψ .unsignedInteger64 ⟨-1,by decide⟩ (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  byte_fromInteger_typed optionProgram B Ψ ⟨0,by decide⟩ rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  byte_fromInteger_typed optionProgram B Ψ ⟨256,by decide⟩ rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  character_fromInteger_typed optionProgram B Ψ ⟨0,by decide⟩ rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  character_fromInteger_typed optionProgram B Ψ ⟨55296,by decide⟩ rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  decimalFromFloat_typed optionProgram B Ψ 0 (some (15,1)) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  decimalFromFloat_typed optionProgram B Ψ 0 (none) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  decimalFromFloat_typed optionProgram B Ψ 0 (some (79228162514264337593543950336,0)) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  decimalTruncate_typed optionProgram B Ψ 15 1 (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  decimalTruncate_typed optionProgram B Ψ 9223372036854775808 0 (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  decimalToUnsigned64_typed optionProgram B Ψ 10 1 (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :=
  decimalToUnsigned64_typed optionProgram B Ψ 15 1 (by decide) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :
    ∃ v, integerDelta "UnsignedInteger64.toInteger" [] [] [] [.const (.unsignedInteger64 7)] = some (.val v) ∧
      HasTypeVQ optionProgram B Ψ Qempty [] [] [] v (.data "Option" [.base .integer]) := by
  refine ⟨integerOption .integer64 (integerConvert .integer64 7),?_,
    integerOption_typed optionProgram B Ψ .integer64 _ rfl rfl optionArity⟩
  exact integerDelta_toInteger .unsignedInteger64 ⟨7,by decide⟩ (by decide)
example (B : Builtins) (Ψ : StoreTy) :
    ∃ v, integerDelta "UnsignedInteger64.toInteger" [] [] [] [.const (.unsignedInteger64 18446744073709551615)] = some (.val v) ∧
      HasTypeVQ optionProgram B Ψ Qempty [] [] [] v (.data "Option" [.base .integer]) := by
  refine ⟨integerOption .integer64 (integerConvert .integer64 18446744073709551615),?_,
    integerOption_typed optionProgram B Ψ .integer64 _ rfl rfl optionArity⟩
  exact integerDelta_toInteger .unsignedInteger64 ⟨18446744073709551615,by decide⟩ (by decide)

example (B : Builtins) (Ψ : StoreTy) :
    HasTypeVQ optionProgram B Ψ Qempty [] [] []
      (.con "Option.Some" [.base .integer8] [.const (.integer8 7)]) (.data "Option" [.base .integer8]) :=
  integerOption_typed optionProgram B Ψ .integer8 (some ⟨7,by decide⟩) rfl rfl optionArity
example (B : Builtins) (Ψ : StoreTy) :
    HasTypeVQ optionProgram B Ψ Qempty [] [] []
      (.con "Option.None" [.base .integer8] []) (.data "Option" [.base .integer8]) :=
  integerOption_typed optionProgram B Ψ .integer8 none rfl rfl optionArity

end Benitoite.Release.Refinement.StandardFactExamples
