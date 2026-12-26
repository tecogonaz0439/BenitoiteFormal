import Benitoite.Release.Refinement.Regex

/-!
# 実行時の一致の Thompson NFA の模型

処理系は `String.matches` の実行時の一致を、Thompson NFA（命令は文字の集まり・分岐・受理の三つ）と、
状態の集まりを一文字ずつ進める実行で行う。この文書はその模型である。

- `Nfa.shape` は、処理系の作る前の畳み込み（係数 1 の繰り返しの入れ子を一つの繰り返しにする）である。
  処理系は節の番号ごとに形を覚えるが、ここでは畳み込んだ後の形を一つの木 `Nfa.Shape` で持つ。
- `Nfa.compileShape` は、処理系と同じ順に命令を配列の末尾へ足す。連結と空列は命令を作らず、
  出口の番号を次の命令へつなぐ。`e*` は分岐を一つ先に置いてから本体を作り、分岐の一つ目の行き先を
  後で書き換える。`e{m,}` は `e` の `m - 1` 回の写しの後に `e+`、`e{m,n}` は `e` の `m` 回の後に
  `e?` の `n - m` 回で、`e?` の抜け道は全体の出口へ直接つなぐ。
- `Nfa.closure` は空遷移の閉包を深さ優先で辿る。処理系は明示のスタックに二つ目、一つ目の順に積み、
  取り出した時に印を見るので、ここでの再帰の深さ優先と同じ順に状態を訪れる。

文字の集まりは、処理系では正規化した区間の列を表に一つずつ置き、命令は表の番号を持つ。ここでは
命令が構文木の区間の列をそのまま持つ。
-/
namespace Benitoite.Release.Refinement

/-! ## 命令と NFA -/

/-- NFA の一つの命令。 -/
inductive Nfa.Inst where
  /-- 文字が区間の列に入れば `next` へ進む。 -/
  | cls (ranges : List (Nat × Nat)) (next : Nat)
  /-- 文字を読まずに `first` と `second` の両方へ進む。 -/
  | split (first second : Nat)
  /-- 受理。 -/
  | accept
  deriving Repr, DecidableEq

/-- 作り終えた NFA。命令の配列と入口の番号を持つ。 -/
structure Nfa where
  insts : Array Nfa.Inst
  start : Nat
  deriving Repr

/-! ## 畳み込み -/

/-- 畳み込んだ後の形。処理系の `Shape` と、その中の節の形を一つの木にしたものである。 -/
inductive Nfa.Shape where
  /-- 空の文字列だけを受理する。 -/
  | eps
  /-- 何も受理しない。 -/
  | dead
  /-- 文字の集まり。 -/
  | cls (ranges : List (Nat × Nat))
  /-- 二つ以上の部品の連結。 -/
  | seq (parts : List Nfa.Shape)
  /-- 二つ以上の部品の選択。 -/
  | alt (parts : List Nfa.Shape)
  /-- 繰り返し。 -/
  | rep (body : Nfa.Shape) (lo : Nat) (hi : Option Nat)
  deriving Repr

/-- 内側の繰り返し `r{innerLo,innerHi}` を外側の `{lo,hi}` で包んだ形を、内側と外側の回数の範囲が
空でなく、有限の上限が正であるとき、同じ言語の一つの繰り返し `r{l,h}` へ畳む。呼び出し側は
`{0}`・`{1}` と空の範囲を先に処理する。畳めないときは `none`。 -/
def Nfa.combine (lo : Nat) (hi : Option Nat) (innerLo : Nat) (innerHi : Option Nat) :
    Option (Nat × Option Nat) :=
  match innerLo, innerHi with
  | 0, none => some (0, none)
  | 1, none => if lo = 0 then some (0, none) else some (lo, none)
  | 0, some 1 =>
      match hi with
      | none => some (0, none)
      | some n => some (0, some n)
  | 0, some h =>
      if hi.isNone then some (0, none)
      else if lo = 0 ∧ hi = some 1 then some (0, some h)
      else none
  | _, _ => none

/-- 処理系の `fold_repeat` の繰り返しの部分。本体の形が繰り返しで畳めるあいだ内側へ進む。 -/
def Nfa.foldLoop : Nfa.Shape → Nat → Option Nat → Nfa.Shape
  | .eps, _, _ => .eps
  | .rep inner innerLo innerHi, lo, hi =>
      match Nfa.combine lo hi innerLo innerHi with
      | some (lo', hi') => Nfa.foldLoop inner lo' hi'
      | none => .rep (.rep inner innerLo innerHi) lo hi
  | .dead, lo, hi => .rep .dead lo hi
  | .cls rs, lo, hi => .rep (.cls rs) lo hi
  | .seq ps, lo, hi => .rep (.seq ps) lo hi
  | .alt ps, lo, hi => .rep (.alt ps) lo hi

/-- 処理系の `fold_repeat`。本体の形 `body` を `{lo,hi}` で繰り返した形。 -/
def Nfa.foldRepeat (body : Nfa.Shape) (lo : Nat) (hi : Option Nat) : Nfa.Shape :=
  match hi with
  | some n =>
      if n < lo then .dead
      else if n = 0 then .eps
      else if lo = 1 ∧ n = 1 then body
      else Nfa.foldLoop body lo (some n)
  | none => Nfa.foldLoop body lo none

mutual
  /-- 処理系の `shape`。部品の無い連結は空列、部品の無い選択は何も受理しない。部品が一つの連結と
  選択は、その部品と同じ形にする。 -/
  def Nfa.shape (r : Regex) : Nfa.Shape :=
    match r with
    | .empty => .dead
    | .epsilon => .eps
    | .charClass rs => .cls rs
    | .concat parts =>
        match parts with
        | [] => .eps
        | [p] => Nfa.shape p
        | p :: q :: rest => .seq (Nfa.shapeList (p :: q :: rest))
    | .alt parts =>
        match parts with
        | [] => .dead
        | [p] => Nfa.shape p
        | p :: q :: rest => .alt (Nfa.shapeList (p :: q :: rest))
    | .repeat body lo hi => Nfa.foldRepeat (Nfa.shape body) lo hi
  termination_by 2 * sizeOf r + 1
  decreasing_by all_goals simp_wf <;> omega

  def Nfa.shapeList (parts : List Regex) : List Nfa.Shape :=
    match parts with
    | [] => []
    | r :: rs => Nfa.shape r :: Nfa.shapeList rs
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

/-! ## 命令の組み立て -/

/-- 選択の入口の列から分岐の鎖を作る。処理系と同じく、最後の二つの入口の分岐から先に足す。 -/
def Nfa.chainSplits : List Nat → Nat → Array Nfa.Inst → Nat × Array Nfa.Inst
  | [], last, prog => (last, prog)
  | e :: es, last, prog =>
      let r := Nfa.chainSplits es last prog
      (r.2.size, r.2.push (.split e r.1))

mutual
  /-- 形 `s` を作り、入口の番号と命令の配列を返す。出口は `next` へつなぐ。 -/
  def Nfa.compileShape (s : Nfa.Shape) (next : Nat) (prog : Array Nfa.Inst) :
      Nat × Array Nfa.Inst :=
    match s with
    | .eps => (next, prog)
    | .dead => (prog.size, prog.push (.cls [] next))
    | .cls rs => (prog.size, prog.push (.cls rs next))
    | .seq parts => Nfa.compileSeq parts next prog
    | .alt parts =>
        let r := Nfa.compileAlts parts next prog
        match r.1.reverse with
        | [] => (r.2.size, r.2.push (.cls [] next))
        | last :: restRev => Nfa.chainSplits restRev.reverse last r.2
    | .rep body lo none =>
        let split := prog.size
        let prog1 := prog.push (.split 0 next)
        let r := Nfa.compileShape body split prog1
        let prog2 := r.2.set! split (.split r.1 next)
        if lo = 0 then (split, prog2)
        else Nfa.compileTimes body (lo - 1) r.1 prog2
    | .rep body lo (some n) =>
        let r := Nfa.compileOpts body (n - lo) next next prog
        Nfa.compileTimes body lo r.1 r.2
  termination_by (sizeOf s, 0)

  /-- 連結。最後の部品から順に作る。 -/
  def Nfa.compileSeq (parts : List Nfa.Shape) (next : Nat) (prog : Array Nfa.Inst) :
      Nat × Array Nfa.Inst :=
    match parts with
    | [] => (next, prog)
    | p :: ps =>
        let r := Nfa.compileSeq ps next prog
        Nfa.compileShape p r.1 r.2
  termination_by (sizeOf parts, 0)

  /-- 選択の各部品を前から順に作り、入口の列を返す。どの部品の出口も `next` である。 -/
  def Nfa.compileAlts (parts : List Nfa.Shape) (next : Nat) (prog : Array Nfa.Inst) :
      List Nat × Array Nfa.Inst :=
    match parts with
    | [] => ([], prog)
    | p :: ps =>
        let r := Nfa.compileShape p next prog
        let rs := Nfa.compileAlts ps next r.2
        (r.1 :: rs.1, rs.2)
  termination_by (sizeOf parts, 0)

  /-- 本体の `k` 回の写しを後ろから足す。最後の写しの出口は `entry` である。 -/
  def Nfa.compileTimes (body : Nfa.Shape) (k : Nat) (entry : Nat) (prog : Array Nfa.Inst) :
      Nat × Array Nfa.Inst :=
    match k with
    | 0 => (entry, prog)
    | k + 1 =>
        let r := Nfa.compileShape body entry prog
        Nfa.compileTimes body k r.1 r.2
  termination_by (sizeOf body, k + 1)

  /-- `e?` の `k` 回の写しを後ろから足す。各写しの抜け道は `exit` へつなぐ。 -/
  def Nfa.compileOpts (body : Nfa.Shape) (k : Nat) (entry exit : Nat) (prog : Array Nfa.Inst) :
      Nat × Array Nfa.Inst :=
    match k with
    | 0 => (entry, prog)
    | k + 1 =>
        let r := Nfa.compileShape body entry prog
        let prog1 := r.2.push (.split r.1 exit)
        Nfa.compileOpts body k r.2.size exit prog1
  termination_by (sizeOf body, k + 1)
end

/-- 構文木から NFA を作る。番号 0 に受理の命令を置き、構文木は正規化しない。 -/
def Nfa.compile (r : Regex) : Nfa :=
  let r' := Nfa.compileShape (Nfa.shape r) 0 #[.accept]
  { insts := r'.2, start := r'.1 }

/-! ## 状態の集まりを一文字ずつ進める実行 -/

/-- 空遷移の閉包を深さ優先で辿る。`visited` はこの文字で訪れた状態、`out` は閉包に入った
文字の集まりと受理の命令の番号で、訪れた順に並ぶ。`fuel` は命令の数より大きく取る。 -/
def Nfa.closure (insts : Array Nfa.Inst) : Nat → Nat → List Nat × List Nat → List Nat × List Nat
  | 0, _, acc => acc
  | fuel + 1, state, (visited, out) =>
      if state < insts.size ∧ state ∉ visited then
        match insts[state]? with
        | some (.split a b) =>
            Nfa.closure insts fuel b (Nfa.closure insts fuel a (state :: visited, out))
        | some (.cls _ _) => (state :: visited, out ++ [state])
        | some .accept => (state :: visited, out ++ [state])
        | none => (state :: visited, out)
      else (visited, out)

/-- 一つの閉包に渡す `fuel`。 -/
def Nfa.fuel (nfa : Nfa) : Nat := nfa.insts.size + 1

/-- 最初の状態の列。 -/
def Nfa.startStates (nfa : Nfa) : List Nat :=
  (Nfa.closure nfa.insts nfa.fuel nfa.start ([], [])).2

/-- `current` の各状態のうち文字 `c` を読める文字の集まりの命令から、行き先の閉包を順に足す。
訪れた状態の印はこの文字の中で共有する。 -/
def Nfa.stepFrom (nfa : Nfa) (c : Char) : List Nat → List Nat × List Nat → List Nat × List Nat
  | [], acc => acc
  | s :: ss, acc =>
      match nfa.insts[s]? with
      | some (.cls rs next) =>
          if Regex.inRanges rs c then
            Nfa.stepFrom nfa c ss (Nfa.closure nfa.insts nfa.fuel next acc)
          else Nfa.stepFrom nfa c ss acc
      | _ => Nfa.stepFrom nfa c ss acc

/-- 文字 `c` を一つ読んだ後の状態の列。 -/
def Nfa.step (nfa : Nfa) (current : List Nat) (c : Char) : List Nat :=
  (Nfa.stepFrom nfa c current ([], [])).2

/-- 状態の列が受理の命令を含むか。 -/
def Nfa.accepts (nfa : Nfa) (states : List Nat) : Bool :=
  states.any (fun s => match nfa.insts[s]? with | some .accept => true | _ => false)

/-- 文字の列を読む。状態の列が空になったら残りを読まない。 -/
def Nfa.run (nfa : Nfa) : List Nat → List Char → List Nat
  | current, [] => current
  | current, c :: cs =>
      if current.isEmpty then current else Nfa.run nfa (Nfa.step nfa current c) cs

/-- 文字の列の全体一致。 -/
def Nfa.matchesList (nfa : Nfa) (s : List Char) : Bool :=
  nfa.accepts (nfa.run nfa.startStates s)

/-- 文字列の全体一致。 -/
def Nfa.matches (nfa : Nfa) (s : String) : Bool :=
  nfa.matchesList s.toList

/-! ## 形の意味 -/

mutual
  /-- 形を構文木に戻す。形の意味はこの構文木の `Regex.Matches` である。 -/
  def Nfa.Shape.toRegex (s : Nfa.Shape) : Regex :=
    match s with
    | .eps => .epsilon
    | .dead => .empty
    | .cls rs => .charClass rs
    | .seq parts => .concat (Nfa.Shape.toRegexList parts)
    | .alt parts => .alt (Nfa.Shape.toRegexList parts)
    | .rep body lo hi => .repeat (Nfa.Shape.toRegex body) lo hi
  termination_by 2 * sizeOf s + 1
  decreasing_by all_goals simp_wf <;> omega

  def Nfa.Shape.toRegexList (parts : List Nfa.Shape) : List Regex :=
    match parts with
    | [] => []
    | p :: ps => Nfa.Shape.toRegex p :: Nfa.Shape.toRegexList ps
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

/-- 繰り返しの回数の範囲が空でなく、上限が 0 でない。畳み込みと組み立ての前提である。 -/
def Nfa.RepOk (lo : Nat) (hi : Option Nat) : Prop :=
  ∀ n, hi = some n → lo ≤ n ∧ 0 < n

mutual
  /-- 形の全ての繰り返しが `Nfa.RepOk` を満たす。 -/
  def Nfa.Shape.Ok (s : Nfa.Shape) : Prop :=
    match s with
    | .eps => True
    | .dead => True
    | .cls _ => True
    | .seq parts => Nfa.Shape.OkList parts
    | .alt parts => Nfa.Shape.OkList parts
    | .rep body lo hi => Nfa.RepOk lo hi ∧ Nfa.Shape.Ok body
  termination_by 2 * sizeOf s + 1
  decreasing_by all_goals simp_wf <;> omega

  def Nfa.Shape.OkList (parts : List Nfa.Shape) : Prop :=
    match parts with
    | [] => True
    | p :: ps => Nfa.Shape.Ok p ∧ Nfa.Shape.OkList ps
  termination_by 2 * sizeOf parts + 1
  decreasing_by all_goals simp_wf <;> omega
end

/-! ## 繰り返しの繰り返しの回数 -/

/-- `k` 個の回数の和が取れる値。各回数は `innerLo` 以上で、`innerHi` が `some h` なら `h` 以下である。 -/
def Nfa.SumCount (k innerLo : Nat) (innerHi : Option Nat) (j : Nat) : Prop :=
  k * innerLo ≤ j ∧
    match innerHi with
    | some h => j ≤ k * h
    | none => k = 0 → j = 0

theorem Nfa.sumCount_zero (innerLo : Nat) (innerHi : Option Nat) (j : Nat) :
    Nfa.SumCount 0 innerLo innerHi j ↔ j = 0 := by
  cases innerHi <;> simp [Nfa.SumCount] <;> omega

theorem Nfa.sumCount_succ (k innerLo : Nat) (innerHi : Option Nat) (j : Nat) :
    Nfa.SumCount (k + 1) innerLo innerHi j ↔
      ∃ j1 j2, Regex.RepeatCount innerLo innerHi j1 ∧ Nfa.SumCount k innerLo innerHi j2 ∧
        j = j1 + j2 := by
  have hm : (k + 1) * innerLo = k * innerLo + innerLo := Nat.succ_mul k innerLo
  cases innerHi with
  | none =>
    simp only [Nfa.SumCount, Regex.RepeatCount, hm]
    constructor
    · rintro ⟨hlo, _⟩
      refine ⟨j - k * innerLo, k * innerLo, ⟨by omega, trivial⟩, ⟨Nat.le_refl _, ?_⟩, by omega⟩
      intro hk; subst hk; simp
    · rintro ⟨j1, j2, ⟨h1, _⟩, ⟨h2, _⟩, rfl⟩
      exact ⟨by omega, by omega⟩
  | some h =>
    have hh : (k + 1) * h = k * h + h := Nat.succ_mul k h
    simp only [Nfa.SumCount, Regex.RepeatCount, hm, hh]
    constructor
    · rintro ⟨hlo, hhi⟩
      have hil : innerLo ≤ h := by
        rcases Nat.lt_or_ge h innerLo with hlt | hge
        · have : k * h ≤ k * innerLo := Nat.mul_le_mul_left k (Nat.le_of_lt hlt)
          omega
        · exact hge
      have hkl : k * innerLo ≤ k * h := Nat.mul_le_mul_left k hil
      refine ⟨max innerLo (j - k * h), j - max innerLo (j - k * h), ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j1, j2, ⟨h1, h1'⟩, ⟨h2, h2'⟩, rfl⟩
      exact ⟨by omega, by omega⟩

/-- 繰り返しの `k` 回の繰り返しは、本体の回数の和の繰り返しである。 -/
theorem Nfa.matchesRepeat_repeat_iff (r : Regex) (innerLo : Nat) (innerHi : Option Nat)
    (k : Nat) (w : List Char) :
    Regex.MatchesRepeat (.repeat r innerLo innerHi) k w ↔
      ∃ j, Nfa.SumCount k innerLo innerHi j ∧ Regex.MatchesRepeat r j w := by
  induction k generalizing w with
  | zero =>
    rw [Regex.MatchesRepeat_zero_iff]
    constructor
    · intro hw; subst hw
      exact ⟨0, (Nfa.sumCount_zero _ _ _).mpr rfl, .zero r⟩
    · rintro ⟨j, hj, hm⟩
      have hj0 := (Nfa.sumCount_zero _ _ _).mp hj
      subst hj0
      exact (Regex.MatchesRepeat_zero_iff r w).mp hm
  | succ k ih =>
    rw [Regex.MatchesRepeat_succ_iff]
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      rcases (Regex.matches_repeat_iff r innerLo innerHi u).mp hu with ⟨j1, hc1, hm1⟩
      rcases (ih v).mp hv with ⟨j2, hc2, hm2⟩
      refine ⟨j1 + j2, (Nfa.sumCount_succ k innerLo innerHi _).mpr ⟨j1, j2, hc1, hc2, rfl⟩, ?_⟩
      exact (Regex.MatchesRepeat_append_iff r j1 j2 _).mpr ⟨u, v, hm1, hm2, rfl⟩
    · rintro ⟨j, hj, hm⟩
      rcases (Nfa.sumCount_succ k innerLo innerHi j).mp hj with ⟨j1, j2, hc1, hc2, rfl⟩
      rcases (Regex.MatchesRepeat_append_iff r j1 j2 w).mp hm with ⟨u, v, hu, hv, rfl⟩
      exact ⟨u, v, (Regex.matches_repeat_iff r innerLo innerHi u).mpr ⟨j1, hc1, hu⟩,
        (ih v).mpr ⟨j2, hc2, hv⟩, rfl⟩

/-- 繰り返しの繰り返しの意味を、本体の回数の集まりで書く。 -/
theorem Nfa.matches_repeat_repeat_iff (r : Regex) (lo : Nat) (hi : Option Nat)
    (innerLo : Nat) (innerHi : Option Nat) (w : List Char) :
    Regex.Matches (.repeat (.repeat r innerLo innerHi) lo hi) w ↔
      ∃ j, (∃ k, Regex.RepeatCount lo hi k ∧ Nfa.SumCount k innerLo innerHi j) ∧
        Regex.MatchesRepeat r j w := by
  rw [Regex.matches_repeat_iff]
  constructor
  · rintro ⟨k, hk, hm⟩
    rcases (Nfa.matchesRepeat_repeat_iff r innerLo innerHi k w).mp hm with ⟨j, hj, hmj⟩
    exact ⟨j, ⟨k, hk, hj⟩, hmj⟩
  · rintro ⟨j, ⟨k, hk, hj⟩, hmj⟩
    exact ⟨k, hk, (Nfa.matchesRepeat_repeat_iff r innerLo innerHi k w).mpr ⟨j, hj, hmj⟩⟩

/-- 畳み込みの回数の計算。外側と内側の回数の集まりが、畳んだ繰り返しの回数の範囲と同じである。 -/
theorem Nfa.combine_count {lo : Nat} {hi : Option Nat} {innerLo : Nat} {innerHi : Option Nat}
    {lo' : Nat} {hi' : Option Nat}
    (h : Nfa.combine lo hi innerLo innerHi = some (lo', hi'))
    (hok : Nfa.RepOk lo hi) (hinner : Nfa.RepOk innerLo innerHi) (j : Nat) :
    (∃ k, Regex.RepeatCount lo hi k ∧ Nfa.SumCount k innerLo innerHi j) ↔
      Regex.RepeatCount lo' hi' j := by
  unfold Nfa.combine at h
  split at h
  · -- (r*){lo,hi} は r*
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [Regex.RepeatCount, Nfa.SumCount, Nat.mul_zero, Nat.zero_le, true_and,
      and_true, iff_true]
    cases hi with
    | none => exact ⟨max lo 1, ⟨Nat.le_max_left _ _, trivial⟩, by omega⟩
    | some n =>
      have := hok n rfl
      exact ⟨n, ⟨this.1, Nat.le_refl n⟩, by omega⟩
  · -- r+
    split at h
    · rename_i hlo
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      subst hlo
      simp only [Regex.RepeatCount, Nfa.SumCount, Nat.mul_one, Nat.zero_le, true_and,
        and_true, iff_true]
      by_cases hj : j = 0
      · subst hj
        refine ⟨0, ?_, Nat.le_refl 0, fun _ => rfl⟩
        cases hi with
        | none => trivial
        | some n => exact Nat.zero_le n
      · refine ⟨1, ?_, by omega, by omega⟩
        cases hi with
        | none => trivial
        | some n => exact (hok n rfl).2
    · rename_i hlo
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Regex.RepeatCount, Nfa.SumCount, Nat.mul_one, and_true]
      constructor
      · rintro ⟨k, ⟨hk, _⟩, hkj, _⟩
        omega
      · intro hj
        refine ⟨_, ⟨Nat.le_refl _, ?_⟩, hj, by omega⟩
        cases hi with
        | none => trivial
        | some n => exact (hok n rfl).1
  · -- r?
    cases hi with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Regex.RepeatCount, Nfa.SumCount, Nat.mul_zero, Nat.mul_one, Nat.zero_le,
        true_and, and_true, iff_true]
      exact ⟨max lo j, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
    | some n =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Regex.RepeatCount, Nfa.SumCount, Nat.mul_zero, Nat.mul_one, Nat.zero_le,
        true_and]
      constructor
      · rintro ⟨k, ⟨_, hkn⟩, hjk⟩
        omega
      · intro hj
        exact ⟨_, ⟨(hok _ rfl).1, Nat.le_refl _⟩, hj⟩
  · -- r{0,h}
    rename_i h0 hne
    have hpos : 0 < h0 := (hinner h0 rfl).2
    split at h
    · rename_i hnone
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      cases hi with
      | some n => simp at hnone
      | none =>
        simp only [Regex.RepeatCount, Nfa.SumCount, Nat.mul_zero, Nat.zero_le, true_and,
          and_true, iff_true]
        refine ⟨max lo j, Nat.le_max_left _ _, ?_⟩
        have : max lo j ≤ max lo j * h0 := Nat.le_mul_of_pos_right _ hpos
        omega
    · split at h
      · rename_i _ hcase
        rcases hcase with ⟨rfl, rfl⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Regex.RepeatCount, Nfa.SumCount, Nat.mul_zero, Nat.zero_le, true_and]
        constructor
        · rintro ⟨k, hk, hjk⟩
          have hk1 : k ≤ 1 := hk
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> simp_all
        · intro hj
          exact ⟨1, Nat.le_refl 1, by simpa using hj⟩
      · simp at h
  · simp at h

/-- 畳み込みは言語を変えない。 -/
theorem Nfa.combine_sound {lo : Nat} {hi : Option Nat} {innerLo : Nat} {innerHi : Option Nat}
    {lo' : Nat} {hi' : Option Nat}
    (h : Nfa.combine lo hi innerLo innerHi = some (lo', hi'))
    (hok : Nfa.RepOk lo hi) (hinner : Nfa.RepOk innerLo innerHi) (r : Regex) (w : List Char) :
    Regex.Matches (.repeat (.repeat r innerLo innerHi) lo hi) w ↔
      Regex.Matches (.repeat r lo' hi') w := by
  rw [Nfa.matches_repeat_repeat_iff, Regex.matches_repeat_iff]
  constructor
  · rintro ⟨j, hj, hm⟩
    exact ⟨j, (Nfa.combine_count h hok hinner j).mp hj, hm⟩
  · rintro ⟨j, hj, hm⟩
    exact ⟨j, (Nfa.combine_count h hok hinner j).mpr hj, hm⟩

/-- 畳んだ回数の範囲も `Nfa.RepOk` を満たす。 -/
theorem Nfa.combine_ok {lo : Nat} {hi : Option Nat} {innerLo : Nat} {innerHi : Option Nat}
    {lo' : Nat} {hi' : Option Nat}
    (h : Nfa.combine lo hi innerLo innerHi = some (lo', hi'))
    (hok : Nfa.RepOk lo hi) (hinner : Nfa.RepOk innerLo innerHi) : Nfa.RepOk lo' hi' := by
  unfold Nfa.combine at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    intro n hn; cases hn
  · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;>
      (intro n hn; cases hn)
  · cases hi with
    | none =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro n hn; cases hn
    | some m =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro n hn
      cases hn
      exact ⟨Nat.zero_le _, (hok _ rfl).2⟩
  · rename_i h0 _
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      intro n hn; cases hn
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        intro n hn
        cases hn
        exact ⟨Nat.zero_le _, (hinner _ rfl).2⟩
      · simp at h
  · simp at h

/-! ## 畳み込みの正しさ -/

theorem Nfa.foldLoop_ok_sound :
    ∀ (body : Nfa.Shape) (lo : Nat) (hi : Option Nat), body.Ok → Nfa.RepOk lo hi →
      (Nfa.foldLoop body lo hi).Ok ∧
        ∀ w, Regex.Matches (Nfa.foldLoop body lo hi).toRegex w ↔
          Regex.Matches (.repeat body.toRegex lo hi) w
  | .eps, lo, hi, _, hok => by
    refine ⟨by simp [Nfa.foldLoop, Nfa.Shape.Ok], ?_⟩
    intro w
    simp only [Nfa.foldLoop, Nfa.Shape.toRegex, Regex.matches_epsilon_iff,
      Regex.matches_repeat_epsilon_iff]
    constructor
    · intro hw
      refine ⟨⟨lo, Nat.le_refl lo, ?_⟩, hw⟩
      cases hi with
      | none => trivial
      | some n => exact (hok n rfl).1
    · exact fun h => h.2
  | .rep inner innerLo innerHi, lo, hi, hbody, hok => by
    simp only [Nfa.Shape.Ok] at hbody
    simp only [Nfa.foldLoop]
    split
    · rename_i lo' hi' hc
      have hok' := Nfa.combine_ok hc hok hbody.1
      rcases Nfa.foldLoop_ok_sound inner lo' hi' hbody.2 hok' with ⟨hfold, hsound⟩
      refine ⟨hfold, ?_⟩
      intro w
      rw [hsound w]
      simp only [Nfa.Shape.toRegex]
      exact (Nfa.combine_sound hc hok hbody.1 _ w).symm
    · refine ⟨?_, fun w => by simp only [Nfa.Shape.toRegex]⟩
      simp only [Nfa.Shape.Ok]
      exact ⟨hok, hbody⟩
  | .dead, lo, hi, hb, hok => ⟨by simp only [Nfa.foldLoop, Nfa.Shape.Ok] at hb ⊢; exact ⟨hok, hb⟩,
      fun _ => by simp only [Nfa.foldLoop, Nfa.Shape.toRegex]⟩
  | .cls rs, lo, hi, hb, hok => ⟨by simp only [Nfa.foldLoop, Nfa.Shape.Ok] at hb ⊢; exact ⟨hok, hb⟩,
      fun _ => by simp only [Nfa.foldLoop, Nfa.Shape.toRegex]⟩
  | .seq ps, lo, hi, hb, hok => ⟨by simp only [Nfa.foldLoop, Nfa.Shape.Ok] at hb ⊢; exact ⟨hok, hb⟩,
      fun _ => by simp only [Nfa.foldLoop, Nfa.Shape.toRegex]⟩
  | .alt ps, lo, hi, hb, hok => ⟨by simp only [Nfa.foldLoop, Nfa.Shape.Ok] at hb ⊢; exact ⟨hok, hb⟩,
      fun _ => by simp only [Nfa.foldLoop, Nfa.Shape.toRegex]⟩

theorem Nfa.foldRepeat_ok_sound (body : Nfa.Shape) (lo : Nat) (hi : Option Nat)
    (hbody : body.Ok) :
    (Nfa.foldRepeat body lo hi).Ok ∧
      ∀ w, Regex.Matches (Nfa.foldRepeat body lo hi).toRegex w ↔
        Regex.Matches (.repeat body.toRegex lo hi) w := by
  cases hi with
  | none =>
    simp only [Nfa.foldRepeat]
    exact Nfa.foldLoop_ok_sound body lo none hbody (fun n hn => by cases hn)
  | some n =>
    simp only [Nfa.foldRepeat]
    split
    · rename_i hlt
      refine ⟨by simp [Nfa.Shape.Ok], fun w => ?_⟩
      have := Regex.normalizeRepeat_sound body.toRegex lo (some n) w
      simp only [Regex.normalizeRepeat, hlt, ite_true] at this
      simpa [Nfa.Shape.toRegex] using this
    · rename_i hlt
      split
      · rename_i h0
        subst h0
        have hlo0 : lo = 0 := by omega
        subst hlo0
        refine ⟨by simp [Nfa.Shape.Ok], fun w => ?_⟩
        have := Regex.normalizeRepeat_sound body.toRegex 0 (some 0) w
        simpa [Regex.normalizeRepeat, Nfa.Shape.toRegex] using this
      · rename_i h0
        split
        · rename_i h11
          rcases h11 with ⟨rfl, rfl⟩
          refine ⟨hbody, fun w => ?_⟩
          have := Regex.normalizeRepeat_sound body.toRegex 1 (some 1) w
          simpa [Regex.normalizeRepeat] using this
        · exact Nfa.foldLoop_ok_sound body lo (some n) hbody
            (fun m hm => by cases hm; exact ⟨by omega, by omega⟩)

theorem Nfa.toRegexList_shapeList (parts : List Regex) :
    Nfa.Shape.toRegexList (Nfa.shapeList parts) = parts.map (fun p => (Nfa.shape p).toRegex) := by
  induction parts with
  | nil => simp [Nfa.shapeList, Nfa.Shape.toRegexList]
  | cons p ps ih => simp [Nfa.shapeList, Nfa.Shape.toRegexList, ih]

theorem Nfa.okList_shapeList (parts : List Regex) (h : ∀ p ∈ parts, (Nfa.shape p).Ok) :
    Nfa.Shape.OkList (Nfa.shapeList parts) := by
  induction parts with
  | nil => simp [Nfa.shapeList, Nfa.Shape.OkList]
  | cons p ps ih =>
    simp only [Nfa.shapeList, Nfa.Shape.OkList]
    exact ⟨h p (by simp), ih (fun q hq => h q (by simp [hq]))⟩

theorem Nfa.concatMatches_map_iff (parts : List Regex) (f : Regex → Regex)
    (h : ∀ p ∈ parts, ∀ w, Regex.Matches (f p) w ↔ Regex.Matches p w) (w : List Char) :
    Regex.ConcatMatches (parts.map f) w ↔ Regex.ConcatMatches parts w := by
  induction parts generalizing w with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons]
    rw [Regex.ConcatMatches_cons_iff, Regex.ConcatMatches_cons_iff]
    have hp := h p (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    constructor
    · rintro ⟨u, v, hu, hv, huv⟩
      exact ⟨u, v, (hp u).mp hu, (hps v).mp hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      exact ⟨u, v, (hp u).mpr hu, (hps v).mpr hv, huv⟩

theorem Nfa.altMatches_map_iff (parts : List Regex) (f : Regex → Regex)
    (h : ∀ p ∈ parts, ∀ w, Regex.Matches (f p) w ↔ Regex.Matches p w) (w : List Char) :
    (∃ r ∈ parts.map f, Regex.Matches r w) ↔ ∃ r ∈ parts, Regex.Matches r w := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hm⟩
    exact ⟨p, hp, (h p hp w).mp hm⟩
  · rintro ⟨p, hp, hm⟩
    exact ⟨f p, ⟨p, hp, rfl⟩, (h p hp w).mpr hm⟩

/-- 畳み込んだ形は `Nfa.Shape.Ok` を満たし、もとの構文木と同じ言語を受理する。 -/
theorem Nfa.shape_ok_sound (r : Regex) :
    (Nfa.shape r).Ok ∧ ∀ w, Regex.Matches (Nfa.shape r).toRegex w ↔ Regex.Matches r w := by
  have h : ∀ n, ∀ x : Regex, Regex.weight x ≤ n →
      (Nfa.shape x).Ok ∧ ∀ w, Regex.Matches (Nfa.shape x).toRegex w ↔ Regex.Matches x w := by
    intro n
    induction n with
    | zero =>
      intro x hw
      have hp := Regex.weight_pos x
      omega
    | succ n ih =>
      intro x hw
      cases x with
      | empty => exact ⟨by simp [Nfa.shape, Nfa.Shape.Ok], fun w => by simp [Nfa.shape, Nfa.Shape.toRegex]⟩
      | epsilon => exact ⟨by simp [Nfa.shape, Nfa.Shape.Ok], fun w => by simp [Nfa.shape, Nfa.Shape.toRegex]⟩
      | charClass rs => exact ⟨by simp [Nfa.shape, Nfa.Shape.Ok], fun w => by simp [Nfa.shape, Nfa.Shape.toRegex]⟩
      | concat parts =>
        have hsub : ∀ p ∈ parts, (Nfa.shape p).Ok ∧
            ∀ w, Regex.Matches (Nfa.shape p).toRegex w ↔ Regex.Matches p w := by
          intro p hp
          have := Regex.weight_lt_concat hp
          exact ih p (by omega)
        match parts, hsub with
        | [], _ =>
          refine ⟨by simp [Nfa.shape, Nfa.Shape.Ok], fun w => ?_⟩
          simp only [Nfa.shape, Nfa.Shape.toRegex, Regex.matches_epsilon_iff,
            Regex.matches_concat_iff, Regex.ConcatMatches_nil_iff]
        | [p], hsub =>
          have hp := hsub p (by simp)
          refine ⟨by simpa [Nfa.shape] using hp.1, fun w => ?_⟩
          simp only [Nfa.shape]
          rw [hp.2 w, Regex.matches_concat_iff, Regex.ConcatMatches_singleton_iff]
        | p :: q :: rest, hsub =>
          refine ⟨?_, fun w => ?_⟩
          · simp only [Nfa.shape, Nfa.Shape.Ok]
            exact Nfa.okList_shapeList _ (fun x hx => (hsub x hx).1)
          · simp only [Nfa.shape, Nfa.Shape.toRegex, Regex.matches_concat_iff]
            rw [Nfa.toRegexList_shapeList]
            exact Nfa.concatMatches_map_iff _ _ (fun x hx => (hsub x hx).2) w
      | alt parts =>
        have hsub : ∀ p ∈ parts, (Nfa.shape p).Ok ∧
            ∀ w, Regex.Matches (Nfa.shape p).toRegex w ↔ Regex.Matches p w := by
          intro p hp
          have := Regex.weight_lt_alt hp
          exact ih p (by omega)
        match parts, hsub with
        | [], _ =>
          refine ⟨by simp [Nfa.shape, Nfa.Shape.Ok], fun w => ?_⟩
          simp only [Nfa.shape, Nfa.Shape.toRegex, Regex.matches_alt_iff]
          simp [Regex.matches_empty_false]
        | [p], hsub =>
          have hp := hsub p (by simp)
          refine ⟨by simpa [Nfa.shape] using hp.1, fun w => ?_⟩
          simp only [Nfa.shape]
          rw [hp.2 w, Regex.matches_alt_iff]
          simp
        | p :: q :: rest, hsub =>
          refine ⟨?_, fun w => ?_⟩
          · simp only [Nfa.shape, Nfa.Shape.Ok]
            exact Nfa.okList_shapeList _ (fun x hx => (hsub x hx).1)
          · simp only [Nfa.shape, Nfa.Shape.toRegex, Regex.matches_alt_iff]
            rw [Nfa.toRegexList_shapeList]
            exact Nfa.altMatches_map_iff _ _ (fun x hx => (hsub x hx).2) w
      | «repeat» body lo hi =>
        have hb := ih body (by have := Regex.weight_lt_repeat body lo hi; omega)
        rcases Nfa.foldRepeat_ok_sound (Nfa.shape body) lo hi hb.1 with ⟨hok, hsound⟩
        refine ⟨by simpa [Nfa.shape] using hok, fun w => ?_⟩
        simp only [Nfa.shape]
        rw [hsound w]
        exact Regex.repeatMatches_congr hb.2 lo hi w
  exact h (Regex.weight r) r (Nat.le_refl _)

/-! ## 組み立ての枠 -/

/-- `prog'` は `prog` の命令を変えずに後ろへ命令を足したものである。 -/
def Nfa.Extends (prog prog' : Array Nfa.Inst) : Prop :=
  prog.size ≤ prog'.size ∧ ∀ i, i < prog.size → prog'[i]? = prog[i]?

theorem Nfa.Extends.refl (prog : Array Nfa.Inst) : Nfa.Extends prog prog :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Nfa.Extends.trans {a b c : Array Nfa.Inst} (h1 : Nfa.Extends a b)
    (h2 : Nfa.Extends b c) : Nfa.Extends a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem Nfa.Extends.push (prog : Array Nfa.Inst) (x : Nfa.Inst) :
    Nfa.Extends prog (prog.push x) :=
  ⟨by simp, fun i hi => by simp [Array.getElem?_push, Nat.ne_of_lt hi]⟩

theorem Nfa.Extends.set_ge {prog b : Array Nfa.Inst} (h : Nfa.Extends prog b) {j : Nat}
    (hj : prog.size ≤ j) (x : Nfa.Inst) : Nfa.Extends prog (b.set! j x) := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  have hne : j ≠ i := by omega
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne]
  exact h.2 i hi

theorem Nfa.chainSplits_extends : ∀ (es : List Nat) (last : Nat) (prog : Array Nfa.Inst),
    Nfa.Extends prog (Nfa.chainSplits es last prog).2
  | [], last, prog => by simp only [Nfa.chainSplits]; exact Nfa.Extends.refl prog
  | e :: es, last, prog => by
    simp only [Nfa.chainSplits]
    exact (Nfa.chainSplits_extends es last prog).trans (Nfa.Extends.push _ _)

mutual
  theorem Nfa.compileShape_extends (s : Nfa.Shape) (next : Nat) (prog : Array Nfa.Inst) :
      Nfa.Extends prog (Nfa.compileShape s next prog).2 := by
    match s with
    | .eps => simp only [Nfa.compileShape]; exact Nfa.Extends.refl prog
    | .dead => simp only [Nfa.compileShape]; exact Nfa.Extends.push _ _
    | .cls rs => simp only [Nfa.compileShape]; exact Nfa.Extends.push _ _
    | .seq parts => simp only [Nfa.compileShape]; exact Nfa.compileSeq_extends parts next prog
    | .alt parts =>
      simp only [Nfa.compileShape]
      have h := Nfa.compileAlts_extends parts next prog
      split
      · exact h.trans (Nfa.Extends.push _ _)
      · exact h.trans (Nfa.chainSplits_extends _ _ _)
    | .rep body lo none =>
      simp only [Nfa.compileShape]
      have h3 := Nfa.Extends.set_ge ((Nfa.Extends.push prog (.split 0 next)).trans
        (Nfa.compileShape_extends body prog.size (prog.push (.split 0 next))))
        (Nat.le_refl prog.size)
        (.split (Nfa.compileShape body prog.size (prog.push (.split 0 next))).1 next)
      split
      · exact h3
      · exact h3.trans (Nfa.compileTimes_extends _ _ _ _)
    | .rep body lo (some n) =>
      simp only [Nfa.compileShape]
      exact (Nfa.compileOpts_extends _ _ _ _ _).trans (Nfa.compileTimes_extends _ _ _ _)
  termination_by (sizeOf s, 0)

  theorem Nfa.compileSeq_extends (parts : List Nfa.Shape) (next : Nat) (prog : Array Nfa.Inst) :
      Nfa.Extends prog (Nfa.compileSeq parts next prog).2 := by
    match parts with
    | [] => simp only [Nfa.compileSeq]; exact Nfa.Extends.refl prog
    | p :: ps =>
      simp only [Nfa.compileSeq]
      exact (Nfa.compileSeq_extends ps next prog).trans (Nfa.compileShape_extends _ _ _)
  termination_by (sizeOf parts, 0)

  theorem Nfa.compileAlts_extends (parts : List Nfa.Shape) (next : Nat) (prog : Array Nfa.Inst) :
      Nfa.Extends prog (Nfa.compileAlts parts next prog).2 := by
    match parts with
    | [] => simp only [Nfa.compileAlts]; exact Nfa.Extends.refl prog
    | p :: ps =>
      simp only [Nfa.compileAlts]
      exact (Nfa.compileShape_extends p next prog).trans (Nfa.compileAlts_extends ps next _)
  termination_by (sizeOf parts, 0)

  theorem Nfa.compileTimes_extends (body : Nfa.Shape) (k : Nat) (entry : Nat)
      (prog : Array Nfa.Inst) : Nfa.Extends prog (Nfa.compileTimes body k entry prog).2 := by
    match k with
    | 0 => simp only [Nfa.compileTimes]; exact Nfa.Extends.refl prog
    | k + 1 =>
      simp only [Nfa.compileTimes]
      exact (Nfa.compileShape_extends body entry prog).trans (Nfa.compileTimes_extends body k _ _)
  termination_by (sizeOf body, k + 1)

  theorem Nfa.compileOpts_extends (body : Nfa.Shape) (k : Nat) (entry exit : Nat)
      (prog : Array Nfa.Inst) : Nfa.Extends prog (Nfa.compileOpts body k entry exit prog).2 := by
    match k with
    | 0 => simp only [Nfa.compileOpts]; exact Nfa.Extends.refl prog
    | k + 1 =>
      simp only [Nfa.compileOpts]
      exact ((Nfa.compileShape_extends body entry prog).trans (Nfa.Extends.push _ _)).trans
        (Nfa.compileOpts_extends body k _ exit _)
  termination_by (sizeOf body, k + 1)
end

/-! ## 命令の配列の上の道 -/

/-- 状態 `p` から文字の列 `w` を読み切って受理の命令に着く道。`n` は通った命令の数である。 -/
inductive Nfa.Path (P : Array Nfa.Inst) : Nat → Nat → List Char → Prop where
  | accept {p : Nat} (h : P[p]? = some .accept) : Nfa.Path P 0 p []
  | left {n p a b : Nat} {w : List Char} (h : P[p]? = some (.split a b))
      (hp : Nfa.Path P n a w) : Nfa.Path P (n + 1) p w
  | right {n p a b : Nat} {w : List Char} (h : P[p]? = some (.split a b))
      (hp : Nfa.Path P n b w) : Nfa.Path P (n + 1) p w
  | cls {n p q : Nat} {rs : List (Nat × Nat)} {c : Char} {w : List Char}
      (h : P[p]? = some (.cls rs q)) (hc : Regex.inRanges rs c = true)
      (hp : Nfa.Path P n q w) : Nfa.Path P (n + 1) p (c :: w)

/-- 道がある。 -/
def Nfa.Reach (P : Array Nfa.Inst) (p : Nat) (w : List Char) : Prop := ∃ n, Nfa.Path P n p w

/-- 最後の配列 `P` が、番号 `a` 以上 `b` 未満で `prog` と同じ命令を持つ。 -/
def Nfa.Agree (P prog : Array Nfa.Inst) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → P[i]? = prog[i]?

theorem Nfa.Agree.sub {P prog' progB : Array Nfa.Inst} {a a' : Nat}
    (h : Nfa.Agree P prog' a prog'.size) (he : Nfa.Extends progB prog') (ha : a ≤ a') :
    Nfa.Agree P progB a' progB.size := by
  intro i hi1 hi2
  rw [h i (by omega) (Nat.lt_of_lt_of_le hi2 he.1), he.2 i hi2]

theorem Nfa.Agree.of_set {P b : Array Nfa.Inst} {j a : Nat} {x : Nfa.Inst}
    (h : Nfa.Agree P (b.set! j x) a (b.set! j x).size) (hj : j < a) :
    Nfa.Agree P b a b.size := by
  intro i hi1 hi2
  have hne : j ≠ i := by omega
  have := h i hi1 (by simpa using hi2)
  simpa only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne] using this

theorem Nfa.Agree.at {P prog : Array Nfa.Inst} {a b i : Nat} (h : Nfa.Agree P prog a b)
    (h1 : a ≤ i) (h2 : i < b) : P[i]? = prog[i]? := h i h1 h2

/-! ## 繰り返しの意味の分け方 -/

theorem Nfa.matches_star_nil (b : Regex) : Regex.Matches (.repeat b 0 none) [] :=
  (Regex.matches_repeat_iff b 0 none []).mpr ⟨0, ⟨Nat.le_refl 0, trivial⟩, .zero b⟩

theorem Nfa.matches_star_cons {b : Regex} {u v : List Char} (hu : Regex.Matches b u)
    (hv : Regex.Matches (.repeat b 0 none) v) : Regex.Matches (.repeat b 0 none) (u ++ v) := by
  rcases (Regex.matches_repeat_iff b 0 none v).mp hv with ⟨k, _, hk⟩
  exact (Regex.matches_repeat_iff b 0 none _).mpr ⟨k + 1, ⟨Nat.zero_le _, trivial⟩, .succ hu hk⟩

theorem Nfa.matches_atLeast_iff (b : Regex) (k : Nat) (w : List Char) :
    Regex.Matches (.repeat b (k + 1) none) w ↔
      ∃ u x y, Regex.MatchesRepeat b k u ∧ Regex.Matches b x ∧
        Regex.Matches (.repeat b 0 none) y ∧ w = u ++ (x ++ y) := by
  rw [Regex.matches_repeat_iff]
  constructor
  · rintro ⟨j, ⟨hj, _⟩, hm⟩
    have hjk : j = k + ((j - k - 1) + 1) := by omega
    rw [hjk] at hm
    rcases (Regex.MatchesRepeat_append_iff b k _ w).mp hm with ⟨u, rest, hu, hrest, rfl⟩
    rcases (Regex.MatchesRepeat_succ_iff b _ rest).mp hrest with ⟨x, y, hx, hy, rfl⟩
    exact ⟨u, x, y, hu, hx,
      (Regex.matches_repeat_iff b 0 none y).mpr ⟨_, ⟨Nat.zero_le _, trivial⟩, hy⟩, rfl⟩
  · rintro ⟨u, x, y, hu, hx, hy, rfl⟩
    rcases (Regex.matches_repeat_iff b 0 none y).mp hy with ⟨i, _, hi⟩
    refine ⟨k + (i + 1), ⟨by omega, trivial⟩, ?_⟩
    exact (Regex.MatchesRepeat_append_iff b k (i + 1) _).mpr ⟨u, x ++ y, hu, .succ hx hi, rfl⟩

theorem Nfa.matches_bounded_iff (b : Regex) (lo n : Nat) (hle : lo ≤ n) (w : List Char) :
    Regex.Matches (.repeat b lo (some n)) w ↔
      ∃ u v j, Regex.MatchesRepeat b lo u ∧ j ≤ n - lo ∧ Regex.MatchesRepeat b j v ∧
        w = u ++ v := by
  rw [Regex.matches_repeat_iff]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, hm⟩
    have hk : k = lo + (k - lo) := by omega
    rw [hk] at hm
    rcases (Regex.MatchesRepeat_append_iff b lo _ w).mp hm with ⟨u, v, hu, hv, rfl⟩
    exact ⟨u, v, k - lo, hu, by omega, hv, rfl⟩
  · rintro ⟨u, v, j, hu, hj, hv, rfl⟩
    exact ⟨lo + j, ⟨by omega, by omega⟩,
      (Regex.MatchesRepeat_append_iff b lo j _).mpr ⟨u, v, hu, hv, rfl⟩⟩

/-! ## 組み立ての性質 -/

theorem Nfa.compileAlts_length : ∀ (parts : List Nfa.Shape) (next : Nat) (prog : Array Nfa.Inst),
    (Nfa.compileAlts parts next prog).1.length = parts.length
  | [], next, prog => by simp [Nfa.compileAlts]
  | p :: ps, next, prog => by
    simp only [Nfa.compileAlts, List.length_cons]
    rw [Nfa.compileAlts_length ps]

theorem Nfa.push_getElem? (prog : Array Nfa.Inst) (x : Nfa.Inst) :
    (prog.push x)[prog.size]? = some x := by
  simp

theorem Nfa.chainSplits_complete : ∀ (es : List Nat) (last : Nat) (prog : Array Nfa.Inst)
    (P : Array Nfa.Inst),
    Nfa.Agree P (Nfa.chainSplits es last prog).2 prog.size (Nfa.chainSplits es last prog).2.size →
    ∀ e ∈ es ++ [last], ∀ w, Nfa.Reach P e w → Nfa.Reach P (Nfa.chainSplits es last prog).1 w
  | [], last, prog, P, _ => by
    intro e he w hr
    simp only [List.nil_append, List.mem_singleton] at he
    subst he
    simpa [Nfa.chainSplits] using hr
  | x :: es, last, prog, P, hP => by
    intro e he w hr
    simp only [Nfa.chainSplits] at hP ⊢
    have hext := Nfa.chainSplits_extends es last prog
    have hsplit : P[(Nfa.chainSplits es last prog).2.size]? =
        some (.split x (Nfa.chainSplits es last prog).1) := by
      rw [hP.at (by exact hext.1) (by simp), Nfa.push_getElem?]
    have hsub := Nfa.Agree.sub hP (Nfa.Extends.push _ _) (Nat.le_refl prog.size)
    simp only [List.cons_append, List.mem_cons] at he
    rcases he with rfl | he
    · rcases hr with ⟨n, hn⟩
      exact ⟨n + 1, .left hsplit hn⟩
    · rcases Nfa.chainSplits_complete es last prog P hsub e he w hr with ⟨n, hn⟩
      exact ⟨n + 1, .right hsplit hn⟩

/-- `e*` の分岐から、本体と自身の繰り返しの後に出口へ着く。 -/
theorem Nfa.star_complete {P : Array Nfa.Inst} {sp le next : Nat} {b : Regex}
    (hsplit : P[sp]? = some (.split le next))
    (hbody : ∀ u v, Regex.Matches b u → Nfa.Reach P sp v → Nfa.Reach P le (u ++ v)) :
    ∀ k u v, Regex.MatchesRepeat b k u → Nfa.Reach P next v → Nfa.Reach P sp (u ++ v) := by
  intro k
  induction k with
  | zero =>
    intro u v hu hv
    have hu0 := (Regex.MatchesRepeat_zero_iff b u).mp hu
    subst hu0
    rcases hv with ⟨n, hn⟩
    exact ⟨n + 1, .right hsplit hn⟩
  | succ k ih =>
    intro u v hu hv
    rcases (Regex.MatchesRepeat_succ_iff b k u).mp hu with ⟨x, y, hx, hy, rfl⟩
    rcases hbody x (y ++ v) hx (ih y v hy hv) with ⟨n, hn⟩
    rw [List.append_assoc]
    exact ⟨n + 1, .left hsplit hn⟩

mutual
  theorem Nfa.compileShape_complete (s : Nfa.Shape) (hs : s.Ok) (next : Nat)
      (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileShape s next prog).2 prog.size
        (Nfa.compileShape s next prog).2.size) :
      ∀ u v, Regex.Matches s.toRegex u → Nfa.Reach P next v →
        Nfa.Reach P (Nfa.compileShape s next prog).1 (u ++ v) := by
    match s with
    | .eps =>
      intro u v hu hv
      simp only [Nfa.Shape.toRegex, Regex.matches_epsilon_iff] at hu
      subst hu
      simpa [Nfa.compileShape] using hv
    | .dead =>
      intro u v hu _
      simp only [Nfa.Shape.toRegex] at hu
      exact absurd hu (Regex.matches_empty_false u)
    | .cls rs =>
      intro u v hu hv
      simp only [Nfa.Shape.toRegex, Regex.matches_charClass_iff] at hu
      rcases hu with ⟨c, rfl, hc⟩
      simp only [Nfa.compileShape] at hP ⊢
      have hinst : P[prog.size]? = some (.cls rs next) := by
        rw [hP.at (Nat.le_refl _) (by simp), Nfa.push_getElem?]
      rcases hv with ⟨n, hn⟩
      exact ⟨n + 1, .cls hinst hc hn⟩
    | .seq parts =>
      intro u v hu hv
      simp only [Nfa.Shape.toRegex, Regex.matches_concat_iff] at hu
      simp only [Nfa.Shape.Ok] at hs
      simp only [Nfa.compileShape] at hP ⊢
      exact Nfa.compileSeq_complete parts hs next prog P hP u v hu hv
    | .alt parts =>
      intro u v hu hv
      simp only [Nfa.Shape.toRegex, Regex.matches_alt_iff] at hu
      simp only [Nfa.Shape.Ok] at hs
      simp only [Nfa.compileShape] at hP ⊢
      have hext := Nfa.compileAlts_extends parts next prog
      have hcomp := Nfa.compileAlts_complete parts hs next prog P
      generalize Nfa.compileAlts parts next prog = r at hP hext hcomp ⊢
      rcases r with ⟨es, progA⟩
      simp only at hP hext hcomp ⊢
      rcases hrev : es.reverse with _ | ⟨last, restRev⟩
      · simp only [hrev] at hP ⊢
        have hes : es = [] := List.reverse_eq_nil_iff.mp hrev
        subst hes
        rcases hcomp (Nfa.Agree.sub hP (Nfa.Extends.push _ _) (Nat.le_refl _)) u v hu hv with
          ⟨e, he, _⟩
        cases he
      · simp only [hrev] at hP ⊢
        have hes : es = restRev.reverse ++ [last] := by
          have := congrArg List.reverse hrev
          simpa using this
        rcases hcomp (Nfa.Agree.sub hP (Nfa.chainSplits_extends _ _ _) (Nat.le_refl _)) u v hu hv
          with ⟨e, he, hre⟩
        rw [hes] at he
        exact Nfa.chainSplits_complete restRev.reverse last progA P
          (Nfa.Agree.sub hP (Nfa.Extends.refl _) hext.1) e he _ hre
    | .rep body lo none =>
      intro u v hu hv
      simp only [Nfa.Shape.Ok] at hs
      simp only [Nfa.Shape.toRegex] at hu
      simp only [Nfa.compileShape] at hP ⊢
      have hext1 := Nfa.Extends.push prog (.split 0 next)
      have hextB := Nfa.compileShape_extends body prog.size (prog.push (.split 0 next))
      have hcB := Nfa.compileShape_complete body hs.2 prog.size (prog.push (.split 0 next)) P
      generalize Nfa.compileShape body prog.size (prog.push (.split 0 next)) = rB at hP hextB hcB ⊢
      rcases rB with ⟨loopEntry, progB⟩
      simp only at hP hextB hcB ⊢
      have hext2 : Nfa.Extends prog (progB.set! prog.size (.split loopEntry next)) :=
        Nfa.Extends.set_ge (hext1.trans hextB) (Nat.le_refl _) _
      have hszB : prog.size < progB.size := by
        have := hextB.1
        simp only [Array.size_push] at this
        omega
      have hsz2 : prog.size < (progB.set! prog.size (.split loopEntry next)).size := by
        simpa using hszB
      have h2at : (progB.set! prog.size (.split loopEntry next))[prog.size]? =
          some (.split loopEntry next) := by
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.getElem?_setIfInBounds_self_of_lt hszB]
      -- 分岐と本体の部分の一致
      have hstar : ∀ (hP2 : Nfa.Agree P (progB.set! prog.size (.split loopEntry next)) prog.size
          (progB.set! prog.size (.split loopEntry next)).size),
          P[prog.size]? = some (.split loopEntry next) ∧
            (∀ u v, Regex.Matches body.toRegex u → Nfa.Reach P prog.size v →
              Nfa.Reach P loopEntry (u ++ v)) := by
        intro hP2
        refine ⟨by rw [hP2.at (Nat.le_refl _) hsz2, h2at], ?_⟩
        have hBagree : Nfa.Agree P progB (prog.size + 1) progB.size :=
          Nfa.Agree.of_set (Nfa.Agree.sub hP2 (Nfa.Extends.refl _) (Nat.le_succ _))
            (Nat.lt_succ_self _)
        exact hcB (by simpa using hBagree)
      by_cases hlo : lo = 0
      · subst hlo
        simp only [ite_true] at hP ⊢
        rcases hstar hP with ⟨hsplit, hbody⟩
        rcases (Regex.matches_repeat_iff _ 0 none u).mp hu with ⟨k, _, hk⟩
        exact Nfa.star_complete hsplit hbody k u v hk hv
      · simp only [hlo, ite_false] at hP ⊢
        obtain ⟨k, rfl⟩ : ∃ k, lo = k + 1 := ⟨lo - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hP ⊢
        have hextT := Nfa.compileTimes_extends body k loopEntry
          (progB.set! prog.size (.split loopEntry next))
        rcases hstar (Nfa.Agree.sub hP hextT (Nat.le_refl _)) with ⟨hsplit, hbody⟩
        rcases (Nfa.matches_atLeast_iff _ k u).mp hu with ⟨u1, x, y, h1, hx, hy, rfl⟩
        rcases (Regex.matches_repeat_iff _ 0 none y).mp hy with ⟨i, _, hi⟩
        have hry := Nfa.star_complete hsplit hbody i y v hi hv
        have hrx := hbody x (y ++ v) hx hry
        have := Nfa.compileTimes_complete body hs.2 k loopEntry
          (progB.set! prog.size (.split loopEntry next)) P
          (Nfa.Agree.sub hP (Nfa.Extends.refl _) hext2.1) u1 (x ++ (y ++ v)) h1 hrx
        simpa only [List.append_assoc] using this
    | .rep body lo (some n) =>
      intro u v hu hv
      simp only [Nfa.Shape.Ok] at hs
      have hle : lo ≤ n := (hs.1 n rfl).1
      simp only [Nfa.Shape.toRegex] at hu
      rcases (Nfa.matches_bounded_iff _ lo n hle u).mp hu with ⟨u1, u2, j, h1, hj, h2, rfl⟩
      simp only [Nfa.compileShape] at hP ⊢
      have hextO := Nfa.compileOpts_extends body (n - lo) next next prog
      have hcO := Nfa.compileOpts_complete body hs.2 (n - lo) next next prog P
      have hextT := Nfa.compileTimes_extends body lo
        (Nfa.compileOpts body (n - lo) next next prog).1
        (Nfa.compileOpts body (n - lo) next next prog).2
      have hcT := Nfa.compileTimes_complete body hs.2 lo
        (Nfa.compileOpts body (n - lo) next next prog).1
        (Nfa.compileOpts body (n - lo) next next prog).2 P
        (Nfa.Agree.sub hP (Nfa.Extends.refl _) hextO.1)
      have hr2 := hcO (Nfa.Agree.sub hP hextT (Nat.le_refl _)) u2 v (by
        rcases Nat.lt_or_ge j (n - lo) with hlt | hge
        · exact Or.inl ⟨j, hlt, h2, hv⟩
        · have hjeq : j = n - lo := by omega
          subst hjeq
          exact Or.inr ⟨h2, hv⟩)
      rw [List.append_assoc]
      exact hcT u1 (u2 ++ v) h1 hr2
  termination_by (sizeOf s, 0)

  theorem Nfa.compileSeq_complete (parts : List Nfa.Shape) (hs : Nfa.Shape.OkList parts)
      (next : Nat) (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileSeq parts next prog).2 prog.size
        (Nfa.compileSeq parts next prog).2.size) :
      ∀ u v, Regex.ConcatMatches (Nfa.Shape.toRegexList parts) u → Nfa.Reach P next v →
        Nfa.Reach P (Nfa.compileSeq parts next prog).1 (u ++ v) := by
    match parts with
    | [] =>
      intro u v hu hv
      simp only [Nfa.Shape.toRegexList, Regex.ConcatMatches_nil_iff] at hu
      subst hu
      simpa [Nfa.compileSeq] using hv
    | p :: ps =>
      intro u v hu hv
      simp only [Nfa.Shape.OkList] at hs
      simp only [Nfa.Shape.toRegexList] at hu
      rcases (Regex.ConcatMatches_cons_iff _ _ u).mp hu with ⟨x, y, hx, hy, rfl⟩
      simp only [Nfa.compileSeq] at hP ⊢
      have hextR := Nfa.compileSeq_extends ps next prog
      have hextP := Nfa.compileShape_extends p (Nfa.compileSeq ps next prog).1
        (Nfa.compileSeq ps next prog).2
      have hry := Nfa.compileSeq_complete ps hs.2 next prog P
        (Nfa.Agree.sub hP hextP (Nat.le_refl _)) y v hy hv
      rw [List.append_assoc]
      exact Nfa.compileShape_complete p hs.1 _ _ P
        (Nfa.Agree.sub hP (Nfa.Extends.refl _) hextR.1) x (y ++ v) hx hry
  termination_by (sizeOf parts, 0)

  theorem Nfa.compileAlts_complete (parts : List Nfa.Shape) (hs : Nfa.Shape.OkList parts)
      (next : Nat) (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileAlts parts next prog).2 prog.size
        (Nfa.compileAlts parts next prog).2.size) :
      ∀ u v, (∃ r ∈ Nfa.Shape.toRegexList parts, Regex.Matches r u) → Nfa.Reach P next v →
        ∃ e ∈ (Nfa.compileAlts parts next prog).1, Nfa.Reach P e (u ++ v) := by
    match parts with
    | [] =>
      intro u v hu _
      simp [Nfa.Shape.toRegexList] at hu
    | p :: ps =>
      intro u v hu hv
      simp only [Nfa.Shape.OkList] at hs
      simp only [Nfa.Shape.toRegexList, List.mem_cons] at hu
      simp only [Nfa.compileAlts] at hP ⊢
      have hextP := Nfa.compileShape_extends p next prog
      have hextR := Nfa.compileAlts_extends ps next (Nfa.compileShape p next prog).2
      rcases hu with ⟨r, rfl | hr, hm⟩
      · exact ⟨_, List.mem_cons_self .., Nfa.compileShape_complete p hs.1 next prog P
          (Nfa.Agree.sub hP hextR (Nat.le_refl _)) u v hm hv⟩
      · rcases Nfa.compileAlts_complete ps hs.2 next _ P
          (Nfa.Agree.sub hP (Nfa.Extends.refl _) hextP.1) u v ⟨r, hr, hm⟩ hv with ⟨e, he, hre⟩
        exact ⟨e, List.mem_cons_of_mem _ he, hre⟩
  termination_by (sizeOf parts, 0)

  theorem Nfa.compileTimes_complete (body : Nfa.Shape) (hb : body.Ok) (k : Nat) (entry : Nat)
      (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileTimes body k entry prog).2 prog.size
        (Nfa.compileTimes body k entry prog).2.size) :
      ∀ u v, Regex.MatchesRepeat body.toRegex k u → Nfa.Reach P entry v →
        Nfa.Reach P (Nfa.compileTimes body k entry prog).1 (u ++ v) := by
    match k with
    | 0 =>
      intro u v hu hv
      have hu0 := (Regex.MatchesRepeat_zero_iff _ u).mp hu
      subst hu0
      simpa [Nfa.compileTimes] using hv
    | k + 1 =>
      intro u v hu hv
      rcases (Regex.MatchesRepeat_append_iff _ k 1 u).mp hu with ⟨u1, x, h1, hx, rfl⟩
      have hx' := (Regex.MatchesRepeat_one_iff _ x).mp hx
      simp only [Nfa.compileTimes] at hP ⊢
      have hextB := Nfa.compileShape_extends body entry prog
      have hextT := Nfa.compileTimes_extends body k (Nfa.compileShape body entry prog).1
        (Nfa.compileShape body entry prog).2
      have hrx := Nfa.compileShape_complete body hb entry prog P
        (Nfa.Agree.sub hP hextT (Nat.le_refl _)) x v hx' hv
      rw [List.append_assoc]
      exact Nfa.compileTimes_complete body hb k _ _ P
        (Nfa.Agree.sub hP (Nfa.Extends.refl _) hextB.1) u1 (x ++ v) h1 hrx
  termination_by (sizeOf body, k + 1)

  theorem Nfa.compileOpts_complete (body : Nfa.Shape) (hb : body.Ok) (k : Nat) (entry exit : Nat)
      (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileOpts body k entry exit prog).2 prog.size
        (Nfa.compileOpts body k entry exit prog).2.size) :
      ∀ u v, ((∃ j, j < k ∧ Regex.MatchesRepeat body.toRegex j u ∧ Nfa.Reach P exit v) ∨
          (Regex.MatchesRepeat body.toRegex k u ∧ Nfa.Reach P entry v)) →
        Nfa.Reach P (Nfa.compileOpts body k entry exit prog).1 (u ++ v) := by
    match k with
    | 0 =>
      intro u v h
      rcases h with ⟨j, hj, _⟩ | ⟨hu, hv⟩
      · omega
      · have hu0 := (Regex.MatchesRepeat_zero_iff _ u).mp hu
        subst hu0
        simpa [Nfa.compileOpts] using hv
    | k + 1 =>
      intro u v h
      simp only [Nfa.compileOpts] at hP ⊢
      have hextB := Nfa.compileShape_extends body entry prog
      have hextO := Nfa.compileOpts_extends body k (Nfa.compileShape body entry prog).2.size exit
        ((Nfa.compileShape body entry prog).2.push
          (.split (Nfa.compileShape body entry prog).1 exit))
      have hagreeO := Nfa.Agree.sub hP (Nfa.Extends.refl _)
        (Nat.le_trans hextB.1 (Nat.le_succ _))
      have hsplit : P[(Nfa.compileShape body entry prog).2.size]? =
          some (.split (Nfa.compileShape body entry prog).1 exit) := by
        rw [hP.at hextB.1 (Nat.lt_of_lt_of_le (by simp) hextO.1), hextO.2 _ (by simp),
          Nfa.push_getElem?]
      have hbody : ∀ x w, Regex.Matches body.toRegex x → Nfa.Reach P entry w →
          Nfa.Reach P (Nfa.compileShape body entry prog).2.size (x ++ w) := by
        intro x w hx hw
        rcases Nfa.compileShape_complete body hb entry prog P
          (Nfa.Agree.sub hP ((Nfa.Extends.push _ _).trans hextO) (Nat.le_refl _)) x w hx hw with
          ⟨m, hm⟩
        exact ⟨m + 1, .left hsplit hm⟩
      have hih := Nfa.compileOpts_complete body hb k (Nfa.compileShape body entry prog).2.size exit
        ((Nfa.compileShape body entry prog).2.push
          (.split (Nfa.compileShape body entry prog).1 exit)) P (by simpa using hagreeO)
      rcases h with ⟨j, hj, hu, hv⟩ | ⟨hu, hv⟩
      · rcases Nat.lt_or_ge j k with hlt | hge
        · exact hih u v (Or.inl ⟨j, hlt, hu, hv⟩)
        · have hjk : j = k := by omega
          subst hjk
          rcases hv with ⟨m, hm⟩
          exact hih u v (Or.inr ⟨hu, ⟨m + 1, .right hsplit hm⟩⟩)
      · rcases (Regex.MatchesRepeat_append_iff _ k 1 u).mp hu with ⟨u1, x, h1, hx, rfl⟩
        have hx' := (Regex.MatchesRepeat_one_iff _ x).mp hx
        rw [List.append_assoc]
        exact hih u1 (x ++ v) (Or.inr ⟨h1, hbody x v hx' hv⟩)
  termination_by (sizeOf body, k + 1)
end

/-! ## 道の場合分け -/

theorem Nfa.Path_split_inv {P : Array Nfa.Inst} {n p a b : Nat} {w : List Char}
    (hp : P[p]? = some (.split a b)) (h : Nfa.Path P n p w) :
    ∃ n', n = n' + 1 ∧ (Nfa.Path P n' a w ∨ Nfa.Path P n' b w) := by
  cases h with
  | accept h' => rw [hp] at h'; cases h'
  | left h' hp' => rw [hp] at h'; cases h'; exact ⟨_, rfl, Or.inl hp'⟩
  | right h' hp' => rw [hp] at h'; cases h'; exact ⟨_, rfl, Or.inr hp'⟩
  | cls h' _ _ => rw [hp] at h'; cases h'

theorem Nfa.Path_cls_inv {P : Array Nfa.Inst} {n p q : Nat} {rs : List (Nat × Nat)}
    {w : List Char} (hp : P[p]? = some (.cls rs q)) (h : Nfa.Path P n p w) :
    ∃ c w' n', w = c :: w' ∧ n = n' + 1 ∧ Regex.inRanges rs c = true ∧ Nfa.Path P n' q w' := by
  cases h with
  | accept h' => rw [hp] at h'; cases h'
  | left h' _ => rw [hp] at h'; cases h'
  | right h' _ => rw [hp] at h'; cases h'
  | cls h' hc hp' => rw [hp] at h'; cases h'; exact ⟨_, _, _, rfl, rfl, hc, hp'⟩

theorem Nfa.chainSplits_sound : ∀ (es : List Nat) (last : Nat) (prog : Array Nfa.Inst)
    (P : Array Nfa.Inst),
    Nfa.Agree P (Nfa.chainSplits es last prog).2 prog.size (Nfa.chainSplits es last prog).2.size →
    ∀ n w, Nfa.Path P n (Nfa.chainSplits es last prog).1 w →
      ∃ e ∈ es ++ [last], ∃ m, m ≤ n ∧ Nfa.Path P m e w
  | [], last, prog, P, _ => by
    intro n w h
    exact ⟨last, by simp, n, Nat.le_refl n, by simpa [Nfa.chainSplits] using h⟩
  | x :: es, last, prog, P, hP => by
    intro n w h
    simp only [Nfa.chainSplits] at hP h
    have hext := Nfa.chainSplits_extends es last prog
    have hsplit : P[(Nfa.chainSplits es last prog).2.size]? =
        some (.split x (Nfa.chainSplits es last prog).1) := by
      rw [hP.at (by exact hext.1) (by simp), Nfa.push_getElem?]
    have hsub := Nfa.Agree.sub hP (Nfa.Extends.push _ _) (Nat.le_refl prog.size)
    rcases Nfa.Path_split_inv hsplit h with ⟨n', rfl, hl | hr⟩
    · exact ⟨x, by simp, n', by omega, hl⟩
    · rcases Nfa.chainSplits_sound es last prog P hsub n' w hr with ⟨e, he, m, hm, hpm⟩
      exact ⟨e, by simp only [List.cons_append, List.mem_cons]; exact Or.inr he, m, by omega, hpm⟩

/-! ## 組み立ての健全性 -/

mutual
  theorem Nfa.compileShape_sound (s : Nfa.Shape) (hs : s.Ok) (next : Nat)
      (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileShape s next prog).2 prog.size
        (Nfa.compileShape s next prog).2.size) :
      ∀ n w, Nfa.Path P n (Nfa.compileShape s next prog).1 w →
        ∃ u v m, m ≤ n ∧ w = u ++ v ∧ Regex.Matches s.toRegex u ∧ Nfa.Path P m next v := by
    match s with
    | .eps =>
      intro n w h
      refine ⟨[], w, n, Nat.le_refl n, rfl, ?_, by simpa [Nfa.compileShape] using h⟩
      simp only [Nfa.Shape.toRegex]
      exact .epsilon
    | .dead =>
      intro n w h
      simp only [Nfa.compileShape] at hP h
      have hinst : P[prog.size]? = some (.cls [] next) := by
        rw [hP.at (Nat.le_refl _) (by simp), Nfa.push_getElem?]
      rcases Nfa.Path_cls_inv hinst h with ⟨c, w', n', _, _, hc, _⟩
      simp [Regex.inRanges] at hc
    | .cls rs =>
      intro n w h
      simp only [Nfa.compileShape] at hP h
      have hinst : P[prog.size]? = some (.cls rs next) := by
        rw [hP.at (Nat.le_refl _) (by simp), Nfa.push_getElem?]
      rcases Nfa.Path_cls_inv hinst h with ⟨c, w', n', rfl, rfl, hc, hp⟩
      refine ⟨[c], w', n', by omega, rfl, ?_, hp⟩
      simp only [Nfa.Shape.toRegex]
      exact .charClass hc
    | .seq parts =>
      intro n w h
      simp only [Nfa.Shape.Ok] at hs
      simp only [Nfa.compileShape] at hP h
      rcases Nfa.compileSeq_sound parts hs next prog P hP n w h with ⟨u, v, m, hm, rfl, hu, hv⟩
      refine ⟨u, v, m, hm, rfl, ?_, hv⟩
      simp only [Nfa.Shape.toRegex]
      exact .concat hu
    | .alt parts =>
      intro n w h
      simp only [Nfa.Shape.Ok] at hs
      simp only [Nfa.compileShape] at hP h
      have hext := Nfa.compileAlts_extends parts next prog
      have hsnd := Nfa.compileAlts_sound parts hs next prog P
      generalize Nfa.compileAlts parts next prog = r at hP hext hsnd h
      rcases r with ⟨es, progA⟩
      simp only at hP hext hsnd h
      rcases hrev : es.reverse with _ | ⟨last, restRev⟩
      · simp only [hrev] at hP h
        have hinst : P[progA.size]? = some (.cls [] next) := by
          rw [hP.at hext.1 (by simp), Nfa.push_getElem?]
        rcases Nfa.Path_cls_inv hinst h with ⟨c, w', n', _, _, hc, _⟩
        simp [Regex.inRanges] at hc
      · simp only [hrev] at hP h
        have hes : es = restRev.reverse ++ [last] := by
          have := congrArg List.reverse hrev
          simpa using this
        rcases Nfa.chainSplits_sound restRev.reverse last progA P
          (Nfa.Agree.sub hP (Nfa.Extends.refl _) hext.1) n w h with ⟨e, he, m, hm, hpm⟩
        rw [← hes] at he
        rcases hsnd (Nfa.Agree.sub hP (Nfa.chainSplits_extends _ _ _) (Nat.le_refl _)) e he m w hpm
          with ⟨u, v, m', hm', rfl, ⟨r, hr, hu⟩, hv⟩
        refine ⟨u, v, m', by omega, rfl, ?_, hv⟩
        simp only [Nfa.Shape.toRegex]
        exact .alt hr hu
    | .rep body lo none =>
      intro n w h
      simp only [Nfa.Shape.Ok] at hs
      simp only [Nfa.compileShape] at hP h
      have hext1 := Nfa.Extends.push prog (.split 0 next)
      have hextB := Nfa.compileShape_extends body prog.size (prog.push (.split 0 next))
      have hsB := Nfa.compileShape_sound body hs.2 prog.size (prog.push (.split 0 next)) P
      generalize Nfa.compileShape body prog.size (prog.push (.split 0 next)) = rB at hP hextB hsB h
      rcases rB with ⟨loopEntry, progB⟩
      simp only at hP hextB hsB h
      have hext2 : Nfa.Extends prog (progB.set! prog.size (.split loopEntry next)) :=
        Nfa.Extends.set_ge (hext1.trans hextB) (Nat.le_refl _) _
      have hszB : prog.size < progB.size := by
        have := hextB.1
        simp only [Array.size_push] at this
        omega
      have hsz2 : prog.size < (progB.set! prog.size (.split loopEntry next)).size := by
        simpa using hszB
      have h2at : (progB.set! prog.size (.split loopEntry next))[prog.size]? =
          some (.split loopEntry next) := by
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.getElem?_setIfInBounds_self_of_lt hszB]
      have hstar : ∀ (hP2 : Nfa.Agree P (progB.set! prog.size (.split loopEntry next)) prog.size
          (progB.set! prog.size (.split loopEntry next)).size),
          (∀ n w, Nfa.Path P n loopEntry w → ∃ u v m, m ≤ n ∧ w = u ++ v ∧
              Regex.Matches body.toRegex u ∧ Nfa.Path P m prog.size v) ∧
          (∀ n w, Nfa.Path P n prog.size w → ∃ u v m, m ≤ n ∧ w = u ++ v ∧
              Regex.Matches (.repeat body.toRegex 0 none) u ∧ Nfa.Path P m next v) := by
        intro hP2
        have hsplit : P[prog.size]? = some (.split loopEntry next) := by
          rw [hP2.at (Nat.le_refl _) hsz2, h2at]
        have hBagree : Nfa.Agree P progB (prog.size + 1) progB.size :=
          Nfa.Agree.of_set (Nfa.Agree.sub hP2 (Nfa.Extends.refl _) (Nat.le_succ _))
            (Nat.lt_succ_self _)
        have hbodyS := hsB (by simpa using hBagree)
        refine ⟨hbodyS, ?_⟩
        intro n
        induction n using Nat.strongRecOn with
        | _ n ihn =>
          intro w hw
          rcases Nfa.Path_split_inv hsplit hw with ⟨n', rfl, hl | hr⟩
          · rcases hbodyS n' w hl with ⟨u1, v1, m1, hm1, rfl, hu1, hv1⟩
            rcases ihn m1 (by omega) v1 hv1 with ⟨u2, v2, m2, hm2, rfl, hu2, hv2⟩
            exact ⟨u1 ++ u2, v2, m2, by omega, by simp, Nfa.matches_star_cons hu1 hu2, hv2⟩
          · exact ⟨[], w, n', by omega, rfl, Nfa.matches_star_nil _, hr⟩
      by_cases hlo : lo = 0
      · subst hlo
        simp only [ite_true] at hP h
        rcases (hstar hP).2 n w h with ⟨u, v, m, hm, rfl, hu, hv⟩
        exact ⟨u, v, m, hm, rfl, by simpa [Nfa.Shape.toRegex] using hu, hv⟩
      · simp only [hlo, ite_false] at hP h
        obtain ⟨k, rfl⟩ : ∃ k, lo = k + 1 := ⟨lo - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hP h
        have hextT := Nfa.compileTimes_extends body k loopEntry
          (progB.set! prog.size (.split loopEntry next))
        rcases hstar (Nfa.Agree.sub hP hextT (Nat.le_refl _)) with ⟨hbodyS, hstarS⟩
        rcases Nfa.compileTimes_sound body hs.2 k loopEntry
          (progB.set! prog.size (.split loopEntry next)) P
          (Nfa.Agree.sub hP (Nfa.Extends.refl _) hext2.1) n w h with
          ⟨u1, v1, m1, hm1, rfl, hu1, hv1⟩
        rcases hbodyS m1 v1 hv1 with ⟨x, y, m2, hm2, rfl, hx, hy⟩
        rcases hstarS m2 y hy with ⟨z, v, m3, hm3, rfl, hz, hv⟩
        refine ⟨u1 ++ (x ++ z), v, m3, by omega, by simp, ?_, hv⟩
        simp only [Nfa.Shape.toRegex]
        exact (Nfa.matches_atLeast_iff _ k _).mpr ⟨u1, x, z, hu1, hx, hz, rfl⟩
    | .rep body lo (some n) =>
      intro m w h
      simp only [Nfa.Shape.Ok] at hs
      have hle : lo ≤ n := (hs.1 n rfl).1
      simp only [Nfa.compileShape] at hP h
      have hextO := Nfa.compileOpts_extends body (n - lo) next next prog
      have hextT := Nfa.compileTimes_extends body lo
        (Nfa.compileOpts body (n - lo) next next prog).1
        (Nfa.compileOpts body (n - lo) next next prog).2
      rcases Nfa.compileTimes_sound body hs.2 lo
        (Nfa.compileOpts body (n - lo) next next prog).1
        (Nfa.compileOpts body (n - lo) next next prog).2 P
        (Nfa.Agree.sub hP (Nfa.Extends.refl _) hextO.1) m w h with
        ⟨u1, v1, m1, hm1, rfl, hu1, hv1⟩
      rcases Nfa.compileOpts_sound body hs.2 (n - lo) next next prog P
        (Nfa.Agree.sub hP hextT (Nat.le_refl _)) m1 v1 hv1 with
        ⟨u2, v, m2, hm2, rfl, hcase⟩
      have hpath : Nfa.Path P m2 next v := by
        rcases hcase with ⟨_, _, _, hp⟩ | ⟨_, hp⟩ <;> exact hp
      refine ⟨u1 ++ u2, v, m2, by omega, by simp, ?_, hpath⟩
      simp only [Nfa.Shape.toRegex]
      refine (Nfa.matches_bounded_iff _ lo n hle _).mpr ?_
      rcases hcase with ⟨j, hj, hu2, _⟩ | ⟨hu2, _⟩
      · exact ⟨u1, u2, j, hu1, by omega, hu2, rfl⟩
      · exact ⟨u1, u2, n - lo, hu1, Nat.le_refl _, hu2, rfl⟩
  termination_by (sizeOf s, 0)

  theorem Nfa.compileSeq_sound (parts : List Nfa.Shape) (hs : Nfa.Shape.OkList parts)
      (next : Nat) (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileSeq parts next prog).2 prog.size
        (Nfa.compileSeq parts next prog).2.size) :
      ∀ n w, Nfa.Path P n (Nfa.compileSeq parts next prog).1 w →
        ∃ u v m, m ≤ n ∧ w = u ++ v ∧ Regex.ConcatMatches (Nfa.Shape.toRegexList parts) u ∧
          Nfa.Path P m next v := by
    match parts with
    | [] =>
      intro n w h
      refine ⟨[], w, n, Nat.le_refl n, rfl, ?_, by simpa [Nfa.compileSeq] using h⟩
      simp only [Nfa.Shape.toRegexList]
      exact .nil
    | p :: ps =>
      intro n w h
      simp only [Nfa.Shape.OkList] at hs
      simp only [Nfa.compileSeq] at hP h
      have hextR := Nfa.compileSeq_extends ps next prog
      have hextP := Nfa.compileShape_extends p (Nfa.compileSeq ps next prog).1
        (Nfa.compileSeq ps next prog).2
      rcases Nfa.compileShape_sound p hs.1 _ _ P
        (Nfa.Agree.sub hP (Nfa.Extends.refl _) hextR.1) n w h with
        ⟨x, v1, m1, hm1, rfl, hx, hv1⟩
      rcases Nfa.compileSeq_sound ps hs.2 next prog P
        (Nfa.Agree.sub hP hextP (Nat.le_refl _)) m1 v1 hv1 with
        ⟨y, v, m2, hm2, rfl, hy, hv⟩
      refine ⟨x ++ y, v, m2, by omega, by simp, ?_, hv⟩
      simp only [Nfa.Shape.toRegexList]
      exact .cons hx hy
  termination_by (sizeOf parts, 0)

  theorem Nfa.compileAlts_sound (parts : List Nfa.Shape) (hs : Nfa.Shape.OkList parts)
      (next : Nat) (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileAlts parts next prog).2 prog.size
        (Nfa.compileAlts parts next prog).2.size) :
      ∀ e ∈ (Nfa.compileAlts parts next prog).1, ∀ n w, Nfa.Path P n e w →
        ∃ u v m, m ≤ n ∧ w = u ++ v ∧ (∃ r ∈ Nfa.Shape.toRegexList parts, Regex.Matches r u) ∧
          Nfa.Path P m next v := by
    match parts with
    | [] =>
      intro e he
      simp [Nfa.compileAlts] at he
    | p :: ps =>
      intro e he n w h
      simp only [Nfa.Shape.OkList] at hs
      simp only [Nfa.compileAlts, List.mem_cons] at hP he
      have hextP := Nfa.compileShape_extends p next prog
      have hextR := Nfa.compileAlts_extends ps next (Nfa.compileShape p next prog).2
      rcases he with rfl | he
      · rcases Nfa.compileShape_sound p hs.1 next prog P
          (Nfa.Agree.sub hP hextR (Nat.le_refl _)) n w h with ⟨u, v, m, hm, rfl, hu, hv⟩
        exact ⟨u, v, m, hm, rfl, ⟨_, by simp [Nfa.Shape.toRegexList], hu⟩, hv⟩
      · rcases Nfa.compileAlts_sound ps hs.2 next _ P
          (Nfa.Agree.sub hP (Nfa.Extends.refl _) hextP.1) e he n w h with
          ⟨u, v, m, hm, rfl, ⟨r, hr, hu⟩, hv⟩
        refine ⟨u, v, m, hm, rfl, ⟨r, ?_, hu⟩, hv⟩
        simp only [Nfa.Shape.toRegexList, List.mem_cons]
        exact Or.inr hr
  termination_by (sizeOf parts, 0)

  theorem Nfa.compileTimes_sound (body : Nfa.Shape) (hb : body.Ok) (k : Nat) (entry : Nat)
      (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileTimes body k entry prog).2 prog.size
        (Nfa.compileTimes body k entry prog).2.size) :
      ∀ n w, Nfa.Path P n (Nfa.compileTimes body k entry prog).1 w →
        ∃ u v m, m ≤ n ∧ w = u ++ v ∧ Regex.MatchesRepeat body.toRegex k u ∧
          Nfa.Path P m entry v := by
    match k with
    | 0 =>
      intro n w h
      exact ⟨[], w, n, Nat.le_refl n, rfl, .zero _, by simpa [Nfa.compileTimes] using h⟩
    | k + 1 =>
      intro n w h
      simp only [Nfa.compileTimes] at hP h
      have hextB := Nfa.compileShape_extends body entry prog
      have hextT := Nfa.compileTimes_extends body k (Nfa.compileShape body entry prog).1
        (Nfa.compileShape body entry prog).2
      rcases Nfa.compileTimes_sound body hb k _ _ P
        (Nfa.Agree.sub hP (Nfa.Extends.refl _) hextB.1) n w h with
        ⟨u1, v1, m1, hm1, rfl, hu1, hv1⟩
      rcases Nfa.compileShape_sound body hb entry prog P
        (Nfa.Agree.sub hP hextT (Nat.le_refl _)) m1 v1 hv1 with
        ⟨x, v, m2, hm2, rfl, hx, hv⟩
      refine ⟨u1 ++ x, v, m2, by omega, by simp, ?_, hv⟩
      exact (Regex.MatchesRepeat_append_iff _ k 1 _).mpr
        ⟨u1, x, hu1, (Regex.MatchesRepeat_one_iff _ x).mpr hx, rfl⟩
  termination_by (sizeOf body, k + 1)

  theorem Nfa.compileOpts_sound (body : Nfa.Shape) (hb : body.Ok) (k : Nat) (entry exit : Nat)
      (prog P : Array Nfa.Inst)
      (hP : Nfa.Agree P (Nfa.compileOpts body k entry exit prog).2 prog.size
        (Nfa.compileOpts body k entry exit prog).2.size) :
      ∀ n w, Nfa.Path P n (Nfa.compileOpts body k entry exit prog).1 w →
        ∃ u v m, m ≤ n ∧ w = u ++ v ∧
          ((∃ j, j < k ∧ Regex.MatchesRepeat body.toRegex j u ∧ Nfa.Path P m exit v) ∨
            (Regex.MatchesRepeat body.toRegex k u ∧ Nfa.Path P m entry v)) := by
    match k with
    | 0 =>
      intro n w h
      exact ⟨[], w, n, Nat.le_refl n, rfl, Or.inr ⟨.zero _, by simpa [Nfa.compileOpts] using h⟩⟩
    | k + 1 =>
      intro n w h
      simp only [Nfa.compileOpts] at hP h
      have hextB := Nfa.compileShape_extends body entry prog
      have hextO := Nfa.compileOpts_extends body k (Nfa.compileShape body entry prog).2.size exit
        ((Nfa.compileShape body entry prog).2.push
          (.split (Nfa.compileShape body entry prog).1 exit))
      have hagreeO := Nfa.Agree.sub hP (Nfa.Extends.refl _)
        (Nat.le_trans hextB.1 (Nat.le_succ _))
      have hsplit : P[(Nfa.compileShape body entry prog).2.size]? =
          some (.split (Nfa.compileShape body entry prog).1 exit) := by
        rw [hP.at hextB.1 (Nat.lt_of_lt_of_le (by simp) hextO.1), hextO.2 _ (by simp),
          Nfa.push_getElem?]
      rcases Nfa.compileOpts_sound body hb k (Nfa.compileShape body entry prog).2.size exit
        ((Nfa.compileShape body entry prog).2.push
          (.split (Nfa.compileShape body entry prog).1 exit)) P (by simpa using hagreeO) n w h with
        ⟨u, v, m, hm, rfl, ⟨j, hj, hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ⟨u, v, m, hm, rfl, Or.inl ⟨j, by omega, hu, hv⟩⟩
      · rcases Nfa.Path_split_inv hsplit hv with ⟨m', rfl, hl | hr⟩
        · rcases Nfa.compileShape_sound body hb entry prog P
            (Nfa.Agree.sub hP ((Nfa.Extends.push _ _).trans hextO) (Nat.le_refl _)) m' v hl with
            ⟨x, v', m2, hm2, rfl, hx, hv'⟩
          refine ⟨u ++ x, v', m2, by omega, by simp, Or.inr ⟨?_, hv'⟩⟩
          exact (Regex.MatchesRepeat_append_iff _ k 1 _).mpr
            ⟨u, x, hu, (Regex.MatchesRepeat_one_iff _ x).mpr hx, rfl⟩
        · exact ⟨u, v, m', by omega, rfl, Or.inl ⟨k, by omega, hu, hr⟩⟩
  termination_by (sizeOf body, k + 1)
end

/-- 作った NFA の入口からの道は、構文木の言語と同じである。 -/
theorem Nfa.compile_reach_iff (r : Regex) (w : List Char) :
    Nfa.Reach (Nfa.compile r).insts (Nfa.compile r).start w ↔ Regex.Matches r w := by
  rcases Nfa.shape_ok_sound r with ⟨hok, hsound⟩
  have hP : Nfa.Agree (Nfa.compileShape (Nfa.shape r) 0 #[.accept]).2
      (Nfa.compileShape (Nfa.shape r) 0 #[.accept]).2 (#[Nfa.Inst.accept] : Array Nfa.Inst).size
      (Nfa.compileShape (Nfa.shape r) 0 #[.accept]).2.size := fun _ _ _ => rfl
  have hext := Nfa.compileShape_extends (Nfa.shape r) 0 #[.accept]
  have hacc : (Nfa.compileShape (Nfa.shape r) 0 #[.accept]).2[0]? = some .accept := by
    rw [hext.2 0 (by simp)]
    rfl
  simp only [Nfa.compile, Nfa.Reach]
  rw [← hsound w]
  constructor
  · rintro ⟨n, hn⟩
    rcases Nfa.compileShape_sound (Nfa.shape r) hok 0 #[.accept] _ hP n w hn with
      ⟨u, v, m, _, rfl, hu, hv⟩
    cases hv with
    | accept _ => simpa using hu
    | left h' _ => rw [hacc] at h'; cases h'
    | right h' _ => rw [hacc] at h'; cases h'
    | cls h' _ _ => rw [hacc] at h'; cases h'
  · intro hw
    have := Nfa.compileShape_complete (Nfa.shape r) hok 0 #[.accept] _ hP w [] hw
      ⟨0, .accept hacc⟩
    simpa [Nfa.Reach] using this

/-! ## 空遷移と状態の集まり -/

/-- 分岐の命令の一つの空遷移。 -/
def Nfa.EpsStep (P : Array Nfa.Inst) (p q : Nat) : Prop :=
  ∃ a b, P[p]? = some (.split a b) ∧ (q = a ∨ q = b)

/-- 空遷移の反射推移閉包。 -/
inductive Nfa.Eps (P : Array Nfa.Inst) : Nat → Nat → Prop where
  | refl (p : Nat) : Nfa.Eps P p p
  | step {p q r : Nat} (h : Nfa.EpsStep P p q) (h' : Nfa.Eps P q r) : Nfa.Eps P p r

/-- 文字の集まりか受理の命令。状態の列に入る命令である。 -/
def Nfa.Terminal (P : Array Nfa.Inst) (q : Nat) : Prop :=
  P[q]? = some .accept ∨ ∃ rs nx, P[q]? = some (.cls rs nx)

/-- 文字の集まりか受理の命令から、文字の列を読み切って受理に着く。 -/
def Nfa.TermPath (P : Array Nfa.Inst) (q : Nat) (w : List Char) : Prop :=
  (P[q]? = some .accept ∧ w = []) ∨
    ∃ rs nx c w', P[q]? = some (.cls rs nx) ∧ w = c :: w' ∧ Regex.inRanges rs c = true ∧
      Nfa.Reach P nx w'

theorem Nfa.path_decompose {P : Array Nfa.Inst} :
    ∀ {n p w}, Nfa.Path P n p w → ∃ q, Nfa.Eps P p q ∧ Nfa.TermPath P q w := by
  intro n p w h
  induction h with
  | accept h => exact ⟨_, .refl _, Or.inl ⟨h, rfl⟩⟩
  | left h _ ih =>
    rcases ih with ⟨q, hq, ht⟩
    exact ⟨q, .step ⟨_, _, h, Or.inl rfl⟩ hq, ht⟩
  | right h _ ih =>
    rcases ih with ⟨q, hq, ht⟩
    exact ⟨q, .step ⟨_, _, h, Or.inr rfl⟩ hq, ht⟩
  | cls h hc hp _ => exact ⟨_, .refl _, Or.inr ⟨_, _, _, _, h, rfl, hc, ⟨_, hp⟩⟩⟩

theorem Nfa.termPath_reach {P : Array Nfa.Inst} {q : Nat} {w : List Char}
    (h : Nfa.TermPath P q w) : Nfa.Reach P q w := by
  rcases h with ⟨h, rfl⟩ | ⟨rs, nx, c, w', h, rfl, hc, ⟨m, hm⟩⟩
  · exact ⟨0, .accept h⟩
  · exact ⟨m + 1, .cls h hc hm⟩

theorem Nfa.eps_reach {P : Array Nfa.Inst} {p q : Nat} {w : List Char} (h : Nfa.Eps P p q)
    (hr : Nfa.Reach P q w) : Nfa.Reach P p w := by
  induction h with
  | refl => exact hr
  | step hs _ ih =>
    rcases ih hr with ⟨m, hm⟩
    rcases hs with ⟨a, b, hab, rfl | rfl⟩
    · exact ⟨m + 1, .left hab hm⟩
    · exact ⟨m + 1, .right hab hm⟩

theorem Nfa.reach_iff (P : Array Nfa.Inst) (p : Nat) (w : List Char) :
    Nfa.Reach P p w ↔ ∃ q, Nfa.Eps P p q ∧ Nfa.TermPath P q w := by
  constructor
  · rintro ⟨n, hn⟩
    exact Nfa.path_decompose hn
  · rintro ⟨q, hq, ht⟩
    exact Nfa.eps_reach hq (Nfa.termPath_reach ht)

theorem Nfa.terminal_lt {P : Array Nfa.Inst} {q : Nat} (h : Nfa.Terminal P q) : q < P.size := by
  rcases h with h | ⟨_, _, h⟩ <;>
    exact (Array.getElem?_eq_some_iff.mp h).1

theorem Nfa.termPath_terminal {P : Array Nfa.Inst} {q : Nat} {w : List Char}
    (h : Nfa.TermPath P q w) : Nfa.Terminal P q := by
  rcases h with ⟨h, _⟩ | ⟨rs, nx, _, _, h, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨rs, nx, h⟩

/-- 空遷移で文字の集まりか受理の命令に着くなら、途中の状態は命令の配列の中にある。 -/
theorem Nfa.eps_lt {P : Array Nfa.Inst} {p q : Nat} (h : Nfa.Eps P p q)
    (hq : Nfa.Terminal P q) : p < P.size := by
  cases h with
  | refl => exact Nfa.terminal_lt hq
  | step hs _ =>
    rcases hs with ⟨a, b, hab, _⟩
    exact (Array.getElem?_eq_some_iff.mp hab).1

/-! ## 訪れていない状態の数 -/

theorem Nfa.countP_mono {p q : Nat → Bool} (hpq : ∀ x, q x = true → p x = true) :
    ∀ l : List Nat, l.countP q ≤ l.countP p
  | [] => by simp
  | a :: l => by
    have ih := Nfa.countP_mono hpq l
    simp only [List.countP_cons]
    by_cases hq : q a = true
    · have hp := hpq a hq
      simp [hq, hp]
      omega
    · by_cases hp : p a = true <;> simp [hq, hp] <;> omega

theorem Nfa.countP_lt {p q : Nat → Bool} (hpq : ∀ x, q x = true → p x = true) {y : Nat}
    (hp : p y = true) (hq : q y = false) :
    ∀ l : List Nat, y ∈ l → l.countP q < l.countP p
  | [], h => by cases h
  | a :: l, h => by
    simp only [List.countP_cons]
    have hmono := Nfa.countP_mono hpq l
    rcases List.mem_cons.mp h with rfl | h
    · simp [hp, hq]
      omega
    · have ih := Nfa.countP_lt hpq hp hq l h
      by_cases hqa : q a = true
      · simp [hqa, hpq a hqa]
        omega
      · by_cases hpa : p a = true <;> simp [hqa, hpa] <;> omega

/-- 命令の配列の中で、まだ訪れていない状態の数。 -/
def Nfa.unvisited (size : Nat) (visited : List Nat) : Nat :=
  (List.range size).countP (fun i => decide (i ∉ visited))

theorem Nfa.unvisited_le (size : Nat) (visited : List Nat) :
    Nfa.unvisited size visited ≤ size := by
  have := List.countP_le_length (p := fun i => decide (i ∉ visited)) (l := List.range size)
  simpa [Nfa.unvisited] using this

theorem Nfa.unvisited_mono (size : Nat) {V V' : List Nat} (h : ∀ v ∈ V, v ∈ V') :
    Nfa.unvisited size V' ≤ Nfa.unvisited size V := by
  apply Nfa.countP_mono
  intro x hx
  simp only [decide_eq_true_eq] at hx ⊢
  exact fun hv => hx (h x hv)

theorem Nfa.unvisited_mark (size : Nat) (V : List Nat) {x : Nat} (hx : x < size)
    (hxV : x ∉ V) : Nfa.unvisited size (x :: V) < Nfa.unvisited size V := by
  apply Nfa.countP_lt (y := x)
  · intro i hi
    simp only [decide_eq_true_eq, List.mem_cons, not_or] at hi ⊢
    exact hi.2
  · simpa using hxV
  · simp
  · simpa using hx

/-! ## 閉包の正しさ -/

/-- 閉包の結果の性質。訪れた状態は増え、`x` は訪れ、新しく訪れた状態の空遷移の行き先も訪れ、
新しく訪れた状態は `x` から空遷移で着き、`out` は訪れた状態のうち文字の集まりと受理の命令である。 -/
def Nfa.ClosureSpec (P : Array Nfa.Inst) (x : Nat) (V : List Nat) (r : List Nat × List Nat) :
    Prop :=
  (∀ v ∈ V, v ∈ r.1) ∧ (x < P.size → x ∈ r.1) ∧ (∀ v ∈ r.1, v < P.size) ∧
    (∀ v ∈ r.1, v ∉ V → (∀ q, Nfa.EpsStep P v q → q < P.size → q ∈ r.1) ∧ Nfa.Eps P x v) ∧
    (∀ q, q ∈ r.2 ↔ q ∈ r.1 ∧ Nfa.Terminal P q)

theorem Nfa.closure_spec (P : Array Nfa.Inst) :
    ∀ fuel x (V O : List Nat), Nfa.unvisited P.size V < fuel → (∀ v ∈ V, v < P.size) →
      (∀ q, q ∈ O ↔ q ∈ V ∧ Nfa.Terminal P q) →
      Nfa.ClosureSpec P x V (Nfa.closure P fuel x (V, O))
  | 0, x, V, O, hfuel, _, _ => by omega
  | fuel + 1, x, V, O, hfuel, hV, hO => by
    simp only [Nfa.closure]
    by_cases hx : x < P.size ∧ x ∉ V
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
      have hxlt := hx.1
      have hmark := Nfa.unvisited_mark P.size V hx.1 hx.2
      have hsome : ∃ i, P[x]? = some i := ⟨P[x], Array.getElem?_eq_getElem hxlt⟩
      rcases hsome with ⟨i, hi⟩
      rw [hi]
      cases i with
      | split a b =>
        simp only
        have hV1 : ∀ v ∈ x :: V, v < P.size := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hxlt
          · exact hV v hv
        have hO1 : ∀ q, q ∈ O ↔ q ∈ x :: V ∧ Nfa.Terminal P q := by
          intro q
          rw [hO q]
          constructor
          · rintro ⟨hq, ht⟩; exact ⟨List.mem_cons_of_mem _ hq, ht⟩
          · rintro ⟨hq, ht⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · rcases ht with ht | ⟨_, _, ht⟩ <;> rw [hi] at ht <;> cases ht
            · exact ⟨hq, ht⟩
        have h1 := Nfa.closure_spec P fuel a (x :: V) O (by omega) hV1 hO1
        generalize Nfa.closure P fuel a (x :: V, O) = r1 at h1 ⊢
        rcases r1 with ⟨V1, O1⟩
        rcases h1 with ⟨h1sub, h1a, h1lt, h1new, h1out⟩
        simp only at h1sub h1a h1lt h1new h1out ⊢
        have hU1 : Nfa.unvisited P.size V1 < fuel := by
          have := Nfa.unvisited_mono P.size h1sub
          omega
        have h2 := Nfa.closure_spec P fuel b V1 O1 hU1 h1lt h1out
        generalize Nfa.closure P fuel b (V1, O1) = r2 at h2 ⊢
        rcases r2 with ⟨V2, O2⟩
        rcases h2 with ⟨h2sub, h2b, h2lt, h2new, h2out⟩
        simp only at h2sub h2b h2lt h2new h2out ⊢
        refine ⟨fun v hv => h2sub v (h1sub v (List.mem_cons_of_mem _ hv)),
          fun _ => h2sub x (h1sub x (List.mem_cons_self ..)), h2lt, ?_, h2out⟩
        intro v hv hvV
        by_cases hv1 : v ∈ V1
        · by_cases hvx : v = x
          · subst hvx
            refine ⟨?_, .refl _⟩
            intro q hq hqlt
            rcases hq with ⟨a', b', hab, hq⟩
            rw [hi] at hab
            cases hab
            rcases hq with rfl | rfl
            · exact h2sub _ (h1a hqlt)
            · exact h2b hqlt
          · have hvV1 : v ∉ x :: V := by
              simp only [List.mem_cons, not_or]; exact ⟨hvx, hvV⟩
            rcases h1new v hv1 hvV1 with ⟨hcl, heps⟩
            exact ⟨fun q hq hqlt => h2sub q (hcl q hq hqlt),
              .step ⟨a, b, hi, Or.inl rfl⟩ heps⟩
        · rcases h2new v hv hv1 with ⟨hcl, heps⟩
          exact ⟨hcl, .step ⟨a, b, hi, Or.inr rfl⟩ heps⟩
      | cls rs nx =>
        simp only
        have hterm : Nfa.Terminal P x := Or.inr ⟨rs, nx, hi⟩
        refine ⟨fun v hv => List.mem_cons_of_mem _ hv, fun _ => List.mem_cons_self .., ?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hxlt
          · exact hV v hv
        · intro v hv hvV
          rcases List.mem_cons.mp hv with rfl | hv
          · refine ⟨?_, .refl _⟩
            intro q hq _
            rcases hq with ⟨a, b, hab, _⟩
            rw [hi] at hab; cases hab
          · exact absurd hv hvV
        · intro q
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
          rw [hO q]
          constructor
          · rintro (⟨hq, ht⟩ | rfl)
            · exact ⟨Or.inr hq, ht⟩
            · exact ⟨Or.inl rfl, hterm⟩
          · rintro ⟨rfl | hq, ht⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨hq, ht⟩
      | accept =>
        simp only
        have hterm : Nfa.Terminal P x := Or.inl hi
        refine ⟨fun v hv => List.mem_cons_of_mem _ hv, fun _ => List.mem_cons_self .., ?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hxlt
          · exact hV v hv
        · intro v hv hvV
          rcases List.mem_cons.mp hv with rfl | hv
          · refine ⟨?_, .refl _⟩
            intro q hq _
            rcases hq with ⟨a, b, hab, _⟩
            rw [hi] at hab; cases hab
          · exact absurd hv hvV
        · intro q
          simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
          rw [hO q]
          constructor
          · rintro (⟨hq, ht⟩ | rfl)
            · exact ⟨Or.inr hq, ht⟩
            · exact ⟨Or.inl rfl, hterm⟩
          · rintro ⟨rfl | hq, ht⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨hq, ht⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
      refine ⟨fun v hv => hv, ?_, hV, fun v hv hvV => absurd hv hvV, hO⟩
      intro hxlt
      show x ∈ V
      exact Decidable.byContradiction fun hxV => hx ⟨hxlt, hxV⟩

/-! ## 一文字の進みの正しさ -/

/-- 状態の列 `S` の文字の集まりの命令のうち、文字 `c` を読めるものの行き先。 -/
def Nfa.Targets (P : Array Nfa.Inst) (S : List Nat) (c : Char) (t : Nat) : Prop :=
  ∃ s ∈ S, ∃ rs, P[s]? = some (.cls rs t) ∧ Regex.inRanges rs c = true

theorem Nfa.stepFrom_spec (nfa : Nfa) (c : Char) :
    ∀ (S V O : List Nat), (∀ v ∈ V, v < nfa.insts.size) →
      (∀ q, q ∈ O ↔ q ∈ V ∧ Nfa.Terminal nfa.insts q) →
      let r := Nfa.stepFrom nfa c S (V, O)
      (∀ v ∈ V, v ∈ r.1) ∧ (∀ v ∈ r.1, v < nfa.insts.size) ∧
        (∀ t, Nfa.Targets nfa.insts S c t → t < nfa.insts.size → t ∈ r.1) ∧
        (∀ v ∈ r.1, v ∉ V → (∀ q, Nfa.EpsStep nfa.insts v q → q < nfa.insts.size → q ∈ r.1) ∧
          ∃ t, Nfa.Targets nfa.insts S c t ∧ Nfa.Eps nfa.insts t v) ∧
        (∀ q, q ∈ r.2 ↔ q ∈ r.1 ∧ Nfa.Terminal nfa.insts q)
  | [], V, O, hV, hO => by
    simp only [Nfa.stepFrom]
    refine ⟨fun v hv => hv, hV, ?_, fun v hv hvV => absurd hv hvV, hO⟩
    rintro t ⟨s, hs, _⟩
    cases hs
  | s :: S, V, O, hV, hO => by
    simp only [Nfa.stepFrom]
    -- 次の状態を処理した後の性質を、残りの列へ渡す。
    have hrest : ∀ V1 O1, (∀ v ∈ V, v ∈ V1) → (∀ v ∈ V1, v < nfa.insts.size) →
        (∀ q, q ∈ O1 ↔ q ∈ V1 ∧ Nfa.Terminal nfa.insts q) →
        (∀ t, Nfa.Targets nfa.insts [s] c t → t < nfa.insts.size → t ∈ V1) →
        (∀ v ∈ V1, v ∉ V → (∀ q, Nfa.EpsStep nfa.insts v q → q < nfa.insts.size → q ∈ V1) ∧
          ∃ t, Nfa.Targets nfa.insts [s] c t ∧ Nfa.Eps nfa.insts t v) →
        let r := Nfa.stepFrom nfa c S (V1, O1)
        (∀ v ∈ V, v ∈ r.1) ∧ (∀ v ∈ r.1, v < nfa.insts.size) ∧
          (∀ t, Nfa.Targets nfa.insts (s :: S) c t → t < nfa.insts.size → t ∈ r.1) ∧
          (∀ v ∈ r.1, v ∉ V →
            (∀ q, Nfa.EpsStep nfa.insts v q → q < nfa.insts.size → q ∈ r.1) ∧
            ∃ t, Nfa.Targets nfa.insts (s :: S) c t ∧ Nfa.Eps nfa.insts t v) ∧
          (∀ q, q ∈ r.2 ↔ q ∈ r.1 ∧ Nfa.Terminal nfa.insts q) := by
      intro V1 O1 hsub hV1 hO1 htg hnew
      have ih := Nfa.stepFrom_spec nfa c S V1 O1 hV1 hO1
      generalize Nfa.stepFrom nfa c S (V1, O1) = r at ih ⊢
      rcases r with ⟨V2, O2⟩
      rcases ih with ⟨isub, ilt, itg, inew, iout⟩
      simp only at isub ilt itg inew iout ⊢
      refine ⟨fun v hv => isub v (hsub v hv), ilt, ?_, ?_, iout⟩
      · rintro t ⟨s', hs', rs, hcls, hc⟩ htlt
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact isub t (htg t ⟨s', by simp, rs, hcls, hc⟩ htlt)
        · exact itg t ⟨s', hs', rs, hcls, hc⟩ htlt
      · intro v hv hvV
        by_cases hv1 : v ∈ V1
        · rcases hnew v hv1 hvV with ⟨hcl, t, ⟨s', hs', rs, hcls, hc⟩, heps⟩
          refine ⟨fun q hq hqlt => isub q (hcl q hq hqlt), t, ⟨s', ?_, rs, hcls, hc⟩, heps⟩
          simp only [List.mem_singleton] at hs'
          subst hs'
          simp
        · rcases inew v hv hv1 with ⟨hcl, t, ⟨s', hs', rs, hcls, hc⟩, heps⟩
          exact ⟨hcl, t, ⟨s', List.mem_cons_of_mem _ hs', rs, hcls, hc⟩, heps⟩
    -- 一つ目の状態で場合を分ける。
    have hnone : (∀ t, ¬ Nfa.Targets nfa.insts [s] c t) →
        let r := Nfa.stepFrom nfa c S (V, O)
        (∀ v ∈ V, v ∈ r.1) ∧ (∀ v ∈ r.1, v < nfa.insts.size) ∧
          (∀ t, Nfa.Targets nfa.insts (s :: S) c t → t < nfa.insts.size → t ∈ r.1) ∧
          (∀ v ∈ r.1, v ∉ V →
            (∀ q, Nfa.EpsStep nfa.insts v q → q < nfa.insts.size → q ∈ r.1) ∧
            ∃ t, Nfa.Targets nfa.insts (s :: S) c t ∧ Nfa.Eps nfa.insts t v) ∧
          (∀ q, q ∈ r.2 ↔ q ∈ r.1 ∧ Nfa.Terminal nfa.insts q) := by
      intro hnt
      exact hrest V O (fun v hv => hv) hV hO (fun t ht => absurd ht (hnt t))
        (fun v hv hvV => absurd hv hvV)
    split
    · rename_i rs nx hcls
      split
      · rename_i hc
        have hcl := Nfa.closure_spec nfa.insts nfa.fuel nx V O
          (by have := Nfa.unvisited_le nfa.insts.size V; simp only [Nfa.fuel]; omega) hV hO
        generalize Nfa.closure nfa.insts nfa.fuel nx (V, O) = r1 at hcl ⊢
        rcases r1 with ⟨V1, O1⟩
        rcases hcl with ⟨csub, cnx, clt, cnew, cout⟩
        simp only at csub cnx clt cnew cout ⊢
        refine hrest V1 O1 csub clt cout ?_ ?_
        · rintro t ⟨s', hs', rs', hcls', _⟩ htlt
          simp only [List.mem_singleton] at hs'
          subst hs'
          rw [hcls] at hcls'
          cases hcls'
          exact cnx htlt
        · intro v hv hvV
          rcases cnew v hv hvV with ⟨hcl', heps⟩
          exact ⟨hcl', nx, ⟨s, by simp, rs, hcls, hc⟩, heps⟩
      · rename_i hc
        apply hnone
        rintro t ⟨s', hs', rs', hcls', hc'⟩
        simp only [List.mem_singleton] at hs'
        subst hs'
        rw [hcls] at hcls'
        cases hcls'
        simp_all
    · rename_i hnotcls
      apply hnone
      rintro t ⟨s', hs', rs', hcls', _⟩
      simp only [List.mem_singleton] at hs'
      subst hs'
      exact hnotcls rs' t hcls'

theorem Nfa.eps_closed {P : Array Nfa.Inst} {V : List Nat}
    (hcl : ∀ v ∈ V, ∀ q, Nfa.EpsStep P v q → q < P.size → q ∈ V) :
    ∀ p q, Nfa.Eps P p q → Nfa.Terminal P q → p ∈ V → q ∈ V := by
  intro p q h
  induction h with
  | refl => exact fun _ h => h
  | step hs hrest ih =>
    intro ht hpV
    exact ih ht (hcl _ hpV _ hs (Nfa.eps_lt hrest ht))

/-- 一文字の進みの後の状態の列は、行き先から空遷移で着く文字の集まりと受理の命令である。 -/
theorem Nfa.mem_step_iff (nfa : Nfa) (S : List Nat) (c : Char) (q : Nat) :
    q ∈ Nfa.step nfa S c ↔
      Nfa.Terminal nfa.insts q ∧ ∃ t, Nfa.Targets nfa.insts S c t ∧ Nfa.Eps nfa.insts t q := by
  have h := Nfa.stepFrom_spec nfa c S [] [] (fun v hv => by cases hv) (fun q => by simp)
  simp only [Nfa.step]
  generalize Nfa.stepFrom nfa c S ([], []) = r at h ⊢
  rcases r with ⟨V, O⟩
  rcases h with ⟨_, hlt, htg, hnew, hout⟩
  simp only at hlt htg hnew hout ⊢
  rw [hout q]
  constructor
  · rintro ⟨hq, ht⟩
    exact ⟨ht, (hnew q hq (by simp)).2⟩
  · rintro ⟨ht, t, htg', heps⟩
    refine ⟨?_, ht⟩
    -- 行き先から空遷移で辿った状態は全て訪れている。
    have hclosed := Nfa.eps_closed (V := V) (fun v hv => (hnew v hv (by simp)).1)
    exact hclosed _ _ heps ht (htg t htg' (Nfa.eps_lt heps ht))

/-- 最初の状態の列は、入口から空遷移で着く文字の集まりと受理の命令である。 -/
theorem Nfa.mem_startStates_iff (nfa : Nfa) (q : Nat) :
    q ∈ nfa.startStates ↔ Nfa.Terminal nfa.insts q ∧ Nfa.Eps nfa.insts nfa.start q := by
  have h := Nfa.closure_spec nfa.insts nfa.fuel nfa.start [] []
    (by have := Nfa.unvisited_le nfa.insts.size []; simp only [Nfa.fuel]; omega)
    (fun v hv => by cases hv) (fun q => by simp)
  simp only [Nfa.startStates]
  generalize Nfa.closure nfa.insts nfa.fuel nfa.start ([], []) = r at h ⊢
  rcases r with ⟨V, O⟩
  rcases h with ⟨_, hstart, hlt, hnew, hout⟩
  simp only at hstart hlt hnew hout ⊢
  rw [hout q]
  constructor
  · rintro ⟨hq, ht⟩
    exact ⟨ht, (hnew q hq (by simp)).2⟩
  · rintro ⟨ht, heps⟩
    refine ⟨?_, ht⟩
    have hclosed := Nfa.eps_closed (V := V) (fun v hv => (hnew v hv (by simp)).1)
    exact hclosed _ _ heps ht (hstart (Nfa.eps_lt heps ht))

/-! ## 実行の正しさ -/

theorem Nfa.accepts_iff (nfa : Nfa) (S : List Nat) :
    nfa.accepts S = true ↔ ∃ q ∈ S, nfa.insts[q]? = some .accept := by
  simp only [Nfa.accepts, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, ?_⟩
    split at h
    · assumption
    · cases h
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, by rw [h]⟩

theorem Nfa.run_iff (nfa : Nfa) :
    ∀ (w : List Char) (S : List Nat), (∀ q ∈ S, Nfa.Terminal nfa.insts q) →
      (nfa.accepts (nfa.run S w) = true ↔ ∃ q ∈ S, Nfa.TermPath nfa.insts q w)
  | [], S, _ => by
    simp only [Nfa.run]
    rw [Nfa.accepts_iff]
    constructor
    · rintro ⟨q, hq, h⟩
      exact ⟨q, hq, Or.inl ⟨h, rfl⟩⟩
    · rintro ⟨q, hq, ⟨h, _⟩ | ⟨_, _, _, _, _, h, _⟩⟩
      · exact ⟨q, hq, h⟩
      · cases h
  | c :: cs, S, hS => by
    simp only [Nfa.run]
    by_cases hempty : S.isEmpty = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hempty)]
      have hS0 : S = [] := List.isEmpty_iff.mp hempty
      subst hS0
      simp [Nfa.accepts]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hempty)]
      have hstep : ∀ q ∈ Nfa.step nfa S c, Nfa.Terminal nfa.insts q :=
        fun q hq => ((Nfa.mem_step_iff nfa S c q).mp hq).1
      rw [Nfa.run_iff nfa cs (Nfa.step nfa S c) hstep]
      constructor
      · rintro ⟨q, hq, hpath⟩
        rcases (Nfa.mem_step_iff nfa S c q).mp hq with ⟨_, t, ⟨s, hs, rs, hcls, hc⟩, heps⟩
        exact ⟨s, hs, Or.inr ⟨rs, t, c, cs, hcls, rfl, hc,
          Nfa.eps_reach heps (Nfa.termPath_reach hpath)⟩⟩
      · rintro ⟨s, hs, ⟨h, hw⟩ | ⟨rs, nx, c', w', hcls, hw, hc, hr⟩⟩
        · cases hw
        · simp only [List.cons.injEq] at hw
          rcases hw with ⟨rfl, rfl⟩
          rcases (Nfa.reach_iff _ _ _).mp hr with ⟨q, heps, hpath⟩
          exact ⟨q, (Nfa.mem_step_iff nfa S c q).mpr
            ⟨Nfa.termPath_terminal hpath, nx, ⟨s, hs, rs, hcls, hc⟩, heps⟩, hpath⟩

/-- 状態の集まりを一文字ずつ進める実行は、入口からの道があるときに限って受理する。 -/
theorem Nfa.matchesList_iff (nfa : Nfa) (w : List Char) :
    nfa.matchesList w = true ↔ Nfa.Reach nfa.insts nfa.start w := by
  simp only [Nfa.matchesList]
  rw [Nfa.run_iff nfa w nfa.startStates
    (fun q hq => ((Nfa.mem_startStates_iff nfa q).mp hq).1), Nfa.reach_iff]
  constructor
  · rintro ⟨q, hq, hpath⟩
    exact ⟨q, ((Nfa.mem_startStates_iff nfa q).mp hq).2, hpath⟩
  · rintro ⟨q, heps, hpath⟩
    exact ⟨q, (Nfa.mem_startStates_iff nfa q).mpr ⟨Nfa.termPath_terminal hpath, heps⟩, hpath⟩

/-! ## 主な定理 -/

/-- 実行時の一致の NFA は、構文木の宣言的な意味と同じ言語を受理する。 -/
theorem Nfa.matchesList_compile_iff (r : Regex) (w : List Char) :
    (Nfa.compile r).matchesList w = true ↔ Regex.Matches r w := by
  rw [Nfa.matchesList_iff, Nfa.compile_reach_iff]

/-- 実行時の一致の NFA の値は、導関数の一致 `Regex.matchesString` の値と同じである。 -/
theorem Nfa.matches_compile (r : Regex) (s : String) :
    (Nfa.compile r).matches s = Regex.matchesString r s := by
  apply Bool.eq_iff_iff.mpr
  rw [Nfa.matches, Nfa.matchesList_compile_iff, Regex.matchesString_spec]

end Benitoite.Release.Refinement
