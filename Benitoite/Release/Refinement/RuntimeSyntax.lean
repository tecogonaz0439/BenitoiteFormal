import Benitoite.Release.Refinement.Capture
import Benitoite.Release.Refinement.BuilderExec
import Benitoite.Release.Refinement.Syntax

namespace Benitoite.Release.Refinement

inductive Frame where
  | letF (body : Closure)
  | mark
  | update (location : Nat)
  | release (resource : Val)
  | handleF (capture : Capture) (clauses : List Clause)
  | drop (continuation : Nat)
  | guardF (value : Val) (capture : Capture) (arms : List Arm) (next : Nat) (body : Closure)

abbrev Cont := List Frame

inductive Cell where
  | builder (contents : BuilderContents)
  | val (value : Val)
  | thunk (body : Closure)
  | done (value : Val)
  | cont (continuation : Cont)
  | used

abbrev Store := Nat → Option Cell

def Store.empty : Store := fun _ => none
def Store.set (μ : Store) (l : Nat) (c : Cell) : Store := fun l' => if l' = l then some c else μ l'

inductive State where
  | run (computation : Closure) (continuation : Cont) (store : Store)
  | matchRun (value : Val) (capture : Capture) (arms : List Arm) (next : Nat) (continuation : Cont) (store : Store)
  | error (errors : List ErrKind) (continuation : Cont) (store : Store)
  | exit (code : Int) (errors : List ErrKind) (continuation : Cont) (store : Store)

/-- 計算・継続・ストアと、プログラムの外部の資源表を組にした実行の構成。 -/
abbrev Config := State × ResourceState

/-- 構成のうち計算・継続・ストアを表す状態。 -/
def Config.state (c : Config) : State := c.1

/-- 構成の外部の資源表。 -/
def Config.resources (c : Config) : ResourceState := c.2

/-- 空の継続・ストア・資源表を持つ初期構成。 -/
def Config.initial (q : Closure) : Config := (.run q [] Store.empty, ResourceState.empty)

inductive Event where
  | io (name : PrimName) (arguments : List Val) (outcome : Outcome) (observed : List Scope.Domain.Target)
  | release (value : Val) (error : Option ErrKind)
  | pathBases (primitive : PrimName) (snapshot : PathEnv)

end Benitoite.Release.Refinement
