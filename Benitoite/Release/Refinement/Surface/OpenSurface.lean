import Benitoite.Release.Refinement.Surface.OpenSurfaceTyping
import Benitoite.Release.Refinement.Surface.OpenSurfaceRebuild


/-! # 範囲文脈を持つ表層の有限な型付け

既存の表層規則の構文と条件を保ち、注釈の範囲の深さを明示する。
許容と署名の構文形成だけは全具体化を検査する。部分型・効果の被覆・論理の含意・網羅性は、
元の開いた型と文脈に対する条件であり、全具体化の核の本体の型付けを前提にはしない。
-/
