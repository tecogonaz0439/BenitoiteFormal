import Benitoite.Release.Refinement.TypingShiftMaps
import Benitoite.Release.Refinement.TypingShiftJudgments
import Benitoite.Release.Refinement.TypingShiftConditions


/-!
# 型付きの値を束縛の下へ移す

改名は順序を保つ shiftIndex に限る。捕捉境界では継続の変数を隠す。
-/
