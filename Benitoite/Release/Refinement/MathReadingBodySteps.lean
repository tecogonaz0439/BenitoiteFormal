import Benitoite.Release.Refinement.MathReadingBodyStepsCtx
import Benitoite.Release.Refinement.MathReadingBodyStepsBlock
import Benitoite.Release.Refinement.MathReadingBodyStepsCalls
import Benitoite.Release.Refinement.MathReadingBodyStepsFields
import Benitoite.Release.Refinement.MathReadingBodyStepsReflectCall
import Benitoite.Release.Refinement.MathReadingBodyStepsArity
import Benitoite.Release.Refinement.MathReadingBodyStepsArityAny
import Benitoite.Release.Refinement.MathReadingBodyStepsInduction
import Benitoite.Release.Refinement.MathReadingBodyStepsFrame
import Benitoite.Release.Refinement.MathReadingBodyStepsCallFacts
import Benitoite.Release.Refinement.MathReadingBodyStepsClassify
import Benitoite.Release.Refinement.MathReadingBodyStepsEntry
import Benitoite.Release.Refinement.MathReadingBodyStepsAccepted

/-! # 本体の帰納法の段（入口）

本体のブロックの言明を本体の構文の帰納法で示す段と、閉じた経路の本体の意味の定理（`Program.reflectDefs_bodyMeaning_of_accepted`
など）を読み込む入口である。中身は次のファイルに順に置く。

- `MathReadingBodyStepsCtx`: 文脈の前提と式の段
- `MathReadingBodyStepsBlock`: record の更新・照合・ブロックの段
- `MathReadingBodyStepsCalls`: 一つの引数の呼出しとパイプの段
- `MathReadingBodyStepsFields`: 欄の参照と全体の一致の段
- `MathReadingBodyStepsReflectCall`: `@reflect` の関数の呼出しの段
- `MathReadingBodyStepsArity`: 呼出しの位置の列を仮引数の数で決める段
- `MathReadingBodyStepsArityAny`: 位置の列と引数の数を限らない呼出しの段
- `MathReadingBodyStepsInduction`: 全ての段を束ねる帰納法
- `MathReadingBodyStepsFrame`: 関数ごとの分類の事実と入口の `Ok`
- `MathReadingBodyStepsCallFacts`: `@reflect` の関数の呼出しの事実の出どころ
- `MathReadingBodyStepsClassify`: `@reflect` の関数の分類の事実
- `MathReadingBodyStepsEntry`: 入口の文脈で段からブロックの言明を出す
- `MathReadingBodyStepsAccepted`: 実入口の検査の成功からの本体の意味

検査器の組 `ReflectChecker` について抽象した言明と段（`MathReadingCheckerSteps*`）は、この入口から読み込まない。 -/
