import Benitoite.Release.Refinement.MainProgressControl
import Benitoite.Release.Refinement.MainProgressOperations
import Benitoite.Release.Refinement.MainProgressApplications


/-! # 進行

設計書 01-12「Properties to verify」の性質 2 のうち進行を、篩付きの型の判断の状態の型付けについて示す。型が付いた状態は終端で
あるか遷移を持つ。継続の末尾の効果が組み込みの効果だけであることから、どの `handle` の枠も処理しない利用者の操作と
失敗は起きない。
-/
