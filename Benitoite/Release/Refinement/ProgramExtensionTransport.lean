import Benitoite.Release.Refinement.ProgramExtensionTransportDecls
import Benitoite.Release.Refinement.ProgramExtensionTransportTyping
import Benitoite.Release.Refinement.ProgramExtensionTransportCompose


/-! # 旧宣言の移送の関係の下で、P の条件を P' へ移す

`Program.Extends P P'` の下で、型付けの規則の前提のうち P を読むもの（構成子の arity・kind・宣言の照合・部分型・
パターン・外部の宣言・節の署名）を P' へ移す（設計書 07-04「Correspondence with 01-12」）。lookup を正の形で読む前提は lookup の
保存で移り、同じ data 型の全構成子を読む前提（`Program.DataArity`・外部の受渡し型）は `consClosed` で移る。
変性の宣言は、P に宣言のある data 型では `dataInfo` で同じであり、宣言のない data 型では P の不変の列の比較
（正規形の等号）がどの変性の比較にも移る。 -/
