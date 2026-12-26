# 書式付き補間の独立交換入力

corpus 29、builtins と stdlib は table 10、網羅性は版8の入力である。`formalSuite batch5` は、ビルド済みの6つの入口の実行ファイルを使う。実行には `--rust-dir`（書き出しのディレクトリ）と `--work`（作業のディレクトリ）が必須であり、`--formal-root` は省略できる（省略時は解決した形式化の根を使う）。

29定義の期待コアと整形の七定数は、書式付き補間の契約に従い、処理系と Lean の変換から独立に手で記した（設計書 07-04「Exchange format for formatted interpolation」）。Rustの交換器・Leanの脱糖器・書式の符号化器からは生成していない。全14型、全種類、左右と中央の寄せ、符号、基数接頭辞、ゼロ埋め、幅1/65535、精度省略/0/28を含む。空の断片、連続する補間と全式評価後の変換、書式付きと書式なしのString、従来のconverted、空補間も比較する。網羅性の独立期待は各1件である。数の丸めと表示の幅の出力は検査しない。

書式は `formatted: {ty, spec}` として渡す。specのkind/align/sign/alternate/zero/width/precisionはすべて必須であり、width/precisionのnullだけが省略を表す。kindはdefault/d/b/o/x/X/f/s/c、alignはdefault/left/right/center、signはdefault/plusである。内部の引数列では精度省略を-1、幅省略を0にするが、表層の交換には省略を残す。

検証器は入力を変異させ、型不適合、不正指定、必須欄、個数、変換関数の直接性と型を照合する。組込みの署名は標準表から取得し、参照の鍵・種別・所有者が違う場合や入力に署名欄がある場合は拒否する。旧版、標準表の識別子違い、必須欄の欠落も同じ入力で確かめる。Rust の出力を照合するモードは、同じ5形式と固定した期待件数を読む。
