# DIMENSION

テンソルの漸近スペクトルに現れる距離と「共有ラベルの値段」を、Lean 4 と Mathlib で形式化したものです。

OpenAI が 2026 年に公開した手稿（*Euclidean geometry in the asymptotic spectrum of tensors* ほか）を読んで、そこに出てくる対象を自分で定義し直し、証明を付けています。手稿側の Lean コードは使っていません。どのファイルも `import Mathlib` だけで書かれています。

## 中身

大きく二つに分かれます。

### テンソルの値段

`TensorExtend.lean` が中心です。

- テンソル、制限、Kronecker 積、直和、spectral point の定義
- spectral point から決まる距離 d と値段 δ
- δ の 5 つの性質（単調性、劣モジュラ性、2 点で δ = d、3 点で 2δ ≤ 周長、d の対称性）。どの体のどの spectral point でも成り立ちます（`spectral_shared'`）
- 5 点の不等式（`spectral_five_point'`）
- 行列の掛け算の指数 ω との不等式：周長 ≤ ω·δ（`perimeter_le_omega_delta`）
- 実例としての切断ランクの点（`cutRankPoint`）

関連するファイル：

| ファイル | 内容 |
|---|---|
| `SharedWidth.lean` | Euclid 平面では平均の幅が 5 つの性質を満たす |
| `SharedUnique.lean` | 平面ではそれが唯一であること |
| `SharedCuts.lean` | 切断とその重ね合わせ、星型の木 |
| `OmegaBook.lean`, `BookShared.lean`, `BookFive.lean` | 「本」（足 3 本の星 × 直線）の上の δ と、そこから出る 3/√2 ≤ ω |

### 曲率の定理

`SpectralCurvature.lean` にあります。このファイルは上の内容も含めて 1 本にまとめたものです。

- どの spectral point についても、者を距離 d のまま等長に含む完備な距離空間 `M` で、中点不等式を満たすものがある（`spectral_curvature`）
- その帰結として、者 m が x と y の中点なら、どの者 z についても 2·d(z,m)² + d(x,y)²/2 ≤ d(z,x)² + d(z,y)²（`spectral_midpoint_sq`）

これで、下の距離空間の結果が spectral point の距離にも当てはまります。

### 距離空間

中点不等式（どの 2 点にも CAT(0) 型の中点がある、という条件。`HasMid`）だけを仮定して、立方格子や立方体 1 個の距離がどこまで決まるかを調べています。

| ファイル | 内容 |
|---|---|
| `LatticeRigid*.lean`, `RootLatticeRigid.lean` | 格子の剛性 |
| `LatticeMinimal.lean` | 剛性に必要な条件が落とせないこと（反例） |
| `Cube*.lean`, `Folded*.lean` | 立方体 1 個の対角線の範囲と、畳まれた立方体の例 |
| `GridIsoperimetric*.lean` | 格子の辺等周不等式 |

残りのファイルは、これらの補題や途中の計算です。

## 注意

- 格子の剛性、対角線の上下界、等周不等式は、古典的な定理（Bridson–Haefliger の平らな帯の定理、Berg–Nikolaev の四点不等式、Bollobás–Leader）から出る内容です。新しい結果ではなく、その形式化です。
- 「本」の距離を実現する spectral point があるかどうかは分かっていません。3/√2 ≤ ω は、それがある場合の話です。
- 曲率の定理の `M` は、もとの者に加えて、2 者の間に足した者とその極限を点として含みます。体と者の型は `Type` に固定しています。
- Lean で実例として持っている spectral point は切断ランクの点だけです。

## 使い方

Lake の設定は入れていません。Mathlib に依存する Lean プロジェクトにファイルを置けば、そのまま読み込めます。`sorry` は使っていません。

ファイルどうしは import し合っていません。そのため、同じ定義（`cutRankPoint` など）を複数のファイルがそれぞれ持っています。
