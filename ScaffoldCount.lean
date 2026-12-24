import Mathlib

/-!
# d 次元の足場（scaffold）の数え上げ

出典：Adelic comparison for tensors and Hodge filtrations（openai/math、2026-12-11）
§A4（L919–969）・§A5（L1211–1224）・§A6（L1304–1321）。原典は単位正方形（d = 2）だけ。

原典の数え上げ（d = 2）：
* 格子線は横と縦で約 2J 本、各線の両端が保持点 B に繋がる（B に触れるラベルは O(J)）。
* タイルは約 J² 枚。§A6 で効くのは「捨てる項の対数ノルム −10J²n」と
  「境界の対数次元・精度 O(J)n」の比が J であること。

ここでは d 次元に置き換えて、その比が d 次元でも J であることを数え上げとして示す。

原典にない限定（私の置き換え）：
* 格子線は「方向 i と、i 以外の座標の値」の組として数える（(Fin J)^d の軸に平行な線）。
* 各線の端の 2 点だけを B に触れるラベルとする（原典の「両端の anchor」に当たる）。
* 値 H や CAT(0) の議論（Lemma Aplane・Asquare の d 次元版）はここでは扱わない。
-/

open Finset

namespace DIMENTION

/-- 方向 `i` の格子線：`i` 以外の座標の値を決めたもの。 -/
abbrev GridLine (J d : ℕ) := Σ _i : Fin d, ({j : Fin d // j ≠ _i} → Fin J)

/-- 格子線は `d·J^(d−1)` 本（d = 2 で原典の約 2J 本）。 -/
theorem card_gridLine (J d : ℕ) : Fintype.card (GridLine J d) = d * J ^ (d - 1) := by
  simp [GridLine, Fintype.card_sigma,Fintype.card_subtype_compl]

/-- B に触れるラベル（各線の両端）は `2d·J^(d−1)` 個（d = 2 で原典の O(J)）。 -/
theorem card_anchorLabels (J d : ℕ) :
    Fintype.card (GridLine J d × Fin 2) = 2 * d * J ^ (d - 1) := by
  rw [Fintype.card_prod, card_gridLine, Fintype.card_fin]
  ring

/-- 各線を `k` 個の区間に分けると、足場のラベルは `d·J^(d−1)·k` 個。
`k ≍ √J` なら `O(d·J^(d−1/2)) = o(J^d)`（d = 2 で原典の O(J^{3/2}) = o(J²)）。 -/
theorem card_scaffoldLabels (J d k : ℕ) :
    Fintype.card (GridLine J d × Fin k) = d * J ^ (d - 1) * k := by
  rw [Fintype.card_prod, card_gridLine, Fintype.card_fin]

/-- 尺度の分離（§A6 L1320 の d 次元版）：境界の量が `c·d·J^(d−1)` なら、
`J ≥ 100·c·d` のときタイル数 `J^d` はその 100 倍以上。比は d 次元でも `J`。 -/
theorem scale_separation (J d c : ℕ) (hd : 1 ≤ d) (hJ : 100 * c * d ≤ J) :
    100 * (c * d * J ^ (d - 1)) ≤ J ^ d := by
  have hpow : J ^ d = J * J ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hJ

end DIMENTION
