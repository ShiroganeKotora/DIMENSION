import Mathlib

/-!
# 箱の対角線の剛性の安定版（誤差つき）

`DIMENTION/CubeRigid.lean` の `diag_eq_of_two_sided` の誤差つき版。箱の座標での対応：
`o=(0,0,0)`、`s=(a,-b,0)`、`t=(-a,b,0)`、`p=(a,b,0)`、`g=(a,b,c)`、`h=(a,b,-c)`。
中点不等式は距離の二乗について線形なので、仮定の誤差 `ε` は結論に定数倍で伝わる。

既知との照合：`CubeRigid.lean` の `diag_le_of_two_sided`・`diag_sum_ge_of_mirror`・
`diag_eq_of_two_sided` は `ε = 0` の場合にあたる。
-/

namespace DIMENTION.CubeStability

/-- 中点不等式を満たす点（`DIMENTION/CubeRigid.lean` の `IsMid` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- 対角線の上からの評価の安定版。係数は `(2ε + ε/2) / 2 = 5/4 ε`。 -/
theorem diag_le_stable {X : Type*} [MetricSpace X] (o s t g : X) (a b c ε : ℝ)
    (hm : IsMid o s t)
    (hst : 4 * a ^ 2 + 4 * b ^ 2 - ε ≤ dist s t ^ 2)
    (hgs : dist g s ^ 2 ≤ 4 * b ^ 2 + c ^ 2 + ε)
    (hgt : dist g t ^ 2 ≤ 4 * a ^ 2 + c ^ 2 + ε) :
    dist g o ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + (5 / 4) * ε := by
  have h := hm g
  linarith

/-- 鏡像の対の対角線の和の下からの評価の安定版。係数は `2ε + ε/2 = 5/2 ε`。 -/
theorem diag_sum_ge_stable {X : Type*} [MetricSpace X] (o p g h : X) (a b c ε : ℝ)
    (hm : IsMid p g h)
    (hop : a ^ 2 + b ^ 2 - ε ≤ dist o p ^ 2)
    (hgh : 4 * c ^ 2 - ε ≤ dist g h ^ 2) :
    2 * (a ^ 2 + b ^ 2 + c ^ 2) - (5 / 2) * ε ≤ dist o g ^ 2 + dist o h ^ 2 := by
  have h' := hm o
  linarith

/-- 7 つの距離の二乗がユークリッドの値から `ε` 以内なら、対角線の二乗は `15/4 ε` 以内。 -/
theorem diag_stable {X : Type*} [MetricSpace X] (o s t p g h : X) (a b c ε : ℝ)
    (hε : 0 ≤ ε) (hmo : IsMid o s t) (hmp : IsMid p g h)
    (hst : |dist s t ^ 2 - (4 * a ^ 2 + 4 * b ^ 2)| ≤ ε)
    (hgs : |dist g s ^ 2 - (4 * b ^ 2 + c ^ 2)| ≤ ε)
    (hgt : |dist g t ^ 2 - (4 * a ^ 2 + c ^ 2)| ≤ ε)
    (hhs : |dist h s ^ 2 - (4 * b ^ 2 + c ^ 2)| ≤ ε)
    (hht : |dist h t ^ 2 - (4 * a ^ 2 + c ^ 2)| ≤ ε)
    (hop : |dist o p ^ 2 - (a ^ 2 + b ^ 2)| ≤ ε)
    (hgh : |dist g h ^ 2 - 4 * c ^ 2| ≤ ε) :
    |dist o g ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)| ≤ (15 / 4) * ε := by
  rw [abs_le] at hst hgs hgt hhs hht hop hgh
  have h1 := diag_le_stable o s t g a b c ε hmo
    (by linarith [hst.1]) (by linarith [hgs.2]) (by linarith [hgt.2])
  have h2 := diag_le_stable o s t h a b c ε hmo
    (by linarith [hst.1]) (by linarith [hhs.2]) (by linarith [hht.2])
  have h3 := diag_sum_ge_stable o p g h a b c ε hmp
    (by linarith [hop.1]) (by linarith [hgh.1])
  rw [dist_comm g o] at h1
  rw [dist_comm h o] at h2
  rw [abs_le]
  constructor <;> linarith

/-- 対角線の二乗がユークリッドの値より `δ` 以上短いなら、`ε < 4/15 δ` のどの `ε` についても、
7 つの距離の二乗のうち少なくとも一つはユークリッドの値から `ε` より大きくずれている。
（`δ > 0`・`ε ≥ 0` は証明に不要なので仮定しない。） -/
theorem defect_forces_face_error {X : Type*} [MetricSpace X] (o s t p g h : X)
    (a b c ε δ : ℝ) (hmo : IsMid o s t) (hmp : IsMid p g h)
    (hdef : dist o g ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 - δ)
    (hεδ : ε < (4 / 15) * δ) :
    ¬ (|dist s t ^ 2 - (4 * a ^ 2 + 4 * b ^ 2)| ≤ ε ∧
      |dist g s ^ 2 - (4 * b ^ 2 + c ^ 2)| ≤ ε ∧
      |dist g t ^ 2 - (4 * a ^ 2 + c ^ 2)| ≤ ε ∧
      |dist h s ^ 2 - (4 * b ^ 2 + c ^ 2)| ≤ ε ∧
      |dist h t ^ 2 - (4 * a ^ 2 + c ^ 2)| ≤ ε ∧
      |dist o p ^ 2 - (a ^ 2 + b ^ 2)| ≤ ε ∧
      |dist g h ^ 2 - 4 * c ^ 2| ≤ ε) := by
  rintro ⟨hst, hgs, hgt, hhs, hht, hop, hgh⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans hst
  have h := (abs_le.mp
    (diag_stable o s t p g h a b c ε hε hmo hmp hst hgs hgt hhs hht hop hgh)).1
  linarith

end DIMENTION.CubeStability
