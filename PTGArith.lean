import Mathlib

/-!
# PTGArith：補題の証明に出る算術の部分（実数・自然数の初等不等式）

記号：e は辺の数、d は頂点数、b は切断の境界の下界、w = log q、ℓ = log R。
-/

namespace DIMENTION.PTGArith

/-- 1. 一項の値段の見積もり（辺の数と頂点数の関係は使わない）。 -/
theorem one_cut_saving (e w b ℓ : ℝ) (he : 0 < e) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (hℓ : ℓ < w * Real.sqrt b / 2) :
    let lam := Real.sqrt b / (4 * e)
    2 * e * w - lam * (w * Real.sqrt b - ℓ) + e * w * lam ^ 2
      ≤ 2 * e * w - w * b / (16 * e) := by
  intro lam
  have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hlam : 0 ≤ lam := by positivity
  have h1 : lam * (w * Real.sqrt b / 2) ≤ lam * (w * Real.sqrt b - ℓ) :=
    mul_le_mul_of_nonneg_left (by linarith) hlam
  have h2 : lam * (w * Real.sqrt b / 2) = w * b / (8 * e) := by
    simp only [lam]; generalize Real.sqrt b = s at hs ⊢; subst hs; field_simp; ring
  have h3 : e * w * lam ^ 2 = w * b / (16 * e) := by
    simp only [lam]; generalize Real.sqrt b = s at hs ⊢; subst hs; field_simp; ring
  have h4 : w * b / (8 * e) = 2 * (w * b / (16 * e)) := by field_simp; ring
  linarith

/-- 2. 罰金 K·d が節約の半分 wb/(32e) 以下になる条件。 -/
theorem penalty_threshold (c K d w b e : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hd : 1 ≤ d)
    (he : 0 < e) (hed : e ≤ c * d) (hb : 1 ≤ b) (hw : 32 * c * K * d ^ 2 ≤ w) :
    K * d ≤ w * b / (32 * e) := by
  rw [le_div_iff₀ (by positivity)]
  have hKd : 0 ≤ 32 * K * d := by positivity
  have h1 : 32 * K * d * e ≤ 32 * K * d * (c * d) := mul_le_mul_of_nonneg_left hed hKd
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  have h2 : w ≤ w * b := by nlinarith
  nlinarith

/-- 3. 1 と 2 を合わせた形：和の値段はグラフテンソルの値段 2ew に届かない。 -/
theorem contradiction_of_both (e w b ℓ H P : ℝ)
    (hH : H ≤ 2 * e * w - w * b / (16 * e)) (hP : P ≤ w * b / (32 * e))
    (hw : 0 < w) (hb : 0 < b) (he : 0 < e) :
    H + P < 2 * e * w := by
  have _ := ℓ
  have h0 : 0 < w * b / (32 * e) := by positivity
  have h1 : w * b / (16 * e) = 2 * (w * b / (32 * e)) := by field_simp; ring
  linarith

/-- 4. 立方格子の境界 ⌈3r²/16⌉ の平方根は (√3/4)·r 以上。 -/
theorem cubic_boundary_sqrt (r : ℕ) (hr : 1 ≤ r) :
    (Real.sqrt 3 / 4) * r ≤ Real.sqrt (⌈(3 * (r : ℝ) ^ 2 / 16)⌉₊ : ℝ) := by
  have _ := hr
  have hn : 0 ≤ (Real.sqrt 3 / 4) * r := by positivity
  have hsq : ((Real.sqrt 3 / 4) * r) ^ 2 = 3 * (r : ℝ) ^ 2 / 16 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  calc (Real.sqrt 3 / 4) * r = Real.sqrt (((Real.sqrt 3 / 4) * r) ^ 2) :=
        (Real.sqrt_sq hn).symm
    _ = Real.sqrt (3 * (r : ℝ) ^ 2 / 16) := by rw [hsq]
    _ ≤ Real.sqrt (⌈(3 * (r : ℝ) ^ 2 / 16)⌉₊ : ℝ) := Real.sqrt_le_sqrt (Nat.le_ceil _)

/-- 5. 正方格子の境界 ⌈r/3⌉ の平方根は √(r/3) 以上（比較用）。 -/
theorem square_boundary_sqrt (r : ℕ) (hr : 1 ≤ r) :
    Real.sqrt ((r : ℝ) / 3) ≤ Real.sqrt (⌈((r : ℝ) / 3)⌉₊ : ℝ) := by
  have _ := hr
  exact Real.sqrt_le_sqrt (Nat.le_ceil _)

/-- 6a. 立方格子の辺の数 3r²(r−1) は頂点数 r³ の 3 倍以下（自然数）。 -/
theorem cubic_edges_le (r : ℕ) (hr : 1 ≤ r) : 3 * r ^ 2 * (r - 1) ≤ 3 * r ^ 3 := by
  have _ := hr
  calc 3 * r ^ 2 * (r - 1) ≤ 3 * r ^ 2 * r := Nat.mul_le_mul_left _ (Nat.sub_le r 1)
    _ = 3 * r ^ 3 := by ring

/-- 6b. r ≥ 4 では辺の数が頂点数の 2 倍を超える（原典の仮定 e ≤ 2d が破れる）。 -/
theorem cubic_edges_gt_two (r : ℕ) (hr : 4 ≤ r) : 2 * r ^ 3 < 3 * r ^ 2 * (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hk : 4 + k - 1 = k + 3 := by omega
  rw [hk]
  have hp : 0 < (4 + k) ^ 2 := by positivity
  nlinarith

/-- 7. 頂点数を揃えたとき、立方格子の指数 d^{1/3} は正方格子の d^{1/4} 以上。 -/
theorem exponent_compare (d : ℝ) (hd : 1 ≤ d) : d ^ ((1:ℝ)/4) ≤ d ^ ((1:ℝ)/3) :=
  Real.rpow_le_rpow_of_exponent_le hd (by norm_num)

end DIMENTION.PTGArith
