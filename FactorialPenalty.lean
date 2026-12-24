import Mathlib

/-!
# 和の罰金を d! 個まで増やしても主の項に吸収される（数値の不等式だけ）

出典の文脈：Paths, trees and grids separate Valiant's hierarchy（openai/math、2026-11-24）
cuts.tex、Lemma "One cut per summand"（lem:single）の証明の後半、式 (ordinary)・(width-ball)。

原典の読み（Lean にしていない、私の読み）：
* 各和項 T は、端子 2e 点の配置で H(T) < 2ew − wb/(16e)（λ = √b/(4e) の選び方から）。
* L 個の和の罰金は δ(S)·log L（式 (ordinary)）。S は 2e 個の端子で単位球の中にあり、
  δ(S) ≤ C_δ·√log(2|S|) = C_δ·√log(4e)（式 (width-ball)。C_δ は原典では O の定数）。
* 罰金 ≤ wb/(32e) なら、和とその Zariski 閉包は H ≤ 2ew − wb/(32e) に入り、2ew と矛盾。
* 原典は L = 2^d。ここでは L = d! に替えたときの比較の数値の不等式だけを示す。

この file で Lean にしたもの：
* `log_factorial_le`：log (n!) ≤ n·log n。
* `factorial_penalty_le_main`：C ≥ 0、2 ≤ d、1 ≤ e ≤ 2d、1 ≤ b、d³ ≤ w、`W0 C` ≤ w なら
  C·√log(4e)·log(d!) ≤ w·b/(32e)。C は (width-ball) の定数の役。
* `exists_factorial_penalty_le_main`：上の w0 の存在形。

原典にない限定：
* δ(S)・価格 H・(ordinary)・(width-ball) 自体は形式化していない。罰金は
  「C·√log(4e)·log L」という式として与え、C が (width-ball) の定数であることは仮定（読み）。
* w0 は具体的な式 `W0 C` で与えるが、最良の値ではない（非常に大きい）。
* d は自然数で 2 ≤ d、e は自然数で 1 ≤ e ≤ 2d、b・w は実数。原典の b は整数だが、
  ここでは実数 b ≥ 1 で示す（より一般）。
-/

namespace DIMENTION

open Real

/-- log (n!) ≤ n·log n。 -/
theorem log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : ((n.factorial : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) := Real.log_le_log hpos h1
    _ = n * Real.log n := by push_cast; rw [Real.log_pow]

/-- y ≥ 1 なら √y ≤ y。 -/
private lemma sqrt_le_self_of_one_le {y : ℝ} (hy : 1 ≤ y) : √y ≤ y := by
  calc √y ≤ √(y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = y := Real.sqrt_sq (by linarith)

/-- x > 0 なら log x ≤ 4·√√x。 -/
private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * √(√x) := by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hss : 0 < √(√x) := Real.sqrt_pos.mpr hs
  have e1 : Real.log (√(√x)) = Real.log x / 4 := by
    rw [Real.log_sqrt hs.le, Real.log_sqrt hx.le]; ring
  have := Real.log_le_sub_one_of_pos hss
  linarith

/-- x > 0、log x ≥ 0 なら (log x)² ≤ 16·√x。 -/
private lemma log_sq_le {x : ℝ} (hx : 0 < x) (hl : 0 ≤ Real.log x) :
    Real.log x ^ 2 ≤ 16 * √x := by
  have h := log_le_four_sqrt_sqrt hx
  have hs : 0 ≤ √x := Real.sqrt_nonneg x
  calc Real.log x ^ 2 ≤ (4 * √(√x)) ^ 2 := pow_le_pow_left₀ hl h 2
    _ = 16 * √x := by rw [mul_pow, Real.sq_sqrt hs]; norm_num

/-- d ≥ 1 なら log (8d) ≥ 1。 -/
private lemma one_le_log_eight_mul {d : ℝ} (hd : 1 ≤ d) : 1 ≤ Real.log (8 * d) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- 比較に使う w0。K = 64C、D0 = 2048K² として 8K·D0⁴。 -/
noncomputable def W0 (C : ℝ) : ℝ := 8 * (64 * C) * (2048 * (64 * C) ^ 2) ^ 4

/-- 中心の評価：d ≥ 1、d³ ≤ w、W0 C ≤ w なら 64C·d²·log d·√log(8d) ≤ w。 -/
theorem key_bound {C d w : ℝ} (hC : 0 ≤ C) (hd : 1 ≤ d) (hw : d ^ 3 ≤ w) (hw0 : W0 C ≤ w) :
    64 * C * d ^ 2 * Real.log d * √(Real.log (8 * d)) ≤ w := by
  set K := 64 * C with hK
  have hK0 : 0 ≤ K := by positivity
  have hd0 : 0 < d := by linarith
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd
  have hl8 : 1 ≤ Real.log (8 * d) := one_le_log_eight_mul hd
  have hsq : √(Real.log (8 * d)) ≤ Real.log (8 * d) := sqrt_le_self_of_one_le hl8
  have hlogle : Real.log d ≤ Real.log (8 * d) := Real.log_le_log hd0 (by linarith)
  have hsq0 : 0 ≤ √(Real.log (8 * d)) := Real.sqrt_nonneg _
  by_cases hbig : 2048 * K ^ 2 ≤ d
  · -- 大きい d：K·log d·√log(8d) ≤ d
    have h8 : Real.log (8 * d) ^ 2 ≤ 16 * √(8 * d) := log_sq_le (by linarith) (by linarith)
    have hA : K * Real.log d * √(Real.log (8 * d)) ≤ 16 * K * √(8 * d) := by
      have : Real.log d * √(Real.log (8 * d)) ≤ Real.log (8 * d) ^ 2 := by
        rw [sq]; exact mul_le_mul hlogle hsq hsq0 (by linarith)
      calc K * Real.log d * √(Real.log (8 * d))
          = K * (Real.log d * √(Real.log (8 * d))) := by ring
        _ ≤ K * (16 * √(8 * d)) := mul_le_mul_of_nonneg_left (this.trans h8) hK0
        _ = 16 * K * √(8 * d) := by ring
    have hB : 16 * K * √(8 * d) ≤ d := by
      have hs0 : 0 ≤ √(8 * d) := Real.sqrt_nonneg _
      have hss : √(8 * d) ^ 2 = 8 * d := Real.sq_sqrt (by linarith)
      have hsqB : (16 * K * √(8 * d)) ^ 2 ≤ d ^ 2 := by
        have : (16 * K * √(8 * d)) ^ 2 = 2048 * K ^ 2 * d := by
          rw [mul_pow, hss]; ring
        rw [this]; nlinarith
      have hA0 : 0 ≤ 16 * K * √(8 * d) := by positivity
      nlinarith
    calc 64 * C * d ^ 2 * Real.log d * √(Real.log (8 * d))
        = d ^ 2 * (K * Real.log d * √(Real.log (8 * d))) := by rw [hK]; ring
      _ ≤ d ^ 2 * d := mul_le_mul_of_nonneg_left (hA.trans hB) (by positivity)
      _ = d ^ 3 := by ring
      _ ≤ w := hw
  · -- 小さい d：全体を 8K·D0⁴ で抑える
    replace hbig := not_le.mp hbig
    have hld : Real.log d ≤ d := by
      have := Real.log_le_sub_one_of_pos hd0; linarith
    have hl8d : Real.log (8 * d) ≤ 8 * d := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 * d by linarith); linarith
    have h4 : d ^ 4 ≤ (2048 * K ^ 2) ^ 4 := pow_le_pow_left₀ hd0.le hbig.le 4
    calc 64 * C * d ^ 2 * Real.log d * √(Real.log (8 * d))
        = K * d ^ 2 * (Real.log d * √(Real.log (8 * d))) := by rw [hK]; ring
      _ ≤ K * d ^ 2 * (d * (8 * d)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hld (hsq.trans hl8d) hsq0 (by linarith)
      _ = 8 * K * d ^ 4 := by ring
      _ ≤ 8 * K * (2048 * K ^ 2) ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = W0 C := by rw [W0]
      _ ≤ w := hw0

/-- 罰金 ≤ 主の項（L = d! の場合）。
C·√log(4e)·log(d!) ≤ w·b/(32e)。C は (width-ball) の定数の役（原典の読み）。 -/
theorem factorial_penalty_le_main {C b w : ℝ} {d e : ℕ} (hC : 0 ≤ C) (hd : 2 ≤ d)
    (he1 : 1 ≤ e) (he2 : e ≤ 2 * d) (hb : 1 ≤ b) (hw : (d : ℝ) ^ 3 ≤ w) (hw0 : W0 C ≤ w) :
    C * √(Real.log (4 * e)) * Real.log (d.factorial : ℝ) ≤ w * b / (32 * e) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he1R : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have he2R : (e : ℝ) ≤ 2 * d := by exact_mod_cast he2
  have hd0 : (0 : ℝ) < d := by linarith
  have hw0' : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hlf : 0 ≤ Real.log (d.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero d))
  -- 罰金 ≤ C·√log(8d)·d·log d
  have hP : C * √(Real.log (4 * e)) * Real.log (d.factorial : ℝ)
      ≤ C * √(Real.log (8 * d)) * (d * Real.log d) := by
    have h1 : √(Real.log (4 * e)) ≤ √(Real.log (8 * d)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) (log_factorial_le d) hlf
      (by positivity)
  -- 主の項 ≥ w/(64d)
  have hM : w / (64 * d) ≤ w * b / (32 * e) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : w * (32 * e) ≤ w * (64 * d) := mul_le_mul_of_nonneg_left (by linarith) hw0'.le
    have h2 : w * (64 * d) * 1 ≤ w * (64 * d) * b :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    calc w * (32 * e) ≤ w * (64 * d) * 1 := by linarith
      _ ≤ w * (64 * d) * b := h2
      _ = w * b * (64 * d) := by ring
  -- 64C·d²·log d·√log(8d) ≤ w
  have hK := key_bound hC (by linarith) hw hw0
  have hmid : C * √(Real.log (8 * d)) * (d * Real.log d) ≤ w / (64 * d) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- w0 の存在形：d ≤ w^{1/3}（d³ ≤ w）の範囲で、w が十分大きければ一様に成り立つ。 -/
theorem exists_factorial_penalty_le_main {C : ℝ} (hC : 0 ≤ C) :
    ∃ w0 : ℝ, ∀ (b w : ℝ) (d e : ℕ), 2 ≤ d → 1 ≤ e → e ≤ 2 * d → 1 ≤ b →
      (d : ℝ) ^ 3 ≤ w → w0 ≤ w →
      C * √(Real.log (4 * e)) * Real.log (d.factorial : ℝ) ≤ w * b / (32 * e) :=
  ⟨W0 C, fun _ _ _ _ hd he1 he2 hb hw hw0 =>
    factorial_penalty_le_main hC hd he1 he2 hb hw hw0⟩

end DIMENTION
