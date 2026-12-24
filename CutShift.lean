import Mathlib

/-!
# しきい値のずれの積分

点の射影値 `y k` をしきい値 `s` で切った階段関数 `Σ c k·[y k ≤ s]` について、
しきい値を幅 `w` だけずらした増分の積分が `w * Σ c k` になることを示す。
-/

namespace DIMENTION.CutShift

open MeasureTheory

/-- 増分は区間 `[y - b, y + a)` の指示関数である。 -/
theorem step_eq_indicator (y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (fun s : ℝ => (if y ≤ s + b then (1:ℝ) else 0) - (if y ≤ s - a then (1:ℝ) else 0))
      = (Set.Ico (y - b) (y + a)).indicator (fun _ => (1:ℝ)) := by
  funext s
  by_cases h1 : y ≤ s + b
  · by_cases h2 : y ≤ s - a
    · have h : s ∉ Set.Ico (y - b) (y + a) := fun h => by linarith [h.2]
      simp [h1, h2, Set.indicator_of_notMem h]
    · have h : s ∈ Set.Ico (y - b) (y + a) := ⟨by linarith, by linarith [not_le.mp h2]⟩
      simp [h1, h2, Set.indicator_of_mem h]
  · have h2 : ¬ y ≤ s - a := fun h => h1 (by linarith)
    have h : s ∉ Set.Ico (y - b) (y + a) := fun h => h1 (by linarith [h.1])
    simp [h1, h2, Set.indicator_of_notMem h]

/-- 両側にずらした増分の可積分性（1 点）。 -/
theorem integrable_step (y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun s : ℝ =>
      (if y ≤ s + b then (1:ℝ) else 0) - (if y ≤ s - a then (1:ℝ) else 0)) volume := by
  rw [step_eq_indicator y a b ha hb, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

/-- 両側にずらした増分の積分（1 点）。 -/
theorem integral_step (y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ s : ℝ, ((if y ≤ s + b then (1:ℝ) else 0) - (if y ≤ s - a then (1:ℝ) else 0)) = a + b := by
  rw [step_eq_indicator y a b ha hb, integral_indicator measurableSet_Ico, setIntegral_const,
    measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

/-- 両側にずらした階段関数の増分の可積分性。 -/
theorem integrable_two_sided {n : ℕ} (y c : Fin n → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun s : ℝ => ∑ k, c k *
      ((if y k ≤ s + b then (1:ℝ) else 0) - (if y k ≤ s - a then (1:ℝ) else 0))) volume :=
  integrable_finsetSum _ fun k _ => (integrable_step (y k) a b ha hb).const_mul (c k)

/-- 上側へ `b`、下側へ `a` ずらすと、増分の積分には幅 `a + b` が掛かる。 -/
theorem shift_two_sided {n : ℕ} (y c : Fin n → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ s : ℝ, (∑ k, c k *
      ((if y k ≤ s + b then (1:ℝ) else 0) - (if y k ≤ s - a then (1:ℝ) else 0)))
      = (a + b) * ∑ k, c k := by
  rw [integral_finsetSum _ fun k _ => (integrable_step (y k) a b ha hb).const_mul (c k),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_step (y k) a b ha hb, mul_comm]

/-- 1 点のしきい値を `w` ずらした増分の積分は `w`。 -/
theorem shift_one (y w : ℝ) (hw : 0 ≤ w) :
    ∫ s : ℝ, ((if y ≤ s + w then (1:ℝ) else 0) - (if y ≤ s then (1:ℝ) else 0)) = w := by
  simpa only [sub_zero, zero_add] using integral_step y 0 w le_rfl hw

/-- `shift_sum` の被積分関数の可積分性。 -/
theorem integrable_shift_sum {n : ℕ} (y c : Fin n → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    Integrable (fun s : ℝ => ∑ k, c k *
      ((if y k ≤ s + w then (1:ℝ) else 0) - (if y k ≤ s then (1:ℝ) else 0))) volume := by
  simpa only [sub_zero] using integrable_two_sided y c 0 w le_rfl hw

/-- 階段関数のしきい値を `w` ずらした増分の積分は `w * Σ c k`。 -/
theorem shift_sum {n : ℕ} (y c : Fin n → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    ∫ s : ℝ, (∑ k, c k *
      ((if y k ≤ s + w then (1:ℝ) else 0) - (if y k ≤ s then (1:ℝ) else 0)))
      = w * ∑ k, c k := by
  simpa only [sub_zero, zero_add] using shift_two_sided y c 0 w le_rfl hw

end DIMENTION.CutShift
