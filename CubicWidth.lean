import Mathlib

/-!
# 幅が線分の幅の和で書けるか：平面と立体の違い

点集合 `S` の方向 `u` の幅は `max_{p,q ∈ S} ⟨u, p - q⟩`、線分 `[0,v]` の幅は `|⟨u,v⟩|`。
* 平面の十字 `{±e₁, ±e₂}` の幅は 2 本の線分の幅の和（`plane_max_abs`）。
* 立体の正八面体の 6 頂点 `{±e₀, ±e₁, ±e₂}` の幅は `2 max |u i|`（`octa_width`）で、
  線分の幅の非負結合では書けない（`octa_not_segment_sum`、障害は Hlawka の不等式）。
* 箱の幅はどの次元でも辺の幅の和（`box_width`）。
-/

namespace DIMENTION.CubicWidth

/-- 実数の Hlawka の不等式。 -/
theorem hlawka_abs (a b c : ℝ) :
    |a + b| + |b + c| + |c + a| ≤ |a| + |b| + |c| + |a + b + c| := by
  rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases c with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (a + b) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  rcases abs_cases (b + c) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
  rcases abs_cases (c + a) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
  rcases abs_cases (a + b + c) with ⟨h7, _⟩ | ⟨h7, _⟩ <;>
  linarith

/-- 平面の十字の幅（の半分）は 2 本の線分の幅の和で書ける。 -/
theorem plane_max_abs (x y : ℝ) : max |x| |y| = (|x + y| + |x - y|) / 2 := by
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (x + y) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (x - y) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  rcases max_cases |x| |y| with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
  linarith

/-- 標準基底 `e_i`。 -/
def e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- 正八面体の 6 頂点 `±e₀, ±e₁, ±e₂`。 -/
def octa : Set (Fin 3 → ℝ) := {e 0, -e 0, e 1, -e 1, e 2, -e 2}

lemma sum_mul_e (u : Fin 3 → ℝ) (i : Fin 3) : ∑ j, u j * e i j = u i := by
  simp [e, Pi.single_apply]

lemma e_mem (i : Fin 3) : e i ∈ octa ∧ -e i ∈ octa := by
  fin_cases i <;> simp [octa]

lemma mem_octa {p : Fin 3 → ℝ} (hp : p ∈ octa) : ∃ i, p = e i ∨ p = -e i := by
  simp only [octa, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h | h | h | h
  exacts [⟨0, .inl h⟩, ⟨0, .inr h⟩, ⟨1, .inl h⟩, ⟨1, .inr h⟩, ⟨2, .inl h⟩, ⟨2, .inr h⟩]

lemma abs_le_max3 (u : Fin 3 → ℝ) (i : Fin 3) : |u i| ≤ max (max |u 0| |u 1|) |u 2| := by
  fin_cases i <;> simp

lemma abs_inner_octa_le (u : Fin 3 → ℝ) {p : Fin 3 → ℝ} (hp : p ∈ octa) :
    |∑ i, u i * p i| ≤ max (max |u 0| |u 1|) |u 2| := by
  obtain ⟨i, rfl | rfl⟩ := mem_octa hp
  · rw [sum_mul_e]; exact abs_le_max3 u i
  · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, abs_neg]
    rw [sum_mul_e]; exact abs_le_max3 u i

lemma exists_octa_eq (u : Fin 3 → ℝ) (i : Fin 3) :
    ∃ p ∈ octa, ∃ q ∈ octa, ∑ j, u j * (p j - q j) = 2 * |u i| := by
  rcases abs_cases (u i) with ⟨h, _⟩ | ⟨h, _⟩
  · refine ⟨e i, (e_mem i).1, -e i, (e_mem i).2, ?_⟩
    simp only [mul_sub, Finset.sum_sub_distrib, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      sum_mul_e]
    linarith
  · refine ⟨-e i, (e_mem i).2, e i, (e_mem i).1, ?_⟩
    simp only [mul_sub, Finset.sum_sub_distrib, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      sum_mul_e]
    linarith

/-- 正八面体の 6 頂点の幅は `2 max(|u 0|, |u 1|, |u 2|)`（上界と、それに達する 2 点）。 -/
theorem octa_width (u : Fin 3 → ℝ) :
    (∀ p ∈ octa, ∀ q ∈ octa,
      ∑ i, u i * (p i - q i) ≤ 2 * max (max |u 0| |u 1|) |u 2|) ∧
    ∃ p ∈ octa, ∃ q ∈ octa,
      ∑ i, u i * (p i - q i) = 2 * max (max |u 0| |u 1|) |u 2| := by
  constructor
  · intro p hp q hq
    have h1 := (abs_le.mp (abs_inner_octa_le u hp)).2
    have h2 := (abs_le.mp (abs_inner_octa_le u hq)).1
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  · rcases max_choice (max |u 0| |u 1|) |u 2| with h | h
    · rcases max_choice |u 0| |u 1| with h' | h'
      · rw [h, h']; exact exists_octa_eq u 0
      · rw [h, h']; exact exists_octa_eq u 1
    · rw [h]; exact exists_octa_eq u 2

/-- 線分の幅の非負結合は Hlawka の不等式を満たす。 -/
lemma segment_sum_hlawka {n : ℕ} (c : Fin n → ℝ) (v : Fin n → Fin 3 → ℝ) (hc : ∀ i, 0 ≤ c i)
    (x y z : Fin 3 → ℝ) :
    (∑ i, c i * |∑ j, (x + y) j * v i j|) + (∑ i, c i * |∑ j, (y + z) j * v i j|)
        + (∑ i, c i * |∑ j, (z + x) j * v i j|) ≤
      (∑ i, c i * |∑ j, x j * v i j|) + (∑ i, c i * |∑ j, y j * v i j|)
        + (∑ i, c i * |∑ j, z j * v i j|) + ∑ i, c i * |∑ j, (x + y + z) j * v i j| := by
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hc i)
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact hlawka_abs _ _ _

/-- 正八面体の幅（の半分）は、線分の幅の非負結合では書けない。 -/
theorem octa_not_segment_sum :
    ¬ ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → Fin 3 → ℝ), (∀ i, 0 ≤ c i) ∧
      ∀ u : Fin 3 → ℝ, max (max |u 0| |u 1|) |u 2| = ∑ i, c i * |∑ j, u j * v i j| := by
  rintro ⟨n, c, v, hc, h⟩
  have H := segment_sum_hlawka c v hc ![1, 1, -1] ![1, -1, 1] ![-1, 1, 1]
  simp only [← h] at H
  have a : (![1, 1, -1] : Fin 3 → ℝ) 2 = -1 := rfl
  have b : (![1, -1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  have d : (![-1, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  simp only [Pi.add_apply, a, b, d] at H
  norm_num at H

/-- 箱の幅は `d` 本の辺の幅の和（上界と、それに達する箱の 2 点）。 -/
theorem box_width (d : ℕ) (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (u : Fin d → ℝ) :
    (∀ p ∈ {p : Fin d → ℝ | ∀ i, 0 ≤ p i ∧ p i ≤ a i},
      ∀ q ∈ {p : Fin d → ℝ | ∀ i, 0 ≤ p i ∧ p i ≤ a i},
        ∑ i, u i * (p i - q i) ≤ ∑ i, a i * |u i|) ∧
    ∃ p ∈ {p : Fin d → ℝ | ∀ i, 0 ≤ p i ∧ p i ≤ a i},
      ∃ q ∈ {p : Fin d → ℝ | ∀ i, 0 ≤ p i ∧ p i ≤ a i},
        ∑ i, u i * (p i - q i) = ∑ i, a i * |u i| := by
  constructor
  · intro p hp q hq
    refine Finset.sum_le_sum fun i _ => ?_
    have hpq : |p i - q i| ≤ a i :=
      abs_le.mpr ⟨by linarith [(hp i).1, (hq i).2], by linarith [(hp i).2, (hq i).1]⟩
    calc u i * (p i - q i) ≤ |u i * (p i - q i)| := le_abs_self _
      _ = |p i - q i| * |u i| := by rw [abs_mul, mul_comm]
      _ ≤ a i * |u i| := mul_le_mul_of_nonneg_right hpq (abs_nonneg _)
  · refine ⟨fun i => if 0 ≤ u i then a i else 0, fun i => ?_,
      fun i => if 0 ≤ u i then 0 else a i, fun i => ?_, Finset.sum_congr rfl fun i _ => ?_⟩
    · dsimp only; split_ifs <;> simp [ha i]
    · dsimp only; split_ifs <;> simp [ha i]
    · dsimp only
      split_ifs with hu
      · rw [abs_of_nonneg hu]; ring
      · rw [abs_of_neg (not_le.mp hu)]; ring

end DIMENTION.CubicWidth
