import Mathlib

/-!
# 多面体ごとの幅：線分の幅の和で書けるか

点集合 `S` の方向 `u` の幅は `max_{p ∈ S} ⟨u,p⟩ - min_{p ∈ S} ⟨u,p⟩`、線分 `[0,v]` の幅は `|⟨u,v⟩|`。
* 三角形の幅は 3 本の辺の幅の和の半分（`range3`）。
* 角柱の幅は底面の幅と高さの線分の幅の和（`prism_width`）。
* 正四面体（`tetra_not_segment_sum`）と三角両錐（`bipyr_not_segment_sum`）の幅は、
  線分の幅の非負結合では書けない（障害は Hlawka の不等式）。
-/

namespace DIMENTION.PolyWidth

/-- 3 点の幅は、3 本の辺の幅の和の半分。 -/
theorem range3 (a b c : ℝ) :
    max (max a b) c - min (min a b) c = (|a - b| + |b - c| + |c - a|) / 2 := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
  rcases le_total c a with h3 | h3 <;>
  rcases abs_cases (a - b) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  rcases abs_cases (b - c) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
  rcases abs_cases (c - a) with ⟨h6, _⟩ | ⟨h6, _⟩ <;>
  rw [h4, h5, h6] <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- 角柱 `S × {0, h}` の幅は、底面の幅 `W` と `h * |u 2|` の和（上界と、それに達する 2 点）。 -/
theorem prism_width (S : Set (Fin 2 → ℝ)) (W h : ℝ) (hh : 0 ≤ h) (u : Fin 3 → ℝ)
    (hW : ∀ p ∈ S, ∀ q ∈ S, u 0 * (p 0 - q 0) + u 1 * (p 1 - q 1) ≤ W)
    (hE : ∃ p ∈ S, ∃ q ∈ S, u 0 * (p 0 - q 0) + u 1 * (p 1 - q 1) = W) :
    (∀ p ∈ S, ∀ q ∈ S, ∀ s ∈ ({0, h} : Set ℝ), ∀ t ∈ ({0, h} : Set ℝ),
      u 0 * (p 0 - q 0) + u 1 * (p 1 - q 1) + u 2 * (s - t) ≤ W + h * |u 2|) ∧
    ∃ p ∈ S, ∃ q ∈ S, ∃ s ∈ ({0, h} : Set ℝ), ∃ t ∈ ({0, h} : Set ℝ),
      u 0 * (p 0 - q 0) + u 1 * (p 1 - q 1) + u 2 * (s - t) = W + h * |u 2| := by
  constructor
  · intro p hp q hq s hs t ht
    have h0 := hW p hp q hq
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (u 2)) hh
    have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (u 2)) hh
    have h3 := mul_nonneg hh (abs_nonneg (u 2))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith
  · obtain ⟨p, hp, q, hq, h0⟩ := hE
    rcases abs_cases (u 2) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨p, hp, q, hq, h, by simp, 0, by simp, by rw [h0, h1]; ring⟩
    · exact ⟨p, hp, q, hq, 0, by simp, h, by simp, by rw [h0, h1]; ring⟩

/-- 実数の Hlawka の不等式（`CubicWidth.lean` の `hlawka_abs` の写し）。 -/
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

/-- 線分の幅の非負結合は Hlawka の不等式を満たす（`CubicWidth.lean` の同名の補題の写し）。 -/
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

/-- 正四面体の頂点 `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` の方向 `u` の幅。 -/
noncomputable def T (u : Fin 3 → ℝ) : ℝ :=
  max (max (max (u 0 + u 1 + u 2) (u 0 - u 1 - u 2)) (-u 0 + u 1 - u 2)) (-u 0 - u 1 + u 2)
  - min (min (min (u 0 + u 1 + u 2) (u 0 - u 1 - u 2)) (-u 0 + u 1 - u 2)) (-u 0 - u 1 + u 2)

/-- 三角両錐の頂点 `(0,0,1), (0,0,-1), (1,0,0), (0,1,0), (-1,-1,0)` の方向 `u` の幅。 -/
noncomputable def B (u : Fin 3 → ℝ) : ℝ :=
  max (max (max (max (u 2) (-u 2)) (u 0)) (u 1)) (-u 0 - u 1)
  - min (min (min (min (u 2) (-u 2)) (u 0)) (u 1)) (-u 0 - u 1)

/-- 正四面体の幅は、線分の幅の非負結合では書けない。
`x, y, z = e₀, e₁, e₂` で Hlawka の不等式が `12 ≤ 10` になる。 -/
theorem tetra_not_segment_sum :
    ¬ ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → Fin 3 → ℝ), (∀ i, 0 ≤ c i) ∧
      ∀ u : Fin 3 → ℝ, T u = ∑ i, c i * |∑ j, u j * v i j| := by
  rintro ⟨n, c, v, hc, h⟩
  have H := segment_sum_hlawka c v hc ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]
  simp only [← h] at H
  have a : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have b : (![0, 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have d : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  simp only [T, Pi.add_apply, a, b, d] at H
  norm_num at H

/-- 三角両錐の幅は、線分の幅の非負結合では書けない。
`x, y, z = (1,1,0), (1,0,1), (0,1,1)` で Hlawka の不等式が破れる。 -/
theorem bipyr_not_segment_sum :
    ¬ ∃ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → Fin 3 → ℝ), (∀ i, 0 ≤ c i) ∧
      ∀ u : Fin 3 → ℝ, B u = ∑ i, c i * |∑ j, u j * v i j| := by
  rintro ⟨n, c, v, hc, h⟩
  have H := segment_sum_hlawka c v hc ![1, 1, 0] ![1, 0, 1] ![0, 1, 1]
  simp only [← h] at H
  have a : (![1, 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have b : (![1, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  have d : (![0, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  simp only [B, Pi.add_apply, a, b, d] at H
  norm_num at H

end DIMENTION.PolyWidth
