import Mathlib

/-!
# 四点不等式と箱の空間対角線

四点不等式 `Quad` だけから、箱の面に入らない 2 本の対角線の二乗和を抑える。
ユークリッド空間の箱では等号が成り立つ。
-/

namespace DIMENTION.CubeDiagonal

/-- 四点不等式：対角線の二乗和は四辺の二乗和以下。 -/
def Quad (X : Type*) [MetricSpace X] : Prop :=
  ∀ A B C D : X, dist A C ^ 2 + dist B D ^ 2 ≤
    dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2

/-- 二乗の中点不等式を満たす点がどの 2 点にもあれば、四点不等式が成り立つ。 -/
theorem quad_of_mid {X : Type*} [MetricSpace X]
    (hmid : ∀ x y : X, ∃ m : X, ∀ z : X,
      2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2) :
    Quad X := by
  intro A B C D
  obtain ⟨m, hm⟩ := hmid A C
  have hB := hm B
  have hD := hm D
  have ht : dist B D ≤ dist B m + dist D m := dist_triangle_right B D m
  have hs : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ht 2
  rw [dist_comm A B, dist_comm C D]
  nlinarith [sq_nonneg (dist B m - dist D m)]

/-- 面の中の距離だけから、箱の 2 本の空間対角線の二乗和を抑える。 -/
theorem space_diag_sum_le {X : Type*} [MetricSpace X] (hq : Quad X)
    (o p g z : X) (a b c : ℝ)
    (hop : dist o p ^ 2 = a ^ 2 + b ^ 2) (hpg : dist p g = c)
    (hgz : dist g z ^ 2 = a ^ 2 + b ^ 2) (hzo : dist z o = c) :
    dist o g ^ 2 + dist p z ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h := hq o p g z
  rw [hop, hpg, hgz, hzo] at h
  linarith

/-- 2 本の空間対角線が等しければ、それぞれが `a² + b² + c²` で抑えられる。 -/
theorem space_diag_eq_of_two {X : Type*} [MetricSpace X] (hq : Quad X)
    (o p g z : X) (a b c : ℝ)
    (hop : dist o p ^ 2 = a ^ 2 + b ^ 2) (hpg : dist p g = c)
    (hgz : dist g z ^ 2 = a ^ 2 + b ^ 2) (hzo : dist z o = c)
    (heq : dist o g = dist p z) :
    dist o g ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have h := space_diag_sum_le hq o p g z a b c hop hpg hgz hzo
  rw [← heq] at h
  linarith

/-- 実内積空間では四点不等式が成り立つ（差は `‖(A - B) + (C - D)‖²`）。 -/
theorem inner_quad (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Quad E := by
  intro A B C D
  have e1 : A - C = (A - B) + (B - C) := by abel
  have e2 : B - D = (B - C) + (C - D) := by abel
  have e3 : dist D A = ‖(A - B) + (B - C) + (C - D)‖ := by
    rw [dist_comm, dist_eq_norm]; congr 1; abel
  rw [e3, dist_eq_norm A C, dist_eq_norm B D, dist_eq_norm A B, dist_eq_norm B C,
    dist_eq_norm C D, e1, e2]
  generalize A - B = u
  generalize B - C = v
  generalize C - D = w
  have h := sq_nonneg ‖u + w‖
  rw [norm_add_sq_real] at h
  rw [norm_add_sq_real (u + v) w, norm_add_sq_real u v, norm_add_sq_real v w,
    inner_add_left]
  linarith

/-- ユークリッド空間では任意の次元で四点不等式が成り立つ。 -/
theorem euclid_quad (n : ℕ) : Quad (EuclideanSpace ℝ (Fin n)) :=
  inner_quad _

/-- ユークリッド空間の箱は `space_diag_sum_le` の仮定をすべて満たし、上界を等号で達成する。 -/
theorem euclid_box_diag (a b c : ℝ) (hc : 0 ≤ c) :
    let o : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let p : EuclideanSpace ℝ (Fin 3) := !₂[a, b, 0]
    let g : EuclideanSpace ℝ (Fin 3) := !₂[a, b, c]
    let z : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, c]
    dist o p ^ 2 = a ^ 2 + b ^ 2 ∧ dist p g = c ∧
      dist g z ^ 2 = a ^ 2 + b ^ 2 ∧ dist z o = c ∧
      dist o g ^ 2 + dist p z ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have key : ∀ x y : EuclideanSpace ℝ (Fin 3),
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  intro o p g z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key]; simp [o, p]
  · refine (pow_left_inj₀ dist_nonneg hc two_ne_zero).1 ?_
    rw [key]; simp [p, g]
  · rw [key]; simp [g, z]
  · refine (pow_left_inj₀ dist_nonneg hc two_ne_zero).1 ?_
    rw [key]; simp [z, o]
  · rw [key, key]; simp [o, p, g, z]; ring

end DIMENTION.CubeDiagonal
