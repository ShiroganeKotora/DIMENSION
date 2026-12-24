import Mathlib

/-!
# 立方体の空間対角線の不足（蝶番の定理と、面だけ Euclid な 8 点の模型）

* A. 隣り合う 2 面（蝶番）が平らに開いていれば、空間対角線は Euclid の値以上になる。
* B. 6 面がすべて単位正方形の距離を持ち、四点不等式 `Quad` も満たすのに、
  空間対角線の二乗が 3 でなく 2 である 8 点の距離空間。

備考：B の模型は 8 点だけの有限距離空間で、測地的ではない。
-/

namespace DIMENTION.CubeDefect

universe u

/-- 四点不等式。`DIMENTION/CubeDiagonal.lean` の `Quad` の写し（import できないため書き写した）。 -/
def Quad (X : Type*) [MetricSpace X] : Prop :=
  ∀ A B C D : X, dist A C ^ 2 + dist B D ^ 2 ≤
    dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2

/-- `m` は `x, y` の、二乗の中点不等式を満たす点。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-! ## A. 蝶番の定理 -/

section Hinge
variable {X : Type*} [MetricSpace X]

/-- 頂点 `o` から向かいの辺の対の中心 `m` までの距離は Euclid の値以下。 -/
theorem hinge_le (o p q m : X) (a b c : ℝ) (hm : IsMid m p q)
    (hop : dist o p ^ 2 = a ^ 2 + b ^ 2) (hoq : dist o q ^ 2 = a ^ 2 + c ^ 2)
    (hpq : dist p q ^ 2 = b ^ 2 + c ^ 2) :
    dist o m ^ 2 ≤ a ^ 2 + (b ^ 2 + c ^ 2) / 4 := by
  have h := hm o
  rw [hop, hoq, hpq] at h
  linarith

/-- 空間対角線の、`dist o m` による下からの評価。 -/
theorem diag_ge_of_hinge (o e g m : X) (a b c : ℝ) (hm : IsMid m e g)
    (hoe : dist o e ^ 2 = a ^ 2) (heg : dist e g ^ 2 = b ^ 2 + c ^ 2) :
    2 * dist o m ^ 2 - a ^ 2 + (b ^ 2 + c ^ 2) / 2 ≤ dist o g ^ 2 := by
  have h := hm o
  rw [hoe, heg] at h
  linarith

/-- 蝶番が平ら（`dist o m` が Euclid の値）なら、空間対角線は Euclid の値以上。 -/
theorem diag_ge_of_flat_hinge (o e g m : X) (a b c : ℝ) (hm : IsMid m e g)
    (hoe : dist o e ^ 2 = a ^ 2) (heg : dist e g ^ 2 = b ^ 2 + c ^ 2)
    (hom : dist o m ^ 2 = a ^ 2 + (b ^ 2 + c ^ 2) / 4) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ dist o g ^ 2 := by
  have h := diag_ge_of_hinge o e g m a b c hm hoe heg
  rw [hom] at h
  linarith

end Hinge

/-! ## B. 8 点の模型 -/

/-- 立方体の頂点。積の既定の距離と衝突しないよう、構造体にする。 -/
@[ext] structure V where
  x : Fin 2
  y : Fin 2
  z : Fin 2
  deriving DecidableEq, Fintype

/-- 異なる座標の個数。 -/
def diff (u v : V) : ℕ :=
  (if u.x = v.x then 0 else 1) + (if u.y = v.y then 0 else 1) + (if u.z = v.z then 0 else 1)

theorem diff_comm (u v : V) : diff u v = diff v u := by
  simp only [diff, eq_comm]

theorem diff_self (u : V) : diff u u = 0 := by simp [diff]

theorem eq_of_diff (u v : V) (h : min (diff u v) 2 = 0) : u = v := by
  have h0 : diff u v = 0 := by omega
  unfold diff at h0
  ext1 <;> by_contra hne <;> simp [hne] at h0

/-- 打ち切った個数そのものが三角不等式を満たす。 -/
theorem diff_triangle (u v w : V) :
    min (diff u w) 2 ≤ min (diff u v) 2 + min (diff v w) 2 := by
  have key : ∀ a b c : Fin 2, (if a = c then 0 else 1 : ℕ) ≤
      (if a = b then 0 else 1) + (if b = c then 0 else 1) := by decide
  have h1 := key u.x v.x w.x
  have h2 := key u.y v.y w.y
  have h3 := key u.z v.z w.z
  unfold diff
  omega

/-- 距離は `√(min (異なる座標の個数) 2)`。 -/
noncomputable instance : MetricSpace V where
  dist u v := √((min (diff u v) 2 : ℕ) : ℝ)
  dist_self u := by simp [diff_self]
  dist_comm u v := by simp only [diff_comm u v]
  dist_triangle u v w := by
    have h : ((min (diff u w) 2 : ℕ) : ℝ) ≤
        ((min (diff u v) 2 : ℕ) : ℝ) + ((min (diff v w) 2 : ℕ) : ℝ) := by
      exact_mod_cast diff_triangle u v w
    refine (Real.sqrt_le_sqrt h).trans ?_
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have := mul_nonneg (Real.sqrt_nonneg ((min (diff u v) 2 : ℕ) : ℝ))
      (Real.sqrt_nonneg ((min (diff v w) 2 : ℕ) : ℝ))
    linarith
  eq_of_dist_eq_zero {u v} h := by
    have h' := (Real.sqrt_eq_zero (Nat.cast_nonneg _)).1 h
    exact eq_of_diff u v (by exact_mod_cast h')

theorem model_dist (u v : V) : dist u v = √((min (diff u v) 2 : ℕ) : ℝ) := rfl

theorem model_dist_sq (u v : V) : dist u v ^ 2 = ((min (diff u v) 2 : ℕ) : ℝ) := by
  rw [model_dist, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- 模型は四点不等式を満たす（距離の二乗自身が三角不等式を満たすことから出る）。 -/
theorem model_quad : Quad V := by
  intro A B C D
  simp only [model_dist_sq]
  have h1 := diff_triangle A B C
  have h2 := diff_triangle A D C
  have h3 := diff_triangle B C D
  have h4 := diff_triangle B A D
  rw [diff_comm A D, diff_comm D C] at h2
  rw [diff_comm B A, diff_comm A D] at h4
  norm_cast
  omega

/-- 辺の距離は 1、面の対角の距離の二乗は 2。6 面すべてが単位正方形の 6 距離を持つ。 -/
theorem model_face (u v : V) :
    (diff u v = 1 → dist u v = 1) ∧ (diff u v = 2 → dist u v ^ 2 = 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [model_dist, h]; simp
  · rw [model_dist_sq, h]; simp

/-- 空間対角の距離の二乗は 2（Euclid なら 3）。 -/
theorem model_diag (u v : V) (hx : u.x ≠ v.x) (hy : u.y ≠ v.y) (hz : u.z ≠ v.z) :
    dist u v ^ 2 = 2 := by
  rw [model_dist_sq]
  simp [diff, hx, hy, hz]

/-- `Quad` と面の距離だけからは、空間対角線の和の不等号を等号にできない。
どの宇宙 `Type u` でも成り立つ（証人は模型を `ULift` で持ち上げたもの）。 -/
theorem no_equality : ¬ ∀ (X : Type u) [MetricSpace X], Quad X → ∀ (o p g z : X),
    dist o p ^ 2 = 2 → dist p g = 1 → dist g z ^ 2 = 2 → dist z o = 1 →
    dist o g ^ 2 + dist p z ^ 2 = 6 := by
  intro H
  have h := H (ULift.{u} V) (fun A B C D => model_quad A.down B.down C.down D.down)
    ⟨⟨0, 0, 0⟩⟩ ⟨⟨1, 1, 0⟩⟩ ⟨⟨1, 1, 1⟩⟩ ⟨⟨0, 0, 1⟩⟩
    ((model_face _ _).2 (by decide)) ((model_face _ _).1 (by decide))
    ((model_face _ _).2 (by decide)) ((model_face _ _).1 (by decide))
  have h1 : dist (⟨0, 0, 0⟩ : V) ⟨1, 1, 1⟩ ^ 2 = 2 :=
    model_diag _ _ (by decide) (by decide) (by decide)
  have h2 : dist (⟨1, 1, 0⟩ : V) ⟨0, 0, 1⟩ ^ 2 = 2 :=
    model_diag _ _ (by decide) (by decide) (by decide)
  change dist (⟨0, 0, 0⟩ : V) ⟨1, 1, 1⟩ ^ 2 + dist (⟨1, 1, 0⟩ : V) ⟨0, 0, 1⟩ ^ 2 = 6 at h
  rw [h1, h2] at h
  norm_num at h

end DIMENTION.CubeDefect

#print axioms DIMENTION.CubeDefect.diag_ge_of_flat_hinge
#print axioms DIMENTION.CubeDefect.hinge_le
#print axioms DIMENTION.CubeDefect.model_quad
#print axioms DIMENTION.CubeDefect.no_equality
