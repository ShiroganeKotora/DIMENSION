import Mathlib

/-!
# 格子の細分：格子で二次形式どおりなら、半分の目の格子でも二次形式どおり

どの 2 点にも中点不等式を満たす点がある距離空間 `X` に、加法群 `L` から
`dist (f p) (f q) ^ 2 = Q (q - p)`（`Q` は中線定理を満たす）となる写像 `f` があるとき、
`f 0` と `f a` の中点を `g a` とすると `dist (g a) (g b) ^ 2 = Q (b - a) / 4` となる
（`refine`）。`g a` は座標 `a / 2` の点にあたる。繰り返すと `1 / 2 ^ n` の目の格子になる
（`refine_iter`）。

既知との照合：`IsMid`・`HasMid`・`isMid_unique`・`quad_of_mid`・`inner_hasMid`・`Para` は
`DIMENTION/LatticeRigidGram.lean` の写し。
-/

namespace DIMENTION.LatticeRefine

/-! ## 写し（`DIMENTION/LatticeRigidGram.lean`） -/

/-- 中点不等式を満たす点（`DIMENTION/LatticeRigidGram.lean` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある（`DIMENTION/LatticeRigidGram.lean` の写し）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 距離がちょうど半分ずつの点は、中点不等式を満たす点そのもの
（`DIMENTION/LatticeRigidGram.lean` の写し）。 -/
theorem isMid_unique {X : Type*} [MetricSpace X] (m m' x y : X) (hm : IsMid m x y)
    (h1 : dist m' x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m' y ^ 2 = dist x y ^ 2 / 4) :
    m = m' := by
  have h := hm m'
  have h0 : dist m' m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm

/-- 四点不等式（`DIMENTION/LatticeRigidGram.lean` の写し）。 -/
theorem quad_of_mid {X : Type*} [MetricSpace X] (hX : HasMid X) (A B C D : X) :
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 := by
  obtain ⟨m, hm⟩ := hX A C
  have hB := hm B
  have hD := hm D
  have ht : dist B D ≤ dist B m + dist D m := dist_triangle_right B D m
  have hs : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ht 2
  rw [dist_comm A B, dist_comm C D]
  nlinarith [sq_nonneg (dist B m - dist D m)]

/-- 内積空間では実際の中点が中点不等式を満たす
（`DIMENTION/LatticeRigidGram.lean` の写し）。 -/
theorem inner_hasMid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : HasMid E := by
  intro x y
  refine ⟨(1 / 2 : ℝ) • (x + y), fun z => ?_⟩
  have h := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have h1 : (z - x) + (z - y) = (2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by module
  have h2 : (z - x) - (z - y) = y - x := by abel
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [dist_comm x y]
  simp only [dist_eq_norm]
  nlinarith [h]

/-- 中線定理（`DIMENTION/LatticeRigidGram.lean` の写し）。 -/
def Para {L : Type*} [AddCommGroup L] (Q : L → ℝ) : Prop :=
  ∀ a c : L, Q (a + c) + Q (a - c) = 2 * Q a + 2 * Q c

section
variable {L : Type*} [AddCommGroup L] {Q : L → ℝ}

theorem Para.zero (hQ : Para Q) : Q 0 = 0 := by
  have := hQ 0 0
  simp only [add_zero, sub_zero] at this
  linarith

theorem Para.neg (hQ : Para Q) (a : L) : Q (-a) = Q a := by
  have := hQ 0 a
  rw [zero_add, zero_sub, hQ.zero] at this
  linarith

theorem Para.double (hQ : Para Q) (a : L) : Q (a + a) = 4 * Q a := by
  have := hQ a a
  rw [sub_self, hQ.zero] at this
  linarith

/-! ## 細分 -/

variable {X : Type*} [MetricSpace X] {f g : L → X}

/-- (1) の上界：格子の点と中点。 -/
theorem lattice_mid_le (hQ : Para Q) (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (z a : L) :
    dist (f z) (g a) ^ 2 ≤ Q (a - z - z) / 4 := by
  have h := hg a (f z)
  rw [hf, hf, hf, sub_zero, zero_sub, hQ.neg] at h
  have e := hQ (a - z) z
  rw [sub_add_cancel] at e
  linarith

/-- (1) 格子の点と中点の距離。 -/
theorem lattice_mid (hX : HasMid X) (hQ : Para Q)
    (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (z a : L) :
    dist (f z) (g a) ^ 2 = Q (a - z - z) / 4 := by
  have h1 := lattice_mid_le hQ hf hg z a
  have h2 := lattice_mid_le hQ hf hg (a - z) a
  rw [show a - (a - z) - (a - z) = -(a - z - z) by abel, hQ.neg] at h2
  have h := quad_of_mid hX (f z) (g a) (f (a - z)) (g a)
  rw [hf, dist_self, dist_comm (g a) (f (a - z)), dist_comm (g a) (f z)] at h
  apply le_antisymm <;> linarith

/-- (2) 中点どうしの上界。 -/
theorem mid_mid_le (hX : HasMid X) (hQ : Para Q)
    (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (a b : L) :
    dist (g a) (g b) ^ 2 ≤ Q (b - a) / 4 := by
  have h := hg a (g b)
  rw [hf, dist_comm (g b) (f 0), dist_comm (g b) (f a), lattice_mid hX hQ hf hg,
    lattice_mid hX hQ hf hg, dist_comm (g b), sub_zero, sub_zero, sub_zero] at h
  have e := hQ (b - a) a
  rw [sub_add_cancel] at e
  linarith

/-- (3) 差が `v + v` の形のときの下界。 -/
theorem mid_mid_ge_double (hX : HasMid X) (hQ : Para Q)
    (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (a v : L) :
    Q v ≤ dist (g a) (g (a + (v + v))) ^ 2 := by
  have h := quad_of_mid hX (g a) (g (a + (v + v))) (f v) (f 0)
  rw [dist_comm (g a) (f v), dist_comm (g (a + (v + v))) (f 0),
    dist_comm (g (a + (v + v))) (f v), hf, lattice_mid hX hQ hf hg, lattice_mid hX hQ hf hg,
    lattice_mid hX hQ hf hg, lattice_mid hX hQ hf hg, zero_sub, hQ.neg,
    show a + (v + v) - v - v = a by abel, show a - v - v = a - (v + v) by abel] at h
  simp only [sub_zero] at h
  linarith [hQ a (v + v), hQ.double v]

/-- (2)(4) 中点どうしの距離。 -/
theorem mid_mid (hX : HasMid X) (hQ : Para Q)
    (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (a b : L) :
    dist (g a) (g b) ^ 2 = Q (b - a) / 4 := by
  have h1 := mid_mid_le hX hQ hf hg a b
  have h2 := mid_mid_le hX hQ hf hg a (b + ((a - b) + (a - b)))
  have h3 := mid_mid_ge_double hX hQ hf hg b (a - b)
  have h := quad_of_mid hX (g b) (g a) (g (b + ((a - b) + (a - b)))) (g a)
  rw [dist_self, dist_comm (g b) (g a), dist_comm (g (b + ((a - b) + (a - b)))) (g a)] at h
  rw [show b + ((a - b) + (a - b)) - a = -(b - a) by abel, hQ.neg] at h2
  rw [show a - b = -(b - a) by abel, hQ.neg] at h3
  rw [show a - b = -(b - a) by abel] at h h2
  apply le_antisymm <;> linarith

end

/-- 格子全体が二次形式どおりの距離を持てば、中点を足した半分の目の格子も
同じ二次形式の 1/4 どおりの距離を持つ。 -/
theorem refine {X : Type*} [MetricSpace X] (hX : HasMid X) {L : Type*} [AddCommGroup L]
    (Q : L → ℝ) (hQ : Para Q) (f : L → X) (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p)) :
    ∃ g : L → X, (∀ a, g (a + a) = f a) ∧ ∀ a b, dist (g a) (g b) ^ 2 = Q (b - a) / 4 := by
  choose g hg using fun a => hX (f 0) (f a)
  refine ⟨g, fun a => ?_, mid_mid hX hQ hf hg⟩
  apply isMid_unique _ _ _ _ (hg (a + a))
  · rw [hf, hf, zero_sub, sub_zero, hQ.neg, hQ.double]; ring
  · rw [hf, hf, add_sub_cancel_right, sub_zero, hQ.double]; ring

/-- `refine` を `n` 回：目が `1 / 2 ^ n` の格子。 -/
theorem refine_iter {X : Type*} [MetricSpace X] (hX : HasMid X) {L : Type*} [AddCommGroup L]
    (Q : L → ℝ) (hQ : Para Q) (f : L → X) (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p)) :
    ∀ n : ℕ, ∃ g : L → X, (∀ a, g (2 ^ n • a) = f a) ∧
      ∀ a b, dist (g a) (g b) ^ 2 = Q (b - a) / 4 ^ n := by
  intro n
  induction n with
  | zero => exact ⟨f, fun a => by simp, fun a b => by simp [hf]⟩
  | succ n ih =>
    obtain ⟨g, hg, hd⟩ := ih
    have hQ' : Para (fun v => Q v / 4 ^ n) := fun a c => by
      have := hQ a c
      simp only [← add_div, ← mul_div_assoc, this]
    obtain ⟨g', hg', hd'⟩ := refine hX _ hQ' g hd
    refine ⟨g', fun a => ?_, fun a b => ?_⟩
    · rw [pow_succ, mul_two, add_smul, hg', hg]
    · rw [hd', pow_succ, div_div]

/-! ## 証人 -/

/-- 内積空間 `E` で `L := E`・`Q := ‖·‖ ^ 2`・`f := id` は `refine` の仮定をすべて満たす。 -/
theorem witness_inner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    HasMid E ∧ Para (fun v : E => ‖v‖ ^ 2) ∧
      ∀ p q : E, dist (id p) (id q) ^ 2 = (fun v : E => ‖v‖ ^ 2) (q - p) := by
  refine ⟨inner_hasMid E, fun a c => ?_, fun p q => ?_⟩
  · have := parallelogram_law_with_norm ℝ a c
    simp only
    nlinarith [this]
  · simp only [id, dist_comm p q, dist_eq_norm]

/-- 平面での証人。 -/
theorem witness_plane :
    HasMid (EuclideanSpace ℝ (Fin 2)) ∧ Para (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) ∧
      ∀ p q : EuclideanSpace ℝ (Fin 2), dist (id p) (id q) ^ 2 =
        (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) (q - p) :=
  witness_inner _

end DIMENTION.LatticeRefine
