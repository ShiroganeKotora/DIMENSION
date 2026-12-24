import Mathlib

/-!
# K_{3,2} の距離の不等式（ATTACK_NOTES §2.3 定理 B の距離の部分）の、証明できた範囲

設定：距離空間 `M` で、どの 2 点 `x, y` とどの比 `t ∈ [0,1]` にも CAT(0) の比較不等式 `CN` を
満たす点がある（`HasCN`。完備な CAT(0) 空間。実体は内積空間：`hasCN_inner`）。5 点 a₁ a₂ a₃ p q、
u_i = dist a_i p、v_i = dist a_i q、D = dist p q、周長 = Σ dist a_i a_j、Σ = Σ (u_i + v_i)。

記録の主張「x² + z²/9 ≤ 1、2x + z ≤ 3、x, z ≥ 0 なら x·周長 + z·D ≤ Σ」の一般の場合
（平面の不等式 (I)）は、**範囲 R₁ = {x² + z²/9 ≤ 1、3x + √2·z ≤ 3√2}（接点 (2√2/3, 1) を含む）については末尾で証明した**
（`tangent_point`・`region_R1`・`arc_bound`）。R₁ の外（弧の 1/3 < sin φ ≤ 5/13 と角）は証明していない（数値では成立：乱数＋局所最適化で破れ 0、
(2√2/3 + 0.002, 1) では −1.9×10⁻³）。証明したのは次の通り。

* `tri_region`：3x + z ≤ 3 なら成立（距離空間なら何でも。(1,0)・(0,3) とその凸結合）。
* `feet_bound`：各 a_i に「足」の比 t_i を取ると、楕円 x² + z²/9 ≤ 1 の全体で
  x·周長 + (z − x·S)·D ≤ Σ（S = |t₁−t₂| + |t₁−t₃| + |t₂−t₃|）。足は必ず取れる（`exists_foot`）。
* `common_foot`：足が共通なら（S = 0）楕円の全体で主張が成り立つ（2x + z ≤ 3 は要らない）。
* `symmetric_case`：u_i、v_i がそれぞれ等しい対称な場合（記録 (I-1)・(d)）。
* `symmetric_tangent`：その本の接点 (2√2/3, 1) での形 2√2·周長 + 3D ≤ 3Σ。

足の条件 `Foot`：`t (v² − u² + (2t−1)D²) ≤ 0` かつ `(1−t)(u² − v² + (1−2t)D²) ≤ 0`。
0 < t < 1 では u² − v² = (2t−1)D²（比較三角形の垂線の足がちょうど比 t）、t = 0, 1 は
足が線分の外で端点に切り詰めた場合。

既知との照合：`CN` は `DyadicCN.lean` の写し。足を使う評価（記録 (I-1)）の距離空間版で、
前半は記録の (I) の一般の場合の証明ではないが、末尾の追記（鏡像の距離 `mirror_bound` とコンパクトな箱の上の最小化）で R₁ の範囲を一般の 5 点について証明した。等号の例（本）は作っていない。
-/

namespace DIMENTION.KThreeTwo

variable {X : Type*} [MetricSpace X]

/-- 写し（元：`DyadicCN.lean`）。`p` は `x` から `y` へ割合 `t` の点で、CAT(0) の比較不等式を満たす。 -/
def CN (p x y : X) (t : ℝ) : Prop :=
  ∀ z : X, dist z p ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

/-- どの 2 点とどの比 `t ∈ [0,1]` にも `CN` を満たす点がある（区間の点の存在＋重みつき CN）。 -/
def HasCN (M : Type*) [MetricSpace M] : Prop :=
  ∀ (x y : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ c : M, CN c x y t

/-- 足の条件（u = dist a p、v = dist a q、D = dist p q、比 t）。 -/
def Foot (u v D t : ℝ) : Prop :=
  t * (v ^ 2 - u ^ 2 + (2 * t - 1) * D ^ 2) ≤ 0 ∧
    (1 - t) * (u ^ 2 - v ^ 2 + (1 - 2 * t) * D ^ 2) ≤ 0

private lemma le_of_sq_le' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- 実体：内積空間は `HasCN`（点 `(1-t)•x + t•y` で等号）。 -/
theorem hasCN_inner (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : HasCN F := by
  intro x y t _ _
  refine ⟨(1 - t) • x + t • y, fun z => ?_⟩
  have conv : ∀ a b : F, ‖(1 - t) • a + t • b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
    intro a b
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h := conv (x - z) (y - z)
  rw [show (1 - t) • (x - z) + t • (y - z) = (1 - t) • x + t • y - z by module,
    show x - z - (y - z) = x - y by abel] at h
  rw [dist_comm z, dist_comm z x, dist_comm z y, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    dist_eq_norm, h]

/-- 実体：平面。 -/
theorem hasCN_euclid : HasCN (EuclideanSpace ℝ (Fin 2)) := hasCN_inner _

/-- (a)(b)(c)：3x + z ≤ 3 なら、どの距離空間でも成立（三角不等式だけ）。 -/
theorem tri_region (a₁ a₂ a₃ p q : X) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : 3 * x + z ≤ 3) :
    x * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + z * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  have t1 := dist_triangle a₁ p a₂
  have t2 := dist_triangle a₁ q a₂
  have t3 := dist_triangle a₂ p a₃
  have t4 := dist_triangle a₂ q a₃
  have t5 := dist_triangle a₃ p a₁
  have t6 := dist_triangle a₃ q a₁
  have s1 : dist p q ≤ dist a₁ p + dist a₁ q := by
    have := dist_triangle p a₁ q; rw [dist_comm p a₁] at this; linarith
  have s2 : dist p q ≤ dist a₂ p + dist a₂ q := by
    have := dist_triangle p a₂ q; rw [dist_comm p a₂] at this; linarith
  have s3 : dist p q ≤ dist a₃ p + dist a₃ q := by
    have := dist_triangle p a₃ q; rw [dist_comm p a₃] at this; linarith
  simp only [dist_comm p] at t1 t3 t5
  simp only [dist_comm q] at t2 t4 t6
  set S := (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q)
  have hP : dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁ ≤ S := by linarith
  have hD : 3 * dist p q ≤ S := by linarith
  have hS : 0 ≤ S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hP hx, mul_le_mul_of_nonneg_left hD hz]

/-- `CN` の点から端点への距離。 -/
lemma cn_dist_left {c p q : X} {t : ℝ} (h : CN c p q t) (ht0 : 0 ≤ t) :
    dist c p ≤ t * dist p q := by
  have := h p
  rw [dist_self, dist_comm p c] at this
  refine le_of_sq_le' (by positivity) ?_
  nlinarith

lemma cn_dist_right {c p q : X} {t : ℝ} (h : CN c p q t) (ht1 : t ≤ 1) :
    dist c q ≤ (1 - t) * dist p q := by
  have := h q
  rw [dist_self, dist_comm q c, dist_comm q p] at this
  refine le_of_sq_le' (mul_nonneg (by linarith) dist_nonneg) ?_
  nlinarith

/-- 同じ線分の上の 2 点の距離：dist c_s c_t ≤ |s − t|·D。 -/
lemma cn_two {cs ct p q : X} {s t : ℝ} (hs : CN cs p q s) (ht : CN ct p q t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist cs ct ≤ |s - t| * dist p q := by
  have h := ht cs
  have e1 := cn_dist_left hs hs0
  have e2 := cn_dist_right hs hs1
  have D0 : 0 ≤ dist p q := dist_nonneg
  have f1 : dist cs p ^ 2 ≤ (s * dist p q) ^ 2 := pow_le_pow_left₀ dist_nonneg e1 2
  have f2 : dist cs q ^ 2 ≤ ((1 - s) * dist p q) ^ 2 := pow_le_pow_left₀ dist_nonneg e2 2
  refine le_of_sq_le' (by positivity) ?_
  rw [mul_pow, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left f1 (by linarith : (0 : ℝ) ≤ 1 - t),
    mul_le_mul_of_nonneg_left f2 ht0]

/-- 1 点の評価：足の条件のもとで、α² + β² ≤ 1 なら 2α·dist a c + β·D ≤ u + v。 -/
lemma point_bound {a c p q : X} {t α β : ℝ} (hc : CN c p q t)
    (hF : Foot (dist a p) (dist a q) (dist p q) t) (hαβ : α ^ 2 + β ^ 2 ≤ 1) :
    2 * α * dist a c + β * dist p q ≤ dist a p + dist a q := by
  have h := hc a
  obtain ⟨F1, F2⟩ := hF
  set d := dist a c
  set u := dist a p
  set v := dist a q
  set D := dist p q
  have d0 : 0 ≤ d := dist_nonneg
  have u0 : 0 ≤ u := dist_nonneg
  have v0 : 0 ≤ v := dist_nonneg
  have D0 : 0 ≤ D := dist_nonneg
  have g1 : d ^ 2 + (t * D) ^ 2 ≤ u ^ 2 := by nlinarith
  have g2 : d ^ 2 + ((1 - t) * D) ^ 2 ≤ v ^ 2 := by nlinarith
  have k1 : (α * d + β * (t * D)) ^ 2 ≤ u ^ 2 := by
    nlinarith [sq_nonneg (α * (t * D) - β * d),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (α ^ 2 + β ^ 2))
        (by positivity : (0 : ℝ) ≤ d ^ 2 + (t * D) ^ 2)]
  have k2 : (α * d + β * ((1 - t) * D)) ^ 2 ≤ v ^ 2 := by
    nlinarith [sq_nonneg (α * ((1 - t) * D) - β * d),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (α ^ 2 + β ^ 2))
        (by positivity : (0 : ℝ) ≤ d ^ 2 + ((1 - t) * D) ^ 2)]
  have l1 := le_of_sq_le' u0 k1
  have l2 := le_of_sq_le' v0 k2
  nlinarith

/-- 足は必ず取れる（比較三角形の垂線の足を [0,1] に切り詰めたもの）。 -/
theorem exists_foot (a p q : X) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Foot (dist a p) (dist a q) (dist p q) t := by
  set u := dist a p
  set v := dist a q
  set D := dist p q
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ D) with hD | hD
  · have hpq : p = q := dist_eq_zero.1 hD.symm
    have huv : u = v := by simp only [u, v, hpq]
    refine ⟨0, le_refl _, zero_le_one, ?_, ?_⟩
    · simp
    · have hD0 : D = 0 := hD.symm
      rw [huv, hD0]; simp
  · have hD2 : 0 < 2 * D ^ 2 := by positivity
    set τ := (u ^ 2 - v ^ 2 + D ^ 2) / (2 * D ^ 2)
    have hτ : τ * (2 * D ^ 2) = u ^ 2 - v ^ 2 + D ^ 2 := div_mul_cancel₀ _ hD2.ne'
    by_cases h0 : τ ≤ 0
    · refine ⟨0, le_refl _, zero_le_one, by simp, ?_⟩
      nlinarith
    by_cases h1 : 1 ≤ τ
    · refine ⟨1, zero_le_one, le_refl _, ?_, by simp⟩
      nlinarith
    push Not at h0 h1
    refine ⟨τ, h0.le, h1.le, ?_, ?_⟩
    · have : v ^ 2 - u ^ 2 + (2 * τ - 1) * D ^ 2 = 0 := by linarith
      rw [this, mul_zero]
    · have : u ^ 2 - v ^ 2 + (1 - 2 * τ) * D ^ 2 = 0 := by linarith
      rw [this, mul_zero]

/-- **足による評価（楕円の全体）**：各 a_i の足の比 t_i について、x² + z²/9 ≤ 1 なら
x·周長 + (z − x·S)·D ≤ Σ（S = |t₁−t₂| + |t₁−t₃| + |t₂−t₃|）。 -/
theorem feet_bound {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (t₁ t₂ t₃ : ℝ) (h₁0 : 0 ≤ t₁) (h₁1 : t₁ ≤ 1) (h₂0 : 0 ≤ t₂) (h₂1 : t₂ ≤ 1)
    (h₃0 : 0 ≤ t₃) (h₃1 : t₃ ≤ 1)
    (F₁ : Foot (dist a₁ p) (dist a₁ q) (dist p q) t₁)
    (F₂ : Foot (dist a₂ p) (dist a₂ q) (dist p q) t₂)
    (F₃ : Foot (dist a₃ p) (dist a₃ q) (dist p q) t₃)
    (x z : ℝ) (hx : 0 ≤ x) (_hz : 0 ≤ z) (hell : x ^ 2 + z ^ 2 / 9 ≤ 1) :
    x * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) +
        (z - x * (|t₁ - t₂| + |t₁ - t₃| + |t₂ - t₃|)) * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  obtain ⟨c₁, hc₁⟩ := hM p q t₁ h₁0 h₁1
  obtain ⟨c₂, hc₂⟩ := hM p q t₂ h₂0 h₂1
  obtain ⟨c₃, hc₃⟩ := hM p q t₃ h₃0 h₃1
  have hαβ : x ^ 2 + (z / 3) ^ 2 ≤ 1 := by nlinarith
  have P1 := point_bound (a := a₁) hc₁ F₁ hαβ
  have P2 := point_bound (a := a₂) hc₂ F₂ hαβ
  have P3 := point_bound (a := a₃) hc₃ F₃ hαβ
  have C12 := cn_two hc₁ hc₂ h₁0 h₁1 h₂0 h₂1
  have C13 := cn_two hc₁ hc₃ h₁0 h₁1 h₃0 h₃1
  have C23 := cn_two hc₂ hc₃ h₂0 h₂1 h₃0 h₃1
  have T12 : dist a₁ a₂ ≤ dist a₁ c₁ + dist c₁ c₂ + dist a₂ c₂ := by
    have := dist_triangle4 a₁ c₁ c₂ a₂; rw [dist_comm c₂ a₂] at this; linarith
  have T23 : dist a₂ a₃ ≤ dist a₂ c₂ + dist c₂ c₃ + dist a₃ c₃ := by
    have := dist_triangle4 a₂ c₂ c₃ a₃; rw [dist_comm c₃ a₃] at this; linarith
  have T31 : dist a₃ a₁ ≤ dist a₁ c₁ + dist c₁ c₃ + dist a₃ c₃ := by
    have := dist_triangle4 a₁ c₁ c₃ a₃
    rw [dist_comm c₃ a₃, dist_comm a₁ a₃] at this; linarith
  have Tsum : dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁ ≤
      2 * (dist a₁ c₁ + dist a₂ c₂ + dist a₃ c₃) +
        (|t₁ - t₂| + |t₁ - t₃| + |t₂ - t₃|) * dist p q := by
    nlinarith
  have := mul_le_mul_of_nonneg_left Tsum hx
  nlinarith

/-- **共通の足**：3 点の足が同じ比 t なら、楕円の全体 x² + z²/9 ≤ 1 で主張が成り立つ。 -/
theorem common_foot {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (F₁ : Foot (dist a₁ p) (dist a₁ q) (dist p q) t)
    (F₂ : Foot (dist a₂ p) (dist a₂ q) (dist p q) t)
    (F₃ : Foot (dist a₃ p) (dist a₃ q) (dist p q) t)
    (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hell : x ^ 2 + z ^ 2 / 9 ≤ 1) :
    x * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + z * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  have := feet_bound hM a₁ a₂ a₃ p q t t t h0 h1 h0 h1 h0 h1 F₁ F₂ F₃ x z hx hz hell
  simpa using this

/-- **対称な場合 (d)**：u₁ = u₂ = u₃、v₁ = v₂ = v₃ なら、楕円の全体で主張が成り立つ。 -/
theorem symmetric_case {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (hu₂ : dist a₂ p = dist a₁ p) (hu₃ : dist a₃ p = dist a₁ p)
    (hv₂ : dist a₂ q = dist a₁ q) (hv₃ : dist a₃ q = dist a₁ q)
    (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hell : x ^ 2 + z ^ 2 / 9 ≤ 1) :
    x * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + z * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  obtain ⟨t, h0, h1, F⟩ := exists_foot a₁ p q
  exact common_foot hM a₁ a₂ a₃ p q t h0 h1 F (by rw [hu₂, hv₂]; exact F)
    (by rw [hu₃, hv₃]; exact F) x z hx hz hell

/-- **本の接点 (e)、対称な場合**：(x, z) = (2√2/3, 1) で分母を払った形。 -/
theorem symmetric_tangent {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (hu₂ : dist a₂ p = dist a₁ p) (hu₃ : dist a₃ p = dist a₁ p)
    (hv₂ : dist a₂ q = dist a₁ q) (hv₃ : dist a₃ q = dist a₁ q) :
    2 * √2 * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + 3 * dist p q ≤
      3 * ((dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h := symmetric_case hM a₁ a₂ a₃ p q hu₂ hu₃ hv₂ hv₃ (2 * √2 / 3) 1 (by positivity)
    zero_le_one (by nlinarith)
  nlinarith

/-- 一般の 5 点で：足を切り詰めて取れば、`feet_bound` の形が必ず成り立つ。 -/
theorem exists_feet_bound {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hell : x ^ 2 + z ^ 2 / 9 ≤ 1) :
    ∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ 1 ∧ 0 ≤ t₂ ∧ t₂ ≤ 1 ∧ 0 ≤ t₃ ∧ t₃ ≤ 1 ∧
      x * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) +
          (z - x * (|t₁ - t₂| + |t₁ - t₃| + |t₂ - t₃|)) * dist p q ≤
        (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  obtain ⟨t₁, a0, a1, F₁⟩ := exists_foot a₁ p q
  obtain ⟨t₂, b0, b1, F₂⟩ := exists_foot a₂ p q
  obtain ⟨t₃, c0, c1, F₃⟩ := exists_foot a₃ p q
  exact ⟨t₁, t₂, t₃, a0, a1, b0, b1, c0, c1,
    feet_bound hM a₁ a₂ a₃ p q t₁ t₂ t₃ a0 a1 b0 b1 c0 c1 F₁ F₂ F₃ x z hx hz hell⟩

/-! ## 一般の 5 点：範囲 R₁（接点 (2√2/3, 1) を含む）

`PROOF_I.md` の定理 1・系 2 の Lean 化。端点止まりの処理だけは紙の道（補題 4 のリプシッツ性、
微分を使う）と違い、次の道にした。

1. `mirror_bound`：平面の 3 点 (xᵢ, hᵢ)（hᵢ ≥ 0）で、d(aᵢ,aⱼ) の代わりに鏡像の距離
   √((xᵢ−xⱼ)² + (hᵢ+hⱼ)²) を置いた不等式。接地点の位置の条件は要らない（補題 2・3(a)・5）。
2. `plane_bound`：線分 [0, L] の上に接地する距離 `rho` での不等式。横座標 (x₁,x₂,x₃) について
   左辺と右辺の差をコンパクトな箱の上で最小にすると、最小点では端点止まりの対が無い
   （あれば、線分の外にある点を線分の側へ動かすと差が真に減る：`step_left`・`step_right`）。
   よって最小点では `rho` ＝鏡像の距離で、1 に帰着する。
3. `arc_bound`（弧の sin φ ≤ 1/3）、`tangent_point`（接点）、`region_R1`（凸包）。 -/

/-- 平面のベクトル (a, b) の長さ。 -/
noncomputable def len (a b : ℝ) : ℝ := √(a ^ 2 + b ^ 2)

lemma len_nonneg (a b : ℝ) : 0 ≤ len a b := Real.sqrt_nonneg _

lemma len_sq (a b : ℝ) : len a b ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)

/-- コーシー・シュワルツ。 -/
lemma dot_le_len {w₁ w₂ : ℝ} (a b : ℝ) (h : w₁ ^ 2 + w₂ ^ 2 ≤ 1) :
    w₁ * a + w₂ * b ≤ len a b := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (w₁ * b - w₂ * a),
    mul_nonneg (sub_nonneg.2 h) (by positivity : 0 ≤ a ^ 2 + b ^ 2)]

/-- 向きの単位ベクトル（長さ 0 なら (0, 1)）。 -/
lemma len_unit (a b : ℝ) : ∃ t f : ℝ, t ^ 2 + f ^ 2 = 1 ∧ a = len a b * t ∧ b = len a b * f ∧
    (0 ≤ b → 0 ≤ f) := by
  have hs := len_sq a b
  rcases eq_or_lt_of_le (len_nonneg a b) with h | h
  · rw [← h] at hs
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨0, 1, by norm_num, by rw [← h, ha]; ring, by rw [← h, hb]; ring, fun _ => zero_le_one⟩
  · refine ⟨a / len a b, b / len a b, ?_, by field_simp, by field_simp, fun hb => by positivity⟩
    rw [div_pow, div_pow, ← add_div, ← hs, div_self (by positivity)]

lemma len_tri (a b c d : ℝ) : len (a + b) (c + d) ≤ len a c + len b d := by
  obtain ⟨t, f, h1, h2, h3, -⟩ := len_unit (a + b) (c + d)
  have e : len (a + b) (c + d) = (t * a + f * c) + (t * b + f * d) := by
    linear_combination (-len (a + b) (c + d)) * h1 - t * h2 - f * h3
  rw [e]
  exact add_le_add (dot_le_len a c h1.le) (dot_le_len b d h1.le)

lemma len_smul {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) : len (k * a) (k * b) = k * len a b := by
  unfold len
  rw [show (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

lemma len_neg (a b : ℝ) : len (-a) b = len a b := by unfold len; rw [neg_sq]

lemma len_convex {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (a b h : ℝ) :
    len ((1 - l) * a + l * b) h ≤ (1 - l) * len a h + l * len b h := by
  have := len_tri ((1 - l) * a) (l * b) ((1 - l) * h) (l * h)
  rw [len_smul (by linarith), len_smul h0, show (1 - l) * h + l * h = h by ring] at this
  exact this

lemma len_mono {a b : ℝ} (h : ℝ) (hab : a ^ 2 ≤ b ^ 2) : len a h ≤ len b h :=
  Real.sqrt_le_sqrt (by linarith)

lemma len_strict {a b : ℝ} (h : ℝ) (hab : a ^ 2 < b ^ 2) : len a h < len b h :=
  Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- 四辺形の不等式：x ≤ x'、τ ≤ L なら len(x−τ) − len(x'−τ) ≤ len(x−L) − len(x'−L)。 -/
lemma len_quad {x x' τ L : ℝ} (h : ℝ) (hx : x < x') (hτ : τ ≤ L) :
    len (x - τ) h + len (x' - L) h ≤ len (x - L) h + len (x' - τ) h := by
  have hd : 0 < x' - x + (L - τ) := by linarith
  set l := (L - τ) / (x' - x + (L - τ)) with hl
  have l0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have l1 : l ≤ 1 := (div_le_one hd).2 (by linarith)
  have e : l * (x' - x + (L - τ)) = L - τ := div_mul_cancel₀ _ hd.ne'
  have a1 := len_convex l0 l1 (x - L) (x' - τ) h
  have a2 := len_convex (sub_nonneg.2 l1) (by linarith : 1 - l ≤ 1) (x - L) (x' - τ) h
  rw [show (1 - l) * (x - L) + l * (x' - τ) = x - τ by linear_combination e] at a1
  rw [show (1 - (1 - l)) * (x - L) + (1 - l) * (x' - τ) = x' - L by linear_combination -e] at a2
  linarith

/-- 補題 3(a)：1 点の証明書のベクトルの長さは 1 以下。 -/
lemma cert {c s k l a b a' b' : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hkl : k ^ 2 + l ^ 2 = 1)
    (he : a ^ 2 + b ^ 2 = 1) (he' : a' ^ 2 + b' ^ 2 = 1) :
    (c * (a + a') / 2 + (s * k * (b + b') + l * (a' - a)) / 2) ^ 2 +
      (c * (b + b') / 2 + (-(s * k * (a + a')) + l * (b' - b)) / 2) ^ 2 ≤ 1 := by
  obtain ⟨g, hg⟩ : ∃ g, g = a * a' + b * b' := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b * a' - a * b' := ⟨_, rfl⟩
  have hgq : g ^ 2 + q ^ 2 = 1 := by
    rw [hg, hq]; linear_combination (a' ^ 2 + b' ^ 2) * he + he'
  have g1 : g ≤ 1 := by nlinarith [sq_nonneg q]
  have g2 : -1 ≤ g := by nlinarith [sq_nonneg q]
  have key : 2 * (s * k * l * q) ≤ k ^ 2 * (1 - g) + l ^ 2 * s ^ 2 * (1 + g) := by
    refine abs_le_of_sq_le_sq' ?_ ?_ |>.2
    · have := sq_nonneg (k ^ 2 * (1 - g) - l ^ 2 * s ^ 2 * (1 + g))
      have e : q ^ 2 = (1 - g) * (1 + g) := by linear_combination hgq
      have : (2 * (s * k * l * q)) ^ 2 = 4 * (s * k * l) ^ 2 * ((1 - g) * (1 + g)) := by
        rw [← e]; ring
      nlinarith
    · have : 0 ≤ 1 - g := by linarith
      have : 0 ≤ 1 + g := by linarith
      positivity
  have ex : (c * (a + a') / 2 + (s * k * (b + b') + l * (a' - a)) / 2) ^ 2 +
      (c * (b + b') / 2 + (-(s * k * (a + a')) + l * (b' - b)) / 2) ^ 2 =
      (c ^ 2 + s ^ 2 * k ^ 2) * (1 + g) / 2 + l ^ 2 * (1 - g) / 2 + s * k * l * q := by
    rw [hg, hq]
    linear_combination ((c ^ 2 + s ^ 2 * k ^ 2 + l ^ 2) / 4 - c * l / 2 - s * k * l * 0) * he +
      ((c ^ 2 + s ^ 2 * k ^ 2 + l ^ 2) / 4 + c * l / 2) * he'
  rw [ex]
  have h1 : c ^ 2 = 1 - s ^ 2 := by linarith
  have h2 : l ^ 2 = 1 - k ^ 2 := by linarith
  rw [h2] at key ⊢
  rw [h1]
  nlinarith

/-- 1 点の評価：w = c(e+e')/2 + δ、w' = c(e+e')/2 − δ での下からの評価。 -/
lemma cert_point {c s k l a b a' b' : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hkl : k ^ 2 + l ^ 2 = 1)
    (he : a ^ 2 + b ^ 2 = 1) (he' : a' ^ 2 + b' ^ 2 = 1) (x h L : ℝ) :
    c * ((a + a') * x + (b + b') * h) - L * (c * (a + a') / 2) +
        L * ((s * k * (b + b') + l * (a' - a)) / 2) ≤ len x h + len (x - L) h := by
  have h1 := dot_le_len x h (cert hcs hkl he he')
  have h2 := dot_le_len (x - L) h
    (cert (k := -k) (l := -l) hcs (by rw [neg_sq, neg_sq]; exact hkl) he he')
  nlinarith

/-- `mirror_bound` の、傾きが対 (1,2) で最大（f₁₂ が最小）の場合。 -/
private lemma mirror_aux {x₁ h₁ x₂ h₂ x₃ h₃ L s c r₁ r₂ r₃ t₁ f₁ t₂ f₂ t₃ f₃ : ℝ}
    (hL : 0 ≤ L) (hs0 : 0 < s) (hs1 : s ≤ 1 / 3) (hcs : c ^ 2 + s ^ 2 = 1)
    (u₁ : t₁ ^ 2 + f₁ ^ 2 = 1) (u₂ : t₂ ^ 2 + f₂ ^ 2 = 1) (u₃ : t₃ ^ 2 + f₃ ^ 2 = 1)
    (a₁ : x₁ - x₂ = r₁ * t₁) (b₁ : h₁ + h₂ = r₁ * f₁)
    (a₂ : x₁ - x₃ = r₂ * t₂) (b₂ : h₁ + h₃ = r₂ * f₂)
    (a₃ : x₂ - x₃ = r₃ * t₃) (b₃ : h₂ + h₃ = r₃ * f₃)
    (f0 : 0 ≤ f₁) (f12 : f₁ ≤ f₂) (f13 : f₁ ≤ f₃) :
    c * (r₁ + r₂ + r₃) + 3 * s * L ≤
      (len x₁ h₁ + len (x₁ - L) h₁) + (len x₂ h₂ + len (x₂ - L) h₂) +
        (len x₃ h₃ + len (x₃ - L) h₃) := by
  obtain ⟨N, hN0, hN⟩ : ∃ N, 0 ≤ N ∧ N ^ 2 = (3 * s * f₁) ^ 2 + t₁ ^ 2 :=
    ⟨len (3 * s * f₁) t₁, len_nonneg _ _, len_sq _ _⟩
  have hN3 : 3 * s ≤ N := by
    refine le_of_sq_le' hN0 ?_
    rw [hN]
    have : 0 ≤ (1 - 9 * s ^ 2) * t₁ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    nlinarith
  have hNpos : 0 < N := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 3 * s * f₁ / N := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = t₁ / N := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; positivity
  have hkl : k ^ 2 + l ^ 2 = 1 := by
    rw [hk, hl, div_pow, div_pow, ← add_div, ← hN, div_self (by positivity)]
  have hsum : 3 * s * f₁ * k + l * t₁ = N := by
    rw [hk, hl]; field_simp; linarith
  have hδ : 3 * s ≤ s * k * (f₁ + f₂ + f₃) + l * t₁ := by
    have : 0 ≤ s * k * ((f₂ - f₁) + (f₃ - f₁)) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hkl' : k ^ 2 + (-l) ^ 2 = 1 := by rw [neg_sq]; exact hkl
  have v₁ : (-t₁) ^ 2 + f₁ ^ 2 = 1 := by rw [neg_sq]; exact u₁
  have v₂ : (-t₂) ^ 2 + f₂ ^ 2 = 1 := by rw [neg_sq]; exact u₂
  have v₃ : (-t₃) ^ 2 + f₃ ^ 2 = 1 := by rw [neg_sq]; exact u₃
  have P1 := cert_point hcs hkl' u₁ u₂ x₁ h₁ L
  have P2 := cert_point hcs hkl v₁ u₃ x₂ h₂ L
  have P3 := cert_point hcs hkl v₂ v₃ x₃ h₃ L
  have key : c * (r₁ + r₂ + r₃) + L * (s * k * (f₁ + f₂ + f₃) + l * t₁) =
      (c * ((t₁ + t₂) * x₁ + (f₁ + f₂) * h₁) - L * (c * (t₁ + t₂) / 2) +
        L * ((s * k * (f₁ + f₂) + -l * (t₂ - t₁)) / 2)) +
      (c * ((-t₁ + t₃) * x₂ + (f₁ + f₃) * h₂) - L * (c * (-t₁ + t₃) / 2) +
        L * ((s * k * (f₁ + f₃) + l * (t₃ - -t₁)) / 2)) +
      (c * ((-t₂ + -t₃) * x₃ + (f₂ + f₃) * h₃) - L * (c * (-t₂ + -t₃) / 2) +
        L * ((s * k * (f₂ + f₃) + l * (-t₃ - -t₂)) / 2)) := by
    linear_combination (-c * r₁) * u₁ - c * r₂ * u₂ - c * r₃ * u₃ - c * t₁ * a₁ - c * f₁ * b₁ -
      c * t₂ * a₂ - c * f₂ * b₂ - c * t₃ * a₃ - c * f₃ * b₃
  have := mul_le_mul_of_nonneg_left hδ hL
  linarith

/-- **鏡像の距離での不等式**（補題 2・3(a)・5。`PROOF_I.md` §7 の「全部の対が (内)」の計算。
接地点が線分の内側という条件は、鏡像の距離で書けば要らない）。 -/
theorem mirror_bound {x₁ h₁ x₂ h₂ x₃ h₃ L s c : ℝ} (H₁ : 0 ≤ h₁) (H₂ : 0 ≤ h₂) (H₃ : 0 ≤ h₃)
    (hL : 0 ≤ L) (hs0 : 0 < s) (hs1 : s ≤ 1 / 3) (hcs : c ^ 2 + s ^ 2 = 1) :
    c * (len (x₁ - x₂) (h₁ + h₂) + len (x₁ - x₃) (h₁ + h₃) + len (x₂ - x₃) (h₂ + h₃)) +
        3 * s * L ≤
      (len x₁ h₁ + len (x₁ - L) h₁) + (len x₂ h₂ + len (x₂ - L) h₂) +
        (len x₃ h₃ + len (x₃ - L) h₃) := by
  obtain ⟨t₁, f₁, u₁, a₁, b₁, g₁⟩ := len_unit (x₁ - x₂) (h₁ + h₂)
  obtain ⟨t₂, f₂, u₂, a₂, b₂, g₂⟩ := len_unit (x₁ - x₃) (h₁ + h₃)
  obtain ⟨t₃, f₃, u₃, a₃, b₃, g₃⟩ := len_unit (x₂ - x₃) (h₂ + h₃)
  have G₁ := g₁ (by positivity)
  have G₂ := g₂ (by positivity)
  have G₃ := g₃ (by positivity)
  generalize len (x₁ - x₂) (h₁ + h₂) = r₁ at *
  generalize len (x₁ - x₃) (h₁ + h₃) = r₂ at *
  generalize len (x₂ - x₃) (h₂ + h₃) = r₃ at *
  have v₁ : (-t₁) ^ 2 + f₁ ^ 2 = 1 := by rw [neg_sq]; exact u₁
  have v₂ : (-t₂) ^ 2 + f₂ ^ 2 = 1 := by rw [neg_sq]; exact u₂
  have v₃ : (-t₃) ^ 2 + f₃ ^ 2 = 1 := by rw [neg_sq]; exact u₃
  by_cases c1 : f₁ ≤ f₂ ∧ f₁ ≤ f₃
  · exact mirror_aux hL hs0 hs1 hcs u₁ u₂ u₃ a₁ b₁ a₂ b₂ a₃ b₃ G₁ c1.1 c1.2
  by_cases c2 : f₂ ≤ f₁ ∧ f₂ ≤ f₃
  · -- 並べ替え (1,3,2)
    have := mirror_aux hL hs0 hs1 hcs u₂ u₁ v₃ a₂ b₂ a₁ b₁
      (by linarith : x₃ - x₂ = r₃ * -t₃) (by linarith : h₃ + h₂ = r₃ * f₃) G₂ c2.1 c2.2
    linarith
  · -- 並べ替え (2,3,1)
    have c3 : f₃ ≤ f₁ ∧ f₃ ≤ f₂ := by
      rw [not_and_or, not_le, not_le] at c1 c2
      constructor <;> rcases c1 with h | h <;> rcases c2 with h' | h' <;> linarith
    have := mirror_aux hL hs0 hs1 hcs u₃ v₁ v₂ a₃ b₃
      (by linarith : x₂ - x₁ = r₁ * -t₁) (by linarith : h₂ + h₁ = r₁ * f₁)
      (by linarith : x₃ - x₁ = r₂ * -t₂) (by linarith : h₃ + h₁ = r₂ * f₂) G₃ c3.1 c3.2
    linarith

/-- 鏡像の直線が底辺を切る点の重み（h = k = 0 のときは 1/2）。 -/
noncomputable def wt (h k : ℝ) : ℝ := if h + k = 0 then 1 / 2 else k / (h + k)

lemma wt_spec {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    0 ≤ wt h k ∧ wt h k ≤ 1 ∧ wt h k * h = (1 - wt h k) * k := by
  unfold wt
  split_ifs with H
  · have : h = 0 := by linarith
    have : k = 0 := by linarith
    subst_vars; norm_num
  · have : 0 < h + k := lt_of_le_of_ne (by positivity) (Ne.symm H)
    refine ⟨by positivity, (div_le_one this).2 (by linarith), ?_⟩
    field_simp; ring

lemma wt_comm (h k : ℝ) : wt k h = 1 - wt h k := by
  unfold wt
  rw [add_comm k h]
  split_ifs with H
  · norm_num
  · field_simp; ring

/-- 接地点（鏡像の直線が底辺を切る点を [0, L] に切り詰めたもの）。 -/
noncomputable def gnd (L h k x y : ℝ) : ℝ := max 0 (min L (wt h k * x + (1 - wt h k) * y))

/-- 接地点を経由する距離（[0, L] の上の点を経由する距離の最小：`rho_le`）。 -/
noncomputable def rho (L h k x y : ℝ) : ℝ :=
  len (x - gnd L h k x y) h + len (y - gnd L h k x y) k

lemma gnd_mem {L : ℝ} (hL : 0 ≤ L) (h k x y : ℝ) : 0 ≤ gnd L h k x y ∧ gnd L h k x y ≤ L :=
  ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩

lemma rho_comm (L h k x y : ℝ) : rho L k h y x = rho L h k x y := by
  have : gnd L k h y x = gnd L h k x y := by
    unfold gnd; rw [wt_comm h k]; congr 2; ring
  unfold rho; rw [this, add_comm]

lemma rho_reflect {L : ℝ} (hL : 0 ≤ L) (h k x y : ℝ) :
    rho L h k (L - x) (L - y) = rho L h k x y := by
  have : gnd L h k (L - x) (L - y) = L - gnd L h k x y := by
    unfold gnd
    rw [show wt h k * (L - x) + (1 - wt h k) * (L - y) =
      L - (wt h k * x + (1 - wt h k) * y) by ring]
    generalize wt h k * x + (1 - wt h k) * y = m
    rcases le_total m 0 with h0 | h0
    · rw [min_eq_left (by linarith), max_eq_right hL, min_eq_right (by linarith),
        max_eq_left h0, sub_zero]
    · rcases le_total L m with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h1,
          max_eq_right hL, sub_self]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h1,
          max_eq_right h0]
  unfold rho
  rw [this, show L - x - (L - gnd L h k x y) = -(x - gnd L h k x y) by ring,
    show L - y - (L - gnd L h k x y) = -(y - gnd L h k x y) by ring, len_neg, len_neg]

/-- 直線の上の鏡像の点を経由する距離は、鏡像の距離に等しい。 -/
lemma mirror_eq {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (x y : ℝ) :
    len (x - (wt h k * x + (1 - wt h k) * y)) h + len (y - (wt h k * x + (1 - wt h k) * y)) k =
      len (x - y) (h + k) := by
  obtain ⟨w0, w1, w⟩ := wt_spec hh hk
  generalize wt h k = θ at *
  have e1 : len (x - (θ * x + (1 - θ) * y)) h = (1 - θ) * len (x - y) (h + k) := by
    rw [← len_smul (by linarith)]; congr 1
    · ring
    · linarith
  have e2 : len (y - (θ * x + (1 - θ) * y)) k = θ * len (x - y) (h + k) := by
    rw [← len_smul w0, ← len_neg]; congr 1
    · ring
    · linarith
  rw [e1, e2]; ring

lemma mirror_le (h k x y τ : ℝ) : len (x - y) (h + k) ≤ len (x - τ) h + len (y - τ) k := by
  have := len_tri (x - τ) (-(y - τ)) h k
  rwa [len_neg, show x - τ + -(y - τ) = x - y by ring] at this

/-- 接地点が切り詰められていなければ、`rho` は鏡像の距離。 -/
lemma rho_inner {L h k x y : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (h0 : 0 ≤ wt h k * x + (1 - wt h k) * y) (h1 : wt h k * x + (1 - wt h k) * y ≤ L) :
    rho L h k x y = len (x - y) (h + k) := by
  have : gnd L h k x y = wt h k * x + (1 - wt h k) * y := by
    unfold gnd; rw [min_eq_right h1, max_eq_right h0]
  unfold rho; rw [this]; exact mirror_eq hh hk x y

/-- 左の端点で止まるとき。 -/
lemma rho_left {L h k x y : ℝ} (hL : 0 ≤ L) (h0 : wt h k * x + (1 - wt h k) * y ≤ 0) :
    rho L h k x y = len x h + len y k := by
  have : gnd L h k x y = 0 := by
    unfold gnd; rw [min_eq_right (by linarith), max_eq_left h0]
  unfold rho; rw [this, sub_zero, sub_zero]

private lemma rho_le_left {L h k x y τ : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hτ : 0 ≤ τ) (h0 : wt h k * x + (1 - wt h k) * y < 0) :
    rho L h k x y ≤ len (x - τ) h + len (y - τ) k := by
  rw [rho_left hL h0.le]
  have M := mirror_eq hh hk x y
  have M' := mirror_le h k x y τ
  generalize wt h k * x + (1 - wt h k) * y = m at *
  have hd : 0 < τ - m := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = -m / (τ - m) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) hd.le
  have l1 : l ≤ 1 := by rw [hl]; exact (div_le_one hd).2 (by linarith)
  have e : l * (τ - m) = -m := by rw [hl]; exact div_mul_cancel₀ _ hd.ne'
  have a1 := len_convex l0 l1 (x - m) (x - τ) h
  have a2 := len_convex l0 l1 (y - m) (y - τ) k
  rw [show (1 - l) * (x - m) + l * (x - τ) = x by linear_combination -e] at a1
  rw [show (1 - l) * (y - m) + l * (y - τ) = y by linear_combination -e] at a2
  nlinarith

/-- `rho` は、[0, L] の上のどの点を経由する距離よりも大きくない。 -/
lemma rho_le {L h k x y τ : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ L) :
    rho L h k x y ≤ len (x - τ) h + len (y - τ) k := by
  have hL : 0 ≤ L := hτ0.trans hτ1
  by_cases h0 : wt h k * x + (1 - wt h k) * y < 0
  · exact rho_le_left hL hh hk hτ0 h0
  by_cases h1 : L < wt h k * x + (1 - wt h k) * y
  · have := rho_le_left (x := L - x) (y := L - y) (τ := L - τ) hL hh hk (by linarith)
      (by nlinarith)
    rw [rho_reflect hL, show L - x - (L - τ) = -(x - τ) by ring,
      show L - y - (L - τ) = -(y - τ) by ring, len_neg, len_neg] at this
    exact this
  · rw [rho_inner hh hk (not_lt.1 h0) (not_lt.1 h1)]
    exact mirror_le h k x y τ

/-- 差（右辺 − 左辺）のうち、1 点の横座標 x に関わる部分。 -/
noncomputable def phi (L c h k l x y z : ℝ) : ℝ :=
  len x h + len (x - L) h - c * rho L h k x y - c * rho L h l x z

/-- 左の端点で止まる対があり x < 0 なら、x を右へ動かして差を真に減らせる。 -/
lemma step_left {L c h k l x y : ℝ} (z : ℝ) (hL : 0 < L) (c0 : 0 ≤ c) (c1 : c < 1)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ l) (hx : x < 0)
    (hm : wt h k * x + (1 - wt h k) * y < 0) :
    ∃ x', x < x' ∧ x' ≤ 0 ∧ phi L c h k l x' y z < phi L c h k l x y z := by
  obtain ⟨w0, w1, -⟩ := wt_spec hh hk
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε, 0 < ε ∧ ε ≤ -x ∧ ε ≤ -(wt h k * x + (1 - wt h k) * y) :=
    ⟨min (-x) (-(wt h k * x + (1 - wt h k) * y)), lt_min (by linarith) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  refine ⟨x + ε, by linarith, by linarith, ?_⟩
  have hm' : wt h k * (x + ε) + (1 - wt h k) * y ≤ 0 := by nlinarith
  unfold phi
  rw [rho_left hL.le hm.le, rho_left hL.le hm']
  obtain ⟨g0, g1⟩ := gnd_mem hL.le h l (x + ε) z
  have R := rho_le (x := x) (y := z) hh hl g0 g1
  have R' : rho L h l (x + ε) z =
    len (x + ε - gnd L h l (x + ε) z) h + len (z - gnd L h l (x + ε) z) l := rfl
  have Q := len_quad h (by linarith : x < x + ε) g1
  have A : len (x + ε) h ≤ len x h := len_mono h (by nlinarith)
  have B : len (x + ε - L) h < len (x - L) h := len_strict h (by nlinarith)
  have C : rho L h l x z - rho L h l (x + ε) z ≤ len (x - L) h - len (x + ε - L) h := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left C c0,
    mul_nonneg (sub_nonneg.2 c1.le) (sub_nonneg.2 A), mul_pos (sub_pos.2 c1) (sub_pos.2 B)]

lemma phi_reflect {L : ℝ} (hL : 0 ≤ L) (c h k l x y z : ℝ) :
    phi L c h k l (L - x) (L - y) (L - z) = phi L c h k l x y z := by
  unfold phi
  rw [rho_reflect hL, rho_reflect hL, show L - x - L = -x by ring, len_neg,
    show L - x = -(x - L) by ring, len_neg]
  ring

lemma step_right {L c h k l x y : ℝ} (z : ℝ) (hL : 0 < L) (c0 : 0 ≤ c) (c1 : c < 1)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ l) (hx : L < x)
    (hm : L < wt h k * x + (1 - wt h k) * y) :
    ∃ x', x' < x ∧ L ≤ x' ∧ phi L c h k l x' y z < phi L c h k l x y z := by
  obtain ⟨x', h1, h2, h3⟩ := step_left (x := L - x) (y := L - y) (L - z) hL c0 c1 hh hk hl
    (by linarith) (by nlinarith)
  refine ⟨L - x', by linarith, by linarith, ?_⟩
  rw [phi_reflect hL.le] at h3
  rw [← phi_reflect hL.le, sub_sub_cancel]
  exact h3

/-- 1 点ずつ動かしても差が減らない配置では、端点止まりの対は無い（`rho` ＝鏡像の距離）。 -/
lemma pair_inner {L c h k l l' x y z z' R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (c0 : 0 ≤ c) (c1 : c < 1) (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (hx : x ∈ Set.Icc (-R) (L + R)) (hy : y ∈ Set.Icc (-R) (L + R))
    (m₁ : ∀ x' ∈ Set.Icc (-R) (L + R), phi L c h k l x y z ≤ phi L c h k l x' y z)
    (m₂ : ∀ y' ∈ Set.Icc (-R) (L + R), phi L c k h l' y x z' ≤ phi L c k h l' y' x z') :
    rho L h k x y = len (x - y) (h + k) := by
  obtain ⟨w0, w1, -⟩ := wt_spec hh hk
  have E : wt k h * y + (1 - wt k h) * x = wt h k * x + (1 - wt h k) * y := by
    rw [wt_comm h k]; ring
  apply rho_inner hh hk
  · by_contra H
    push Not at H
    by_cases h0 : x < 0
    · obtain ⟨x', i1, i2, i3⟩ := step_left z hL c0 c1 hh hk hl h0 H
      exact absurd (m₁ x' ⟨by linarith [hx.1], by linarith⟩) (not_le.2 i3)
    · have h0' : y < 0 := by
        by_contra hy0
        exact absurd (add_nonneg (mul_nonneg w0 (not_lt.1 h0))
          (mul_nonneg (sub_nonneg.2 w1) (not_lt.1 hy0))) (not_le.2 H)
      obtain ⟨y', i1, i2, i3⟩ := step_left z' hL c0 c1 hk hh hl' h0' (E ▸ H)
      exact absurd (m₂ y' ⟨by linarith [hy.1], by linarith⟩) (not_le.2 i3)
  · by_contra H
    push Not at H
    by_cases h0 : L < x
    · obtain ⟨x', i1, i2, i3⟩ := step_right z hL c0 c1 hh hk hl h0 H
      exact absurd (m₁ x' ⟨by linarith, by linarith [hx.2]⟩) (not_le.2 i3)
    · have h0' : L < y := by
        by_contra hy0
        nlinarith [mul_nonneg w0 (sub_nonneg.2 (not_lt.1 h0)),
          mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 (not_lt.1 hy0))]
      obtain ⟨y', i1, i2, i3⟩ := step_right z' hL c0 c1 hk hh hl' h0' (E ▸ H)
      exact absurd (m₂ y' ⟨by linarith, by linarith [hy.2]⟩) (not_le.2 i3)

lemma rho_continuous (L h k : ℝ) : Continuous fun v : ℝ × ℝ => rho L h k v.1 v.2 := by
  unfold rho gnd len
  fun_prop

/-- **平面の不等式 (I')、弧の sin φ ≤ 1/3 の部分**（端点止まりを含む全部の配置）。 -/
theorem plane_bound {h₁ h₂ h₃ L s c : ℝ} (x₁ x₂ x₃ : ℝ)
    (H₁ : 0 ≤ h₁) (H₂ : 0 ≤ h₂) (H₃ : 0 ≤ h₃)
    (hL : 0 < L) (hs0 : 0 < s) (hs1 : s ≤ 1 / 3) (c0 : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) :
    c * (rho L h₁ h₂ x₁ x₂ + rho L h₁ h₃ x₁ x₃ + rho L h₂ h₃ x₂ x₃) + 3 * s * L ≤
      (len x₁ h₁ + len (x₁ - L) h₁) + (len x₂ h₂ + len (x₂ - L) h₂) +
        (len x₃ h₃ + len (x₃ - L) h₃) := by
  have c1 : c < 1 := by nlinarith
  obtain ⟨R, hR⟩ : ∃ R, R = |x₁| + |x₂| + |x₃| := ⟨_, rfl⟩
  have p₁ := abs_nonneg x₁
  have p₂ := abs_nonneg x₂
  have p₃ := abs_nonneg x₃
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have M₁ : x₁ ∈ Set.Icc (-R) (L + R) :=
    ⟨by linarith [neg_abs_le x₁], by linarith [le_abs_self x₁]⟩
  have M₂ : x₂ ∈ Set.Icc (-R) (L + R) :=
    ⟨by linarith [neg_abs_le x₂], by linarith [le_abs_self x₂]⟩
  have M₃ : x₃ ∈ Set.Icc (-R) (L + R) :=
    ⟨by linarith [neg_abs_le x₃], by linarith [le_abs_self x₃]⟩
  let G : ℝ × ℝ × ℝ → ℝ := fun v =>
    (len v.1 h₁ + len (v.1 - L) h₁) + (len v.2.1 h₂ + len (v.2.1 - L) h₂) +
        (len v.2.2 h₃ + len (v.2.2 - L) h₃) -
      c * (rho L h₁ h₂ v.1 v.2.1 + rho L h₁ h₃ v.1 v.2.2 + rho L h₂ h₃ v.2.1 v.2.2)
  have hG : Continuous G := by
    have r1 : Continuous fun v : ℝ × ℝ × ℝ => rho L h₁ h₂ v.1 v.2.1 :=
      (rho_continuous L h₁ h₂).comp (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ => (v.1, v.2.1))
    have r2 : Continuous fun v : ℝ × ℝ × ℝ => rho L h₁ h₃ v.1 v.2.2 :=
      (rho_continuous L h₁ h₃).comp (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ => (v.1, v.2.2))
    have r3 : Continuous fun v : ℝ × ℝ × ℝ => rho L h₂ h₃ v.2.1 v.2.2 :=
      (rho_continuous L h₂ h₃).comp
        (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ => (v.2.1, v.2.2))
    refine Continuous.sub ?_ (continuous_const.mul ((r1.add r2).add r3))
    unfold len
    fun_prop
  obtain ⟨⟨y₁, y₂, y₃⟩, ⟨N₁, N₂, N₃⟩, hmin⟩ :=
    ((isCompact_Icc (a := -R) (b := L + R)).prod
      ((isCompact_Icc (a := -R) (b := L + R)).prod
        (isCompact_Icc (a := -R) (b := L + R)))).exists_isMinOn
      ⟨(x₁, x₂, x₃), M₁, M₂, M₃⟩ hG.continuousOn
  dsimp only at N₁ N₂ N₃
  have hmin' : ∀ v₁ ∈ Set.Icc (-R) (L + R), ∀ v₂ ∈ Set.Icc (-R) (L + R),
      ∀ v₃ ∈ Set.Icc (-R) (L + R), G (y₁, y₂, y₃) ≤ G (v₁, v₂, v₃) :=
    fun v₁ a v₂ b v₃ d => hmin (a := (v₁, v₂, v₃)) ⟨a, b, d⟩
  dsimp only [G] at hmin'
  have q₁ : ∀ v ∈ Set.Icc (-R) (L + R),
      phi L c h₁ h₂ h₃ y₁ y₂ y₃ ≤ phi L c h₁ h₂ h₃ v y₂ y₃ := by
    intro v hv; have := hmin' v hv y₂ N₂ y₃ N₃; unfold phi; linarith
  have q₂ : ∀ v ∈ Set.Icc (-R) (L + R),
      phi L c h₂ h₁ h₃ y₂ y₁ y₃ ≤ phi L c h₂ h₁ h₃ v y₁ y₃ := by
    intro v hv; have := hmin' y₁ N₁ v hv y₃ N₃; unfold phi
    rw [rho_comm L h₁ h₂ y₁ y₂, rho_comm L h₁ h₂ y₁ v]; linarith
  have q₃ : ∀ v ∈ Set.Icc (-R) (L + R),
      phi L c h₃ h₁ h₂ y₃ y₁ y₂ ≤ phi L c h₃ h₁ h₂ v y₁ y₂ := by
    intro v hv; have := hmin' y₁ N₁ y₂ N₂ v hv; unfold phi
    rw [rho_comm L h₁ h₃ y₁ y₃, rho_comm L h₁ h₃ y₁ v, rho_comm L h₂ h₃ y₂ y₃,
      rho_comm L h₂ h₃ y₂ v]; linarith
  have swap : ∀ h k l x y z, phi L c h k l x y z = phi L c h l k x z y := by
    intros; unfold phi; ring
  have e12 := pair_inner hL hR0 c0 c1 H₁ H₂ H₃ H₃ N₁ N₂ q₁ q₂
  have e13 := pair_inner hL hR0 c0 c1 H₁ H₃ H₂ H₂ N₁ N₃
    (fun v hv => by rw [swap, swap _ _ _ v]; exact q₁ v hv) q₃
  have e23 := pair_inner hL hR0 c0 c1 H₂ H₃ H₁ H₁ N₂ N₃
    (fun v hv => by rw [swap, swap _ _ _ v]; exact q₂ v hv)
    (fun v hv => by rw [swap, swap _ _ _ v]; exact q₃ v hv)
  have fin := mirror_bound (x₁ := y₁) (x₂ := y₂) (x₃ := y₃) H₁ H₂ H₃ hL.le hs0 hs1 hcs
  have := hmin' x₁ M₁ x₂ M₂ x₃ M₃
  rw [e12, e13, e23] at this
  linarith

/-- 比較三角形の座標：p = (0,0)、q = (L,0)、a = (x,h)。 -/
lemma exists_coord (a : X) {p q : X} (hD : 0 < dist p q) :
    ∃ x h : ℝ, 0 ≤ h ∧ len x h = dist a p ∧ len (x - dist p q) h = dist a q := by
  have t1 := dist_triangle a p q
  have t2 := dist_triangle a q p
  have t3 := dist_triangle p a q
  rw [dist_comm q p] at t2
  rw [dist_comm p a] at t3
  have u0 : 0 ≤ dist a p := dist_nonneg
  have v0 : 0 ≤ dist a q := dist_nonneg
  generalize dist a p = u at *
  generalize dist a q = v at *
  generalize dist p q = L at *
  obtain ⟨x, hx⟩ : ∃ x, x = (u ^ 2 - v ^ 2 + L ^ 2) / (2 * L) := ⟨_, rfl⟩
  have e : x * (2 * L) = u ^ 2 - v ^ 2 + L ^ 2 := by
    rw [hx]; exact div_mul_cancel₀ _ (by positivity)
  have b1 : x ≤ u := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * L)
    nlinarith
  have b2 : -u ≤ x := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * L)
    nlinarith
  have hn : 0 ≤ u ^ 2 - x ^ 2 := by nlinarith
  refine ⟨x, √(u ^ 2 - x ^ 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · unfold len
    rw [Real.sq_sqrt hn, show x ^ 2 + (u ^ 2 - x ^ 2) = u ^ 2 by ring, Real.sqrt_sq u0]
  · unfold len
    rw [Real.sq_sqrt hn, show (x - L) ^ 2 + (u ^ 2 - x ^ 2) = v ^ 2 by linear_combination -e,
      Real.sqrt_sq v0]

/-- 平面への還元：dist a b ≤ `rho`。使うのは接地点の比での `CN` と三角不等式だけ。 -/
lemma dist_le_rho {M : Type*} [MetricSpace M] (hM : HasCN M) {a b p q : M} (hD : 0 < dist p q)
    {x h y k : ℝ} (a1 : len x h = dist a p) (a2 : len (x - dist p q) h = dist a q)
    (b1 : len y k = dist b p) (b2 : len (y - dist p q) k = dist b q) :
    dist a b ≤ rho (dist p q) h k x y := by
  obtain ⟨g0, g1⟩ := gnd_mem hD.le h k x y
  unfold rho
  generalize gnd (dist p q) h k x y = g at *
  obtain ⟨o, ho⟩ := hM p q (g / dist p q) (by positivity) ((div_le_one hD).2 g1)
  have hg : g / dist p q * dist p q = g := div_mul_cancel₀ _ hD.ne'
  have aux : ∀ (d : M) (x h : ℝ), len x h = dist d p → len (x - dist p q) h = dist d q →
      dist d o ≤ len (x - g) h := by
    intro d x h e1 e2
    have h1 := ho d
    rw [← e1, ← e2, len_sq, len_sq] at h1
    refine le_of_sq_le' (len_nonneg _ _) ?_
    rw [len_sq]
    generalize g / dist p q = t at *
    rw [← hg]
    nlinarith
  have := dist_triangle a o b
  rw [dist_comm o b] at this
  linarith [aux a x h a1 a2, aux b y k b1 b2]

/-- **楕円の弧 (c, 3s)、0 ≤ s ≤ 1/3**（`PROOF_I.md` 定理 1）：一般の 5 点、対称性の仮定なし。 -/
theorem arc_bound {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (c s : ℝ) (c0 : 0 ≤ c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) (hcs : c ^ 2 + s ^ 2 = 1) :
    c * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + 3 * s * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  have c1 : c ≤ 1 := by nlinarith
  rcases eq_or_lt_of_le hs0 with hs | hs
  · have := tri_region a₁ a₂ a₃ p q c 0 c0 le_rfl (by linarith)
    rw [← hs]; linarith
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p q) with hD | hD
  · have := tri_region a₁ a₂ a₃ p q c 0 c0 le_rfl (by linarith)
    rw [← hD] at this ⊢; linarith
  obtain ⟨x₁, h₁, H₁, A₁, B₁⟩ := exists_coord a₁ hD
  obtain ⟨x₂, h₂, H₂, A₂, B₂⟩ := exists_coord a₂ hD
  obtain ⟨x₃, h₃, H₃, A₃, B₃⟩ := exists_coord a₃ hD
  have P := plane_bound x₁ x₂ x₃ H₁ H₂ H₃ hD hs hs1 c0 hcs
  have R12 := dist_le_rho hM hD A₁ B₁ A₂ B₂
  have R13 := dist_le_rho hM hD A₁ B₁ A₃ B₃
  have R23 := dist_le_rho hM hD A₂ B₂ A₃ B₃
  rw [A₁, B₁, A₂, B₂, A₃, B₃] at P
  rw [dist_comm a₁ a₃] at R13
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add R12 R13) R23) c0
  linarith

/-- **接点 (2√2/3, 1)、一般の 5 点**（分母を払った形。`symmetric_tangent` から対称性の仮定を
外したもの）。 -/
theorem tangent_point {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M) :
    2 * √2 * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + 3 * dist p q ≤
      3 * ((dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h := arc_bound hM a₁ a₂ a₃ p q (2 * √2 / 3) (1 / 3) (by positivity) (by norm_num) le_rfl
    (by nlinarith)
  linarith

/-- **範囲 R₁ の全体、一般の 5 点**（`PROOF_I.md` 系 2）。R₁ は (0,0)・(1,0)・(0,3) と
弧 (cos φ, 3 sin φ)、sin φ ≤ 1/3 の凸包。記録の主張の範囲 x² + z²/9 ≤ 1、2x + z ≤ 3 のうち、
接点と (0,3) を結ぶ弦の外側（1 < z の薄い部分）は、ここでは証明していない。 -/
theorem region_R1 {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (x z : ℝ) (_hx : 0 ≤ x) (hz : 0 ≤ z) (hell : x ^ 2 + z ^ 2 / 9 ≤ 1)
    (hch : 3 * x + √2 * z ≤ 3 * √2) :
    x * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + z * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  have hP : 0 ≤ dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁ := by positivity
  rcases le_total z 1 with h1 | h1
  · have hn : 0 ≤ 1 - (z / 3) ^ 2 := by nlinarith
    have hc := Real.sq_sqrt hn
    have hxc : x ≤ √(1 - (z / 3) ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h := arc_bound hM a₁ a₂ a₃ p q (√(1 - (z / 3) ^ 2)) (z / 3) (Real.sqrt_nonneg _)
      (by positivity) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right hxc hP
    linarith
  · have hz3 : z ≤ 3 := by nlinarith [sq_nonneg x]
    have h := tangent_point hM a₁ a₂ a₃ p q
    have h' := tri_region a₁ a₂ a₃ p q 0 3 le_rfl (by norm_num) (by norm_num)
    have hxc : x ≤ √2 * (3 - z) / 3 := by linarith
    have := mul_le_mul_of_nonneg_right hxc hP
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (3 - z) / 6),
      mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ (z - 1) / 2)]

end DIMENTION.KThreeTwo
