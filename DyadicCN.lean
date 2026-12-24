import Mathlib

/-!
# 二進の割合の点と CAT(0) の比較不等式

中点不等式（CN 不等式）を満たす中点がいつでも取れる距離空間では、二進の割合 `k / 2 ^ n` の点も
CAT(0) の比較不等式 `CN` を満たすように取れる。応用として重みつきの四点不等式を示す。
完備性は使わない（したがって二進でない割合の点の存在は述べない）。

`IsMid`・`HasMid` は `DIMENTION/LatticeRigid.lean` の定義の写し（import できないため）。
-/

namespace DIMENTION.DyadicCN

variable {X : Type*} [MetricSpace X]

/-- `m` は `x, y` の中点で、CN 不等式を満たす（`LatticeRigid.lean` の写し）。 -/
def IsMid (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも CN 不等式を満たす中点がある（`LatticeRigid.lean` の写し）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop := ∀ x y : X, ∃ m, IsMid m x y

/-- `p` は `x` から `y` へ割合 `t` の点で、CAT(0) の比較不等式を満たす。 -/
def CN (p x y : X) (t : ℝ) : Prop :=
  ∀ z : X, dist z p ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

/-! ## 中点と割合 1/2 -/

theorem isMid_iff_cn_half {m x y : X} : IsMid m x y ↔ CN m x y (1 / 2) := by
  constructor <;> intro h z <;> have := h z <;> linarith

/-- 割合 0 の点は `x` 自身。 -/
theorem cn_zero (x y : X) : CN x x y 0 := by
  intro z
  simp

/-- 割合 1 の点は `y` 自身。 -/
theorem cn_one (x y : X) : CN y x y 1 := by
  intro z
  simp

/-! ## 端点までの距離 -/

theorem cn_dist {p x y : X} {t : ℝ} (hp : CN p x y t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist x p = t * dist x y ∧ dist y p = (1 - t) * dist x y := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have h1 : dist x p ≤ t * dist x y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ht0 hd)
    have := hp x
    rw [dist_self] at this
    linarith
  have h2 : dist y p ≤ (1 - t) * dist x y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) hd)
    have := hp y
    rw [dist_self, dist_comm y x] at this
    linarith
  have h3 := dist_triangle_right x y p
  constructor <;> linarith

theorem isMid_dist {m x y : X} (h : IsMid m x y) :
    dist x m = dist x y / 2 ∧ dist y m = dist x y / 2 := by
  obtain ⟨h1, h2⟩ := cn_dist (isMid_iff_cn_half.1 h) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- 割合 `s ≤ t` の 2 点の距離は `(t - s) * d(x, y)`。 -/
theorem cn_pair_dist {p q x y : X} {s t : ℝ} (hp : CN p x y s) (hq : CN q x y t)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    dist p q = (t - s) * dist x y := by
  have hd : 0 ≤ dist x y := dist_nonneg
  obtain ⟨p1, _⟩ := cn_dist hp hs0 (hst.trans ht1)
  obtain ⟨q1, q2⟩ := cn_dist hq (hs0.trans hst) ht1
  have hle : dist p q ≤ (t - s) * dist x y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) hd)
    have := hp q
    rw [dist_comm q x, dist_comm q y, q1, q2, dist_comm q p] at this
    linarith
  have h1 := dist_triangle x p q
  have h2 := dist_triangle_right x y q
  linarith

/-! ## 中点を取る操作 -/

theorem cn_mid {m p q x y : X} {s t : ℝ} (hp : CN p x y s) (hq : CN q x y t)
    (hm : IsMid m p q) (hpq : dist p q ^ 2 = (t - s) ^ 2 * dist x y ^ 2) :
    CN m x y ((s + t) / 2) := by
  intro z
  have h1 := hp z
  have h2 := hq z
  have h3 := hm z
  rw [hpq] at h3
  linarith

theorem cn_quarter {q m x y : X} (hm : IsMid m x y) (hq : IsMid q x m) :
    CN q x y (1 / 4) := by
  have h := cn_mid (cn_zero x y) (isMid_iff_cn_half.1 hm) hq
    (by rw [(isMid_dist hm).1]; ring)
  have e : ((0 : ℝ) + 1 / 2) / 2 = 1 / 4 := by norm_num
  rwa [e] at h

/-- 中点がいつでも取れる空間では、どの二進の割合にも比較不等式を満たす点がある。 -/
theorem cn_dyadic (hX : HasMid X) (x y : X) (n : ℕ) (k : ℕ) (hk : k ≤ 2 ^ n) :
    ∃ p : X, CN p x y ((k : ℝ) / 2 ^ n) := by
  induction n generalizing k with
  | zero =>
    have hk' : k ≤ 1 := by simpa using hk
    interval_cases k
    · exact ⟨x, by simpa using cn_zero x y⟩
    · exact ⟨y, by simpa using cn_one x y⟩
  | succ n ih =>
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [pow_succ] at hk
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · obtain ⟨p, hp⟩ := ih j (by omega)
      refine ⟨p, ?_⟩
      have e : ((2 * j : ℕ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
        push_cast
        field_simp
        ring
      rwa [e]
    · have hj : j + 1 ≤ 2 ^ n := by omega
      obtain ⟨p, hp⟩ := ih j (by omega)
      obtain ⟨q, hq⟩ := ih (j + 1) hj
      obtain ⟨m, hm⟩ := hX p q
      have hpq := cn_pair_dist hp hq (by positivity)
        (by gcongr; simp) ((div_le_one h2).2 (by exact_mod_cast hj))
      refine ⟨m, ?_⟩
      have h := cn_mid hp hq hm (by rw [hpq]; ring)
      have e : ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1)
          = ((j : ℝ) / 2 ^ n + ((j + 1 : ℕ) : ℝ) / 2 ^ n) / 2 := by
        push_cast
        field_simp
        ring
      rwa [e]

/-! ## 重みつきの四点不等式 -/

/-- 三角不等式と重みつきの相加相乗平均：`w (1-w) d(a,b)² ≤ (1-w) d(a,p)² + w d(b,p)²`。 -/
theorem weighted_triangle_sq (a b p : X) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w * (1 - w) * dist a b ^ 2 ≤ (1 - w) * dist a p ^ 2 + w * dist b p ^ 2 := by
  have h1 : dist a b ^ 2 ≤ (dist a p + dist b p) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_triangle_right a b p) 2
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw0 (sub_nonneg.2 hw1))
  have h3 := sq_nonneg ((1 - w) * dist a p - w * dist b p)
  linarith

/-- 割合 `t` の点が 1 つあれば成り立つ、2 つの重み `t, w` の四点不等式。 -/
theorem weighted_quad_of_cn {p A C : X} {t : ℝ} (hp : CN p A C t) (B D : X) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    t * (1 - t) * dist A C ^ 2 + w * (1 - w) * dist B D ^ 2 ≤
      (1 - w) * (1 - t) * dist A B ^ 2 + (1 - w) * t * dist B C ^ 2
        + w * t * dist C D ^ 2 + w * (1 - t) * dist D A ^ 2 := by
  have h1 := weighted_triangle_sq B D p hw0 hw1
  have h2 := mul_le_mul_of_nonneg_left (hp B) (sub_nonneg.2 hw1)
  have h3 := mul_le_mul_of_nonneg_left (hp D) hw0
  rw [dist_comm B A] at h2
  rw [dist_comm D C] at h3
  linarith

/-- 二進の重み `t = k / 2 ^ n` の四点不等式（強い形）。`t = 1/2` で通常の四点不等式の 1/4 倍。 -/
theorem weighted_quad_dyadic_sharp (hX : HasMid X) (A B C D : X) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    let t : ℝ := (k : ℝ) / 2 ^ n
    t * (1 - t) * (dist A C ^ 2 + dist B D ^ 2) ≤
      (1 - t) ^ 2 * dist A B ^ 2 + t * (1 - t) * dist B C ^ 2
        + t ^ 2 * dist C D ^ 2 + t * (1 - t) * dist D A ^ 2 := by
  intro t
  obtain ⟨p, hp⟩ := cn_dyadic hX A C n k hk
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hk)
  have h := weighted_quad_of_cn (t := t) hp B D ht0 ht1
  linarith

/-- `t = 1/2` の場合：通常の四点不等式。 -/
theorem quad_of_hasMid (hX : HasMid X) (A B C D : X) :
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 := by
  have h := weighted_quad_dyadic_sharp hX A B C D 1 1 (by norm_num)
  norm_num at h
  linarith

/-- 依頼文の係数の形は、三角不等式だけから任意の距離空間・任意の `t ∈ [0,1]` で成り立つ
（曲率の条件を含まない）。 -/
theorem weighted_quad_metric (A B C D : X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - t) * (dist A C ^ 2 + dist B D ^ 2) ≤
      t * dist A B ^ 2 + (1 - t) * dist B C ^ 2
        + t * dist C D ^ 2 + (1 - t) * dist D A ^ 2 := by
  have h1 := weighted_triangle_sq C A B ht0 ht1
  have h2 := weighted_triangle_sq A C D ht0 ht1
  have h3 := weighted_triangle_sq D B A ht0 ht1
  have h4 := weighted_triangle_sq B D C ht0 ht1
  rw [dist_comm C A, dist_comm C B] at h1
  rw [dist_comm A D] at h2
  rw [dist_comm D B, dist_comm B A] at h3
  rw [dist_comm D C] at h4
  linarith

/-- 依頼文の式そのまま。`HasMid` は使わない（`weighted_quad_metric`）。
`t = 1/2` では通常の四点不等式より右辺が 2 倍弱い。強い形は `weighted_quad_dyadic_sharp`。 -/
theorem weighted_quad_dyadic (_hX : HasMid X) (A B C D : X) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    let t : ℝ := (k : ℝ) / 2 ^ n
    t * (1 - t) * (dist A C ^ 2 + dist B D ^ 2) ≤
      t * dist A B ^ 2 + (1 - t) * dist B C ^ 2
        + t * dist C D ^ 2 + (1 - t) * dist D A ^ 2 := by
  intro t
  exact weighted_quad_metric A B C D (by positivity)
    ((div_le_one (by positivity)).2 (by exact_mod_cast hk))

end DIMENTION.DyadicCN
