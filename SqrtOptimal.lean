import Mathlib

/-!
# 桂馬の安定性の `√ε` は最良

`DIMENTION/ApproxMid.lean` の `knight_stable`（6 点の 13 個の距離の二乗が誤差 `ε` 以内なら
`|d(A,F)² − 5| ≤ 12√ε`）の `√ε` を、`ε` の 1 次に改善できないことを例で示す。

例は、全角 `L = 2π + 2h` の錐点をひとつ持つ平坦な平面（円周の長さ `L` の円の上の Euclid 錐）で、
錐点を辺 `BE` の中点に置く。`ε = h²` で仮定が満たされ、`d(A,F)² ≤ 5 − 2h + h²/2` になる。

* `cone_hasMid`：`2π ≤ L` なら錐は `HasMid`。
* `sqrt_optimal`：`0 < ε ≤ 1/4` のすべてで、結論の誤差が `(7/4)√ε` 以上の例がある。
* `no_linear_bound`：`knight_stable` の結論を `C·ε` に置き換えた主張は、どの `C` でも偽。

3×3×3 の塊の版（`plane_knight_stable`・`space_diag_stable`）については何も述べていない。

既知との照合：例は `DIMENTION/STABILITY_NOTES.md` §1 の配置（`θ = 2h`）。
-/

open Real

namespace DIMENTION.SqrtOptimal

/-- 中点不等式を満たす点（写し、元：`ApproxMid.lean`）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある（写し、元：`ApproxMid.lean`）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-! ## 円周上の角度の余弦（`π` で頭打ち） -/

/-- 円周 `ℝ/Lℤ` の元の大きさを `π` で頭打ちにした角の余弦。 -/
noncomputable def cc {L : ℝ} (u : AddCircle L) : ℝ := cos (min π ‖u‖)

variable {L : ℝ}

theorem norm_coe (hL : 2 * π ≤ L) {t : ℝ} (ht : |t| ≤ L / 2) : ‖(t : AddCircle L)‖ = |t| := by
  have hp := pi_pos
  rw [AddCircle.norm_coe_eq_abs_iff L (by linarith), abs_of_pos (show 0 < L by linarith)]
  exact ht

theorem cc_coe (hL : 2 * π ≤ L) {t : ℝ} (ht : |t| ≤ π) : cc (t : AddCircle L) = cos t := by
  rw [cc, norm_coe hL (by linarith), min_eq_right ht, cos_abs]

theorem cc_neg (u : AddCircle L) : cc (-u) = cc u := by rw [cc, cc, norm_neg]

theorem cap_mem (u : AddCircle L) : 0 ≤ min π ‖u‖ ∧ min π ‖u‖ ≤ π :=
  ⟨le_min pi_pos.le (norm_nonneg _), min_le_left _ _⟩

theorem exists_lift (hL : 2 * π ≤ L) (w : AddCircle L) :
    ∃ t : ℝ, (t : AddCircle L) = w ∧ |t| ≤ L / 2 := by
  have hp := pi_pos
  have hL0 : 0 < L := by linarith
  haveI : Fact (0 < L) := ⟨hL0⟩
  obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Ico_eq L (-(L / 2))).ge (Set.mem_univ w)
  exact ⟨t, rfl, abs_le.2 ⟨ht.1, by linarith [ht.2]⟩⟩

/-- 近い側：角の三角不等式。 -/
theorem cc_near (hL : 2 * π ≤ L) (w : AddCircle L) {a : ℝ} (ha : |a| ≤ π) :
    cc (w + (a : AddCircle L)) ≤ cos (min π ‖w‖ - |a|) := by
  rw [cc, ← cos_abs (min π ‖w‖ - |a|)]
  have hn : ‖(a : AddCircle L)‖ = |a| := norm_coe hL (by linarith)
  have h1 : ‖w‖ ≤ ‖w + (a : AddCircle L)‖ + |a| := by
    have := norm_sub_le (w + (a : AddCircle L)) (a : AddCircle L)
    rwa [add_sub_cancel_right, hn] at this
  have h2 : |a| ≤ ‖w + (a : AddCircle L)‖ + ‖w‖ := by
    have := norm_sub_le (w + (a : AddCircle L)) w
    rwa [add_sub_cancel_left, hn] at this
  have h0 := cap_mem w
  have ha0 := abs_nonneg a
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (min_le_left _ _)
  refine le_min (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨?_, ?_⟩)
  · rcases min_cases π ‖w‖ with h | h <;> linarith [norm_nonneg (w + (a : AddCircle L))]
  · linarith [min_le_right π ‖w‖]

/-- 遠い側：円周の長さが `2π` 以上であることをここで使う。 -/
theorem cc_far (hL : 2 * π ≤ L) {t a : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ L / 2) (ha0 : 0 ≤ a)
    (ha : a ≤ π) : cc ((t + a : ℝ) : AddCircle L) ≤ cos (min π t + a) := by
  have hs : 0 ≤ min π t := le_min pi_pos.le ht0
  have hs1 : min π t ≤ π := min_le_left _ _
  have hs2 : min π t ≤ t := min_le_right _ _
  -- 角の下界
  have key : min (min π t + a) (2 * π - (min π t + a)) ≤ ‖((t + a : ℝ) : AddCircle L)‖ := by
    rcases le_or_gt (t + a) (L / 2) with h | h
    · rw [norm_coe hL (by rw [abs_of_nonneg] <;> linarith), abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have e : ((t + a : ℝ) : AddCircle L) = ((t + a - L : ℝ) : AddCircle L) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      have hneg : t + a - L ≤ 0 := by linarith
      rw [e, norm_coe hL (by rw [abs_of_nonpos hneg]; linarith), abs_of_nonpos hneg]
      refine (min_le_right _ _).trans ?_
      rcases min_cases π t with h' | h' <;> linarith
  have e : cos (min π t + a) = cos (min (min π t + a) (2 * π - (min π t + a))) := by
    rcases min_choice (min π t + a) (2 * π - (min π t + a)) with h | h
    · rw [h]
    · rw [h, cos_two_pi_sub]
  rw [e, cc]
  apply cos_le_cos_of_nonneg_of_le_pi (le_min (by linarith) (by linarith)) (min_le_left _ _)
  refine le_min ?_ key
  rcases le_total (min π t + a) π with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- `w` は `m` から見て `x`（`m − a`）と `y`（`m + b`）のどちらかの側にある。 -/
theorem cc_side (hL : 2 * π ≤ L) (w : AddCircle L) {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ π)
    (hb0 : 0 ≤ b) (hb : b ≤ π) :
    (cc (w + (a : AddCircle L)) ≤ cos (min π ‖w‖ + a) ∧
      cc (w - (b : AddCircle L)) ≤ cos (min π ‖w‖ - b)) ∨
    (cc (w + (a : AddCircle L)) ≤ cos (min π ‖w‖ - a) ∧
      cc (w - (b : AddCircle L)) ≤ cos (min π ‖w‖ + b)) := by
  obtain ⟨t, rfl, ht⟩ := exists_lift hL w
  rw [norm_coe hL ht]
  rcases le_total 0 t with h | h
  · left
    rw [abs_of_nonneg h] at ht ⊢
    constructor
    · exact_mod_cast cc_far hL h ht ha0 ha
    · have := cc_near hL (t : AddCircle L) (a := -b) (by rwa [abs_neg, abs_of_nonneg hb0])
      rwa [abs_neg, abs_of_nonneg hb0, norm_coe hL (by rwa [abs_of_nonneg h]), abs_of_nonneg h,
        AddCircle.coe_neg, ← sub_eq_add_neg] at this
  · right
    rw [abs_of_nonpos h] at ht ⊢
    constructor
    · have := cc_near hL (t : AddCircle L) (a := a) (by rwa [abs_of_nonneg ha0])
      rwa [abs_of_nonneg ha0, norm_coe hL (by rwa [abs_of_nonpos h]), abs_of_nonpos h] at this
    · have := cc_far hL (t := -t) (by linarith) ht hb0 hb
      rw [← cc_neg]
      convert this using 2
      rw [AddCircle.coe_add, AddCircle.coe_neg]
      abel

/-! ## 錐 -/

/-- 錐の点の極座標（半径と円周上の角）。頂点 `r = 0` の同一視は後で行う。 -/
structure PreCone (L : ℝ) where
  r : ℝ
  hr : 0 ≤ r
  a : AddCircle L

/-- 錐の距離の二乗。 -/
noncomputable def qd (x y : PreCone L) : ℝ :=
  x.r ^ 2 + y.r ^ 2 - 2 * x.r * y.r * cc (x.a - y.a)

theorem qd_nonneg (x y : PreCone L) : 0 ≤ qd x y := by
  have h1 : cc (x.a - y.a) ≤ 1 := cos_le_one _
  have := mul_nonneg (mul_nonneg x.hr y.hr) (sub_nonneg.2 h1)
  unfold qd
  nlinarith [sq_nonneg (x.r - y.r)]

/-- 平面の余弦定理。 -/
theorem planar (r s α β : ℝ) :
    ‖(⟨r * cos α, r * sin α⟩ : ℂ) - ⟨s * cos β, s * sin β⟩‖ =
      √(r ^ 2 + s ^ 2 - 2 * r * s * cos (α - β)) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im]
  rw [cos_sub]
  linear_combination r ^ 2 * sin_sq_add_cos_sq α + s ^ 2 * sin_sq_add_cos_sq β

theorem qd_triangle (x y z : PreCone L) : √(qd x z) ≤ √(qd x y) + √(qd y z) := by
  obtain ⟨hα0, hα⟩ := cap_mem (x.a - y.a)
  obtain ⟨hβ0, hβ⟩ := cap_mem (y.a - z.a)
  have htri : ‖x.a - z.a‖ ≤ ‖x.a - y.a‖ + ‖y.a - z.a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  set α := min π ‖x.a - y.a‖ with hαd
  set β := min π ‖y.a - z.a‖ with hβd
  set β' := min β (π - α) with hβ'
  have h0 : 0 ≤ β' := le_min hβ0 (by linarith)
  have h1 : β' ≤ β := min_le_left _ _
  have h2 : α + β' ≤ π := by linarith [min_le_right β (π - α)]
  have h3 : min π ‖x.a - z.a‖ ≤ α + β' := by
    rcases min_cases β (π - α) with h | h
    · rcases min_cases π ‖x.a - y.a‖ with h' | h' <;>
      rcases min_cases π ‖y.a - z.a‖ with h'' | h'' <;>
      rcases min_cases π ‖x.a - z.a‖ with h''' | h''' <;> linarith
    · linarith [min_le_left π ‖x.a - z.a‖]
  have c1 : cos (α + β') ≤ cc (x.a - z.a) :=
    cos_le_cos_of_nonneg_of_le_pi (cap_mem _).1 h2 h3
  have c2 : cc (y.a - z.a) ≤ cos β' := cos_le_cos_of_nonneg_of_le_pi h0 hβ h1
  have p := norm_sub_le_norm_sub_add_norm_sub (⟨x.r * cos α, x.r * sin α⟩ : ℂ)
    ⟨y.r * cos 0, y.r * sin 0⟩ ⟨z.r * cos (-β'), z.r * sin (-β')⟩
  rw [planar, planar, planar] at p
  simp only [sub_zero, sub_neg_eq_add, zero_add] at p
  refine (sqrt_le_sqrt ?_).trans (p.trans (add_le_add (le_of_eq rfl) (sqrt_le_sqrt ?_)))
  · have := mul_le_mul_of_nonneg_left c1 (mul_nonneg x.hr z.hr)
    unfold qd; linarith
  · have := mul_le_mul_of_nonneg_left c2 (mul_nonneg y.hr z.hr)
    unfold qd; linarith

theorem qd_comm (x y : PreCone L) : qd x y = qd y x := by
  unfold qd; rw [← cc_neg (x.a - y.a), neg_sub]; ring

theorem qd_self (x : PreCone L) : qd x x = 0 := by
  unfold qd cc
  rw [sub_self, norm_zero, min_eq_right pi_pos.le, cos_zero]; ring

noncomputable instance : PseudoMetricSpace (PreCone L) where
  dist x y := √(qd x y)
  dist_self x := by simp [qd_self]
  dist_comm x y := by simp [qd_comm x y]
  dist_triangle := qd_triangle

/-- 全角 `L` の Euclid 錐（距離 0 の点を同一視したもの）。 -/
abbrev Cone (L : ℝ) := SeparationQuotient (PreCone L)

theorem dist_sq (x y : PreCone L) : dist x y ^ 2 = qd x y := sq_sqrt (qd_nonneg x y)

/-- 平面の三角形の中点の極座標。 -/
theorem polar_mid {r s δ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ : δ < π) :
    ∃ a b ρ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = δ ∧ 0 ≤ ρ ∧ r * sin a = s * sin b ∧
      2 * ρ = r * cos a + s * cos b := by
  have hsδ : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ0 hδ.le
  have hc : ContinuousOn (fun a => r * sin a - s * sin (δ - a)) (Set.Icc 0 δ) := by fun_prop
  obtain ⟨a, ⟨ha0, ha⟩, h⟩ := intermediate_value_Icc hδ0 hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by
      simp only [sin_zero, sub_zero, sub_self, mul_zero, zero_sub, Set.mem_Icc]
      exact ⟨neg_nonpos.2 (mul_nonneg hs hsδ), mul_nonneg hr hsδ⟩)
  have h' : r * sin a = s * sin (δ - a) := sub_eq_zero.1 h
  refine ⟨a, δ - a, (r * cos a + s * cos (δ - a)) / 2, ha0, by linarith, by ring, ?_, h', by ring⟩
  have hadd : sin δ = sin a * cos (δ - a) + cos a * sin (δ - a) := by
    rw [← sin_add]; congr 1; ring
  suffices 0 ≤ r * cos a + s * cos (δ - a) by linarith
  rcases ha0.eq_or_lt with h0 | h0
  · rcases ha.eq_or_lt with h1 | h1
    · rw [h1, ← h1, ← h0]; simp; linarith
    · have hp : 0 < sin (δ - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      refine nonneg_of_mul_nonneg_left (b := sin (δ - a)) ?_ hp
      have : (r * cos a + s * cos (δ - a)) * sin (δ - a) = r * sin δ := by
        rw [hadd]; linear_combination -cos (δ - a) * h'
      rw [this]; exact mul_nonneg hr hsδ
  · have hp : 0 < sin a := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    refine nonneg_of_mul_nonneg_left (b := sin a) ?_ hp
    have : (r * cos a + s * cos (δ - a)) * sin a = s * sin δ := by
      rw [hadd]; linear_combination cos a * h'
    rw [this]; exact mul_nonneg hs hsδ

/-- 角が `π` 以上のとき：測地線は頂点を通り、中点は長い方の半直線の上にある。 -/
theorem mid_through (x y : PreCone L) (h : π ≤ ‖x.a - y.a‖) (hr : y.r ≤ x.r) :
    ∃ m : PreCone L, ∀ z, 2 * qd z m + qd x y / 2 ≤ qd z x + qd z y := by
  refine ⟨⟨(x.r - y.r) / 2, by linarith, x.a⟩, fun z => ?_⟩
  have hxy : cc (x.a - y.a) = -1 := by rw [cc, min_eq_left h, cos_pi]
  have ht : ‖x.a - y.a‖ ≤ ‖z.a - x.a‖ + ‖z.a - y.a‖ := by
    rw [norm_sub_rev z.a x.a]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hc : cc (z.a - y.a) ≤ -cc (z.a - x.a) := by
    unfold cc
    rw [← cos_pi_sub]
    obtain ⟨h1, h2⟩ := cap_mem (z.a - x.a)
    obtain ⟨h3, h4⟩ := cap_mem (z.a - y.a)
    apply cos_le_cos_of_nonneg_of_le_pi (by linarith) h4
    rcases min_cases π ‖z.a - x.a‖ with h' | h' <;>
    rcases min_cases π ‖z.a - y.a‖ with h'' | h'' <;> linarith
  have := mul_le_mul_of_nonneg_left hc (mul_nonneg z.hr y.hr)
  simp only [qd, hxy]
  nlinarith

/-- 角が `π` 未満のとき：中点は平面の扇形の中の中点。 -/
theorem mid_sector (hL : 2 * π ≤ L) (x y : PreCone L) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < π)
    (hy : y.a = x.a + (δ : AddCircle L)) :
    ∃ m : PreCone L, ∀ z, 2 * qd z m + qd x y / 2 ≤ qd z x + qd z y := by
  obtain ⟨a, b, ρ, ha0, hb0, hab, hρ, h1, h2⟩ := polar_mid x.hr y.hr hδ0 hδ
  refine ⟨⟨ρ, hρ, x.a + (a : AddCircle L)⟩, fun z => ?_⟩
  have hxy : cc (x.a - y.a) = cos a * cos b - sin a * sin b := by
    rw [← cc_neg, neg_sub, hy, add_sub_cancel_left, cc_coe hL (by rw [abs_of_nonneg hδ0]; exact hδ.le),
      ← hab, cos_add]
  have ex : z.a - x.a = (z.a - (x.a + (a : AddCircle L))) + (a : AddCircle L) := by abel
  have ey : z.a - y.a = (z.a - (x.a + (a : AddCircle L))) - (b : AddCircle L) := by
    rw [hy, ← hab, AddCircle.coe_add]; abel
  have hside := cc_side hL (z.a - (x.a + (a : AddCircle L))) ha0 (by linarith) hb0
    (show b ≤ π by linarith)
  rw [← ex, ← ey] at hside
  set s := min π ‖z.a - (x.a + (a : AddCircle L))‖ with hs
  have hm : cc (z.a - (x.a + (a : AddCircle L))) = cos s := rfl
  have key : x.r * cc (z.a - x.a) + y.r * cc (z.a - y.a) ≤ 2 * ρ * cos s := by
    rw [h2]
    rcases hside with ⟨u, v⟩ | ⟨u, v⟩
    · have u' := mul_le_mul_of_nonneg_left u x.hr
      have v' := mul_le_mul_of_nonneg_left v y.hr
      rw [cos_add] at u'
      rw [cos_sub] at v'
      linear_combination u' + v' - sin s * h1
    · have u' := mul_le_mul_of_nonneg_left u x.hr
      have v' := mul_le_mul_of_nonneg_left v y.hr
      rw [cos_sub] at u'
      rw [cos_add] at v'
      linear_combination u' + v' + sin s * h1
  have hρ2 : 4 * ρ ^ 2 =
      x.r ^ 2 + y.r ^ 2 + 2 * x.r * y.r * (cos a * cos b - sin a * sin b) := by
    linear_combination (2 * ρ + (x.r * cos a + y.r * cos b)) * h2 +
      (y.r * sin b - x.r * sin a) * h1 + x.r ^ 2 * sin_sq_add_cos_sq a +
      y.r ^ 2 * sin_sq_add_cos_sq b
  have := mul_le_mul_of_nonneg_left key z.hr
  simp only [qd, hxy, hm]
  linarith

theorem preCone_mid (hL : 2 * π ≤ L) (x y : PreCone L) :
    ∃ m : PreCone L, ∀ z, 2 * qd z m + qd x y / 2 ≤ qd z x + qd z y := by
  have swap : (∃ m : PreCone L, ∀ z, 2 * qd z m + qd y x / 2 ≤ qd z y + qd z x) →
      ∃ m : PreCone L, ∀ z, 2 * qd z m + qd x y / 2 ≤ qd z x + qd z y := by
    rintro ⟨m, h⟩
    exact ⟨m, fun z => by rw [qd_comm x y, add_comm (qd z x)]; exact h z⟩
  rcases le_or_gt π ‖x.a - y.a‖ with h | h
  · rcases le_total y.r x.r with hr | hr
    · exact mid_through x y h hr
    · exact swap (mid_through y x (by rwa [norm_sub_rev]) hr)
  · obtain ⟨t, ht, htL⟩ := exists_lift hL (y.a - x.a)
    rw [norm_sub_rev, ← ht, norm_coe hL htL] at h
    rcases le_total 0 t with h0 | h0
    · exact mid_sector hL x y h0 (by rwa [abs_of_nonneg h0] at h) (by rw [ht]; abel)
    · exact swap (mid_sector hL y x (δ := -t) (by linarith) (by rwa [abs_of_nonpos h0] at h)
        (by rw [AddCircle.coe_neg, ht]; abel))

/-- 全角が `2π` 以上の Euclid 錐では、どの 2 点にも中点不等式を満たす点がある。 -/
theorem cone_hasMid (hL : 2 * π ≤ L) : HasMid (Cone L) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  obtain ⟨m, hm⟩ := preCone_mid hL x y
  refine ⟨SeparationQuotient.mk m, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk z
  simp only [SeparationQuotient.dist_mk, dist_sq]
  exact hm z

/-! ## 6 点の配置 -/

/-- 平面の点 `(1/2, a)`（極が錐点、軸が辺 `BE`）の極座標。 -/
theorem polar_pt {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) :
    ∃ ρ β : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = a ^ 2 + 1 / 4 ∧ ρ * cos β = 1 / 2 ∧ ρ * sin β = a ∧
      1 / 2 ≤ β ∧ β ≤ π / 2 - 2 / 5 := by
  set v : ℂ := ⟨1 / 2, a⟩ with hv
  have hn : ‖v‖ ^ 2 = a ^ 2 + 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [hv]; ring
  have hc : ‖v‖ * cos v.arg = 1 / 2 := Complex.norm_mul_cos_arg v
  have hs : ‖v‖ * sin v.arg = a := Complex.norm_mul_sin_arg v
  have h0 : 0 ≤ v.arg := Complex.arg_nonneg_iff.2 (by simp only [hv]; linarith)
  have h1 : v.arg ≤ π / 2 :=
    (Complex.abs_arg_le_pi_div_two_iff.2 (by simp only [hv]; norm_num) |> abs_le.1).2
  have hle : ‖v‖ ≤ 5 / 4 := abs_le_of_sq_le_sq' (by nlinarith) (by norm_num) |>.2
  refine ⟨‖v‖, v.arg, norm_nonneg _, hn, hc, hs, ?_, ?_⟩
  · have h2 := sin_le h0
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
    have h4 := mul_le_mul_of_nonneg_right hle h0
    linarith
  · have h2 : cos v.arg ≤ π / 2 - v.arg := by
      rw [← sin_pi_div_two_sub]; exact sin_le (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
    have h4 := mul_le_mul_of_nonneg_right hle (show 0 ≤ π / 2 - v.arg by linarith)
    linarith

/-- 角の差が `t`（`|t| ≤ π`）の 2 点の距離の二乗。 -/
theorem qd_val (hL : 2 * π ≤ L) {r s u v : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (t : ℝ)
    (ht0 : 0 ≤ t) (ht : t ≤ π) (h : u - v = t ∨ v - u = t ∨ u - v = L - t ∨ v - u = L - t) :
    qd (⟨r, hr, (u : AddCircle L)⟩ : PreCone L) ⟨s, hs, (v : AddCircle L)⟩ =
      r ^ 2 + s ^ 2 - 2 * r * s * cos t := by
  have e : cc ((u : AddCircle L) - (v : AddCircle L)) = cos t := by
    have hc := cc_coe hL (t := t) (by rwa [abs_of_nonneg ht0])
    rcases h with h | h | h | h
    · rw [← AddCircle.coe_sub, h, hc]
    · rw [← cc_neg, neg_sub, ← AddCircle.coe_sub, h, hc]
    · rw [← AddCircle.coe_sub, h, AddCircle.coe_sub, AddCircle.coe_period, zero_sub, cc_neg, hc]
    · rw [← cc_neg, neg_sub, ← AddCircle.coe_sub, h, AddCircle.coe_sub, AddCircle.coe_period,
        zero_sub, cc_neg, hc]
  simp only [qd, e]

set_option maxHeartbeats 1000000 in
/-- 6 点の配置。仮定の誤差は `h²`、`d(A,F)²` は `5 − 2h + h²/2` 以下。 -/
theorem cone_config {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2) :
    ∃ A B C D E F : Cone (2 * π + 2 * h),
      |dist A B ^ 2 - 1| ≤ h ^ 2 ∧ |dist B C ^ 2 - 1| ≤ h ^ 2 ∧
      |dist D E ^ 2 - 1| ≤ h ^ 2 ∧ |dist E F ^ 2 - 1| ≤ h ^ 2 ∧
      |dist A D ^ 2 - 1| ≤ h ^ 2 ∧ |dist B E ^ 2 - 1| ≤ h ^ 2 ∧
      |dist C F ^ 2 - 1| ≤ h ^ 2 ∧
      |dist A C ^ 2 - 4| ≤ h ^ 2 ∧ |dist D F ^ 2 - 4| ≤ h ^ 2 ∧
      |dist A E ^ 2 - 2| ≤ h ^ 2 ∧ |dist B D ^ 2 - 2| ≤ h ^ 2 ∧
      |dist B F ^ 2 - 2| ≤ h ^ 2 ∧ |dist C E ^ 2 - 2| ≤ h ^ 2 ∧
      dist A F ^ 2 ≤ 5 - 2 * h + h ^ 2 / 2 := by
  have hL : 2 * π ≤ 2 * π + 2 * h := by linarith
  have hπ := pi_gt_three
  obtain ⟨R, β₀, hR, hR2, hRc, hRs, hβ1, hβ2⟩ := polar_pt (a := 1) (by norm_num) le_rfl
  obtain ⟨ρ, β, hρ, hρ2, hρc, hρs, hγ1, hγ2⟩ := polar_pt (a := 1 - h / 2) (by linarith)
    (by linarith)
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  -- `sin h`, `cos h` の評価
  have S1 : sin h ≤ h := sin_le h0.le
  have S2 : h - h ^ 3 / 4 ≤ sin h := by
    linarith [sin_gt_sub_cube h0, pow_pos h0 3]
  have K1 : cos h ≤ 1 := cos_le_one h
  have K2 : 1 - h ^ 2 / 2 ≤ cos h := one_sub_sq_div_two_le_cos
  have h2 : 0 < h ^ 2 := by positivity
  have h3 : 0 < h ^ 3 := by positivity
  have h32 : h ^ 3 ≤ h ^ 2 / 2 := by nlinarith
  -- 積の評価
  have P1 : (1 - h / 2) * sin h ≤ (1 - h / 2) * h :=
    mul_le_mul_of_nonneg_left S1 (by linarith)
  have P2 : (1 - h / 2) * (h - h ^ 3 / 4) ≤ (1 - h / 2) * sin h :=
    mul_le_mul_of_nonneg_left S2 (by linarith)
  have P3 : (3 / 2 - h) * cos h ≤ (3 / 2 - h) * 1 :=
    mul_le_mul_of_nonneg_left K1 (by linarith)
  have P4 : (3 / 2 - h) * (1 - h ^ 2 / 2) ≤ (3 / 2 - h) * cos h :=
    mul_le_mul_of_nonneg_left K2 (by linarith)
  have h4 : 0 < h ^ 4 := by positivity
  -- 使う角の余弦
  have cBC : ρ * cos (β + h) = 1 / 2 * cos h - (1 - h / 2) * sin h := by
    rw [cos_add]; linear_combination cos h * hρc - sin h * hρs
  have cBF : ρ * cos (π - β + h) = -(1 / 2 * cos h) - (1 - h / 2) * sin h := by
    rw [show π - β + h = π - (β - h) by ring, cos_pi_sub, cos_sub]
    linear_combination -cos h * hρc - sin h * hρs
  have cAC : R * ρ * cos (β₀ + β + h) =
      (1 / 4 - (1 - h / 2)) * cos h - (1 / 2 + (1 - h / 2) / 2) * sin h := by
    have e1 : (R * cos β₀) * (ρ * cos β) = 1 / 4 := by rw [hRc, hρc]; norm_num
    have e2 : (R * sin β₀) * (ρ * sin β) = 1 - h / 2 := by rw [hRs, hρs]; ring
    have e3 : (R * sin β₀) * (ρ * cos β) = 1 / 2 := by rw [hRs, hρc]; norm_num
    have e4 : (R * cos β₀) * (ρ * sin β) = (1 - h / 2) / 2 := by rw [hRc, hρs]; ring
    rw [cos_add, cos_add, sin_add]
    linear_combination cos h * e1 - cos h * e2 - sin h * e3 - sin h * e4
  have cAD : R * R * cos (π - 2 * β₀) = 3 / 4 := by
    have e1 : (R * cos β₀) ^ 2 = 1 / 4 := by rw [hRc]; norm_num
    rw [cos_pi_sub, cos_two_mul]
    linear_combination -2 * e1 + hR2
  have cCF : ρ * ρ * cos (π - 2 * β) = (1 - h / 2) ^ 2 - 1 / 4 := by
    have e1 : (ρ * cos β) ^ 2 = 1 / 4 := by rw [hρc]; norm_num
    rw [cos_pi_sub, cos_two_mul]
    linear_combination -2 * e1 + hρ2
  have cAE : R * cos (π - β₀) = -(1 / 2) := by rw [cos_pi_sub]; linarith
  -- 2β ≤ π, 2β₀ ≤ π
  let L := 2 * π + 2 * h
  let A : PreCone L := ⟨R, hR, ((-β₀ : ℝ) : AddCircle L)⟩
  let B : PreCone L := ⟨1 / 2, hh, ((0 : ℝ) : AddCircle L)⟩
  let C : PreCone L := ⟨ρ, hρ, ((β + h : ℝ) : AddCircle L)⟩
  let D : PreCone L := ⟨R, hR, ((π + 2 * h + β₀ : ℝ) : AddCircle L)⟩
  let E : PreCone L := ⟨1 / 2, hh, ((π + 2 * h : ℝ) : AddCircle L)⟩
  let F : PreCone L := ⟨ρ, hρ, ((π - β + h : ℝ) : AddCircle L)⟩
  have dAB : qd A B = 1 := by
    rw [qd_val hL hR hh β₀ (by linarith) (by linarith) (by right; left; ring)]
    linarith
  have dBC : qd B C = 1 / 2 + (1 - h / 2) ^ 2 - 1 / 2 * cos h + (1 - h / 2) * sin h := by
    rw [qd_val hL hh hρ (β + h) (by linarith) (by linarith) (by right; left; ring)]
    linarith
  have dDE : qd D E = 1 := by
    rw [qd_val hL hR hh β₀ (by linarith) (by linarith) (by left; ring)]
    linarith
  have dEF : qd E F = 1 / 2 + (1 - h / 2) ^ 2 - 1 / 2 * cos h + (1 - h / 2) * sin h := by
    rw [qd_val hL hh hρ (β + h) (by linarith) (by linarith) (by left; ring)]
    linarith
  have dAD : qd A D = 1 := by
    rw [qd_val hL hR hR (π - 2 * β₀) (by linarith) (by linarith)
      (by right; right; right; ring)]
    linarith
  have dBE : qd B E = 1 := by
    rw [qd_val hL hh hh π (by linarith) le_rfl (by right; right; right; ring), cos_pi]
    norm_num
  have dCF : qd C F = 1 := by
    rw [qd_val hL hρ hρ (π - 2 * β) (by linarith) (by linarith) (by right; left; ring)]
    linarith
  have dAC : qd A C = 3 / 2 + (1 - h / 2) ^ 2
      + (3 / 2 - h) * cos h + (1 + (1 - h / 2)) * sin h := by
    rw [qd_val hL hR hρ (β₀ + β + h) (by linarith) (by linarith) (by right; left; ring)]
    linear_combination hR2 + hρ2 - 2 * cAC
  have dDF : qd D F = 3 / 2 + (1 - h / 2) ^ 2
      + (3 / 2 - h) * cos h + (1 + (1 - h / 2)) * sin h := by
    rw [qd_val hL hR hρ (β₀ + β + h) (by linarith) (by linarith) (by left; ring)]
    linear_combination hR2 + hρ2 - 2 * cAC
  have dAE : qd A E = 2 := by
    rw [qd_val hL hR hh (π - β₀) (by linarith) (by linarith) (by right; right; right; ring)]
    linarith
  have dBD : qd B D = 2 := by
    rw [qd_val hL hh hR (π - β₀) (by linarith) (by linarith) (by right; right; right; ring)]
    linarith
  have dBF : qd B F = 1 / 2 + (1 - h / 2) ^ 2 + 1 / 2 * cos h + (1 - h / 2) * sin h := by
    rw [qd_val hL hh hρ (π - β + h) (by linarith) (by linarith) (by right; left; ring)]
    linarith
  have dCE : qd C E = 1 / 2 + (1 - h / 2) ^ 2 + 1 / 2 * cos h + (1 - h / 2) * sin h := by
    rw [qd_val hL hρ hh (π - β + h) (by linarith) (by linarith) (by right; left; ring)]
    linarith
  have dAF : qd A F ≤ 5 - 2 * h + h ^ 2 / 2 := by
    have hc : -1 ≤ cc (A.a - F.a) := neg_one_le_cos _
    have := mul_le_mul_of_nonneg_left hc (mul_nonneg hR hρ)
    have e : qd A F = R ^ 2 + ρ ^ 2 - 2 * R * ρ * cc (A.a - F.a) := rfl
    rw [e]
    nlinarith [sq_nonneg (R - ρ)]
  refine ⟨.mk A, .mk B, .mk C, .mk D, .mk E, .mk F, ?_⟩
  simp only [SeparationQuotient.dist_mk, dist_sq]
  rw [dAB, dBC, dDE, dEF, dAD, dBE, dCF, dAC, dDF, dAE, dBD, dBF, dCE]
  simp only [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, dAF⟩ <;> linarith

/-- **桂馬の安定性の `√ε` は最良。** `0 < ε ≤ 1/4` のどの `ε` にも、`knight_stable` の仮定を
すべて誤差 `ε` で満たし、結論の誤差が `(7/4)√ε` 以上になる `HasMid` の空間と 6 点がある。 -/
theorem sqrt_optimal : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∃ (X : Type) (_ : MetricSpace X) (A B C D E F : X), HasMid X ∧
      |dist A B ^ 2 - 1| ≤ ε ∧ |dist B C ^ 2 - 1| ≤ ε ∧
      |dist D E ^ 2 - 1| ≤ ε ∧ |dist E F ^ 2 - 1| ≤ ε ∧
      |dist A D ^ 2 - 1| ≤ ε ∧ |dist B E ^ 2 - 1| ≤ ε ∧
      |dist C F ^ 2 - 1| ≤ ε ∧
      |dist A C ^ 2 - 4| ≤ ε ∧ |dist D F ^ 2 - 4| ≤ ε ∧
      |dist A E ^ 2 - 2| ≤ ε ∧ |dist B D ^ 2 - 2| ≤ ε ∧
      |dist B F ^ 2 - 2| ≤ ε ∧ |dist C E ^ 2 - 2| ≤ ε ∧
      c * √ε ≤ |dist A F ^ 2 - 5| := by
  refine ⟨7 / 4, by norm_num, fun ε hε hε1 => ?_⟩
  have h0 : 0 < √ε := sqrt_pos.2 hε
  have h1 : √ε ≤ 1 / 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨A, B, C, D, E, F, H⟩ := cone_config h0 h1
  rw [sq_sqrt hε.le] at H
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hAF⟩ := H
  refine ⟨Cone (2 * π + 2 * √ε), inferInstance, A, B, C, D, E, F, cone_hasMid (by linarith),
    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, ?_⟩
  have hs : √ε ^ 2 = ε := sq_sqrt hε.le
  have : ε ≤ √ε / 2 := by nlinarith
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- `knight_stable` の結論を `ε` の 1 次の `K·ε` に置き換えた主張は、どの定数 `K` でも偽
（`ε` を `δ` 以下の小さい範囲に限っても偽）。 -/
theorem no_linear_bound (K δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ (X : Type) (_ : MetricSpace X) (A B C D E F : X) (ε : ℝ), HasMid X → 0 ≤ ε → ε ≤ δ →
      |dist A B ^ 2 - 1| ≤ ε → |dist B C ^ 2 - 1| ≤ ε →
      |dist D E ^ 2 - 1| ≤ ε → |dist E F ^ 2 - 1| ≤ ε →
      |dist A D ^ 2 - 1| ≤ ε → |dist B E ^ 2 - 1| ≤ ε →
      |dist C F ^ 2 - 1| ≤ ε →
      |dist A C ^ 2 - 4| ≤ ε → |dist D F ^ 2 - 4| ≤ ε →
      |dist A E ^ 2 - 2| ≤ ε → |dist B D ^ 2 - 2| ≤ ε →
      |dist B F ^ 2 - 2| ≤ ε → |dist C E ^ 2 - 2| ≤ ε →
      |dist A F ^ 2 - 5| ≤ K * ε := by
  intro H
  obtain ⟨c, hc, hopt⟩ := sqrt_optimal
  -- `s = √ε` を `|K| s < c` となるように小さく取る
  obtain ⟨s, hs0, hs1, hs2, hs3⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ s ^ 2 ≤ δ ∧ K * s < c := by
    have hK : 0 < |K| + 1 := by positivity
    refine ⟨min (1 / 2) (min δ (c / (|K| + 1))), by positivity, min_le_left _ _, ?_, ?_⟩
    · have a : min (1 / 2) (min δ (c / (|K| + 1))) ≤ δ :=
        (min_le_right _ _).trans (min_le_left _ _)
      have b : min (1 / 2) (min δ (c / (|K| + 1))) ≤ 1 / 2 := min_le_left _ _
      have p : 0 < min (1 / 2) (min δ (c / (|K| + 1))) := by positivity
      nlinarith
    · have a : min (1 / 2) (min δ (c / (|K| + 1))) ≤ c / (|K| + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have p : 0 < min (1 / 2) (min δ (c / (|K| + 1))) := by positivity
      rw [le_div_iff₀ hK] at a
      nlinarith [le_abs_self K]
  obtain ⟨X, i, A, B, C, D, E, F, hX, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, h⟩ :=
    hopt (s ^ 2) (by positivity) (by nlinarith)
  have h' := H X i A B C D E F (s ^ 2) hX (by positivity) hs2
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  rw [sqrt_sq hs0.le] at h
  nlinarith

end DIMENTION.SqrtOptimal
