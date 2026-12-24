import Mathlib

/-!
# 少数の並べ方：補題 L6（一様分布の最良性）と補題 L4（補題 R）

出典：K2_NOTES.md「第 2 回（2026-12-23）」の §2-1・§2-4（L4・L6）。手の証明をそのまま形式化した。

* `exists_translate_le`：L6 の群の形（有限群の平均の議論）。
* `exists_relabel_le`：添字の付け替えと両立する判定 `Good` についての L6。
* `goodOrder_comp`・`exists_relabel_goodOrder_le`：`GoodOrder` は両立の条件を満たす（系）。
* `exists_distribution_iff_uniform`：付け替えで閉じた a の集合では sup_μ inf_a = inf_a（割合）。
  値 q ごとの同値として書いた。
* `radial_tent_step`：L4。`radial_tent_step_univ` は歩み全体（`Fintype ι`）の形。

写し：`prefixSum`・`GoodOrder` は FewOrders.lean（`DIMENTION.FewOrders`）の同名の定義の写し。
既知との照合：どちらも平均の議論と初等的な不等式で、新しい道具は無い。
-/

namespace DIMENTION.FewOrdersParts

open Finset

/-! ## L6：a に依らない分布では一様分布が最良 -/

section Uniform

/-- L6 の群の形：和が 1 の重み μ と A ⊆ G について、ある π で
μ{σ | π σ ∈ A} ≤ |A|/|G|。μ の非負性は使わない。 -/
theorem exists_translate_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (μ : G → ℝ) (hμ1 : ∑ σ, μ σ = 1) (A : Finset G) :
    ∃ π : G, ∑ σ ∈ univ.filter (fun σ => π * σ ∈ A), μ σ
      ≤ (A.card : ℝ) / Fintype.card G := by
  by_contra hcon
  push Not at hcon
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ _π : G, (A.card : ℝ) / Fintype.card G
      < ∑ π : G, ∑ σ ∈ univ.filter (fun σ => π * σ ∈ A), μ σ :=
    sum_lt_sum_of_nonempty univ_nonempty fun π _ => hcon π
  have h2 : ∑ π : G, ∑ σ ∈ univ.filter (fun σ => π * σ ∈ A), μ σ = A.card := by
    simp_rw [sum_filter]
    rw [sum_comm]
    have h3 : ∀ σ : G, ∑ π : G, (if π * σ ∈ A then μ σ else 0) = A.card * μ σ := by
      intro σ
      refine (Equiv.sum_comp (Equiv.mulRight σ) (fun x => if x ∈ A then μ σ else 0)).trans ?_
      simp
    simp_rw [h3]
    rw [← mul_sum, hμ1, mul_one]
  rw [h2, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hG.ne'] at h1
  exact lt_irrefl _ h1

/-- L6：判定 `Good` が付け替えと両立する（`Good (a ∘ π) σ ↔ Good a (π * σ)`）なら、
どの a にも付け替え π があって、μ のもとで a ∘ π が良い確率は、a の良い順列の割合以下。
μ の非負性は使わない。 -/
theorem exists_relabel_le {d : ℕ} {E : Type*}
    (Good : (Fin d → E) → Equiv.Perm (Fin d) → Prop) [∀ a, DecidablePred (Good a)]
    (hcompat : ∀ (a : Fin d → E) (π σ : Equiv.Perm (Fin d)), Good (a ∘ π) σ ↔ Good a (π * σ))
    (μ : Equiv.Perm (Fin d) → ℝ) (hμ1 : ∑ σ, μ σ = 1) (a : Fin d → E) :
    ∃ π : Equiv.Perm (Fin d), ∑ σ ∈ univ.filter (fun σ => Good (a ∘ π) σ), μ σ
      ≤ ((univ.filter fun σ => Good a σ).card : ℝ) / Fintype.card (Equiv.Perm (Fin d)) := by
  obtain ⟨π, hπ⟩ := exists_translate_le μ hμ1 (univ.filter fun σ => Good a σ)
  refine ⟨π, le_trans (le_of_eq ?_) hπ⟩
  congr 1
  ext σ
  simp [hcompat]

/-- L6 の「sup_μ inf_a = inf_a（割合）」：a の集合 S が付け替えで閉じていれば、
S の全ての a で確率 q 以上を保証する分布があることと、S の全ての a で良い順列の割合が
q 以上であることは同値。 -/
theorem exists_distribution_iff_uniform {d : ℕ} {E : Type*}
    (Good : (Fin d → E) → Equiv.Perm (Fin d) → Prop) [∀ a, DecidablePred (Good a)]
    (hcompat : ∀ (a : Fin d → E) (π σ : Equiv.Perm (Fin d)), Good (a ∘ π) σ ↔ Good a (π * σ))
    (S : Set (Fin d → E)) (hS : ∀ a ∈ S, ∀ π : Equiv.Perm (Fin d), a ∘ π ∈ S) (q : ℝ) :
    (∃ μ : Equiv.Perm (Fin d) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
        ∀ a ∈ S, q ≤ ∑ σ ∈ univ.filter (fun σ => Good a σ), μ σ) ↔
      ∀ a ∈ S, q ≤ ((univ.filter fun σ => Good a σ).card : ℝ)
        / Fintype.card (Equiv.Perm (Fin d)) := by
  have hG : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin d)) := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨μ, -, hμ1, hq⟩ a ha
    obtain ⟨π, hπ⟩ := exists_relabel_le Good hcompat μ hμ1 a
    exact (hq _ (hS a ha π)).trans hπ
  · intro h
    refine ⟨fun _ => 1 / Fintype.card (Equiv.Perm (Fin d)), fun _ => by positivity, ?_, ?_⟩
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hG.ne']
    · intro a ha
      rw [sum_const, nsmul_eq_mul, mul_one_div]
      exact h a ha

variable {E : Type*} [NormedAddCommGroup E]

/-- 写し（元：FewOrders.lean の同名の定義）：並べ方 σ の先頭 j 個の途中和。 -/
def prefixSum {d : ℕ} (a : Fin d → E) (σ : Equiv.Perm (Fin d)) (j : ℕ) : E :=
  ∑ i ∈ univ.filter (fun i : Fin d => i.val < j), a (σ i)

/-- 写し（元：FewOrders.lean の同名の定義）：並べ方 σ の途中和がすべて B 以下。 -/
def GoodOrder {d : ℕ} (a : Fin d → E) (σ : Equiv.Perm (Fin d)) (B : ℝ) : Prop :=
  ∀ j : ℕ, ‖prefixSum a σ j‖ ≤ B

/-- `GoodOrder` は添字の付け替えと両立する。 -/
theorem goodOrder_comp {d : ℕ} (a : Fin d → E) (π σ : Equiv.Perm (Fin d)) (B : ℝ) :
    GoodOrder (a ∘ π) σ B ↔ GoodOrder a (π * σ) B := Iff.rfl

open Classical in
/-- L6 の系：途中和の判定 `GoodOrder` の場合。 -/
theorem exists_relabel_goodOrder_le {d : ℕ} (B : ℝ)
    (μ : Equiv.Perm (Fin d) → ℝ) (hμ1 : ∑ σ, μ σ = 1) (a : Fin d → E) :
    ∃ π : Equiv.Perm (Fin d), ∑ σ ∈ univ.filter (fun σ => GoodOrder (a ∘ π) σ B), μ σ
      ≤ ((univ.filter fun σ => GoodOrder a σ B).card : ℝ)
        / Fintype.card (Equiv.Perm (Fin d)) :=
  exists_relabel_le (fun a σ => GoodOrder a σ B) (fun a π σ => goodOrder_comp a π σ B) μ hμ1 a

open Classical in
/-- L6 の系：‖a_v‖ ≤ 1、Σ a = 0 の a 全体での「sup_μ inf_a = inf_a（割合）」。 -/
theorem goodOrder_distribution_iff_uniform {d : ℕ} (B q : ℝ) :
    (∃ μ : Equiv.Perm (Fin d) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
        ∀ a : Fin d → E, (∀ v, ‖a v‖ ≤ 1) ∧ ∑ v, a v = 0 →
          q ≤ ∑ σ ∈ univ.filter (fun σ => GoodOrder a σ B), μ σ) ↔
      ∀ a : Fin d → E, (∀ v, ‖a v‖ ≤ 1) ∧ ∑ v, a v = 0 →
        q ≤ ((univ.filter fun σ => GoodOrder a σ B).card : ℝ)
          / Fintype.card (Equiv.Perm (Fin d)) :=
  exists_distribution_iff_uniform (fun a σ => GoodOrder a σ B)
    (fun a π σ => goodOrder_comp a π σ B)
    {a : Fin d → E | (∀ v, ‖a v‖ ≤ 1) ∧ ∑ v, a v = 0}
    (fun a ha π => ⟨fun v => ha.1 (π v), (Equiv.sum_comp π a).trans ha.2⟩) q

end Uniform

/-! ## L4：半径方向のエネルギー条件つきの半径テント -/

section Radial

variable {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- x の s 方向の成分 ρ = ⟨x, s⟩/‖s‖。 -/
noncomputable def radial (s x : F) : ℝ := inner ℝ x s / ‖s‖

/-- 半径方向のエネルギー P = Σ_{v∈R} ρ_v²。 -/
noncomputable def radialEnergy (R : Finset ι) (a : ι → F) (s : F) : ℝ :=
  ∑ v ∈ R, radial s (a v) ^ 2

/-- 接線方向のエネルギー T = Σ_{v∈R} ‖a_v‖² − P。 -/
noncomputable def tangentEnergy (R : Finset ι) (a : ι → F) (s : F) : ℝ :=
  ∑ v ∈ R, ‖a v‖ ^ 2 - radialEnergy R a s

/-- T は、s に直交する成分 a_v − ρ_v ŝ の二乗和に等しい（定義の確認）。 -/
theorem tangentEnergy_eq_sum (R : Finset ι) (a : ι → F) (s : F) (hs : s ≠ 0) :
    tangentEnergy R a s = ∑ v ∈ R, ‖a v - (radial s (a v) / ‖s‖) • s‖ ^ 2 := by
  have hr : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  unfold tangentEnergy radialEnergy
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold radial
  field_simp
  ring

/-- |ρ| ≤ ‖x‖。 -/
theorem abs_radial_le (s x : F) : |radial s x| ≤ ‖x‖ := by
  unfold radial
  rw [abs_div, abs_norm]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm x s)

/-- 手の証明の 1：‖s − x‖ ≤ r − ρ + t²/(2(r−1))、t² = ‖x‖² − ρ²。 -/
theorem norm_sub_le_radial (s x : F) (hr : 1 < ‖s‖) (hx : ‖x‖ ≤ 1) :
    ‖s - x‖ ≤ ‖s‖ - radial s x + (‖x‖ ^ 2 - radial s x ^ 2) / (2 * (‖s‖ - 1)) := by
  have hρ := abs_radial_le s x
  have hin : inner ℝ s x = ‖s‖ * radial s x := by
    unfold radial
    rw [real_inner_comm, mul_div_cancel₀ _ (by linarith : ‖s‖ ≠ 0)]
  have hsq := norm_sub_sq_real s x
  rw [hin] at hsq
  have ht : 0 ≤ ‖x‖ ^ 2 - radial s x ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hρ 2
    rw [sq_abs] at this
    linarith
  have hρ1 : radial s x ≤ 1 := (le_abs_self _).trans (hρ.trans hx)
  generalize radial s x = ρ at *
  have hu0 : 0 ≤ (‖x‖ ^ 2 - ρ ^ 2) / (2 * (‖s‖ - 1)) := div_nonneg ht (by linarith)
  have hu : (‖x‖ ^ 2 - ρ ^ 2) / (2 * (‖s‖ - 1)) * (2 * (‖s‖ - 1)) = ‖x‖ ^ 2 - ρ ^ 2 :=
    div_mul_cancel₀ _ (by linarith)
  generalize (‖x‖ ^ 2 - ρ ^ 2) / (2 * (‖s‖ - 1)) = u at *
  refine le_of_sq_le_sq ?_ (by linarith)
  nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hρ1), sq_nonneg u]

/-- 手の証明の 2〜5（実数だけの形）。U = Σ u_v が曲率の損、Σ ρ_v² が半径方向のエネルギー。 -/
theorem tent_sum_core (R : Finset ι) (ρ u : ι → ℝ) (ε c : ℝ) (hε : 0 ≤ ε)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hρ : ∀ v ∈ R, |ρ v| ≤ 1) (hsum : 0 ≤ ∑ v ∈ R, ρ v)
    (hP : 2 * ∑ v ∈ R, u v ≤ (1 - c) * ∑ v ∈ R, ρ v ^ 2) (hu : ∀ v ∈ R, 0 ≤ u v) :
    c * R.card * ε ≤ ∑ v ∈ R, max (ε + ρ v - u v) 0 := by
  have hmε : 0 ≤ (R.card : ℝ) * ε := by positivity
  by_cases hA : ∑ v ∈ R, u v ≤ ∑ v ∈ R, ρ v + (1 - c) * (R.card * ε)
  · have h1 : ∑ v ∈ R, (ε + ρ v - u v) ≤ ∑ v ∈ R, max (ε + ρ v - u v) 0 :=
      sum_le_sum fun v _ => le_max_left _ _
    rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h1
    linarith
  · push Not at hA
    have h1 : ∑ v ∈ R, ((ρ v + ρ v ^ 2) / 2 - u v) ≤ ∑ v ∈ R, max (ε + ρ v - u v) 0 := by
      refine sum_le_sum fun v hv => ?_
      have h2 := hρ v hv
      have h3 := hu v hv
      rcases le_total 0 (ρ v) with h | h
      · rw [abs_of_nonneg h] at h2
        exact le_trans (by nlinarith) (le_max_left _ _)
      · rw [abs_of_nonpos h] at h2
        exact le_trans (by nlinarith) (le_max_right _ _)
    rw [sum_sub_distrib, ← sum_div, sum_add_distrib] at h1
    refine le_trans ?_ h1
    have hc : 0 < 1 - c := by linarith
    refine le_of_mul_le_mul_left ?_ hc
    nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hA.le), mul_nonneg hc0 hsum,
      mul_nonneg hc.le hsum]

/-- **L4（補題 R）**：s = Σ_{v∈R} a_v、1 < ‖s‖ ≤ K、‖a_v‖ ≤ 1、0 ≤ c < 1 で
P ≥ T/((1−c)(‖s‖−1)) なら、c·|R|·(K − ‖s‖) ≤ Σ_{v∈R} (K − ‖s − a_v‖)₊。
R が空でないことは 1 < ‖s‖ から出るので仮定しない。 -/
theorem radial_tent_step (R : Finset ι) (a : ι → F) (s : F) (K c : ℝ)
    (hs : s = ∑ v ∈ R, a v) (ha : ∀ v ∈ R, ‖a v‖ ≤ 1) (hr : 1 < ‖s‖) (hK : ‖s‖ ≤ K)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hP : tangentEnergy R a s / ((1 - c) * (‖s‖ - 1)) ≤ radialEnergy R a s) :
    c * R.card * (K - ‖s‖) ≤ ∑ v ∈ R, max (K - ‖s - a v‖) 0 := by
  have hr0 : ‖s‖ ≠ 0 := by linarith
  have hr1 : 0 < ‖s‖ - 1 := by linarith
  have hc : 0 < 1 - c := by linarith
  have hsum : ∑ v ∈ R, radial s (a v) = ‖s‖ := by
    unfold radial
    rw [← sum_div, ← sum_inner, ← hs, real_inner_self_eq_norm_sq]
    field_simp
  have hU : 2 * ∑ v ∈ R, (‖a v‖ ^ 2 - radial s (a v) ^ 2) / (2 * (‖s‖ - 1))
      = tangentEnergy R a s / (‖s‖ - 1) := by
    rw [← sum_div, sum_sub_distrib]
    unfold tangentEnergy radialEnergy
    field_simp
  refine (tent_sum_core R (fun v => radial s (a v))
    (fun v => (‖a v‖ ^ 2 - radial s (a v) ^ 2) / (2 * (‖s‖ - 1))) (K - ‖s‖) c
    (by linarith) hc0 hc1 (fun v hv => (abs_radial_le s (a v)).trans (ha v hv))
    (by rw [hsum]; exact norm_nonneg s) ?_ ?_).trans ?_
  · rw [hU, div_le_iff₀ hr1]
    rw [div_le_iff₀ (mul_pos hc hr1)] at hP
    change _ ≤ (1 - c) * radialEnergy R a s * (‖s‖ - 1)
    linarith
  · intro v _
    refine div_nonneg ?_ (by linarith)
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_radial_le s (a v)) 2
    rw [sq_abs] at this
    linarith
  · refine sum_le_sum fun v hv => max_le_max ?_ le_rfl
    have := norm_sub_le_radial s (a v) hr (ha v hv)
    linarith

/-- L4 の、残りの歩み全体が `Fintype ι` で与えられた形。 -/
theorem radial_tent_step_univ [Fintype ι] (a : ι → F) (K c : ℝ)
    (ha : ∀ v, ‖a v‖ ≤ 1) (hr : 1 < ‖∑ v, a v‖) (hK : ‖∑ v, a v‖ ≤ K)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hP : tangentEnergy univ a (∑ v, a v) / ((1 - c) * (‖∑ v, a v‖ - 1))
      ≤ radialEnergy univ a (∑ v, a v)) :
    c * Fintype.card ι * (K - ‖∑ v, a v‖) ≤ ∑ v, max (K - ‖(∑ w, a w) - a v‖) 0 :=
  radial_tent_step univ a _ K c rfl (fun v _ => ha v) hr hK hc0 hc1 hP

end Radial

end DIMENTION.FewOrdersParts
