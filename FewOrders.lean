import Mathlib

/-!
# 少ない並べ方の族（README (vii) の (c)、構成の側）

問い：d 個の頂点の並べ方の族 Π で |Π| ≤ 2^d のものであって、どの割り当て a（‖a_v‖ ≤ Δ、総和 0）
にも途中和がすべて KΔ 以下の並べ方が Π の中にあるものは作れるか（K は k だけで決まる）。

このファイルで示すのは「乱択＋網」の還元の部分だけです。

* `exists_good_fraction`：平均の議論。どの点にも良い並べ方が割合 q 以上あれば、残りの点の q 以上を
  一度に覆う並べ方がある。
* `exists_cover_pow`・`exists_cover`：貪欲に選ぶと、m 個で覆えずに残る点は (1 − q)^m·|S| 以下。
  log |S| < q m なら全部覆える。
* `prefixSum_perturb`：割り当てを各頂点 ε 以内で動かすと、途中和は d ε 以内しか動かない。
* `goodOrder_of_le`：d ≤ K なら、どの並べ方でも途中和は KΔ 以下（d が小さい場合の処理）。
* `exists_finite_net`：有限次元では割り当ての有限の網がある（大きさの見積もりは Lean にしていない）。
* `few_orders_of_net`：網の各点で良い並べ方の割合が q 以上なら、log |網| < q m を満たす m 個の
  並べ方で、すべての割り当てを定数 B + d ε で覆える。

残る核心（Lean にしていない、見立て）：最悪の割り当てでの一様な割合の下界 q ≥ θ^d（θ > 1/2）。
既知との照合：被覆の補題は集合被覆の貪欲法の標準的な議論（Lovász 1975・Johnson 1974 の型）を
自分の言葉で書いたもの。GeneralPlacement.lean の定義は使わない（写しもない）。
-/

namespace DIMENTION.FewOrders

open Finset

open Classical in
/-- 平均の議論：U のどの点にも良い σ が q·|α| 個以上あれば、U の q 以上を一度に覆う σ がある。 -/
theorem exists_good_fraction {α X : Type*} [Fintype α] [Nonempty α] (good : α → X → Prop)
    (U : Finset X) (q : ℝ)
    (h : ∀ x ∈ U, q * Fintype.card α ≤ ((univ.filter fun σ => good σ x).card : ℝ)) :
    ∃ σ : α, q * U.card ≤ ((U.filter fun x => good σ x).card : ℝ) := by
  have e1 : ∑ σ : α, ((U.filter fun x => good σ x).card : ℝ)
      = ∑ x ∈ U, ((univ.filter fun σ => good σ x).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hsum : ∑ _σ : α, q * (U.card : ℝ) ≤ ∑ σ : α, ((U.filter fun x => good σ x).card : ℝ) := by
    rw [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card α : ℝ) * (q * U.card) = ∑ _x ∈ U, q * Fintype.card α := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨σ, hσ⟩

open Classical in
/-- 貪欲な被覆：m 個選んだあとで覆えずに残る点は (1 − q)^m·|S| 以下。 -/
theorem exists_cover_pow {α X : Type*} [Fintype α] [Nonempty α] (good : α → X → Prop)
    (S : Finset X) (q : ℝ) (hq1 : q ≤ 1)
    (h : ∀ x ∈ S, q * Fintype.card α ≤ ((univ.filter fun σ => good σ x).card : ℝ)) (m : ℕ) :
    ∃ F : Finset α, F.card ≤ m ∧
      ((S.filter fun x => ∀ σ ∈ F, ¬ good σ x).card : ℝ) ≤ (1 - q) ^ m * S.card := by
  induction m with
  | zero => exact ⟨∅, by simp, by rw [pow_zero, one_mul]; exact_mod_cast Finset.card_filter_le S _⟩
  | succ m ih =>
    obtain ⟨F, hF, hU⟩ := ih
    set U := S.filter fun x => ∀ σ ∈ F, ¬ good σ x with hUdef
    obtain ⟨σ, hσ⟩ := exists_good_fraction good U q (fun x hx => h x (Finset.mem_filter.1 hx).1)
    refine ⟨insert σ F, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    have hsub : (S.filter fun x => ∀ τ ∈ insert σ F, ¬ good τ x)
        = U.filter fun x => ¬ good σ x := by
      ext x
      simp only [hUdef, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [hsub]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun x => good σ x)
    have hc : ((U.filter fun x => ¬ good σ x).card : ℝ)
        = U.card - (U.filter fun x => good σ x).card := by
      rw [← hsplit]; push_cast; ring
    rw [hc, pow_succ]
    calc (U.card : ℝ) - (U.filter fun x => good σ x).card ≤ (1 - q) * U.card := by linarith
      _ ≤ (1 - q) * ((1 - q) ^ m * S.card) := mul_le_mul_of_nonneg_left hU (by linarith)
      _ = _ := by ring

open Classical in
/-- 被覆の補題：log |S| < q m なら、m 個以下の σ で S の全点が覆える。 -/
theorem exists_cover {α X : Type*} [Fintype α] [Nonempty α] (good : α → X → Prop)
    (S : Finset X) (q : ℝ) (hq1 : q ≤ 1)
    (h : ∀ x ∈ S, q * Fintype.card α ≤ ((univ.filter fun σ => good σ x).card : ℝ))
    (m : ℕ) (hm : Real.log S.card < q * m) :
    ∃ F : Finset α, F.card ≤ m ∧ ∀ x ∈ S, ∃ σ ∈ F, good σ x := by
  obtain ⟨F, hF, hU⟩ := exists_cover_pow good S q hq1 h m
  refine ⟨F, hF, ?_⟩
  have hlt : (1 - q) ^ m * (S.card : ℝ) < 1 := by
    have hp : (1 - q) ^ m ≤ Real.exp (-(q * m)) := by
      have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
      calc (1 - q) ^ m ≤ Real.exp (-q) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp (-(q * m)) := by rw [← Real.exp_nat_mul]; ring_nf
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp
    · have hc : (S.card : ℝ) < Real.exp (q * m) := by
        have := Real.exp_lt_exp.2 hm
        rwa [Real.exp_log (by exact_mod_cast hpos)] at this
      calc (1 - q) ^ m * (S.card : ℝ) ≤ Real.exp (-(q * m)) * S.card :=
            mul_le_mul_of_nonneg_right hp (by positivity)
        _ < Real.exp (-(q * m)) * Real.exp (q * m) :=
            mul_lt_mul_of_pos_left hc (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; simp
  have h0 : (S.filter fun x => ∀ σ ∈ F, ¬ good σ x).card = 0 := by
    have : ((S.filter fun x => ∀ σ ∈ F, ¬ good σ x).card : ℝ) < 1 := lt_of_le_of_lt hU hlt
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  intro x hx
  by_contra hne
  push Not at hne
  have : x ∈ S.filter fun x => ∀ σ ∈ F, ¬ good σ x := Finset.mem_filter.2 ⟨hx, hne⟩
  rw [Finset.card_eq_zero.1 h0] at this
  simp at this

variable {E : Type*} [SeminormedAddCommGroup E]

/-- 並べ方 σ（位置 i に頂点 σ i を置く）の先頭 j 個の和。 -/
def prefixSum {d : ℕ} (a : Fin d → E) (σ : Equiv.Perm (Fin d)) (j : ℕ) : E :=
  ∑ i ∈ univ.filter (fun i : Fin d => i.val < j), a (σ i)

/-- 並べ方 σ の途中和がすべて B 以下。 -/
def GoodOrder {d : ℕ} (a : Fin d → E) (σ : Equiv.Perm (Fin d)) (B : ℝ) : Prop :=
  ∀ j : ℕ, ‖prefixSum a σ j‖ ≤ B

/-- 割り当てを各頂点 ε 以内で動かすと、途中和は d ε 以内しか動かない。 -/
theorem prefixSum_perturb {d : ℕ} (a b : Fin d → E) (ε : ℝ) (hε : 0 ≤ ε)
    (hab : ∀ v, ‖a v - b v‖ ≤ ε) (σ : Equiv.Perm (Fin d)) (j : ℕ) :
    ‖prefixSum a σ j‖ ≤ ‖prefixSum b σ j‖ + d * ε := by
  have h1 : ‖prefixSum a σ j - prefixSum b σ j‖ ≤ d * ε := by
    unfold prefixSum
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ε (fun i _ => hab _)).trans ?_
    rw [nsmul_eq_mul]
    have : ((univ.filter fun i : Fin d => i.val < j).card : ℝ) ≤ d := by
      have := Finset.card_filter_le (univ : Finset (Fin d)) (fun i : Fin d => i.val < j)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this hε
  have := norm_sub_norm_le (prefixSum a σ j) (prefixSum b σ j)
  linarith

/-- 網の点で良い並べ方は、近い割り当てでも（定数を d ε 増やして）良い。 -/
theorem goodOrder_perturb {d : ℕ} (a b : Fin d → E) (ε B : ℝ) (hε : 0 ≤ ε)
    (hab : ∀ v, ‖a v - b v‖ ≤ ε) (σ : Equiv.Perm (Fin d)) (hb : GoodOrder b σ B) :
    GoodOrder a σ (B + d * ε) := fun j =>
  (prefixSum_perturb a b ε hε hab σ j).trans (by linarith [hb j])

/-- d ≤ K なら、どの並べ方でも途中和は KΔ 以下（d が小さい場合は族 1 個で足りる）。 -/
theorem goodOrder_of_le {d : ℕ} (a : Fin d → E) (Δ K : ℝ) (hΔ : 0 ≤ Δ) (ha : ∀ v, ‖a v‖ ≤ Δ)
    (hd : (d : ℝ) ≤ K) (σ : Equiv.Perm (Fin d)) : GoodOrder a σ (K * Δ) := by
  intro j
  unfold prefixSum
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ Δ (fun i _ => ha _)).trans ?_
  rw [nsmul_eq_mul]
  have : ((univ.filter fun i : Fin d => i.val < j).card : ℝ) ≤ d := by
    have := Finset.card_filter_le (univ : Finset (Fin d)) (fun i : Fin d => i.val < j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right (this.trans hd) hΔ

/-- 有限次元（固有空間）では、‖a_v‖ ≤ Δ の割り当て全体に有限の ε 網がある（大きさは見積もらない）。 -/
theorem exists_finite_net {d : ℕ} {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    (Δ ε : ℝ) (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    ∃ N : Finset (Fin d → F), ∀ a : Fin d → F, (∀ v, ‖a v‖ ≤ Δ) →
      ∃ b ∈ N, ∀ v, ‖a v - b v‖ ≤ ε := by
  obtain ⟨t, -, ht, hcov⟩ :=
    (isCompact_closedBall (0 : Fin d → F) Δ).finite_cover_balls hε
  refine ⟨ht.toFinset, fun a ha => ?_⟩
  have hmem : a ∈ Metric.closedBall (0 : Fin d → F) Δ := by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg hΔ).2 ha
  obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.1 (hcov hmem)
  refine ⟨b, ht.mem_toFinset.2 hb, fun v => ?_⟩
  have h2 := Metric.mem_ball.1 hab
  rw [dist_eq_norm] at h2
  exact (norm_le_pi_norm (a - b) v).trans h2.le

open Classical in
/-- 乱択＋網の還元：網 N の各点で良い並べ方（定数 B）の割合が q 以上で、log |N| < q m なら、
m 個以下の並べ方の族 Π があって、N の点から ε 以内のどの割り当てにも、途中和がすべて B + d ε
以下の並べ方が Π の中にある。 -/
theorem few_orders_of_net {d : ℕ} (N : Finset (Fin d → E)) (ε B q : ℝ) (hε : 0 ≤ ε)
    (hq1 : q ≤ 1)
    (hgood : ∀ b ∈ N, q * Fintype.card (Equiv.Perm (Fin d))
      ≤ ((univ.filter fun σ => GoodOrder b σ B).card : ℝ))
    (m : ℕ) (hm : Real.log N.card < q * m) :
    ∃ P : Finset (Equiv.Perm (Fin d)), P.card ≤ m ∧
      ∀ a : Fin d → E, (∃ b ∈ N, ∀ v, ‖a v - b v‖ ≤ ε) →
        ∃ σ ∈ P, GoodOrder a σ (B + d * ε) := by
  obtain ⟨P, hP, hcov⟩ :=
    exists_cover (fun σ b => GoodOrder b σ B) N q hq1 hgood m hm
  refine ⟨P, hP, fun a ⟨b, hb, hab⟩ => ?_⟩
  obtain ⟨σ, hσ, hgb⟩ := hcov b hb
  exact ⟨σ, hσ, goodOrder_perturb a b ε B hε hab σ hgb⟩

end DIMENTION.FewOrders
