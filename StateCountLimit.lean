import Mathlib

/-!
# 状態数の漸近：`log D(K) / √K` の極限の存在

出典：`crossing-appendix.tex` 143–174 行（状態数の数え上げと、最後のパラメータ選び）。
証明の道：`PLAN_CROSSING.md` §4.2（母関数の評価 (Z1) を 3 つの `λ` で使う。原典の平均・分散・
Chebyshev の不等式は使わない）。

## 記号の対応と、原典に無い限定
* エネルギーは 2 倍して整数にする：`K = 2H`。原典の `h(I) = Σ (i+1/2)` に対し `2 h(I) = Σ (2i+1)`。
  原典の `D(H)` そのもの（`H` は実数）は `srcD H`。`D K` は相異なる正の奇数の有限集合で和が `K` 以下の
  ものの個数で、`srcD H = D ⌊2H⌋₊`（`srcD_eq`、`H ≥ 0`）。
* 母関数の変数も 2 倍の目盛り：ここの `Z l` は原典の `𝒵(2l)`。`A = ½ ∫₀^∞ ln(1+e^{-x}) dx` は原典の
  `A` の半分（置換すれば `∫₀^∞ ln(1+e^{-2x}) dx`）。`A` の値（原典の側で `π²/12`）は求めていない。
* 下界は原典（Chebyshev）と別の証明。
* 2^{o(n)} の因子（原典の `poly(H+1)`）はここでは扱わない。
-/

namespace DIMENTION.StateCountLimit

open Finset Filter Topology MeasureTheory

variable {N : ℕ}

/-! ## 写し（元：CrossingIdentity.lean） -/

/-- 写し（元：CrossingIdentity.lean）。状態 `S` のエネルギーの 2 倍 `Σ_{i∈S} (2i+1)`。 -/
def e2 (S : Finset (Fin N)) : ℤ := ∑ i ∈ S, (2 * (i : ℤ) + 1)

/-- 写し（元：CrossingIdentity.lean）。状態数：2 倍したエネルギー `e2` が `K` 以下の状態
（`Fin N` の部分集合）の個数。 -/
def stateCount (K : ℤ) : ℕ := (univ.filter (fun S : Finset (Fin N) => e2 S ≤ K)).card

/-! ## `N` に依らない状態数 -/

/-- 相異なる正の奇数の有限集合で、和が `K` 以下のものの個数。 -/
noncomputable def D (K : ℕ) : ℕ :=
  {T : Finset ℕ | (∀ t ∈ T, Odd t) ∧ ∑ t ∈ T, t ≤ K}.ncard

/-- 原典の `D(H)`（98 行）：エネルギー `h(I) = Σ_{i∈I} (i+1/2)` が `H` 以下の状態
（`ℕ` の有限部分集合）の個数。`H < 0` では 0。 -/
noncomputable def srcD (H : ℝ) : ℕ :=
  {I : Finset ℕ | ∑ i ∈ I, ((i : ℝ) + 1 / 2) ≤ H}.ncard

/-- モード `i` を奇数 `2i+1` へ送る埋め込み。 -/
def oddEmb : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun a b h => by simpa using h⟩

/-- `D K` はモードの有限集合で数えても同じ。 -/
theorem D_eq_modes (K : ℕ) : D K = {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K}.ncard := by
  have h : {T : Finset ℕ | (∀ t ∈ T, Odd t) ∧ ∑ t ∈ T, t ≤ K} =
      (fun I : Finset ℕ => I.map oddEmb) '' {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K} := by
    ext T
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hodd, hsum⟩
      have hT : (T.image (fun t => t / 2)).map oddEmb = T := by
        ext t
        simp only [Finset.mem_map, mem_image, oddEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          have := hodd s hs
          rwa [Nat.two_mul_div_two_add_one_of_odd this]
        · intro ht
          exact ⟨_, ⟨t, ht, rfl⟩, Nat.two_mul_div_two_add_one_of_odd (hodd t ht)⟩
      refine ⟨_, ?_, hT⟩
      calc _ = ∑ t ∈ (T.image (fun t => t / 2)).map oddEmb, t := by rw [sum_map]; rfl
        _ ≤ K := by rw [hT]; exact hsum
    · rintro ⟨I, hI, rfl⟩
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 ht
        exact ⟨i, rfl⟩
      · rw [sum_map]; exact hI
  rw [D, h, Set.ncard_image_of_injective _ (Finset.map_injective oddEmb)]

/-- `K ≤ 2N` なら打ち切りは効かない：`D K = stateCount K`（`Fin N` で数えたもの）。 -/
theorem D_eq_stateCount (K : ℕ) (hN : K ≤ 2 * N) : D K = stateCount (N := N) K := by
  have h : {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K} =
      (fun S : Finset (Fin N) => S.map Fin.valEmbedding) ''
        ((univ.filter (fun S : Finset (Fin N) => e2 S ≤ K) : Finset (Finset (Fin N))) :
          Set (Finset (Fin N))) := by
    have key : ∀ S : Finset (Fin N),
        e2 S = ((∑ i ∈ S.map Fin.valEmbedding, (2 * i + 1) : ℕ) : ℤ) := by
      intro S; rw [sum_map]; simp [e2]
    ext I
    simp only [Set.mem_setOf_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · intro hI
      have hlt : ∀ i ∈ I, i < N := fun i hi => by
        have : 2 * i + 1 ≤ ∑ i ∈ I, (2 * i + 1) := single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hi
        omega
      have hS : (univ.filter (fun i : Fin N => (i : ℕ) ∈ I)).map Fin.valEmbedding = I := by
        ext i
        simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
        exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi => ⟨⟨i, hlt i hi⟩, hi, rfl⟩⟩
      refine ⟨_, ?_, hS⟩
      rw [key, hS]; exact_mod_cast hI
    · rintro ⟨S, hS, rfl⟩
      rw [key] at hS; exact_mod_cast hS
  rw [D_eq_modes, h, Set.ncard_image_of_injective _ (Finset.map_injective _), Set.ncard_coe_finset]
  rfl

/-- 原典の `D(H)` と `D` の関係（`H ≥ 0`）。 -/
theorem srcD_eq {H : ℝ} (hH : 0 ≤ H) : srcD H = D ⌊2 * H⌋₊ := by
  rw [D_eq_modes, srcD]
  congr 1
  ext I
  simp only [Set.mem_setOf_eq]
  rw [Nat.le_floor_iff (by positivity)]
  have : ((∑ i ∈ I, (2 * i + 1) : ℕ) : ℝ) = 2 * ∑ i ∈ I, ((i : ℝ) + 1 / 2) := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  constructor <;> intro h <;> linarith

theorem one_le_D (K : ℕ) : 1 ≤ D K := by
  rw [D_eq_stateCount (N := K) K (by omega), stateCount, Nat.one_le_iff_ne_zero, Ne, card_eq_zero,
    ← Ne, ← nonempty_iff_ne_empty]
  exact ⟨∅, by simp [e2]⟩

/-! ## 母関数の評価 (Z1) -/

/-- `g(x) = ln(1 + e^{-x})`。 -/
noncomputable def g (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

theorem g_pos (x : ℝ) : 0 < g x := Real.log_pos (by linarith [Real.exp_pos (-x)])

theorem g_antitone : Antitone g := fun x y h => by
  unfold g
  apply Real.log_le_log (by positivity)
  gcongr

theorem g_continuous : Continuous g := by
  unfold g
  exact Continuous.log (by fun_prop) fun x => by positivity

theorem g_le_exp (x : ℝ) : g x ≤ Real.exp (-x) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  unfold g; linarith

theorem g_le_log_two {x : ℝ} (hx : 0 ≤ x) : g x ≤ Real.log 2 := by
  have h := g_antitone hx
  have h0 : g 0 = Real.log 2 := by simp [g]; norm_num
  rwa [h0] at h

theorem g_integrableOn : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_neg_Ioi 0)
    g_continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (g_pos x).le]
  exact g_le_exp x

/-- `A = ½ ∫₀^∞ ln(1+e^{-x}) dx`（原典の `A` の半分。値は求めない）。 -/
noncomputable def A : ℝ := (∫ x in Set.Ioi (0 : ℝ), g x) / 2

theorem A_pos : 0 < A := by
  have : 0 < ∫ x in Set.Ioi (0 : ℝ), g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (g_pos x).le) g_integrableOn]
    have : Function.support g = Set.univ := by
      ext x; simp [(g_pos x).ne']
    rw [this, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  unfold A; linarith

/-- モード `< n` の母関数の対数 `Σ_{i<n} ln(1 + e^{-l(2i+1)})`。 -/
noncomputable def zeta (n : ℕ) (l : ℝ) : ℝ := ∑ i ∈ range n, g (l * (2 * (i : ℝ) + 1))

theorem shifted_antitone {l : ℝ} (hl : 0 < l) : Antitone fun t : ℝ => g (l * (2 * t + 1)) :=
  fun a b h => g_antitone (by gcongr)

theorem shifted_integral {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∫ t in (0 : ℝ)..0 + n, g (l * (2 * t + 1)) =
      (2 * l)⁻¹ * ∫ x in l..2 * l * n + l, g x := by
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := (n : ℝ)) g
    (show (2 * l) ≠ 0 by positivity) l
  rw [mul_zero, zero_add, smul_eq_mul] at h
  rw [← h, zero_add]
  congr 1
  ext t
  congr 1
  ring

/-- (Z1) の上側。打ち切り `n` に依らない。 -/
theorem zeta_le (n : ℕ) {l : ℝ} (hl : 0 < l) : zeta n l ≤ A / l + Real.log 2 := by
  have h1 : zeta n l ≤ zeta (n + 1) l := by
    unfold zeta; rw [sum_range_succ]; linarith [g_pos (l * (2 * (n : ℝ) + 1))]
  have h2 : zeta (n + 1) l ≤ (∫ t in (0 : ℝ)..0 + n, g (l * (2 * t + 1))) + Real.log 2 := by
    unfold zeta
    rw [sum_range_succ']
    have := ((shifted_antitone hl).antitoneOn (Set.Icc (0 : ℝ) (0 + n))).sum_le_integral
    simp only [zero_add] at this
    have h0 : g (l * (2 * ((0 : ℕ) : ℝ) + 1)) ≤ Real.log 2 := g_le_log_two (by positivity)
    simp only [zero_add]
    linarith
  have h3 : ∫ x in l..2 * l * n + l, g x ≤ ∫ x in Set.Ioi (0 : ℝ), g x := by
    rw [intervalIntegral.integral_of_le (by nlinarith [mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) n)])]
    exact setIntegral_mono_set g_integrableOn (ae_of_all _ fun x => (g_pos x).le)
      (Filter.Eventually.of_forall fun x hx => lt_trans hl hx.1)
  rw [shifted_integral hl] at h2
  have h4 : (2 * l)⁻¹ * ∫ x in l..2 * l * n + l, g x ≤ A / l := by
    calc _ ≤ (2 * l)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x := by gcongr
      _ = A / l := by unfold A; field_simp
  linarith

/-- 有限の打ち切りでの (Z1) の下側（積分の区間つき）。 -/
theorem le_zeta (n : ℕ) {l : ℝ} (hl : 0 < l) :
    (2 * l)⁻¹ * (∫ x in (0 : ℝ)..2 * l * n + l, g x) - Real.log 2 / 2 ≤ zeta n l := by
  have h1 := ((shifted_antitone hl).antitoneOn (Set.Icc (0 : ℝ) (0 + n))).integral_le_sum
  rw [shifted_integral hl] at h1
  simp only [zero_add] at h1
  have h2 : ∫ x in (0 : ℝ)..l, g x ≤ l * Real.log 2 := by
    have := intervalIntegral.integral_mono_on hl.le (g_continuous.intervalIntegrable 0 l)
      (intervalIntegrable_const (μ := volume) (c := Real.log 2)) (fun x hx => g_le_log_two hx.1)
    simpa using this
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (g_continuous.intervalIntegrable (μ := volume) 0 l)
    (g_continuous.intervalIntegrable (μ := volume) l (2 * l * n + l))
  rw [← h3, mul_add]
  have h4 : (2 * l)⁻¹ * ∫ x in (0 : ℝ)..l, g x ≤ Real.log 2 / 2 := by
    calc _ ≤ (2 * l)⁻¹ * (l * Real.log 2) := by gcongr
      _ = Real.log 2 / 2 := by field_simp
  unfold zeta
  linarith

theorem tendsto_lower {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => (2 * l)⁻¹ * (∫ x in (0 : ℝ)..2 * l * n + l, g x) - Real.log 2 / 2) atTop
      (𝓝 (A / l - Real.log 2 / 2)) := by
  have hb : Tendsto (fun n : ℕ => 2 * l * (n : ℝ) + l) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have h := ((intervalIntegral_tendsto_integral_Ioi 0 g_integrableOn hb).const_mul
    (2 * l)⁻¹).sub_const (Real.log 2 / 2)
  have e : (2 * l)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x = A / l := by unfold A; field_simp
  rwa [e] at h

/-- 打ち切り `n` が大きければ (Z1) の下側が成り立つ。 -/
theorem eventually_le_zeta {l : ℝ} (hl : 0 < l) :
    ∀ᶠ n in atTop, A / l - Real.log 2 ≤ zeta n l := by
  have hlog := Real.log_pos (one_lt_two (α := ℝ))
  filter_upwards [(tendsto_lower hl).eventually (lt_mem_nhds
    (show A / l - Real.log 2 < A / l - Real.log 2 / 2 by linarith))] with n hn
  exact hn.le.trans (le_zeta n hl)

theorem summable_g {l : ℝ} (hl : 0 < l) : Summable fun i : ℕ => g (l * (2 * (i : ℝ) + 1)) :=
  summable_of_sum_range_le (fun _ => (g_pos _).le) (fun n => zeta_le n hl)

/-- 母関数 `𝒵(l) = ∏_{i≥0} (1 + e^{-l(2i+1)})`（原典 147 行の `𝒵(2l)`）。 -/
noncomputable def Z (l : ℝ) : ℝ := ∏' i : ℕ, (1 + Real.exp (-(l * (2 * (i : ℝ) + 1))))

theorem log_Z {l : ℝ} (hl : 0 < l) :
    Real.log (Z l) = ∑' i : ℕ, g (l * (2 * (i : ℝ) + 1)) := by
  rw [Z, ← Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl), Real.log_exp]
  rfl

/-- 母関数は状態の和：`𝒵(l) = Σ_I e^{-l Σ_{i∈I}(2i+1)}`（`I` は `ℕ` の有限部分集合の全体）。 -/
theorem Z_eq_tsum {l : ℝ} (hl : 0 < l) :
    Z l = ∑' I : Finset ℕ, Real.exp (-(l * ∑ i ∈ I, (2 * (i : ℝ) + 1))) := by
  have hs : Summable fun i : ℕ => Real.exp (-(l * (2 * (i : ℝ) + 1))) := by
    have h := (Real.summable_exp_nat_mul_iff (a := -(2 * l))).2 (by linarith)
    refine (h.mul_left (Real.exp (-l))).congr fun i => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hp := summable_finsetProd_of_summable_nonneg (fun i => (Real.exp_pos _).le) hs
  rw [Z, tprod_one_add hp]
  refine tsum_congr fun I => ?_
  rw [← Real.exp_sum, sum_neg_distrib, mul_sum]

/-- **(Z1)** `|ln 𝒵(l) − A/l| ≤ ln 2`（すべての `l > 0`）。 -/
theorem abs_log_Z_sub_le {l : ℝ} (hl : 0 < l) : |Real.log (Z l) - A / l| ≤ Real.log 2 := by
  have hlog := Real.log_pos (one_lt_two (α := ℝ))
  have ht : Tendsto (fun n => zeta n l) atTop (𝓝 (Real.log (Z l))) := by
    rw [log_Z hl]; exact (summable_g hl).hasSum.tendsto_sum_nat
  have h1 := le_of_tendsto' ht fun n => zeta_le n hl
  have h2 := ge_of_tendsto ht (eventually_le_zeta hl)
  rw [abs_le]; constructor <;> linarith

/-! ## 有限の打ち切りでの状態の和 -/

/-- `Σ_{S ⊆ Fin N} e^{-l e2(S)} = e^{zeta N l}`。 -/
theorem sum_states (l : ℝ) :
    ∑ S : Finset (Fin N), Real.exp (-(l * (e2 S : ℝ))) = Real.exp (zeta N l) := by
  have hcast : ∀ S : Finset (Fin N), ((e2 S : ℤ) : ℝ) = ∑ i ∈ S, (2 * ((i : ℕ) : ℝ) + 1) := by
    intro S; simp [e2]
  have h : Real.exp (zeta N l) = ∏ i : Fin N, (1 + Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1)))) := by
    rw [zeta, Real.exp_sum,
      ← Fin.prod_univ_eq_prod_range (fun i => Real.exp (g (l * (2 * (i : ℝ) + 1)))) N]
    exact prod_congr rfl fun i _ => by rw [g, Real.exp_log (by positivity)]
  rw [h, Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hcast, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- `D(K) ≤ e^{lK} 𝒵(l)`（原典 159 行の形そのまま）。 -/
theorem D_le_exp_mul_Z (K : ℕ) {l : ℝ} (hl : 0 < l) : (D K : ℝ) ≤ Real.exp (l * K) * Z l := by
  have hZ : Real.exp (∑' i : ℕ, g (l * (2 * (i : ℝ) + 1))) = Z l :=
    Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl)
  rw [← hZ, ← Real.exp_add]
  rw [D_eq_stateCount (N := K) K (by omega)]
  calc (stateCount (N := K) K : ℝ)
      = ∑ S ∈ univ.filter (fun S : Finset (Fin K) => e2 S ≤ K), (1 : ℝ) := by simp [stateCount]
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin K) => e2 S ≤ K),
          Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS' : (e2 S : ℝ) ≤ K := by exact_mod_cast (mem_filter.1 hS).2
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    _ ≤ ∑ S : Finset (Fin K), Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => by positivity
    _ = Real.exp (l * K + zeta K l) := by rw [← mul_sum, sum_states, Real.exp_add]
    _ ≤ _ := by
        gcongr
        exact (summable_g hl).sum_le_tsum _ fun i _ => (g_pos _).le

/-- (Z2)：`D(K) ≤ e^{lK + A/l + ln 2}`。 -/
theorem D_le_exp (K : ℕ) {l : ℝ} (hl : 0 < l) :
    (D K : ℝ) ≤ Real.exp (l * K + (A / l + Real.log 2)) := by
  have hZ : 0 < Z l := by
    rw [Z, ← Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl)]
    exact Real.exp_pos _
  refine (D_le_exp_mul_Z K hl).trans ?_
  rw [Real.exp_add]
  gcongr
  rw [← Real.log_le_iff_le_exp hZ]
  linarith [(abs_le.1 (abs_log_Z_sub_le hl)).2]

/-- 3 つの傾き `l, l/(1-η), l/(1+η)` による分割（低い側・高い側・窓）。
`h₀ = (1-η)² A/l²`、`K = (1+η)² A/l²`。 -/
theorem three_tilts (K : ℕ) (hN : K ≤ 2 * N) {l h₀ m₁ m₂ : ℝ} (hl : 0 < l) (h1 : l ≤ m₁)
    (h2 : m₂ ≤ l) :
    Real.exp (zeta N l) ≤ Real.exp ((m₁ - l) * h₀ + zeta N m₁) +
      Real.exp (-((l - m₂) * K) + zeta N m₂) + Real.exp (-(l * h₀)) * D K := by
  have hD : (D K : ℝ) = ∑ S : Finset (Fin N), if e2 S ≤ K then (1 : ℝ) else 0 := by
    rw [D_eq_stateCount (N := N) K hN, stateCount]; simp
  rw [hD, Real.exp_add, Real.exp_add, ← sum_states, ← sum_states, ← sum_states, mul_sum, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  have p1 := Real.exp_pos ((m₁ - l) * h₀ + -(m₁ * (e2 S : ℝ)))
  have p2 := Real.exp_pos (-((l - m₂) * K) + -(m₂ * (e2 S : ℝ)))
  have p3 := Real.exp_pos (-(l * h₀))
  by_cases hK : e2 S ≤ K
  · rw [if_pos hK, mul_one]
    by_cases h0 : (e2 S : ℝ) ≤ h₀
    · have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp ((m₁ - l) * h₀ + -(m₁ * (e2 S : ℝ))) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp (-(l * h₀)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
  · rw [if_neg hK, mul_zero]
    have hK' : (K : ℝ) ≤ e2 S := by exact_mod_cast (not_le.1 hK).le
    have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp (-((l - m₂) * K) + -(m₂ * (e2 S : ℝ))) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith

/-- (Z3)：`l² K = (1+η)² A` で `η² A/l ≥ 4 ln 2` なら
`ln D(K) ≥ (1 + (1-η)²) A/l − 2 ln 2`。 -/
theorem log_D_ge (K : ℕ) {l η : ℝ} (hl : 0 < l) (h0 : 0 < η) (h1 : η < 1)
    (hK : l * K = (1 + η) ^ 2 * (A / l)) (hbig : 4 * Real.log 2 ≤ η ^ 2 * (A / l)) :
    (1 + (1 - η) ^ 2) * (A / l) - 2 * Real.log 2 ≤ Real.log (D K) := by
  have hη : 0 < 1 - η := by linarith
  have hη' : 0 < 1 + η := by linarith
  obtain ⟨N, hzN, hKN⟩ := ((eventually_le_zeta hl).and (eventually_ge_atTop K)).exists
  set X := A / l with hX
  have hm₁ : 0 < l / (1 - η) := by positivity
  have hm₂ : 0 < l / (1 + η) := by positivity
  have h3 := three_tilts (N := N) K (by omega) (h₀ := (1 - η) ^ 2 * X / l) (m₁ := l / (1 - η))
    (m₂ := l / (1 + η)) hl ((le_div_iff₀ hη).2 (by nlinarith)) ((div_le_iff₀ hη').2 (by nlinarith))
  have hz₁ : zeta N (l / (1 - η)) ≤ (1 - η) * X + Real.log 2 := by
    have := zeta_le N hm₁
    have e : A / (l / (1 - η)) = (1 - η) * X := by rw [hX]; field_simp
    rwa [e] at this
  have hz₂ : zeta N (l / (1 + η)) ≤ (1 + η) * X + Real.log 2 := by
    have := zeta_le N hm₂
    have e : A / (l / (1 + η)) = (1 + η) * X := by rw [hX]; field_simp
    rwa [e] at this
  have e1 : (l / (1 - η) - l) * ((1 - η) ^ 2 * X / l) = η * (1 - η) * X := by
    field_simp; ring
  have e2' : (l - l / (1 + η)) * K = η * (1 + η) * X := by
    have : (l - l / (1 + η)) * K = η / (1 + η) * (l * K) := by field_simp; ring
    rw [this, hK]; field_simp
  have e3 : l * ((1 - η) ^ 2 * X / l) = (1 - η) ^ 2 * X := by field_simp
  rw [e1, e2', e3] at h3
  have hlog4 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log two_pos]; norm_num
  have hlog2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  -- 低い側・高い側はそれぞれ全体の 1/4 以下
  have q1 : Real.exp (η * (1 - η) * X + zeta N (l / (1 - η))) ≤
      1 / 4 * Real.exp (X - Real.log 2) := by
    rw [← hlog4, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have q2 : Real.exp (-(η * (1 + η) * X) + zeta N (l / (1 + η))) ≤
      1 / 4 * Real.exp (X - Real.log 2) := by
    rw [← hlog4, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have q3 : Real.exp (X - Real.log 2) ≤ Real.exp (zeta N l) := Real.exp_le_exp.2 hzN
  have q4 : Real.exp (X - Real.log 2) * Real.exp (-Real.log 2) ≤
      Real.exp (-((1 - η) ^ 2 * X)) * D K := by rw [hlog2]; linarith
  have hDpos : (0 : ℝ) < D K := by exact_mod_cast one_le_D K
  have q5 := Real.log_le_log (by positivity) q4
  rw [← Real.exp_add, Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hDpos.ne', Real.log_exp] at q5
  linarith

/-! ## 両側の評価と極限 -/

/-- 上界：`ln D(K) ≤ 2√A √K + ln 2`（`K ≥ 1`）。 -/
theorem log_D_le_sqrt (K : ℕ) (hK : 1 ≤ K) :
    Real.log (D K) ≤ 2 * Real.sqrt A * Real.sqrt K + Real.log 2 := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  have hr2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt A_pos.le
  have hs2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
  have h := Real.log_le_log (by exact_mod_cast one_le_D K)
    (D_le_exp K (show 0 < Real.sqrt A / Real.sqrt K by positivity))
  rw [Real.log_exp] at h
  have e1 : Real.sqrt A / Real.sqrt K * K = Real.sqrt A * Real.sqrt K := by
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc, hs2]
  have e2' : A / (Real.sqrt A / Real.sqrt K) = Real.sqrt A * Real.sqrt K := by
    rw [div_div_eq_mul_div, div_eq_iff hr.ne']
    nlinarith
  rw [e1, e2'] at h
  linarith

/-- 下界：`0 < η < 1` と `η² √A √K ≥ 4(1+η) ln 2` で
`ln D(K) ≥ (2 − 4η) √A √K − 2 ln 2`。 -/
theorem log_D_ge_sqrt (K : ℕ) (hK : 1 ≤ K) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (hbig : 4 * (1 + η) * Real.log 2 ≤ η ^ 2 * (Real.sqrt A * Real.sqrt K)) :
    (2 - 4 * η) * (Real.sqrt A * Real.sqrt K) - 2 * Real.log 2 ≤ Real.log (D K) := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  have hr2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt A_pos.le
  have hs2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
  have hη' : 0 < 1 + η := by linarith
  set r := Real.sqrt A
  set s := Real.sqrt K
  have hl : 0 < (1 + η) * r / s := by positivity
  have eX : A / ((1 + η) * r / s) = r * s / (1 + η) := by
    rw [← hr2]; field_simp
  have h := log_D_ge K hl h0 h1 (by rw [eX, ← hs2]; field_simp)
    (by rw [eX, ← mul_div_assoc, le_div_iff₀ hη']; linarith)
  rw [eX] at h
  have : (2 - 4 * η) * (r * s) ≤ (1 + (1 - η) ^ 2) * (r * s / (1 + η)) := by
    rw [← mul_div_assoc, le_div_iff₀ hη']
    nlinarith [mul_pos hr hs, mul_nonneg (sq_nonneg η) (mul_pos hr hs).le]
  linarith

theorem tendsto_sqrt_natCast : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- **極限の形**：`ln D(K) / √K → 2√A`。 -/
theorem tendsto_log_D :
    Tendsto (fun K : ℕ => Real.log (D K) / Real.sqrt K) atTop (𝓝 (2 * Real.sqrt A)) := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hinv : ∀ C : ℝ, Tendsto (fun K : ℕ => C / Real.sqrt K) atTop (𝓝 0) := fun C =>
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- 下側：`η` を小さく取る
    obtain ⟨η, h0, h1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ a < (2 - 4 * η) * Real.sqrt A := by
      refine ⟨min (1 / 2) ((2 * Real.sqrt A - a) / (8 * Real.sqrt A)), ?_, ?_, ?_⟩
      · exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      · exact (min_le_left _ _).trans_lt (by norm_num)
      · have h := min_le_right (1 / 2 : ℝ) ((2 * Real.sqrt A - a) / (8 * Real.sqrt A))
        rw [le_div_iff₀ (by positivity)] at h
        nlinarith
    have ht : Tendsto (fun K : ℕ => (2 - 4 * η) * Real.sqrt A - 2 * Real.log 2 / Real.sqrt K) atTop
        (𝓝 ((2 - 4 * η) * Real.sqrt A)) := by
      simpa using tendsto_const_nhds.sub (hinv (2 * Real.log 2))
    filter_upwards [ht.eventually (lt_mem_nhds hη), eventually_ge_atTop 1,
      (tendsto_sqrt_natCast.const_mul_atTop (show 0 < η ^ 2 * Real.sqrt A by positivity)).eventually
        (eventually_ge_atTop (4 * (1 + η) * Real.log 2))] with K h2 hK h3
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
    refine h2.trans_le ?_
    rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    have := log_D_ge_sqrt K hK h0 h1 (by linarith)
    linarith
  · have ht : Tendsto (fun K : ℕ => 2 * Real.sqrt A + Real.log 2 / Real.sqrt K) atTop
        (𝓝 (2 * Real.sqrt A)) := by
      simpa using tendsto_const_nhds.add (hinv (Real.log 2))
    filter_upwards [ht.eventually (gt_mem_nhds ha), eventually_ge_atTop 1] with K h2 hK
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
    refine lt_of_le_of_lt ?_ h2
    rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    exact log_D_le_sqrt K hK

/-- **目標 1**：`ln D(K) / √K` は正の極限を持つ。 -/
theorem exists_limit : ∃ c > 0, Tendsto (fun K : ℕ => Real.log (D K) / Real.sqrt K) atTop (𝓝 c) :=
  ⟨2 * Real.sqrt A, by have := Real.sqrt_pos.2 A_pos; positivity, tendsto_log_D⟩

/-- 打ち切り `N(K)` つきの版：`K ≤ 2 N(K)` なら有限の状態数 `stateCount` でも同じ極限。 -/
theorem tendsto_log_stateCount (N : ℕ → ℕ) (hN : ∀ K, K ≤ 2 * N K) :
    Tendsto (fun K : ℕ => Real.log (stateCount (N := N K) K) / Real.sqrt K) atTop
      (𝓝 (2 * Real.sqrt A)) :=
  tendsto_log_D.congr fun K => by rw [D_eq_stateCount (N := N K) K (hN K)]

/-! ## 原典の形（168–174 行） -/

/-- 原典の定数 `c = 2√A_原典 / ln 2`（168 行）。ここの `A` は原典の半分なので `2√(2A) / ln 2`。 -/
noncomputable def c : ℝ := 2 * Real.sqrt (2 * A) / Real.log 2

theorem c_pos : 0 < c := by
  have := Real.sqrt_pos.2 (show 0 < 2 * A by linarith [A_pos])
  have := Real.log_pos (one_lt_two (α := ℝ))
  unfold c; positivity

/-- `c` は原典の式そのまま：`c = 2 √(∫₀^∞ ln(1+e^{-x}) dx) / ln 2`。 -/
theorem c_eq : c = 2 * Real.sqrt (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x))) /
    Real.log 2 := by
  have : 2 * A = ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x)) := by
    unfold A; rw [mul_div_cancel₀ _ (two_ne_zero)]; rfl
  rw [c, this]

/-- 原典 168 行：`log₂ D(H) ∼ c √H`（`H` は実数のまま `→ ∞`）。 -/
theorem tendsto_logb_srcD :
    Tendsto (fun H : ℝ => Real.logb 2 (srcD H) / Real.sqrt H) atTop (𝓝 c) := by
  have hfl : Tendsto (fun H : ℝ => ⌊2 * H⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have h1 := tendsto_log_D.comp hfl
  have h2 : Tendsto (fun H : ℝ => Real.sqrt ((⌊2 * H⌋₊ : ℝ) / H)) atTop (𝓝 (Real.sqrt 2)) :=
    (Real.continuous_sqrt.tendsto 2).comp (tendsto_nat_floor_mul_div_atTop (by norm_num))
  have h3 := (h1.mul h2).div_const (Real.log 2)
  have e : 2 * Real.sqrt A * Real.sqrt 2 / Real.log 2 = c := by
    rw [c, Real.sqrt_mul (by norm_num)]; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hf : 0 < (⌊2 * H⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_pos.2 (by linarith)
  have hs := Real.sqrt_pos.2 hf
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.2 (by linarith)
  simp only [Function.comp]
  rw [srcD_eq (by linarith), Real.logb, Real.sqrt_div hf.le]
  field_simp

/-- 同じことを `o(√H)` で：`log₂ D(H) − c√H = o(√H)`。 -/
theorem logb_srcD_isLittleO :
    (fun H : ℝ => Real.logb 2 (srcD H) - c * Real.sqrt H) =o[atTop] fun H : ℝ => Real.sqrt H := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with H hH h
    exact absurd h (Real.sqrt_pos.2 hH).ne')]
  have h := tendsto_logb_srcD.sub_const c
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  have := Real.sqrt_pos.2 hH
  field_simp

/-- エネルギーの上界が `x_n / n² → a > 0` なら `log₂ D(x_n) / n → c √a`。 -/
theorem tendsto_logb_srcD_of_sq {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : Tendsto (fun n : ℕ => x n / (n : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => Real.logb 2 (srcD (x n)) / n) atTop (𝓝 (c * Real.sqrt a)) := by
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hxt : Tendsto x atTop atTop := by
    refine (hx.pos_mul_atTop ha hsq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  refine ((tendsto_logb_srcD.comp hxt).mul ((Real.continuous_sqrt.tendsto a).comp hx)).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hxt.eventually (eventually_gt_atTop 0)] with n hn hxn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.sqrt_pos.2 hxn
  simp only [Function.comp]
  rw [Real.sqrt_div hxn.le, Real.sqrt_sq hn'.le]
  field_simp

/-- `D(x_n) − 1`（空でない状態の個数。原典 172 行の `d_X`）でも同じ極限。 -/
theorem tendsto_logb_srcD_sub_one {x : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun n : ℕ => Real.logb 2 (srcD (x n)) / n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => Real.logb 2 ((srcD (x n) : ℝ) - 1) / n) atTop (𝓝 b) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlow := h.sub hinv
  rw [sub_zero] at hlow
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (2 : ℝ) ≤ srcD (x n) := by
    filter_upwards [eventually_gt_atTop 0, hlow.eventually (lt_mem_nhds hb)] with n hn h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨hn, ?_⟩
    rw [← sub_div, lt_div_iff₀ hn', zero_mul, sub_pos] at h1
    by_contra hlt
    have hlt' : srcD (x n) < 2 := by exact_mod_cast not_le.1 hlt
    interval_cases hd : srcD (x n) <;> norm_num at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h ?_ ?_
  · filter_upwards [hev] with n ⟨hn, h2⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← sub_div]
    gcongr
    have : Real.logb 2 ((srcD (x n) : ℝ) / 2) ≤ Real.logb 2 ((srcD (x n) : ℝ) - 1) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    rwa [Real.logb_div (by linarith) two_ne_zero, Real.logb_self_eq_one one_lt_two] at this
  · filter_upwards [hev] with n ⟨hn, h2⟩
    gcongr
    · exact one_lt_two
    · linarith
    · linarith

/-- **原典の最後のパラメータ選び**（170–174 行）。`H = (nt/c)²`、`E = (nu/c)²`、`s = ⌊δn²/c²⌋` と
置くと、`log₂ d_X / n → t`（`d_X = D(H) − 1`）、`log₂ d_Y / n → u`（`d_Y = D(E)`）、
`log₂ D(E+H±s) / n → √(t²+u²±δ)`。
限定：`t, u > 0`、`|δ| < t² + u²`（2 つのずらしたエネルギーが `n → ∞` で正になる条件、原典 171 行）。
原典の `poly(H+1)` の因子はここに含めていない。 -/
theorem source_parameters {t u δ : ℝ} (ht : 0 < t) (hu : 0 < u) (hδ : |δ| < t ^ 2 + u ^ 2) :
    Tendsto (fun n : ℕ => Real.logb 2 ((srcD ((n * t / c) ^ 2) : ℝ) - 1) / n) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (srcD ((n * u / c) ^ 2)) / n) atTop (𝓝 u) ∧
    Tendsto (fun n : ℕ => Real.logb 2
      (srcD ((n * u / c) ^ 2 + (n * t / c) ^ 2 + ⌊δ * n ^ 2 / c ^ 2⌋)) / n) atTop
      (𝓝 (Real.sqrt (t ^ 2 + u ^ 2 + δ))) ∧
    Tendsto (fun n : ℕ => Real.logb 2
      (srcD ((n * u / c) ^ 2 + (n * t / c) ^ 2 - ⌊δ * n ^ 2 / c ^ 2⌋)) / n) atTop
      (𝓝 (Real.sqrt (t ^ 2 + u ^ 2 - δ))) := by
  have hc := c_pos
  obtain ⟨hδ1, hδ2⟩ := abs_lt.1 hδ
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hone : ∀ v : ℝ, Tendsto (fun n : ℕ => ((n : ℝ) * v / c) ^ 2 / (n : ℝ) ^ 2) atTop
      (𝓝 (v ^ 2 / c ^ 2)) := fun v => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hs : Tendsto (fun n : ℕ => ((⌊δ * (n : ℝ) ^ 2 / c ^ 2⌋ : ℤ) : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (δ / c ^ 2)) := by
    have hlow : Tendsto (fun n : ℕ => δ / c ^ 2 - 1 / (n : ℝ) ^ 2) atTop (𝓝 (δ / c ^ 2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hsq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      have := Int.sub_one_lt_floor (δ * (n : ℝ) ^ 2 / c ^ 2)
      have e : δ / c ^ 2 * (n : ℝ) ^ 2 = δ * (n : ℝ) ^ 2 / c ^ 2 := by ring
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      have := Int.floor_le (δ * (n : ℝ) ^ 2 / c ^ 2)
      have e : δ / c ^ 2 * (n : ℝ) ^ 2 = δ * (n : ℝ) ^ 2 / c ^ 2 := by ring
      linarith
  have hval : ∀ v : ℝ, c * Real.sqrt (v / c ^ 2) = Real.sqrt v := fun v => by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc.le]; field_simp
  have one : ∀ v : ℝ, 0 < v →
      Tendsto (fun n : ℕ => Real.logb 2 (srcD ((n * v / c) ^ 2)) / n) atTop (𝓝 v) := fun v hv => by
    have := tendsto_logb_srcD_of_sq (by positivity) (hone v)
    rwa [hval, Real.sqrt_sq hv.le] at this
  refine ⟨tendsto_logb_srcD_sub_one ht (one t ht), one u hu, ?_, ?_⟩
  · rw [← hval (t ^ 2 + u ^ 2 + δ)]
    refine tendsto_logb_srcD_of_sq (div_pos (by linarith) (by positivity)) ?_
    have := ((hone u).add (hone t)).add hs
    refine (this.congr fun n => by ring).trans (le_of_eq ?_)
    congr 1; ring
  · rw [← hval (t ^ 2 + u ^ 2 - δ)]
    refine tendsto_logb_srcD_of_sq (div_pos (by linarith) (by positivity)) ?_
    have := ((hone u).add (hone t)).sub hs
    refine (this.congr fun n => by ring).trans (le_of_eq ?_)
    congr 1; ring

end DIMENTION.StateCountLimit
