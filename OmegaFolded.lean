import Mathlib

/-!
# OmegaFolded

折りたたんだ立方体の配置（`e` 3 点・`o` 2 点、組の中が √2、組の間が 1）と仮定の束 `Shared` から、
周長 ≤ ω·δ ならば `12 / (3√5 − 1) ≤ ω`（≈ 2.1023）を示す。

下敷き：`OmegaBound.lean`（`Shared`・`copy_increment`・`five_point`）と
`FoldedForced.lean`（`IsMid`・`HasMid`・`dist_mid_sq_le`・`mid_even_odd_eq`・`center_unique`）。
import できないので、使う定義・定理は証明ごと写す（各 docstring に元のファイル名）。
-/

namespace DIMENTION.OmegaFolded

/-! ## 写し（元：OmegaBound.lean） -/

section Copy1

variable {X : Type*} [DecidableEq X]

/-- 写し（元：OmegaBound.lean）。仮定の束。 -/
structure Shared (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

/-- 写し（元：OmegaBound.lean）。 -/
theorem copy_increment {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {I : Finset X} {a b z : X} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hz : z ∉ I) :
    δ (insert z I) - δ I ≤ (d a z + d z b - d a b) / 2 := by
  have hza : a ≠ z := fun e => hz (e ▸ ha)
  have hzb : b ≠ z := fun e => hz (e ▸ hb)
  have hint : I ∩ {a, b, z} = {a, b} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h1 | h1 | h1⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd (h1 ▸ hx) hz
    · rintro (h1 | h1)
      · exact ⟨h1 ▸ ha, Or.inl h1⟩
      · exact ⟨h1 ▸ hb, Or.inr (Or.inl h1)⟩
  have huni : I ∪ {a, b, z} = insert z I := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hx | h1 | h1 | h1)
      · exact Or.inr hx
      · exact Or.inr (h1 ▸ ha)
      · exact Or.inr (h1 ▸ hb)
      · exact Or.inl h1
    · rintro (h1 | hx)
      · exact Or.inr (Or.inr (Or.inr h1))
      · exact Or.inl hx
  have hne : (I ∩ {a, b, z}).Nonempty := ⟨a, by rw [hint]; simp⟩
  have h2 := h.submod I {a, b, z} hne
  rw [hint, huni, h.two a b hab] at h2
  have h3 := h.three a b z hab hzb hza
  have s1 := h.symm z a
  have s2 := h.symm b z
  linarith

/-- 写し（元：OmegaBound.lean）。互いに異なる 5 点についての不等式。 -/
theorem five_point {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {a₁ a₂ a₃ p q : X}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q) :
    2 * δ {a₁, a₂, a₃} + d p q ≤
      (d a₁ p + d a₁ q) + (d a₂ p + d a₂ q) + (d a₃ p + d a₃ q) := by
  have e1 := copy_increment h (I := {a₁, a₂}) (a := a₁) (b := a₂) (z := p)
    (by simp) (by simp) h12 (by simp [h1p.symm, h2p.symm])
  have e2 := copy_increment h (I := insert p {a₁, a₂}) (a := a₂) (b := a₁) (z := q)
    (by simp) (by simp) h12.symm (by simp [hpq.symm, h1q.symm, h2q.symm])
  set A : Finset X := insert q (insert p {a₁, a₂}) with hA
  set B : Finset X := {a₃, p, q} with hB
  have hint : A ∩ B = {p, q} := by
    ext x
    simp only [hA, hB, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2 with rfl | rfl | rfl
      · rcases h1 with e | e | e | e
        · exact absurd e h3q
        · exact absurd e h3p
        · exact absurd e.symm h13
        · exact absurd e.symm h23
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
  have hne : (A ∩ B).Nonempty := ⟨p, by rw [hint]; simp⟩
  have hs := h.submod A B hne
  rw [hint, h.two p q hpq] at hs
  have hsub : ({a₁, a₂, a₃} : Finset X) ⊆ A ∪ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [hA, hB, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inl rfl)
  have hm := h.mono _ _ hsub
  have h3 := h.three a₃ p q h3p hpq h3q
  have hd12 := h.two a₁ a₂ h12
  have s1 := h.symm p a₂
  have s2 := h.symm q a₁
  have s3 := h.symm q a₃
  have s4 := h.symm a₂ a₁
  linarith

end Copy1

/-! ## 写し（元：FoldedForced.lean） -/

/-- 写し（元：FoldedForced.lean）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- 写し（元：FoldedForced.lean）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

section Copy2

variable {X : Type*} [MetricSpace X] {ι κ : Type*} {e : ι → X} {o : κ → X}

/-- 写し（元：FoldedForced.lean）。 -/
theorem dist_mid_sq_le {m x y z : X} (hm : IsMid m x y) (hxy : dist x y ^ 2 = 2)
    (hx : dist z x ^ 2 = 1) (hy : dist z y ^ 2 = 1) : dist z m ^ 2 ≤ 1 / 2 := by
  have := hm z
  linarith

/-- 写し（元：FoldedForced.lean）。 -/
theorem mid_even_odd_eq
    (He : ∀ i j, i ≠ j → dist (e i) (e j) ^ 2 = 2)
    (Ho : ∀ i j, i ≠ j → dist (o i) (o j) ^ 2 = 2)
    (Heo : ∀ i j, dist (e i) (o j) ^ 2 = 1)
    {i i' : ι} {j j' : κ} (hi : i ≠ i') (hj : j ≠ j') {m m' : X}
    (hm : IsMid m (e i) (e i')) (hm' : IsMid m' (o j) (o j')) : m = m' := by
  have h1 := dist_mid_sq_le hm' (Ho j j' hj) (Heo i j) (Heo i j')
  have h2 := dist_mid_sq_le hm' (Ho j j' hj) (Heo i' j) (Heo i' j')
  have h3 := hm m'
  rw [He i i' hi, dist_comm m' (e i), dist_comm m' (e i')] at h3
  have h4 : dist m' m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)).symm

/-- 写し（元：FoldedForced.lean）。 -/
theorem dist_sq_eq_half {O x y : X} (hxy : dist x y ^ 2 = 2) (hx : dist O x ^ 2 ≤ 1 / 2)
    (hy : dist O y ^ 2 ≤ 1 / 2) : dist O x ^ 2 = 1 / 2 := by
  have h := dist_triangle_left x y O
  have h2 : dist x y ^ 2 ≤ (dist O x + dist O y) ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
  nlinarith [sq_nonneg (dist O x - dist O y)]

/-- 写し（元：FoldedForced.lean）。共通の中心 `O`。 -/
theorem center_unique [Nontrivial ι] [Nontrivial κ]
    (He : ∀ i j, i ≠ j → dist (e i) (e j) ^ 2 = 2)
    (Ho : ∀ i j, i ≠ j → dist (o i) (o j) ^ 2 = 2)
    (Heo : ∀ i j, dist (e i) (o j) ^ 2 = 1) (hX : HasMid X) :
    ∃ O : X, (∀ i i', i ≠ i' → IsMid O (e i) (e i')) ∧
      (∀ j j', j ≠ j' → IsMid O (o j) (o j')) ∧
      (∀ i, dist O (e i) ^ 2 = 1 / 2) ∧ (∀ j, dist O (o j) ^ 2 = 1 / 2) := by
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne ι
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne κ
  obtain ⟨O, hO⟩ := hX (e i₀) (e i₁)
  have hOo : ∀ j j', j ≠ j' → IsMid O (o j) (o j') := fun j j' h => by
    obtain ⟨m, hm⟩ := hX (o j) (o j')
    rwa [mid_even_odd_eq He Ho Heo hi h hO hm]
  have hOe : ∀ i i', i ≠ i' → IsMid O (e i) (e i') := fun i i' h => by
    obtain ⟨m, hm⟩ := hX (e i) (e i')
    rwa [← mid_even_odd_eq He Ho Heo h hj hm (hOo j₀ j₁ hj)]
  have le_e : ∀ i, dist O (e i) ^ 2 ≤ 1 / 2 := fun i => by
    rw [dist_comm]
    exact dist_mid_sq_le (hOo j₀ j₁ hj) (Ho _ _ hj) (Heo i j₀) (Heo i j₁)
  have le_o : ∀ j, dist O (o j) ^ 2 ≤ 1 / 2 := fun j => by
    rw [dist_comm]
    exact dist_mid_sq_le hO (He _ _ hi) (by rw [dist_comm]; exact Heo i₀ j)
      (by rw [dist_comm]; exact Heo i₁ j)
  refine ⟨O, hOe, hOo, fun i => ?_, fun j => ?_⟩
  · obtain ⟨i', h⟩ := exists_ne i
    exact dist_sq_eq_half (He i i' h.symm) (le_e i) (le_e i')
  · obtain ⟨j', h⟩ := exists_ne j
    exact dist_sq_eq_half (Ho j j' h.symm) (le_o j) (le_o j')

end Copy2

/-! ## 本体 -/

section Main

variable {X : Type*} [MetricSpace X]

/-- 補助：非負の実数は二乗の比較から比較できる。 -/
theorem le_of_sq_le' {a c : ℝ} (_ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c ^ 2) : a ≤ c := by
  nlinarith

/-- 補助：距離の二乗が `c` なら距離は `√c`。 -/
theorem dist_eq_sqrt_of_sq {x y : X} {c : ℝ} (h : dist x y ^ 2 = c) : dist x y = Real.sqrt c := by
  rw [← h, Real.sqrt_sq dist_nonneg]

/-- 補題 1：`O` と `o j` の `IsMid` の点 `p` について。
（依頼文の `o 0` を一般の `o j` に広げ、`Heo` を仮定に明示した。） -/
theorem mid_point_dist {e : Fin 3 → X} {o : Fin 2 → X} {O p : X}
    (_hO : IsMid O (o 0) (o 1))
    (Heo : ∀ i j, dist (e i) (o j) ^ 2 = 1)
    (hOo : ∀ j, dist O (o j) ^ 2 = 1 / 2) (hOe : ∀ i, dist O (e i) ^ 2 = 1 / 2)
    {j : Fin 2} (hp : IsMid p O (o j)) :
    (∀ i, dist (e i) p ^ 2 ≤ 5 / 8) ∧ dist O p ^ 2 ≤ 1 / 8 ∧ dist (o j) p ^ 2 ≤ 1 / 8 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have h := hp (e i)
    rw [hOo j, dist_comm (e i) O, hOe i, Heo i j] at h
    linarith
  · have h := hp O
    rw [hOo j, dist_self] at h
    linarith
  · have h := hp (o j)
    rw [dist_comm (o j) O, hOo j, dist_self] at h
    linarith

/-- 補題 2：`p`（`O` と `o 0` の `IsMid`）と `q`（`O` と `o 1` の `IsMid`）は `1/√2` 以上離れる。 -/
theorem pq_dist_ge {o : Fin 2 → X} {O p q : X}
    (Ho : dist (o 0) (o 1) ^ 2 = 2) (hOo : ∀ j, dist O (o j) ^ 2 = 1 / 2)
    (hp : IsMid p O (o 0)) (hq : IsMid q O (o 1)) :
    1 / Real.sqrt 2 ≤ dist p q := by
  set s := Real.sqrt 2 with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : dist (o 0) p ^ 2 ≤ 1 / 8 := by
    have h := hp (o 0)
    rw [dist_comm (o 0) O, hOo 0, dist_self] at h
    linarith
  have hv : dist (o 1) q ^ 2 ≤ 1 / 8 := by
    have h := hq (o 1)
    rw [dist_comm (o 1) O, hOo 1, dist_self] at h
    linarith
  have hu' : dist (o 0) p ≤ s / 4 :=
    le_of_sq_le' dist_nonneg (by positivity) (by nlinarith)
  have hv' : dist (o 1) q ≤ s / 4 :=
    le_of_sq_le' dist_nonneg (by positivity) (by nlinarith)
  have hd : dist (o 0) (o 1) = s := dist_eq_sqrt_of_sq Ho
  have ht1 := dist_triangle4 (o 0) p q (o 1)
  rw [dist_comm q (o 1)] at ht1
  rw [div_le_iff₀ hs0]
  nlinarith

/-- 主定理：折りたたんだ立方体の配置から `12 / (3√5 − 1) ≤ ω`。 -/
theorem omega_of_folded [DecidableEq X] (hX : HasMid X) {δ : Finset X → ℝ}
    (hS : Shared (fun a b : X => dist a b) δ) {e : Fin 3 → X} {o : Fin 2 → X}
    (He : ∀ i j, i ≠ j → dist (e i) (e j) ^ 2 = 2)
    (Ho : dist (o 0) (o 1) ^ 2 = 2)
    (Heo : ∀ i j, dist (e i) (o j) ^ 2 = 1)
    {ω : ℝ} (hω : dist (e 0) (e 1) + dist (e 1) (e 2) + dist (e 2) (e 0) ≤ ω * δ {e 0, e 1, e 2}) :
    12 / (3 * Real.sqrt 5 - 1) ≤ ω := by
  set s := Real.sqrt 2 with hs
  set t := Real.sqrt 5 with ht
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have Ho' : ∀ i j : Fin 2, i ≠ j → dist (o i) (o j) ^ 2 = 2 := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact Ho
    · rw [dist_comm]; exact Ho
    · exact absurd rfl h
  obtain ⟨O, -, hOo2, hOe, hOo⟩ := center_unique He Ho' Heo hX
  obtain ⟨p, hp⟩ := hX O (o 0)
  obtain ⟨q, hq⟩ := hX O (o 1)
  have hO01 := hOo2 0 1 (by decide)
  obtain ⟨hep, hOp, -⟩ := mid_point_dist hO01 Heo hOo hOe hp
  obtain ⟨heq, hOq, -⟩ := mid_point_dist hO01 Heo hOo hOe hq
  have hpq := pq_dist_ge Ho hOo hp hq
  have hc2 : (t * s / 4) ^ 2 = 5 / 8 := by
    rw [show (t * s / 4) ^ 2 = t ^ 2 * s ^ 2 / 16 by ring, ht2, hs2]; norm_num
  have bp : ∀ i, dist (e i) p ≤ t * s / 4 := fun i =>
    le_of_sq_le' dist_nonneg (by positivity) (by rw [hc2]; exact hep i)
  have bq : ∀ i, dist (e i) q ≤ t * s / 4 := fun i =>
    le_of_sq_le' dist_nonneg (by positivity) (by rw [hc2]; exact heq i)
  have hpq' : s / 2 ≤ dist p q := by
    have : 1 / s = s / 2 := by field_simp; linarith
    linarith
  -- 相異性
  have nee : ∀ i j, i ≠ j → e i ≠ e j := fun i j h hij => by
    have := He i j h; rw [hij, dist_self] at this; norm_num at this
  have nep : ∀ i, e i ≠ p := fun i hi => by
    have := hOe i; rw [hi] at this; linarith
  have neq : ∀ i, e i ≠ q := fun i hi => by
    have := hOe i; rw [hi] at this; linarith
  have npq : p ≠ q := fun h => by
    rw [h, dist_self] at hpq'; linarith
  have h5 := five_point hS (nee 0 1 (by decide)) (nee 0 2 (by decide)) (nep 0) (neq 0)
    (nee 1 2 (by decide)) (nep 1) (neq 1) (nep 2) (neq 2) npq
  have hδ : δ {e 0, e 1, e 2} ≤ s * (3 * t - 1) / 4 := by
    have := bp 0; have := bp 1; have := bp 2; have := bq 0; have := bq 1; have := bq 2
    nlinarith
  -- 下からの評価 δ ≥ √2
  have dee : ∀ i j, i ≠ j → dist (e i) (e j) = s := fun i j h => dist_eq_sqrt_of_sq (He i j h)
  have hsub : ({e 0, e 1} : Finset X) ⊆ {e 0, e 1, e 2} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hm := hS.mono _ _ hsub
  rw [hS.two _ _ (nee 0 1 (by decide))] at hm
  rw [dee 0 1 (by decide)] at hm
  rw [dee 0 1 (by decide), dee 1 2 (by decide), dee 2 0 (by decide)] at hω
  have h3t : 0 < 3 * t - 1 := by nlinarith
  have hωpos : 0 < ω := by
    by_contra hneg
    have : ω * δ {e 0, e 1, e 2} ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hneg) (by linarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hδ hωpos.le
  rw [div_le_iff₀ h3t]
  have key : s * 12 ≤ s * (ω * (3 * t - 1)) := by nlinarith
  exact le_of_mul_le_mul_left key hs0

/-- 系：`21/10 ≤ ω`（`√5 < 2.2361` による数値評価）。 -/
theorem omega_of_folded_num [DecidableEq X] (hX : HasMid X) {δ : Finset X → ℝ}
    (hS : Shared (fun a b : X => dist a b) δ) {e : Fin 3 → X} {o : Fin 2 → X}
    (He : ∀ i j, i ≠ j → dist (e i) (e j) ^ 2 = 2)
    (Ho : dist (o 0) (o 1) ^ 2 = 2)
    (Heo : ∀ i j, dist (e i) (o j) ^ 2 = 1)
    {ω : ℝ} (hω : dist (e 0) (e 1) + dist (e 1) (e 2) + dist (e 2) (e 0) ≤ ω * δ {e 0, e 1, e 2}) :
    (21 : ℝ) / 10 ≤ ω := by
  have hmain := omega_of_folded hX hS He Ho Heo hω
  set t := Real.sqrt 5 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have htu : t < 2.2361 := by nlinarith
  have h3t : 0 < 3 * t - 1 := by nlinarith
  have : (21 : ℝ) / 10 ≤ 12 / (3 * t - 1) := by
    rw [le_div_iff₀ h3t]; nlinarith
  linarith

end Main

end DIMENTION.OmegaFolded
