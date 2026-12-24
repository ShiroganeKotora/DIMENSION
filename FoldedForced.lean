import Mathlib

/-!
# 組の中が √2、組の間が 1 の二組の点は、中心を共有する

二組の点 `e`・`o` が、組の中で距離の二乗 2、組の間で距離の二乗 1 を持つとする。
距離空間の中で `IsMid` の点があれば、それは `e` のどの対でも `o` のどの対でも同じ 1 点 `O` で、
`O` からの距離の二乗はすべて 1/2 になる。組の中の 2 点は `O` を通り、組の間は `O` で直角になる。
仮定を満たす証人は、星型の木 2 つの ℓ2 の積に折りたたんだ立方体 `fold` の、偶数の 4 頂点と奇数の 4 頂点。
-/

namespace DIMENTION.FoldedForced

/-- `FoldedCube.lean` の `IsMid` の写し。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- `FoldedCube.lean` の `HasMid` の写し。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

section Forced

variable {X : Type*} [MetricSpace X] {ι κ : Type*} {e : ι → X} {o : κ → X}

/-- 距離の二乗が 2 の対の `IsMid` の点は、両端から距離 1 の点から見て距離の二乗が 1/2 以下。 -/
theorem dist_mid_sq_le {m x y z : X} (hm : IsMid m x y) (hxy : dist x y ^ 2 = 2)
    (hx : dist z x ^ 2 = 1) (hy : dist z y ^ 2 = 1) : dist z m ^ 2 ≤ 1 / 2 := by
  have := hm z
  linarith

/-- `e` の対の `IsMid` の点と `o` の対の `IsMid` の点は一致する。 -/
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

/-- 両端から距離の二乗 1/2 以下で、両端の距離の二乗が 2 なら、ちょうど 1/2。 -/
theorem dist_sq_eq_half {O x y : X} (hxy : dist x y ^ 2 = 2) (hx : dist O x ^ 2 ≤ 1 / 2)
    (hy : dist O y ^ 2 ≤ 1 / 2) : dist O x ^ 2 = 1 / 2 := by
  have h := dist_triangle_left x y O
  have h2 : dist x y ^ 2 ≤ (dist O x + dist O y) ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
  nlinarith [sq_nonneg (dist O x - dist O y)]

/-- すべての対の `IsMid` の点になる共通の中心 `O` があり、どの点からも距離の二乗は 1/2。 -/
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

/-- 距離の二乗が 2 の対は、両端から距離の二乗 1/2 の点を通る。 -/
theorem dist_eq_add_of_half {O x y : X} (hxy : dist x y ^ 2 = 2) (hx : dist O x ^ 2 = 1 / 2)
    (hy : dist O y ^ 2 = 1 / 2) : dist x y = dist x O + dist O y := by
  rw [dist_comm x O]
  have hab : dist O x = dist O y :=
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (hx.trans hy.symm)
  refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [hxy, hab]
  linarith [show (dist O y + dist O y) ^ 2 = 4 * dist O y ^ 2 by ring]

/-- `center_unique` の `O` について、組の間は `O` で直角、組の中は `O` を通る。 -/
theorem center_geodesic
    (He : ∀ i j, i ≠ j → dist (e i) (e j) ^ 2 = 2)
    (Ho : ∀ i j, i ≠ j → dist (o i) (o j) ^ 2 = 2)
    (Heo : ∀ i j, dist (e i) (o j) ^ 2 = 1) {O : X}
    (hOe : ∀ i, dist O (e i) ^ 2 = 1 / 2) (hOo : ∀ j, dist O (o j) ^ 2 = 1 / 2) :
    (∀ i j, dist (e i) (o j) ^ 2 = dist (e i) O ^ 2 + dist O (o j) ^ 2) ∧
      (∀ i i', i ≠ i' → dist (e i) (e i') = dist (e i) O + dist O (e i')) ∧
      (∀ j j', j ≠ j' → dist (o j) (o j') = dist (o j) O + dist O (o j')) := by
  refine ⟨fun i j => ?_, fun i i' h => dist_eq_add_of_half (He i i' h) (hOe i) (hOe i'),
    fun j j' h => dist_eq_add_of_half (Ho j j' h) (hOo j) (hOo j')⟩
  rw [Heo, dist_comm (e i) O, hOe, hOo]
  norm_num

end Forced

/-! ## 証人（ここから `forced_witness` の前までは `FoldedCube.lean` の写し） -/

/-- 足が 4 本の星型の木（`FoldedCube.lean` の写し）。 -/
abbrev S : Type :=
  {v : PiLp 1 (fun _ : Fin 4 => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

/-- 足 `i` の半径 `a` の点（写し）。 -/
def pt (i : Fin 4) (a : ℝ) (ha : 0 ≤ a) : S :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- 同じ足なら半径の差、違う足なら半径の和（写し）。 -/
theorem dist_pt (i j : Fin 4) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a ha) (pt j b hb) = if i = j then |a - b| else a + b := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  fin_cases i <;> fin_cases j <;>
    simp [pt, Fin.sum_univ_four, Real.dist_eq, abs_of_nonneg ha, abs_of_nonneg hb, add_comm]

/-- 星型の木 2 つの ℓ2 の積（写し）。 -/
abbrev X : Type := WithLp 2 (S × S)

/-- ℓ2 の積では、距離の二乗は成分の距離の二乗の和（写し）。 -/
theorem prod_dist_sq {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = (dist x.fst y.fst ^ (2 : ENNReal).toReal +
      dist x.snd y.snd ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    WithLp.prod_dist_eq_add (by norm_num) x y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (by positivity)]

/-- `prod_dist_sq` を `X` の組の形に書いたもの（写し）。 -/
theorem X_dist_sq (a b c d : S) :
    dist (WithLp.toLp 2 (a, b) : X) (WithLp.toLp 2 (c, d)) ^ 2 = dist a c ^ 2 + dist b d ^ 2 :=
  prod_dist_sq _ _

/-- 半径 `1/√2`（写し）。 -/
noncomputable def ρ : ℝ := 1 / √2

theorem ρ_nonneg : 0 ≤ ρ := by unfold ρ; positivity

theorem ρ_sq : ρ ^ 2 = 1 / 2 := by
  unfold ρ; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- 頂点に割り当てる足の番号（写し）。 -/
def leg (p : Fin 2 × Fin 2 × Fin 2) : Fin 4 := ⟨2 * p.1.val + p.2.1.val, by omega⟩

/-- 折りたたんだ立方体（写し）。 -/
noncomputable def fold (p : Fin 2 × Fin 2 × Fin 2) : X :=
  if p.1 + p.2.1 + p.2.2 = 0 then WithLp.toLp 2 (pt (leg p) ρ ρ_nonneg, pt 0 0 le_rfl)
  else WithLp.toLp 2 (pt 0 0 le_rfl, pt (leg p) ρ ρ_nonneg)

/-- 中心と、足の半径 `ρ` の点の距離の二乗（写し）。 -/
theorem dist_center_sq (k : Fin 4) :
    dist (pt 0 0 le_rfl) (pt k ρ ρ_nonneg) ^ 2 = 1 / 2 := by
  rw [dist_pt]; split_ifs <;> simp [ρ_sq]

theorem dist_leg_sq {k l : Fin 4} (h : k ≠ l) :
    dist (pt k ρ ρ_nonneg) (pt l ρ ρ_nonneg) ^ 2 = 2 := by
  rw [dist_pt, if_neg h]; linarith [ρ_sq, show (ρ + ρ) ^ 2 = 4 * ρ ^ 2 by ring]

/-- 偶奇が違えば距離の二乗は 1、同じ偶奇の異なる 2 点なら 2（写し）。 -/
theorem fold_dist_sq (p q : Fin 2 × Fin 2 × Fin 2) :
    dist (fold p) (fold q) ^ 2 =
      if (p.1 + p.2.1 + p.2.2 = 0 ↔ q.1 + q.2.1 + q.2.2 = 0) then
        (if leg p = leg q then 0 else 2) else 1 := by
  have hc := dist_center_sq
  have hc' : ∀ k, dist (pt k ρ ρ_nonneg) (pt 0 0 le_rfl) ^ 2 = 1 / 2 := fun k => by
    rw [dist_comm]; exact hc k
  unfold fold
  by_cases hp : p.1 + p.2.1 + p.2.2 = 0 <;> by_cases hq : q.1 + q.2.1 + q.2.2 = 0
  · rw [if_pos hp, if_pos hq, if_pos (iff_of_true hp hq), X_dist_sq, dist_self (pt 0 0 le_rfl)]
    split_ifs with hl
    · rw [hl, dist_self]; norm_num
    · rw [dist_leg_sq hl]; norm_num
  · rw [if_pos hp, if_neg hq, if_neg (fun h => hq (h.1 hp)), X_dist_sq, hc, hc']; norm_num
  · rw [if_neg hp, if_pos hq, if_neg (fun h => hp (h.2 hq)), X_dist_sq, hc, hc']; norm_num
  · rw [if_neg hp, if_neg hq, if_pos (iff_of_false hp hq), X_dist_sq, dist_self (pt 0 0 le_rfl)]
    split_ifs with hl
    · rw [hl, dist_self]; norm_num
    · rw [dist_leg_sq hl]; norm_num

/-- 座標の和が偶数の 4 頂点。 -/
def evenV : Fin 4 → Fin 2 × Fin 2 × Fin 2 := ![(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]

/-- 座標の和が奇数の 4 頂点。 -/
def oddV : Fin 4 → Fin 2 × Fin 2 × Fin 2 := ![(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1)]

/-- `fold` の偶数の 4 頂点と奇数の 4 頂点は、二組の点の仮定をすべて満たす。 -/
theorem forced_witness :
    (∀ i j, i ≠ j → dist (fold (evenV i)) (fold (evenV j)) ^ 2 = 2) ∧
      (∀ i j, i ≠ j → dist (fold (oddV i)) (fold (oddV j)) ^ 2 = 2) ∧
      (∀ i j, dist (fold (evenV i)) (fold (oddV j)) ^ 2 = 1) := by
  have he : ∀ i, (evenV i).1 + (evenV i).2.1 + (evenV i).2.2 = 0 := by decide
  have ho : ∀ i, ¬ (oddV i).1 + (oddV i).2.1 + (oddV i).2.2 = 0 := by decide
  have le : ∀ i j, i ≠ j → leg (evenV i) ≠ leg (evenV j) := by decide
  have lo : ∀ i j, i ≠ j → leg (oddV i) ≠ leg (oddV j) := by decide
  refine ⟨fun i j h => ?_, fun i j h => ?_, fun i j => ?_⟩
  · rw [fold_dist_sq, if_pos (iff_of_true (he i) (he j)), if_neg (le i j h)]
  · rw [fold_dist_sq, if_pos (iff_of_false (ho i) (ho j)), if_neg (lo i j h)]
  · rw [fold_dist_sq, if_neg (fun h => ho j (h.1 (he i)))]

end DIMENTION.FoldedForced
