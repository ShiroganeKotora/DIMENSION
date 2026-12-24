import Mathlib

/-!
# 面は Euclid なのに空間対角線が短い立方体

足が 4 本の星型の木 `S` を 2 つ取り、`X = S × S` に ℓ2 の積距離を入れる。
`X` は `HasMid` を満たすが、その中に「辺 1・面の対角線 √2・空間対角線 1」の立方体 `fold` が置ける。
したがって `HasMid` の空間でも、立方体 1 個の面の距離だけでは空間対角線は決まらない。
-/

namespace DIMENTION.FoldedCube

/-- `LatticeRigid.lean` の `IsMid` の写し。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- `LatticeRigid.lean` の `HasMid` の写し。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-! ## 星型の木 -/

/-- 足が 4 本の星型の木。ℓ1 距離の `ℝ⁴` の中の、非負の座標軸 4 本の和集合。 -/
abbrev S : Type :=
  {v : PiLp 1 (fun _ : Fin 4 => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

/-- 足 `i` の半径 `a` の点。 -/
def pt (i : Fin 4) (a : ℝ) (ha : 0 ≤ a) : S :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- どの点も、ある足のある半径の点。 -/
theorem exists_pt (x : S) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 同じ足なら半径の差、違う足なら半径の和。 -/
theorem dist_pt (i j : Fin 4) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a ha) (pt j b hb) = if i = j then |a - b| else a + b := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  fin_cases i <;> fin_cases j <;>
    simp [pt, Fin.sum_univ_four, Real.dist_eq, abs_of_nonneg ha, abs_of_nonneg hb, add_comm]

theorem IsMid.symm {X : Type*} [MetricSpace X] {m x y : X} (h : IsMid m x y) : IsMid m y x := by
  intro z
  have := h z
  rw [dist_comm y x]
  linarith

/-- 違う足の 2 点で、`x` の側が長い場合の中点。 -/
theorem isMid_of_ne {i j : Fin 4} (hij : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b ≤ a) :
    IsMid (pt i ((a - b) / 2) (by linarith)) (pt i a ha) (pt j b hb) := by
  intro z
  obtain ⟨k, c, hc, rfl⟩ := exists_pt z
  simp only [dist_pt, if_neg hij]
  by_cases hki : k = i
  · subst hki
    simp only [if_true, if_neg hij, sq_abs]
    nlinarith
  · by_cases hkj : k = j
    · subst hkj
      simp only [if_true, if_neg hki, sq_abs]
      nlinarith
    · simp only [if_neg hki, if_neg hkj]
      nlinarith [mul_nonneg hb hc]

theorem star_hasMid : HasMid S := by
  intro x y
  obtain ⟨i, a, ha, rfl⟩ := exists_pt x
  obtain ⟨j, b, hb, rfl⟩ := exists_pt y
  by_cases hij : i = j
  · subst hij
    refine ⟨pt i ((a + b) / 2) (by linarith), fun z => ?_⟩
    obtain ⟨k, c, hc, rfl⟩ := exists_pt z
    simp only [dist_pt, if_true]
    by_cases hki : k = i
    · simp only [if_pos hki, sq_abs]
      nlinarith
    · simp only [if_neg hki, sq_abs]
      nlinarith
  · rcases le_total b a with h | h
    · exact ⟨_, isMid_of_ne hij ha hb h⟩
    · exact ⟨_, (isMid_of_ne (Ne.symm hij) hb ha h).symm⟩

/-! ## ℓ2 の積 -/

/-- 星型の木 2 つの ℓ2 の積。 -/
abbrev X : Type := WithLp 2 (S × S)

/-- ℓ2 の積では、距離の二乗は成分の距離の二乗の和。 -/
theorem prod_dist_sq {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = (dist x.fst y.fst ^ (2 : ENNReal).toReal +
      dist x.snd y.snd ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    WithLp.prod_dist_eq_add (by norm_num) x y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (by positivity)]

/-- 一般に、`HasMid` は ℓ2 の積で保たれる。 -/
theorem hasMid_prod {A B : Type*} [MetricSpace A] [MetricSpace B] (hA : HasMid A)
    (hB : HasMid B) : HasMid (WithLp 2 (A × B)) := by
  intro x y
  obtain ⟨m, hm⟩ := hA x.fst y.fst
  obtain ⟨n, hn⟩ := hB x.snd y.snd
  refine ⟨WithLp.toLp 2 (m, n), fun z => ?_⟩
  have h1 := hm z.fst
  have h2 := hn z.snd
  have h3 : dist z (WithLp.toLp 2 (m, n)) ^ 2 = dist z.fst m ^ 2 + dist z.snd n ^ 2 :=
    prod_dist_sq _ _
  rw [h3, prod_dist_sq x y, prod_dist_sq z x, prod_dist_sq z y]
  linarith

theorem prod_hasMid : HasMid X := hasMid_prod star_hasMid star_hasMid

/-- `prod_dist_sq` を `X` の組の形に書いたもの。 -/
theorem X_dist_sq (a b c d : S) :
    dist (WithLp.toLp 2 (a, b) : X) (WithLp.toLp 2 (c, d)) ^ 2 = dist a c ^ 2 + dist b d ^ 2 :=
  prod_dist_sq _ _

/-! ## 折りたたんだ立方体 -/

/-- 半径 `1/√2`。 -/
noncomputable def ρ : ℝ := 1 / √2

theorem ρ_nonneg : 0 ≤ ρ := by unfold ρ; positivity

theorem ρ_sq : ρ ^ 2 = 1 / 2 := by
  unfold ρ; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- 頂点に割り当てる足の番号。偶数の 4 点の上でも奇数の 4 点の上でも単射。 -/
def leg (p : Fin 2 × Fin 2 × Fin 2) : Fin 4 := ⟨2 * p.1.val + p.2.1.val, by omega⟩

/-- 座標の和が偶数の頂点は（足の半径 `ρ` の点, 中心）、奇数の頂点は（中心, 足の半径 `ρ` の点）。 -/
noncomputable def fold (p : Fin 2 × Fin 2 × Fin 2) : X :=
  if p.1 + p.2.1 + p.2.2 = 0 then WithLp.toLp 2 (pt (leg p) ρ ρ_nonneg, pt 0 0 le_rfl)
  else WithLp.toLp 2 (pt 0 0 le_rfl, pt (leg p) ρ ρ_nonneg)

/-- 異なる座標の個数。 -/
def diffCount (p q : Fin 2 × Fin 2 × Fin 2) : ℕ :=
  (if p.1 = q.1 then 0 else 1) + (if p.2.1 = q.2.1 then 0 else 1) +
    (if p.2.2 = q.2.2 then 0 else 1)

/-- 中心と、足の半径 `ρ` の点の距離の二乗。 -/
theorem dist_center_sq (k : Fin 4) :
    dist (pt 0 0 le_rfl) (pt k ρ ρ_nonneg) ^ 2 = 1 / 2 := by
  rw [dist_pt]; split_ifs <;> simp [ρ_sq]

theorem dist_leg_sq {k l : Fin 4} (h : k ≠ l) :
    dist (pt k ρ ρ_nonneg) (pt l ρ ρ_nonneg) ^ 2 = 2 := by
  rw [dist_pt, if_neg h]; linarith [ρ_sq, show (ρ + ρ) ^ 2 = 4 * ρ ^ 2 by ring]

/-- 偶奇が違えば距離の二乗は 1、同じ偶奇の異なる 2 点なら 2。 -/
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

/-- 辺 1・面の対角線 √2・空間対角線 1。 -/
theorem fold_dist (p q : Fin 2 × Fin 2 × Fin 2) :
    (diffCount p q = 0 → dist (fold p) (fold q) = 0) ∧
    (diffCount p q = 1 → dist (fold p) (fold q) ^ 2 = 1) ∧
    (diffCount p q = 2 → dist (fold p) (fold q) ^ 2 = 2) ∧
    (diffCount p q = 3 → dist (fold p) (fold q) ^ 2 = 1) := by
  have key : (diffCount p q = 0 → p = q) ∧
      (diffCount p q = 1 → ¬ (p.1 + p.2.1 + p.2.2 = 0 ↔ q.1 + q.2.1 + q.2.2 = 0)) ∧
      (diffCount p q = 2 → (p.1 + p.2.1 + p.2.2 = 0 ↔ q.1 + q.2.1 + q.2.2 = 0) ∧
        leg p ≠ leg q) ∧
      (diffCount p q = 3 → ¬ (p.1 + p.2.1 + p.2.2 = 0 ↔ q.1 + q.2.1 + q.2.2 = 0)) := by
    revert p q; decide
  obtain ⟨h0, h1, h2, h3⟩ := key
  refine ⟨fun h => by rw [h0 h, dist_self], fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [fold_dist_sq, if_neg (h1 h)]
  · rw [fold_dist_sq, if_pos (h2 h).1, if_neg (h2 h).2]
  · rw [fold_dist_sq, if_neg (h3 h)]

/-- 立方体の頂点の間の Euclid 距離の二乗（座標の差の二乗和）。 -/
def e2c (p q : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  ((p.1.val : ℝ) - q.1.val) ^ 2 + ((p.2.1.val : ℝ) - q.2.1.val) ^ 2 +
    ((p.2.2.val : ℝ) - q.2.2.val) ^ 2

/-- 座標の差の二乗和は、異なる座標の個数に等しい。 -/
theorem e2c_eq_diffCount (p q : Fin 2 × Fin 2 × Fin 2) : e2c p q = diffCount p q := by
  have h : ∀ a b : Fin 2, ((a.val : ℝ) - b.val) ^ 2 = ((if a = b then 0 else 1 : ℕ) : ℝ) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp
  simp only [e2c, diffCount, h, Nat.cast_add]

/-- `HasMid` の空間でも、立方体 1 個の面の距離が全部 Euclid というだけでは、
空間対角線は Euclid に決まらない。証人は `fold`。 -/
theorem single_cube_not_rigid :
    ¬ ∀ (X : Type) [MetricSpace X], HasMid X → ∀ f : Fin 2 × Fin 2 × Fin 2 → X,
      (∀ p q, (p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) →
        dist (f p) (f q) ^ 2 = e2c p q) →
      ∀ p q, dist (f p) (f q) ^ 2 = e2c p q := by
  intro H
  have hface : ∀ p q : Fin 2 × Fin 2 × Fin 2,
      (p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) → dist (fold p) (fold q) ^ 2 = e2c p q := by
    intro p q h
    have hn : diffCount p q = 0 ∨ diffCount p q = 1 ∨ diffCount p q = 2 := by
      revert p q; decide
    obtain ⟨d0, d1, d2, -⟩ := fold_dist p q
    rw [e2c_eq_diffCount]
    rcases hn with hn | hn | hn
    · rw [d0 hn, hn]; norm_num
    · rw [d1 hn, hn]; norm_num
    · rw [d2 hn, hn]; norm_num
  have h := H X prod_hasMid fold hface (0, 0, 0) (1, 1, 1)
  have h3 : diffCount (0, 0, 0) (1, 1, 1) = 3 := by decide
  rw [(fold_dist _ _).2.2.2 h3, e2c_eq_diffCount, h3] at h
  norm_num at h

end DIMENTION.FoldedCube
