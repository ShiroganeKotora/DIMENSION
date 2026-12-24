import Mathlib

/-!
# 辺の長さは Euclid なのに畳める正方形・正八面体・正四面体

足が `n` 本の星型の木 `Star n` は `HasMid` を満たす。その中心から 1/2 の点は、どの 2 点も距離 1。
これを証人にして、セル 1 個の辺の長さだけでは、正方形の対角線も、正八面体の向かい合う頂点の距離も、
正四面体の向かい合う辺の中点の距離も、Euclid の値に決まらないことを示す。
上からの評価（`octa_diag_sum_le`、`tetra_mid_le`）は成り立つ。
-/

namespace DIMENTION.FoldedCells

/-- `FoldedCube.lean` の `IsMid` の写し。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- `FoldedCube.lean` の `HasMid` の写し。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 四点不等式。 -/
def Quad (X : Type*) [MetricSpace X] : Prop :=
  ∀ A B C D : X, dist A C ^ 2 + dist B D ^ 2 ≤
    dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2

/-! ## 足 `n` 本の星型の木（`FoldedCube.lean` の写しを `Fin n` に広げたもの） -/

/-- 足が `n` 本の星型の木。ℓ1 距離の `ℝⁿ` の中の、非負の座標軸 `n` 本の和集合。
`n = 0` では空集合になる。 -/
abbrev Star (n : ℕ) : Type :=
  {v : PiLp 1 (fun _ : Fin n => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

variable {n : ℕ}

/-- 足 `i` の半径 `a` の点。 -/
def pt (i : Fin n) (a : ℝ) (ha : 0 ≤ a) : Star n :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- どの点も、ある足のある半径の点。 -/
theorem exists_pt (x : Star n) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 同じ足なら半径の差、違う足なら半径の和。 -/
theorem dist_pt (i j : Fin n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a ha) (pt j b hb) = if i = j then |a - b| else a + b := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  have key : ∀ k : Fin n, dist ((pt i a ha).1 k) ((pt j b hb).1 k) =
      if i = j then (if k = i then |a - b| else 0)
      else (if k = i then a else 0) + (if k = j then b else 0) := by
    intro k
    change dist (if k = i then a else 0) (if k = j then b else 0) = _
    rw [Real.dist_eq]
    by_cases hij : i = j
    · subst hij
      by_cases hk : k = i <;> simp [hk]
    · by_cases hk : k = i
      · subst hk; simp [hij, abs_of_nonneg ha]
      · by_cases hk' : k = j
        · subst hk'; simp [hij, hk, abs_of_nonneg hb]
        · simp [hij, hk, hk']
  rw [Finset.sum_congr rfl fun k _ => key k]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Finset.sum_add_distrib]

theorem IsMid.symm {X : Type*} [MetricSpace X] {m x y : X} (h : IsMid m x y) : IsMid m y x := by
  intro z
  have := h z
  rw [dist_comm y x]
  linarith

/-- 違う足の 2 点で、`x` の側が長い場合の中点。 -/
theorem isMid_of_ne {i j : Fin n} (hij : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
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

/-- 足 `n` 本の星型の木は `HasMid` を満たす（`n = 0` では空なので自明）。 -/
theorem starN_hasMid (n : ℕ) : HasMid (Star n) := by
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

/-! ## 中心から 1/2 の点 -/

/-- 足 `k` の、中心から 1/2 の点。 -/
noncomputable def half (k : Fin n) : Star n := pt k (1 / 2) (by norm_num)

/-- 違う足の、中心から 1/2 の 2 点の距離は 1。 -/
theorem dist_half {k l : Fin n} (h : k ≠ l) : dist (half k) (half l) = 1 := by
  rw [half, half, dist_pt, if_neg h]; norm_num

/-- 中心（足 `o` の半径 0 の点）は、違う足の中心から 1/2 の 2 点の中点。 -/
theorem isMid_center (o : Fin n) {i j : Fin n} (hij : i ≠ j) :
    IsMid (pt o 0 le_rfl) (half i) (half j) := by
  intro z
  rw [dist_half hij]
  obtain ⟨k, r, hr, rfl⟩ := exists_pt z
  have h0 : dist (pt k r hr) (pt o 0 le_rfl) = r := by
    rw [dist_pt]; split_ifs <;> simp [abs_of_nonneg hr]
  rw [h0, half, half, dist_pt, dist_pt]
  by_cases hki : k = i
  · subst hki
    simp only [if_true, if_neg hij, sq_abs]
    nlinarith
  · by_cases hkj : k = j
    · subst hkj
      simp only [if_true, if_neg hki, sq_abs]
      nlinarith
    · simp only [if_neg hki, if_neg hkj]
      nlinarith

/-! ## 正方形 1 個 -/

/-- 正方形 1 個：辺の長さだけでは対角線は決まらない。証人は足 4 本の星の、中心から 1/2 の 4 点。 -/
theorem single_square_not_rigid :
    ¬ ∀ (X : Type) [MetricSpace X], HasMid X → ∀ f : Fin 2 × Fin 2 → X,
      (∀ p q, (p.1 = q.1 ∨ p.2 = q.2) → dist (f p) (f q) ^ 2 = (if p = q then 0 else 1)) →
      dist (f (0, 0)) (f (1, 1)) ^ 2 = 2 := by
  intro H
  let leg : Fin 2 × Fin 2 → Fin 4 := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
  have hleg : ∀ p q, p ≠ q → leg p ≠ leg q := by decide
  have h := H (Star 4) (starN_hasMid 4) (fun p => half (leg p)) (by
    intro p q _
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq, dist_half (hleg p q hpq)]; norm_num)
  rw [dist_half (hleg _ _ (by decide))] at h
  norm_num at h

/-! ## 正八面体 1 個 -/

/-- 正八面体 1 個：面がすべて辺 1 の正三角形でも、向かい合う頂点の距離は `√2` に決まらない。
証人は足 6 本の星の、中心から 1/2 の 6 点。 -/
theorem single_octa_not_rigid :
    ¬ ∀ (X : Type) [MetricSpace X], HasMid X → ∀ f : Fin 3 × Fin 2 → X,
      (∀ p q, p.1 ≠ q.1 → dist (f p) (f q) ^ 2 = 1) →
      ∀ i, dist (f (i, 0)) (f (i, 1)) ^ 2 = 2 := by
  intro H
  let leg : Fin 3 × Fin 2 → Fin 6 := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
  have hleg : ∀ p q, p ≠ q → leg p ≠ leg q := by decide
  have h := H (Star 6) (starN_hasMid 6) (fun p => half (leg p)) (by
    intro p q hpq
    rw [dist_half (hleg p q fun e => hpq (congrArg Prod.fst e))]; norm_num) 0
  rw [dist_half (hleg _ _ (by decide))] at h
  norm_num at h

/-- 四点不等式のもとでは、正八面体の 2 本の対角線の二乗の和は 4 以下（Euclid では 2 + 2 で等号）。 -/
theorem octa_diag_sum_le {X : Type*} [MetricSpace X] (hQ : Quad X) (f : Fin 3 × Fin 2 → X)
    (hf : ∀ p q, p.1 ≠ q.1 → dist (f p) (f q) ^ 2 = 1) {i j : Fin 3} (hij : i ≠ j) :
    dist (f (i, 0)) (f (i, 1)) ^ 2 + dist (f (j, 0)) (f (j, 1)) ^ 2 ≤ 4 := by
  have h := hQ (f (i, 0)) (f (j, 0)) (f (i, 1)) (f (j, 1))
  rw [hf (i, 0) (j, 0) hij, hf (j, 0) (i, 1) hij.symm, hf (i, 1) (j, 1) hij,
    hf (j, 1) (i, 0) hij.symm] at h
  linarith

/-! ## 正四面体 1 個 -/

/-- 辺 1 の正四面体では、向かい合う辺の中点どうしの距離は Euclid の値 `1/√2` 以下。 -/
theorem tetra_mid_le {X : Type*} [MetricSpace X] {a b c d m m' : X}
    (hab : dist a b ^ 2 = 1) (hac : dist a c ^ 2 = 1) (had : dist a d ^ 2 = 1)
    (hbc : dist b c ^ 2 = 1) (hbd : dist b d ^ 2 = 1) (hcd : dist c d ^ 2 = 1)
    (hm : IsMid m a b) (hm' : IsMid m' c d) : dist m m' ^ 2 ≤ 1 / 2 := by
  have h1 := hm m'
  have h2 := hm' a
  have h3 := hm' b
  rw [dist_comm m' m, dist_comm m' a, dist_comm m' b] at h1
  linarith

/-- 足 4 本の星の、中心から 1/2 の 4 点は、どの 2 点も距離 1 なのに、
向かい合う辺の中点はどちらも中心（中点どうしの距離は 0。Euclid なら `1/√2`）。 -/
theorem tetra_mid_folded :
    let p : Fin 4 → Star 4 := fun k => pt k (1 / 2) (by norm_num)
    let c : Star 4 := pt 0 0 le_rfl
    (IsMid c (p 0) (p 1) ∧ IsMid c (p 2) (p 3)) ∧ ∀ k l, k ≠ l → dist (p k) (p l) = 1 :=
  ⟨⟨isMid_center 0 (by decide), isMid_center 0 (by decide)⟩, fun _ _ h => dist_half h⟩

/-- 上の 4 点で、向かい合う辺の `IsMid` の点は中心しかなく、中点どうしの距離は必ず 0。 -/
theorem tetra_mid_folded_unique {m m' : Star 4} (hm : IsMid m (half 0) (half 1))
    (hm' : IsMid m' (half 2) (half 3)) :
    m = pt 0 0 le_rfl ∧ m' = pt 0 0 le_rfl ∧ dist m m' = 0 := by
  have hc : ∀ k : Fin 4, dist (pt 0 0 le_rfl) (half k) ^ 2 = 1 / 4 := by
    intro k; rw [half, dist_pt]; split_ifs <;> norm_num [abs_of_nonneg]
  have key : ∀ {i j : Fin 4} {x : Star 4}, i ≠ j → IsMid x (half i) (half j) →
      x = pt 0 0 le_rfl := by
    intro i j x hij hx
    have h := hx (pt 0 0 le_rfl)
    rw [hc, hc, dist_half hij] at h
    have h0 : dist (pt 0 0 le_rfl) x ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm
  have e := key (by decide) hm
  have e' := key (by decide) hm'
  exact ⟨e, e', by rw [e, e', dist_self]⟩

end DIMENTION.FoldedCells
