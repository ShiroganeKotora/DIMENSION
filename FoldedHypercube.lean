import Mathlib

/-!
# 2 次元の面は Euclid なのに畳める `k` 次元の立方体

足を立方体の頂点で番号づけた星型の木を 2 つ取り、ℓ2 の積 `X k` を作る。`X k` は `HasMid` を満たす。
偶数の頂点は（足の半径 `1/√2` の点, 中心）、奇数の頂点は（中心, 足の半径 `1/√2` の点）に置く。
すると距離の二乗は、同じ頂点で 0、ハミング距離が奇数なら 1、0 でない偶数なら 2 になる。
したがって `k ≥ 3` のどの次元でも、立方体 1 個は 2 次元の面の距離だけでは決まらない。
-/

namespace DIMENTION.FoldedHypercube

/-- `FoldedCube.lean` の `IsMid` の写し。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- `FoldedCube.lean` の `HasMid` の写し。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-! ## 星型の木（`FoldedCells.lean` の写し。足の添字を `Fin n` から有限型 `ι` に広げた） -/

section Star

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- 足を `ι` で番号づけた星型の木（`FoldedCells.lean` の `Star` の写しの一般化）。
ℓ1 距離の `ℝ^ι` の中の、非負の座標軸の和集合。 -/
abbrev Star (ι : Type) [Fintype ι] : Type :=
  {v : PiLp 1 (fun _ : ι => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

/-- 足 `i` の半径 `a` の点（写し）。 -/
def pt (i : ι) (a : ℝ) (ha : 0 ≤ a) : Star ι :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- どの点も、ある足のある半径の点（写し）。 -/
theorem exists_pt (x : Star ι) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 同じ足なら半径の差、違う足なら半径の和（写し）。 -/
theorem dist_pt (i j : ι) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a ha) (pt j b hb) = if i = j then |a - b| else a + b := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  have key : ∀ k : ι, dist ((pt i a ha).1 k) ((pt j b hb).1 k) =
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

/-- 写し。 -/
theorem IsMid.symm {X : Type*} [MetricSpace X] {m x y : X} (h : IsMid m x y) : IsMid m y x := by
  intro z
  have := h z
  rw [dist_comm y x]
  linarith

/-- 違う足の 2 点で、`x` の側が長い場合の中点（写し）。 -/
theorem isMid_of_ne {i j : ι} (hij : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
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

/-- 星型の木は `HasMid` を満たす（`starN_hasMid` の写し）。 -/
theorem star_hasMid : HasMid (Star ι) := by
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

end Star

/-! ## ℓ2 の積（`FoldedCube.lean` の写し） -/

/-- ℓ2 の積では、距離の二乗は成分の距離の二乗の和（写し）。 -/
theorem prod_dist_sq {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = (dist x.fst y.fst ^ (2 : ENNReal).toReal +
      dist x.snd y.snd ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    WithLp.prod_dist_eq_add (by norm_num) x y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (by positivity)]

/-- `HasMid` は ℓ2 の積で保たれる（写し）。 -/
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

/-- 半径 `1/√2`（写し）。 -/
noncomputable def ρ : ℝ := 1 / √2

theorem ρ_nonneg : 0 ≤ ρ := by unfold ρ; positivity

theorem ρ_sq : ρ ^ 2 = 1 / 2 := by
  unfold ρ; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ## `k` 次元の立方体の頂点 -/

/-- `k` 次元の立方体の頂点。 -/
abbrev V (k : ℕ) : Type := Fin k → Fin 2

/-- ハミング距離：異なる座標の個数。 -/
def ham {k : ℕ} (p q : V k) : ℕ := (Finset.univ.filter fun i => p i ≠ q i).card

/-- 座標の和（1 の個数）。 -/
def wt {k : ℕ} (p : V k) : ℕ := ∑ i, (p i).val

theorem ham_eq_zero {k : ℕ} {p q : V k} : ham p q = 0 ↔ p = q := by
  simp [ham, Finset.filter_eq_empty_iff, funext_iff]

/-- ハミング距離と、座標の和の和は、偶奇が同じ。 -/
theorem ham_add {k : ℕ} (p q : V k) :
    ham p q + 2 * ∑ i, (p i).val * (q i).val = wt p + wt q := by
  have h : ∀ a b : Fin 2, (if a ≠ b then 1 else 0) + 2 * (a.val * b.val) = a.val + b.val := by
    decide
  rw [ham, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, wt, wt,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h (p i) (q i)

/-- ハミング距離が奇数であることと、頂点の偶奇が違うことは同値。 -/
theorem odd_ham_iff {k : ℕ} (p q : V k) : Odd (ham p q) ↔ ¬ (Even (wt p) ↔ Even (wt q)) := by
  have h := ham_add p q
  rw [← Nat.even_add, ← h, Nat.not_even_iff_odd, Nat.odd_add]
  simp

theorem ham_zero_one (k : ℕ) : ham (fun _ => 0 : V k) (fun _ => 1) = k := by
  simp [ham]

/-! ## 折りたたんだ立方体 -/

/-- 足を頂点で番号づけた星型の木 2 つの ℓ2 の積。 -/
abbrev X (k : ℕ) : Type := WithLp 2 (Star (V k) × Star (V k))

/-- 星の中心。 -/
def ctr (k : ℕ) : Star (V k) := pt (fun _ => 0) 0 le_rfl

/-- 足 `p` の半径 `1/√2` の点。 -/
noncomputable def tip {k : ℕ} (p : V k) : Star (V k) := pt p ρ ρ_nonneg

/-- 偶数の頂点は（足の半径 `1/√2` の点, 中心）、奇数の頂点は（中心, 足の半径 `1/√2` の点）。 -/
noncomputable def foldK (k : ℕ) (p : V k) : X k :=
  if Even (wt p) then WithLp.toLp 2 (tip p, ctr k) else WithLp.toLp 2 (ctr k, tip p)

theorem foldK_hasMid (k : ℕ) : HasMid (X k) := hasMid_prod star_hasMid star_hasMid

theorem X_dist_sq {k : ℕ} (a b c d : Star (V k)) :
    dist (WithLp.toLp 2 (a, b) : X k) (WithLp.toLp 2 (c, d)) ^ 2 = dist a c ^ 2 + dist b d ^ 2 :=
  prod_dist_sq _ _

theorem dist_ctr_tip {k : ℕ} (p : V k) : dist (ctr k) (tip p) ^ 2 = 1 / 2 := by
  rw [ctr, tip, dist_pt]; split_ifs <;> simp [ρ_sq]

theorem dist_tip_ctr {k : ℕ} (p : V k) : dist (tip p) (ctr k) ^ 2 = 1 / 2 := by
  rw [dist_comm, dist_ctr_tip]

theorem dist_tip_tip {k : ℕ} (p q : V k) :
    dist (tip p) (tip q) ^ 2 = if p = q then 0 else 2 := by
  rw [tip, tip, dist_pt]
  split_ifs
  · simp
  · linarith [ρ_sq, show (ρ + ρ) ^ 2 = 4 * ρ ^ 2 by ring]

/-- 距離の二乗は、同じ頂点なら 0、ハミング距離が奇数なら 1、それ以外は 2。 -/
theorem foldK_dist (k : ℕ) (p q : V k) :
    dist (foldK k p) (foldK k q) ^ 2 = if p = q then 0 else if Odd (ham p q) then 1 else 2 := by
  by_cases hpq : p = q
  · subst hpq; simp
  rw [if_neg hpq]
  have ho := odd_ham_iff p q
  unfold foldK
  by_cases hp : Even (wt p) <;> by_cases hq : Even (wt q)
  · rw [if_pos hp, if_pos hq, if_neg (by tauto), X_dist_sq, dist_tip_tip, if_neg hpq, dist_self]
    norm_num
  · rw [if_pos hp, if_neg hq, if_pos (by tauto), X_dist_sq, dist_tip_ctr, dist_ctr_tip]
    norm_num
  · rw [if_neg hp, if_pos hq, if_pos (by tauto), X_dist_sq, dist_tip_ctr, dist_ctr_tip]
    norm_num
  · rw [if_neg hp, if_neg hq, if_neg (by tauto), X_dist_sq, dist_tip_tip, if_neg hpq, dist_self]
    norm_num

/-- 2 次元の面の中の距離はすべて Euclid。 -/
theorem foldK_face (k : ℕ) (p q : V k) (h : ham p q ≤ 2) :
    dist (foldK k p) (foldK k q) ^ 2 = ham p q := by
  rw [foldK_dist]
  by_cases hpq : p = q
  · rw [if_pos hpq, ham_eq_zero.2 hpq]; simp
  · have h0 : ham p q ≠ 0 := fun e => hpq (ham_eq_zero.1 e)
    rw [if_neg hpq]
    obtain h1 | h2 : ham p q = 1 ∨ ham p q = 2 := by omega
    · rw [h1]; simp
    · rw [h2, if_neg (by decide)]; norm_num

/-- いちばん長い対角線の二乗は、Euclid なら `k`、畳むと 1（`k` 奇数）か 2（`k` 偶数）。 -/
theorem foldK_long_diag (k : ℕ) (hk : 1 ≤ k) :
    dist (foldK k (fun _ => 0)) (foldK k (fun _ => 1)) ^ 2 = if Odd k then 1 else 2 := by
  have hne : (fun _ => 0 : V k) ≠ fun _ => 1 := fun e => by
    have := ham_eq_zero.2 e
    rw [ham_zero_one] at this
    omega
  rw [foldK_dist, if_neg hne, ham_zero_one]

/-- どの次元 `k ≥ 3` でも、立方体 1 個は 2 次元の面が全部 Euclid というだけでは決まらない。 -/
theorem single_hypercube_not_rigid (k : ℕ) (hk : 3 ≤ k) :
    ∃ (X : Type) (_ : MetricSpace X), HasMid X ∧ ∃ f : V k → X,
      (∀ p q, ham p q ≤ 2 → dist (f p) (f q) ^ 2 = ham p q) ∧
      ∃ p q, dist (f p) (f q) ^ 2 ≠ ham p q := by
  refine ⟨X k, inferInstance, foldK_hasMid k, foldK k, foldK_face k, fun _ => 0, fun _ => 1, ?_⟩
  rw [foldK_long_diag k (by omega), ham_zero_one]
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  split_ifs <;> intro h <;> linarith

end DIMENTION.FoldedHypercube
