import Mathlib

/-!
# 2 次元の面が Euclid の立方体・正八面体・正二十面体の、残る距離の範囲

出典：同フォルダの `CELLS_NOTES.md` の §3（どの 4 点に四点不等式を当てるか）と
§4「Lean に渡す主張」のうち、既存の空間だけで書けるもの。

`k` 次元の立方体の頂点を `V k = Fin k → Fin 2`、ハミング距離を `ham` と書く。
`Face2 f` は「ハミング距離 2 以下の 2 頂点の距離の二乗はハミング距離に等しい」。

距離についての仮定は 3 通りあり、定理ごとに書き分ける。
* 個別：等長を仮定しない（`_pair`、`cube_u3_ge_one`、`cube5_u4_sum_ge_four`）。
* 等長：距離の二乗が `u (ham p q)` の形（`Iso f u`）。
* 平均：`avg f m` は、ハミング距離 `m` の順序つきの組すべてにわたる距離の二乗の平均。等長は仮定しない。

ハミング距離 4 の組の下界 1（5 次元）は、等長か平均についての主張であり、個別には成り立たない
（`cube5_u4_pair_zero`）。

写像の単射は要求していない。距離 0 の実現は、2 頂点が同じ点に行くものである。
-/

namespace DIMENTION.CellsRange

/-! ## 写し：距離空間の条件（元：`FoldedHypercube.lean`・`CubeRange.lean`） -/

/-- 写し（元：`FoldedHypercube.lean`）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- 写し（元：`FoldedHypercube.lean`）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 四点不等式。写し（元：`CubeRange.lean`）。 -/
def Quad (X : Type*) [MetricSpace X] : Prop :=
  ∀ A B C D : X, dist A C ^ 2 + dist B D ^ 2 ≤
    dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2

/-- 写し（元：`CubeRange.lean`）。以下の `Quad X` の定理は、これで `HasMid X` にも使える。 -/
theorem quad_of_hasMid {X : Type*} [MetricSpace X] (hmid : HasMid X) : Quad X := by
  intro A B C D
  obtain ⟨m, hm⟩ := hmid A C
  have hB := hm B
  have hD := hm D
  have ht : dist B D ≤ dist B m + dist D m := dist_triangle_right B D m
  have hs : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ht 2
  rw [dist_comm A B, dist_comm C D]
  nlinarith [sq_nonneg (dist B m - dist D m)]

/-- 実内積空間は `HasMid`。写し（元：`CubeRange.lean`）。 -/
theorem inner_hasMid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : HasMid E := by
  intro x y
  refine ⟨(1 / 2 : ℝ) • (x + y), fun z => ?_⟩
  have e1 : z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) := by module
  have e2 : x - y = (z - y) - (z - x) := by abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, mul_pow]
  generalize z - x = u
  generalize z - y = v
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm u v]
  norm_num
  linarith

/-! ## 写し：星型の木と ℓ2 の積（元：`FoldedHypercube.lean`） -/

section Star

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- 足を `ι` で番号づけた星型の木。写し（元：`FoldedHypercube.lean`）。 -/
abbrev Star (ι : Type) [Fintype ι] : Type :=
  {v : PiLp 1 (fun _ : ι => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

/-- 足 `i` の半径 `a` の点。写し（元：`FoldedHypercube.lean`）。 -/
def pt (i : ι) (a : ℝ) (ha : 0 ≤ a) : Star ι :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- 写し（元：`FoldedHypercube.lean`）。 -/
theorem exists_pt (x : Star ι) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 同じ足なら半径の差、違う足なら半径の和。写し（元：`FoldedHypercube.lean`）。 -/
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

/-- 写し（元：`FoldedHypercube.lean`）。 -/
theorem IsMid.symm {X : Type*} [MetricSpace X] {m x y : X} (h : IsMid m x y) : IsMid m y x := by
  intro z
  have := h z
  rw [dist_comm y x]
  linarith

/-- 写し（元：`FoldedHypercube.lean`）。 -/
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

/-- 星型の木は `HasMid`。写し（元：`FoldedHypercube.lean`）。 -/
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

/-- 写し（元：`FoldedHypercube.lean`）。 -/
theorem prod_dist_sq {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = (dist x.fst y.fst ^ (2 : ENNReal).toReal +
      dist x.snd y.snd ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    WithLp.prod_dist_eq_add (by norm_num) x y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (by positivity)]

/-- `HasMid` は ℓ2 の積で保たれる。写し（元：`FoldedHypercube.lean`）。 -/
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

/-- 半径 `1/√2`。写し（元：`FoldedHypercube.lean`）。 -/
noncomputable def ρ : ℝ := 1 / √2

theorem ρ_nonneg : 0 ≤ ρ := by unfold ρ; positivity

theorem ρ_sq : ρ ^ 2 = 1 / 2 := by
  unfold ρ; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ## 立方体の頂点とハミング距離 -/

/-- `k` 次元の立方体の頂点。写し（元：`FoldedHypercube.lean`）。 -/
abbrev V (k : ℕ) : Type := Fin k → Fin 2

/-- 異なる座標の個数。写し（元：`FoldedHypercube.lean`）。 -/
def ham {k : ℕ} (p q : V k) : ℕ := (Finset.univ.filter fun i => p i ≠ q i).card

/-- 1 の個数。写し（元：`FoldedHypercube.lean`）。 -/
def wt {k : ℕ} (p : V k) : ℕ := ∑ i, (p i).val

/-- 写し（元：`FoldedHypercube.lean`）。 -/
theorem ham_eq_zero {k : ℕ} {p q : V k} : ham p q = 0 ↔ p = q := by
  simp [ham, Finset.filter_eq_empty_iff, funext_iff]

/-- 写し（元：`FoldedHypercube.lean`）。 -/
theorem ham_add {k : ℕ} (p q : V k) :
    ham p q + 2 * ∑ i, (p i).val * (q i).val = wt p + wt q := by
  have h : ∀ a b : Fin 2, (if a ≠ b then 1 else 0) + 2 * (a.val * b.val) = a.val + b.val := by
    decide
  rw [ham, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, wt, wt,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h (p i) (q i)

/-- 写し（元：`FoldedHypercube.lean`）。 -/
theorem odd_ham_iff {k : ℕ} (p q : V k) : Odd (ham p q) ↔ ¬ (Even (wt p) ↔ Even (wt q)) := by
  have h := ham_add p q
  rw [← Nat.even_add, ← h, Nat.not_even_iff_odd, Nat.odd_add]
  simp

/-- 写し（元：`FoldedHypercube.lean`）。 -/
theorem ham_zero_one (k : ℕ) : ham (fun _ => 0 : V k) (fun _ => 1) = k := by
  simp [ham]

theorem ham_comm {k : ℕ} (p q : V k) : ham p q = ham q p := by
  simp only [ham, ne_comm]

theorem ham_triangle {k : ℕ} (p q r : V k) : ham p r ≤ ham p q + ham q r :=
  hammingDist_triangle p q r

/-- `p`・`q` のハミング距離が `a + b` なら、`p` から `a`、`q` から `b` の頂点がある。 -/
theorem exists_between {k : ℕ} {p q : V k} {a b : ℕ} (h : ham p q = a + b) :
    ∃ B, ham p B = a ∧ ham B q = b := by
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => p i ≠ q i) (n := a) (by unfold ham at h; omega)
  have hS' : ∀ i ∈ S, p i ≠ q i := fun i hi => (Finset.mem_filter.1 (hS hi)).2
  have h1 : ham p (fun i => if i ∈ S then q i else p i) = a := by
    rw [← hc, ham]; congr 1; ext i
    by_cases hi : i ∈ S <;> simp [hi, hS']
  have h2 : ham (fun i => if i ∈ S then q i else p i) q = b := by
    have e : (Finset.univ.filter fun i => (if i ∈ S then q i else p i) ≠ q i) =
        (Finset.univ.filter fun i => p i ≠ q i) \ S := by
      ext i; by_cases hi : i ∈ S <;> simp [hi]
    rw [ham, e, Finset.card_sdiff_of_subset hS, hc]
    unfold ham at h; omega
  exact ⟨_, h1, h2⟩

/-- `p`・`B`・`q` を 3 頂点とする「平行四辺形」の 4 つ目の頂点 `p + B + q`（座標ごとに mod 2）の
ハミング距離。向かい合う辺どうし、対角線どうしが等しい。 -/
theorem ham_fourth {k : ℕ} (p B q : V k) :
    ham q (p + B + q) = ham p B ∧ ham (p + B + q) p = ham B q ∧
      ham B (p + B + q) = ham p q := by
  have h : ∀ a b c : Fin 2, (c ≠ a + b + c ↔ a ≠ b) ∧ (a + b + c ≠ a ↔ b ≠ c) ∧
      (b ≠ a + b + c ↔ a ≠ c) := by decide
  simp only [ham, Pi.add_apply, (h _ _ _).1, (h _ _ _).2.1, (h _ _ _).2.2, and_self]

/-- 全座標を反転した頂点（対蹠点）。 -/
def anti {k : ℕ} (p : V k) : V k := fun i => p i + 1

theorem ham_anti {k : ℕ} (p q : V k) : ham p (anti q) + ham p q = k := by
  have h : ∀ a b : Fin 2, (a ≠ b + 1 ↔ ¬ a ≠ b) := by decide
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun i => p i ≠ q i)
  simp only [ham, anti, h]
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem ham_anti_anti {k : ℕ} (p q : V k) : ham (anti p) (anti q) = ham p q := by
  simp [ham, anti]

/-! ## 仮定 -/

/-- 2 次元の面が全部 Euclid：ハミング距離 2 以下なら、距離の二乗はハミング距離。 -/
def Face2 {X : Type*} [MetricSpace X] {k : ℕ} (f : V k → X) : Prop :=
  ∀ p q, ham p q ≤ 2 → dist (f p) (f q) ^ 2 = ham p q

theorem Face2.eq {X : Type*} [MetricSpace X] {k : ℕ} {f : V k → X} (hf : Face2 f) {p q : V k}
    {n : ℕ} (h : ham p q = n) (hn : n ≤ 2) : dist (f p) (f q) ^ 2 = n := by
  rw [hf p q (h ▸ hn), h]

/-- 等長：距離の二乗がハミング距離だけの関数 `u` で決まる。 -/
def Iso {X : Type*} [MetricSpace X] {k : ℕ} (f : V k → X) (u : ℕ → ℝ) : Prop :=
  ∀ p q, dist (f p) (f q) ^ 2 = u (ham p q)

/-- ハミング距離 `m` の順序つきの組すべてにわたる、距離の二乗の平均（組が無ければ 0）。 -/
noncomputable def avg {X : Type*} [MetricSpace X] {k : ℕ} (f : V k → X) (m : ℕ) : ℝ :=
  (∑ x : V k × V k with ham x.1 x.2 = m, dist (f x.1) (f x.2) ^ 2) /
    (Finset.univ.filter fun x : V k × V k => ham x.1 x.2 = m).card

/-! ## 個別の不等式（等長を仮定しない） -/

/-- 劣加法性の個別の形：`p`・`q` のハミング距離が `a + b` のとき、四角形 `p B q D` で
辺のハミング距離が `a, b, a, b`、もう 1 本の対角線 `BD` もハミング距離 `a + b` のものがあり、
対角線の二乗和は 4 辺の二乗和以下。面の条件は使わない。 -/
theorem cube_subadd_pair {X : Type*} [MetricSpace X] (hQ : Quad X) {k : ℕ} (f : V k → X)
    {p q : V k} {a b : ℕ} (h : ham p q = a + b) :
    ∃ B D, ham p B = a ∧ ham B q = b ∧ ham q D = a ∧ ham D p = b ∧ ham B D = a + b ∧
      dist (f p) (f q) ^ 2 + dist (f B) (f D) ^ 2 ≤
        dist (f p) (f B) ^ 2 + dist (f B) (f q) ^ 2 + dist (f q) (f D) ^ 2 +
          dist (f D) (f p) ^ 2 := by
  obtain ⟨B, h1, h2⟩ := exists_between h
  obtain ⟨h3, h4, h5⟩ := ham_fourth p B q
  exact ⟨B, p + B + q, h1, h2, h3.trans h1, h4.trans h2, h5.trans h, hQ _ _ _ _⟩

/-- どの次元でも、ハミング距離 3 の組の距離の二乗は 1 以上（`CubeRange.lean` の `diag_ge_one` を
3 次元の面に当てたもの）。 -/
theorem cube_u3_ge_one {X : Type*} [MetricSpace X] (hQ : Quad X) {k : ℕ} {f : V k → X}
    (hf : Face2 f) {p q : V k} (h : ham p q = 3) : 1 ≤ dist (f p) (f q) ^ 2 := by
  obtain ⟨b, h1, h2⟩ := exists_between (a := 2) (b := 1) h
  obtain ⟨c, h3, h4⟩ := exists_between (a := 1) (b := 1) h1
  have h5 : ham q c = 2 := by
    have t1 := ham_triangle p c q
    have t2 := ham_triangle c b q
    rw [ham_comm q c]; omega
  have key := hQ (f p) (f q) (f b) (f c)
  rw [hf.eq h1 le_rfl, hf.eq h5 le_rfl, hf.eq ((ham_comm q b).trans h2) (by norm_num),
    hf.eq ((ham_comm b c).trans h4) (by norm_num),
    hf.eq ((ham_comm c p).trans h3) (by norm_num)] at key
  push_cast at key
  linarith

/-- (a) ハミング距離 3 の組 `p, q` と、同じ 3 次元の面のもう 1 本の対角線 `B, p + B + q` の
二乗和は 6 以下（どの次元でも）。 -/
theorem cube_u3_pair_le_six {X : Type*} [MetricSpace X] (hQ : Quad X) {k : ℕ} {f : V k → X}
    (hf : Face2 f) {p B q : V k} (h1 : ham p B = 1) (h2 : ham B q = 2) :
    dist (f p) (f q) ^ 2 + dist (f B) (f (p + B + q)) ^ 2 ≤ 6 := by
  obtain ⟨h3, h4, -⟩ := ham_fourth p B q
  have key := hQ (f p) (f B) (f q) (f (p + B + q))
  rw [hf.eq h1 (by norm_num), hf.eq h2 le_rfl, hf.eq (h3.trans h1) (by norm_num),
    hf.eq (h4.trans h2) le_rfl] at key
  push_cast at key
  linarith

/-- (b) 4 次元：辺で結ばれる `p, B` から出る対蹠点への 2 本の二乗和は、
`2 +`（ハミング距離 3 の 2 本 `B–p̄`、`p–B̄` の二乗和）以下。 -/
theorem cube4_u4_pair_le {X : Type*} [MetricSpace X] (hQ : Quad X) {f : V 4 → X}
    (hf : Face2 f) {p B : V 4} (h : ham p B = 1) :
    dist (f p) (f (anti p)) ^ 2 + dist (f B) (f (anti B)) ^ 2 ≤
      2 + dist (f B) (f (anti p)) ^ 2 + dist (f p) (f (anti B)) ^ 2 := by
  have key := hQ (f p) (f B) (f (anti p)) (f (anti B))
  rw [hf.eq h (by norm_num), hf.eq ((ham_anti_anti p B).trans h) (by norm_num),
    dist_comm (f (anti B)) (f p)] at key
  push_cast at key
  linarith

/-- (c) 4 次元：上の 2 本のハミング距離 3 の組の二乗和は、`2 +`（対蹠点への 2 本の二乗和）以下。 -/
theorem cube4_u3_pair_le {X : Type*} [MetricSpace X] (hQ : Quad X) {f : V 4 → X}
    (hf : Face2 f) {p B : V 4} (h : ham p B = 1) :
    dist (f p) (f (anti B)) ^ 2 + dist (f B) (f (anti p)) ^ 2 ≤
      2 + dist (f p) (f (anti p)) ^ 2 + dist (f B) (f (anti B)) ^ 2 := by
  have key := hQ (f p) (f B) (f (anti B)) (f (anti p))
  rw [hf.eq h (by norm_num), hf.eq ((ham_comm _ _).trans ((ham_anti_anti p B).trans h))
    (by norm_num), dist_comm (f (anti p)) (f p)] at key
  push_cast at key
  linarith

/-- (b)・(c) の 2 本 `p–B̄`、`B–p̄` は確かにハミング距離 3、`p–p̄`、`B–B̄` はハミング距離 4。 -/
theorem cube4_pair_ham {p B : V 4} (h : ham p B = 1) :
    ham p (anti B) = 3 ∧ ham B (anti p) = 3 ∧ ham p (anti p) = 4 ∧ ham B (anti B) = 4 := by
  have h1 := ham_anti p B
  have h2 := ham_anti B p
  have h3 := ham_anti p p
  have h4 := ham_anti B B
  rw [ham_comm B p] at h2
  rw [ham_eq_zero.2 rfl] at h3 h4
  omega

/-- 5 次元：`00000, 01111, 10001, 11110` の四角形の 4 辺（どれもハミング距離 4）の二乗和は 4 以上。
等長を仮定しない形。 -/
theorem cube5_u4_sum_ge_four {X : Type*} [MetricSpace X] (hQ : Quad X) {f : V 5 → X}
    (hf : Face2 f) :
    4 ≤ dist (f ![0, 0, 0, 0, 0]) (f ![0, 1, 1, 1, 1]) ^ 2 +
      dist (f ![0, 1, 1, 1, 1]) (f ![1, 0, 0, 0, 1]) ^ 2 +
      dist (f ![1, 0, 0, 0, 1]) (f ![1, 1, 1, 1, 0]) ^ 2 +
      dist (f ![1, 1, 1, 1, 0]) (f ![0, 0, 0, 0, 0]) ^ 2 := by
  have key := hQ (f ![0, 0, 0, 0, 0]) (f ![0, 1, 1, 1, 1]) (f ![1, 0, 0, 0, 1])
    (f ![1, 1, 1, 1, 0])
  rw [hf.eq (n := 2) (by decide) le_rfl, hf.eq (n := 2) (by decide) le_rfl] at key
  push_cast at key
  linarith

/-! ## 表 `u` についての不等式（等長と平均の共通部分） -/

/-- ハミング距離の関数 `u` が、`k` 次元の立方体のどの 4 頂点でも四点不等式を満たす。 -/
def QuadU (k : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ A B C D : V k, u (ham A C) + u (ham B D) ≤
    u (ham A B) + u (ham B C) + u (ham C D) + u (ham D A)

theorem QuadU.subadd {k : ℕ} {u : ℕ → ℝ} (h : QuadU k u) {a b : ℕ} (hk : a + b ≤ k) :
    u (a + b) ≤ u a + u b := by
  obtain ⟨q, hq, -⟩ := exists_between (a := a + b) (b := k - (a + b))
    ((ham_zero_one k).trans (by omega))
  obtain ⟨B, h1, h2⟩ := exists_between hq
  obtain ⟨h3, h4, h5⟩ := ham_fourth (fun _ => 0) B q
  have key := h (fun _ => 0) B q ((fun _ => 0) + B + q)
  rw [h3, h4, h5, hq, h1, h2] at key
  linarith

theorem QuadU.le_ham {k : ℕ} {u : ℕ → ℝ} (h : QuadU k u) (hu : ∀ m ≤ 2, m ≤ k → u m = m) :
    ∀ m ≤ k, u m ≤ m := by
  intro m
  induction m with
  | zero => intro hm; exact (hu 0 (by norm_num) hm).le
  | succ m ih =>
    intro hm
    have h1 := h.subadd hm
    have h2 := hu 1 (by norm_num) (by omega)
    have h3 := ih (by omega)
    push_cast at h2 ⊢
    linarith

theorem QuadU.u3_ge_one {k : ℕ} {u : ℕ → ℝ} (h : QuadU k u) (hu : ∀ m ≤ 2, m ≤ k → u m = m)
    (hk : 3 ≤ k) : 1 ≤ u 3 := by
  obtain ⟨q, hq, -⟩ := exists_between (a := 3) (b := k - 3) ((ham_zero_one k).trans (by omega))
  obtain ⟨b, h1, h2⟩ := exists_between (a := 2) (b := 1) hq
  obtain ⟨c, h3, h4⟩ := exists_between (a := 1) (b := 1) h1
  have h5 : ham q c = 2 := by
    have t1 := ham_triangle (fun _ => 0) c q
    have t2 := ham_triangle c b q
    rw [ham_comm q c]; omega
  have key := h (fun _ => 0) q b c
  rw [h1, h5, hq, ham_comm q b, h2, ham_comm b c, h4, ham_comm c, h3,
    hu 1 (by norm_num) (by omega), hu 2 le_rfl (by omega)] at key
  push_cast at key
  linarith

theorem QuadU.outer4 {u : ℕ → ℝ} (h : QuadU 4 u) (hu : ∀ m ≤ 2, m ≤ 4 → u m = m) :
    1 ≤ u 3 ∧ u 3 ≤ 3 ∧ |u 4 - u 3| ≤ 1 := by
  have h1 := hu 1 (by norm_num) (by norm_num)
  have h3 := h.le_ham hu 3 (by norm_num)
  have h4 := h.subadd (a := 3) (b := 1) (by norm_num)
  have key := h ![0, 0, 0, 0] ![0, 0, 0, 1] ![1, 1, 1, 0] ![1, 1, 1, 1]
  rw [show ham (![0, 0, 0, 0] : V 4) ![1, 1, 1, 0] = 3 by decide,
    show ham (![0, 0, 0, 1] : V 4) ![1, 1, 1, 1] = 3 by decide,
    show ham (![0, 0, 0, 0] : V 4) ![0, 0, 0, 1] = 1 by decide,
    show ham (![0, 0, 0, 1] : V 4) ![1, 1, 1, 0] = 4 by decide,
    show ham (![1, 1, 1, 0] : V 4) ![1, 1, 1, 1] = 1 by decide,
    show ham (![1, 1, 1, 1] : V 4) ![0, 0, 0, 0] = 4 by decide] at key
  norm_num at h1 h3 h4
  exact ⟨h.u3_ge_one hu (by norm_num), h3, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem QuadU.u4_ge_one {u : ℕ → ℝ} (h : QuadU 5 u) (hu : ∀ m ≤ 2, m ≤ 5 → u m = m) :
    1 ≤ u 4 := by
  have h2 := hu 2 le_rfl (by norm_num)
  have key := h ![0, 0, 0, 0, 0] ![0, 1, 1, 1, 1] ![1, 0, 0, 0, 1] ![1, 1, 1, 1, 0]
  rw [show ham (![0, 0, 0, 0, 0] : V 5) ![1, 0, 0, 0, 1] = 2 by decide,
    show ham (![0, 1, 1, 1, 1] : V 5) ![1, 1, 1, 1, 0] = 2 by decide,
    show ham (![0, 0, 0, 0, 0] : V 5) ![0, 1, 1, 1, 1] = 4 by decide,
    show ham (![0, 1, 1, 1, 1] : V 5) ![1, 0, 0, 0, 1] = 4 by decide,
    show ham (![1, 0, 0, 0, 1] : V 5) ![1, 1, 1, 1, 0] = 4 by decide,
    show ham (![1, 1, 1, 1, 0] : V 5) ![0, 0, 0, 0, 0] = 4 by decide] at key
  push_cast at h2
  linarith

theorem QuadU.u3_add_u5 {u : ℕ → ℝ} (h : QuadU 5 u) (hu : ∀ m ≤ 2, m ≤ 5 → u m = m) :
    2 ≤ u 3 + u 5 := by
  have h2 := hu 2 le_rfl (by norm_num)
  have key := h ![0, 0, 0, 0, 0] ![1, 1, 1, 1, 1] ![1, 1, 0, 0, 0] ![0, 0, 1, 1, 1]
  rw [show ham (![0, 0, 0, 0, 0] : V 5) ![1, 1, 0, 0, 0] = 2 by decide,
    show ham (![1, 1, 1, 1, 1] : V 5) ![0, 0, 1, 1, 1] = 2 by decide,
    show ham (![0, 0, 0, 0, 0] : V 5) ![1, 1, 1, 1, 1] = 5 by decide,
    show ham (![1, 1, 1, 1, 1] : V 5) ![1, 1, 0, 0, 0] = 3 by decide,
    show ham (![1, 1, 0, 0, 0] : V 5) ![0, 0, 1, 1, 1] = 5 by decide,
    show ham (![0, 0, 1, 1, 1] : V 5) ![0, 0, 0, 0, 0] = 3 by decide] at key
  push_cast at h2
  linarith

/-! ## 等長の場合 -/

section IsoThms

variable {X : Type*} [MetricSpace X] {k : ℕ}

theorem Iso.quadU (hQ : Quad X) {f : V k → X} {u : ℕ → ℝ} (hu : Iso f u) : QuadU k u := by
  intro A B C D
  simpa only [← hu _ _] using hQ (f A) (f B) (f C) (f D)

theorem Iso.eq_ham {f : V k → X} {u : ℕ → ℝ} (hu : Iso f u) (hf : Face2 f) :
    ∀ m ≤ 2, m ≤ k → u m = m := by
  intro m hm hk
  obtain ⟨q, hq, -⟩ := exists_between (a := m) (b := k - m) ((ham_zero_one k).trans (by omega))
  rw [← hf.eq hq hm, hu, hq]

/-- 劣加法性：等長なら `u_{a+b} ≤ u_a + u_b`（`a + b ≤ k`）。面の条件は使わない。 -/
theorem cube_subadd (hQ : Quad X) {f : V k → X} {u : ℕ → ℝ} (hu : Iso f u) {a b : ℕ}
    (hab : a + b ≤ k) : u (a + b) ≤ u a + u b :=
  (hu.quadU hQ).subadd hab

/-- 系：等長で面が Euclid なら、距離の二乗はハミング距離以下（Euclid の値が上端）。 -/
theorem cube_le_ham (hQ : Quad X) {f : V k → X} {u : ℕ → ℝ} (hu : Iso f u) (hf : Face2 f)
    (p q : V k) : dist (f p) (f q) ^ 2 ≤ ham p q := by
  have h := ham_anti p q
  rw [hu]
  exact (hu.quadU hQ).le_ham (hu.eq_ham hf) _ (by omega)

/-- 4 次元、等長：`1 ≤ u₃ ≤ 3`、`|u₄ - u₃| ≤ 1`。 -/
theorem cube4_outer (hQ : Quad X) {f : V 4 → X} {u : ℕ → ℝ} (hu : Iso f u) (hf : Face2 f) :
    1 ≤ u 3 ∧ u 3 ≤ 3 ∧ |u 4 - u 3| ≤ 1 :=
  (hu.quadU hQ).outer4 (hu.eq_ham hf)

/-- 5 次元、等長：`1 ≤ u₄`。等長の仮定は外せない（`cube5_u4_pair_zero`）。 -/
theorem cube5_u4_ge_one (hQ : Quad X) {f : V 5 → X} {u : ℕ → ℝ} (hu : Iso f u) (hf : Face2 f) :
    1 ≤ u 4 :=
  (hu.quadU hQ).u4_ge_one (hu.eq_ham hf)

/-- 5 次元、等長：`2 ≤ u₃ + u₅`。 -/
theorem cube5_u3_add_u5 (hQ : Quad X) {f : V 5 → X} {u : ℕ → ℝ} (hu : Iso f u) (hf : Face2 f) :
    2 ≤ u 3 + u 5 :=
  (hu.quadU hQ).u3_add_u5 (hu.eq_ham hf)

end IsoThms

/-! ## 平均の場合（等長を仮定しない） -/

section AvgThms

variable {k : ℕ}

/-- 立方体の合同変換：座標の置換 `σ` と平行移動 `v`（mod 2）。 -/
def act (g : Equiv.Perm (Fin k) × V k) (p : V k) : V k := fun i => p (g.1 i) + g.2 i

theorem ham_act (g : Equiv.Perm (Fin k) × V k) (p q : V k) : ham (act g p) (act g q) = ham p q := by
  simp only [ham, act, ne_eq, add_left_inj]
  exact Finset.card_bij (fun i _ => g.1 i) (by simp) (fun _ _ _ _ h => g.1.injective h)
    (fun b hb => ⟨g.1.symm b, by simpa using hb, by simp⟩)

theorem act_bijective (g : Equiv.Perm (Fin k) × V k) : Function.Bijective (act g) := by
  refine Finite.injective_iff_bijective.1 fun p q h => ?_
  rw [← ham_eq_zero, ← ham_act g, h, ham_eq_zero]

/-- ハミング距離が等しい 2 組は、合同変換で移り合う。 -/
theorem exists_act {p q p' q' : V k} (h : ham p q = ham p' q') :
    ∃ g, act g p = p' ∧ act g q = q' := by
  have hc : Fintype.card {i // p' i ≠ q' i} = Fintype.card {i // p i ≠ q i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h.symm
  let e := Fintype.equivOfCardEq hc
  refine ⟨(e.extendSubtype, fun i => p' i + p (e.extendSubtype i)), ?_, ?_⟩
  · have h2 : ∀ a b : Fin 2, a + (b + a) = b := by decide
    funext i; exact h2 _ _
  · have h2 : ∀ a b c d : Fin 2, (a ≠ b ↔ c ≠ d) → b + (c + a) = d := by decide
    funext i
    refine h2 _ _ _ _ ⟨fun hi => ?_, fun hi => e.extendSubtype_mem i hi⟩
    by_contra hn
    exact e.extendSubtype_not_mem i (not_not.2 hn) hi

/-- 合同変換全体の上の和。 -/
noncomputable def orb {X : Type*} [MetricSpace X] (f : V k → X) (p q : V k) : ℝ :=
  ∑ g : Equiv.Perm (Fin k) × V k, dist (f (act g p)) (f (act g q)) ^ 2

theorem orb_act {X : Type*} [MetricSpace X] (f : V k → X) (h : Equiv.Perm (Fin k) × V k)
    (p q : V k) : orb f (act h p) (act h q) = orb f p q := by
  unfold orb
  let φ : Equiv.Perm (Fin k) × V k → Equiv.Perm (Fin k) × V k :=
    fun g => (h.1 * g.1, fun i => h.2 (g.1 i) + g.2 i)
  have hφ : Function.Bijective φ := by
    refine Finite.injective_iff_bijective.1 fun g g' e => ?_
    have e1 : g.1 = g'.1 := mul_left_cancel (congrArg Prod.fst e)
    refine Prod.ext e1 (funext fun i => ?_)
    have e2 := congrFun (congrArg Prod.snd e) i
    simp only [φ, e1] at e2
    exact add_left_cancel e2
  have hc : ∀ g r, act g (act h r) = act (φ g) r := by
    intro g r; funext i; simp [act, φ, add_assoc]
  simp only [hc]
  exact hφ.sum_comp fun g => dist (f (act g p)) (f (act g q)) ^ 2

/-- 合同変換全体の上の平均は、ハミング距離が同じ組の上の平均に等しい。 -/
theorem orb_eq_avg {X : Type*} [MetricSpace X] (f : V k → X) (p q : V k) :
    orb f p q = Fintype.card (Equiv.Perm (Fin k) × V k) * avg f (ham p q) := by
  set T := Finset.univ.filter fun x : V k × V k => ham x.1 x.2 = ham p q with hT
  have h0 : (T.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨(p, q), by simp [hT]⟩).ne'
  have h1 : ∑ x ∈ T, orb f x.1 x.2 = T.card * orb f p q := by
    rw [Finset.sum_congr rfl fun x hx => ?_, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨g, e1, e2⟩ := exists_act (Finset.mem_filter.1 hx).2
    rw [← orb_act f g, e1, e2]
  have h2 : ∑ x ∈ T, orb f x.1 x.2 = Fintype.card (Equiv.Perm (Fin k) × V k) *
      ∑ x ∈ T, dist (f x.1) (f x.2) ^ 2 := by
    unfold orb
    rw [Finset.sum_comm, Finset.sum_congr rfl fun g _ => ?_, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
    refine Finset.sum_bijective (Prod.map (act g) (act g))
      ((act_bijective g).prodMap (act_bijective g)) ?_ fun _ _ => rfl
    intro x; simp [hT, ham_act]
  have h3 : avg f (ham p q) * T.card = ∑ x ∈ T, dist (f x.1) (f x.2) ^ 2 :=
    div_mul_cancel₀ _ h0
  apply mul_left_cancel₀ h0
  rw [← h1, h2, ← h3]; ring

variable {X : Type*} [MetricSpace X]

/-- 平均は四点不等式を満たす。 -/
theorem avg_quadU (hQ : Quad X) (f : V k → X) : QuadU k (avg f) := by
  intro A B C D
  have hG : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin k) × V k) := by
    exact_mod_cast Fintype.card_pos
  have h : orb f A C + orb f B D ≤ orb f A B + orb f B C + orb f C D + orb f D A := by
    simp only [orb, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ => hQ _ _ _ _
  simp only [orb_eq_avg, ← mul_add] at h
  exact le_of_mul_le_mul_left h hG

theorem avg_eq_ham {f : V k → X} (hf : Face2 f) : ∀ m ≤ 2, m ≤ k → avg f m = m := by
  intro m hm hk
  obtain ⟨q, hq, -⟩ := exists_between (a := m) (b := k - m) ((ham_zero_one k).trans (by omega))
  have h0 : ((Finset.univ.filter fun x : V k × V k => ham x.1 x.2 = m).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨(fun _ => 0, q), by simp [hq]⟩).ne'
  rw [avg, Finset.sum_congr rfl fun x hx => hf.eq (Finset.mem_filter.1 hx).2 hm,
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ h0]

/-- 劣加法性（平均の形）。 -/
theorem cube_subadd_avg (hQ : Quad X) (f : V k → X) {a b : ℕ} (hab : a + b ≤ k) :
    avg f (a + b) ≤ avg f a + avg f b :=
  (avg_quadU hQ f).subadd hab

/-- 平均の形：ハミング距離 `m` の組の距離の二乗の平均は `m` 以下。 -/
theorem cube_avg_le (hQ : Quad X) {f : V k → X} (hf : Face2 f) {m : ℕ} (hm : m ≤ k) :
    avg f m ≤ m :=
  (avg_quadU hQ f).le_ham (avg_eq_ham hf) m hm

/-- 4 次元、平均の形。 -/
theorem cube4_outer_avg (hQ : Quad X) {f : V 4 → X} (hf : Face2 f) :
    1 ≤ avg f 3 ∧ avg f 3 ≤ 3 ∧ |avg f 4 - avg f 3| ≤ 1 :=
  (avg_quadU hQ f).outer4 (avg_eq_ham hf)

/-- 5 次元、平均の形。 -/
theorem cube5_avg (hQ : Quad X) {f : V 5 → X} (hf : Face2 f) :
    1 ≤ avg f 4 ∧ 2 ≤ avg f 3 + avg f 5 :=
  ⟨(avg_quadU hQ f).u4_ge_one (avg_eq_ham hf), (avg_quadU hQ f).u3_add_u5 (avg_eq_ham hf)⟩

end AvgThms

/-! ## 折り畳み：偶奇で星を分け、足を `leg` で決める -/

section Fold

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- 偶数の頂点は（足 `leg p` の半径 `1/√2` の点, 中心）、奇数の頂点は（中心, 同様の点）。
`FoldedHypercube.lean` の `foldK` の足を、一般の `leg` にしたもの。`o` は中心を書くための足。 -/
noncomputable def foldL (o : ι) (leg : V k → ι) (p : V k) : WithLp 2 (Star ι × Star ι) :=
  if Even (wt p) then WithLp.toLp 2 (pt (leg p) ρ ρ_nonneg, pt o 0 le_rfl)
  else WithLp.toLp 2 (pt o 0 le_rfl, pt (leg p) ρ ρ_nonneg)

/-- 距離の二乗は、ハミング距離が奇数なら 1、偶数なら同じ足で 0、違う足で 2。 -/
theorem foldL_dist (o : ι) (leg : V k → ι) (p q : V k) :
    dist (foldL o leg p) (foldL o leg q) ^ 2 =
      if Odd (ham p q) then 1 else if leg p = leg q then 0 else 2 := by
  have hX : ∀ a b c d : Star ι,
      dist (WithLp.toLp 2 (a, b) : WithLp 2 (Star ι × Star ι)) (WithLp.toLp 2 (c, d)) ^ 2 =
        dist a c ^ 2 + dist b d ^ 2 := fun a b c d => prod_dist_sq _ _
  have hc : ∀ i, dist (pt o 0 le_rfl) (pt i ρ ρ_nonneg) ^ 2 = 1 / 2 := fun i => by
    rw [dist_pt]; split_ifs <;> simp [ρ_sq]
  have hc' : ∀ i, dist (pt i ρ ρ_nonneg) (pt o 0 le_rfl) ^ 2 = 1 / 2 := fun i => by
    rw [dist_comm, hc]
  have hl : ∀ i j : ι, dist (pt i ρ ρ_nonneg) (pt j ρ ρ_nonneg) ^ 2 = if i = j then 0 else 2 :=
    fun i j => by
      rw [dist_pt]
      split_ifs
      · simp
      · linarith [ρ_sq, show (ρ + ρ) ^ 2 = 4 * ρ ^ 2 by ring]
  have ho := odd_ham_iff p q
  unfold foldL
  by_cases hp : Even (wt p) <;> by_cases hq : Even (wt q)
  · rw [if_pos hp, if_pos hq, if_neg (by tauto), hX, hl, dist_self]; norm_num
  · rw [if_pos hp, if_neg hq, if_pos (by tauto), hX, hc, hc']; norm_num
  · rw [if_neg hp, if_pos hq, if_pos (by tauto), hX, hc, hc']; norm_num
  · rw [if_neg hp, if_neg hq, if_neg (by tauto), hX, hl, dist_self]; norm_num

/-- ハミング距離 2 の 2 頂点が違う足なら、2 次元の面は全部 Euclid。 -/
theorem foldL_face (o : ι) (leg : V k → ι) (h : ∀ p q, ham p q = 2 → leg p ≠ leg q) :
    Face2 (foldL o leg) := by
  intro p q hpq
  rw [foldL_dist]
  obtain h0 | h1 | h2 : ham p q = 0 ∨ ham p q = 1 ∨ ham p q = 2 := by omega
  · rw [h0, if_neg (by decide), if_pos (congrArg leg (ham_eq_zero.1 h0))]; simp
  · rw [h1]; simp
  · rw [h2, if_neg (by decide), if_neg (h p q h2)]; norm_num

/-- 4 次元の頂点の足：対蹠点と同じ足になる。偶数の 8 頂点は 4 組、奇数の 8 頂点も 4 組。 -/
def leg4 (p : V 4) : Fin 4 := ⟨2 * (p 0 + p 1).val + (p 0 + p 2).val, by omega⟩

theorem leg4_ne : ∀ p q : V 4, ham p q = 2 → leg4 p ≠ leg4 q := by decide +kernel

theorem leg4_anti : ∀ p q : V 4, ham p q = 4 → leg4 p = leg4 q := by decide +kernel

/-- 4 次元の立方体を、足 4 本の星 2 つの ℓ2 の積に折り畳んだもの。 -/
noncomputable def collapse4 : V 4 → WithLp 2 (Star (Fin 4) × Star (Fin 4)) := foldL 0 leg4

/-- 距離の二乗の表：ハミング距離 0, 1, 2, 3, 4 に対し 0, 1, 2, 1, 0。 -/
def u4c (m : ℕ) : ℝ := if m = 1 ∨ m = 3 then 1 else if m = 2 then 2 else 0

theorem collapse4_iso : Iso collapse4 u4c := by
  intro p q
  have hle : ham p q ≤ 4 := by have := ham_anti p q; omega
  rw [collapse4, foldL_dist]
  obtain h | h | h | h | h : ham p q = 0 ∨ ham p q = 1 ∨ ham p q = 2 ∨ ham p q = 3 ∨
    ham p q = 4 := by omega
  · rw [h, if_neg (by decide), if_pos (congrArg leg4 (ham_eq_zero.1 h))]; norm_num [u4c]
  · rw [h, if_pos (by decide)]; norm_num [u4c]
  · rw [h, if_neg (by decide), if_neg (leg4_ne p q h)]; norm_num [u4c]
  · rw [h, if_pos (by decide)]; norm_num [u4c]
  · rw [h, if_neg (by decide), if_pos (leg4_anti p q h)]; norm_num [u4c]

/-- 4 次元：足 4 本の星 2 つの ℓ2 の積（`HasMid`）の中に、2 次元の面が全部 Euclid で、
ハミング距離 3 の組の距離が 1、対蹠点の距離が 0（同じ点）の配置がある。 -/
theorem cube4_antipode_collapse :
    HasMid (WithLp 2 (Star (Fin 4) × Star (Fin 4))) ∧
      ∃ f : V 4 → WithLp 2 (Star (Fin 4) × Star (Fin 4)), Face2 f ∧ ∀ p q,
        (ham p q = 1 → dist (f p) (f q) ^ 2 = 1) ∧ (ham p q = 2 → dist (f p) (f q) ^ 2 = 2) ∧
        (ham p q = 3 → dist (f p) (f q) ^ 2 = 1) ∧ (ham p q = 4 → dist (f p) (f q) ^ 2 = 0) := by
  refine ⟨hasMid_prod star_hasMid star_hasMid, collapse4, foldL_face 0 leg4 leg4_ne, fun p q => ?_⟩
  rw [collapse4_iso p q]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] <;> norm_num [u4c]

/-- 5 次元：等長を仮定しなければ、ハミング距離 4 の 1 組は `HasMid` の空間の中で距離 0 になれる。
`00000` と `01111` だけを同じ足に、ほかの頂点は全部別の足に置く。 -/
theorem cube5_u4_pair_zero :
    ∃ (X : Type) (_ : MetricSpace X), HasMid X ∧ ∃ f : V 5 → X, Face2 f ∧
      ∃ p q, ham p q = 4 ∧ dist (f p) (f q) ^ 2 = 0 := by
  let a : V 5 := ![0, 0, 0, 0, 0]
  let b : V 5 := ![0, 1, 1, 1, 1]
  let leg : V 5 → V 5 := fun p => if p = b then a else p
  have hab : ham a b = 4 := by decide
  refine ⟨WithLp 2 (Star (V 5) × Star (V 5)), inferInstance, hasMid_prod star_hasMid star_hasMid,
    foldL a leg, foldL_face a leg ?_, a, b, hab, ?_⟩
  · intro p q h e
    simp only [leg] at e
    split_ifs at e with h1 h2 h2
    · rw [h1, h2, ham_eq_zero.2 rfl] at h; omega
    · rw [h1, ← e, ham_comm, hab] at h; omega
    · rw [h2, e, hab] at h; omega
    · rw [e, ham_eq_zero.2 rfl] at h; omega
  · have hl : leg a = leg b := by
      simp [leg]
    rw [foldL_dist, hab, if_neg (by decide), if_pos hl]

end Fold

/-! ## 座標を 1 つ忘れて平均する -/

section Forget

/-- 距離を `c` 倍した距離空間。 -/
@[reducible] def scaled (X : Type*) [MetricSpace X] (c : ℝ) (hc : 0 < c) : MetricSpace X where
  dist x y := c * dist x y
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le
  eq_of_dist_eq_zero {x y} h := dist_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc.ne')

/-- `HasMid` は拡大縮小で保たれる。 -/
theorem scaled_hasMid {X : Type*} [MetricSpace X] (hX : HasMid X) (c : ℝ) (hc : 0 < c) :
    @HasMid X (scaled X c hc) := by
  intro x y
  obtain ⟨m, hm⟩ := hX x y
  refine ⟨m, fun z => ?_⟩
  change 2 * (c * dist z m) ^ 2 + (c * dist x y) ^ 2 / 2 ≤ (c * dist z x) ^ 2 + (c * dist z y) ^ 2
  nlinarith [mul_le_mul_of_nonneg_left (hm z) (sq_nonneg c)]

/-- 有限個の ℓ2 の積の距離の二乗。 -/
theorem pi_dist_sq {n : ℕ} {X : Type*} [MetricSpace X] (x y : PiLp 2 fun _ : Fin n => X) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  have h : dist x y = (∑ i, dist (x i) (y i) ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    PiLp.dist_eq_sum (by norm_num) x y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- `HasMid` は有限個の ℓ2 の積で保たれる。 -/
theorem pi_hasMid {n : ℕ} {X : Type*} [MetricSpace X] (hX : HasMid X) :
    HasMid (PiLp 2 fun _ : Fin n => X) := by
  intro x y
  choose m hm using fun i => hX (x i) (y i)
  refine ⟨WithLp.toLp 2 m, fun z => ?_⟩
  simp only [pi_dist_sq]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hm i (z i)

/-- 座標 `i` を忘れると、ハミング距離はその座標の分だけ減る。 -/
theorem ham_forget {k : ℕ} (p q : V (k + 1)) (i : Fin (k + 1)) :
    ham p q = (if p i ≠ q i then 1 else 0) + ham (fun j => p (Fin.succAbove i j))
      (fun j => q (Fin.succAbove i j)) := by
  simp only [ham, Finset.card_filter]
  exact Fin.sum_univ_succAbove _ i

/-- 座標を 1 つ忘れて平均する：`k` 次元（`k ≥ 1`）の等長な配置 `v` から、`k + 1` 次元の等長な配置
`u_h = (h·v_{h-1} + (k+1-h)·v_h) / k` が、やはり `HasMid` の空間の中に作れる。 -/
theorem cube_forget_average {X : Type} [MetricSpace X] (hX : HasMid X) {k : ℕ} (hk : 0 < k)
    {f : V k → X} {v : ℕ → ℝ} (hv : Iso f v) :
    ∃ (Y : Type) (_ : MetricSpace Y), HasMid Y ∧ ∃ g : V (k + 1) → Y,
      Iso g fun h => (h * v (h - 1) + ((k + 1 : ℕ) - h) * v h) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < 1 / √(k : ℝ) := by positivity
  refine ⟨PiLp 2 fun _ : Fin (k + 1) => X, scaled _ _ hc, scaled_hasMid (pi_hasMid hX) _ hc,
    fun p => WithLp.toLp 2 fun i => f fun j => p (Fin.succAbove i j), fun p q => ?_⟩
  change (1 / √(k : ℝ) * dist (WithLp.toLp 2 fun i => f fun j => p (Fin.succAbove i j) :
    PiLp 2 fun _ : Fin (k + 1) => X) (WithLp.toLp 2 fun i => f fun j => q (Fin.succAbove i j))) ^ 2 = _
  rw [mul_pow, pi_dist_sq, div_pow, Real.sq_sqrt hk'.le]
  have h1 : ∀ i : Fin (k + 1), dist (f fun j => p (Fin.succAbove i j)) (f fun j => q (Fin.succAbove i j)) ^ 2
      = (if p i ≠ q i then 1 else 0) * (v (ham p q - 1) - v (ham p q)) + v (ham p q) := by
    intro i
    have h := ham_forget p q i
    rw [hv]
    by_cases hi : p i ≠ q i
    · rw [if_pos hi] at h ⊢
      rw [show ham (fun j => p (Fin.succAbove i j)) (fun j => q (Fin.succAbove i j)) = ham p q - 1 by omega]
      ring
    · rw [if_neg hi] at h ⊢
      rw [show ham (fun j => p (Fin.succAbove i j)) (fun j => q (Fin.succAbove i j)) = ham p q by omega]
      ring
  have h2 : ∑ i : Fin (k + 1), (if p i ≠ q i then (1 : ℝ) else 0) = ham p q := by
    rw [ham, Finset.card_filter]; push_cast; rfl
  change 1 ^ 2 / (k : ℝ) * ∑ i, dist (f fun j => p (Fin.succAbove i j)) (f fun j => q (Fin.succAbove i j)) ^ 2
    = _
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.sum_mul, h2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- 系：4 次元で `(u₃, u₄) = (7/3, 4/3)`。3 次元の偶奇の畳み方 `(1, 2, 1)` から作る。 -/
theorem cube4_seven_thirds :
    ∃ (Y : Type) (_ : MetricSpace Y), HasMid Y ∧ ∃ g : V 4 → Y, ∃ u, Iso g u ∧ Face2 g ∧
      u 3 = 7 / 3 ∧ u 4 = 4 / 3 := by
  have hiso : Iso (foldL (fun _ => 0) id : V 3 → _) u4c := by
    intro p q
    have hle : ham p q ≤ 3 := by have := ham_anti p q; omega
    rw [foldL_dist]
    obtain h | h | h | h : ham p q = 0 ∨ ham p q = 1 ∨ ham p q = 2 ∨ ham p q = 3 := by omega
    · rw [h, if_neg (by decide), if_pos (congrArg id (ham_eq_zero.1 h))]; norm_num [u4c]
    · rw [h, if_pos (by decide)]; norm_num [u4c]
    · have hne : id p ≠ id q := fun e => by
        rw [ham_eq_zero.2 (show p = q from e)] at h; omega
      rw [h, if_neg (by decide), if_neg hne]; norm_num [u4c]
    · rw [h, if_pos (by decide)]; norm_num [u4c]
  obtain ⟨Y, m, hY, g, hg⟩ := cube_forget_average (hasMid_prod star_hasMid star_hasMid)
    (by norm_num) hiso
  refine ⟨Y, m, hY, g, _, hg, fun p q h => ?_, ?_, ?_⟩
  · rw [hg p q]
    obtain h | h | h : ham p q = 0 ∨ ham p q = 1 ∨ ham p q = 2 := by omega
    all_goals rw [h]; norm_num [u4c]
  · norm_num [u4c]
  · norm_num [u4c]

/-- 系：5 次元で `(u₃, u₄, u₅) = (2, 1, 0)`。`cube5_u4_ge_one` の下端 1 と、対蹠点の距離 0 が
同時に実現する。 -/
theorem cube5_two_one_zero :
    ∃ (Y : Type) (_ : MetricSpace Y), HasMid Y ∧ ∃ g : V 5 → Y, ∃ u, Iso g u ∧ Face2 g ∧
      u 3 = 2 ∧ u 4 = 1 ∧ u 5 = 0 := by
  obtain ⟨Y, m, hY, g, hg⟩ := cube_forget_average (hasMid_prod star_hasMid star_hasMid)
    (by norm_num) collapse4_iso
  refine ⟨Y, m, hY, g, _, hg, fun p q h => ?_, ?_, ?_, ?_⟩
  · rw [hg p q]
    obtain h | h | h : ham p q = 0 ∨ ham p q = 1 ∨ ham p q = 2 := by omega
    all_goals rw [h]; norm_num [u4c]
  all_goals norm_num [u4c]

end Forget

/-! ## 正八面体 -/

/-- 正八面体の辺の条件：軸の違う 2 頂点の距離の二乗は 1。 -/
def OctaEdge {X : Type*} [MetricSpace X] (f : Fin 3 × Fin 2 → X) : Prop :=
  ∀ p q, p.1 ≠ q.1 → dist (f p) (f q) ^ 2 = 1

/-- 正八面体の 2 本の対角線の二乗の和は 4 以下。写し（元：`FoldedCells.lean`）。 -/
theorem octa_diag_sum_le {X : Type*} [MetricSpace X] (hQ : Quad X) {f : Fin 3 × Fin 2 → X}
    (hf : OctaEdge f) {i j : Fin 3} (hij : i ≠ j) :
    dist (f (i, 0)) (f (i, 1)) ^ 2 + dist (f (j, 0)) (f (j, 1)) ^ 2 ≤ 4 := by
  have h := hQ (f (i, 0)) (f (j, 0)) (f (i, 1)) (f (j, 1))
  rw [hf (i, 0) (j, 0) hij, hf (j, 0) (i, 1) hij.symm, hf (i, 1) (j, 1) hij,
    hf (j, 1) (i, 0) hij.symm] at h
  linarith

/-- 正八面体の対角線 1 本の二乗は 3 以下（等長を仮定しない）。 -/
theorem octa_diag_le_three {X : Type*} [MetricSpace X] (hQ : Quad X) {f : Fin 3 × Fin 2 → X}
    (hf : OctaEdge f) (i : Fin 3) : dist (f (i, 0)) (f (i, 1)) ^ 2 ≤ 3 := by
  have hi : ∀ i : Fin 3, i ≠ i + 1 ∧ i + 1 ≠ i + 2 ∧ i + 2 ≠ i := by decide
  obtain ⟨h1, h2, h3⟩ := hi i
  have h := hQ (f (i, 0)) (f (i + 1, 0)) (f (i, 1)) (f (i + 2, 0))
  rw [hf (i + 1, 0) (i + 2, 0) h2, hf (i, 0) (i + 1, 0) h1, hf (i + 1, 0) (i, 1) h1.symm,
    hf (i, 1) (i + 2, 0) h3.symm, hf (i + 2, 0) (i, 0) h3] at h
  linarith

/-- 平面の菱形（正三角形 2 枚）。軸 1、軸 2 の向かい合う頂点はそれぞれ同じ点に行く。 -/
noncomputable def rhombus (p : Fin 3 × Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if p.1 = 0 then (if p.2 = 0 then !₂[√3 / 2, 0] else !₂[-(√3 / 2), 0])
  else if p.1 = 1 then !₂[0, 1 / 2] else !₂[0, -(1 / 2)]

/-- 上界 3 の証人：Euclid 平面の菱形で、軸 0 の対角線の二乗は 3、ほかの 2 本は 0。 -/
theorem octa_diag_three_realized :
    HasMid (EuclideanSpace ℝ (Fin 2)) ∧ OctaEdge rhombus ∧
      dist (rhombus (0, 0)) (rhombus (0, 1)) ^ 2 = 3 ∧
      dist (rhombus (1, 0)) (rhombus (1, 1)) ^ 2 = 0 ∧
      dist (rhombus (2, 0)) (rhombus (2, 1)) ^ 2 = 0 := by
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : ∀ a b c d : ℝ, dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] ^ 2 =
      (a - c) ^ 2 + (b - d) ^ 2 := by
    intro a b c d
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  refine ⟨inner_hasMid _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩ ⟨j, t⟩ h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
    all_goals fin_cases s <;> fin_cases t <;> norm_num [rhombus, hd, div_pow]
  · simp only [rhombus, if_true, one_ne_zero, if_false, hd]; nlinarith
  · simp [rhombus]
  · simp [rhombus]

/-- `ℝ⁶` の配置：頂点 `(i, s)` を、軸 `i` の平面の `(a, ±b)` に置く。 -/
def octaPt (a b : ℝ) (p : Fin 3 × Fin 2) : EuclideanSpace ℝ (Fin 3 × Fin 2) :=
  WithLp.toLp 2 fun x => if x.1 = p.1 then (if x.2 = 0 then a else if p.2 = 0 then b else -b) else 0

theorem octaPt_dist (a b : ℝ) (p q : Fin 3 × Fin 2) : dist (octaPt a b p) (octaPt a b q) ^ 2 =
    if p.1 = q.1 then (if p.2 = q.2 then 0 else 4 * b ^ 2) else 2 * a ^ 2 + 2 * b ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type,
    Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, octaPt]
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;> simp <;> ring

/-- 3 本とも等長なら、対角線の二乗が取れる値はちょうど `[0, 2]`。実現はどれも Euclid 空間の中で、
0 のときは正三角形（向かい合う頂点が同じ点に行く）。 -/
theorem octa_range_exact (t : ℝ) :
    (∃ (X : Type) (_ : MetricSpace X), HasMid X ∧ ∃ f : Fin 3 × Fin 2 → X, OctaEdge f ∧
      ∀ i, dist (f (i, 0)) (f (i, 1)) ^ 2 = t) ↔ 0 ≤ t ∧ t ≤ 2 := by
  constructor
  · rintro ⟨X, _, hX, f, hf, h⟩
    have h1 := octa_diag_sum_le (quad_of_hasMid hX) hf (i := 0) (j := 1) (by decide)
    rw [h, h] at h1
    exact ⟨h 0 ▸ sq_nonneg _, by linarith⟩
  · rintro ⟨h0, h2⟩
    have ha : √(1 / 2 - t / 4) ^ 2 = 1 / 2 - t / 4 := Real.sq_sqrt (by linarith)
    have hb : √(t / 4) ^ 2 = t / 4 := Real.sq_sqrt (by linarith)
    refine ⟨EuclideanSpace ℝ (Fin 3 × Fin 2), inferInstance, inner_hasMid _,
      octaPt √(1 / 2 - t / 4) √(t / 4), fun p q h => ?_, fun i => ?_⟩
    · rw [octaPt_dist, if_neg h, ha, hb]; ring
    · rw [octaPt_dist, if_pos rfl, if_neg (by decide : (0 : Fin 2) ≠ 1), hb]; ring

/-- 3 本とも 0 の証人（正三角形）。 -/
theorem octa_diag_zero :
    ∃ (X : Type) (_ : MetricSpace X), HasMid X ∧ ∃ f : Fin 3 × Fin 2 → X, OctaEdge f ∧
      ∀ i, dist (f (i, 0)) (f (i, 1)) ^ 2 = 0 :=
  (octa_range_exact 0).2 ⟨le_rfl, by norm_num⟩

/-! ## 正二十面体と、大二十面体の配置 -/

section Icosa

open Real

/-- 正二十面体の 12 頂点の名前：（座標軸, 符号, 符号）。 -/
abbrev W : Type := Fin 3 × Fin 2 × Fin 2

/-- 符号：0 は `+1`、1 は `-1`。 -/
def sg (s : Fin 2) : ℝ := if s = 0 then 1 else -1

/-- `(0, ±1, ±x)/2` とその巡回。`x = φ` なら辺 1 の正二十面体、`x = -1/φ` なら大二十面体の配置。 -/
noncomputable def icosaPt (x : ℝ) (p : W) : EuclideanSpace ℝ (Fin 3) :=
  if p.1 = 0 then !₂[0, sg p.2.1 / 2, sg p.2.2 * x / 2]
  else if p.1 = 1 then !₂[sg p.2.2 * x / 2, 0, sg p.2.1 / 2]
  else !₂[sg p.2.1 / 2, sg p.2.2 * x / 2, 0]

/-- 正二十面体の辺のグラフでの距離を表す番号（0 から 3）。最短路の長さとしては証明していない。`icosa_std` が、`x = φ` の実際の正二十面体での
距離と対応することを示す。 -/
def gd (p q : W) : ℕ :=
  if p.1 = q.1 then (if p.2.1 = q.2.1 then 0 else 1) + (if p.2.2 = q.2.2 then 0 else 2)
  else if q.1 = p.1 + 1 then (if p.2.2 = q.2.1 then 1 else 2)
  else (if q.2.2 = p.2.1 then 1 else 2)

/-- グラフ距離 0, 1, 2, 3 に対する距離の二乗。 -/
def icosaVal (x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then x ^ 2 else x ^ 2 + 1

set_option maxHeartbeats 3200000 in
/-- `x² = x + 1` の 2 つの根のどちらでも、距離の二乗は同じ形。 -/
theorem icosaPt_dist {x : ℝ} (hx : x ^ 2 = x + 1) (p q : W) :
    dist (icosaPt x p) (icosaPt x q) ^ 2 = icosaVal x (gd p q) := by
  have hd : ∀ a b c a' b' c' : ℝ, dist (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[a', b', c'] ^ 2 =
      (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 := by
    intro a b c a' b' c'
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [Real.dist_eq, sq_abs]
  obtain ⟨i, s, t⟩ := p
  obtain ⟨j, s', t'⟩ := q
  fin_cases i <;> fin_cases j <;> fin_cases s <;> fin_cases t <;> fin_cases s' <;> fin_cases t' <;>
    simp [icosaPt, hd, gd, icosaVal, sg] <;>
    first
    | ring1
    | linear_combination (1 / 2) * hx
    | linear_combination (-1 / 2) * hx
    | norm_num

/-- 辺は 30 本（順序つきで 60 組）、グラフ距離 2 も 30 組、対蹠の組は 6 組。 -/
theorem gd_count :
    (Finset.univ.filter fun x : W × W => gd x.1 x.2 = 1).card = 60 ∧
      (Finset.univ.filter fun x : W × W => gd x.1 x.2 = 2).card = 60 ∧
      (Finset.univ.filter fun x : W × W => gd x.1 x.2 = 3).card = 12 := by
  decide +kernel

/-- `x = φ`：辺 1 の正二十面体。グラフ距離 1, 2, 3 の距離の二乗は `1, φ², φ² + 1`。 -/
theorem icosa_std (p q : W) :
    dist (icosaPt goldenRatio p) (icosaPt goldenRatio q) ^ 2 =
      icosaVal goldenRatio (gd p q) :=
  icosaPt_dist goldenRatio_sq p q

/-- 大二十面体の配置：`ℝ³`（`HasMid`）の 12 点 `(0, ±1, ±1/φ)/2` とその巡回で、正二十面体の辺 30 本の
距離は 1、グラフ距離 2 の組の距離の二乗は `1/φ²`、対蹠の組は `1 + 1/φ²`。 -/
theorem icosa_great :
    HasMid (EuclideanSpace ℝ (Fin 3)) ∧ ∃ f : W → EuclideanSpace ℝ (Fin 3), ∀ p q,
      (gd p q = 1 → dist (f p) (f q) ^ 2 = 1) ∧
      (gd p q = 2 → dist (f p) (f q) ^ 2 = 1 / goldenRatio ^ 2) ∧
      (gd p q = 3 → dist (f p) (f q) ^ 2 = 1 + 1 / goldenRatio ^ 2) := by
  have hψ : goldenConj ^ 2 = 1 / goldenRatio ^ 2 := by
    rw [← neg_sq, ← inv_goldenRatio, inv_pow, one_div]
  refine ⟨inner_hasMid _, icosaPt goldenConj, fun p q => ?_⟩
  rw [icosaPt_dist goldenConj_sq]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h]; norm_num [icosaVal]
  · rw [h, ← hψ]; norm_num [icosaVal]
  · rw [h, ← hψ, add_comm]; norm_num [icosaVal]

end Icosa

end DIMENTION.CellsRange
