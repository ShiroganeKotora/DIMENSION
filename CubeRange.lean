import Mathlib

/-!
# 面が Euclid の立方体の空間対角線が動ける範囲

立方体 1 個（頂点 `V`）を距離空間に置き、同じ面にある 2 頂点の距離が Euclid
（辺の二乗 1、面の対角線の二乗 2）だと仮定したときの、4 本の空間対角線の長さの範囲を調べる。

* `diag_lower`：どの距離空間でも、二乗は `(√2 - 1)²` 以上（三角不等式だけ）。
* `diag_upper_pair`：`Quad` の空間では、向かい合う 2 本の二乗和は 6 以下。
* `diag_all_le_three`：`Quad` の空間で 4 本が等長なら、二乗は 3 以下。
* `range_realized`：`HasMid` の空間で 4 本が等長のまま、二乗は 1 から 3 までの全部の値をとる。
* `diag_ge_one`：`Quad` の空間では、二乗は 1 以上（等長の仮定は不要）。
* `range_exact`：`HasMid` の空間で 4 本が等長のとき、二乗が取れる値はちょうど `[1, 3]`。

`HasMid` の空間では `(√2 - 1)²` 以上 1 未満の値は出ず（`diag_ge_one`）、下端 1 は最小である。
`HasMid` の空間は `Quad` を満たす（`quad_of_hasMid`）ので、等長の場合の上端 3 は最大である。
-/

namespace DIMENTION.CubeRange

/-! ## 写し：`FoldedCube.lean` と `CubeDiagonal.lean` の必要な部分 -/

/-- `FoldedCube.lean` の `IsMid` の写し。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- `FoldedCube.lean` の `HasMid` の写し。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- `CubeDiagonal.lean` の `Quad` の写し。 -/
def Quad (X : Type*) [MetricSpace X] : Prop :=
  ∀ A B C D : X, dist A C ^ 2 + dist B D ^ 2 ≤
    dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2

/-- `CubeDiagonal.lean` の `quad_of_mid` の写し（仮定を `HasMid` で書いたもの）。 -/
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

/-- 足が 4 本の星型の木（`FoldedCube.lean` の `S` の写し）。 -/
abbrev S : Type :=
  {v : PiLp 1 (fun _ : Fin 4 => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

/-- 足 `i` の半径 `a` の点（写し）。 -/
def pt (i : Fin 4) (a : ℝ) (ha : 0 ≤ a) : S :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- 写し。 -/
theorem exists_pt (x : S) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 同じ足なら半径の差、違う足なら半径の和（写し）。 -/
theorem dist_pt (i j : Fin 4) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a ha) (pt j b hb) = if i = j then |a - b| else a + b := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  fin_cases i <;> fin_cases j <;>
    simp [pt, Fin.sum_univ_four, Real.dist_eq, abs_of_nonneg ha, abs_of_nonneg hb, add_comm]

/-- 写し。 -/
theorem IsMid.symm {X : Type*} [MetricSpace X] {m x y : X} (h : IsMid m x y) : IsMid m y x := by
  intro z
  have := h z
  rw [dist_comm y x]
  linarith

/-- 写し。 -/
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

/-- 写し。 -/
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

/-! ## 立方体の頂点 -/

/-- 立方体の頂点。 -/
abbrev V : Type := Fin 2 × Fin 2 × Fin 2

/-- 異なる座標の個数（`FoldedCube.lean` の写し）。 -/
def diffCount (p q : V) : ℕ :=
  (if p.1 = q.1 then 0 else 1) + (if p.2.1 = q.2.1 then 0 else 1) +
    (if p.2.2 = q.2.2 then 0 else 1)

/-- 異なる座標の個数を実数にしたもの。Euclid 距離の二乗。 -/
def e2c (p q : V) : ℝ := diffCount p q

/-- 3 座標とも反転した頂点。 -/
def anti (p : V) : V := (p.1 + 1, p.2.1 + 1, p.2.2 + 1)

/-- 同じ面にある 2 頂点の距離が Euclid。 -/
def Face {X : Type*} [MetricSpace X] (f : V → X) : Prop :=
  ∀ p q : V, (p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) → dist (f p) (f q) ^ 2 = e2c p q

/-- 異なる座標が 2 個以下なら、`Face` から距離の二乗が決まる。 -/
theorem Face.dist_sq {X : Type*} [MetricSpace X] {f : V → X} (hf : Face f) {p q : V} {n : ℕ}
    (h : diffCount p q = n) (hn : n ≤ 2) : dist (f p) (f q) ^ 2 = n := by
  have hs : ∀ p q : V, diffCount p q ≤ 2 → (p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) := by
    decide
  rw [hf p q (hs p q (h ▸ hn)), e2c, h]

/-! ## 範囲の上下 -/

/-- 三角不等式だけから出る下界：面の対角線 `√2` と辺 1 の差。 -/
theorem diag_lower {X : Type*} [MetricSpace X] {f : V → X} (hf : Face f) (p : V) :
    (√2 - 1) ^ 2 ≤ dist (f p) (f (anti p)) ^ 2 := by
  have c1 : ∀ p : V, diffCount (p.1, p.2.1, p.2.2 + 1) p = 1 := by decide
  have c2 : ∀ p : V, diffCount (p.1, p.2.1, p.2.2 + 1) (anti p) = 2 := by decide
  have h1 := hf.dist_sq (c1 p) (by norm_num)
  have h2 := hf.dist_sq (c2 p) le_rfl
  have ht := dist_triangle (f (p.1, p.2.1, p.2.2 + 1)) (f p) (f (anti p))
  have e1 : dist (f (p.1, p.2.1, p.2.2 + 1)) (f p) = 1 :=
    (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).1 (by rw [h1]; norm_num)
  have e2 : dist (f (p.1, p.2.1, p.2.2 + 1)) (f (anti p)) = √2 := by
    rw [← Real.sqrt_sq (dist_nonneg (x := f (p.1, p.2.1, p.2.2 + 1)) (y := f (anti p))), h2]
    norm_num
  rw [e1, e2] at ht
  have h0 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- 面の対角線で結ばれる 2 頂点 `p`・`q` から出る 2 本の空間対角線の二乗和は 6 以下。 -/
theorem diag_upper_pair {X : Type*} [MetricSpace X] (hq : Quad X) {f : V → X} (hf : Face f)
    (p q : V) (hpq : diffCount p q = 2) :
    dist (f p) (f (anti p)) ^ 2 + dist (f q) (f (anti q)) ^ 2 ≤ 6 := by
  have c : ∀ p q : V, diffCount p q = 2 → diffCount q (anti p) = 1 ∧
      diffCount (anti p) (anti q) = 2 ∧ diffCount (anti q) p = 1 := by decide
  obtain ⟨c1, c2, c3⟩ := c p q hpq
  have h := hq (f p) (f q) (f (anti p)) (f (anti q))
  rw [hf.dist_sq hpq le_rfl, hf.dist_sq c1 (by norm_num), hf.dist_sq c2 le_rfl,
    hf.dist_sq c3 (by norm_num)] at h
  norm_num at h
  exact h

/-- 4 本の空間対角線が等長なら、二乗はそれぞれ 3 以下。 -/
theorem diag_all_le_three {X : Type*} [MetricSpace X] (hq : Quad X) {f : V → X} (hf : Face f)
    (heq : ∀ p q, dist (f p) (f (anti p)) = dist (f q) (f (anti q))) (p : V) :
    dist (f p) (f (anti p)) ^ 2 ≤ 3 := by
  have c : ∀ p : V, diffCount p (p.1, p.2.1 + 1, p.2.2 + 1) = 2 := by decide
  have h := diag_upper_pair hq hf p _ (c p)
  rw [← heq p (p.1, p.2.1 + 1, p.2.2 + 1)] at h
  linarith

/-! ## 間の値の実現 -/

/-- 実内積空間は `HasMid`。 -/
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

/-- 頂点に割り当てる足の番号（写し）。 -/
def leg (p : V) : Fin 4 := ⟨2 * p.1.val + p.2.1.val, by omega⟩

/-- `FoldedCube.lean` の `fold` の、足の半径を `r` にしたもの。 -/
def foldR (r : ℝ) (hr : 0 ≤ r) (p : V) : WithLp 2 (S × S) :=
  if p.1 + p.2.1 + p.2.2 = 0 then WithLp.toLp 2 (pt (leg p) r hr, pt 0 0 le_rfl)
  else WithLp.toLp 2 (pt 0 0 le_rfl, pt (leg p) r hr)

/-- 偶奇が違えば距離の二乗は `2r²`、同じ偶奇の異なる 2 点なら `4r²`。 -/
theorem foldR_dist_sq (r : ℝ) (hr : 0 ≤ r) (p q : V) :
    dist (foldR r hr p) (foldR r hr q) ^ 2 =
      if (p.1 + p.2.1 + p.2.2 = 0 ↔ q.1 + q.2.1 + q.2.2 = 0) then
        (if leg p = leg q then 0 else 4 * r ^ 2) else 2 * r ^ 2 := by
  have hX : ∀ a b c d : S, dist (WithLp.toLp 2 (a, b) : WithLp 2 (S × S)) (WithLp.toLp 2 (c, d)) ^ 2
      = dist a c ^ 2 + dist b d ^ 2 := fun a b c d => prod_dist_sq _ _
  have hc : ∀ k, dist (pt 0 0 le_rfl) (pt k r hr) ^ 2 = r ^ 2 := fun k => by
    rw [dist_pt]; split_ifs <;> simp
  have hc' : ∀ k, dist (pt k r hr) (pt 0 0 le_rfl) ^ 2 = r ^ 2 := fun k => by
    rw [dist_comm]; exact hc k
  have hl : ∀ k l, dist (pt k r hr) (pt l r hr) ^ 2 = if k = l then 0 else 4 * r ^ 2 :=
    fun k l => by rw [dist_pt]; split_ifs <;> [simp; ring]
  unfold foldR
  by_cases hp : p.1 + p.2.1 + p.2.2 = 0 <;> by_cases hq : q.1 + q.2.1 + q.2.2 = 0
  · rw [if_pos hp, if_pos hq, if_pos (iff_of_true hp hq), hX, dist_self (pt 0 0 le_rfl), hl]
    ring
  · rw [if_pos hp, if_neg hq, if_neg (fun h => hq (h.1 hp)), hX, hc, hc']; ring
  · rw [if_neg hp, if_pos hq, if_neg (fun h => hp (h.2 hq)), hX, hc, hc']; ring
  · rw [if_neg hp, if_neg hq, if_pos (iff_of_false hp hq), hX, dist_self (pt 0 0 le_rfl), hl]
    ring

/-- Euclid 空間の、辺 `k` の立方体の頂点。 -/
def emb (k : ℝ) (p : V) : EuclideanSpace ℝ (Fin 3) :=
  !₂[k * p.1.val, k * p.2.1.val, k * p.2.2.val]

theorem emb_dist_sq (k : ℝ) (p q : V) : dist (emb k p) (emb k q) ^ 2 = k ^ 2 * diffCount p q := by
  have h : ∀ a b : Fin 2, (k * (a.val : ℝ) - k * b.val) ^ 2 =
      k ^ 2 * ((if a = b then 0 else 1 : ℕ) : ℝ) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  change (k * (p.1.val : ℝ) - k * q.1.val) ^ 2 + (k * (p.2.1.val : ℝ) - k * q.2.1.val) ^ 2 +
    (k * (p.2.2.val : ℝ) - k * q.2.2.val) ^ 2 = _
  rw [h, h, h, diffCount]
  push_cast
  ring

/-- 折りたたんだ立方体（半径 `r`）と Euclid の立方体（辺 `k`）を ℓ2 の積で混ぜたもの。 -/
def mix (r k : ℝ) (hr : 0 ≤ r) (p : V) :
    WithLp 2 (WithLp 2 (S × S) × EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 (foldR r hr p, emb k p)

theorem mix_dist_sq (r k : ℝ) (hr : 0 ≤ r) (p q : V) :
    dist (mix r k hr p) (mix r k hr q) ^ 2 =
      dist (foldR r hr p) (foldR r hr q) ^ 2 + k ^ 2 * diffCount p q := by
  rw [← emb_dist_sq]; exact prod_dist_sq _ _

/-- 1 から 3 までのどの値 `t` も、`HasMid` の空間の中の面が Euclid の立方体で、
4 本の空間対角線の二乗がそろって `t` になる形で実現する。 -/
theorem range_realized (t : ℝ) (h1 : 1 ≤ t) (h3 : t ≤ 3) :
    ∃ (X : Type) (_ : MetricSpace X), HasMid X ∧
      ∃ f : V → X, Face f ∧ ∀ p, dist (f p) (f (anti p)) ^ 2 = t := by
  have hr : √((3 - t) / 4) ^ 2 = (3 - t) / 4 := Real.sq_sqrt (by linarith)
  have hk : √((t - 1) / 2) ^ 2 = (t - 1) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨WithLp 2 (WithLp 2 (S × S) × EuclideanSpace ℝ (Fin 3)), inferInstance,
    hasMid_prod (hasMid_prod star_hasMid star_hasMid) (inner_hasMid _),
    mix √((3 - t) / 4) √((t - 1) / 2) (Real.sqrt_nonneg _), ?_, ?_⟩
  · intro p q h
    have key : ∀ p q : V, (p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) →
        p = q ∨
        (diffCount p q = 1 ∧ ¬ (p.1 + p.2.1 + p.2.2 = 0 ↔ q.1 + q.2.1 + q.2.2 = 0)) ∨
        (diffCount p q = 2 ∧ (p.1 + p.2.1 + p.2.2 = 0 ↔ q.1 + q.2.1 + q.2.2 = 0) ∧
          leg p ≠ leg q) := by decide
    rcases key p q h with rfl | ⟨hd, hp⟩ | ⟨hd, hp, hl⟩
    · simp [e2c, diffCount]
    · rw [mix_dist_sq, foldR_dist_sq, if_neg hp, e2c, hd, hr, hk]; push_cast; ring
    · rw [mix_dist_sq, foldR_dist_sq, if_pos hp, if_neg hl, e2c, hd, hr, hk]; push_cast; ring
  · intro p
    have key : ∀ p : V, diffCount p (anti p) = 3 ∧ ¬ (p.1 + p.2.1 + p.2.2 = 0 ↔
        (anti p).1 + (anti p).2.1 + (anti p).2.2 = 0) := by decide
    rw [mix_dist_sq, foldR_dist_sq, if_neg (key p).2, (key p).1, hr, hk]; push_cast; ring

/-! ## 下端と正確な範囲 -/

/-- `Quad` の空間では、空間対角線の二乗は（等長を仮定しなくても）1 以上。 -/
theorem diag_ge_one {X : Type*} [MetricSpace X] (hq : Quad X) {f : V → X} (hf : Face f) (p : V) :
    1 ≤ dist (f p) (f (anti p)) ^ 2 := by
  have c : ∀ p : V, diffCount p (p.1 + 1, p.2.1 + 1, p.2.2) = 2 ∧
      diffCount (anti p) (p.1 + 1, p.2.1, p.2.2) = 2 ∧
      diffCount (anti p) (p.1 + 1, p.2.1 + 1, p.2.2) = 1 ∧
      diffCount (p.1 + 1, p.2.1 + 1, p.2.2) (p.1 + 1, p.2.1, p.2.2) = 1 ∧
      diffCount (p.1 + 1, p.2.1, p.2.2) p = 1 := by decide
  obtain ⟨c1, c2, c3, c4, c5⟩ := c p
  have h := hq (f p) (f (anti p)) (f (p.1 + 1, p.2.1 + 1, p.2.2)) (f (p.1 + 1, p.2.1, p.2.2))
  rw [hf.dist_sq c1 le_rfl, hf.dist_sq c2 le_rfl, hf.dist_sq c3 (by norm_num),
    hf.dist_sq c4 (by norm_num), hf.dist_sq c5 (by norm_num)] at h
  push_cast at h
  linarith

/-- `HasMid` の空間で 4 本が等長のとき、空間対角線の二乗が取れる値はちょうど区間 `[1, 3]`。 -/
theorem range_exact : ∀ t : ℝ, (∃ (X : Type) (_ : MetricSpace X), HasMid X ∧
    ∃ f : V → X, Face f ∧ ∀ p, dist (f p) (f (anti p)) ^ 2 = t) ↔ (1 ≤ t ∧ t ≤ 3) := by
  intro t
  constructor
  · rintro ⟨X, _, hmid, f, hf, h⟩
    have hq := quad_of_hasMid hmid
    have heq : ∀ p q, dist (f p) (f (anti p)) = dist (f q) (f (anti q)) := fun p q =>
      (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ((h p).trans (h q).symm)
    rw [← h (0, 0, 0)]
    exact ⟨diag_ge_one hq hf _, diag_all_le_three hq hf heq _⟩
  · rintro ⟨h1, h3⟩
    exact range_realized t h1 h3

end DIMENTION.CubeRange
