import Mathlib

/-!
# 格子から平らな空間へ：完備なら格子の写像が `ι → ℝ` 全体へ延びる

どの 2 点にも中点不等式を満たす点がある距離空間 `X` で、格子の写像 `f` の距離の二乗が
二次形式どおりのとき、半分の目の格子への細分を段どうしがつながった列に選べる（`tower`）。
`X` が完備なら、二進の点での値の極限として `F : (ι → ℝ) → X` が得られ、`F` は `f` の延長で、
距離の二乗は二次形式どおりになる（`flat_of_lattice`）。

`G` の半正定値は仮定していない（`f` の存在から従う）。二次形式が退化していれば
`F` は単射とは限らない。

既知との照合：`IsMid`・`HasMid`・`Para`・`refine` とその証明は
`DIMENTION/LatticeRefine.lean` の写し。`para_QR` は `DIMENTION/LatticeRigidGram.lean` の
`para_QG` を実数の座標に書き直したもの。
-/

namespace DIMENTION.LatticeFlat

open Filter Topology

/-! ## 写し（`DIMENTION/LatticeRefine.lean`） -/

/-- 中点不等式を満たす点（`DIMENTION/LatticeRefine.lean` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある（`DIMENTION/LatticeRefine.lean` の写し）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 距離がちょうど半分ずつの点は、中点不等式を満たす点そのもの
（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem isMid_unique {X : Type*} [MetricSpace X] (m m' x y : X) (hm : IsMid m x y)
    (h1 : dist m' x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m' y ^ 2 = dist x y ^ 2 / 4) :
    m = m' := by
  have h := hm m'
  have h0 : dist m' m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm

/-- 四点不等式（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem quad_of_mid {X : Type*} [MetricSpace X] (hX : HasMid X) (A B C D : X) :
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 := by
  obtain ⟨m, hm⟩ := hX A C
  have hB := hm B
  have hD := hm D
  have ht : dist B D ≤ dist B m + dist D m := dist_triangle_right B D m
  have hs : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ht 2
  rw [dist_comm A B, dist_comm C D]
  nlinarith [sq_nonneg (dist B m - dist D m)]

/-- 内積空間では実際の中点が中点不等式を満たす
（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem inner_hasMid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : HasMid E := by
  intro x y
  refine ⟨(1 / 2 : ℝ) • (x + y), fun z => ?_⟩
  have h := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have h1 : (z - x) + (z - y) = (2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by module
  have h2 : (z - x) - (z - y) = y - x := by abel
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [dist_comm x y]
  simp only [dist_eq_norm]
  nlinarith [h]

/-- 中線定理（`DIMENTION/LatticeRefine.lean` の写し）。 -/
def Para {L : Type*} [AddCommGroup L] (Q : L → ℝ) : Prop :=
  ∀ a c : L, Q (a + c) + Q (a - c) = 2 * Q a + 2 * Q c

section
variable {L : Type*} [AddCommGroup L] {Q : L → ℝ}

theorem Para.zero (hQ : Para Q) : Q 0 = 0 := by
  have := hQ 0 0
  simp only [add_zero, sub_zero] at this
  linarith

theorem Para.neg (hQ : Para Q) (a : L) : Q (-a) = Q a := by
  have := hQ 0 a
  rw [zero_add, zero_sub, hQ.zero] at this
  linarith

theorem Para.double (hQ : Para Q) (a : L) : Q (a + a) = 4 * Q a := by
  have := hQ a a
  rw [sub_self, hQ.zero] at this
  linarith

variable {X : Type*} [MetricSpace X] {f g : L → X}

/-- 格子の点と中点の上界（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem lattice_mid_le (hQ : Para Q) (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (z a : L) :
    dist (f z) (g a) ^ 2 ≤ Q (a - z - z) / 4 := by
  have h := hg a (f z)
  rw [hf, hf, hf, sub_zero, zero_sub, hQ.neg] at h
  have e := hQ (a - z) z
  rw [sub_add_cancel] at e
  linarith

/-- 格子の点と中点の距離（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem lattice_mid (hX : HasMid X) (hQ : Para Q)
    (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (z a : L) :
    dist (f z) (g a) ^ 2 = Q (a - z - z) / 4 := by
  have h1 := lattice_mid_le hQ hf hg z a
  have h2 := lattice_mid_le hQ hf hg (a - z) a
  rw [show a - (a - z) - (a - z) = -(a - z - z) by abel, hQ.neg] at h2
  have h := quad_of_mid hX (f z) (g a) (f (a - z)) (g a)
  rw [hf, dist_self, dist_comm (g a) (f (a - z)), dist_comm (g a) (f z)] at h
  apply le_antisymm <;> linarith

/-- 中点どうしの上界（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem mid_mid_le (hX : HasMid X) (hQ : Para Q)
    (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (a b : L) :
    dist (g a) (g b) ^ 2 ≤ Q (b - a) / 4 := by
  have h := hg a (g b)
  rw [hf, dist_comm (g b) (f 0), dist_comm (g b) (f a), lattice_mid hX hQ hf hg,
    lattice_mid hX hQ hf hg, dist_comm (g b), sub_zero, sub_zero, sub_zero] at h
  have e := hQ (b - a) a
  rw [sub_add_cancel] at e
  linarith

/-- 差が `v + v` の形のときの下界（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem mid_mid_ge_double (hX : HasMid X) (hQ : Para Q)
    (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (a v : L) :
    Q v ≤ dist (g a) (g (a + (v + v))) ^ 2 := by
  have h := quad_of_mid hX (g a) (g (a + (v + v))) (f v) (f 0)
  rw [dist_comm (g a) (f v), dist_comm (g (a + (v + v))) (f 0),
    dist_comm (g (a + (v + v))) (f v), hf, lattice_mid hX hQ hf hg, lattice_mid hX hQ hf hg,
    lattice_mid hX hQ hf hg, lattice_mid hX hQ hf hg, zero_sub, hQ.neg,
    show a + (v + v) - v - v = a by abel, show a - v - v = a - (v + v) by abel] at h
  simp only [sub_zero] at h
  linarith [hQ a (v + v), hQ.double v]

/-- 中点どうしの距離（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem mid_mid (hX : HasMid X) (hQ : Para Q)
    (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p))
    (hg : ∀ a, IsMid (g a) (f 0) (f a)) (a b : L) :
    dist (g a) (g b) ^ 2 = Q (b - a) / 4 := by
  have h1 := mid_mid_le hX hQ hf hg a b
  have h2 := mid_mid_le hX hQ hf hg a (b + ((a - b) + (a - b)))
  have h3 := mid_mid_ge_double hX hQ hf hg b (a - b)
  have h := quad_of_mid hX (g b) (g a) (g (b + ((a - b) + (a - b)))) (g a)
  rw [dist_self, dist_comm (g b) (g a), dist_comm (g (b + ((a - b) + (a - b)))) (g a)] at h
  rw [show b + ((a - b) + (a - b)) - a = -(b - a) by abel, hQ.neg] at h2
  rw [show a - b = -(b - a) by abel, hQ.neg] at h3
  rw [show a - b = -(b - a) by abel] at h h2
  apply le_antisymm <;> linarith

end

/-- 格子全体が二次形式どおりの距離を持てば、中点を足した半分の目の格子も
同じ二次形式の 1/4 どおりの距離を持つ（`DIMENTION/LatticeRefine.lean` の写し）。 -/
theorem refine {X : Type*} [MetricSpace X] (hX : HasMid X) {L : Type*} [AddCommGroup L]
    (Q : L → ℝ) (hQ : Para Q) (f : L → X) (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p)) :
    ∃ g : L → X, (∀ a, g (a + a) = f a) ∧ ∀ a b, dist (g a) (g b) ^ 2 = Q (b - a) / 4 := by
  choose g hg using fun a => hX (f 0) (f a)
  refine ⟨g, fun a => ?_, mid_mid hX hQ hf hg⟩
  apply isMid_unique _ _ _ _ (hg (a + a))
  · rw [hf, hf, zero_sub, sub_zero, hQ.neg, hQ.double]; ring
  · rw [hf, hf, add_sub_cancel_right, sub_zero, hQ.double]; ring

/-! ## つながった細分の列 -/

/-- 細分を繰り返して、段どうしが `g (n + 1) (a + a) = g n a` でつながった列を選ぶ。
`g n a` は座標 `a / 2 ^ n` の点にあたる。 -/
theorem tower {X : Type*} [MetricSpace X] (hX : HasMid X) {L : Type*} [AddCommGroup L]
    (Q : L → ℝ) (hQ : Para Q) (f : L → X) (hf : ∀ p q, dist (f p) (f q) ^ 2 = Q (q - p)) :
    ∃ g : ℕ → L → X, g 0 = f ∧ (∀ n a, g (n + 1) (a + a) = g n a) ∧
      ∀ n a b, dist (g n a) (g n b) ^ 2 = Q (b - a) / 4 ^ n := by
  have step : ∀ (n : ℕ) (g : {g : L → X // ∀ a b, dist (g a) (g b) ^ 2 = Q (b - a) / 4 ^ n}),
      ∃ g' : {g : L → X // ∀ a b, dist (g a) (g b) ^ 2 = Q (b - a) / 4 ^ (n + 1)},
        ∀ a, g'.1 (a + a) = g.1 a := by
    rintro n ⟨g, hd⟩
    have hQ' : Para (fun v => Q v / 4 ^ n) := fun a c => by
      have := hQ a c
      simp only [← add_div, ← mul_div_assoc, this]
    obtain ⟨g', hg', hd'⟩ := refine hX _ hQ' g hd
    exact ⟨⟨g', fun a b => by rw [hd', pow_succ, div_div]⟩, hg'⟩
  choose s hs using step
  let T : ∀ n : ℕ, {g : L → X // ∀ a b, dist (g a) (g b) ^ 2 = Q (b - a) / 4 ^ n} :=
    fun n => Nat.rec ⟨f, fun a b => by simp [hf]⟩ s n
  exact ⟨fun n => (T n).1, rfl, fun n a => hs n (T n) a, fun n => (T n).2⟩

/-! ## 実数の二次形式 -/

section
variable {ι : Type*} [Fintype ι]

/-- 行列 `G` の実数の二次形式。 -/
def QR (G : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, G i j * x i * x j

/-- 整数の座標を実数の座標とみなす。 -/
def cast {ι : Type*} (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)

/-- `QR` は中線定理を満たす。 -/
theorem para_QR (G : ι → ι → ℝ) : Para (QR G) := fun a c => by
  simp only [QR, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- 格子に制限した `QR` も中線定理を満たす。 -/
theorem para_QR_cast (G : ι → ι → ℝ) : Para (fun a : ι → ℤ => QR G (cast a)) := fun a c => by
  have h := para_QR G (cast a) (cast c)
  have h1 : cast (a + c) = cast a + cast c := by ext i; simp [cast]
  have h2 : cast (a - c) = cast a - cast c := by ext i; simp [cast]
  simp only [h1, h2, h]

/-- `QR` は 2 次同次。 -/
theorem QR_smul (G : ι → ι → ℝ) (c : ℝ) (x : ι → ℝ) : QR G (c • x) = c ^ 2 * QR G x := by
  simp only [QR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem continuous_QR (G : ι → ι → ℝ) : Continuous (QR G) := by
  unfold QR
  fun_prop

end

/-! ## 二進の点での近似 -/

/-- `2 ^ n * x` の座標ごとの床。 -/
noncomputable def fl {ι : Type*} (n : ℕ) (x : ι → ℝ) : ι → ℤ := fun i => ⌊(2 : ℝ) ^ n * x i⌋

/-- 段 `n` の格子点 `a` の座標 `a / 2 ^ n`。 -/
noncomputable def pt {ι : Type*} (n : ℕ) (a : ι → ℤ) : ι → ℝ := ((2 : ℝ) ^ n)⁻¹ • cast a

/-- 床で取った二進の点は元の点に近づく。 -/
theorem tendsto_pt_fl {ι : Type*} (x : ι → ℝ) :
    Tendsto (fun n => pt n (fl n x)) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro i
  have h0 : Tendsto (fun n : ℕ => x i - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (x i)) := by
    have h : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using h.const_sub (x i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
    (fun n => ?_) (fun n => ?_)
  all_goals
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    simp only [pt, fl, cast, Pi.smul_apply, smul_eq_mul]
  · have h := (Int.sub_one_lt_floor ((2 : ℝ) ^ n * x i)).le
    calc x i - ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * x i - 1) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hp.le)
  · rw [inv_mul_le_iff₀ hp]
    exact Int.floor_le _

/-! ## 主定理 -/

/-- 完備で `HasMid` の空間の中で格子全体が二次形式どおりの距離を持てば、`ι → ℝ` 全体が
その格子の延長として、二次形式どおりの距離で入る。
`hG` は主張の形をそろえるための仮定で、証明では使わない。 -/
theorem flat_of_lattice {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : HasMid X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i)
    (f : (ι → ℤ) → X) (hf : ∀ p q, dist (f p) (f q) ^ 2 = QR G (cast (q - p))) :
    ∃ F : (ι → ℝ) → X, (∀ a : ι → ℤ, F (cast a) = f a) ∧
      ∀ x y : ι → ℝ, dist (F x) (F y) ^ 2 = QR G (y - x) := by
  have _ := hG
  obtain ⟨g, g0, gs, gd⟩ := tower hX (fun a => QR G (cast a)) (para_QR_cast G) f hf
  -- 段をいくつも上がるときのつながり
  have gk : ∀ k n a, g (n + k) ((2 ^ k : ℤ) • a) = g n a := by
    intro k
    induction k with
    | zero => intro n a; simp
    | succ k ih =>
      intro n a
      rw [← ih n a, ← gs (n + k), ← add_assoc]
      congr 1
      rw [pow_succ, mul_two, add_smul]
  -- 違う段の点どうしの距離も二次形式どおり
  have key : ∀ n m a b, dist (g n a) (g m b) ^ 2 = QR G (pt m b - pt n a) := by
    intro n m a b
    rw [← gk m n a, ← gk n m b, add_comm m n, gd]
    have e : pt m b - pt n a =
        ((2 : ℝ) ^ (n + m))⁻¹ • cast ((2 ^ n : ℤ) • b - (2 ^ m : ℤ) • a) := by
      ext i
      simp only [pt, cast, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [pow_add]
      field_simp
    rw [e, QR_smul, inv_pow, ← pow_mul, mul_comm (n + m) 2, pow_mul]
    norm_num
    ring
  have hQ0 : QR G 0 = 0 := (para_QR G).zero
  have hc : ∀ x, CauchySeq (fun n => g n (fl n x)) := by
    intro x
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 : Tendsto (fun q : ℕ × ℕ => pt q.2 (fl q.2 x) - pt q.1 (fl q.1 x)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq, ← sub_self x]
      exact ((tendsto_pt_fl x).comp tendsto_snd).sub ((tendsto_pt_fl x).comp tendsto_fst)
    have h2 := ((continuous_QR G).tendsto 0).comp h1
    have h3 := (Real.continuous_sqrt.tendsto _).comp h2
    rw [hQ0, Real.sqrt_zero] at h3
    refine h3.congr fun q => ?_
    simp only [Function.comp_apply]
    rw [← key, Real.sqrt_sq dist_nonneg]
  choose F hF using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨F, fun a => ?_, fun x y => ?_⟩
  · have h1 : Tendsto (fun n => dist (g n (fl n (cast a))) (f a) ^ 2) atTop
        (𝓝 (dist (F (cast a)) (f a) ^ 2)) := ((hF (cast a)).dist tendsto_const_nhds).pow 2
    have h2 : Tendsto (fun n => dist (g n (fl n (cast a))) (f a) ^ 2) atTop (𝓝 0) := by
      have h := ((continuous_QR G).tendsto _).comp
        ((tendsto_const_nhds (x := cast a)).sub (tendsto_pt_fl (cast a)))
      rw [sub_self, hQ0] at h
      refine h.congr fun n => ?_
      rw [← g0, key]
      simp [pt]
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique h1 h2))
  · have h1 := ((hF x).dist (hF y)).pow 2
    have h2 := ((continuous_QR G).tendsto _).comp ((tendsto_pt_fl y).sub (tendsto_pt_fl x))
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply]
    rw [key]

/-! ## 証人 -/

/-- 内積空間 `E` の中のベクトルの組 `v` が張る格子は、`G i j = ⟪v i, v j⟫` として
`flat_of_lattice` の仮定（完備性は `E` の仮定）をすべて満たす。 -/
theorem flat_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [Fintype ι] (v : ι → E) :
    let G : ι → ι → ℝ := fun i j => inner ℝ (v i) (v j)
    let f : (ι → ℤ) → E := fun a => ∑ i, (a i : ℝ) • v i
    CompleteSpace E ∧ HasMid E ∧ (∀ i j, G i j = G j i) ∧
      ∀ p q, dist (f p) (f q) ^ 2 = QR G (cast (q - p)) := by
  intro G f
  refine ⟨inferInstance, inner_hasMid E, fun i j => real_inner_comm _ _, fun p q => ?_⟩
  have h : f q - f p = ∑ i, cast (q - p) i • v i := by
    simp [f, cast, sub_smul, Finset.sum_sub_distrib]
  rw [dist_comm, dist_eq_norm, h, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, QR, G]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `EuclideanSpace ℝ ι` での証人。 -/
theorem flat_witness_euclidean {ι : Type*} [Fintype ι] (v : ι → EuclideanSpace ℝ ι) :
    let G : ι → ι → ℝ := fun i j => inner ℝ (v i) (v j)
    let f : (ι → ℤ) → EuclideanSpace ℝ ι := fun a => ∑ i, (a i : ℝ) • v i
    CompleteSpace (EuclideanSpace ℝ ι) ∧ HasMid (EuclideanSpace ℝ ι) ∧
      (∀ i j, G i j = G j i) ∧ ∀ p q, dist (f p) (f q) ^ 2 = QR G (cast (q - p)) :=
  flat_witness v

/-! ## 写し（元：LatticeRigidGram.lean）

この節の定義・補題・`lattice_rigid_gram` は `DIMENTION/LatticeRigidGram.lean` の写し。
`IsMid`・`HasMid`・`Para`・`isMid_unique`・`quad_of_mid` などは、このファイルに既にあるものを使う。 -/

section GramCopy
open Finset

/-- 距離がちょうど半分ずつの点は中点不等式を満たす（写し（元：LatticeRigidGram.lean））。 -/
theorem isMid_of_half {X : Type*} [MetricSpace X] (hX : HasMid X) {m x y : X}
    (h1 : dist m x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m y ^ 2 = dist x y ^ 2 / 4) :
    IsMid m x y := by
  obtain ⟨m₀, h₀⟩ := hX x y
  exact isMid_unique m₀ m x y h₀ h1 h2 ▸ h₀

section abstract_step
variable {L : Type*} [AddCommGroup L] {X : Type*} [MetricSpace X]

/-- 差が `a` の 2 点の距離の二乗が、どこでも `Q a`（写し（元：LatticeRigidGram.lean））。 -/
def Good (f : L → X) (Q : L → ℝ) (a : L) : Prop := ∀ p, dist (f p) (f (p + a)) ^ 2 = Q a

variable {f : L → X} {Q : L → ℝ}

theorem Good.to {a : L} (h : Good f Q a) {x y : L} (hxy : y - x = a) :
    dist (f x) (f y) ^ 2 = Q a := by
  have := h x
  rwa [← hxy, add_sub_cancel, hxy] at this

theorem Good.neg (hQ : Para Q) {a : L} (h : Good f Q a) : Good f Q (-a) := fun p => by
  rw [hQ.neg, dist_comm]
  exact h.to (by abel)

theorem good_zero (hQ : Para Q) : Good f Q 0 := fun p => by simp [hQ.zero]

/-- 直線 `m - r, m, m + r` の中点を使う不等式（写し（元：LatticeRigidGram.lean））。 -/
theorem mid_line (hX : HasMid X) (hQ : Para Q) {r : L} (h1 : Good f Q r) (h2 : Good f Q (r + r))
    (p m : L) : 2 * dist (f p) (f m) ^ 2 + 2 * Q r ≤
      dist (f p) (f (m + r)) ^ 2 + dist (f p) (f (m - r)) ^ 2 := by
  have a1 : dist (f m) (f (m + r)) ^ 2 = Q r := h1 m
  have a2 : dist (f m) (f (m - r)) ^ 2 = Q r := by
    rw [dist_comm]; exact h1.to (by abel)
  have a3 : dist (f (m + r)) (f (m - r)) ^ 2 = 4 * Q r := by
    rw [dist_comm, ← hQ.double]; exact h2.to (by abel)
  have h := isMid_of_half hX (m := f m) (x := f (m + r)) (y := f (m - r))
    (by linarith) (by linarith) (f p)
  linarith

/-- (A) `a - r` と `a - 2r` で正しければ `a` でも正しい（写し（元：LatticeRigidGram.lean））。 -/
theorem step_long (hX : HasMid X) (hQ : Para Q) {a r : L} (h1 : Good f Q r)
    (h2 : Good f Q (r + r)) (b1 : Good f Q (a - r)) (b2 : Good f Q (a - r - r)) :
    Good f Q a := fun p => by
  have lo := mid_line hX hQ h1 h2 p (p + (a - r))
  rw [b1 p, show p + (a - r) + r = p + a by abel,
    show p + (a - r) - r = p + (a - r - r) by abel, b2 p] at lo
  have up := quad_of_mid hX (f p) (f (p + r)) (f (p + a)) (f (p + (a - r)))
  rw [b2.to (show p + (a - r) - (p + r) = a - r - r by abel), h1 p,
    b1.to (show p + a - (p + r) = a - r by abel), dist_comm (f (p + a)),
    h1.to (show p + a - (p + (a - r)) = r by abel), dist_comm (f (p + (a - r))), b1 p] at up
  have e := hQ (a - r) r
  rw [sub_add_cancel] at e
  apply le_antisymm <;> linarith

/-- (B) の上界（写し（元：LatticeRigidGram.lean））。 -/
theorem step_unit_le (hX : HasMid X) (hQ : Para Q) {a c : L} (h1 : Good f Q c)
    (h2 : Good f Q (c + c)) (b1 : Good f Q (a - c)) (b2 : Good f Q (a + c)) (p : L) :
    dist (f p) (f (p + a)) ^ 2 ≤ Q a := by
  have h := mid_line hX hQ h1 h2 (p + a) p
  rw [dist_comm (f (p + a)), dist_comm (f (p + a)), dist_comm (f (p + a)),
    b1.to (show p + a - (p + c) = a - c by abel),
    b2.to (show p + a - (p - c) = a + c by abel)] at h
  linarith [hQ a c]

/-- (B) の下界（写し（元：LatticeRigidGram.lean））。 -/
theorem step_unit_ge (hX : HasMid X) (hQ : Para Q) {a r : L} (h1 : Good f Q r)
    (h2 : Good f Q (r + r)) (b1 : Good f Q (a - r)) (p : L)
    (b2 : dist (f p) (f (p + (a - r - r))) ^ 2 ≤ Q (a - r - r)) :
    Q a ≤ dist (f p) (f (p + a)) ^ 2 := by
  have lo := mid_line hX hQ h1 h2 p (p + (a - r))
  rw [b1 p, show p + (a - r) + r = p + a by abel,
    show p + (a - r) - r = p + (a - r - r) by abel] at lo
  have e := hQ (a - r) r
  rw [sub_add_cancel] at e
  linarith

end abstract_step

section
variable {ι : Type*} [Fintype ι]

/-- Gram 行列 `G` の二次形式。`QR G (cast a)` と同じ式（写し（元：LatticeRigidGram.lean））。 -/
def QG (G : ι → ι → ℝ) (a : ι → ℤ) : ℝ := ∑ i, ∑ j, G i j * (a i : ℝ) * (a j : ℝ)

/-- `QG` は中線定理を満たす（写し（元：LatticeRigidGram.lean））。 -/
theorem para_QG (G : ι → ι → ℝ) : Para (QG G) := fun a c => by
  simp only [QG, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  push_cast
  ring

/-- 0 でない座標の集合（写し（元：LatticeRigidGram.lean））。 -/
def supp (a : ι → ℤ) : Finset ι := univ.filter (fun i => a i ≠ 0)

/-- 座標の絶対値の和（写し（元：LatticeRigidGram.lean））。 -/
def nrm1 (a : ι → ℤ) : ℕ := ∑ i, (a i).natAbs

theorem mem_supp {a : ι → ℤ} {i : ι} : i ∈ supp a ↔ a i ≠ 0 := by simp [supp]

variable [DecidableEq ι]

/-- 基底ベクトル（写し（元：LatticeRigidGram.lean））。 -/
def e (i : ι) : ι → ℤ := Pi.single i 1

theorem QG_e (G : ι → ι → ℝ) (i : ι) : QG G (e i) = G i i := by
  simp [QG, e, Pi.single_apply]

theorem QG_e_add (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i) (i j : ι) :
    QG G (e i + e j) = G i i + G j j + 2 * G i j := by
  simp only [QG, e, Pi.add_apply, Pi.single_apply]
  push_cast
  simp only [mul_add, add_mul, sum_add_distrib]
  simp
  linarith [hG i j]

omit [Fintype ι] in
theorem single_neg_one (i : ι) : (Pi.single i (-1) : ι → ℤ) = -e i := by
  simp [e, Pi.single_neg]

/-- どんな格子でも、基底の辺の長さ、辺がまっすぐ続くこと、基底 2 本ずつの和の長さだけで、
全部の距離が決まる（写し（元：LatticeRigidGram.lean））。 -/
theorem lattice_rigid_gram {X : Type*} [MetricSpace X] (hX : HasMid X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i)
    (f : (ι → ℤ) → X)
    (h1 : ∀ p i, dist (f p) (f (p + e i)) ^ 2 = G i i)
    (h2 : ∀ p i, dist (f p) (f (p + e i + e i)) ^ 2 = 4 * G i i)
    (h3 : ∀ p i j, i ≠ j → dist (f p) (f (p + e i + e j)) ^ 2 = G i i + G j j + 2 * G i j) :
    ∀ p q, dist (f p) (f q) ^ 2 = QG G (q - p) := by
  have hQ := para_QG G
  have g1 : ∀ i, Good f (QG G) (e i) := fun i p => by rw [h1, QG_e]
  have g2 : ∀ i, Good f (QG G) (e i + e i) := fun i p => by
    rw [← add_assoc, h2, hQ.double, QG_e]
  have g3 : ∀ i j, i ≠ j → Good f (QG G) (e i + e j) := fun i j hij p => by
    rw [← add_assoc, h3 p i j hij, QG_e_add G hG]
  -- 差が e_i - e_j の型
  have g4 : ∀ i j, i ≠ j → Good f (QG G) (e i + -e j) := fun i j hij => by
    refine step_long hX hQ (r := -e j) ((g1 j).neg hQ) ?_ ?_ ?_
    · rw [← neg_add]; exact (g2 j).neg hQ
    · rw [add_sub_cancel_right]; exact g1 i
    · rw [add_sub_cancel_right, sub_neg_eq_add]; exact g3 i j hij
  have s1 : ∀ i (d : ℤ), d = 1 ∨ d = -1 → Good f (QG G) (Pi.single i d) := by
    rintro i d (rfl | rfl)
    · exact g1 i
    · rw [single_neg_one]; exact (g1 i).neg hQ
  have s2 : ∀ i (d : ℤ), d = 1 ∨ d = -1 →
      Good f (QG G) (Pi.single i d + Pi.single i d) := by
    rintro i d (rfl | rfl)
    · exact g2 i
    · rw [single_neg_one, ← neg_add]; exact (g2 i).neg hQ
  have s3 : ∀ i j (s t : ℤ), i ≠ j → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      Good f (QG G) (Pi.single i s + Pi.single j t) := by
    rintro i j s t hij (rfl | rfl) (rfl | rfl)
    · exact g3 i j hij
    · rw [single_neg_one]; exact g4 i j hij
    · rw [single_neg_one, add_comm]; exact g4 j i hij.symm
    · rw [single_neg_one, single_neg_one, ← neg_add]; exact (g3 i j hij).neg hQ
  suffices H : ∀ k n : ℕ, ∀ a : ι → ℤ, (supp a).card = k → nrm1 a = n → Good f (QG G) a from
    fun p q => (H _ _ (q - p) rfl rfl).to rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro a hk hn
      by_cases hu : ∀ l, |a l| ≤ 1
      · have unit : ∀ l, a l ≠ 0 → a l = 1 ∨ a l = -1 := fun l hl => by
          have := abs_le.1 (hu l); omega
        have out : ∀ l, l ∉ supp a → a l = 0 := fun l hl => by
          by_contra h; exact hl (mem_supp.2 h)
        by_cases hk2 : 3 ≤ k
        · -- (B) 台の大きさが 3 以上
          have ih : ∀ b : ι → ℤ, (supp b).card < k → Good f (QG G) b :=
            fun b hb => ihk _ hb _ b rfl rfl
          have upper : ∀ b : ι → ℤ, supp b = supp a → ∀ p,
              dist (f p) (f (p + b)) ^ 2 ≤ QG G b := by
            intro b hb p
            obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (show 1 < (supp b).card by rw [hb]; omega)
            have small : ∀ c : ι → ℤ, (∀ l, l ≠ i → l ≠ j → c l = 0) →
                Good f (QG G) c := fun c hc => ih c <| by
              have : supp c ⊆ {i, j} := fun l hl => by
                rw [mem_supp] at hl
                by_contra h
                simp only [mem_insert, mem_singleton, not_or] at h
                exact hl (hc l h.1 h.2)
              have := (card_le_card this).trans card_le_two
              omega
            have drop : ∀ c : ι → ℤ, ∀ s ∈ supp b, c s = 0 → (∀ l, b l = 0 → c l = 0) →
                Good f (QG G) c := fun c s hs h0 hc => ih c <| by
              rw [← hk, ← hb]
              refine card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
              · rw [mem_supp] at hl ⊢; exact fun h => hl (hc l h)
              · exact mem_supp.1 (h hs) h0
            have hi' := mem_supp.1 hi
            have hj' := mem_supp.1 hj
            refine step_unit_le hX hQ (c := Pi.single i (b i) - Pi.single j (b j)) ?_ ?_ ?_ ?_ p
            · exact small _ fun l h h' => by simp [h, h']
            · exact small _ fun l h h' => by simp [h, h']
            · refine drop _ i hi (by simp [hij]) fun l hl => ?_
              have h : l ≠ i := by rintro rfl; exact hi' hl
              have h' : l ≠ j := by rintro rfl; exact hj' hl
              simp [h, h', hl]
            · refine drop _ j hj (by simp [hij.symm]) fun l hl => ?_
              have h : l ≠ i := by rintro rfl; exact hi' hl
              have h' : l ≠ j := by rintro rfl; exact hj' hl
              simp [h, h', hl]
          intro p
          refine le_antisymm (upper a rfl p) ?_
          obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (supp a).card by omega)
          have hs' := mem_supp.1 hs
          refine step_unit_ge hX hQ (r := Pi.single s (a s)) (s1 s _ (unit s hs'))
            (s2 s _ (unit s hs')) (ih _ ?_) p (upper _ ?_ p)
          · rw [← hk]
            refine card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
            · rw [mem_supp] at hl ⊢
              intro h
              have h' : l ≠ s := by rintro rfl; exact hs' h
              exact hl (by simp [h', h])
            · exact mem_supp.1 (h hs) (by simp)
          · ext l
            rw [mem_supp, mem_supp]
            by_cases h : l = s
            · subst h; simp
            · simp [h]
        · -- 台の大きさが 2 以下
          have : (supp a).card = 0 ∨ (supp a).card = 1 ∨ (supp a).card = 2 := by omega
          rcases this with h | h | h
          · have : a = 0 := funext fun l => out l (by simp [card_eq_zero.1 h])
            rw [this]; exact good_zero hQ
          · obtain ⟨i, hi⟩ := card_eq_one.1 h
            have hi' : a i ≠ 0 := mem_supp.1 (by simp [hi])
            have : a = Pi.single i (a i) := funext fun l => by
              by_cases hl : l = i
              · subst hl; simp
              · rw [out l (by simp [hi, hl])]; simp [hl]
            rw [this]; exact s1 i _ (unit i hi')
          · obtain ⟨i, j, hij, hs⟩ := card_eq_two.1 h
            have hi' : a i ≠ 0 := mem_supp.1 (by simp [hs])
            have hj' : a j ≠ 0 := mem_supp.1 (by simp [hs])
            have : a = Pi.single i (a i) + Pi.single j (a j) := funext fun l => by
              by_cases hl : l = i
              · subst hl; simp [hij]
              · by_cases hl' : l = j
                · subst hl'; simp [hl]
                · rw [out l (by simp [hs, hl, hl'])]; simp [hl, hl']
            rw [this]; exact s3 i j _ _ hij (unit i hi') (unit j hj')
      · -- (A) 絶対値が 2 以上の座標がある
        push Not at hu
        obtain ⟨s, hs⟩ := hu
        obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 1 ∧ 2 ≤ a s ∨ d = -1 ∧ a s ≤ -2 := by
          rcases lt_abs.1 hs with h | h
          · exact ⟨1, Or.inl ⟨rfl, by omega⟩⟩
          · exact ⟨-1, Or.inr ⟨rfl, by omega⟩⟩
        have hd1 : d = 1 ∨ d = -1 := by omega
        have ih : ∀ b : ι → ℤ, (∀ l, l ≠ s → b l = a l) → (b s).natAbs < (a s).natAbs →
            Good f (QG G) b := by
          intro b hb hbs
          have hc : (supp b).card ≤ (supp a).card := card_le_card fun l hl => by
            rw [mem_supp] at hl ⊢
            by_cases h : l = s
            · subst h; omega
            · rwa [← hb l h]
          have hN : nrm1 b < nrm1 a := sum_lt_sum (fun l _ => by
            by_cases h : l = s
            · subst h; exact hbs.le
            · rw [hb l h]) ⟨s, mem_univ s, hbs⟩
          rcases hc.lt_or_eq with h | h
          · exact ihk _ (hk ▸ h) _ b rfl rfl
          · exact ihn _ (hn ▸ hN) b (h.trans hk) rfl
        refine step_long hX hQ (r := Pi.single s d) (s1 s d hd1) (s2 s d hd1)
          (ih _ (fun l hl => by simp [hl]) ?_) (ih _ (fun l hl => by simp [hl]) ?_)
        · simp only [Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [Pi.sub_apply, Pi.single_eq_same]; omega

end

end GramCopy

/-! ## 局所の確認だけから平らな空間全体へ -/

/-- 辺の長さ、辺がまっすぐ続くこと、基底 2 本ずつの和の長さだけを確かめれば、
完備で `HasMid` の空間の中に、格子を含む平らな空間全体が二次形式どおりの距離で入る。 -/
theorem flat_of_local {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : HasMid X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i)
    (f : (ι → ℤ) → X)
    (h1 : ∀ p i, dist (f p) (f (p + e i)) ^ 2 = G i i)
    (h2 : ∀ p i, dist (f p) (f (p + e i + e i)) ^ 2 = 4 * G i i)
    (h3 : ∀ p i j, i ≠ j → dist (f p) (f (p + e i + e j)) ^ 2 = G i i + G j j + 2 * G i j) :
    ∃ F : (ι → ℝ) → X, (∀ a : ι → ℤ, F (cast a) = f a) ∧
      ∀ x y : ι → ℝ, dist (F x) (F y) ^ 2 = QR G (y - x) :=
  flat_of_lattice hX G hG f (lattice_rigid_gram hX G hG f h1 h2 h3)

/-- `flat_of_local` の `G` が単位行列の場合（立方格子）。 -/
theorem flat_of_local_cubic {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : HasMid X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤ) → X)
    (h1 : ∀ p i, dist (f p) (f (p + e i)) ^ 2 = 1)
    (h2 : ∀ p i, dist (f p) (f (p + e i + e i)) ^ 2 = 4)
    (h3 : ∀ p i j, i ≠ j → dist (f p) (f (p + e i + e j)) ^ 2 = 2) :
    ∃ F : (ι → ℝ) → X, (∀ a : ι → ℤ, F (cast a) = f a) ∧
      ∀ x y : ι → ℝ, dist (F x) (F y) ^ 2 = ∑ i, (y i - x i) ^ 2 := by
  obtain ⟨F, hF, hd⟩ := flat_of_local hX (fun i j : ι => if i = j then (1 : ℝ) else 0)
    (fun _ _ => if_congr eq_comm rfl rfl) f (fun p i => by simp [h1]) (fun p i => by simp [h2])
    (fun p i j hij => by rw [h3 p i j hij]; norm_num [hij])
  refine ⟨F, hF, fun x y => ?_⟩
  rw [hd]
  simp [QR, sq]

/-- `EuclideanSpace ℝ ι` と標準の格子は `flat_of_local_cubic` の仮定をすべて満たす。 -/
theorem flat_of_local_witness {ι : Type*} [Fintype ι] [DecidableEq ι] :
    let f : (ι → ℤ) → EuclideanSpace ℝ ι := fun a => WithLp.toLp 2 (cast a)
    CompleteSpace (EuclideanSpace ℝ ι) ∧ HasMid (EuclideanSpace ℝ ι) ∧
    (∀ p i, dist (f p) (f (p + e i)) ^ 2 = 1) ∧
    (∀ p i, dist (f p) (f (p + e i + e i)) ^ 2 = 4) ∧
    (∀ p i j, i ≠ j → dist (f p) (f (p + e i + e j)) ^ 2 = 2) := by
  intro f
  let G : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  have key : ∀ p a, dist (f p) (f (p + a)) ^ 2 = QG G a := fun p a => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [f, G, QG, cast, sq]
  refine ⟨inferInstance, inner_hasMid _, fun p i => ?_, fun p i => ?_, fun p i j hij => ?_⟩
  · rw [key, QG_e]; simp [G]
  · rw [add_assoc, key, (para_QG G).double, QG_e]; simp [G]
  · rw [add_assoc, key, QG_e_add G fun _ _ => if_congr eq_comm rfl rfl]
    norm_num [G, hij]

end DIMENTION.LatticeFlat
