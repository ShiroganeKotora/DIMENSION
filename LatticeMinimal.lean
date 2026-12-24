import Mathlib

/-!
# 格子の剛性の確認はこれ以上減らせない

`DIMENTION/LatticeRigidGram.lean` の `lattice_rigid_gram` は、(h1) 基底の辺の長さ、
(h2) 辺がまっすぐ続くこと、(h3) 基底 2 本ずつの和の長さ、から全距離を決める。

* `drop_pair_not_rigid`：(h3) を一組の向き `{i₀, j₀}` だけ外すと決まらない。
* `drop_straight_not_rigid`：(h2) を外すと決まらない。
* `flat_unique`：整数点で一致する平坦な `ι → ℝ` の像は、`HasMid` の空間では一つしかない。
* `flat_unique_needs_mid`：`flat_unique` の `HasMid` は外せない。
-/

namespace DIMENTION.LatticeMinimal

open Finset Filter Topology

/-! ## 写し（`DIMENTION/LatticeRigidGram.lean` から） -/

/-- 中点不等式を満たす点（`LatticeRigidGram.lean` の `IsMid` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある（`LatticeRigidGram.lean` の `HasMid` の写し）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 距離がちょうど半分ずつの点は、中点不等式を満たす点そのもの
（`LatticeRigidGram.lean` の `isMid_unique` の写し）。 -/
theorem isMid_unique {X : Type*} [MetricSpace X] (m m' x y : X) (hm : IsMid m x y)
    (h1 : dist m' x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m' y ^ 2 = dist x y ^ 2 / 4) :
    m = m' := by
  have h := hm m'
  have h0 : dist m' m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm

/-- 内積空間では実際の中点が中点不等式を満たす
（`LatticeRigidGram.lean` の `inner_hasMid` の写し）。 -/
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

/-- 基底ベクトル（`LatticeRigidGram.lean` の `e` の写し）。 -/
def e {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℤ := Pi.single i 1

/-- ベクトルの組 `v` が張る格子の距離（`LatticeRigidGram.lean` の `gram_witness` の証明の写し）。 -/
theorem gram_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) :
    let f : (ι → ℤ) → E := fun a => ∑ i, (a i : ℝ) • v i
    (∀ p i, dist (f p) (f (p + e i)) ^ 2 = inner ℝ (v i) (v i)) ∧
    (∀ p i j, dist (f p) (f (p + e i + e j)) ^ 2 =
      inner ℝ (v i) (v i) + inner ℝ (v j) (v j) + 2 * inner ℝ (v i) (v j)) := by
  intro f
  have hf : ∀ p i, f (p + e i) = f p + v i := fun p i => by
    simp [f, e, add_smul, sum_add_distrib, Pi.single_apply]
  have key : ∀ x y : E, dist x (x + y) ^ 2 = inner ℝ y y := fun x y => by
    rw [dist_self_add_right, real_inner_self_eq_norm_sq]
  refine ⟨fun p i => by rw [hf, key], fun p i j => ?_⟩
  rw [hf, hf, add_assoc, key, real_inner_add_add_self]
  ring

/-! ## 面の対角線を一組外す -/

/-- (h3) を一組の向き `{i₀, j₀}` だけ外すと、その面が傾いた格子が残り、距離は決まらない。 -/
theorem drop_pair_not_rigid : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ j₀ : ι), i₀ ≠ j₀ →
    ∃ (E : Type) (_ : MetricSpace E) (_ : HasMid E) (f : (ι → ℤ) → E),
      (∀ p i, dist (f p) (f (p + e i)) ^ 2 = 1) ∧
      (∀ p i, dist (f p) (f (p + e i + e i)) ^ 2 = 4) ∧
      (∀ p i j, i ≠ j → ¬ (({i, j} : Finset ι) = {i₀, j₀}) →
        dist (f p) (f (p + e i + e j)) ^ 2 = 2) ∧
      dist (f 0) (f (e i₀ + e j₀)) ^ 2 ≠ 2 := by
  intro ι _ _ i₀ j₀ h₀
  let u : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hu : ∀ i j, inner ℝ (u i) (u j) = if i = j then (1 : ℝ) else 0 := fun i j => by
    simp [u, EuclideanSpace.inner_single_left]
  let w : EuclideanSpace ℝ ι := (1 / 2 : ℝ) • u i₀ + (√3 / 2) • u j₀
  let v : ι → EuclideanSpace ℝ ι := fun i => if i = j₀ then w else u i
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hw : ∀ i, i ≠ j₀ → inner ℝ (u i) w = if i = i₀ then (1 / 2 : ℝ) else 0 := fun i hi => by
    simp only [w, inner_add_right, real_inner_smul_right, hu, if_neg hi]
    split_ifs <;> norm_num
  have hww : inner ℝ w w = (1 : ℝ) := by
    simp only [w, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
      hu, if_neg h₀, if_neg h₀.symm, if_true]
    linarith
  have hd : ∀ i, inner ℝ (v i) (v i) = (1 : ℝ) := fun i => by
    by_cases hi : i = j₀
    · simp only [v, if_pos hi, hww]
    · simp only [v, if_neg hi, hu, if_true]
  have ho : ∀ i j, i ≠ j → ¬ (({i, j} : Finset ι) = {i₀, j₀}) →
      inner ℝ (v i) (v j) = (0 : ℝ) := fun i j hij hne => by
    by_cases hi : i = j₀
    · have hj : j ≠ j₀ := fun h => hij (hi.trans h.symm)
      have hj' : j ≠ i₀ := fun h => hne (by rw [hi, h, pair_comm])
      simp only [v, if_pos hi, if_neg hj]
      rw [real_inner_comm, hw j hj, if_neg hj']
    · by_cases hj : j = j₀
      · have hi' : i ≠ i₀ := fun h => hne (by rw [hj, h])
        simp only [v, if_neg hi, if_pos hj]
        rw [hw i hi, if_neg hi']
      · simp only [v, if_neg hi, if_neg hj, hu, if_neg hij]
  have h12 : inner ℝ (v i₀) (v j₀) = (1 / 2 : ℝ) := by
    simp only [v, if_neg h₀, if_true]
    rw [hw i₀ h₀, if_pos rfl]
  obtain ⟨g1, g2⟩ := gram_dist v
  refine ⟨EuclideanSpace ℝ ι, inferInstance, inner_hasMid _,
    fun a => ∑ i, (a i : ℝ) • v i, fun p i => ?_, fun p i => ?_, fun p i j hij hne => ?_, ?_⟩
  · exact (g1 p i).trans (hd i)
  · refine (g2 p i i).trans ?_
    rw [hd]; norm_num
  · refine (g2 p i j).trans ?_
    rw [hd, hd, ho i j hij hne]; norm_num
  · have h := g2 0 i₀ j₀
    rw [zero_add, hd, hd, h12] at h
    intro h'
    have := h.symm.trans h'
    norm_num at this

/-! ## 辺がまっすぐ続くことを外す -/

/-- (h2) を外すと、折り返して往復する格子が残り、距離は決まらない。 -/
theorem drop_straight_not_rigid :
    ∃ (X : Type) (_ : MetricSpace X) (_ : HasMid X) (f : (Fin 1 → ℤ) → X),
      (∀ p i, dist (f p) (f (p + e i)) ^ 2 = 1) ∧ dist (f 0) (f (e 0 + e 0)) ^ 2 ≠ 4 := by
  refine ⟨ℝ, inferInstance, inner_hasMid ℝ, fun a => if Even (a 0) then 0 else 1,
    fun p i => ?_, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    by_cases h : Even (p 0)
    · simp [e, h]
    · simp [e, h, Int.not_even_iff_odd.1 h]
  · simp [e]

/-! ## 平坦な像の一意性 -/

/-- `G` の実係数の二次形式。 -/
def QR {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, G i j * x i * x j

section
variable {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι]

theorem QR_smul (G : ι → ι → ℝ) (c : ℝ) (x : ι → ℝ) : QR G (c • x) = c ^ 2 * QR G x := by
  simp only [QR, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- 半分の点の像は、両端からの距離がちょうど半分。 -/
theorem half_dist {G : ι → ι → ℝ} {F : (ι → ℝ) → X}
    (hF : ∀ x y, dist (F x) (F y) ^ 2 = QR G (y - x)) (x : ι → ℝ) :
    dist (F ((1 / 2 : ℝ) • x)) (F x) ^ 2 = dist (F x) (F 0) ^ 2 / 4 ∧
    dist (F ((1 / 2 : ℝ) • x)) (F 0) ^ 2 = dist (F x) (F 0) ^ 2 / 4 := by
  rw [hF, hF, hF, show x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x by module,
    show 0 - (1 / 2 : ℝ) • x = (-1 / 2 : ℝ) • x by module,
    show 0 - x = (-1 : ℝ) • x by module, QR_smul, QR_smul, QR_smul]
  constructor <;> ring

/-- 点列が `x` に近づけば像も近づく。 -/
theorem tendsto_of_QR {G : ι → ι → ℝ} {F : (ι → ℝ) → X}
    (hF : ∀ x y, dist (F x) (F y) ^ 2 = QR G (y - x)) {s : ℕ → ι → ℝ} {x : ι → ℝ}
    (hs : Tendsto s atTop (𝓝 x)) : Tendsto (fun n => F (s n)) atTop (𝓝 (F x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun y : ι → ℝ => √(QR G (x - y)) := by
    unfold QR; fun_prop
  have h := (hc.tendsto x).comp hs
  have h0 : √(QR G (x - x)) = 0 := by simp [QR]
  rw [h0] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← hF, Real.sqrt_sq dist_nonneg]

/-- `flat_unique` の本体。`G` の対称性と正定値は要らない。 -/
theorem flat_unique_core (hX : HasMid X) (G : ι → ι → ℝ) (F F' : (ι → ℝ) → X)
    (hF : ∀ x y, dist (F x) (F y) ^ 2 = QR G (y - x))
    (hF' : ∀ x y, dist (F' x) (F' y) ^ 2 = QR G (y - x))
    (hagree : ∀ a : ι → ℤ, F (fun i => (a i : ℝ)) = F' (fun i => (a i : ℝ))) : F = F' := by
  have h0 : F 0 = F' 0 := by
    have := hagree 0
    simpa [← Pi.zero_def] using this
  have half : ∀ x, F x = F' x → F ((1 / 2 : ℝ) • x) = F' ((1 / 2 : ℝ) • x) := fun x hx => by
    obtain ⟨m, hm⟩ := hX (F x) (F 0)
    have h := half_dist hF x
    have h' := half_dist hF' x
    rw [← hx, ← h0] at h'
    exact (isMid_unique m _ _ _ hm h.1 h.2).symm.trans (isMid_unique m _ _ _ hm h'.1 h'.2)
  -- 分母が 2 の冪の点で一致する
  have dy : ∀ (n : ℕ) (a : ι → ℤ), F (((1 / 2 : ℝ) ^ n) • fun i => (a i : ℝ)) =
      F' (((1 / 2 : ℝ) ^ n) • fun i => (a i : ℝ)) := by
    intro n a
    induction n with
    | zero => simpa using hagree a
    | succ n ih => rw [pow_succ', mul_smul]; exact half _ ih
  funext x
  have hs : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) • fun i => ((⌊(2 : ℝ) ^ n * x i⌋ : ℤ) : ℝ))
      atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hl : Tendsto (fun n : ℕ => x i - (1 / 2 : ℝ) ^ n) atTop (𝓝 (x i)) := by
      simpa using hp.const_sub (x i)
    have hm : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * x i) = x i := fun n => by
      rw [← mul_assoc, ← mul_pow]; norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · have h := mul_le_mul_of_nonneg_left (Int.sub_one_lt_floor ((2 : ℝ) ^ n * x i)).le
        (show (0 : ℝ) ≤ (1 / 2) ^ n by positivity)
      rw [mul_sub, hm, mul_one] at h
      exact h
    · have h := mul_le_mul_of_nonneg_left (Int.floor_le ((2 : ℝ) ^ n * x i))
        (show (0 : ℝ) ≤ (1 / 2) ^ n by positivity)
      rw [hm] at h
      exact h
  refine tendsto_nhds_unique (tendsto_of_QR hF hs) ?_
  simp only [dy]
  exact tendsto_of_QR hF' hs

end

set_option linter.unusedVariables false in
set_option linter.unusedDecidableInType false in
/-- 整数点で一致する平坦な像は一つしかない。`hX` は外せない（`flat_unique_needs_mid`）。
`hG`・`hpos` は証明では使わない（`flat_unique_core`）。 -/
theorem flat_unique {X : Type*} [MetricSpace X] (hX : HasMid X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ)
    (hG : ∀ i j, G i j = G j i) (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < QR G x)
    (F F' : (ι → ℝ) → X)
    (hF : ∀ x y, dist (F x) (F y) ^ 2 = QR G (y - x))
    (hF' : ∀ x y, dist (F' x) (F' y) ^ 2 = QR G (y - x))
    (hagree : ∀ a : ι → ℤ, F (fun i => (a i : ℝ)) = F' (fun i => (a i : ℝ))) : F = F' :=
  flat_unique_core hX G F F' hF hF' hagree

/-- `flat_unique` から `HasMid` を外した主張は偽。上限距離の平面 `ℝ × ℝ` で、
直線 `t ↦ (t, 0)` と波線 `t ↦ (t, sin (π t) / π)` はどちらも等長で、整数点で一致する。 -/
theorem flat_unique_needs_mid :
    ∃ (X : Type) (_ : MetricSpace X) (G : Fin 1 → Fin 1 → ℝ) (F F' : (Fin 1 → ℝ) → X),
      (∀ i j, G i j = G j i) ∧ (∀ x : Fin 1 → ℝ, x ≠ 0 → 0 < QR G x) ∧
      (∀ x y, dist (F x) (F y) ^ 2 = QR G (y - x)) ∧
      (∀ x y, dist (F' x) (F' y) ^ 2 = QR G (y - x)) ∧
      (∀ a : Fin 1 → ℤ, F (fun i => (a i : ℝ)) = F' (fun i => (a i : ℝ))) ∧ F ≠ F' := by
  have hQ : ∀ x : Fin 1 → ℝ, QR (fun _ _ => 1) x = x 0 ^ 2 := fun x => by
    simp [QR]; ring
  have hsin : ∀ s t : ℝ, |Real.sin s - Real.sin t| ≤ |s - t| := fun s t => by
    have h1 : |Real.sin ((s - t) / 2)| ≤ |(s - t) / 2| := Real.abs_sin_le_abs
    have h2 := Real.abs_cos_le_one ((s + t) / 2)
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
    rw [abs_div, abs_two] at h1
    nlinarith [abs_nonneg (Real.sin ((s - t) / 2)), abs_nonneg (Real.cos ((s + t) / 2))]
  refine ⟨ℝ × ℝ, inferInstance, fun _ _ => 1, fun x => (x 0, 0),
    fun x => (x 0, Real.sin (Real.pi * x 0) / Real.pi), fun _ _ => rfl, fun x hx => ?_,
    fun x y => ?_, fun x y => ?_, fun a => ?_, fun h => ?_⟩
  · rw [hQ]
    have : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
    positivity
  · rw [hQ, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sq_abs, Pi.sub_apply]
    ring
  · have hle : dist (Real.sin (Real.pi * x 0) / Real.pi) (Real.sin (Real.pi * y 0) / Real.pi) ≤
        dist (x 0) (y 0) := by
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos Real.pi_pos,
        div_le_iff₀ Real.pi_pos]
      refine (hsin _ _).trans_eq ?_
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, mul_comm]
    rw [hQ, Prod.dist_eq, max_eq_left hle, Real.dist_eq, sq_abs, Pi.sub_apply]
    ring
  · simp [mul_comm Real.pi, Real.sin_int_mul_pi]
  · have h1 := congrArg Prod.snd (congrFun h (fun _ => 1 / 2))
    have h2 : Real.sin (Real.pi * (1 / 2)) = 1 := by
      rw [mul_one_div, Real.sin_pi_div_two]
    simp only [h2] at h1
    exact (one_div_pos.2 Real.pi_pos).ne h1

end DIMENTION.LatticeMinimal
