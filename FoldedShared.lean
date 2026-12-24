import Mathlib

/-!
# FoldedShared

足の本数が任意（有限）の星 2 つの ℓ2 積 `SS ι κ` の全体の上に、仮定の束 `Shared dist δ` を満たす
`δ`（`starδ`）を作る（`shared_starδ`）。畳まれた立方体の 8 頂点（`shared_fold`）はその制限。

## 定義
足 `i` に向き `φ i` を割り当て、足 `i`・半径 `r` の点に行列式 1 の 2 次の正定値行列 `P (φ i) (t r)` を付ける。
点 `x = ((i, r), (j, s))` には `W x = P (φ i) (t cos θ r) ⊗ P (ψ j) (t sin θ s)`（4 次）を付け、
`δ S = lim_t (1/t) ∫₀^{π/2} ½ log det (Σ_{x ∈ S} W x) dθ`。
極限は `t = 1, 2, 3, …` を超フィルター `hyperfilter ℕ` に沿って取る（普通の極限の存在は示していない）。

## 証明の筋
* (S2)：正定値行列の `det (R+Q+P) det R ≤ det (R+P) det (R+Q)`（`det_submod`）。
* (S3)：`det (P₁⊗Q₁ + P₂⊗Q₂) = (T + U)²`（`det_pair`）と `∫₀^{π/2} max (p cos θ) (q sin θ) = √(p²+q²)`。
* (S4)：各方向の距離 `max (cos θ τ₁) (sin θ τ₂)` では 3 点に真ん中の点があり（`exists_median`）、そこへ貼る。

どの `Shared` でも先端 3 点の値は `2√2·h` 以下（`tips_le`）、よって `ω ≥ 3/√2`（`omega_star_star`）。
-/

set_option linter.unusedSectionVars false

namespace DIMENTION.FoldedShared

open Real Finset

/-! ## 写し（元：BookShared.lean） -/

/-- 写し（元：BookShared.lean）。 -/
structure Shared {X : Type*} [DecidableEq X] (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

/-- 写し（元：BookShared.lean）。 -/
theorem int_abs_cos (t : ℝ) : ∫ θ in t..(t + π), |cos θ| = 2 := by
  have hp : Function.Periodic (fun θ => |cos θ|) π := fun θ => by simp [cos_add_pi]
  have hpi := pi_pos
  rw [hp.intervalIntegral_add_eq t (-(π / 2)), show -(π / 2) + π = π / 2 by ring,
    intervalIntegral.integral_congr (g := cos)]
  · rw [integral_cos, sin_neg, sin_pi_div_two]; norm_num
  · intro θ hθ
    rw [Set.uIcc_of_le (by linarith)] at hθ
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc hθ)

/-- 写し（元：BookShared.lean）。 -/
theorem int_abs (a b : ℝ) :
    ∫ θ in (0 : ℝ)..π, |a * cos θ + b * sin θ| = 2 * √(a ^ 2 + b ^ 2) := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hn : ‖z‖ = √(a ^ 2 + b ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]
  have h0 : ‖z‖ * cos z.arg = a := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = b := Complex.norm_mul_sin_arg z
  have h : ∀ θ, |a * cos θ + b * sin θ| = ‖z‖ * |cos (θ - z.arg)| := by
    intro θ
    rw [← abs_norm z, ← abs_mul, cos_sub]
    congr 1
    linear_combination (-cos θ) * h0 - sin θ * h1
  simp only [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun θ => |cos θ|),
    show π - z.arg = (0 - z.arg) + π by ring, int_abs_cos, hn]
  ring

/-- 写し（元：BookShared.lean）。 -/
theorem max_half (p q : ℝ) : max p q = (p + q) / 2 + |p - q| / 2 := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- 写し（元：BookShared.lean）。 -/
theorem int_quarter (p q : ℝ) :
    ∫ θ in (0 : ℝ)..(π / 2), (|p * cos θ + q * sin θ| + |p * cos θ - q * sin θ|) =
      2 * √(p ^ 2 + q ^ 2) := by
  have hc : Continuous fun θ => |p * cos θ + q * sin θ| := by fun_prop
  have hc' : Continuous fun θ => |p * cos θ - q * sin θ| := by fun_prop
  have h1 : ∫ θ in (0 : ℝ)..(π / 2), |p * cos θ - q * sin θ| =
      ∫ θ in (π / 2)..π, |p * cos θ + q * sin θ| := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun θ => |p * cos θ + q * sin θ|) π
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [cos_pi_sub, sin_pi_sub]
    rw [← abs_neg]
    congr 1
    ring
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _), h1,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), int_abs]


/-! ## 行列式の劣モジュラ性 -/

section Det

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- 階数 1 を足したときの行列式。 -/
theorem det_rank_one {R : Matrix n n ℝ} (hR : R.PosDef) (v : n → ℝ) :
    (R + vecMulVec v v).det = R.det * (1 + v ⬝ᵥ (R⁻¹ *ᵥ v)) := by
  have h := det_add_replicateCol_mul_replicateRow (ι := Unit)
    (A := R) ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit) v v
  rw [← vecMulVec_eq] at h
  rw [h]
  congr 1
  rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc]
  rfl

theorem rank_nonneg {R : Matrix n n ℝ} (hR : R.PosDef) (v : n → ℝ) : 0 ≤ v ⬝ᵥ (R⁻¹ *ᵥ v) := by
  simpa using hR.inv.posSemidef.dotProduct_mulVec_nonneg v

theorem psd_rank_one (v : n → ℝ) : (vecMulVec v v).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star v

/-- 逆行列の二次形式は、行列を大きくすると小さくなる。 -/
theorem inv_anti {R Q : Matrix n n ℝ} (hR : R.PosDef) (hQ : Q.PosSemidef) (v : n → ℝ) :
    v ⬝ᵥ ((R + Q)⁻¹ *ᵥ v) ≤ v ⬝ᵥ (R⁻¹ *ᵥ v) := by
  have hRQ : (R + Q).PosDef := hR.add_posSemidef hQ
  set x := (R + Q)⁻¹ *ᵥ v with hx
  set y := R⁻¹ *ᵥ v with hy
  have e1 : (R + Q) *ᵥ x = v := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRQ.isUnit),
      one_mulVec]
  have e2 : R *ᵥ y = v := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit),
      one_mulVec]
  have h1 : 0 ≤ (x - y) ⬝ᵥ (R *ᵥ (x - y)) := by
    simpa using hR.posSemidef.dotProduct_mulVec_nonneg (x - y)
  have h2 : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by simpa using hQ.dotProduct_mulVec_nonneg x
  have h3 : x ⬝ᵥ (R *ᵥ x) + x ⬝ᵥ (Q *ᵥ x) = v ⬝ᵥ x := by
    rw [← dotProduct_add, ← add_mulVec, e1, dotProduct_comm]
  have hs : y ⬝ᵥ (R *ᵥ x) = v ⬝ᵥ x := by
    have ht : R.IsSymm := by simpa using hR.isHermitian
    rw [dotProduct_mulVec, ← mulVec_transpose, ht.eq, e2]
  rw [mulVec_sub, e2, sub_dotProduct, dotProduct_sub, dotProduct_sub, hs, dotProduct_comm x v,
    dotProduct_comm y v] at h1
  linarith

theorem det_step {R Q : Matrix n n ℝ} (hR : R.PosDef) (hQ : Q.PosSemidef) (v : n → ℝ) :
    (R + Q + vecMulVec v v).det * R.det ≤ (R + vecMulVec v v).det * (R + Q).det := by
  have hRQ : (R + Q).PosDef := hR.add_posSemidef hQ
  rw [det_rank_one hRQ, det_rank_one hR]
  have h := mul_le_mul_of_nonneg_left (inv_anti hR hQ v) (mul_pos hRQ.det_pos hR.det_pos).le
  linarith

open scoped MatrixOrder in
/-- 半正定値行列は階数 1 の和。 -/
theorem psd_sum {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    ∃ B : Matrix n n ℝ, P = ∑ k, vecMulVec (B k) (B k) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  refine ⟨B, ?_⟩
  rw [hB]
  ext i j
  simp [Matrix.mul_apply, star_eq_conjTranspose, Matrix.sum_apply, vecMulVec_apply]

/-- `log det` の劣モジュラ性の核。 -/
theorem det_submod {R Q P : Matrix n n ℝ} (hR : R.PosDef) (hQ : Q.PosSemidef)
    (hP : P.PosSemidef) : (R + Q + P).det * R.det ≤ (R + P).det * (R + Q).det := by
  obtain ⟨B, rfl⟩ := psd_sum hP
  suffices h : ∀ s : Finset n, (R + Q + ∑ k ∈ s, vecMulVec (B k) (B k)).det * R.det ≤
      (R + ∑ k ∈ s, vecMulVec (B k) (B k)).det * (R + Q).det from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [mul_comm]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    set Z := ∑ k ∈ s, vecMulVec (B k) (B k) with hZ
    have hZp : Z.PosSemidef := posSemidef_sum _ fun k _ => psd_rank_one (B k)
    have hRZ : (R + Z).PosDef := hR.add_posSemidef hZp
    have h1 := det_step hRZ hQ (B k)
    rw [show R + Z + Q = R + Q + Z by abel] at h1
    rw [show R + Q + (vecMulVec (B k) (B k) + Z) = R + Q + Z + vecMulVec (B k) (B k) by abel,
      show R + (vecMulVec (B k) (B k) + Z) = R + Z + vecMulVec (B k) (B k) by abel]
    have hy : 0 < (R + Z + vecMulVec (B k) (B k)).det :=
      (hRZ.add_posSemidef (psd_rank_one _)).det_pos
    refine le_of_mul_le_mul_right ?_ hRZ.det_pos
    have a1 := mul_le_mul_of_nonneg_right h1 hR.det_pos.le
    have a2 := mul_le_mul_of_nonneg_left ih hy.le
    linarith

theorem det_mono {R Q : Matrix n n ℝ} (hR : R.PosDef) (hQ : Q.PosSemidef) :
    R.det ≤ (R + Q).det := by
  obtain ⟨B, rfl⟩ := psd_sum hQ
  suffices h : ∀ s : Finset n, R.det ≤ (R + ∑ k ∈ s, vecMulVec (B k) (B k)).det from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, add_comm (vecMulVec _ _), ← add_assoc]
    have hRZ : (R + ∑ k ∈ s, vecMulVec (B k) (B k)).PosDef :=
      hR.add_posSemidef (posSemidef_sum _ fun k _ => psd_rank_one (B k))
    rw [det_rank_one hRZ]
    nlinarith [mul_nonneg hRZ.det_pos.le (rank_nonneg hRZ (B k))]

/-! ## 行列の族から作る集合関数 -/

variable {Y : Type*}

/-- `½ log det Σ_{x ∈ S} W x`。 -/
noncomputable def F (W : Y → Matrix n n ℝ) (S : Finset Y) : ℝ := 1 / 2 * log (∑ x ∈ S, W x).det

variable {W : Y → Matrix n n ℝ}

theorem sum_pd (hW : ∀ x, (W x).PosDef) {S : Finset Y} (hS : S.Nonempty) :
    (∑ x ∈ S, W x).PosDef := by
  classical
  obtain ⟨x, hx⟩ := hS
  rw [← Finset.add_sum_erase _ _ hx]
  exact (hW x).add_posSemidef (posSemidef_sum _ fun k _ => (hW k).posSemidef)

variable [DecidableEq Y]

theorem F_mono_ne (hW : ∀ x, (W x).PosDef) {S T : Finset Y} (hS : S.Nonempty) (h : S ⊆ T) :
    F W S ≤ F W T := by
  unfold F
  have h1 := det_mono (sum_pd hW hS) (posSemidef_sum (T \ S) fun k _ => (hW k).posSemidef)
  rw [add_comm, Finset.sum_sdiff h] at h1
  have := log_le_log (sum_pd hW hS).det_pos h1
  linarith

theorem F_single (h1 : ∀ x, (W x).det = 1) (x : Y) : F W {x} = 0 := by simp [F, h1]

theorem F_empty_nonneg [Nonempty n] : F W ∅ = 0 := by simp [F, det_zero]

theorem F_nonneg (hW : ∀ x, (W x).PosDef) (h1 : ∀ x, (W x).det = 1) {S : Finset Y}
    (hS : S.Nonempty) : 0 ≤ F W S := by
  obtain ⟨x, hx⟩ := hS
  rw [← F_single h1 x]
  exact F_mono_ne hW ⟨x, by simp⟩ (by simpa using hx)

theorem F_submod (hW : ∀ x, (W x).PosDef) {A B : Finset Y} (h : (A ∩ B).Nonempty) :
    F W (A ∪ B) + F W (A ∩ B) ≤ F W A + F W B := by
  have hA : A.Nonempty := h.mono Finset.inter_subset_left
  have hB : B.Nonempty := h.mono Finset.inter_subset_right
  have hs := det_submod (sum_pd hW h)
    (posSemidef_sum (B \ A) fun k _ => (hW k).posSemidef)
    (posSemidef_sum (A \ B) fun k _ => (hW k).posSemidef)
  have eB : ∑ x ∈ A ∩ B, W x + ∑ x ∈ B \ A, W x = ∑ x ∈ B, W x := by
    rw [Finset.inter_comm]; exact Finset.sum_inter_add_sum_sdiff B A W
  have eA : ∑ x ∈ A ∩ B, W x + ∑ x ∈ A \ B, W x = ∑ x ∈ A, W x :=
    Finset.sum_inter_add_sum_sdiff A B W
  have eU : ∑ x ∈ B, W x + ∑ x ∈ A \ B, W x = ∑ x ∈ A ∪ B, W x := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
      Finset.union_comm]
  rw [eB, eA, eU] at hs
  have pU := (sum_pd hW (hA.mono Finset.subset_union_left : (A ∪ B).Nonempty)).det_pos
  have pI := (sum_pd hW h).det_pos
  have hl := log_le_log (mul_pos pU pI) hs
  rw [log_mul pU.ne' pI.ne', log_mul (sum_pd hW hA).det_pos.ne' (sum_pd hW hB).det_pos.ne'] at hl
  unfold F
  linarith

/-- 1 点 `m` へ星状に貼る上界。`m` は `S` に入っていなくてよい。 -/
theorem F_star (hW : ∀ x, (W x).PosDef) (h1 : ∀ x, (W x).det = 1) (m : Y) (S : Finset Y) :
    F W (insert m S) ≤ ∑ x ∈ S, F W {x, m} := by
  induction S using Finset.induction_on with
  | empty => simp [F_single h1]
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    have hm : m ∈ ({x, m} : Finset Y) ∩ insert m S := by simp
    have h := F_submod hW ⟨m, hm⟩
    have h0 := F_nonneg hW h1 ⟨m, hm⟩
    have e : ({x, m} : Finset Y) ∪ insert m S = insert m (insert x S) := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e] at h
    linarith

end Det

/-! ## 星の点に付ける 2 次の正定値行列 -/

section Mat

open Matrix
open scoped Kronecker

/-- 向き `v`・長さ `u` の 2 次の正定値行列（行列式 1）。双曲平面の中で中心から向き `v` へ `u` 進んだ点。 -/
noncomputable def P (v u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![exp u * cos v ^ 2 + exp (-u) * sin v ^ 2, (exp u - exp (-u)) * (cos v * sin v);
     (exp u - exp (-u)) * (cos v * sin v), exp u * sin v ^ 2 + exp (-u) * cos v ^ 2]

theorem P_det (v u : ℝ) : (P v u).det = 1 := by
  have h1 : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have h2 := cos_sq_add_sin_sq v
  rw [P, det_fin_two_of]
  have : (exp u * cos v ^ 2 + exp (-u) * sin v ^ 2) * (exp u * sin v ^ 2 + exp (-u) * cos v ^ 2) -
      (exp u - exp (-u)) * (cos v * sin v) * ((exp u - exp (-u)) * (cos v * sin v)) =
      (exp u * exp (-u)) * (cos v ^ 2 + sin v ^ 2) ^ 2 := by ring
  rw [this, h1, h2]; norm_num

theorem P_pd (v u : ℝ) : (P v u).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  · have e : star x ⬝ᵥ (P v u *ᵥ x) = exp u * (cos v * x 0 + sin v * x 1) ^ 2 +
        exp (-u) * (cos v * x 1 - sin v * x 0) ^ 2 := by
      simp [P, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [e]
    have h2 := cos_sq_add_sin_sq v
    have hx2 : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra h
      have a : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have b : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (by ext i; fin_cases i <;> simp [a, b])
    have hs : (cos v * x 0 + sin v * x 1) ^ 2 + (cos v * x 1 - sin v * x 0) ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 := by linear_combination (x 0 ^ 2 + x 1 ^ 2) * h2
    have p1 := exp_pos u
    have p2 := exp_pos (-u)
    rcases (sq_nonneg (cos v * x 0 + sin v * x 1)).eq_or_lt with h | h
    · have : 0 < (cos v * x 1 - sin v * x 0) ^ 2 := by linarith
      nlinarith [mul_pos p2 this]
    · nlinarith [mul_pos p1 h, mul_nonneg p2.le (sq_nonneg (cos v * x 1 - sin v * x 0))]

/-- 2 点の行列の「混合の跡」。 -/
noncomputable def tr2 (v u v' u' : ℝ) : ℝ :=
  cos (v - v') ^ 2 * (exp (u - u') + exp (u' - u)) +
    sin (v - v') ^ 2 * (exp (u + u') + exp (-(u + u')))

theorem det_pair_aux (a b c p q r a' b' c' p' q' r' : ℝ) :
    (!![a, b; b, c] ⊗ₖ !![p, q; q, r] + !![a', b'; b', c'] ⊗ₖ !![p', q'; q', r']).det =
      ((a * c - b ^ 2) * (p * r - q ^ 2) - (a' * c' - b' ^ 2) * (p' * r' - q' ^ 2)) ^ 2 +
      (a * c' + c * a' - 2 * b * b') * (p * r' + r * p' - 2 * q * q') *
        ((a * c - b ^ 2) * (p * r - q ^ 2) + (a' * c' - b' ^ 2) * (p' * r' - q' ^ 2)) +
      (a * c' + c * a' - 2 * b * b') ^ 2 * ((p * r - q ^ 2) * (p' * r' - q' ^ 2)) +
      (p * r' + r * p' - 2 * q * q') ^ 2 * ((a * c - b ^ 2) * (a' * c' - b' ^ 2)) -
      0 := by
  rw [← det_submatrix_equiv_self finProdFinEquiv.symm]
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, finProdFinEquiv, Fin.divNat, Fin.modNat]
  ring

theorem det_pair (v u w z v' u' w' z' : ℝ) :
    (P v u ⊗ₖ P w z + P v' u' ⊗ₖ P w' z').det = (tr2 v u v' u' + tr2 w z w' z') ^ 2 := by
  have d : ∀ v u : ℝ, (exp u * cos v ^ 2 + exp (-u) * sin v ^ 2) *
      (exp u * sin v ^ 2 + exp (-u) * cos v ^ 2) - ((exp u - exp (-u)) * (cos v * sin v)) ^ 2 = 1 := by
    intro v u
    have := P_det v u
    rw [P, det_fin_two_of] at this
    linarith
  have t : ∀ v u v' u' : ℝ, (exp u * cos v ^ 2 + exp (-u) * sin v ^ 2) *
      (exp u' * sin v' ^ 2 + exp (-u') * cos v' ^ 2) +
      (exp u * sin v ^ 2 + exp (-u) * cos v ^ 2) *
        (exp u' * cos v' ^ 2 + exp (-u') * sin v' ^ 2) -
      2 * ((exp u - exp (-u)) * (cos v * sin v)) * ((exp u' - exp (-u')) * (cos v' * sin v')) =
      tr2 v u v' u' := by
    intro v u v' u'
    unfold tr2
    rw [show -(u + u') = -u + -u' by ring, show u - u' = u + -u' by ring,
      show u' - u = u' + -u by ring, exp_add, exp_add, exp_add, exp_add, cos_sub, sin_sub]
    ring
  unfold P
  rw [det_pair_aux, d, d, d, d, t, t]
  ring

theorem tr2_le {v u v' u' m : ℝ} (h1 : u - u' ≤ m) (h2 : u' - u ≤ m) (h0 : 0 ≤ u + u')
    (h3 : u + u' ≤ m ∨ sin (v - v') = 0) : tr2 v u v' u' ≤ 2 * exp m := by
  unfold tr2
  have e1 := exp_le_exp.mpr h1
  have e2 := exp_le_exp.mpr h2
  have hs := cos_sq_add_sin_sq (v - v')
  rcases h3 with h3 | h3
  · have e3 := exp_le_exp.mpr h3
    have e4 : exp (-(u + u')) ≤ exp m := exp_le_exp.mpr (by linarith)
    calc _ ≤ cos (v - v') ^ 2 * (2 * exp m) + sin (v - v') ^ 2 * (2 * exp m) := by
          gcongr <;> linarith
      _ = 2 * exp m := by rw [← add_mul, hs, one_mul]
  · rw [h3] at hs ⊢
    rw [show cos (v - v') ^ 2 = 1 by linarith]
    linarith

theorem tr2_nonneg (v u v' u' : ℝ) : 0 ≤ tr2 v u v' u' := by unfold tr2; positivity

theorem tr2_ge_same (v u u' : ℝ) : exp |u - u'| ≤ tr2 v u v u' := by
  unfold tr2
  rw [sub_self, cos_zero, sin_zero]
  have p1 := exp_pos (u - u')
  have p2 := exp_pos (u' - u)
  rcases abs_cases (u - u') with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith
  · rw [neg_sub]; linarith

theorem tr2_ge_diff {v u v' u' c : ℝ} (h : c ≤ sin (v - v') ^ 2) :
    c * exp (u + u') ≤ tr2 v u v' u' := by
  unfold tr2
  have h1 : 0 ≤ cos (v - v') ^ 2 * (exp (u - u') + exp (u' - u)) := by positivity
  have h2 := mul_le_mul_of_nonneg_right h (exp_pos (u + u')).le
  have h3 : 0 ≤ sin (v - v') ^ 2 * exp (-(u + u')) := by positivity
  linarith

/-- 有限個の足に、互いに平行でない向きを割り当てる。 -/
theorem exists_dir (ι : Type) [Finite ι] :
    ∃ φ : ι → ℝ, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i j, i ≠ j → c ≤ sin (φ i - φ j) ^ 2 := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let φ : ι → ℝ := fun i => (e i : ℝ) / N
  have hφ : ∀ i j, i ≠ j → 0 < sin (φ i - φ j) ^ 2 := by
    intro i j hij
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt (e i).2
    have a1 : φ i < 1 := by rw [div_lt_one hN]; exact_mod_cast (e i).2
    have a2 : φ j < 1 := by rw [div_lt_one hN]; exact_mod_cast (e j).2
    have b1 : 0 ≤ φ i := by positivity
    have b2 : 0 ≤ φ j := by positivity
    have hne : φ i ≠ φ j := by
      intro h
      rw [div_left_inj' hN.ne'] at h
      exact hij (e.injective (Fin.ext (by exact_mod_cast h)))
    have := pi_gt_three
    have hs : sin (φ i - φ j) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
      · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    positivity
  obtain ⟨c, hc, h⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ p : {p : ι × ι // p.1 ≠ p.2}, c ≤ sin (φ p.1.1 - φ p.1.2) ^ 2 := by
    rcases isEmpty_or_nonempty {p : ι × ι // p.1 ≠ p.2} with h | h
    · exact ⟨1, one_pos, fun p => (h.false p).elim⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min
        fun p : {p : ι × ι // p.1 ≠ p.2} => sin (φ p.1.1 - φ p.1.2) ^ 2
      exact ⟨_, hφ _ _ p.2, hp⟩
  exact ⟨φ, min c 1, lt_min hc one_pos, min_le_right _ _, fun i j hij =>
    (min_le_left _ _).trans (h ⟨(i, j), hij⟩)⟩

end Mat

/-! ## 星の点の座標（足, 半径）と木の距離 -/

section Tree

variable {ι : Type} [DecidableEq ι]

/-- 座標（足, 半径）で書いた星の距離。 -/
noncomputable def τ (a b : ι × NNReal) : ℝ :=
  if a.1 = b.1 then |(a.2 : ℝ) - b.2| else (a.2 : ℝ) + b.2

theorem τ_nonneg (a b : ι × NNReal) : 0 ≤ τ a b := by unfold τ; split_ifs <;> positivity

theorem τ_self (a : ι × NNReal) : τ a a = 0 := by simp [τ]

theorem τ_comm (a b : ι × NNReal) : τ a b = τ b a := by
  unfold τ
  by_cases h : a.1 = b.1
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (Ne.symm h), add_comm]

theorem τ_ge (a b : ι × NNReal) : (a.2 : ℝ) - b.2 ≤ τ a b ∧ (b.2 : ℝ) - a.2 ≤ τ a b := by
  have ha := a.2.2
  have hb := b.2.2
  unfold τ
  split_ifs
  · exact ⟨le_abs_self _, by rw [abs_sub_comm]; exact le_abs_self _⟩
  · constructor <;> linarith [a.2.coe_nonneg, b.2.coe_nonneg]

theorem τ_le_add (a b : ι × NNReal) : τ a b ≤ a.2 + b.2 := by
  have ha := a.2.coe_nonneg
  have hb := b.2.coe_nonneg
  unfold τ
  split_ifs
  · rw [abs_le]; constructor <;> linarith
  · exact le_rfl

theorem τ_tri (a b c : ι × NNReal) : τ a c ≤ τ a b + τ b c := by
  have ha := a.2.coe_nonneg
  have hb := b.2.coe_nonneg
  have hc := c.2.coe_nonneg
  obtain ⟨h1, h2⟩ := τ_ge a b
  obtain ⟨h3, h4⟩ := τ_ge b c
  by_cases hac : a.1 = c.1
  · rw [show τ a c = |(a.2 : ℝ) - c.2| by rw [τ, if_pos hac], abs_le]
    constructor <;> linarith
  · by_cases hab : a.1 = b.1
    · have e : τ b c = b.2 + c.2 := by rw [τ, if_neg (fun h => hac (hab.trans h))]
      have := τ_le_add a c
      linarith
    · have e : τ a b = a.2 + b.2 := by rw [τ, if_neg hab]
      have := τ_le_add a c
      linarith

/-- 星の中の 3 つの球は、2 つずつ交わるだけの半径があれば共通点を持つ。 -/
theorem ball_common {k : ℝ} (hk : 0 ≤ k) (p : Fin 3 → ι × NNReal) (ρ : Fin 3 → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (h : ∀ i j, k * τ (p i) (p j) ≤ ρ i + ρ j) :
    ∃ m : ι × NNReal, ∀ i, k * τ (p i) m ≤ ρ i := by
  rcases hk.eq_or_lt with rfl | hk
  · exact ⟨p 0, fun i => by rw [zero_mul]; exact hρ i⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ((p i).2 : ℝ) - ρ i / k
  have hdiv : ∀ i, ρ i / k * k = ρ i := fun i => div_mul_cancel₀ _ hk.ne'
  have hτ : ∀ j, τ (p i) (p j) ≤ ρ i / k + ρ j / k := fun j => by
    rw [← add_div, le_div_iff₀ hk, mul_comm]; exact h i j
  have hρk : ∀ i, 0 ≤ ρ i / k := fun i => div_nonneg (hρ i) hk.le
  suffices hs : ∃ m : ι × NNReal, ∀ j, τ (p j) m ≤ ρ j / k by
    obtain ⟨m, hm⟩ := hs
    refine ⟨m, fun j => ?_⟩
    have := mul_le_mul_of_nonneg_left (hm j) hk.le
    rwa [mul_comm k (ρ j / k), hdiv] at this
  rcases le_total (((p i).2 : ℝ) - ρ i / k) 0 with h0 | h0
  · refine ⟨((p i).1, 0), fun j => ?_⟩
    have := τ_le_add (p j) ((p i).1, 0)
    have hj := hi j
    simp only [NNReal.coe_zero] at this
    linarith
  · obtain ⟨w, hw⟩ : ∃ w : NNReal, (w : ℝ) = (p i).2 - ρ i / k := ⟨⟨_, h0⟩, rfl⟩
    refine ⟨((p i).1, w), fun j => ?_⟩
    have hj := hi j
    have h1 := hτ j
    have hi' := hρk i
    unfold τ at h1 ⊢
    simp only [hw]
    by_cases hij : (p i).1 = (p j).1
    · rw [if_pos hij, abs_le] at h1
      rw [if_pos hij.symm, abs_le]
      constructor <;> linarith
    · rw [if_neg hij] at h1
      rw [if_neg (Ne.symm hij)]
      linarith

end Tree

/-! ## 方向 `θ`・尺度 `t` の値段 -/

section Price

open Matrix
open scoped Kronecker

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- 星 × 星の点の座標。 -/
abbrev Co (ι κ : Type) : Type := (ι × NNReal) × (κ × NNReal)

/-- 点 `x` に付ける 4 次の正定値行列。 -/
noncomputable def W (φ : ι → ℝ) (ψ : κ → ℝ) (t θ : ℝ) (x : Co ι κ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  P (φ x.1.1) (t * cos θ * x.1.2) ⊗ₖ P (ψ x.2.1) (t * sin θ * x.2.2)

/-- 方向 `θ` の距離 `max (cos θ·τ₁) (sin θ·τ₂)`。 -/
noncomputable def D (θ : ℝ) (x y : Co ι κ) : ℝ := max (cos θ * τ x.1 y.1) (sin θ * τ x.2 y.2)

variable {φ : ι → ℝ} {ψ : κ → ℝ}

theorem W_pd (t θ : ℝ) (x : Co ι κ) : (W φ ψ t θ x).PosDef := (P_pd _ _).kronecker (P_pd _ _)

theorem W_det (t θ : ℝ) (x : Co ι κ) : (W φ ψ t θ x).det = 1 := by
  rw [W, det_kronecker, P_det, P_det]; simp

/-- 足の向きの割り当てが良いこと。 -/
def Good (φ : ι → ℝ) (c : ℝ) : Prop := ∀ i j, i ≠ j → c ≤ sin (φ i - φ j) ^ 2

theorem tr2_bounds {c : ℝ} (hc1 : c ≤ 1) (hφ : Good φ c) {k : ℝ} (hk : 0 ≤ k) (a b : ι × NNReal) :
    c * exp (k * τ a b) ≤ tr2 (φ a.1) (k * a.2) (φ b.1) (k * b.2) ∧
      tr2 (φ a.1) (k * a.2) (φ b.1) (k * b.2) ≤ 2 * exp (k * τ a b) := by
  have ha := mul_nonneg hk a.2.coe_nonneg
  have hb := mul_nonneg hk b.2.coe_nonneg
  constructor
  · by_cases h : a.1 = b.1
    · have e : k * τ a b = |k * a.2 - k * b.2| := by
        rw [τ, if_pos h, ← mul_sub, abs_mul, abs_of_nonneg hk]
      rw [e, h]
      refine le_trans ?_ (tr2_ge_same _ _ _)
      nlinarith [exp_pos |k * (a.2 : ℝ) - k * b.2|]
    · have e : k * τ a b = k * a.2 + k * b.2 := by rw [τ, if_neg h, mul_add]
      rw [e]
      exact tr2_ge_diff (hφ _ _ h)
  · obtain ⟨h1, h2⟩ := τ_ge a b
    have h1 := mul_le_mul_of_nonneg_left h1 hk
    have h2 := mul_le_mul_of_nonneg_left h2 hk
    refine tr2_le (by linarith) (by linarith) (by linarith) ?_
    by_cases h : a.1 = b.1
    · right; rw [h, sub_self, sin_zero]
    · left; rw [τ, if_neg h, mul_add]

theorem F_pair {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hφ : Good φ c) (hψ : Good ψ c) {t θ : ℝ}
    (ht : 0 ≤ t) (h1 : 0 ≤ cos θ) (h2 : 0 ≤ sin θ) (x y : Co ι κ) :
    |F (W φ ψ t θ) {x, y} - t * D θ x y| ≤ log 4 - log c := by
  have l4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have lc : log c ≤ 0 := log_nonpos hc.le hc1
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.pair_eq_singleton, F_single (W_det t θ)]
    simp only [D, τ_self, mul_zero, max_self, sub_self, abs_zero]
    linarith
  have hm : t * D θ x y = max (t * cos θ * τ x.1 y.1) (t * sin θ * τ x.2 y.2) := by
    rw [D, mul_max_of_nonneg _ _ ht, mul_assoc, mul_assoc]
  obtain ⟨a1, a2⟩ := tr2_bounds hc1 hφ (mul_nonneg ht h1) x.1 y.1
  obtain ⟨b1, b2⟩ := tr2_bounds hc1 hψ (mul_nonneg ht h2) x.2 y.2
  set T := tr2 (φ x.1.1) (t * cos θ * x.1.2) (φ y.1.1) (t * cos θ * y.1.2)
  set U := tr2 (ψ x.2.1) (t * sin θ * x.2.2) (ψ y.2.1) (t * sin θ * y.2.2)
  have hT : 0 < T := lt_of_lt_of_le (by positivity) a1
  have hU : 0 < U := lt_of_lt_of_le (by positivity) b1
  have e : F (W φ ψ t θ) {x, y} = log (T + U) := by
    rw [F, Finset.sum_pair hxy, W, W, det_pair, log_pow]
    push_cast; ring
  rw [e, hm]
  set m₁ := t * cos θ * τ x.1 y.1
  set m₂ := t * sin θ * τ x.2 y.2
  have up : log (T + U) ≤ log 4 + max m₁ m₂ := by
    rw [← log_exp (max m₁ m₂), ← log_mul (by norm_num) (exp_pos _).ne']
    refine log_le_log (by positivity) ?_
    have := exp_le_exp.mpr (le_max_left m₁ m₂)
    have := exp_le_exp.mpr (le_max_right m₁ m₂)
    linarith
  have lo : log c + max m₁ m₂ ≤ log (T + U) := by
    rw [← log_exp (max m₁ m₂), ← log_mul hc.ne' (exp_pos _).ne']
    refine log_le_log (by positivity) ?_
    rcases max_choice m₁ m₂ with h | h <;> rw [h] <;> linarith
  rw [abs_le]
  constructor <;> linarith

theorem D_nonneg {θ : ℝ} (h1 : 0 ≤ cos θ) (x y : Co ι κ) : 0 ≤ D θ x y :=
  le_max_of_le_left (mul_nonneg h1 (τ_nonneg _ _))

theorem D_comm (θ : ℝ) (x y : Co ι κ) : D θ x y = D θ y x := by
  rw [D, D, τ_comm x.1, τ_comm x.2]

theorem D_tri {θ : ℝ} (h1 : 0 ≤ cos θ) (h2 : 0 ≤ sin θ) (x y z : Co ι κ) :
    D θ x z ≤ D θ x y + D θ y z := by
  have a := mul_le_mul_of_nonneg_left (τ_tri x.1 y.1 z.1) h1
  have b := mul_le_mul_of_nonneg_left (τ_tri x.2 y.2 z.2) h2
  have c1 : cos θ * τ x.1 y.1 ≤ D θ x y := le_max_left _ _
  have c2 : sin θ * τ x.2 y.2 ≤ D θ x y := le_max_right _ _
  have c3 : cos θ * τ y.1 z.1 ≤ D θ y z := le_max_left _ _
  have c4 : sin θ * τ y.2 z.2 ≤ D θ y z := le_max_right _ _
  exact max_le (by linarith) (by linarith)

/-- 3 点には、方向 `θ` の距離で「真ん中」の点がある。 -/
theorem exists_median {θ : ℝ} (h1 : 0 ≤ cos θ) (h2 : 0 ≤ sin θ) (x y z : Co ι κ) :
    ∃ m : Co ι κ, D θ x m + D θ y m + D θ z m ≤ (D θ x y + D θ y z + D θ z x) / 2 := by
  let p : Fin 3 → Co ι κ := ![x, y, z]
  let ρ : Fin 3 → ℝ := ![(D θ x y + D θ z x - D θ y z) / 2, (D θ x y + D θ y z - D θ z x) / 2,
    (D θ y z + D θ z x - D θ x y) / 2]
  have t1 := D_tri h1 h2 x y z
  have t2 := D_tri h1 h2 y z x
  have t3 := D_tri h1 h2 z x y
  have s1 := D_comm θ x y
  have s2 := D_comm θ y z
  have s3 := D_comm θ z x
  have hρ : ∀ i, 0 ≤ ρ i := by
    intro i; fin_cases i <;> simp only [ρ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> linarith
  have hD : ∀ i j, D θ (p i) (p j) ≤ ρ i + ρ j := by
    have z1 : ∀ w : Co ι κ, D θ w w = 0 := fun w => by simp [D, τ_self]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [ρ, p, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, z1] <;> linarith
  obtain ⟨m₁, hm₁⟩ := ball_common h1 (fun i => (p i).1) ρ hρ
    fun i j => (le_max_left _ _).trans (hD i j)
  obtain ⟨m₂, hm₂⟩ := ball_common h2 (fun i => (p i).2) ρ hρ
    fun i j => (le_max_right _ _).trans (hD i j)
  refine ⟨(m₁, m₂), ?_⟩
  have h : ∀ i, D θ (p i) (m₁, m₂) ≤ ρ i := fun i => max_le (hm₁ i) (hm₂ i)
  have a0 := h 0
  have a1 := h 1
  have a2 := h 2
  simp only [ρ, p, Matrix.cons_val] at a0 a1 a2
  linarith

theorem F_star_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hφ : Good φ c) (hψ : Good ψ c) {t θ : ℝ}
    (ht : 0 ≤ t) (h1 : 0 ≤ cos θ) (h2 : 0 ≤ sin θ) (m : Co ι κ) {S : Finset (Co ι κ)}
    (hS : S.Nonempty) :
    F (W φ ψ t θ) S ≤ ∑ x ∈ S, (t * D θ x m + (log 4 - log c)) := by
  refine (F_mono_ne (W_pd t θ) hS (Finset.subset_insert m S)).trans
    ((F_star (W_pd t θ) (W_det t θ) m S).trans (Finset.sum_le_sum fun x _ => ?_))
  have := (abs_le.mp (F_pair hc hc1 hφ hψ ht h1 h2 x m)).2
  linarith

theorem F_three {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hφ : Good φ c) (hψ : Good ψ c) {t θ : ℝ}
    (ht : 0 ≤ t) (h1 : 0 ≤ cos θ) (h2 : 0 ≤ sin θ) {x y z : Co ι κ} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    2 * F (W φ ψ t θ) {x, y, z} ≤
      t * (D θ x y + D θ y z + D θ z x) + 6 * (log 4 - log c) := by
  obtain ⟨m, hm⟩ := exists_median h1 h2 x y z
  have h := F_star_le hc hc1 hφ hψ ht h1 h2 m (S := {x, y, z}) ⟨x, by simp⟩
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton] at h
  have := mul_le_mul_of_nonneg_left hm ht
  linarith

/-! ## 方向の積分 -/

theorem P_cont (v : ℝ) : Continuous (P v) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [P] <;> fun_prop

theorem W_cont (t : ℝ) (x : Co ι κ) : Continuous fun θ => W φ ψ t θ x := by
  refine continuous_matrix fun i j => ?_
  have h1 : Continuous fun θ => P (φ x.1.1) (t * cos θ * x.1.2) := (P_cont _).comp (by fun_prop)
  have h2 : Continuous fun θ => P (ψ x.2.1) (t * sin θ * x.2.2) := (P_cont _).comp (by fun_prop)
  exact (h1.matrix_elem i.1 j.1).mul (h2.matrix_elem i.2 j.2)

theorem F_cont (t : ℝ) (S : Finset (Co ι κ)) : Continuous fun θ => F (W φ ψ t θ) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [F_empty_nonneg]; exact continuous_const
  · unfold F
    refine continuous_const.mul (Continuous.log ?_ fun θ => (sum_pd (W_pd t θ) hS).det_pos.ne')
    exact (continuous_finsetSum _ fun x _ => W_cont t x).matrix_det

theorem D_cont (x y : Co ι κ) : Continuous fun θ => D θ x y := by unfold D; fun_prop

theorem quarterMono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ, 0 ≤ cos θ → 0 ≤ sin θ → f θ ≤ g θ) :
    ∫ θ in (0 : ℝ)..(π / 2), f θ ≤ ∫ θ in (0 : ℝ)..(π / 2), g θ :=
  intervalIntegral.integral_mono_on (by positivity) (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun θ hθ =>
      h θ (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
        (sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩)

theorem quarterAdd {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..(π / 2), (f θ + g θ) =
      (∫ θ in (0 : ℝ)..(π / 2), f θ) + ∫ θ in (0 : ℝ)..(π / 2), g θ :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem int_quarter_max {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∫ θ in (0 : ℝ)..(π / 2), max (cos θ * p) (sin θ * q) = √(p ^ 2 + q ^ 2) := by
  have h : Set.EqOn (fun θ => max (cos θ * p) (sin θ * q))
      (fun θ => 1 / 2 * (|p * cos θ + q * sin θ| + |p * cos θ - q * sin θ|))
      (Set.uIcc 0 (π / 2)) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    have h1 : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have h2 : 0 ≤ sin θ := sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
    simp only
    rw [max_half, abs_of_nonneg (show 0 ≤ p * cos θ + q * sin θ by positivity),
      show cos θ * p - sin θ * q = p * cos θ - q * sin θ by ring]
    ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul, int_quarter]
  ring

/-- 座標で書いた ℓ2 の距離。 -/
noncomputable def dc (x y : Co ι κ) : ℝ := √(τ x.1 y.1 ^ 2 + τ x.2 y.2 ^ 2)

theorem int_D (x y : Co ι κ) : ∫ θ in (0 : ℝ)..(π / 2), D θ x y = dc x y :=
  int_quarter_max (τ_nonneg _ _) (τ_nonneg _ _)

/-- 尺度 `t` の値段：`(1/t) ∫₀^{π/2} ½ log det Σ W dθ`。 -/
noncomputable def G (φ : ι → ℝ) (ψ : κ → ℝ) (t : ℝ) (S : Finset (Co ι κ)) : ℝ :=
  (∫ θ in (0 : ℝ)..(π / 2), F (W φ ψ t θ) S) / t

theorem G_mono {t : ℝ} (ht : 0 < t) {S T : Finset (Co ι κ)} (h : S ⊆ T) :
    G φ ψ t S ≤ G φ ψ t T := by
  refine div_le_div_of_nonneg_right (quarterMono (F_cont t S) (F_cont t T) fun θ _ _ => ?_) ht.le
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [F_empty_nonneg]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [F_empty_nonneg]
    · exact F_nonneg (W_pd t θ) (W_det t θ) hT
  · exact F_mono_ne (W_pd t θ) hS h

theorem G_submod {t : ℝ} (ht : 0 < t) {A B : Finset (Co ι κ)} (h : (A ∩ B).Nonempty) :
    G φ ψ t (A ∪ B) + G φ ψ t (A ∩ B) ≤ G φ ψ t A + G φ ψ t B := by
  unfold G
  rw [← add_div, ← add_div, ← quarterAdd (F_cont _ _) (F_cont _ _),
    ← quarterAdd (F_cont _ _) (F_cont _ _)]
  exact div_le_div_of_nonneg_right (quarterMono ((F_cont _ _).add (F_cont _ _))
    ((F_cont _ _).add (F_cont _ _)) fun θ _ _ => F_submod (W_pd t θ) h) ht.le

/-- 上界の持ち上げ：各方向で `F ≤ t·f + C` なら `G ≤ ∫ f + (π/2)C/t`。 -/
theorem G_le_of {t C : ℝ} (ht : 0 < t) {S : Finset (Co ι κ)} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ θ, 0 ≤ cos θ → 0 ≤ sin θ → F (W φ ψ t θ) S ≤ t * f θ + C) :
    G φ ψ t S ≤ (∫ θ in (0 : ℝ)..(π / 2), f θ) + π / 2 * C / t := by
  have hf' : Continuous fun θ => t * f θ := by fun_prop
  have h' := quarterMono (F_cont t S) (g := fun θ => t * f θ + C) (by fun_prop) h
  rw [quarterAdd hf' continuous_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h'
  unfold G
  rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  linarith

theorem G_ge_of {t C : ℝ} (ht : 0 < t) {S : Finset (Co ι κ)} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ θ, 0 ≤ cos θ → 0 ≤ sin θ → t * f θ + C ≤ F (W φ ψ t θ) S) :
    (∫ θ in (0 : ℝ)..(π / 2), f θ) + π / 2 * C / t ≤ G φ ψ t S := by
  have hf' : Continuous fun θ => t * f θ := by fun_prop
  have h' := quarterMono (f := fun θ => t * f θ + C) (by fun_prop) (F_cont t S) h
  rw [quarterAdd hf' continuous_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h'
  unfold G
  rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  linarith

/-! ## 尺度の極限 -/

open Filter Topology

/-- 星 × 星（座標）の値段：尺度 `t = 1, 2, 3, …` の値段の、超フィルターに沿った極限。 -/
noncomputable def δc (φ : ι → ℝ) (ψ : κ → ℝ) (S : Finset (Co ι κ)) : ℝ :=
  limUnder (hyperfilter ℕ : Filter ℕ) fun n => G φ ψ ((n : ℝ) + 1) S

theorem small (C : ℝ) : Tendsto (fun n : ℕ => π / 2 * C / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (h.const_div_atTop _).mono_left Nat.hyperfilter_le_atTop

theorem npos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

variable {c : ℝ}

theorem δc_tendsto (hc : 0 < c) (hc1 : c ≤ 1) (hφ : Good φ c) (hψ : Good ψ c)
    (S : Finset (Co ι κ)) :
    Tendsto (fun n : ℕ => G φ ψ ((n : ℝ) + 1) S) (hyperfilter ℕ) (𝓝 (δc φ ψ S)) := by
  have hC : 0 ≤ log 4 - log c := by
    linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num), log_nonpos hc.le hc1]
  suffices h : ∃ B : ℝ, ∀ n : ℕ, G φ ψ ((n : ℝ) + 1) S ∈ Set.Icc 0 B by
    obtain ⟨B, hB⟩ := h
    obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n : ℕ => G φ ψ ((n : ℝ) + 1) S)
      (le_principal_iff.mpr (mem_map.mpr (univ_mem' hB)))
    exact tendsto_nhds_limUnder ⟨L, hL⟩
  have h0 : ∀ n : ℕ, 0 ≤ G φ ψ ((n : ℝ) + 1) S := fun n => by
    have h := G_mono (φ := φ) (ψ := ψ) (npos n) (Finset.empty_subset S)
    simpa [G, F_empty_nonneg] using h
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, fun n => by simp [G, F_empty_nonneg]⟩
  obtain ⟨m, hm⟩ := id hS
  have hfc : Continuous fun θ => ∑ x ∈ S, D θ x m :=
    continuous_finsetSum _ fun x _ => D_cont x m
  refine ⟨(∫ θ in (0 : ℝ)..(π / 2), ∑ x ∈ S, D θ x m) + π / 2 * (S.card * (log 4 - log c)),
    fun n => ⟨h0 n, ?_⟩⟩
  refine (G_le_of (npos n) hfc (C := S.card * (log 4 - log c)) fun θ h1 h2 => ?_).trans ?_
  · refine (F_star_le hc hc1 hφ hψ (npos n).le h1 h2 m hS).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  · have : π / 2 * (S.card * (log 4 - log c)) / ((n : ℝ) + 1) ≤
        π / 2 * (S.card * (log 4 - log c)) :=
      div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

theorem δc_le_of (hc : 0 < c) (hc1 : c ≤ 1) (hφ : Good φ c) (hψ : Good ψ c)
    {S : Finset (Co ι κ)} {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (h : ∀ t θ, 0 < t → 0 ≤ cos θ → 0 ≤ sin θ → F (W φ ψ t θ) S ≤ t * f θ + C) :
    δc φ ψ S ≤ ∫ θ in (0 : ℝ)..(π / 2), f θ := by
  refine le_of_tendsto_of_tendsto' (δc_tendsto hc hc1 hφ hψ S)
    (by simpa using (small C).const_add (∫ θ in (0 : ℝ)..(π / 2), f θ))
    fun n => G_le_of (npos n) hf fun θ h1 h2 => h _ θ (npos n) h1 h2

theorem δc_ge_of (hc : 0 < c) (hc1 : c ≤ 1) (hφ : Good φ c) (hψ : Good ψ c)
    {S : Finset (Co ι κ)} {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (h : ∀ t θ, 0 < t → 0 ≤ cos θ → 0 ≤ sin θ → t * f θ + C ≤ F (W φ ψ t θ) S) :
    ∫ θ in (0 : ℝ)..(π / 2), f θ ≤ δc φ ψ S := by
  refine le_of_tendsto_of_tendsto'
    (by simpa using (small C).const_add (∫ θ in (0 : ℝ)..(π / 2), f θ))
    (δc_tendsto hc hc1 hφ hψ S)
    fun n => G_ge_of (npos n) hf fun θ h1 h2 => h _ θ (npos n) h1 h2

/-- 座標で書いた星 × 星の全体の上で `Shared`。 -/
theorem shared_δc (hc : 0 < c) (hc1 : c ≤ 1) (hφ : Good φ c) (hψ : Good ψ c) :
    Shared (dc : Co ι κ → Co ι κ → ℝ) (δc φ ψ) where
  mono S T h := le_of_tendsto_of_tendsto' (δc_tendsto hc hc1 hφ hψ S) (δc_tendsto hc hc1 hφ hψ T)
    fun n => G_mono (npos n) h
  submod A B h := le_of_tendsto_of_tendsto'
    ((δc_tendsto hc hc1 hφ hψ _).add (δc_tendsto hc hc1 hφ hψ _))
    ((δc_tendsto hc hc1 hφ hψ _).add (δc_tendsto hc hc1 hφ hψ _))
    fun n => G_submod (npos n) h
  two a b _ := by
    rw [← int_D]
    refine le_antisymm (δc_le_of hc hc1 hφ hψ (D_cont a b) (log 4 - log c) fun t θ ht h1 h2 => ?_)
      (δc_ge_of hc hc1 hφ hψ (D_cont a b) (-(log 4 - log c)) fun t θ ht h1 h2 => ?_)
    · linarith [(abs_le.mp (F_pair hc hc1 hφ hψ ht.le h1 h2 a b)).2]
    · linarith [(abs_le.mp (F_pair hc hc1 hφ hψ ht.le h1 h2 a b)).1]
  three a b z h1 h2 h3 := by
    have hf2 : Continuous fun θ => D θ a b + D θ b z := (D_cont a b).add (D_cont b z)
    have hf : Continuous fun θ => 1 / 2 * (D θ a b + D θ b z + D θ z a) :=
      continuous_const.mul (hf2.add (D_cont z a))
    have h := δc_le_of hc hc1 hφ hψ hf (3 * (log 4 - log c)) (S := {a, b, z})
      fun t θ ht c1 c2 => by linarith [F_three hc hc1 hφ hψ ht.le c1 c2 h1 h2 h3]
    rw [intervalIntegral.integral_const_mul, quarterAdd hf2 (D_cont z a),
      quarterAdd (D_cont a b) (D_cont b z), int_D, int_D, int_D] at h
    linarith
  symm a b := by rw [dc, dc, τ_comm a.1, τ_comm a.2]

end Price

section Five

variable {X : Type*} [DecidableEq X]

/-- 写し（元：OmegaFolded.lean）。 -/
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

/-- 写し（元：OmegaFolded.lean）。 -/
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

end Five

/-! ## 星型の木と ℓ2 の積（写し） -/

section Star

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- 写し（元：BookShared.lean）。 -/
abbrev Star (ι : Type) [Fintype ι] : Type :=
  {v : PiLp 1 (fun _ : ι => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

/-- 写し（元：BookShared.lean）。 -/
def pt (i : ι) (a : ℝ) (ha : 0 ≤ a) : Star ι :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- 写し（元：BookShared.lean）。 -/
theorem exists_pt (x : Star ι) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 写し（元：BookShared.lean）。 -/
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

/-- 写し（元：BookShared.lean）。 -/
theorem prod_dist_sq {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = (dist x.fst y.fst ^ (2 : ENNReal).toReal +
      dist x.snd y.snd ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    WithLp.prod_dist_eq_add (by norm_num) x y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (by positivity)]

/-- 写し（元：BookShared.lean）。 -/
theorem shared_comp {X Y : Type*} [DecidableEq X] [DecidableEq Y] {d : X → X → ℝ}
    {δ : Finset X → ℝ} (h : Shared d δ) {f : Y → X} (hf : Function.Injective f) :
    Shared (fun a b => d (f a) (f b)) fun S => δ (S.image f) where
  mono S T hST := h.mono _ _ (Finset.image_subset_image hST)
  submod A B hAB := by
    rw [Finset.image_union, Finset.image_inter _ _ hf]
    exact h.submod _ _ (by rw [← Finset.image_inter _ _ hf]; exact hAB.image f)
  two a b hab := by
    rw [Finset.image_insert, Finset.image_singleton]
    exact h.two _ _ (hf.ne hab)
  three a b z h1 h2 h3 := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    exact h.three _ _ _ (hf.ne h1) (hf.ne h2) (hf.ne h3)
  symm a b := h.symm _ _

/-- 星 × 星の ℓ2 の積。 -/
abbrev SS (ι κ : Type) [Fintype ι] [Fintype κ] : Type := WithLp 2 (Star ι × Star κ)

theorem exists_co (x : Star ι) : ∃ a : ι × NNReal, x = pt a.1 a.2 a.2.2 := by
  obtain ⟨i, a, ha, h⟩ := exists_pt x
  exact ⟨(i, ⟨a, ha⟩), h⟩

/-- 星の点の座標（足, 半径）。中心では足の選び方は任意。 -/
noncomputable def co (x : Star ι) : ι × NNReal := (exists_co x).choose

theorem co_spec (x : Star ι) : x = pt (co x).1 (co x).2 (co x).2.2 := (exists_co x).choose_spec

theorem dist_co (x y : Star ι) : dist x y = τ (co x) (co y) := by
  conv_lhs => rw [co_spec x, co_spec y]
  exact dist_pt _ _ _ _ _ _

/-- 星 × 星の点の座標。 -/
noncomputable def coo (x : SS ι κ) : Co ι κ := (co x.fst, co x.snd)

theorem dist_coo (x y : SS ι κ) : dist x y = dc (coo x) (coo y) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := y)), prod_dist_sq, dist_co, dist_co]
  rfl

theorem coo_inj : Function.Injective (coo : SS ι κ → Co ι κ) := by
  intro x y h
  have e : dist x y = 0 := by rw [dist_coo, h]; simp [dc, τ_self]
  exact dist_eq_zero.mp e

/-- 足の向きの割り当て。 -/
noncomputable def dir (ι : Type) [Finite ι] : ι → ℝ := (exists_dir ι).choose

theorem Good.anti {φ : ι → ℝ} {c c' : ℝ} (h : Good φ c) (hc : c' ≤ c) : Good φ c' :=
  fun i j hij => hc.trans (h i j hij)

/-- 星 × 星の全体の上の値段。 -/
noncomputable def starδ (S : Finset (SS ι κ)) : ℝ := δc (dir ι) (dir κ) (S.image coo)

/-- 主定理：足の本数が任意（有限）の星 2 つの ℓ2 積の全体の上で `starδ` は `Shared`。 -/
theorem shared_starδ [DecidableEq (SS ι κ)] :
    Shared (fun a b : SS ι κ => dist a b) starδ := by
  obtain ⟨c, hc, hc1, h⟩ := (exists_dir ι).choose_spec
  obtain ⟨c', hc', hc1', h'⟩ := (exists_dir κ).choose_spec
  have g : Good (dir ι) (min c c') := Good.anti (c := c) h (min_le_left _ _)
  have g' : Good (dir κ) (min c c') := Good.anti (c := c') h' (min_le_right _ _)
  have hs := shared_comp (shared_δc (lt_min hc hc') ((min_le_left _ _).trans hc1) g g')
    (coo_inj (ι := ι) (κ := κ))
  have e : (fun a b : SS ι κ => dist a b) = fun a b => dc (coo a) (coo b) := by
    funext a b; exact dist_coo a b
  rw [e]
  convert hs using 2
  unfold starδ
  congr!

/-- 星 × 星の全体の上に `Shared` な値段がある。 -/
theorem exists_shared_star_star [DecidableEq (SS ι κ)] :
    ∃ δ : Finset (SS ι κ) → ℝ, Shared (fun a b : SS ι κ => dist a b) δ := ⟨_, shared_starδ⟩

/-! ## 先端 3 点の上界と `ω` -/

/-- 第 1 因子の足の点。 -/
def ax (j : κ) (h : ℝ) (hh : 0 ≤ h) (i : ι) : SS ι κ := WithLp.toLp 2 (pt i h hh, pt j 0 le_rfl)

/-- 第 2 因子の足の点。 -/
def ay (i : ι) (h : ℝ) (hh : 0 ≤ h) (j : κ) : SS ι κ := WithLp.toLp 2 (pt i 0 le_rfl, pt j h hh)

theorem ax_dist {j : κ} {h : ℝ} (hh : 0 ≤ h) {i i' : ι} (hi : i ≠ i') :
    dist (ax j h hh i) (ax j h hh i') = 2 * h := by
  have e : dist (ax j h hh i) (ax j h hh i') ^ 2 = (2 * h) ^ 2 := by
    rw [prod_dist_sq]
    change dist (pt i h hh) (pt i' h hh) ^ 2 + dist (pt j 0 le_rfl) (pt j 0 le_rfl) ^ 2 = _
    rw [dist_pt, if_neg hi, dist_self]; ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp e

theorem ay_dist {i : ι} {h : ℝ} (hh : 0 ≤ h) {j j' : κ} (hj : j ≠ j') :
    dist (ay i h hh j) (ay i h hh j') = 2 * h := by
  have e : dist (ay i h hh j) (ay i h hh j') ^ 2 = (2 * h) ^ 2 := by
    rw [prod_dist_sq]
    change dist (pt i 0 le_rfl) (pt i 0 le_rfl) ^ 2 + dist (pt j h hh) (pt j' h hh) ^ 2 = _
    rw [dist_pt j, if_neg hj, dist_self]; ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp e

theorem axy_dist {i i₀ : ι} {j j₀ : κ} {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) :
    dist (ax j₀ h hh i) (ay i₀ s hs j) = √(h ^ 2 + s ^ 2) := by
  have z : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (k l : μ) (a : ℝ) (ha : 0 ≤ a),
      dist (pt k a ha) (pt l 0 le_rfl) = a := by
    intro μ _ _ k l a ha
    rw [dist_pt]; split_ifs <;> simp [abs_of_nonneg ha]
  rw [← Real.sqrt_sq (dist_nonneg (x := ax j₀ h hh i) (y := ay i₀ s hs j)), prod_dist_sq]
  change √(dist (pt i h hh) (pt i₀ 0 le_rfl) ^ 2 + dist (pt j₀ 0 le_rfl) (pt j s hs) ^ 2) = _
  rw [z, dist_comm, z]

/-- どの `Shared` でも、星 × 星の中の先端 3 点（半径 `h`）の値は `2√2·h` 以下。 -/
theorem tips_le [DecidableEq (SS ι κ)] {δ : Finset (SS ι κ) → ℝ}
    (hS : Shared (fun a b : SS ι κ => dist a b) δ) {h : ℝ} (hh : 0 < h) (j₀ : κ)
    {l : Fin 3 → ι} (hl : Function.Injective l) {j j' : κ} (hj : j ≠ j') :
    δ {ax j₀ h hh.le (l 0), ax j₀ h hh.le (l 1), ax j₀ h hh.le (l 2)} ≤ 2 * √2 * h := by
  have r0 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < h * √2 / 4 := by positivity
  have R : √(h ^ 2 + (h * √2 / 4) ^ 2) = 3 * h * √2 / 4 := by
    rw [show h ^ 2 + (h * √2 / 4) ^ 2 = (3 * h * √2 / 4) ^ 2 by
      linear_combination (-(h ^ 2) / 2) * r2, Real.sqrt_sq (by positivity)]
  have d : ∀ a k, dist (ax j₀ h hh.le (l a)) (ay (l 0) (h * √2 / 4) hs.le k) = 3 * h * √2 / 4 :=
    fun a k => by rw [axy_dist, R]
  have ne1 : ∀ a b, a ≠ b → ax j₀ h hh.le (l a) ≠ ax j₀ h hh.le (l b) := fun a b hab e => by
    have := ax_dist (j := j₀) hh.le (hl.ne hab)
    rw [e, dist_self] at this; linarith
  have ne2 : ∀ a k, ax j₀ h hh.le (l a) ≠ ay (l 0) (h * √2 / 4) hs.le k := fun a k e => by
    have := d a k
    rw [e, dist_self] at this
    have : 0 < 3 * h * √2 / 4 := by positivity
    linarith
  have ne3 : ay (l 0) (h * √2 / 4) hs.le j ≠ ay (l 0) (h * √2 / 4) hs.le j' := fun e => by
    have := ay_dist (i := l 0) hs.le hj
    rw [e, dist_self] at this; linarith
  have h5 := five_point hS (ne1 0 1 (by decide)) (ne1 0 2 (by decide)) (ne2 0 j) (ne2 0 j')
    (ne1 1 2 (by decide)) (ne2 1 j) (ne2 1 j') (ne2 2 j) (ne2 2 j') ne3
  simp only [d, ay_dist hs.le hj] at h5
  linarith

/-- 星 × 星の全体の上の `Shared` では、周長 ≤ ω·δ なら `ω ≥ 3/√2`（`12/(3√5 − 1)` より大きい）。 -/
theorem omega_star_star [DecidableEq (SS ι κ)] {δ : Finset (SS ι κ) → ℝ}
    (hS : Shared (fun a b : SS ι κ => dist a b) δ) {h : ℝ} (hh : 0 < h) (j₀ : κ)
    {l : Fin 3 → ι} (hl : Function.Injective l) {j j' : κ} (hj : j ≠ j') {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : dist (ax j₀ h hh.le (l 0)) (ax j₀ h hh.le (l 1)) +
        dist (ax j₀ h hh.le (l 1)) (ax j₀ h hh.le (l 2)) +
        dist (ax j₀ h hh.le (l 2)) (ax j₀ h hh.le (l 0)) ≤
      ω * δ {ax j₀ h hh.le (l 0), ax j₀ h hh.le (l 1), ax j₀ h hh.le (l 2)}) :
    3 / √2 ≤ ω := by
  rw [ax_dist hh.le (hl.ne (by decide)), ax_dist hh.le (hl.ne (by decide)),
    ax_dist hh.le (hl.ne (by decide))] at hω
  have h1 := mul_le_mul_of_nonneg_left (tips_le hS hh j₀ hl hj) hω0
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  refine le_of_mul_le_mul_right ?_ (show 0 < 2 * h by positivity)
  linarith

end Star

/-! ## 畳まれた立方体の 8 頂点（写し（元：FoldedCube.lean）。`S` は `Star (Fin 4)`） -/

section Fold

/-- 写し（元：FoldedCube.lean の `X`）。 -/
abbrev X : Type := SS (Fin 4) (Fin 4)

/-- 写し（元：FoldedCube.lean）。 -/
theorem X_dist_sq (a b c d : Star (Fin 4)) :
    dist (WithLp.toLp 2 (a, b) : X) (WithLp.toLp 2 (c, d)) ^ 2 = dist a c ^ 2 + dist b d ^ 2 :=
  prod_dist_sq _ _

/-- 写し（元：FoldedCube.lean）。 -/
noncomputable def ρ : ℝ := 1 / √2

/-- 写し（元：FoldedCube.lean）。 -/
theorem ρ_nonneg : 0 ≤ ρ := by unfold ρ; positivity

/-- 写し（元：FoldedCube.lean）。 -/
theorem ρ_sq : ρ ^ 2 = 1 / 2 := by
  unfold ρ; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- 写し（元：FoldedCube.lean）。 -/
def leg (p : Fin 2 × Fin 2 × Fin 2) : Fin 4 := ⟨2 * p.1.val + p.2.1.val, by omega⟩

/-- 写し（元：FoldedCube.lean）。 -/
noncomputable def fold (p : Fin 2 × Fin 2 × Fin 2) : X :=
  if p.1 + p.2.1 + p.2.2 = 0 then WithLp.toLp 2 (pt (leg p) ρ ρ_nonneg, pt 0 0 le_rfl)
  else WithLp.toLp 2 (pt 0 0 le_rfl, pt (leg p) ρ ρ_nonneg)

/-- 写し（元：FoldedCube.lean）。 -/
def diffCount (p q : Fin 2 × Fin 2 × Fin 2) : ℕ :=
  (if p.1 = q.1 then 0 else 1) + (if p.2.1 = q.2.1 then 0 else 1) +
    (if p.2.2 = q.2.2 then 0 else 1)

/-- 写し（元：FoldedCube.lean）。 -/
theorem dist_center_sq (k : Fin 4) :
    dist (pt 0 0 le_rfl) (pt k ρ ρ_nonneg) ^ 2 = 1 / 2 := by
  rw [dist_pt]; split_ifs <;> simp [ρ_sq]

/-- 写し（元：FoldedCube.lean）。 -/
theorem dist_leg_sq {k l : Fin 4} (h : k ≠ l) :
    dist (pt k ρ ρ_nonneg) (pt l ρ ρ_nonneg) ^ 2 = 2 := by
  rw [dist_pt, if_neg h]; linarith [ρ_sq, show (ρ + ρ) ^ 2 = 4 * ρ ^ 2 by ring]

/-- 写し（元：FoldedCube.lean）。 -/
theorem fold_dist_sq (p q : Fin 2 × Fin 2 × Fin 2) :
    dist (fold p) (fold q) ^ 2 =
      if (p.1 + p.2.1 + p.2.2 = 0 ↔ q.1 + q.2.1 + q.2.2 = 0) then
        (if leg p = leg q then 0 else 2) else 1 := by
  have hc := dist_center_sq
  have hc' : ∀ k : Fin 4, dist (pt k ρ ρ_nonneg) (pt 0 0 le_rfl) ^ 2 = 1 / 2 := fun k => by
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

/-- 写し（元：FoldedCube.lean）。 -/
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

theorem fold_inj : Function.Injective fold := by
  have a1 : ∀ p q : Fin 2 × Fin 2 × Fin 2,
      diffCount p q = 0 ∨ diffCount p q = 1 ∨ diffCount p q = 2 ∨ diffCount p q = 3 := by decide
  have a2 : ∀ p q : Fin 2 × Fin 2 × Fin 2, diffCount p q = 0 → p = q := by decide
  intro p q h
  have hn := a1 p q
  have h0 := a2 p q
  obtain ⟨-, d1, d2, d3⟩ := fold_dist p q
  rw [h, dist_self] at d1 d2 d3
  rcases hn with hn | hn | hn | hn
  · exact h0 hn
  · exact absurd (d1 hn) (by norm_num)
  · exact absurd (d2 hn) (by norm_num)
  · exact absurd (d3 hn) (by norm_num)

/-- 畳まれた立方体の 8 頂点の上の `Shared` の実体（`starδ` の制限）。 -/
theorem shared_fold : Shared (fun p q => dist (fold p) (fold q))
    fun S : Finset (Fin 2 × Fin 2 × Fin 2) => starδ (@Finset.image _ _ (Classical.decEq X) fold S) := by
  letI := Classical.decEq X
  exact shared_comp shared_starδ fold_inj

/-- `omega_of_folded` の下界は、星 × 星で強制される `3/√2` より小さい。 -/
theorem omega_folded_lt : 12 / (3 * √5 - 1) < 3 / √2 := by
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have b := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have a0 := Real.sqrt_nonneg 5
  have b0 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have a1 : 2.236 < √5 := by nlinarith
  have b1 : √2 < 1.4143 := by nlinarith
  rw [div_lt_div_iff₀ (by linarith) b0]
  linarith

end Fold

end DIMENTION.FoldedShared
