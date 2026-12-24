import Mathlib

/-!
# 外積代数の恒等式と二項係数の比（prices.tex 427–448 行、および 484–491 行の解析部分）

原典: Euclidean geometry in the asymptotic spectrum of tensors, `prices.tex`。
定義と証明は自分の言葉で書き直したもので、原典の文面は写していない。

* 模型: `Fin N` の部分集合（`Finset (Fin N)`）を基底とする自由加群。作用素は基底で添字づけた
  行列 `Matrix (Finset (Fin N)) (Finset (Fin N)) R` として書く（`R` は任意の可換環。`ℤ` と
  標数 2 を含む。原典 439–440 行「整数上で成り立つ」に対応）。
* `sgn i S = (-1)^{#{k ∈ S | k < i}}`。`Lm i` は左からの `e_i ∧`、`Dm j` は第 `j` 双対基底による縮約
  （原典 431–433 行の式を、順序づけた部分集合の基底で書いたもの）。
* `anticomm`：`Dm j * Lm i + Lm i * Dm j = δ_ij • 1`（原典 (wire-exterior)、437 行）。
* `Lm_grade`・`Dm_grade`・`card_degree`：次数 `b` の部分は `C(N,b)` 次元で、`Lm` は次数を 1 上げ、
  `Dm` は 1 下げる（原典 440–441 行の `R, R_±`）。
* `choose_succ_div`・`choose_pred_div`：比 `R_+/R = (Q-b)/(b+1)`, `R_− / R = b/(Q-b+1)`（原典 448 行）。
* `exists_level`：各 `s ∈ [-1,1]` に次数の列 `b(Q)` があり `log_Q(R_+/R) → s`, `log_Q(R_− / R) → -s`
  （原典 (wire-binomial)、443–445 行）。
* `oneIndex_core`：Lemma "One index"（原典 450–492 行）の証明のうち、分解の不等式（原典 484–486 行）
  から結論を出す解析部分。

原典にない限定・言い換え（備考）:
* 原典は `Q ≥ 2` の `⋀ k^Q` を扱う。ここでは `N` は任意（`N = 0, 1` でも恒等式は成り立つ）。
* `exists_level` の次数は原典の `⌊Q^{1-s}⌋` ではなく `⌈Q^{1-s}/2⌉`（`s = 0` の中間の次数と
  `s = 1` の次数 1 を一つの式でまとめるため）。`s < 0` は原典どおり補の次数 `Q - b`。
  主張（極限の値と `1 ≤ b ≤ Q-1`）は原典と同じ。
* `o(1)` は「`log_Q` をとった比が `±s` に収束する」と読んだ（`R_+/R = Q^{s+o(1)}` の言い換え）。
* `oneIndex_core` は分解の不等式を仮定として受け取る。その不等式をテンソルから出す部分
  （原典 459–481 行、局所的な実現）はこのファイルに無い。仮定の実体は `oneIndex_core_witness`
  （`F_A = F_B = F_C` のとき、分解の不等式が実際に成り立つことを示す）。
-/

namespace DIMENTION.ExteriorIdentity

open Finset Filter Topology

variable {R : Type*} [CommRing R] {N : ℕ}

/-- 基底の符号 `(-1)^{#{k ∈ S | k < i}}`。 -/
def sgn (i : Fin N) (S : Finset (Fin N)) : R := (-1) ^ (S.filter (· < i)).card

/-- 左外積 `e_i ∧ ·` の行列：`e_S ↦ sgn i S · e_{S ∪ {i}}`（`i ∉ S`）、`i ∈ S` なら 0。 -/
def Lm (i : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  fun T S => if i ∉ S ∧ T = insert i S then sgn i S else 0

/-- 縮約（第 `j` 双対基底）の行列：`e_S ↦ sgn j S · e_{S \ {j}}`（`j ∈ S`）、`j ∉ S` なら 0。 -/
def Dm (j : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  fun T S => if j ∈ S ∧ T = S.erase j then sgn j S else 0

theorem mul_Lm (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (i : Fin N) (T S : Finset (Fin N)) :
    (M * Lm i : Matrix _ _ R) T S = if i ∉ S then M T (insert i S) * sgn i S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ S
  · simp [Lm, h]
  · rw [if_pos h, Finset.sum_eq_single (insert i S)]
    · simp [Lm, h]
    · intro U _ hU; simp [Lm, hU]
    · simp

theorem mul_Dm (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (j : Fin N) (T S : Finset (Fin N)) :
    (M * Dm j : Matrix _ _ R) T S = if j ∈ S then M T (S.erase j) * sgn j S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j ∈ S
  · rw [if_pos h, Finset.sum_eq_single (S.erase j)]
    · simp [Dm, h]
    · intro U _ hU; simp [Dm, hU]
    · simp
  · simp [Dm, h]

theorem sgn_mul_self (i : Fin N) (S : Finset (Fin N)) : (sgn i S : R) * sgn i S = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem sgn_insert_self (i : Fin N) (S : Finset (Fin N)) : (sgn i (insert i S) : R) = sgn i S := by
  unfold sgn; rw [Finset.filter_insert, if_neg (lt_irrefl i)]

theorem sgn_erase_self (i : Fin N) (S : Finset (Fin N)) : (sgn i (S.erase i) : R) = sgn i S := by
  unfold sgn
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

theorem sgn_insert_ne {i : Fin N} (j : Fin N) {S : Finset (Fin N)} (hi : i ∉ S) :
    (sgn j (insert i S) : R) = (if i < j then -1 else 1) * sgn j S := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hi]), pow_succ]; ring
  · ring

theorem sgn_erase_ne {j : Fin N} (i : Fin N) {S : Finset (Fin N)} (hj : j ∈ S) :
    (sgn i (S.erase j) : R) = (if j < i then -1 else 1) * sgn i S := by
  have h := sgn_insert_ne (R := R) i (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at h
  rw [h, ← mul_assoc]
  split_ifs <;> ring

/-- 反交換関係 `D_j L_i + L_i D_j = δ_ij I` の成分の形（原典 (wire-exterior)）。 -/
theorem anticomm_apply (i j : Fin N) (T S : Finset (Fin N)) :
    (Dm j * Lm i + Lm i * Dm j : Matrix _ _ R) T S = if i = j ∧ T = S then 1 else 0 := by
  rw [Matrix.add_apply, mul_Lm, mul_Dm]
  by_cases hij : i = j
  · subst hij
    by_cases hS : i ∈ S
    · simp only [hS, not_true_eq_false, if_false, if_true, zero_add, true_and]
      unfold Lm
      rw [Finset.insert_erase hS, sgn_erase_self]
      by_cases hT : T = S <;> simp [hT, sgn_mul_self]
    · simp only [hS, not_false_eq_true, if_true, if_false, add_zero, true_and]
      unfold Dm
      rw [Finset.erase_insert hS, sgn_insert_self]
      by_cases hT : T = S <;> simp [hT, sgn_mul_self]
  · simp only [hij, false_and, if_false]
    by_cases hi : i ∈ S
    · simp only [hi, not_true_eq_false, if_false, zero_add]
      split_ifs with hj
      · unfold Lm
        rw [if_neg (by simp [Finset.mem_erase, hi, hij]), zero_mul]
      · rfl
    · by_cases hj : j ∈ S
      · simp only [hi, hj, not_false_eq_true, if_true]
        unfold Lm Dm
        rw [Finset.erase_insert_of_ne hij]
        by_cases hT : T = insert i (S.erase j)
        · rw [if_pos ⟨Finset.mem_insert_of_mem hj, hT⟩,
            if_pos ⟨by simp [Finset.mem_erase, hi], hT⟩, sgn_insert_ne j hi,
            sgn_erase_ne i hj]
          rcases lt_or_gt_of_ne hij with h | h
          · simp [h, not_lt_of_gt h]; ring
          · simp [h, not_lt_of_gt h]; ring
        · rw [if_neg (by tauto), if_neg (by tauto)]; ring
      · simp only [hi, hj, not_false_eq_true, if_true, if_false, add_zero]
        unfold Dm
        rw [if_neg (by simp [Finset.mem_insert, Ne.symm hij, hj]), zero_mul]

/-- 反交換関係 `D_j L_i + L_i D_j = δ_ij I`（行列の等式、原典 (wire-exterior)）。 -/
theorem anticomm (i j : Fin N) :
    (Dm j * Lm i + Lm i * Dm j : Matrix _ _ R) = if i = j then 1 else 0 := by
  ext T S
  rw [anticomm_apply]
  by_cases hij : i = j
  · simp [hij, Matrix.one_apply]
  · simp [hij]

/-- `Lm i` は次数を 1 上げる。 -/
theorem Lm_grade {i : Fin N} {T S : Finset (Fin N)} (h : (Lm i T S : R) ≠ 0) :
    T.card = S.card + 1 := by
  unfold Lm at h
  split_ifs at h with hc
  · rw [hc.2, Finset.card_insert_of_notMem hc.1]
  · exact absurd rfl h

/-- `Dm j` は次数を 1 下げる。 -/
theorem Dm_grade {j : Fin N} {T S : Finset (Fin N)} (h : (Dm j T S : R) ≠ 0) :
    T.card + 1 = S.card := by
  unfold Dm at h
  split_ifs at h with hc
  · rw [hc.2, Finset.card_erase_add_one hc.1]
  · exact absurd rfl h

/-- 次数 `b` の基底の数は `C(N, b)`（原典の `R = C(Q,b)`）。 -/
theorem card_degree (b : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = b)).card = N.choose b := by
  have : ((Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = b)) =
      Finset.powersetCard b (Finset.univ : Finset (Fin N)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## 二項係数の比 -/

/-- `R_+/R = (Q-b)/(b+1)`（原典 448 行）。 -/
theorem choose_succ_div {Q b : ℕ} (hb : b ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q : ℝ) - b) / (b + 1) := by
  have h := Nat.choose_succ_right_eq Q b
  have hpos : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hb
  have h' : (Q.choose (b + 1) : ℝ) * (b + 1) = Q.choose b * ((Q : ℝ) - b) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast [Nat.cast_sub hb] at this
    exact this
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  linarith

/-- `R_− / R = b/(Q-b+1)`（原典 448 行）。 -/
theorem choose_pred_div {Q b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ Q) :
    (Q.choose (b - 1) : ℝ) / Q.choose b = (b : ℝ) / ((Q : ℝ) - b + 1) := by
  have h := choose_succ_div (Q := Q) (b := b - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at h
  have hpos : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hb
  have hpos' : (0 : ℝ) < Q.choose (b - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc : ((b - 1 : ℕ) : ℝ) = b - 1 := by rw [Nat.cast_sub h1]; simp
  rw [hc] at h
  have hQb : (0 : ℝ) < (Q : ℝ) - b + 1 := by
    have : (b : ℝ) ≤ Q := by exact_mod_cast hb
    linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast h1
  rw [div_eq_div_iff hpos.ne' hQb.ne']
  rw [div_eq_div_iff hpos'.ne' (by linarith)] at h
  linarith

/-- 上下から `Q^s` の定数倍で挟まれれば `log_Q r → s`。 -/
theorem tendsto_logb_of_bounds {r : ℕ → ℝ} {s C : ℝ} (hC : 1 ≤ C)
    (h : ∀ᶠ Q : ℕ in atTop, (Q : ℝ) ^ s / C ≤ r Q ∧ r Q ≤ C * (Q : ℝ) ^ s) :
    Tendsto (fun Q : ℕ => Real.logb Q (r Q)) atTop (𝓝 s) := by
  have hlog : Tendsto (fun Q : ℕ => Real.log (Q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun Q : ℕ => Real.log C / Real.log Q) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hlog
  have hlo : Tendsto (fun Q : ℕ => s - Real.log C / Real.log Q) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub h0
  have hhi : Tendsto (fun Q : ℕ => s + Real.log C / Real.log Q) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add h0
  have hC0 : 0 < C := by linarith
  have hev : ∀ᶠ Q : ℕ in atTop, 2 ≤ Q := eventually_ge_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [h, hev] with Q hQ hQ2
    have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    have hL : 0 < Real.log Q := Real.log_pos (by linarith)
    have hp : 0 < (Q : ℝ) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have hr : 0 < r Q := lt_of_lt_of_le (div_pos hp hC0) hQ.1
    have hl := Real.log_le_log (div_pos hp hC0) hQ.1
    rw [Real.log_div hp.ne' hC0.ne', Real.log_rpow (by linarith)] at hl
    rw [Real.logb, le_div_iff₀ hL]
    have : (s - Real.log C / Real.log Q) * Real.log Q = s * Real.log Q - Real.log C := by
      field_simp
    linarith
  · filter_upwards [h, hev] with Q hQ hQ2
    have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    have hL : 0 < Real.log Q := Real.log_pos (by linarith)
    have hp : 0 < (Q : ℝ) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have hr : 0 < r Q := lt_of_lt_of_le (div_pos hp hC0) hQ.1
    have hl := Real.log_le_log hr hQ.2
    rw [Real.log_mul hC0.ne' hp.ne', Real.log_rpow (by linarith)] at hl
    rw [Real.logb, div_le_iff₀ hL]
    have : (s + Real.log C / Real.log Q) * Real.log Q = s * Real.log Q + Real.log C := by
      field_simp
    linarith

/-- 次数の選び方 `⌈Q^{1-σ}/2⌉`（`0 ≤ σ ≤ 1`）。 -/
noncomputable def lev (σ : ℝ) (Q : ℕ) : ℕ := ⌈(Q : ℝ) ^ (1 - σ) / 2⌉₊

/-- `lev σ Q` の評価：`1 ≤ b`, `b + 1 ≤ Q`, 比 `(Q-b)/(b+1)` は `Q^σ` の 10 倍以内、
比 `b/(Q-b+1)` は `Q^{-σ}` の 10 倍以内（`Q ≥ 4`）。 -/
theorem lev_bounds {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) {Q : ℕ} (hQ : 4 ≤ Q) :
    1 ≤ lev σ Q ∧ lev σ Q + 1 ≤ Q ∧
    ((Q : ℝ) ^ σ / 10 ≤ ((Q : ℝ) - lev σ Q) / (lev σ Q + 1) ∧
      ((Q : ℝ) - lev σ Q) / (lev σ Q + 1) ≤ 10 * (Q : ℝ) ^ σ) ∧
    ((Q : ℝ) ^ (-σ) / 10 ≤ (lev σ Q : ℝ) / ((Q : ℝ) - lev σ Q + 1) ∧
      (lev σ Q : ℝ) / ((Q : ℝ) - lev σ Q + 1) ≤ 10 * (Q : ℝ) ^ (-σ)) := by
  have hQ' : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  set x := (Q : ℝ) ^ (1 - σ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) (by linarith)
  have hxQ : x ≤ Q := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (Q : ℝ)) (by linarith) (show 1 - σ ≤ 1 by linarith)
    simpa using this
  set y := (Q : ℝ) ^ σ with hy
  set z := (Q : ℝ) ^ (-σ) with hz
  have hy0 : 0 < y := Real.rpow_pos_of_pos hQ0 σ
  have hz0 : 0 < z := Real.rpow_pos_of_pos hQ0 (-σ)
  have hyx : y * x = Q := by
    rw [hy, hx, ← Real.rpow_add hQ0]; simp
  have hzQ : z * Q = x := by
    rw [hz, hx]
    calc (Q : ℝ) ^ (-σ) * Q = (Q : ℝ) ^ (-σ) * (Q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (Q : ℝ) ^ (1 - σ) := by rw [← Real.rpow_add hQ0]; ring_nf
  set b := lev σ Q with hb
  have hblo : x / 2 ≤ b := Nat.le_ceil _
  have hbhi : (b : ℝ) < x / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [h] at hblo; simp at hblo; linarith)
  have hbQ : b + 1 ≤ Q := by
    have : (b : ℝ) + 1 < Q := by linarith
    exact_mod_cast this.le
  have hbQr : (b : ℝ) + 1 ≤ Q := by exact_mod_cast hbQ
  refine ⟨hb1, hbQ, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- 次数の列の存在（原典 (wire-binomial)、443–448 行）：各 `s ∈ [-1,1]` に `b(Q)` があり、
十分大きな `Q` で `1 ≤ b(Q) ≤ Q-1`、`log_Q(R_+/R) → s`、`log_Q(R_− / R) → -s`。 -/
theorem exists_level (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ b : ℕ → ℕ, (∀ᶠ Q : ℕ in atTop, 1 ≤ b Q ∧ b Q + 1 ≤ Q) ∧
      Tendsto (fun Q : ℕ => Real.logb Q ((Q.choose (b Q + 1) : ℝ) / Q.choose (b Q))) atTop (𝓝 s) ∧
      Tendsto (fun Q : ℕ => Real.logb Q ((Q.choose (b Q - 1) : ℝ) / Q.choose (b Q))) atTop
        (𝓝 (-s)) := by
  obtain ⟨hs1, hs2⟩ := hs
  rcases le_or_gt 0 s with h0 | h0
  · refine ⟨lev s, ?_, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 4] with Q hQ
      exact ⟨(lev_bounds h0 hs2 hQ).1, (lev_bounds h0 hs2 hQ).2.1⟩
    · refine tendsto_logb_of_bounds (C := 10) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds h0 hs2 hQ
      rw [choose_succ_div (by omega)]
      exact ⟨hb.2.2.1.1, hb.2.2.1.2⟩
    · refine tendsto_logb_of_bounds (C := 10) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds h0 hs2 hQ
      rw [choose_pred_div hb.1 (by omega)]
      exact ⟨hb.2.2.2.1, hb.2.2.2.2⟩
  · have hσ0 : 0 ≤ -s := by linarith
    have hσ1 : -s ≤ 1 := by linarith
    refine ⟨fun Q => Q - lev (-s) Q, ?_, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds hσ0 hσ1 hQ
      omega
    · refine tendsto_logb_of_bounds (C := 10) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds hσ0 hσ1 hQ
      rw [choose_succ_div (by omega)]
      have e1 : ((Q : ℝ) - ((Q - lev (-s) Q : ℕ) : ℝ)) = lev (-s) Q := by
        rw [Nat.cast_sub (by omega)]; ring
      have e2 : (((Q - lev (-s) Q : ℕ) : ℝ) + 1) = (Q : ℝ) - lev (-s) Q + 1 := by
        rw [Nat.cast_sub (by omega)]
      rw [e1, e2]
      have := hb.2.2.2
      simpa using this
    · refine tendsto_logb_of_bounds (C := 10) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds hσ0 hσ1 hQ
      rw [choose_pred_div (by omega) (by omega)]
      have e1 : ((Q - lev (-s) Q : ℕ) : ℝ) = (Q : ℝ) - lev (-s) Q := by
        rw [Nat.cast_sub (by omega)]
      have e2 : (Q : ℝ) - ((Q - lev (-s) Q : ℕ) : ℝ) + 1 = lev (-s) Q + 1 := by
        rw [e1]; ring
      rw [e2, e1]
      exact hb.2.2.1

/-! ## Lemma "One index" の解析部分（原典 484–491 行） -/

/-- 分解の不等式（原典 484–486 行）：`Q = q^n`, `R = C(Q,b)`, `R_± = C(Q,b±1)` に対し
`F_C^n ≤ F_B^n (R_+/R)^{(1-u)t} + F_A^n (R_− / R)^{ut}`。ここでは命題として名前を付ける。 -/
def DecompIneq (q : ℕ) (FA FB FC t u : ℝ) : Prop :=
  ∀ n b : ℕ, 1 ≤ n → 1 ≤ b → b + 1 ≤ q ^ n →
    FC ^ n ≤ FB ^ n * (((q ^ n).choose (b + 1) : ℝ) / (q ^ n).choose b) ^ ((1 - u) * t)
      + FA ^ n * (((q ^ n).choose (b - 1) : ℝ) / (q ^ n).choose b) ^ (u * t)

/-- Lemma "One index" の結論部（原典 487–491 行）：添字の移動の評価
`F_A ≤ q^t F_B`, `F_B ≤ q^t F_A`（原典 420 行）と、すべての `n, b` での分解の不等式から
`F_C ≤ F_A^{1-u} F_B^u`。 -/
theorem oneIndex_core {q : ℕ} (hq : 2 ≤ q) {FA FB FC t u : ℝ} (hA : 0 < FA) (hB : 0 < FB)
    (hC : 0 < FC) (ht : 0 ≤ t)
    (hAB : FA ≤ (q : ℝ) ^ t * FB) (hBA : FB ≤ (q : ℝ) ^ t * FA)
    (hdec : DecompIneq q FA FB FC t u) :
    FC ≤ FA ^ (1 - u) * FB ^ u := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  set lq := Real.log q with hlq_def
  have hlq : 0 < lq := Real.log_pos hq1
  have hqt : 0 < (q : ℝ) ^ t := Real.rpow_pos_of_pos (by linarith) t
  have hm1 : Real.log FA ≤ t * lq + Real.log FB := by
    have := Real.log_le_log hA hAB
    rwa [Real.log_mul hqt.ne' hB.ne', Real.log_rpow (by linarith)] at this
  have hm2 : Real.log FB ≤ t * lq + Real.log FA := by
    have := Real.log_le_log hB hBA
    rwa [Real.log_mul hqt.ne' hA.ne', Real.log_rpow (by linarith)] at this
  -- 原典の s = t⁻¹ log_q (F_A / F_B)
  obtain ⟨s, hs, hts⟩ : ∃ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 ∧
      t * s * lq = Real.log FA - Real.log FB := by
    by_cases ht0 : t = 0
    · refine ⟨0, by norm_num, ?_⟩
      subst ht0; simp at hm1 hm2; simp; linarith
    · have htl : 0 < t * lq := mul_pos (lt_of_le_of_ne ht (Ne.symm ht0)) hlq
      refine ⟨(Real.log FA - Real.log FB) / (t * lq), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ htl]; linarith
      · rw [div_le_iff₀ htl]; linarith
      · field_simp
  obtain ⟨b, hbev, h1, h2⟩ := exists_level s hs
  have hQ : Tendsto (fun n : ℕ => q ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  set r1 : ℕ → ℝ := fun n => ((q ^ n).choose (b (q ^ n) + 1) : ℝ) / (q ^ n).choose (b (q ^ n))
  set r2 : ℕ → ℝ := fun n => ((q ^ n).choose (b (q ^ n) - 1) : ℝ) / (q ^ n).choose (b (q ^ n))
  have key : ∀ (r : ℝ) (n : ℕ), Real.log r / n = lq * Real.logb ((q ^ n : ℕ) : ℝ) r := by
    intro r n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.logb]
    · rw [Real.logb, Nat.cast_pow, Real.log_pow]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      rw [hlq_def, mul_div_assoc, div_self (Real.log_pos hq1).ne', mul_one]
  have h1' : Tendsto (fun n : ℕ => Real.log (r1 n) / n) atTop (𝓝 (lq * s)) := by
    have := (h1.comp hQ).const_mul lq
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, key]; rfl
  have h2' : Tendsto (fun n : ℕ => Real.log (r2 n) / n) atTop (𝓝 (lq * -s)) := by
    have := (h2.comp hQ).const_mul lq
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, key]; rfl
  set G := (1 - u) * Real.log FA + u * Real.log FB with hG
  set a : ℕ → ℝ := fun n => Real.log FB + (1 - u) * t * (Real.log (r1 n) / n)
  set c : ℕ → ℝ := fun n => Real.log FA + u * t * (Real.log (r2 n) / n)
  have ha : Tendsto a atTop (𝓝 G) := by
    have := (h1'.const_mul ((1 - u) * t)).const_add (Real.log FB)
    convert this using 2
    linear_combination (-(1 - u)) * hts
  have hc : Tendsto c atTop (𝓝 G) := by
    have := (h2'.const_mul (u * t)).const_add (Real.log FA)
    convert this using 2
    linear_combination u * hts
  have hlim : Tendsto (fun n : ℕ => Real.log 2 / n + max (a n) (c n)) atTop (𝓝 G) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add (ha.max hc)
    simpa using this
  have hbound : ∀ᶠ n : ℕ in atTop, Real.log FC ≤ Real.log 2 / n + max (a n) (c n) := by
    filter_upwards [hQ.eventually hbev, eventually_ge_atTop 1] with n hbn hn
    obtain ⟨hb1, hb2⟩ := hbn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hr1 : 0 < r1 n := div_pos (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos (by omega))
    have hr2 : 0 < r2 n := div_pos (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos (by omega))
    set X := FB ^ n * r1 n ^ ((1 - u) * t) with hX
    set Y := FA ^ n * r2 n ^ (u * t) with hY
    have hX0 : 0 < X := mul_pos (pow_pos hB n) (Real.rpow_pos_of_pos hr1 _)
    have hY0 : 0 < Y := mul_pos (pow_pos hA n) (Real.rpow_pos_of_pos hr2 _)
    have hd : FC ^ n ≤ X + Y := hdec n (b (q ^ n)) hn hb1 hb2
    have hlX : Real.log X = n * a n := by
      rw [hX, Real.log_mul (pow_pos hB n).ne' (Real.rpow_pos_of_pos hr1 _).ne', Real.log_pow,
        Real.log_rpow hr1]
      simp only [a]; field_simp
    have hlY : Real.log Y = n * c n := by
      rw [hY, Real.log_mul (pow_pos hA n).ne' (Real.rpow_pos_of_pos hr2 _).ne', Real.log_pow,
        Real.log_rpow hr2]
      simp only [c]; field_simp
    have hmax : Real.log (X + Y) ≤ Real.log 2 + n * max (a n) (c n) := by
      rw [mul_max_of_nonneg _ _ hnr.le, ← hlX, ← hlY]
      rcases le_total X Y with h | h
      · rw [max_eq_right (Real.log_le_log hX0 h)]
        calc Real.log (X + Y) ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + Real.log Y := Real.log_mul (by norm_num) hY0.ne'
      · rw [max_eq_left (Real.log_le_log hY0 h)]
        calc Real.log (X + Y) ≤ Real.log (2 * X) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
    have hl := Real.log_le_log (pow_pos hC n) hd
    rw [Real.log_pow] at hl
    rw [div_add' _ _ _ hnr.ne', le_div_iff₀ hnr]
    linarith
  have hfin : Real.log FC ≤ G := ge_of_tendsto hlim hbound
  have hpos : 0 < FA ^ (1 - u) * FB ^ u :=
    mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  rw [← Real.log_le_log_iff hC hpos, Real.log_mul (Real.rpow_pos_of_pos hA _).ne'
    (Real.rpow_pos_of_pos hB _).ne', Real.log_rpow hA, Real.log_rpow hB]
  linarith

/-- `oneIndex_core` の仮定（分解の不等式）を満たす実体：`t = 0` で `F_A = F_B = F_C = F`。 -/
theorem oneIndex_core_witness {q : ℕ} {F : ℝ} (hF : 0 < F) (u : ℝ) :
    DecompIneq q F F F 0 u := by
  intro n b _ _ _
  simp only [mul_zero, Real.rpow_zero, mul_one]
  have := pow_pos hF n
  linarith

/-- 片端の凸性（計画 (ii-a)、原典 Lemma "One index" を、`z` と印の添字を結ぶ次元 2 の線に当てた形）。
`F(T_X) = 2^{d(z,X)}` と置き、添字の移動の評価は三角不等式 `|d(z,A) - d(z,B)| ≤ d(A,B) = t`。
分解の不等式があれば `d(z,C) ≤ (1-u) d(z,A) + u d(z,B)`。 -/
theorem oneSided_convex {dA dB dC t u : ℝ} (ht : 0 ≤ t)
    (hAB : dA ≤ t + dB) (hBA : dB ≤ t + dA)
    (hdec : DecompIneq 2 ((2 : ℝ) ^ dA) ((2 : ℝ) ^ dB) ((2 : ℝ) ^ dC) t u) :
    dC ≤ (1 - u) * dA + u * dB := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hc := oneIndex_core (q := 2) le_rfl (Real.rpow_pos_of_pos h2 dA)
    (Real.rpow_pos_of_pos h2 dB) (Real.rpow_pos_of_pos h2 dC) ht
    (by rw [Nat.cast_ofNat, ← Real.rpow_add h2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hAB)
    (by rw [Nat.cast_ofNat, ← Real.rpow_add h2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hBA) hdec
  rw [← Real.rpow_mul h2.le, ← Real.rpow_mul h2.le, ← Real.rpow_add h2] at hc
  have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hc
  linarith

end DIMENTION.ExteriorIdentity
