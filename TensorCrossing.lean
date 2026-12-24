import Mathlib

/-!
# TensorCrossing — 交差の分解から spectral point の線の距離の交差の不等式へ（計画書 PLAN_CROSSING.md §1.2、段 D2–D4）

原典：Euclidean geometry in the asymptotic spectrum of tensors、`curvature.tex` の Theorem
"Shifted crossing"（L21–38）と、そこから式 (C) を出す段（L113–150）。

内容
1. 土台の写し（元：TensorExtend.lean。定義は一字も変えず、証明ごと写した）。
2. D2 `factor_restricts`：切断に沿った分解 `T = Σ_{k<r} U·V` を持つテンソルは、
   中心 `c₁, c₂` を大きさ `r` の線で結ぶ網の制限（6 者が互いに異なる場合）。
3. D3 `crossing_finite`：有限の交差の不等式（極限を取る前）。仮定は
   `CrossDecomp K a b r₊ r₋`（`E_{X+X-}(a) ⊗ E_{Y+Y-}(b) = T₊ + T₋` を成分で書いたもの）。
4. D4 `crossingAt_of_shiftedAt`・`crossing_of_shifted`：分解の列 `ShiftedAt` から交差の不等式。
5. 自明な領域 `2tu ≤ |δ|` では仮定なしで成り立つこと（`crossing_trivial_spectral`）と、
   3 の仮定を満たす具体的な分解（`crossDecomp_trivial`、結論が三角不等式と合う確認
   `crossing_finite_trivial_by_triangle`）。`Crossing` は CurvatureMetric.lean からの写し。
コード中では `r₊, r₋` を `rP, rM`、`T₊, T₋` を `TP, TM` と書く（`₊` は識別子に使えないため）。

原典に無い限定・言い換え（備考）
- 分解の仮定は、原典の「平坦化の階数 ≤ r」ではなく、明示的な分解 `Σ_{k<r} U[(I,α),k] V[(J,β),k]`
  で置いた（計画書 §1.2 の 1：分解を具体的に作るので階数から取り直す必要がない）。
  体の上では両者は同値だが、その同値はこのファイルでは示していない。
- 添字は自然数の値で書き、範囲 `I, J < a`、`α, β < b` の上でだけ等式を要求する。
- 端子と中心が重なる場合は扱わない：`crossing_finite` 以降は、`{X+, X-, Y+, Y-, p, q}` と
  `{X+, X-, Y+, Y-, p', q'}` がそれぞれ互いに異なることを仮定する（計画書 §1.2 の D1 は未着手）。
- `ShiftedAt` の分解の大きさ `a, b, r₊, r₋` は 1 以上とし、`r_±` の増え方は上からの評価
  （`∀ ε > 0`、十分大きい `n` で `log₂ r ≤ n(√(S±δ)+ε)`）で置いた。原典の `2^{n√(S±δ)+o(n)}` に当たる。
  列の添字は `n : ℕ` そのもので、原典の目盛り `Λ_n` は使わない。
- **実体待ち**：`ShiftedCrossing K`・`ShiftedCrossingCore K` を満たす実体はこのファイルには無い。
  一般の m の交差の恒等式（計画書 A4・A5・B1・B2）と状態数の極限（C1–C4）が証明されれば、
  原典の構成（d_X = D(H) − 1、d_Y = D(E)、r_± = poly·D(E+H±s)）が実体になる。
  `δ ≥ 2tu` の側では自明な分解が `ShiftedAt` の実体になる（`shiftedAt_trivial`）。
-/

namespace DIMENTION.TensorCrossing

set_option linter.unusedSectionVars false

open Finset

/-! ## 1. 土台（写し、元：TensorExtend.lean） -/
/-- 当事者 `j` の局所次元が `n j` のテンソル（添字の組から `K` への関数）。 -/
abbrev Tensor (K : Type*) {J : Type*} (n : J → ℕ) := (∀ j, Fin (n j)) → K

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- 制限 `T' ≤ T`: 当事者ごとの行列 `A j : n' j × n j` を局所的に掛けて `T'` が得られる。 -/
def Restricts {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n) : Prop :=
  ∃ A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K,
    ∀ i', T' i' = ∑ i, (∏ j, A j (i' j) (i j)) * T i

/-- クロネッカー積。当事者ごとに添字 `Fin (n j * m j)` を対 `(Fin (n j), Fin (m j))` に分ける。 -/
def tprod {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) : Tensor K (fun j => n j * m j) :=
  fun i => T (fun j => (finProdFinEquiv.symm (i j)).1) * S (fun j => (finProdFinEquiv.symm (i j)).2)

/-- `S` 上では次元 `q`、`S` の外では次元 1 の形。 -/
def diagShape (S : Finset J) (q : ℕ) : J → ℕ := fun j => if j ∈ S then q else 1

variable (K) in
/-- `S` 上の GHZ テンソル: `S` の当事者の添字の値がすべて等しいとき 1、それ以外は 0。 -/
def diag (S : Finset J) (q : ℕ) : Tensor K (diagShape S q) :=
  fun i => if ∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) = (i k : ℕ) then 1 else 0

variable (K) in
/-- 当事者 `a, b` の間の EPR 対（`diag K {a, b} q`）。 -/
def wire (a b : J) (q : ℕ) : Tensor K (diagShape {a, b} q) := diag K {a, b} q

variable (K) in
/-- 単位テンソル（全当事者の次元 1、値 1）。 -/
def unitT : Tensor K (fun _ : J => 1) := fun _ => 1

theorem restricts_refl {n : J → ℕ} (T : Tensor K n) : Restricts T T := by
  refine ⟨fun j => (1 : Matrix (Fin (n j)) (Fin (n j)) K), fun i' => ?_⟩
  have h : ∀ i : ∀ j, Fin (n j),
      (∏ j, (1 : Matrix (Fin (n j)) (Fin (n j)) K) (i' j) (i j)) = if i' = i then 1 else 0 := by
    intro i
    by_cases hi : i' = i
    · subst hi; simp
    · rw [if_neg hi]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply_ne hj])
  simp [h]

theorem restricts_trans {n'' n' n : J → ℕ} {T'' : Tensor K n''} {T' : Tensor K n'}
    {T : Tensor K n} (h₁ : Restricts T'' T') (h₂ : Restricts T' T) : Restricts T'' T := by
  obtain ⟨B, hB⟩ := h₁
  obtain ⟨A, hA⟩ := h₂
  refine ⟨fun j => B j * A j, fun i'' => ?_⟩
  simp only [Matrix.mul_apply, Fintype.prod_sum, hB, hA, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem contract_of_sum {n' n : J → ℕ} {σ : Type*} (T : Tensor K n) (t : Finset σ)
    (v : σ → ∀ j, Fin (n j) → K) (hT : ∀ i, T i = ∑ s ∈ t, ∏ j, v s j (i j))
    (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K) (i' : ∀ j, Fin (n' j)) :
    ∑ i, (∏ j, A j (i' j) (i j)) * T i = ∑ s ∈ t, ∏ j, ∑ k, A j (i' j) k * v s j k := by
  simp only [hT, Finset.mul_sum, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib]

theorem sum_finProd {N₁ N₂ : ℕ} (f : Fin (N₁ * N₂) → K) :
    ∑ k, f k = ∑ y, ∑ z, f (finProdFinEquiv (y, z)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem sum_fin_one {N : ℕ} (hN : N = 1) (g : Fin N → K) : ∑ k, g k = g ⟨0, by omega⟩ := by
  subst hN; simp

def dker (S : Finset J) (s : ℕ) (j : J) (y : ℕ) : K := if j ∈ S then (if y = s then 1 else 0) else 1

theorem diag_eq_sum {S : Finset J} (hS : S.Nonempty) {q M : ℕ} (hM : q ≤ M)
    (i : ∀ j, Fin (diagShape S q j)) :
    diag K S q i = ∑ s ∈ range M, ∏ j, dker (K := K) S s j (i j) := by
  obtain ⟨j₀, hj₀⟩ := hS
  have hlt : ((i j₀ : ℕ)) < M := by
    have := (i j₀).2; simp only [diagShape, hj₀, if_true] at this; omega
  rw [Finset.sum_eq_single (i j₀ : ℕ)]
  · unfold diag
    split_ifs with h
    · symm; refine Finset.prod_eq_one fun j _ => ?_
      unfold dker
      split_ifs with hj hj'
      · rfl
      · exact absurd (h j hj j₀ hj₀) hj'
      · rfl
    · symm
      push Not at h
      obtain ⟨j, hj, k, hk, hjk⟩ := h
      by_cases hv : (i j : ℕ) = i j₀
      · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        unfold dker; rw [if_pos hk, if_neg]; intro h'; exact hjk (hv.trans h'.symm)
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        unfold dker; rw [if_pos hj, if_neg hv]
  · intro s _ hs
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    unfold dker; rw [if_pos hj₀, if_neg (Ne.symm hs)]
  · intro h; exact absurd (Finset.mem_range.mpr hlt) h

def unitMat (n : J → ℕ) (j : J) : Matrix (Fin 1) (Fin (n j)) K :=
  fun _ k => if (k : ℕ) = 0 then 1 else 0

theorem unit_restricts_diag {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    Restricts (unitT K) (diag K S q) := by
  have hpos : ∀ j, 0 < diagShape S q j := fun j => by unfold diagShape; split_ifs <;> omega
  let i₀ : ∀ j, Fin (diagShape S q j) := fun j => ⟨0, hpos j⟩
  refine ⟨unitMat (diagShape S q), fun i' => ?_⟩
  rw [contract_of_sum (diag K S q) (range q) (fun s j k => dker S s j k) (diag_eq_sum hS le_rfl)]
  have h1 : diag K S q i₀ = 1 := by unfold diag; rw [if_pos]; intro j _ k _; rfl
  rw [diag_eq_sum hS (le_refl q) i₀] at h1
  rw [show unitT K i' = 1 from rfl, ← h1]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single (⟨0, hpos j⟩ : Fin (diagShape S q j))]
  · simp [unitMat, i₀]
  · intro k hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [unitMat, this]


def subMat (S' : Finset J) (n' n : J → ℕ) (j : J) : Matrix (Fin (n' j)) (Fin (n j)) K :=
  fun x k => if j ∈ S' then (if (x : ℕ) = k then 1 else 0) else 1

theorem diag_restricts_diag {S' S : Finset J} (hsub : S' ⊆ S) (hS' : S'.Nonempty) {q' q : ℕ}
    (hq : q' ≤ q) : Restricts (diag K S' q') (diag K S q) := by
  have hS : S.Nonempty := hS'.mono hsub
  refine ⟨subMat S' (diagShape S' q') (diagShape S q), fun i' => ?_⟩
  rw [contract_of_sum (diag K S q) (range q) (fun s j k => dker S s j k) (diag_eq_sum hS le_rfl),
    diag_eq_sum hS' hq]
  refine Finset.sum_congr rfl fun s hs => Finset.prod_congr rfl fun j _ => ?_
  have hs' : s < q := Finset.mem_range.mp hs
  have hi := (i' j).2
  by_cases hj' : j ∈ S'
  · have hj : j ∈ S := hsub hj'
    have hx : (i' j : ℕ) < diagShape S q j := by
      simp only [diagShape, hj, hj', if_true] at hi ⊢; omega
    rw [Fintype.sum_eq_single (⟨i' j, hx⟩ : Fin (diagShape S q j))]
    · simp [subMat, dker, hj, hj']
    · intro k hk
      have : (i' j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [subMat, hj', this]
  · by_cases hj : j ∈ S
    · have hx : s < diagShape S q j := by simp only [diagShape, hj, if_true]; omega
      rw [Fintype.sum_eq_single (⟨s, hx⟩ : Fin (diagShape S q j))]
      · simp [subMat, dker, hj, hj']
      · intro k hk
        have : (k : ℕ) ≠ s := fun h => hk (Fin.ext h)
        simp [subMat, dker, hj, hj', this]
    · rw [sum_fin_one (by simp [diagShape, hj])]
      simp [subMat, dker, hj, hj']

theorem diag_restricts_sub {S' S : Finset J} (hsub : S' ⊆ S) (hS' : S'.Nonempty) (q : ℕ) :
    Restricts (diag K S' q) (diag K S q) := diag_restricts_diag hsub hS' le_rfl

theorem diag_restricts_le {S : Finset J} (hS : S.Nonempty) {q' q : ℕ} (hq : q' ≤ q) :
    Restricts (diag K S q') (diag K S q) := diag_restricts_diag subset_rfl hS hq

theorem tprod_eq_sum {n m : J → ℕ} {σ τ : Type*} (T : Tensor K n) (S : Tensor K m)
    (t : Finset σ) (t' : Finset τ) (v : σ → ∀ j, Fin (n j) → K) (w : τ → ∀ j, Fin (m j) → K)
    (hT : ∀ i, T i = ∑ s ∈ t, ∏ j, v s j (i j)) (hS : ∀ i, S i = ∑ u ∈ t', ∏ j, w u j (i j))
    (i : ∀ j, Fin (n j * m j)) :
    tprod T S i = ∑ p ∈ t ×ˢ t', ∏ j, (v p.1 j (finProdFinEquiv.symm (i j)).1 *
      w p.2 j (finProdFinEquiv.symm (i j)).2) := by
  unfold tprod
  rw [hT, hS, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tprod_wire_eq_sum (a b c : J) (q : ℕ) (i : ∀ j, Fin (diagShape {a, b} q j * diagShape {b, c} q j)) :
    tprod (wire K a b q) (wire K b c q) i = ∑ p ∈ range q ×ˢ range q,
      ∏ j, (dker (K := K) {a, b} p.1 j (finProdFinEquiv.symm (i j)).1 *
        dker (K := K) {b, c} p.2 j (finProdFinEquiv.symm (i j)).2) :=
  tprod_eq_sum _ _ _ _ (fun s j k => dker {a, b} s j k) (fun s j k => dker {b, c} s j k)
    (diag_eq_sum ⟨a, by simp⟩ le_rfl) (diag_eq_sum ⟨b, by simp⟩ le_rfl) i

def joinKer (a b c : J) (keep : Bool) (j : J) (x y z : ℕ) : K :=
  if j = a then (if x = y then 1 else 0)
  else if j = b then (if keep then (if x = y then 1 else 0) else 1) * (if y = z then 1 else 0)
  else if j = c then (if x = z then 1 else 0) else 1

def joinMat (a b c : J) (keep : Bool) (n' n m : J → ℕ) (j : J) :
    Matrix (Fin (n' j)) (Fin (n j * m j)) K :=
  fun x k => joinKer a b c keep j x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem join_local {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (keep : Bool) {q : ℕ}
    (n' : J → ℕ) (j : J) (x : Fin (n' j)) (_hx : (x : ℕ) < q) {s t : ℕ} (hs : s < q) (ht : t < q) :
    ∑ k, joinMat a b c keep n' (diagShape {a, b} q) (diagShape {b, c} q) j x k *
      (dker (K := K) {a, b} s j (finProdFinEquiv.symm k).1 *
        dker (K := K) {b, c} t j (finProdFinEquiv.symm k).2)
      = if j = a then (if (x : ℕ) = s then 1 else 0)
        else if j = b then (if keep then (if (x : ℕ) = s then 1 else 0) else 1) *
          (if s = t then 1 else 0)
        else if j = c then (if (x : ℕ) = t then 1 else 0) else 1 := by
  rw [sum_finProd]
  simp only [joinMat, Equiv.symm_apply_apply]
  by_cases hja : j = a
  · subst hja
    have h1 : s < diagShape {j, b} q j := by simp [diagShape]; omega
    rw [Fintype.sum_eq_single (⟨s, h1⟩ : Fin _)]
    · rw [sum_fin_one (by simp [diagShape, hab, hac])]
      simp [joinKer, dker, hab, hac]
    · intro y hy
      have : (y : ℕ) ≠ s := fun h => hy (Fin.ext h)
      simp [joinKer, dker, this]
  · by_cases hjb : j = b
    · subst hjb
      have h1 : s < diagShape {a, j} q j := by simp [diagShape]; omega
      have h2 : t < diagShape {j, c} q j := by simp [diagShape]; omega
      rw [Fintype.sum_eq_single (⟨s, h1⟩ : Fin _)]
      · rw [Fintype.sum_eq_single (⟨t, h2⟩ : Fin _)]
        · simp [joinKer, dker, hja]
        · intro z hz
          have : (z : ℕ) ≠ t := fun h => hz (Fin.ext h)
          simp [joinKer, dker, this]
      · intro y hy
        have : (y : ℕ) ≠ s := fun h => hy (Fin.ext h)
        simp [joinKer, dker, this]
    · by_cases hjc : j = c
      · subst hjc
        have h2 : t < diagShape {b, j} q j := by simp [diagShape]; omega
        rw [sum_fin_one (by simp [diagShape, hja, hjb])]
        rw [Fintype.sum_eq_single (⟨t, h2⟩ : Fin _)]
        · simp [joinKer, dker, hja, hjb]
        · intro z hz
          have : (z : ℕ) ≠ t := fun h => hz (Fin.ext h)
          simp [joinKer, dker, this]
      · rw [sum_fin_one (by simp [diagShape, hja, hjb])]
        rw [sum_fin_one (by simp [diagShape, hjc, hjb])]
        simp [joinKer, dker, hja, hjb, hjc]

theorem val_lt_of_shape {S : Finset J} {q : ℕ} (hq : 1 ≤ q) (j : J) (x : Fin (diagShape S q j)) :
    (x : ℕ) < q := by
  have := x.2; unfold diagShape at this; split_ifs at this <;> omega

theorem wire_join {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (q : ℕ) :
    Restricts (wire K a c q) (tprod (wire K a b q) (wire K b c q)) := by
  refine ⟨joinMat a b c false (diagShape {a, c} q) (diagShape {a, b} q) (diagShape {b, c} q),
    fun i' => ?_⟩
  rw [contract_of_sum (tprod (wire K a b q) (wire K b c q)) (range q ×ˢ range q)
      (fun p j (k : Fin (diagShape {a, b} q j * diagShape {b, c} q j)) =>
        dker (K := K) {a, b} p.1 j (finProdFinEquiv.symm k).1 *
      dker (K := K) {b, c} p.2 j (finProdFinEquiv.symm k).2) (tprod_wire_eq_sum a b c q),
    wire, diag_eq_sum ⟨a, by simp⟩ le_rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.mp hs
  have hq : 1 ≤ q := by omega
  rw [Finset.sum_eq_single s]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [join_local hab hbc hac false _ j (i' j) (val_lt_of_shape hq j _) hs' hs']
    by_cases hja : j = a
    · subst hja; simp [dker]
    · by_cases hjb : j = b
      · subst hjb; simp [dker, hja, hbc]
      · by_cases hjc : j = c
        · subst hjc; simp [dker, hja, hjb]
        · simp [dker, hja, hjb, hjc]
  · intro t ht hts
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    rw [join_local hab hbc hac false _ b (i' b) (val_lt_of_shape hq b _) hs'
      (Finset.mem_range.mp ht)]
    simp [Ne.symm hab, Ne.symm hts]
  · intro h; exact absurd hs h

/-- ブロック直和。全座標が `n j` 未満なら `T`、全座標が `n j` 以上なら `S`（`n j` を引いた値）、それ以外は 0。
備考: 原典の直和と一致するのは `J` が空でないとき（`dsum_eq_pad` 参照）。 -/
def dsum {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) : Tensor K (fun j => n j + m j) :=
  fun i =>
    if h : ∀ j, (i j : ℕ) < n j then T (fun j => ⟨i j, h j⟩)
    else if h' : ∀ j, n j ≤ (i j : ℕ) then
      S (fun j => ⟨(i j : ℕ) - n j, by have h1 : (i j : ℕ) < n j + m j := (i j).2; have := h' j; omega⟩)
    else 0

variable (K J) in
/-- スペクトル点: 非負・制限で単調・積で乗法的・直和で加法的、単位で 1、零で 0。 -/
structure SpectralPoint where
  F : ∀ {n : J → ℕ}, Tensor K n → ℝ
  nonneg : ∀ {n : J → ℕ} (T : Tensor K n), 0 ≤ F T
  mono : ∀ {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n), Restricts T' T → F T' ≤ F T
  mul : ∀ {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m), F (tprod T S) = F T * F S
  add : ∀ {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m), F (dsum T S) = F T + F S
  unit : F (unitT K) = 1
  zero : ∀ n : J → ℕ, F (0 : Tensor K n) = 0

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 当事者間の距離 `d(a, b) = log₂ F(EPR_{ab})`。 -/
noncomputable def d (a b : J) : ℝ := Real.logb 2 (P.F (wire K a b 2))

/-- 当事者集合の大きさ `δ(S) = log₂ F(GHZ_S)`。 -/
noncomputable def δ (S : Finset J) : ℝ := Real.logb 2 (P.F (diag K S 2))

theorem F_diag_ge_one {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ P.F (diag K S q) := by
  have := P.mono _ _ (unit_restricts_diag (K := K) hS hq)
  rwa [P.unit] at this

theorem F_wire_ge_one (a b : J) {q : ℕ} (hq : 1 ≤ q) : 1 ≤ P.F (wire K a b q) :=
  P.F_diag_ge_one ⟨a, by simp⟩ hq

theorem d_triangle {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    P.d a c ≤ P.d a b + P.d b c := by
  have h1 := P.F_wire_ge_one (K := K) a b one_le_two
  have h2 := P.F_wire_ge_one (K := K) b c one_le_two
  have h3 := P.F_wire_ge_one (K := K) a c one_le_two
  unfold d
  rw [← Real.logb_mul (by positivity) (by positivity), ← P.mul]
  exact Real.logb_le_logb_of_le one_lt_two (by positivity)
    (P.mono _ _ (wire_join hab hbc hac 2))

end SpectralPoint

def padL {n : J → ℕ} (T : Tensor K n) (m : J → ℕ) : Tensor K (fun j => n j + m j) :=
  fun i => if h : ∀ j, (i j : ℕ) < n j then T (fun j => ⟨i j, h j⟩) else 0

def padR (n : J → ℕ) {m : J → ℕ} (S : Tensor K m) : Tensor K (fun j => n j + m j) :=
  fun i => if h' : ∀ j, n j ≤ (i j : ℕ) then
      S (fun j => ⟨(i j : ℕ) - n j, by
        have h1 : (i j : ℕ) < n j + m j := (i j).2; have := h' j; omega⟩)
    else 0

theorem dsum_eq_pad [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    dsum T S = padL T m + padR n S := by
  funext i
  simp only [dsum, padL, padR, Pi.add_apply]
  by_cases h : ∀ j, (i j : ℕ) < n j
  · have h' : ¬ ∀ j, n j ≤ (i j : ℕ) := by
      intro h'; obtain ⟨j⟩ := ‹Nonempty J›; have := h j; have := h' j; omega
    rw [dif_pos h, dif_pos h, dif_neg h', add_zero]
  · rw [dif_neg h, dif_neg h, zero_add]

section DiagScale

/-- 選択による制限：当事者ごとに添字を 1 つ選ぶ写像 `κ j` で `T'` の値が `T` の値に等しければ、
`T'` は `T` の制限（各行がちょうど 1 つの 1 を持つ行列）。 -/
theorem restricts_of_select {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (κ : ∀ j, Fin (n' j) → Fin (n j)) (h : ∀ i', T' i' = T (fun j => κ j (i' j))) :
    Restricts T' T := by
  refine ⟨fun j x k => if k = κ j x then 1 else 0, fun i' => ?_⟩
  rw [h, Fintype.sum_eq_single (fun j => κ j (i' j))]
  · simp
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    have hj' : i j ≠ κ j (i' j) := hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj']), zero_mul]

theorem diagShape_mul (S : Finset J) (q q' : ℕ) (j : J) :
    diagShape S (q * q') j = diagShape S q j * diagShape S q' j := by
  unfold diagShape; split_ifs <;> simp

theorem diagShape_one (S : Finset J) (j : J) : diagShape S 1 j = 1 := by
  unfold diagShape; split_ifs <;> rfl

theorem tprod_diag_val {S : Finset J} {q q' : ℕ} {j : J} (hj : j ∈ S)
    (x : Fin (diagShape S q j * diagShape S q' j)) :
    ((finProdFinEquiv.symm x).1 : ℕ) = x / q' ∧ ((finProdFinEquiv.symm x).2 : ℕ) = x % q' := by
  have e : diagShape S q' j = q' := by simp [diagShape, hj]
  show (x : ℕ) / diagShape S q' j = x / q' ∧ (x : ℕ) % diagShape S q' j = x % q'
  exact ⟨congrArg (fun t => (x : ℕ) / t) e, congrArg (fun t => (x : ℕ) % t) e⟩

theorem diag_mul_apply (S : Finset J) (q q' : ℕ) (i : ∀ j, Fin (diagShape S (q * q') j)) :
    diag K S (q * q') i =
      tprod (diag K S q) (diag K S q') (fun j => Fin.cast (diagShape_mul S q q' j) (i j)) := by
  have hv : ∀ j ∈ S,
      ((finProdFinEquiv.symm (Fin.cast (diagShape_mul S q q' j) (i j))).1 : ℕ) = (i j : ℕ) / q' ∧
      ((finProdFinEquiv.symm (Fin.cast (diagShape_mul S q q' j) (i j))).2 : ℕ) = (i j : ℕ) % q' :=
    fun j hj => by
      have := tprod_diag_val (q := q) (q' := q') hj (Fin.cast (diagShape_mul S q q' j) (i j))
      simpa using this
  simp only [tprod, diag]
  by_cases h : ∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) = i k
  · rw [if_pos h, if_pos, if_pos, mul_one] <;> intro j hj k hk <;>
      first
      | rw [(hv j hj).1, (hv k hk).1, h j hj k hk]
      | rw [(hv j hj).2, (hv k hk).2, h j hj k hk]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hj, k, hk, hjk⟩ := h
    split_ifs with h1 h2 <;> try simp
    exfalso
    have e1 := h1 j hj k hk
    have e2 := h2 j hj k hk
    rw [(hv j hj).1, (hv k hk).1] at e1
    rw [(hv j hj).2, (hv k hk).2] at e2
    exact hjk (by rw [← Nat.div_add_mod (i j : ℕ) q', ← Nat.div_add_mod (i k : ℕ) q', e1, e2])

/-- 対角テンソルの積：`diag S (q q')` と `diag S q ⊗ diag S q'` は互いに制限。 -/
theorem diag_mul_restricts (S : Finset J) (q q' : ℕ) :
    Restricts (diag K S (q * q')) (tprod (diag K S q) (diag K S q')) ∧
      Restricts (tprod (diag K S q) (diag K S q')) (diag K S (q * q')) := by
  refine ⟨restricts_of_select _ _ (fun j x => Fin.cast (diagShape_mul S q q' j) x)
    (diag_mul_apply S q q'), restricts_of_select _ _
      (fun j x => Fin.cast (diagShape_mul S q q' j).symm x) fun i' => ?_⟩
  rw [diag_mul_apply S q q']
  rfl

end DiagScale

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem F_eq_one {n : J → ℕ} (T : Tensor K n) (hn : ∀ j, n j = 1) (hT : ∀ i, T i = 1) :
    P.F T = 1 := by
  rw [← P.unit]
  apply le_antisymm
  · exact P.mono _ _ (restricts_of_select _ _ (fun _ _ => ⟨0, Nat.one_pos⟩) fun i => by
      rw [hT]; rfl)
  · exact P.mono _ _ (restricts_of_select _ _ (fun j _ => ⟨0, by rw [hn j]; exact Nat.one_pos⟩)
      fun i => by rw [hT]; rfl)

theorem F_diag_one (S : Finset J) : P.F (diag K S 1) = 1 :=
  P.F_eq_one _ (diagShape_one S) fun i => by
    unfold diag; rw [if_pos]; intro j _ k _
    have h1 : (i j : ℕ) < 1 := lt_of_lt_of_eq (i j).2 (diagShape_one S j)
    have h2 : (i k : ℕ) < 1 := lt_of_lt_of_eq (i k).2 (diagShape_one S k)
    omega

theorem F_diag_empty (q : ℕ) : P.F (diag K (∅ : Finset J) q) = 1 :=
  P.F_eq_one _ (fun j => by simp [diagShape]) fun i => by unfold diag; rw [if_pos]; simp

theorem F_diag_mul (S : Finset J) (q q' : ℕ) :
    P.F (diag K S (q * q')) = P.F (diag K S q) * P.F (diag K S q') := by
  obtain ⟨h1, h2⟩ := diag_mul_restricts (K := K) S q q'
  rw [← P.mul]
  exact le_antisymm (P.mono _ _ h1) (P.mono _ _ h2)

theorem F_diag_pow (S : Finset J) (q k : ℕ) :
    P.F (diag K S (q ^ k)) = P.F (diag K S q) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact P.F_diag_one S
  | succ k ih => rw [pow_succ q k, P.F_diag_mul, ih, pow_succ]

theorem F_diag_mono {S : Finset J} (hS : S.Nonempty) {q q' : ℕ} (h : q ≤ q') :
    P.F (diag K S q) ≤ P.F (diag K S q') :=
  P.mono _ _ (diag_restricts_le hS h)

theorem logF_diag_pow (S : Finset J) (q k : ℕ) :
    Real.logb 2 (P.F (diag K S (q ^ k))) = k * Real.logb 2 (P.F (diag K S q)) := by
  rw [P.F_diag_pow, Real.logb_pow]

theorem logF_diag_mono {S : Finset J} (hS : S.Nonempty) {q q' : ℕ} (hq : 1 ≤ q) (h : q ≤ q') :
    Real.logb 2 (P.F (diag K S q)) ≤ Real.logb 2 (P.F (diag K S q')) :=
  Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one hS hq))
    (P.F_diag_mono hS h)

/-- 対角テンソルの値の尺度 `log₂ F(Δ_S(q)) = δ(S) log₂ q`（prices.tex L59–62）。 -/
theorem logF_diag {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    Real.logb 2 (P.F (diag K S q)) = P.δ S * Real.logb 2 q := by
  have hδ : 0 ≤ P.δ S := Real.logb_nonneg one_lt_two (P.F_diag_ge_one hS one_le_two)
  have h2pow : ∀ a : ℕ, Real.logb 2 (P.F (diag K S (2 ^ a))) = a * P.δ S := fun a => by
    rw [P.logF_diag_pow]; rfl
  have hlog2 : ∀ a : ℕ, Real.logb 2 ((2 : ℝ) ^ a) = a := fun a => by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hqk : ∀ k : ℕ, Real.logb 2 ((q : ℝ) ^ k) = k * Real.logb 2 q := fun k =>
    Real.logb_pow _ _ _
  have key : ∀ k : ℕ, |(k : ℝ) * Real.logb 2 (P.F (diag K S q)) -
      k * (P.δ S * Real.logb 2 q)| ≤ P.δ S := by
    intro k
    have hqk0 : q ^ k ≠ 0 := pow_ne_zero _ (by omega)
    have h1 : 2 ^ Nat.log 2 (q ^ k) ≤ q ^ k := Nat.pow_log_le_self 2 hqk0
    have h2 : q ^ k ≤ 2 ^ (Nat.log 2 (q ^ k) + 1) :=
      (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have u1 : ((Nat.log 2 (q ^ k) : ℕ) : ℝ) * P.δ S ≤
        k * Real.logb 2 (P.F (diag K S q)) := by
      rw [← h2pow (Nat.log 2 (q ^ k)), ← P.logF_diag_pow S q k]
      exact P.logF_diag_mono hS Nat.one_le_two_pow h1
    have u2 : (k : ℝ) * Real.logb 2 (P.F (diag K S q)) ≤
        ((Nat.log 2 (q ^ k) + 1 : ℕ) : ℝ) * P.δ S := by
      rw [← h2pow (Nat.log 2 (q ^ k) + 1), ← P.logF_diag_pow S q k]
      exact P.logF_diag_mono hS (Nat.one_le_pow _ _ (by omega)) h2
    have r1 : ((Nat.log 2 (q ^ k) : ℕ) : ℝ) ≤ k * Real.logb 2 q := by
      rw [← hlog2 (Nat.log 2 (q ^ k)), ← hqk k]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast h1)
    have r2 : (k : ℝ) * Real.logb 2 q ≤ ((Nat.log 2 (q ^ k) + 1 : ℕ) : ℝ) := by
      rw [← hlog2 (Nat.log 2 (q ^ k) + 1), ← hqk k]
      have hq0 : (0 : ℝ) < (q : ℝ) ^ k := by
        have : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        positivity
      exact Real.logb_le_logb_of_le one_lt_two hq0 (by exact_mod_cast h2)
    push_cast at u2 r2
    rw [abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_right r1 hδ, mul_le_mul_of_nonneg_right r2 hδ]
  have hdiff : Real.logb 2 (P.F (diag K S q)) - P.δ S * Real.logb 2 q = 0 := by
    by_contra hne
    have he : 0 < |Real.logb 2 (P.F (diag K S q)) - P.δ S * Real.logb 2 q| := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt
      (P.δ S / |Real.logb 2 (P.F (diag K S q)) - P.δ S * Real.logb 2 q|)
    have h := key k
    rw [← mul_sub, abs_mul, Nat.abs_cast] at h
    rw [div_lt_iff₀ he] at hk
    linarith
  linarith

/-- 尺度の指数の形：`F(Δ_S(q)) = q^{δ(S)}`。 -/
theorem F_diag_eq_rpow {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    P.F (diag K S q) = (q : ℝ) ^ P.δ S := by
  have hF : 0 < P.F (diag K S q) := lt_of_lt_of_le one_pos (P.F_diag_ge_one hS hq)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have e1 : (q : ℝ) ^ P.δ S = (2 : ℝ) ^ (P.δ S * Real.logb 2 q) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hq']
  rw [e1, ← P.logF_diag hS hq, Real.rpow_logb (by norm_num) (by norm_num) hF]

/-- 線の値：`F(E_{ab}(q)) = q^{d(a,b)}`。 -/
theorem F_wire_eq_rpow (a b : J) {q : ℕ} (hq : 1 ≤ q) :
    P.F (wire K a b q) = (q : ℝ) ^ P.d a b :=
  P.F_diag_eq_rpow ⟨a, by simp⟩ hq

end SpectralPoint

/-- T3（前半）：同じ形の普通の和 `X + Y` は直和 `dsum X Y` の制限（`J` が空でないとき）。
各当事者で行列 `[1 1]`（`x` と `n j + x` の両方を拾う）。 -/
theorem add_restricts_dsum [Nonempty J] {n : J → ℕ} (X Y : Tensor K n) :
    Restricts (X + Y) (dsum X Y) := by
  refine ⟨fun j x k => (if (k : ℕ) = x then 1 else 0) + (if (k : ℕ) = n j + x then 1 else 0),
    fun i' => ?_⟩
  have hpos : ∀ j, 0 < n j := fun j => Nat.pos_of_ne_zero (fun h => by have := (i' j).2; omega)
  rw [dsum_eq_pad]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_eq_single (fun j => Fin.castAdd (n j) (i' j))]
    · have : ∀ j, ((if ((Fin.castAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) = i' j then (1 : K) else 0)
          + (if ((Fin.castAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) = n j + i' j then 1 else 0))
          = 1 := by
        intro j; have := hpos j
        rw [Fin.val_castAdd, if_pos rfl, if_neg (by omega), add_zero]
      rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_const_one, one_mul]
      simp [padL]
    · intro i hi
      unfold padL
      split_ifs with h
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have h1 : (i j : ℕ) ≠ i' j := fun e => hj (Fin.ext (by simpa using e))
        have h2 : (i j : ℕ) ≠ n j + i' j := by have := h j; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h1, h2]), zero_mul]
      · rw [mul_zero]
  · rw [Fintype.sum_eq_single (fun j => Fin.natAdd (n j) (i' j))]
    · have : ∀ j, ((if ((Fin.natAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) = i' j then (1 : K) else 0)
          + (if ((Fin.natAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) = n j + i' j then 1 else 0))
          = 1 := by
        intro j; have := hpos j
        rw [Fin.val_natAdd, if_neg (by omega), if_pos rfl, zero_add]
      rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_const_one, one_mul]
      simp [padR]
    · intro i hi
      unfold padR
      split_ifs with h
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have h1 : (i j : ℕ) ≠ n j + i' j := fun e => hj (Fin.ext (by rw [Fin.val_natAdd]; exact e))
        have h2 : (i j : ℕ) ≠ i' j := by have := h j; have := (i' j).2; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h1, h2]), zero_mul]
      · rw [mul_zero]

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem d_comm (a b : J) : P.d a b = P.d b a := by
  unfold d wire; rw [Finset.pair_comm]

/-- spectral point があれば `J` は空でない（`J` が空だと `dsum unitT unitT` が `unitT` の制限になり、
`2 ≤ 1` が出る）。 -/
theorem nonempty (P : SpectralPoint K J) : Nonempty J := by
  by_contra hJ
  rw [not_nonempty_iff] at hJ
  have hr : Restricts (dsum (unitT K) (unitT K)) (unitT (K := K) (J := J)) := by
    refine ⟨fun j => isEmptyElim j, fun i' => ?_⟩
    simp [dsum, unitT, Finset.univ_eq_empty]
  have := P.mono _ _ hr
  rw [P.add, P.unit] at this
  norm_num at this

/-- T3：普通の和の劣加法性 `F(X + Y) ≤ F X + F Y`（仮定なし。`J` が空でないことは `P` から出る）。 -/
theorem F_add_le {n : J → ℕ} (X Y : Tensor K n) : P.F (X + Y) ≤ P.F X + P.F Y := by
  haveI := P.nonempty
  exact (P.mono _ _ (add_restricts_dsum X Y)).trans_eq (P.add X Y)

end SpectralPoint

theorem sum_dker {S : Finset J} {q h : ℕ} (hh : h < q) (j : J) (f : ℕ → K) :
    ∑ y : Fin (diagShape S q j), f y * dker (K := K) S h j y = f (if j ∈ S then h else 0) := by
  by_cases hj : j ∈ S
  · have hx : h < diagShape S q j := by simp [diagShape, hj, hh]
    rw [Fintype.sum_eq_single ⟨h, hx⟩]
    · simp [dker, hj]
    · intro y hy
      have : (y : ℕ) ≠ h := fun e => hy (Fin.ext e)
      simp [dker, hj, this]
  · rw [sum_fin_one (by simp [diagShape, hj])]; simp [dker, hj]

theorem pair_cond (a b : J) (v : J → ℕ) :
    (∀ j ∈ ({a, b} : Finset J), ∀ k ∈ ({a, b} : Finset J), v j = v k) ↔ v a = v b := by
  constructor
  · intro h; exact h a (by simp) b (by simp)
  · intro h j hj k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [h]

theorem wire_apply (a b : J) (q : ℕ) (f : ∀ j, Fin (diagShape ({a, b} : Finset J) q j)) :
    wire K a b q f = if (f a : ℕ) = f b then 1 else 0 := by
  unfold wire diag; exact if_congr (pair_cond a b _) rfl rfl

/-! ## 2. 網への制限（計画書 D2） -/

section Network

/-- 5 重の積 `((((W₁ ⊗ W₂) ⊗ W₃) ⊗ W₄) ⊗ W₅)` の局所核から作る行列。目標の添字は値 `x`、
源の添字は 5 つの成分の値。 -/
def kerMat5 {n m₁ m₂ m₃ m₄ m₅ : J → ℕ} (κ : J → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) (j : J) :
    Matrix (Fin (n j)) (Fin (m₁ j * m₂ j * m₃ j * m₄ j * m₅ j)) K :=
  fun x k =>
    κ j x
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm
        (finProdFinEquiv.symm k).1).1).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm
        (finProdFinEquiv.symm k).1).1).1).2
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).2
      (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2
      (finProdFinEquiv.symm k).2

/-- 1 層ずつはがす：積の最後の成分が対角の核 `dker` で決まる和。 -/
theorem peel {d : ℕ} {S : Finset J} {q s : ℕ} (hs : s < q) (j : J) (Φ : Fin d → ℕ → K)
    (G : Fin (d * diagShape S q j) → K)
    (hG : ∀ k, G k = Φ (finProdFinEquiv.symm k).1 ((finProdFinEquiv.symm k).2 : ℕ) *
      dker (K := K) S s j ((finProdFinEquiv.symm k).2 : ℕ)) :
    ∑ k, G k = ∑ y, Φ y (if j ∈ S then s else 0) := by
  rw [sum_finProd]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [hG, Equiv.symm_apply_apply]
  exact sum_dker hs j (Φ y)

/-- 対角の 5 重の積を局所核で縮約すると、共通ラベル `(s₁, …, s₅)` の和になる。 -/
theorem contract_tprod5_diag {n : J → ℕ} {S₁ S₂ S₃ S₄ S₅ : Finset J} (h₁ : S₁.Nonempty)
    (h₂ : S₂.Nonempty) (h₃ : S₃.Nonempty) (h₄ : S₄.Nonempty) (h₅ : S₅.Nonempty)
    (q₁ q₂ q₃ q₄ q₅ : ℕ) (κ : J → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) (i' : ∀ j, Fin (n j)) :
    ∑ i, (∏ j, kerMat5 (n := n) (m₁ := diagShape S₁ q₁) (m₂ := diagShape S₂ q₂)
        (m₃ := diagShape S₃ q₃) (m₄ := diagShape S₄ q₄) (m₅ := diagShape S₅ q₅) κ j (i' j) (i j)) *
        tprod (tprod (tprod (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃)) (diag K S₄ q₄))
          (diag K S₅ q₅) i
      = ∑ s₁ ∈ range q₁, ∑ s₂ ∈ range q₂, ∑ s₃ ∈ range q₃, ∑ s₄ ∈ range q₄, ∑ s₅ ∈ range q₅,
          ∏ j, κ j (i' j) (if j ∈ S₁ then s₁ else 0) (if j ∈ S₂ then s₂ else 0)
            (if j ∈ S₃ then s₃ else 0) (if j ∈ S₄ then s₄ else 0) (if j ∈ S₅ then s₅ else 0) := by
  have e12 := tprod_eq_sum (diag K S₁ q₁) (diag K S₂ q₂) (range q₁) (range q₂)
    (fun s j k => dker (K := K) S₁ s j k) (fun s j k => dker (K := K) S₂ s j k)
    (diag_eq_sum h₁ le_rfl) (diag_eq_sum h₂ le_rfl)
  have e123 := tprod_eq_sum (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃)
    (range q₁ ×ˢ range q₂) (range q₃)
    (fun (p : ℕ × ℕ) j (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j)) =>
      dker (K := K) S₁ p.1 j (finProdFinEquiv.symm k).1 *
        dker (K := K) S₂ p.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₃ s j k) e12 (diag_eq_sum h₃ le_rfl)
  have e1234 := tprod_eq_sum (tprod (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃))
    (diag K S₄ q₄) ((range q₁ ×ˢ range q₂) ×ˢ range q₃) (range q₄)
    (fun (p : (ℕ × ℕ) × ℕ) j
        (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j * diagShape S₃ q₃ j)) =>
      dker (K := K) S₁ p.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 *
        dker (K := K) S₂ p.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₃ p.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₄ s j k) e123 (diag_eq_sum h₄ le_rfl)
  have e12345 := tprod_eq_sum
    (tprod (tprod (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃)) (diag K S₄ q₄))
    (diag K S₅ q₅) (((range q₁ ×ˢ range q₂) ×ˢ range q₃) ×ˢ range q₄) (range q₅)
    (fun (p : ((ℕ × ℕ) × ℕ) × ℕ) j
        (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j * diagShape S₃ q₃ j *
          diagShape S₄ q₄ j)) =>
      dker (K := K) S₁ p.1.1.1 j
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).1 *
        dker (K := K) S₂ p.1.1.2 j
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).2 *
      dker (K := K) S₃ p.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₄ p.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₅ s j k) e1234 (diag_eq_sum h₅ le_rfl)
  rw [contract_of_sum _ ((((range q₁ ×ˢ range q₂) ×ˢ range q₃) ×ˢ range q₄) ×ˢ range q₅)
    (fun (p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) j
        (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j * diagShape S₃ q₃ j *
          diagShape S₄ q₄ j * diagShape S₅ q₅ j)) =>
      dker (K := K) S₁ p.1.1.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm
          (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).1).1 *
        dker (K := K) S₂ p.1.1.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm
          (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).1).2 *
      dker (K := K) S₃ p.1.1.2 j
        (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).2 *
      dker (K := K) S₄ p.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₅ p.2 j (finProdFinEquiv.symm k).2) e12345,
    Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun s₁ hs₁ => Finset.sum_congr rfl fun s₂ hs₂ =>
    Finset.sum_congr rfl fun s₃ hs₃ => Finset.sum_congr rfl fun s₄ hs₄ =>
    Finset.sum_congr rfl fun s₅ hs₅ => Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.mem_range] at hs₁ hs₂ hs₃ hs₄ hs₅
  set x := ((i' j : Fin (n j)) : ℕ)
  rw [peel (S := S₅) hs₅ j (fun y z => κ j x
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1).2
      (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 (finProdFinEquiv.symm y).2 z *
      (dker (K := K) S₁ s₁ j
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1).1 *
        dker (K := K) S₂ s₂ j
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1).2 *
      dker (K := K) S₃ s₃ j (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 *
      dker (K := K) S₄ s₄ j (finProdFinEquiv.symm y).2)) _ (fun k => by simp only [kerMat5]; ring)]
  rw [peel (S := S₄) hs₄ j (fun y z => κ j x
      (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 (finProdFinEquiv.symm y).2 z
      (if j ∈ S₅ then s₅ else 0) *
      (dker (K := K) S₁ s₁ j (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 *
        dker (K := K) S₂ s₂ j (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 *
      dker (K := K) S₃ s₃ j (finProdFinEquiv.symm y).2)) _ (fun k => by ring)]
  rw [peel (S := S₃) hs₃ j (fun y z => κ j x
      (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2 z
      (if j ∈ S₄ then s₄ else 0) (if j ∈ S₅ then s₅ else 0) *
      (dker (K := K) S₁ s₁ j (finProdFinEquiv.symm y).1 *
        dker (K := K) S₂ s₂ j (finProdFinEquiv.symm y).2)) _ (fun k => by ring)]
  rw [peel (S := S₂) hs₂ j (fun y z => κ j x y z (if j ∈ S₃ then s₃ else 0)
      (if j ∈ S₄ then s₄ else 0) (if j ∈ S₅ then s₅ else 0) *
      dker (K := K) S₁ s₁ j y) _ (fun k => by ring)]
  exact sum_dker hs₁ j (fun y => κ j x y (if j ∈ S₂ then s₂ else 0) (if j ∈ S₃ then s₃ else 0)
      (if j ∈ S₄ then s₄ else 0) (if j ∈ S₅ then s₅ else 0))

end Network

section Network2

variable (K) in
/-- 網（計画書 §1.2 の 1）：端子 `A₁, A₂` を中心 `C₁` に、端子 `B₁, B₂` を中心 `C₂` に線で結び、
`C₁–C₂` を大きさ `r` の線で結ぶ。 -/
def net (A₁ A₂ B₁ B₂ C₁ C₂ : J) (q₁ q₂ r q₄ q₅ : ℕ) :=
  tprod (tprod (tprod (tprod (wire K A₁ C₁ q₁) (wire K A₂ C₁ q₂)) (wire K C₁ C₂ r))
    (wire K B₁ C₂ q₄)) (wire K B₂ C₂ q₅)

/-- 網から分解されたテンソルを取り出す局所核：端子では恒等、`C₁` で `U`、`C₂` で `V` を縮約。 -/
def netKer (U V : ℕ → ℕ → ℕ → K) (A₁ A₂ B₁ B₂ C₁ C₂ : J) (j : J) (x c₁ c₂ c₃ c₄ c₅ : ℕ) : K :=
  if j = A₁ then (if x = c₁ then 1 else 0)
  else if j = A₂ then (if x = c₂ then 1 else 0)
  else if j = B₁ then (if x = c₄ then 1 else 0)
  else if j = B₂ then (if x = c₅ then 1 else 0)
  else if j = C₁ then U c₁ c₂ c₃
  else if j = C₂ then V c₄ c₅ c₃
  else 1

/-- 6 者の外で 1 になる関数の積。 -/
theorem prod_six {a b c d e f : J} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hcd : c ≠ d)
    (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) (g : J → K)
    (hg : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → j ≠ e → j ≠ f → g j = 1) :
    ∏ j, g j = g a * g b * g c * g d * g e * g f := by
  rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c, d, e, f} : Finset J)) (fun j _ hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hg j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2)]
  rw [prod_insert (by simp [hab, hac, had, hae, haf]), prod_insert (by simp [hbc, hbd, hbe, hbf]),
    prod_insert (by simp [hcd, hce, hcf]), prod_insert (by simp [hde, hdf]),
    prod_insert (by simp [hef]), prod_singleton]
  ring

theorem sum_delta_one {N k : ℕ} (hk : k < N) (F : ℕ → K) :
    ∑ h ∈ range N, (if k = h then 1 else 0) * F h = F k := by
  rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp
  · intro h _ hh; simp [Ne.symm hh]

/-- D2（計画書 §1.2 の 1）：切断 `{A₁, A₂} | {B₁, B₂}` に沿った大きさ `r` の分解
`T = Σ_{k<r} U(A₁, A₂; k) V(B₁, B₂; k)` を持つテンソルは、網 `net` の制限。
6 者が互いに異なり、端子の局所次元が線の大きさ以下のとき。 -/
theorem factor_restricts {n : J → ℕ} {A₁ A₂ B₁ B₂ C₁ C₂ : J} (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ B₁)
    (h14 : A₁ ≠ B₂) (h15 : A₁ ≠ C₁) (h16 : A₁ ≠ C₂) (h23 : A₂ ≠ B₁) (h24 : A₂ ≠ B₂)
    (h25 : A₂ ≠ C₁) (h26 : A₂ ≠ C₂) (h34 : B₁ ≠ B₂) (h35 : B₁ ≠ C₁) (h36 : B₁ ≠ C₂)
    (h45 : B₂ ≠ C₁) (h46 : B₂ ≠ C₂) (h56 : C₁ ≠ C₂)
    {q₁ q₂ r q₄ q₅ : ℕ} (hn₁ : n A₁ ≤ q₁) (hn₂ : n A₂ ≤ q₂) (hn₄ : n B₁ ≤ q₄) (hn₅ : n B₂ ≤ q₅)
    (U V : ℕ → ℕ → ℕ → K) (T : Tensor K n)
    (hT : ∀ i, T i = ∑ k ∈ range r, U (i A₁) (i A₂) k * V (i B₁) (i B₂) k) :
    Restricts T (net K A₁ A₂ B₁ B₂ C₁ C₂ q₁ q₂ r q₄ q₅) := by
  refine ⟨kerMat5 (n := n) (m₁ := diagShape {A₁, C₁} q₁) (m₂ := diagShape {A₂, C₁} q₂)
    (m₃ := diagShape {C₁, C₂} r) (m₄ := diagShape {B₁, C₂} q₄) (m₅ := diagShape {B₂, C₂} q₅)
    (netKer U V A₁ A₂ B₁ B₂ C₁ C₂), fun i' => ?_⟩
  unfold net wire
  rw [contract_tprod5_diag ⟨A₁, by simp⟩ ⟨A₂, by simp⟩ ⟨C₁, by simp⟩ ⟨B₁, by simp⟩
    ⟨B₂, by simp⟩, hT]
  have x1 : ((i' A₁ : Fin (n A₁)) : ℕ) < q₁ := lt_of_lt_of_le (i' A₁).2 hn₁
  have x2 : ((i' A₂ : Fin (n A₂)) : ℕ) < q₂ := lt_of_lt_of_le (i' A₂).2 hn₂
  have x4 : ((i' B₁ : Fin (n B₁)) : ℕ) < q₄ := lt_of_lt_of_le (i' B₁).2 hn₄
  have x5 : ((i' B₂ : Fin (n B₂)) : ℕ) < q₅ := lt_of_lt_of_le (i' B₂).2 hn₅
  have hP : ∀ s₁ s₂ s₃ s₄ s₅ : ℕ,
      ∏ j, netKer U V A₁ A₂ B₁ B₂ C₁ C₂ j (i' j) (if j ∈ ({A₁, C₁} : Finset J) then s₁ else 0)
        (if j ∈ ({A₂, C₁} : Finset J) then s₂ else 0) (if j ∈ ({C₁, C₂} : Finset J) then s₃ else 0)
        (if j ∈ ({B₁, C₂} : Finset J) then s₄ else 0) (if j ∈ ({B₂, C₂} : Finset J) then s₅ else 0)
      = (if ((i' B₂ : Fin (n B₂)) : ℕ) = s₅ then 1 else 0) *
        ((if ((i' B₁ : Fin (n B₁)) : ℕ) = s₄ then 1 else 0) *
        ((if ((i' A₂ : Fin (n A₂)) : ℕ) = s₂ then 1 else 0) *
        ((if ((i' A₁ : Fin (n A₁)) : ℕ) = s₁ then 1 else 0) * (U s₁ s₂ s₃ * V s₄ s₅ s₃)))) := by
    intro s₁ s₂ s₃ s₄ s₅
    rw [prod_six h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 _
      (fun j a1 a2 b1 b2 c1 c2 => by simp [netKer, a1, a2, b1, b2, c1, c2])]
    simp only [netKer, if_true, mem_insert, mem_singleton, true_or, or_true, h12, h13, h14, h15,
      h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56, Ne.symm h12, Ne.symm h13,
      Ne.symm h14, Ne.symm h15, Ne.symm h16, Ne.symm h23, Ne.symm h24, Ne.symm h25,
      Ne.symm h26, Ne.symm h34, Ne.symm h35, Ne.symm h36, Ne.symm h45, Ne.symm h46,
      Ne.symm h56, if_false, or_self]
    ring
  simp only [hP, sum_delta_one x5, sum_delta_one x4, ← Finset.mul_sum, sum_delta_one x2,
    sum_delta_one x1]

end Network2

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 線の値の上界（大きさ 0 の線も含む）：`F(E_{ab}(q)) ≤ q^{d(a,b)}`。 -/
theorem F_wire_le (a b : J) (q : ℕ) : P.F (wire K a b q) ≤ (q : ℝ) ^ P.d a b := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 : wire K a b 0 = 0 := by
      funext i
      exfalso
      have := (i a).2
      simp [diagShape] at this
    rw [h0, P.zero]
    exact Real.rpow_nonneg (by norm_num) _
  · exact (P.F_wire_eq_rpow a b hq).le

theorem d_nonneg (a b : J) : 0 ≤ P.d a b :=
  Real.logb_nonneg one_lt_two (P.F_wire_ge_one a b one_le_two)

/-- 網の値の上界（計画書 §1.2 の 2）。 -/
theorem F_net_le (A₁ A₂ B₁ B₂ C₁ C₂ : J) (q₁ q₂ r q₄ q₅ : ℕ) :
    P.F (net K A₁ A₂ B₁ B₂ C₁ C₂ q₁ q₂ r q₄ q₅) ≤
      (q₁ : ℝ) ^ P.d A₁ C₁ * (q₂ : ℝ) ^ P.d A₂ C₁ * (r : ℝ) ^ P.d C₁ C₂ *
        (q₄ : ℝ) ^ P.d B₁ C₂ * (q₅ : ℝ) ^ P.d B₂ C₂ := by
  unfold net
  rw [P.mul, P.mul, P.mul, P.mul]
  have w1 := P.F_wire_le A₁ C₁ q₁
  have w2 := P.F_wire_le A₂ C₁ q₂
  have w3 := P.F_wire_le C₁ C₂ r
  have w4 := P.F_wire_le B₁ C₂ q₄
  have w5 := P.F_wire_le B₂ C₂ q₅
  have n1 := P.nonneg (wire K A₁ C₁ q₁)
  have n2 := P.nonneg (wire K A₂ C₁ q₂)
  have n3 := P.nonneg (wire K C₁ C₂ r)
  have n4 := P.nonneg (wire K B₁ C₂ q₄)
  have n5 := P.nonneg (wire K B₂ C₂ q₅)
  have r2 : (0 : ℝ) ≤ (q₂ : ℝ) ^ P.d A₂ C₁ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have r3 : (0 : ℝ) ≤ (r : ℝ) ^ P.d C₁ C₂ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have r4 : (0 : ℝ) ≤ (q₄ : ℝ) ^ P.d B₁ C₂ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have r5 : (0 : ℝ) ≤ (q₅ : ℝ) ^ P.d B₂ C₂ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul w1 w2 n2 (n1.trans w1)) w3 n3
    (by positivity)) w4 n4 (by positivity)) w5 n5 (by positivity)

end SpectralPoint

/-! ## 3. 有限の交差の不等式（計画書 D3、§1.2 の 1–3） -/

section Finite

variable (K) in
/-- 交差の分解（原典 Theorem "Shifted crossing" の等式 `E_{X+X-}(a) ⊗ E_{Y+Y-}(b) = TP + TM` を、
添字 `(I, I', α, α') ↔ (X+, X-, Y+, Y-)` の成分で書いたもの）。
`TP = Σ_{k<rP} UP[(I,α),k] VP[(I',α'),k]` は切断 `X+Y+ | X-Y-` に沿った大きさ `rP` の分解、
`TM = Σ_{k<rM} UM[(I,α'),k] VM[(I',α),k]` は切断 `X+Y- | X-Y+` に沿った大きさ `rM` の分解。
テンソルだけの主張で、当事者の集合も spectral point も出てこない。 -/
def CrossDecomp (a b rP rM : ℕ) : Prop :=
  ∃ UP VP UM VM : ℕ → ℕ → ℕ → K, ∀ I I' α α' : ℕ, I < a → I' < a → α < b → α' < b →
    (if I = I' ∧ α = α' then (1 : K) else 0) =
      ∑ k ∈ range rP, UP I α k * VP I' α' k + ∑ k ∈ range rM, UM I α' k * VM I' α k

theorem val_fst_of_not_mem {S₁ S₂ : Finset J} {a b : ℕ} {j : J} (h : j ∉ S₂)
    (x : Fin (diagShape S₁ a j * diagShape S₂ b j)) : ((finProdFinEquiv.symm x).1 : ℕ) = x := by
  have e : diagShape S₂ b j = 1 := by simp [diagShape, h]
  show (x : ℕ) / diagShape S₂ b j = x
  exact (congrArg (fun t => (x : ℕ) / t) e).trans (Nat.div_one _)

theorem val_snd_of_not_mem {S₁ S₂ : Finset J} {a b : ℕ} {j : J} (h : j ∉ S₁)
    (x : Fin (diagShape S₁ a j * diagShape S₂ b j)) : ((finProdFinEquiv.symm x).2 : ℕ) = x := by
  have e : diagShape S₁ a j = 1 := by simp [diagShape, h]
  show (x : ℕ) % diagShape S₂ b j = x
  apply Nat.mod_eq_of_lt
  calc (x : ℕ) < diagShape S₁ a j * diagShape S₂ b j := x.2
    _ = diagShape S₂ b j := by rw [e, one_mul]

/-- D3：有限の交差の不等式（計画書 §1.2 の 1–3、極限を取る前）。端子 `X±, Y±` と中心 `p, q` が
互いに異なり、端子と中心 `p', q'` も互いに異なるとき、交差の分解があれば
`a^{d(X+,X-)} b^{d(Y+,Y-)} ≤ a^{d(X+,p)+d(X-,q)} b^{d(Y+,p)+d(Y-,q)} rP^{d(p,q)}
  + a^{d(X+,p')+d(X-,q')} b^{d(Y-,p')+d(Y+,q')} rM^{d(p',q')}`。 -/
theorem crossing_finite (P : SpectralPoint K J) {Xp Xm Yp Ym p q p' q' : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) (hM : [Xp, Xm, Yp, Ym, p', q'].Nodup)
    {a b rP rM : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hD : CrossDecomp K a b rP rM) :
    (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym ≤
      (a : ℝ) ^ (P.d Xp p + P.d Xm q) * (b : ℝ) ^ (P.d Yp p + P.d Ym q) * (rP : ℝ) ^ P.d p q +
      (a : ℝ) ^ (P.d Xp p' + P.d Xm q') * (b : ℝ) ^ (P.d Ym p' + P.d Yp q') *
        (rM : ℝ) ^ P.d p' q' := by
  obtain ⟨UP, VP, UM, VM, hUV⟩ := hD
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hP hM
  obtain ⟨⟨x12, x13, x14, x15, x16⟩, ⟨x23, x24, x25, x26⟩, ⟨x34, x35, x36⟩, ⟨x45, x46⟩,
    ⟨x56, -⟩⟩ := hP
  obtain ⟨⟨-, -, -, y15, y16⟩, ⟨-, -, y25, y26⟩, ⟨-, y35, y36⟩, ⟨y45, y46⟩, ⟨y56, -⟩⟩ := hM
  let TP : Tensor K (fun j => diagShape {Xp, Xm} a j * diagShape {Yp, Ym} b j) :=
    fun i => ∑ k ∈ range rP, UP (i Xp) (i Yp) k * VP (i Xm) (i Ym) k
  let TM : Tensor K (fun j => diagShape {Xp, Xm} a j * diagShape {Yp, Ym} b j) :=
    fun i => ∑ k ∈ range rM, UM (i Xp) (i Ym) k * VM (i Xm) (i Yp) k
  have nXp : diagShape {Xp, Xm} a Xp * diagShape {Yp, Ym} b Xp ≤ a := by
    simp [diagShape, x13, x14]
  have nXm : diagShape {Xp, Xm} a Xm * diagShape {Yp, Ym} b Xm ≤ a := by
    simp [diagShape, x23, x24]
  have nYp : diagShape {Xp, Xm} a Yp * diagShape {Yp, Ym} b Yp ≤ b := by
    simp [diagShape, Ne.symm x13, Ne.symm x23]
  have nYm : diagShape {Xp, Xm} a Ym * diagShape {Yp, Ym} b Ym ≤ b := by
    simp [diagShape, Ne.symm x14, Ne.symm x24]
  have hsplit : tprod (wire K Xp Xm a) (wire K Yp Ym b) = TP + TM := by
    funext i
    have bXp : ((i Xp : Fin _) : ℕ) < a := lt_of_lt_of_le (i Xp).2 nXp
    have bXm : ((i Xm : Fin _) : ℕ) < a := lt_of_lt_of_le (i Xm).2 nXm
    have bYp : ((i Yp : Fin _) : ℕ) < b := lt_of_lt_of_le (i Yp).2 nYp
    have bYm : ((i Ym : Fin _) : ℕ) < b := lt_of_lt_of_le (i Ym).2 nYm
    simp only [tprod, wire_apply, Pi.add_apply, TP, TM]
    rw [val_fst_of_not_mem (S₁ := {Xp, Xm}) (by simp [x13, x14]) (i Xp),
      val_fst_of_not_mem (S₁ := {Xp, Xm}) (by simp [x23, x24]) (i Xm),
      val_snd_of_not_mem (S₂ := {Yp, Ym}) (by simp [Ne.symm x13, Ne.symm x23]) (i Yp),
      val_snd_of_not_mem (S₂ := {Yp, Ym}) (by simp [Ne.symm x14, Ne.symm x24]) (i Ym),
      ← hUV _ _ _ _ bXp bXm bYp bYm]
    by_cases e1 : ((i Xp : Fin _) : ℕ) = i Xm <;> by_cases e2 : ((i Yp : Fin _) : ℕ) = i Ym <;>
      simp [e1, e2]
  have hF : P.F (tprod (wire K Xp Xm a) (wire K Yp Ym b)) =
      (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym := by
    rw [P.mul, P.F_wire_eq_rpow _ _ ha, P.F_wire_eq_rpow _ _ hb]
  have h1 : P.F TP ≤ (a : ℝ) ^ P.d Xp p * (b : ℝ) ^ P.d Yp p * (rP : ℝ) ^ P.d p q *
      (a : ℝ) ^ P.d Xm q * (b : ℝ) ^ P.d Ym q :=
    (P.mono _ _ (factor_restricts x13 x12 x14 x15 x16 (Ne.symm x23) x34 x35 x36 x24 x25 x26
      x45 x46 x56 nXp nYp nXm nYm UP VP TP (fun _ => rfl))).trans (P.F_net_le _ _ _ _ _ _ _ _ _ _ _)
  have h2 : P.F TM ≤ (a : ℝ) ^ P.d Xp p' * (b : ℝ) ^ P.d Ym p' * (rM : ℝ) ^ P.d p' q' *
      (a : ℝ) ^ P.d Xm q' * (b : ℝ) ^ P.d Yp q' :=
    (P.mono _ _ (factor_restricts x14 x12 x13 y15 y16 (Ne.symm x24) (Ne.symm x34) y45 y46 x23
      y25 y26 y35 y36 y56 nXp nYm nXm nYp UM VM TM (fun _ => rfl))).trans
      (P.F_net_le _ _ _ _ _ _ _ _ _ _ _)
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  rw [← hF, hsplit]
  refine (P.F_add_le _ _).trans (add_le_add (h1.trans_eq ?_) (h2.trans_eq ?_)) <;>
    rw [Real.rpow_add ha0, Real.rpow_add hb0] <;> ring

end Finite

/-! ## 4. 極限（計画書 D3–D4、§1.2 の 4–5） -/

section Limit

open Filter Topology

theorem logb_rpow3 {A B R : ℝ} (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (x y z : ℝ) :
    Real.logb 2 (A ^ x * B ^ y * R ^ z) =
      x * Real.logb 2 A + y * Real.logb 2 B + z * Real.logb 2 R := by
  rw [Real.logb_mul (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hA x)
      (Real.rpow_pos_of_pos hB y)) 1 |>.ne' |> fun h => by simpa using h)
      (Real.rpow_pos_of_pos hR z).ne',
    Real.logb_mul (Real.rpow_pos_of_pos hA x).ne' (Real.rpow_pos_of_pos hB y).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hA, Real.logb_rpow_eq_mul_logb_of_pos hB,
    Real.logb_rpow_eq_mul_logb_of_pos hR]

/-- 有限の交差の不等式の 2 を底とする対数（`Y + Z ≤ 2 max(Y, Z)`）。 -/
theorem log_le_of_rpow {A B R R' : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hR : 1 ≤ R) (hR' : 1 ≤ R')
    {x y e₁ e₂ e₃ f₁ f₂ f₃ : ℝ}
    (h : A ^ x * B ^ y ≤ A ^ e₁ * B ^ e₂ * R ^ e₃ + A ^ f₁ * B ^ f₂ * R' ^ f₃) :
    x * Real.logb 2 A + y * Real.logb 2 B ≤
      1 + max (e₁ * Real.logb 2 A + e₂ * Real.logb 2 B + e₃ * Real.logb 2 R)
        (f₁ * Real.logb 2 A + f₂ * Real.logb 2 B + f₃ * Real.logb 2 R') := by
  have pA : 0 < A := by linarith
  have pB : 0 < B := by linarith
  have pR : 0 < R := by linarith
  have pR' : 0 < R' := by linarith
  have hL : x * Real.logb 2 A + y * Real.logb 2 B = Real.logb 2 (A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ)) := by
    rw [logb_rpow3 pA pB one_pos]; simp
  have hY := logb_rpow3 pA pB pR e₁ e₂ e₃
  have hZ := logb_rpow3 pA pB pR' f₁ f₂ f₃
  have l0 : 0 < A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ) := by
    simp only [Real.rpow_zero, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos pA x) (Real.rpow_pos_of_pos pB y)
  have y0 : 0 < A ^ e₁ * B ^ e₂ * R ^ e₃ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos pA _) (Real.rpow_pos_of_pos pB _))
      (Real.rpow_pos_of_pos pR _)
  have z0 : 0 < A ^ f₁ * B ^ f₂ * R' ^ f₃ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos pA _) (Real.rpow_pos_of_pos pB _))
      (Real.rpow_pos_of_pos pR' _)
  have h' : A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ) ≤
      A ^ e₁ * B ^ e₂ * R ^ e₃ + A ^ f₁ * B ^ f₂ * R' ^ f₃ := by
    simpa only [Real.rpow_zero, mul_one] using h
  rw [hL]
  rcases le_total (A ^ e₁ * B ^ e₂ * R ^ e₃) (A ^ f₁ * B ^ f₂ * R' ^ f₃) with hYZ | hYZ
  · have h2 : A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ) ≤ 2 * (A ^ f₁ * B ^ f₂ * R' ^ f₃) := by linarith
    have := Real.logb_le_logb_of_le one_lt_two l0 h2
    rw [Real.logb_mul two_ne_zero z0.ne', Real.logb_self_eq_one one_lt_two, hZ] at this
    exact this.trans ((add_le_add_iff_left 1).mpr (le_max_right _ _))
  · have h2 : A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ) ≤ 2 * (A ^ e₁ * B ^ e₂ * R ^ e₃) := by linarith
    have := Real.logb_le_logb_of_le one_lt_two l0 h2
    rw [Real.logb_mul two_ne_zero y0.ne', Real.logb_self_eq_one one_lt_two, hY] at this
    exact this.trans ((add_le_add_iff_left 1).mpr (le_max_left _ _))

/-- 極限の段（実数だけの主張）：`n` 倍の不等式が十分大きい `n` で成り立ち、`A n / n → t`、
`B n / n → u` なら、極限の不等式が成り立つ。 -/
theorem limit_step {A B : ℕ → ℝ} {t u x y e₁ e₂ f₁ f₂ c₁ c₂ : ℝ}
    (hA : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 t))
    (hB : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 u))
    (h : ∀ᶠ n : ℕ in atTop, x * A n + y * B n ≤
      1 + max (e₁ * A n + e₂ * B n + n * c₁) (f₁ * A n + f₂ * B n + n * c₂)) :
    x * t + y * u ≤ max (e₁ * t + e₂ * u + c₁) (f₁ * t + f₂ * u + c₂) := by
  have key : ∀ᶠ n : ℕ in atTop, x * (A n / n) + y * (B n / n) ≤
      1 / (n : ℝ) + max (e₁ * (A n / n) + e₂ * (B n / n) + c₁)
        (f₁ * (A n / n) + f₂ * (B n / n) + c₂) := by
    filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
    have l : x * (A n / n) + y * (B n / n) = (x * A n + y * B n) / n := by ring
    have e : ∀ p q c : ℝ, p * (A n / n) + q * (B n / n) + c = (p * A n + q * B n + n * c) / n :=
      fun p q c => by field_simp
    rw [l, e, e, max_div_div_right hn0.le, ← add_div]
    exact div_le_div_of_nonneg_right hn hn0.le
  have hr := tendsto_one_div_atTop_nhds_zero_nat.add
    (Tendsto.max (((hA.const_mul e₁).add (hB.const_mul e₂)).add_const c₁)
      (((hA.const_mul f₁).add (hB.const_mul f₂)).add_const c₂))
  rw [zero_add] at hr
  exact le_of_tendsto_of_tendsto ((hA.const_mul x).add (hB.const_mul y)) hr key

variable (K) in
/-- 1 つの `(t, u, δ)` での「ずらした交差」（原典 Theorem "Shifted crossing" の主張を、規模
`Λ_n` の代わりに `n`、階数の代わりに明示の分解で書いたもの）：局所次元 `a n, b n` と切断の大きさ
`r₊ n, r₋ n` の列があって、各 `n` で交差の分解 `CrossDecomp` があり、
`log₂ a n / n → t`、`log₂ b n / n → u`、どの `ε > 0` でも十分大きい `n` で
`log₂ r₊ n ≤ n (√(t²+u²+δ) + ε)`、`log₂ r₋ n ≤ n (√(t²+u²-δ) + ε)`。
テンソルの族だけの主張で、spectral point は出てこない。 -/
def ShiftedAt (t u δ : ℝ) : Prop :=
  ∃ a b rP rM : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ 1 ≤ b n ∧ 1 ≤ rP n ∧ 1 ≤ rM n) ∧
    (∀ n, CrossDecomp K (a n) (b n) (rP n) (rM n)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (a n) / n) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (b n) / n) atTop (𝓝 u) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.logb 2 (rP n) ≤ n * (√(t ^ 2 + u ^ 2 + δ) + ε)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.logb 2 (rM n) ≤ n * (√(t ^ 2 + u ^ 2 - δ) + ε))

/-- D4：1 つの `(t, u, δ)` でずらした交差が成り立てば、どの spectral point の距離も、互いに異なる
当事者についてその `(t, u, δ)` での交差の 8 点不等式を満たす（計画書 §1.2 の 4–5）。 -/
theorem crossingAt_of_shiftedAt (P : SpectralPoint K J) {Xp Xm Yp Ym p q p' q' : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) (hM : [Xp, Xm, Yp, Ym, p', q'].Nodup) {t u δ : ℝ}
    (hS : ShiftedAt K t u δ) :
    t * P.d Xp Xm + u * P.d Yp Ym ≤
      max (t * (P.d Xp p + P.d Xm q) + u * (P.d Yp p + P.d Ym q) +
            √(t ^ 2 + u ^ 2 + δ) * P.d p q)
          (t * (P.d Xp p' + P.d Xm q') + u * (P.d Ym p' + P.d Yp q') +
            √(t ^ 2 + u ^ 2 - δ) * P.d p' q') := by
  obtain ⟨a, b, rP, rM, h1, hD, ha, hb, hrP, hrM⟩ := hS
  set s₁ := √(t ^ 2 + u ^ 2 + δ)
  set s₂ := √(t ^ 2 + u ^ 2 - δ)
  have c₀ := P.d_nonneg p q
  have c₀' := P.d_nonneg p' q'
  have step : ∀ ε > 0, P.d Xp Xm * t + P.d Yp Ym * u ≤
      max ((P.d Xp p + P.d Xm q) * t + (P.d Yp p + P.d Ym q) * u + (s₁ + ε) * P.d p q)
        ((P.d Xp p' + P.d Xm q') * t + (P.d Ym p' + P.d Yp q') * u + (s₂ + ε) * P.d p' q') := by
    intro ε hε
    refine limit_step ha hb ?_
    filter_upwards [hrP ε hε, hrM ε hε] with n e1 e2
    obtain ⟨ha1, hb1, hr1, hr2⟩ := h1 n
    have fin := crossing_finite P hP hM ha1 hb1 (hD n)
    have lg := log_le_of_rpow (Nat.one_le_cast.mpr ha1) (Nat.one_le_cast.mpr hb1)
      (Nat.one_le_cast.mpr hr1) (Nat.one_le_cast.mpr hr2) fin
    refine lg.trans ((add_le_add_iff_left 1).mpr (max_le_max ?_ ?_))
    · have := mul_le_mul_of_nonneg_left e1 c₀
      nlinarith
    · have := mul_le_mul_of_nonneg_left e2 c₀'
      nlinarith
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  set D := P.d p q + P.d p' q'
  have hD1 : 0 < D + 1 := by linarith
  set ε := ε' / (D + 1)
  have hε : 0 < ε := div_pos hε' hD1
  have hεD : ε * (D + 1) = ε' := by simp only [ε]; field_simp
  have k1 : ε * P.d p q ≤ ε' := by
    rw [← hεD]; exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have k2 : ε * P.d p' q' ≤ ε' := by
    rw [← hεD]; exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hs := step ε hε
  refine hs.trans_eq' (by ring) |>.trans (max_le ?_ ?_)
  · have := le_max_left (t * (P.d Xp p + P.d Xm q) + u * (P.d Yp p + P.d Ym q) + s₁ * P.d p q)
      (t * (P.d Xp p' + P.d Xm q') + u * (P.d Ym p' + P.d Yp q') + s₂ * P.d p' q')
    nlinarith
  · have := le_max_right (t * (P.d Xp p + P.d Xm q) + u * (P.d Yp p + P.d Ym q) + s₁ * P.d p q)
      (t * (P.d Xp p' + P.d Xm q') + u * (P.d Ym p' + P.d Yp q') + s₂ * P.d p' q')
    nlinarith

end Limit

/-! ## 5. 交差の不等式（計画書 D4）、自明な領域、実体 -/

section Crossing

open Filter Topology

variable {X : Type*}

/-- 写し（元：CurvatureMetric.lean の `Crossing`）。 -/
def Crossing (d : X → X → ℝ) : Prop :=
  ∀ (Xp Xm Yp Ym p q p' q' : X) (t u δ : ℝ), 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    t * d Xp Xm + u * d Yp Ym ≤
      max (t * (d Xp p + d Xm q) + u * (d Yp p + d Ym q) + √(t ^ 2 + u ^ 2 + δ) * d p q)
          (t * (d Xp p' + d Xm q') + u * (d Ym p' + d Yp q') + √(t ^ 2 + u ^ 2 - δ) * d p' q')

/-- `Crossing` を、端子と中心が互いに異なる配置だけに限ったもの（原典に無い限定：当事者の重なり
（計画書 D1、comapPoint による併合）は未実装のため）。 -/
def CrossingDistinct (d : X → X → ℝ) : Prop :=
  ∀ (Xp Xm Yp Ym p q p' q' : X) (t u δ : ℝ), [Xp, Xm, Yp, Ym, p, q].Nodup →
    [Xp, Xm, Yp, Ym, p', q'].Nodup → 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    t * d Xp Xm + u * d Yp Ym ≤
      max (t * (d Xp p + d Xm q) + u * (d Yp p + d Ym q) + √(t ^ 2 + u ^ 2 + δ) * d p q)
          (t * (d Xp p' + d Xm q') + u * (d Ym p' + d Yp q') + √(t ^ 2 + u ^ 2 - δ) * d p' q')

theorem Crossing.distinct {d : X → X → ℝ} (h : Crossing d) : CrossingDistinct d :=
  fun Xp Xm Yp Ym p q p' q' t u δ _ _ ht hu h1 h2 => h Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2

/-- 自明な領域の代数の核：4 本の三角不等式と `0 ≤ d(p,q), d(p',q')` だけから、`2tu ≤ |δ|` なら
8 点不等式が出る。 -/
theorem crossing_trivial_core {D₁ D₂ a₁ a₂ b₁ b₂ c a₁' a₂' b₁' b₂' c' t u δ : ℝ}
    (k₁ : D₁ ≤ a₁ + c + a₂) (k₂ : D₂ ≤ b₁ + c + b₂) (k₃ : D₁ ≤ a₁' + c' + a₂')
    (k₄ : D₂ ≤ b₂' + c' + b₁') (hc : 0 ≤ c) (hc' : 0 ≤ c') (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : 2 * t * u ≤ |δ|) :
    t * D₁ + u * D₂ ≤
      max (t * (a₁ + a₂) + u * (b₁ + b₂) + √(t ^ 2 + u ^ 2 + δ) * c)
        (t * (a₁' + a₂') + u * (b₁' + b₂') + √(t ^ 2 + u ^ 2 - δ) * c') := by
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ] at h
    have hs : t + u ≤ √(t ^ 2 + u ^ 2 + δ) := Real.le_sqrt_of_sq_le (by nlinarith)
    refine le_max_of_le_left ?_
    nlinarith [mul_le_mul_of_nonneg_left k₁ ht, mul_le_mul_of_nonneg_left k₂ hu,
      mul_le_mul_of_nonneg_right hs hc]
  · rw [abs_of_neg hδ] at h
    have hs : t + u ≤ √(t ^ 2 + u ^ 2 - δ) := Real.le_sqrt_of_sq_le (by nlinarith)
    refine le_max_of_le_right ?_
    nlinarith [mul_le_mul_of_nonneg_left k₃ ht, mul_le_mul_of_nonneg_left k₄ hu,
      mul_le_mul_of_nonneg_right hs hc']

/-- 自明な領域（仮定なし）：どの spectral point の距離も、互いに異なる当事者について、
`2tu ≤ |δ|` なら交差の 8 点不等式を三角不等式だけで満たす。 -/
theorem crossing_trivial_spectral (P : SpectralPoint K J) {Xp Xm Yp Ym p q p' q' : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) (hM : [Xp, Xm, Yp, Ym, p', q'].Nodup) {t u δ : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : 2 * t * u ≤ |δ|) :
    t * P.d Xp Xm + u * P.d Yp Ym ≤
      max (t * (P.d Xp p + P.d Xm q) + u * (P.d Yp p + P.d Ym q) +
            √(t ^ 2 + u ^ 2 + δ) * P.d p q)
          (t * (P.d Xp p' + P.d Xm q') + u * (P.d Ym p' + P.d Yp q') +
            √(t ^ 2 + u ^ 2 - δ) * P.d p' q') := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hP hM
  obtain ⟨⟨x12, x13, x14, x15, x16⟩, ⟨x23, x24, x25, x26⟩, ⟨x34, x35, x36⟩, ⟨x45, x46⟩,
    ⟨x56, -⟩⟩ := hP
  obtain ⟨⟨-, -, -, y15, y16⟩, ⟨-, -, y25, y26⟩, ⟨-, y35, y36⟩, ⟨y45, y46⟩, ⟨y56, -⟩⟩ := hM
  -- `a → b → c → e` の 3 段の三角不等式
  have tri3 : ∀ {a b c e : J}, a ≠ b → b ≠ c → a ≠ c → c ≠ e → b ≠ e → a ≠ e →
      P.d a e ≤ P.d a b + P.d b c + P.d c e := fun hab hbc hac hce hbe hae =>
    (P.d_triangle hab hbe hae).trans (by linarith [P.d_triangle hbc hce hbe])
  have k₁ : P.d Xp Xm ≤ P.d Xp p + P.d p q + P.d Xm q := by
    rw [P.d_comm Xm q]; exact tri3 x15 x56 x16 (Ne.symm x26) (Ne.symm x25) x12
  have k₂ : P.d Yp Ym ≤ P.d Yp p + P.d p q + P.d Ym q := by
    rw [P.d_comm Ym q]; exact tri3 x35 x56 x36 (Ne.symm x46) (Ne.symm x45) x34
  have k₃ : P.d Xp Xm ≤ P.d Xp p' + P.d p' q' + P.d Xm q' := by
    rw [P.d_comm Xm q']; exact tri3 y15 y56 y16 (Ne.symm y26) (Ne.symm y25) x12
  have k₄ : P.d Yp Ym ≤ P.d Yp q' + P.d p' q' + P.d Ym p' := by
    rw [P.d_comm p' q', P.d_comm Ym p']
    exact tri3 y36 (Ne.symm y56) y35 (Ne.symm y45) (Ne.symm y46) x34
  exact crossing_trivial_core k₁ k₂ k₃ k₄ (P.d_nonneg p q) (P.d_nonneg p' q') ht hu h

variable (K) in
/-- ずらした交差（全範囲 `-(t²+u²) < δ < t²+u²`）。
実体待ち：原典 Theorem "Shifted crossing" の構成（計画書 A4/A5/B1/B2 と C1–C4）が Lean で
証明されれば実体になる。この版の明示の分解の形（`CrossDecomp`）での構成が要る。 -/
def ShiftedCrossing : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ShiftedAt K t u δ

variable (K) in
/-- ずらした交差の中身のある範囲 `-2tu < δ < 2tu` だけの版。
実体待ち：`ShiftedCrossing` と同じ（原典 Theorem "Shifted crossing" の構成の Lean 化）。
`ShiftedCrossing K → ShiftedCrossingCore K` は `ShiftedCrossing.core`。 -/
def ShiftedCrossingCore : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(2 * t * u) < δ → δ < 2 * t * u → ShiftedAt K t u δ

theorem ShiftedCrossing.core (h : ShiftedCrossing K) : ShiftedCrossingCore K := by
  intro t u δ ht hu h1 h2
  have hS : 2 * t * u ≤ t ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (t - u)]
  exact h t u δ ht hu (by linarith) (by linarith)

/-- D4（範囲を絞った版）：中身のある範囲だけのずらした交差から、全範囲の交差の不等式が出る
（自明な領域は `crossing_trivial_spectral`）。互いに異なる当事者に限る。 -/
theorem crossing_of_shiftedCore (h : ShiftedCrossingCore K) (P : SpectralPoint K J) :
    CrossingDistinct P.d := by
  intro Xp Xm Yp Ym p q p' q' t u δ hP hM ht hu _ _
  by_cases hδ : 2 * t * u ≤ |δ|
  · exact crossing_trivial_spectral P hP hM ht.le hu.le hδ
  · rw [not_le, abs_lt] at hδ
    exact crossingAt_of_shiftedAt P hP hM (h t u δ ht hu hδ.1 hδ.2)

/-- D4：ずらした交差が成り立てば、どの spectral point の距離も（互いに異なる当事者について）
交差の不等式を満たす。 -/
theorem crossing_of_shifted (h : ShiftedCrossing K) (P : SpectralPoint K J) :
    CrossingDistinct P.d :=
  crossing_of_shiftedCore h.core P

/-! ### 実体：自明な分解 -/

theorem mul_add_eq_iff {b I I' α α' : ℕ} (hα : α < b) (hα' : α' < b) :
    I * b + α = I' * b + α' ↔ I = I' ∧ α = α' := by
  constructor
  · intro h
    have hb : 0 < b := by omega
    have h1 : (α + I * b) / b = (α' + I' * b) / b := by rw [add_comm α, add_comm α', h]
    have h2 : (α + I * b) % b = (α' + I' * b) % b := by rw [add_comm α, add_comm α', h]
    rw [Nat.add_mul_div_right _ _ hb, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hα,
      Nat.div_eq_of_lt hα'] at h1
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hα,
      Nat.mod_eq_of_lt hα'] at h2
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem mul_add_lt {a b I α : ℕ} (hI : I < a) (hα : α < b) : I * b + α < a * b := by
  calc I * b + α < I * b + b := by omega
    _ = (I + 1) * b := by ring
    _ ≤ a * b := Nat.mul_le_mul_right _ (by omega)

variable (K) in
/-- 自明な分解（切断 `X+Y+ | X-Y-` を全部の添字 `ab` で通し、`T₋ = 0`）。 -/
theorem crossDecomp_trivial (a b : ℕ) : CrossDecomp K a b (a * b) 1 := by
  refine ⟨fun I α k => if k = I * b + α then 1 else 0, fun I' α' k => if k = I' * b + α' then 1 else 0,
    fun _ _ _ => 0, fun _ _ _ => 0, fun I I' α α' hI _ hα hα' => ?_⟩
  rw [Finset.sum_eq_single_of_mem (I * b + α) (mem_range.mpr (mul_add_lt hI hα))
    (fun k _ hk => by simp [hk])]
  simp only [if_true, one_mul, mul_zero, sum_const_zero, add_zero]
  exact if_congr (mul_add_eq_iff hα hα').symm rfl rfl

variable (K) in
/-- 自明な分解（鏡像：切断 `X+Y- | X-Y+` を全部の添字 `ab` で通し、`T₊ = 0`）。 -/
theorem crossDecomp_trivial' (a b : ℕ) : CrossDecomp K a b 1 (a * b) := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun I α' k => if k = I * b + α' then 1 else 0,
    fun I' α k => if k = I' * b + α then 1 else 0, fun I I' α α' hI _ hα hα' => ?_⟩
  rw [Finset.sum_eq_single_of_mem (I * b + α') (mem_range.mpr (mul_add_lt hI hα'))
    (fun k _ hk => by simp [hk])]
  simp only [if_true, one_mul, zero_mul, sum_const_zero, zero_add]
  rw [if_congr ((mul_add_eq_iff hα' hα).trans (and_congr_right fun _ => eq_comm)).symm rfl rfl]

/-- 自明な分解での有限の交差の不等式は三角不等式から出るものと同じ形（無矛盾の確認）：
`r₊ = ab`、`r₋ = 1` を `crossing_finite` に入れると第 2 項は `a^{…} b^{…}` だけ、第 1 項は
`a^{d(X+,p)+d(p,q)+d(X-,q)} b^{d(Y+,p)+d(p,q)+d(Y-,q)}` で、これは 3 段の三角不等式
`d(X+,X-) ≤ d(X+,p)+d(p,q)+d(q,X-)` から単独で左辺以上になる。 -/
theorem crossing_finite_trivial (P : SpectralPoint K J) {Xp Xm Yp Ym p q p' q' : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) (hM : [Xp, Xm, Yp, Ym, p', q'].Nodup)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym ≤
      (a : ℝ) ^ (P.d Xp p + P.d Xm q) * (b : ℝ) ^ (P.d Yp p + P.d Ym q) *
          ((a * b : ℕ) : ℝ) ^ P.d p q +
        (a : ℝ) ^ (P.d Xp p' + P.d Xm q') * (b : ℝ) ^ (P.d Ym p' + P.d Yp q') *
          ((1 : ℕ) : ℝ) ^ P.d p' q' :=
  crossing_finite P hP hM ha hb (crossDecomp_trivial K a b)

/-- 上の第 1 項が三角不等式だけで左辺以上であることの確認。 -/
theorem crossing_finite_trivial_by_triangle (P : SpectralPoint K J) {Xp Xm Yp Ym p q : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym ≤
      (a : ℝ) ^ (P.d Xp p + P.d Xm q) * (b : ℝ) ^ (P.d Yp p + P.d Ym q) *
          ((a * b : ℕ) : ℝ) ^ P.d p q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hP
  obtain ⟨⟨x12, x13, x14, x15, x16⟩, ⟨x23, x24, x25, x26⟩, ⟨x34, x35, x36⟩, ⟨x45, x46⟩,
    ⟨x56, -⟩⟩ := hP
  have tri3 : ∀ {a b c e : J}, a ≠ b → b ≠ c → a ≠ c → c ≠ e → b ≠ e → a ≠ e →
      P.d a e ≤ P.d a b + P.d b c + P.d c e := fun hab hbc hac hce hbe hae =>
    (P.d_triangle hab hbe hae).trans (by linarith [P.d_triangle hbc hce hbe])
  have k₁ : P.d Xp Xm ≤ P.d Xp p + P.d p q + P.d Xm q := by
    rw [P.d_comm Xm q]; exact tri3 x15 x56 x16 (Ne.symm x26) (Ne.symm x25) x12
  have k₂ : P.d Yp Ym ≤ P.d Yp p + P.d p q + P.d Ym q := by
    rw [P.d_comm Ym q]; exact tri3 x35 x56 x36 (Ne.symm x46) (Ne.symm x45) x34
  have hA : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hB : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have pA : (0 : ℝ) < a := by linarith
  have pB : (0 : ℝ) < b := by linarith
  rw [Nat.cast_mul, Real.mul_rpow pA.le pB.le]
  calc (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym
      ≤ (a : ℝ) ^ (P.d Xp p + P.d Xm q + P.d p q) * (b : ℝ) ^ (P.d Yp p + P.d Ym q + P.d p q) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA (by linarith))
          (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (Real.rpow_nonneg pB.le _)
          (Real.rpow_nonneg pA.le _)
    _ = _ := by rw [Real.rpow_add pA, Real.rpow_add pB]; ring

/-- 自明な領域の実体：`2tu ≤ δ < t²+u²` なら、`a n = 2^⌊nt⌋`、`b n = 2^⌊nu⌋`、`r₊ = ab`、
`r₋ = 1` の自明な分解が `ShiftedAt` を満たす（仮定なし）。 -/
theorem shiftedAt_trivial {t u δ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (h : 2 * t * u ≤ δ) :
    ShiftedAt K t u δ := by
  have lg : ∀ m : ℕ, Real.logb 2 (((2 ^ m : ℕ) : ℕ) : ℝ) = m := by
    intro m; rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
  have tend : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n : ℕ => Real.logb 2 (((2 ^ ⌊(n : ℝ) * s⌋₊ : ℕ) : ℕ) : ℝ) / n) atTop (𝓝 s) := by
    intro s hs
    simp only [lg]
    have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hs).comp tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp [mul_comm]
  refine ⟨fun n => 2 ^ ⌊(n : ℝ) * t⌋₊, fun n => 2 ^ ⌊(n : ℝ) * u⌋₊,
    fun n => 2 ^ ⌊(n : ℝ) * t⌋₊ * 2 ^ ⌊(n : ℝ) * u⌋₊, fun _ => 1,
    fun n => ⟨Nat.one_le_two_pow, Nat.one_le_two_pow,
      Nat.mul_le_mul Nat.one_le_two_pow Nat.one_le_two_pow, le_rfl⟩,
    fun n => crossDecomp_trivial K _ _, tend t ht, tend u hu, fun ε hε => ?_, fun ε hε => ?_⟩
  · have hs : t + u ≤ √(t ^ 2 + u ^ 2 + δ) := Real.le_sqrt_of_sq_le (by nlinarith)
    refine Eventually.of_forall fun n => ?_
    rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)]
    rw [lg, lg]
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have f1 := Nat.floor_le (mul_nonneg n0 ht)
    have f2 := Nat.floor_le (mul_nonneg n0 hu)
    nlinarith
  · refine Eventually.of_forall fun n => ?_
    simp only [Nat.cast_one, Real.logb_one]
    exact mul_nonneg (Nat.cast_nonneg n) (by positivity)

end Crossing

end DIMENTION.TensorCrossing

