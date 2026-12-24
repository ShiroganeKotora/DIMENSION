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

namespace DIMENTION.CrossingFinal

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


/-! # 写し（元：ShiftedCrossing.lean の本体全部）。部分名前空間 `Fermi` に入れた。 -/

namespace Fermi


/-! ## 写し（元：CrossingIdentity.lean、L3–L33 の冒頭の説明と L37–L2933 の本体を一字も変えずに写す） -/

section CopyCrossingIdentity
/-!
# 交差の恒等式の代数の部分（有限モード版）

原典: Euclidean geometry in the asymptotic spectrum of tensors, `crossing-appendix.tex`
（以下 X）と `curvature.tex` の Theorem "Shifted crossing"（以下 C、21–38 行）。
定義と証明は自分の言葉で書き直したもので、原典の文面は写していない。

* 模型: `Fin N` の部分集合を基底とする自由加群（X 7–9 行の外積代数を、モード `0, …, N-1` に
  打ち切ったもの）。作用素は `Matrix (Finset (Fin N)) (Finset (Fin N)) R`（`R` は任意の可換環）。
* 生成 `c_i = Lm i`、消滅 `a_i = Dm i`（X 9–10 行）。正準反交換関係の全部（X 10–12 行）：
  `Lm_anticomm`・`Dm_anticomm`・`anticomm`。粒子数の作用素 `numOp` と次数ごとの分解 `numOp_eq_sum`。
* モードを整数で通し番号にした `phi k`（`k ≥ 0` は `c_k`、`k < 0` は `a_{-k-1}`）。
  場 `ψ(z) = Σ (c_i z^i + a_i z^{-i-1})` と割った微分 `ψ_i = ∂^{(i)} ψ`（X 14–20 行）の
  `z^p` の係数は `C(p+i, i) · phi (p+i)`（一般化二項係数、`psiC`）。
* 交差の恒等式 (eq:crossing-field)（X 30–38 行）の `m = |I| = |J| = 1` の場合の
  `[z^{-s-1} w^s]` 係数：`crossing_one`（スカラーの部分は `binom_key`、有限差分で証明）。
* 分解 `T_+ + T_- = C_{ij} · Id`（`Tplus_add_Tminus`）、中間状態のエネルギーの上界
  （`Tplus_factor`・`Tminus_factor`）、`T_+` の階数 `≤ (L+1) · D(E+H+s)`（`Tplus_rank_le`）。
  いずれも `m = 1` の塊（X 97–115 行）。

原典にない限定・言い換え（備考）:
* モードは `N` 個に打ち切る（原典は `i ≥ 0` 全部）。`crossing_one` は打ち切りの誤差項が
  消える条件 `s + j + 1 ≤ N`, `i ≤ s + N` を仮定に置く（この範囲では `N` に依らない厳密な等式。
  範囲外のモードは `phi = 0` で、その項が落ちる）。
* `Tplus_rank_le` は塊 1 つ・切断 `α | β`（`I = {i}`, `J = {j}` を固定）の階数。原典の 4 添字の
  平坦化（塊の和、X 117–126 行）と `C` を単位行列に直す段（X 127–141 行）はこのファイルに無い。
* エネルギーは 2 倍した整数 `e2 S = Σ_{i∈S} (2i+1)` で扱う（原典の `h(I) = Σ (i+1/2)`、X 13 行）。
* `m = 2` は真空成分だけ（`crossing_two_vacuum`）。有限 `N` では高いモードを含む状態で対角成分がずれるので、
  作用素としての等式は定理にしていない。一般の `m` の場と Wick 展開（X 39–74 行）はこのファイルに無い。
* 行列の段は `m = 1` のブロックだけ（`det_binP`・`crossC_one_isUnit`）。状態数は上界 `stateCount_le_exp_sqrt` だけ。
-/

open Finset

variable {R : Type*} [CommRing R] {N : ℕ}

/-! ## 写し（元：ExteriorIdentity.lean） -/

/-- 写し（元：ExteriorIdentity.lean）。基底の符号 `(-1)^{#{k ∈ S | k < i}}`。 -/
def sgn (i : Fin N) (S : Finset (Fin N)) : R := (-1) ^ (S.filter (· < i)).card

/-- 写し（元：ExteriorIdentity.lean）。生成 `c_i`：`e_S ↦ sgn i S · e_{S ∪ {i}}`（`i ∉ S`）。 -/
def Lm (i : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  fun T S => if i ∉ S ∧ T = insert i S then sgn i S else 0

/-- 写し（元：ExteriorIdentity.lean）。消滅 `a_j`：`e_S ↦ sgn j S · e_{S \ {j}}`（`j ∈ S`）。 -/
def Dm (j : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  fun T S => if j ∈ S ∧ T = S.erase j then sgn j S else 0

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem mul_Lm (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (i : Fin N) (T S : Finset (Fin N)) :
    (M * Lm i : Matrix _ _ R) T S = if i ∉ S then M T (insert i S) * sgn i S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ S
  · simp [Lm, h]
  · rw [if_pos h, Finset.sum_eq_single (insert i S)]
    · simp [Lm, h]
    · intro U _ hU; simp [Lm, hU]
    · simp

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem mul_Dm (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (j : Fin N) (T S : Finset (Fin N)) :
    (M * Dm j : Matrix _ _ R) T S = if j ∈ S then M T (S.erase j) * sgn j S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j ∈ S
  · rw [if_pos h, Finset.sum_eq_single (S.erase j)]
    · simp [Dm, h]
    · intro U _ hU; simp [Dm, hU]
    · simp
  · simp [Dm, h]

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_mul_self (i : Fin N) (S : Finset (Fin N)) : (sgn i S : R) * sgn i S = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_insert_self (i : Fin N) (S : Finset (Fin N)) : (sgn i (insert i S) : R) = sgn i S := by
  unfold sgn; rw [Finset.filter_insert, if_neg (lt_irrefl i)]

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_erase_self (i : Fin N) (S : Finset (Fin N)) : (sgn i (S.erase i) : R) = sgn i S := by
  unfold sgn
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_insert_ne {i : Fin N} (j : Fin N) {S : Finset (Fin N)} (hi : i ∉ S) :
    (sgn j (insert i S) : R) = (if i < j then -1 else 1) * sgn j S := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hi]), pow_succ]; ring
  · ring

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_erase_ne {j : Fin N} (i : Fin N) {S : Finset (Fin N)} (hj : j ∈ S) :
    (sgn i (S.erase j) : R) = (if j < i then -1 else 1) * sgn i S := by
  have h := sgn_insert_ne (R := R) i (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at h
  rw [h, ← mul_assoc]
  split_ifs <;> ring

/-- 写し（元：ExteriorIdentity.lean）。反交換関係の成分の形。 -/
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

/-- 写し（元：ExteriorIdentity.lean）。`a_j c_i + c_i a_j = δ_ij`（X 12 行）。 -/
theorem anticomm (i j : Fin N) :
    (Dm j * Lm i + Lm i * Dm j : Matrix _ _ R) = if i = j then 1 else 0 := by
  ext T S
  rw [anticomm_apply]
  by_cases hij : i = j
  · simp [hij, Matrix.one_apply]
  · simp [hij]

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem card_degree (b : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = b)).card = N.choose b := by
  have : ((Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = b)) =
      Finset.powersetCard b (Finset.univ : Finset (Fin N)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## 正準反交換関係の残り（X 10–12 行） -/

/-- 消滅は生成の転置。 -/
theorem Dm_eq_transpose (j : Fin N) : (Dm j : Matrix _ _ R) = (Lm j).transpose := by
  ext T S
  simp only [Dm, Lm, Matrix.transpose_apply]
  by_cases h : j ∈ S ∧ T = S.erase j
  · obtain ⟨hj, rfl⟩ := h
    rw [if_pos ⟨hj, rfl⟩, if_pos ⟨Finset.notMem_erase j S, (Finset.insert_erase hj).symm⟩,
      sgn_erase_self]
  · rw [if_neg h, if_neg]
    rintro ⟨hj, rfl⟩
    exact h ⟨Finset.mem_insert_self j T, (Finset.erase_insert hj).symm⟩

/-- `c_i c_j + c_j c_i = 0`（X 10–11 行）。 -/
theorem Lm_anticomm (i j : Fin N) : (Lm i * Lm j + Lm j * Lm i : Matrix _ _ R) = 0 := by
  ext T S
  rw [Matrix.add_apply, mul_Lm, mul_Lm, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    have h0 : (Lm i T (insert i S) : R) = 0 := by
      unfold Lm; rw [if_neg (by simp)]
    simp [h0]
  · by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [hi, hj]
      · simp only [hj, hi, not_false_eq_true, not_true_eq_false, if_true, if_false, add_zero]
        unfold Lm; rw [if_neg (by simp [hi]), zero_mul]
    · by_cases hj : j ∈ S
      · simp only [hj, hi, not_false_eq_true, not_true_eq_false, if_true, if_false, zero_add]
        unfold Lm; rw [if_neg (by simp [hj]), zero_mul]
      · simp only [hj, hi, not_false_eq_true, if_true]
        unfold Lm
        have hi' : i ∉ insert j S := by simp [hi, hij]
        have hj' : j ∉ insert i S := by simp [hj, Ne.symm hij]
        by_cases hT : T = insert i (insert j S)
        · rw [if_pos ⟨hi', hT⟩, if_pos ⟨hj', hT.trans (Finset.insert_comm i j S)⟩,
            sgn_insert_ne i hj, sgn_insert_ne j hi]
          rcases lt_or_gt_of_ne hij with h | h
          · simp [h, not_lt_of_gt h]; ring
          · simp [h, not_lt_of_gt h]; ring
        · rw [if_neg (by tauto), if_neg (fun h => hT (h.2.trans (Finset.insert_comm j i S)))]
          ring

/-- `a_i a_j + a_j a_i = 0`（X 10–11 行）。 -/
theorem Dm_anticomm (i j : Fin N) : (Dm i * Dm j + Dm j * Dm i : Matrix _ _ R) = 0 := by
  rw [Dm_eq_transpose, Dm_eq_transpose, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
    ← Matrix.transpose_add, add_comm, Lm_anticomm, Matrix.transpose_zero]

/-! ## 粒子数の作用素と次数ごとの分解 -/

/-- `c_i a_i` は `i` の占有数（対角）。 -/
theorem Lm_mul_Dm_self (i : Fin N) (T S : Finset (Fin N)) :
    (Lm i * Dm i : Matrix _ _ R) T S = if i ∈ S ∧ T = S then 1 else 0 := by
  rw [mul_Dm]
  by_cases hS : i ∈ S
  · simp only [hS, if_true, true_and]
    unfold Lm
    rw [Finset.insert_erase hS, sgn_erase_self]
    by_cases hT : T = S <;> simp [hT, sgn_mul_self]
  · simp [hS]

/-- 粒子数の作用素 `Σ_i c_i a_i`。 -/
def numOp : Matrix (Finset (Fin N)) (Finset (Fin N)) R := ∑ i, Lm i * Dm i

theorem numOp_apply (T S : Finset (Fin N)) :
    (numOp : Matrix _ _ R) T S = if T = S then (S.card : R) else 0 := by
  rw [numOp, Matrix.sum_apply]
  simp_rw [Lm_mul_Dm_self]
  by_cases hT : T = S
  · simp [hT]
  · simp [hT]

/-- 次数 `b` への射影（対角）。 -/
def degProj (b : ℕ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  Matrix.diagonal fun S => if S.card = b then 1 else 0

theorem card_lt_succ (S : Finset (Fin N)) : S.card < N + 1 := by
  have := Finset.card_le_univ S; simp at this; omega

/-- 次数ごとの分解：射影の和は恒等。 -/
theorem degProj_sum :
    (∑ b ∈ range (N + 1), (degProj b : Matrix (Finset (Fin N)) (Finset (Fin N)) R)) = 1 := by
  ext T S
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hT : T = S
  · subst hT
    simp only [degProj, Matrix.diagonal_apply_eq, if_true]
    rw [Finset.sum_ite_eq, if_pos (mem_range.2 (card_lt_succ T))]
  · simp [degProj, hT]

/-- 粒子数の作用素は `Σ_b b · P_b`。 -/
theorem numOp_eq_sum : (numOp : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
    ∑ b ∈ range (N + 1), (b : R) • degProj b := by
  ext T S
  rw [numOp_apply, Matrix.sum_apply]
  by_cases hT : T = S
  · subst hT
    simp only [Matrix.smul_apply, degProj, Matrix.diagonal_apply_eq, if_true, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (mem_range.2 (card_lt_succ T))]
  · simp [degProj, hT]

/-- 次数の保存：`P_{b+1} c_i = c_i P_b`。 -/
theorem degProj_Lm (b : ℕ) (i : Fin N) :
    (degProj (b + 1) * Lm i : Matrix _ _ R) = Lm i * degProj b := by
  ext T S
  simp only [degProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold Lm
  by_cases h : i ∉ S ∧ T = insert i S
  · obtain ⟨h1, rfl⟩ := h
    simp [h1, Finset.card_insert_of_notMem h1]
  · simp [h]

/-! ## 整数で番号づけたモードとエネルギー -/

/-- 整数で番号づけたモード：`k ≥ 0` は `c_k`、`-N ≤ k < 0` は `a_{-k-1}`、範囲外は 0。
場 `ψ(z) = Σ_i (c_i z^i + a_i z^{-i-1})`（X 15 行）の `z^k` の係数がちょうど `phi k`。 -/
def phi (k : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  if h : 0 ≤ k ∧ k < N then Lm ⟨k.toNat, by omega⟩
  else if h' : k < 0 ∧ -k ≤ N then Dm ⟨(-k - 1).toNat, by omega⟩ else 0

/-- `phi` の反交換関係：`{φ_k, φ_l} = δ_{k+l=-1}`（範囲内のとき）。 -/
theorem phi_anticomm (k l : ℤ) :
    (phi k * phi l + phi l * phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      if k + l = -1 ∧ -(N : ℤ) ≤ k ∧ k < N then 1 else 0 := by
  unfold phi
  by_cases hk : 0 ≤ k ∧ k < N
  · rw [dif_pos hk]
    by_cases hl : 0 ≤ l ∧ l < N
    · rw [dif_pos hl, Lm_anticomm, if_neg (by omega)]
    · rw [dif_neg hl]
      by_cases hl' : l < 0 ∧ -l ≤ N
      · rw [dif_pos hl', add_comm, anticomm]
        by_cases e : k + l = -1
        · rw [if_pos (Fin.ext (by simp; omega)), if_pos ⟨e, by omega, hk.2⟩]
        · rw [if_neg (fun h => e (by
            have := congrArg Fin.val h; simp at this; omega)), if_neg (fun h => e h.1)]
      · rw [dif_neg hl', mul_zero, zero_mul, add_zero, if_neg (by omega)]
  · rw [dif_neg hk]
    by_cases hk' : k < 0 ∧ -k ≤ N
    · rw [dif_pos hk']
      by_cases hl : 0 ≤ l ∧ l < N
      · rw [dif_pos hl, anticomm]
        by_cases e : k + l = -1
        · rw [if_pos (Fin.ext (by simp; omega)), if_pos ⟨e, by omega, by omega⟩]
        · rw [if_neg (fun h => e (by
            have := congrArg Fin.val h; simp at this; omega)), if_neg (fun h => e h.1)]
      · rw [dif_neg hl]
        by_cases hl' : l < 0 ∧ -l ≤ N
        · rw [dif_pos hl', Dm_anticomm, if_neg (by omega)]
        · rw [dif_neg hl', mul_zero, zero_mul, add_zero, if_neg (by omega)]
    · rw [dif_neg hk', zero_mul, mul_zero, add_zero, if_neg (by omega)]

/-- 2 倍したエネルギー `2h(S) = Σ_{i∈S} (2i+1)`（原典 X 13 行の `h(I) = Σ (i + 1/2)`）。 -/
def e2 (S : Finset (Fin N)) : ℤ := ∑ i ∈ S, (2 * (i : ℤ) + 1)

/-- `phi k` はエネルギーを `k + 1/2` だけずらす（X 24–26 行）。 -/
theorem phi_energy {k : ℤ} {T S : Finset (Fin N)} (h : (phi k : Matrix _ _ R) T S ≠ 0) :
    e2 T = e2 S + 2 * k + 1 := by
  unfold phi at h
  split_ifs at h with h1 h2
  · unfold Lm at h
    split_ifs at h with hc
    · rw [hc.2, e2, Finset.sum_insert hc.1, e2]
      simp only; omega
    · exact absurd rfl h
  · unfold Dm at h
    split_ifs at h with hc
    · rw [hc.2, e2, e2, ← Finset.add_sum_erase _ _ hc.1]
      simp only; omega
    · exact absurd rfl h
  · exact absurd rfl h

/-! ## 場の係数 -/

/-- 割った微分 `ψ_i = ∂^{(i)} ψ`（X 16, 19–20 行）の `z^p` の係数：`C(p+i, i) · φ_{p+i}`
（`C` は一般化二項係数 `Ring.choose`、上の引数は任意の整数）。 -/
def psiC (i : ℕ) (p : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ((Ring.choose (p + i) i : ℤ) : R) • phi (p + i)

/-- `[z^p]ψ_i` はエネルギーを `p + i + 1/2` だけずらす（X 23–26 行）。 -/
theorem psiC_energy {i : ℕ} {p : ℤ} {T S : Finset (Fin N)}
    (h : (psiC i p : Matrix _ _ R) T S ≠ 0) : e2 T = e2 S + 2 * (p + i) + 1 := by
  apply phi_energy (R := R)
  intro h0
  apply h
  simp [psiC, Matrix.smul_apply, h0]

/-- 場の係数の反交換関係。 -/
theorem psiC_anticomm (i j : ℕ) (p q : ℤ) :
    (psiC i p * psiC j q + psiC j q * psiC i p : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      if p + i + (q + j) = -1 ∧ -(N : ℤ) ≤ p + i ∧ p + i < N then
        ((Ring.choose (p + i) i * Ring.choose (q + j) j : ℤ) : R) • 1 else 0 := by
  unfold psiC
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((Ring.choose (q + j) j : ℤ) : R),
    ← smul_add, phi_anticomm]
  split_ifs <;> simp

/-! ## 二項係数の恒等式（有限差分） -/

theorem factorial_mul_choose (r : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * Ring.choose r n = (descPochhammer ℤ n).eval r := by
  rw [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

/-- `m = 1` の交差の恒等式のスカラーの部分：
`Σ_{a=0}^{L} (-1)^a C(L,a) C(a-s-1-j, i) C(s-a+j, j) = (-1)^i C(L, i)`（`L = i + j`）。
多項式 `x ↦ C(x-s-1-j, i) C(s+j-x, j)` は次数 `L`、最高次の係数 `(-1)^j/(i! j!)` なので、
`L` 階の差分で決まる。 -/
theorem binom_key (i j : ℕ) (s : ℤ) :
    ∑ a ∈ range (i + j + 1), (-1 : ℤ) ^ a * ((i + j).choose a : ℤ) *
      (Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j) =
      (-1) ^ i * ((i + j).choose i : ℤ) := by
  open Polynomial in
  set L := i + j with hL
  set P : ℤ[X] := (descPochhammer ℤ i).comp (X - C (s + 1 + j)) *
    (descPochhammer ℤ j).comp (-(X - C (s + j))) with hP
  have hd1 : ((descPochhammer ℤ i).comp (X - C (s + 1 + j))).natDegree = i := by
    rw [natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
  have hd2 : ((descPochhammer ℤ j).comp (-(X - C (s + j)))).natDegree = j := by
    rw [natDegree_comp, descPochhammer_natDegree, natDegree_neg, natDegree_X_sub_C, mul_one]
  have hl1 : ((descPochhammer ℤ i).comp (X - C (s + 1 + j))).leadingCoeff = 1 := by
    rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; omega), (monic_descPochhammer ℤ i).leadingCoeff,
      leadingCoeff_X_sub_C, one_pow, one_mul]
  have hl2 : ((descPochhammer ℤ j).comp (-(X - C (s + j)))).leadingCoeff = (-1) ^ j := by
    rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X_sub_C]; omega),
      (monic_descPochhammer ℤ j).leadingCoeff, leadingCoeff_neg, leadingCoeff_X_sub_C,
      descPochhammer_natDegree, one_mul]
  have hne1 : (descPochhammer ℤ i).comp (X - C (s + 1 + j)) ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hl1; exact zero_ne_one hl1
  have hne2 : (descPochhammer ℤ j).comp (-(X - C (s + j))) ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hl2; exact (pow_ne_zero j (by norm_num)) hl2.symm
  have hdeg : P.natDegree = L := by rw [hP, natDegree_mul hne1 hne2, hd1, hd2]
  have hlead : P.leadingCoeff = (-1) ^ j := by rw [hP, leadingCoeff_mul, hl1, hl2, one_mul]
  have hΔ := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial P) 0
  rw [fwdDiff_iter_eq_sum_shift, hdeg, hlead] at hΔ
  simp only [zero_add, smul_eq_mul, Pi.smul_apply, Pi.natCast_apply] at hΔ
  -- hΔ : Σ_k (-1)^(L-k) C(L,k) P(k) = (-1)^j L!
  have hev : ∀ a : ℕ, P.eval ((a : ℕ) • (1 : ℤ)) = ((i.factorial : ℤ) * j.factorial) *
      (Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j) := by
    intro a
    rw [hP, eval_mul, eval_comp, eval_comp, ← factorial_mul_choose, eval_neg, ← factorial_mul_choose]
    simp only [eval_sub, eval_X, eval_C, nsmul_eq_mul, mul_one, neg_sub]
    ring
  simp_rw [hev] at hΔ
  have hsign : ∀ a ∈ range (L + 1), (-1 : ℤ) ^ a = (-1) ^ L * (-1) ^ (L - a) := by
    intro a ha
    have ha' : a ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [← pow_add, show L + (L - a) = a + 2 * (L - a) by omega, pow_add, pow_mul]
    simp
  have hfac : ((L.factorial : ℕ) : ℤ) = (L.choose i : ℤ) * (i.factorial * j.factorial) := by
    have := Nat.choose_mul_factorial_mul_factorial (show i ≤ L by omega)
    rw [show L - i = j by omega] at this
    rw [← this]; push_cast; ring
  have hpos : ((i.factorial : ℤ) * j.factorial) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  rw [Finset.mul_sum]
  calc ∑ a ∈ range (L + 1), (i.factorial * j.factorial : ℤ) * ((-1) ^ a * (L.choose a : ℤ) *
        (Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j))
      = (-1) ^ L * ∑ a ∈ range (L + 1), (-1 : ℤ) ^ (L - a) * (L.choose a : ℤ) *
        ((i.factorial * j.factorial : ℤ) *
          (Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hsign a ha]; ring
    _ = (i.factorial * j.factorial : ℤ) * ((-1) ^ i * (L.choose i : ℤ)) := by
        rw [hΔ, hfac, hL, pow_add]
        have : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
        linear_combination ((-1 : ℤ) ^ i * ((i + j).choose i : ℤ) * (i.factorial * j.factorial)) * this

/-! ## `m = 1` の交差の恒等式（X 30–38 行の `|I| = |J| = 1` の場合） -/

/-- `(z-w)^L (ψ_i(z) ψ_j(w) + ψ_j(w) ψ_i(z))` の `[z^{-s-1} w^s]` 係数。`L = i + j`
（`h = i + 1/2`, `h' = j + 1/2`, `L = h + h' - 1`）。`(z-w)^L = Σ_a (-1)^a C(L,a) z^{L-a} w^a`。
`m = 1` なので `(-1)^{m²} = -1` で、差が和になる。 -/
def crossOne (i j : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range (i + j + 1), (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) •
    (psiC i (a - s - 1 - (i + j)) * psiC j (s - a) + psiC j (s - a) * psiC i (a - s - 1 - (i + j)))

/-- 交差の恒等式（`m = 1`、有限 `N`）：モードの打ち切りが効かない範囲
（`s + j + 1 ≤ N`, `i ≤ s + N`）で、`[z^{-s-1} w^s]` 係数は `C_{ij} · Id`、
`C_{ij} = (-1)^i C(i+j, i)`（X 36–37 行の `m = 1` の場合）。 -/
theorem crossing_one (i j : ℕ) (s : ℤ) (h1 : s + j + 1 ≤ N) (h2 : (i : ℤ) ≤ s + N) :
    (crossOne i j s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (((-1 : ℤ) ^ i * ((i + j).choose i : ℤ) : ℤ) : R) • 1 := by
  unfold crossOne
  have hterm : ∀ a ∈ range (i + j + 1),
      (psiC i (a - s - 1 - (i + j)) * psiC j (s - a) + psiC j (s - a) * psiC i (a - s - 1 - (i + j)) :
        Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      ((Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j : ℤ) : R) • 1 := by
    intro a ha
    have ha' : a ≤ i + j := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [psiC_anticomm, if_pos ⟨by ring, by omega, by omega⟩]
    congr 4 <;> ring
  rw [Finset.sum_congr rfl fun a ha => by rw [hterm a ha], ← binom_key i j s]
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun a _ => by ring

/-! ## 分解 `C_{ij} · Id = T_+ + T_-` と中間状態のエネルギー（X 97–115 行の `m = 1` の塊） -/

/-- `T_+`：1 つ目の積 `ψ_i(z) ψ_j(w)` の部分（β にまず `[w^{s-a}]ψ_j` が作用）。 -/
def Tplus (i j : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range (i + j + 1), (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) •
    (psiC i (a - s - 1 - (i + j)) * psiC j (s - a))

/-- `T_-`：逆順の積 `ψ_j(w) ψ_i(z)` の部分（`m = 1` では `-(-1)^{m²} = +1`）。 -/
def Tminus (i j : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range (i + j + 1), (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) •
    (psiC j (s - a) * psiC i (a - s - 1 - (i + j)))

/-- `T_+ + T_- = C_{ij} · Id`（X 107–109 行の `m = 1` の塊）。 -/
theorem Tplus_add_Tminus (i j : ℕ) (s : ℤ) (h1 : s + j + 1 ≤ N) (h2 : (i : ℤ) ≤ s + N) :
    (Tplus i j s + Tminus i j s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (((-1 : ℤ) ^ i * ((i + j).choose i : ℤ) : ℤ) : R) • 1 := by
  rw [← crossing_one i j s h1 h2, Tplus, Tminus, crossOne, ← Finset.sum_add_distrib]
  simp only [smul_add]

/-- `T_+` の成分は、`a ∈ [0, L]` とエネルギー `≤ E + H + s` の中間状態 `γ` を通る和
（X 103–105, 110–112 行）。入力 `β` のエネルギー `≤ E`、`h' = j + 1/2 ≤ H` を仮定。 -/
theorem Tplus_factor (i j : ℕ) (s E H : ℤ) (hj : 2 * (j : ℤ) + 1 ≤ 2 * H)
    (α β : Finset (Fin N)) (hβ : e2 β ≤ 2 * E) :
    (Tplus i j s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      ∑ a ∈ range (i + j + 1), ∑ γ ∈ univ.filter (fun γ => e2 γ ≤ 2 * (E + H + s)),
        (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) *
          ((psiC i (a - s - 1 - (i + j)) : Matrix _ _ R) α γ * (psiC j (s - a) : Matrix _ _ R) γ β) := by
  rw [Tplus, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  symm
  apply Finset.sum_filter_of_ne
  intro γ _ hne
  have h0 : (psiC j (s - a) : Matrix _ _ R) γ β ≠ 0 := by
    intro h; apply hne; rw [h, mul_zero, mul_zero]
  have := psiC_energy h0
  omega

/-- `T_-` の成分は、`a ∈ [0, L]` とエネルギー `≤ E + H - s` の中間状態 `γ` を通る和
（X 105–107, 112–113 行）。入力 `β` のエネルギー `≤ E`、`h = i + 1/2 ≤ H` を仮定。 -/
theorem Tminus_factor (i j : ℕ) (s E H : ℤ) (hi : 2 * (i : ℤ) + 1 ≤ 2 * H)
    (α β : Finset (Fin N)) (hβ : e2 β ≤ 2 * E) :
    (Tminus i j s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      ∑ a ∈ range (i + j + 1), ∑ γ ∈ univ.filter (fun γ => e2 γ ≤ 2 * (E + H - s)),
        (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) *
          ((psiC j (s - a) : Matrix _ _ R) α γ *
            (psiC i (a - s - 1 - (i + j)) : Matrix _ _ R) γ β) := by
  rw [Tminus, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ i + j := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  symm
  apply Finset.sum_filter_of_ne
  intro γ _ hne
  have h0 : (psiC i (a - s - 1 - (i + j)) : Matrix _ _ R) γ β ≠ 0 := by
    intro h; apply hne; rw [h, mul_zero, mul_zero]
  have := psiC_energy h0
  omega

/-! ## 階数の上界（X 110–113 行の数え上げ、`m = 1` の塊） -/

/-- 入力をエネルギー `≤ E` の状態に制限した `T_+` は、`(a, γ)`（`0 ≤ a ≤ L`、
`e2 γ ≤ 2(E+H+s)`）を添字とする座標を通って分解するので、階数は `(L+1) · D(E+H+s)` 以下。 -/
theorem Tplus_rank_le {K : Type*} [Field K] (i j : ℕ) (s E H : ℤ)
    (hj : 2 * (j : ℤ) + 1 ≤ 2 * H) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (Tplus i j s : Matrix _ _ K) α β.1).rank ≤
      (i + j + 1) * (univ.filter (fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H + s))).card := by
  let G := {γ : Finset (Fin N) // e2 γ ≤ 2 * (E + H + s)}
  let A : Matrix (Finset (Fin N)) (Fin (i + j + 1) × G) K := fun α ag =>
    (((-1 : ℤ) ^ (ag.1 : ℕ) * ((i + j).choose ag.1 : ℤ) : ℤ) : K) *
      (psiC i (((ag.1 : ℕ) : ℤ) - s - 1 - (i + j)) : Matrix _ _ K) α ag.2.1
  let B : Matrix (Fin (i + j + 1) × G) {β : Finset (Fin N) // e2 β ≤ 2 * E} K := fun ag β =>
    (psiC j (s - ((ag.1 : ℕ) : ℤ)) : Matrix _ _ K) ag.2.1 β.1
  have hAB : (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (Tplus i j s : Matrix _ _ K) α β.1) = A * B := by
    ext α β
    rw [Matrix.of_apply, Tplus_factor i j s E H hj α β.1 β.2, Matrix.mul_apply,
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_subtype (p := fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H + s))
      (univ.filter fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H + s)) (by simp)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [A, B]; ring
  rw [hAB]
  refine (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]


/-- 入力をエネルギー `≤ E` の状態に制限した `T_-` は、`(a, γ)`（`0 ≤ a ≤ L`、
`e2 γ ≤ 2(E+H-s)`）を添字とする座標を通って分解するので、階数は `(L+1) · D(E+H-s)` 以下
（X 112–113 行。塊 1 つで `I, J` を固定しているので、切断 `(I,β) | (J,α)` は行と列の入れ替え
にすぎず、階数は同じ）。 -/
theorem Tminus_rank_le {K : Type*} [Field K] (i j : ℕ) (s E H : ℤ)
    (hi : 2 * (i : ℤ) + 1 ≤ 2 * H) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (Tminus i j s : Matrix _ _ K) α β.1).rank ≤
      (i + j + 1) * (univ.filter (fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H - s))).card := by
  let G := {γ : Finset (Fin N) // e2 γ ≤ 2 * (E + H - s)}
  let A : Matrix (Finset (Fin N)) (Fin (i + j + 1) × G) K := fun α ag =>
    (((-1 : ℤ) ^ (ag.1 : ℕ) * ((i + j).choose ag.1 : ℤ) : ℤ) : K) *
      (psiC j (s - ((ag.1 : ℕ) : ℤ)) : Matrix _ _ K) α ag.2.1
  let B : Matrix (Fin (i + j + 1) × G) {β : Finset (Fin N) // e2 β ≤ 2 * E} K := fun ag β =>
    (psiC i (((ag.1 : ℕ) : ℤ) - s - 1 - (i + j)) : Matrix _ _ K) ag.2.1 β.1
  have hAB : (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (Tminus i j s : Matrix _ _ K) α β.1) = A * B := by
    ext α β
    rw [Matrix.of_apply, Tminus_factor i j s E H hi α β.1 β.2, Matrix.mul_apply,
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_subtype (p := fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H - s))
      (univ.filter fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H - s)) (by simp)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [A, B]; ring
  rw [hAB]
  refine (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]

/-! ## 状態数の上界（X 143–169 行の上からの評価の初等版） -/

/-- 状態数：2 倍したエネルギー `e2` が `K` 以下の状態（`Fin N` の部分集合）の個数。
原典の `D(H)`（X 98 行）は `stateCount (2H)`（`N` が十分大きく、打ち切りが効かないとき）。 -/
def stateCount (K : ℤ) : ℕ := (univ.filter (fun S : Finset (Fin N) => e2 S ≤ K)).card

/-- `Σ_{i<n} e^{-l(2i+1)} ≤ 1/l`（`l > 0`）。望遠鏡和
`e^{-l(2i+1)} (e^l - e^{-l}) = e^{-2li} - e^{-2l(i+1)}` と `e^l - e^{-l} ≥ l` による。 -/
theorem sum_exp_odd_le (n : ℕ) {l : ℝ} (hl : 0 < l) :
    ∑ i ∈ range n, Real.exp (-(l * (2 * (i : ℝ) + 1))) ≤ 1 / l := by
  have hD : l ≤ Real.exp l - Real.exp (-l) := by
    have h1 := Real.add_one_le_exp l
    have h2 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hterm : ∀ i : ℕ, Real.exp (-(l * (2 * (i : ℝ) + 1))) * (Real.exp l - Real.exp (-l)) =
      Real.exp (-(2 * l) * (i : ℝ)) - Real.exp (-(2 * l) * ((i + 1 : ℕ) : ℝ)) := by
    intro i
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 1 <;> (congr 1; ring)
  have hsum : (∑ i ∈ range n, Real.exp (-(l * (2 * (i : ℝ) + 1)))) *
      (Real.exp l - Real.exp (-l)) ≤ 1 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => hterm i,
      Finset.sum_range_sub' (fun i : ℕ => Real.exp (-(2 * l) * (i : ℝ))) n]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-(2 * l) * (n : ℝ))]
  have hS : 0 ≤ ∑ i ∈ range n, Real.exp (-(l * (2 * (i : ℝ) + 1))) :=
    Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  rw [le_div_iff₀ hl]
  nlinarith

/-- 母関数による状態数の上界：任意の `l > 0` で `D ≤ e^{lK} ∏_i (1 + e^{-l(2i+1)}) ≤ e^{lK + 1/l}`
（X 159 行の `D(H) ≤ e^{λH} 𝒵(λ)` に当たる。ここでは `ln 𝒵 ≤ 1/l` という粗い評価で、
原典の漸近 `ln 𝒵(λ) ∼ A/λ` は使わない）。`N` に依らない。 -/
theorem stateCount_le_exp (K : ℕ) {l : ℝ} (hl : 0 < l) :
    (stateCount (N := N) K : ℝ) ≤ Real.exp (l * K + 1 / l) := by
  have hcast : ∀ S : Finset (Fin N), ((e2 S : ℤ) : ℝ) = ∑ i ∈ S, (2 * ((i : ℕ) : ℝ) + 1) := by
    intro S; simp [e2]
  calc (stateCount (N := N) K : ℝ)
      = ∑ S ∈ univ.filter (fun S : Finset (Fin N) => e2 S ≤ K), (1 : ℝ) := by
        simp [stateCount]
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin N) => e2 S ≤ K),
          Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS' : (e2 S : ℝ) ≤ K := by exact_mod_cast (mem_filter.1 hS).2
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    _ ≤ ∑ S : Finset (Fin N), Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun S _ _ => by positivity
    _ = Real.exp (l * K) * ∏ i : Fin N, (1 + Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1)))) := by
        rw [← Finset.mul_sum, Finset.prod_one_add, Finset.powerset_univ]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hcast, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ Real.exp (l * K) * Real.exp (∑ i : Fin N, Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1)))) := by
        gcongr
        rw [Real.exp_sum]
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
        linarith [Real.add_one_le_exp (Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1))))]
    _ ≤ Real.exp (l * K) * Real.exp (1 / l) := by
        gcongr
        rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (-(l * (2 * (i : ℝ) + 1)))) N]
        exact sum_exp_odd_le N hl
    _ = Real.exp (l * K + 1 / l) := by rw [Real.exp_add]

/-- `D ≤ e^{2√K}`（`K ≥ 1`。`l = 1/√K` と置く）。原典の言葉では `ln D(H) ≤ 2√(2H)`、
すなわち `log₂ D(H) ≤ (2√2 / ln 2) √H`（X 168 行の `log₂ D(H) ∼ c√H` の上側を、定数を粗くして
すべての `H` と `N` で示したもの。下側の評価は無い）。 -/
theorem stateCount_le_exp_sqrt (K : ℕ) (hK : 1 ≤ K) :
    (stateCount (N := N) K : ℝ) ≤ Real.exp (2 * Real.sqrt K) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  have h := stateCount_le_exp (N := N) K (inv_pos.2 hs)
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (by positivity)
  have : (Real.sqrt K)⁻¹ * K + 1 / (Real.sqrt K)⁻¹ = 2 * Real.sqrt K := by
    have h1 : (Real.sqrt K)⁻¹ * K = Real.sqrt K := by
      rw [inv_mul_eq_div, div_eq_iff hs.ne', hsq]
    rw [one_div, inv_inv, h1]; ring
  rwa [this] at h

/-! ## `C` を単位行列に直す段（X 127–141 行の `m = 1` の塊） -/

/-- Vandermonde：`Σ_ℓ C(i,ℓ) C(j,ℓ) = C(i+j, i)`（X 130–131 行）。 -/
theorem sum_choose_mul_choose (i j : ℕ) :
    ∑ l ∈ range (i + 1), i.choose l * j.choose l = (i + j).choose i := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hl)
  dsimp only
  rw [show i + 1 - 1 - l = i - l by omega, Nat.choose_symm hl']

/-- `P_{iℓ} = C(i, ℓ)`（`0 ≤ i, ℓ < M`、X 127–128 行）。 -/
def binP (M : ℕ) : Matrix (Fin M) (Fin M) ℤ := fun i l => ((i : ℕ).choose l : ℤ)

/-- `P Pᵀ = [C(i+j, i)]`（X 129–131 行）。 -/
theorem binP_mul_transpose (M : ℕ) :
    binP M * (binP M).transpose = Matrix.of fun i j : Fin M => (((i : ℕ) + j).choose i : ℤ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  simp only [binP, Matrix.transpose_apply]
  rw [Fin.sum_univ_eq_sum_range (fun l => ((i : ℕ).choose l : ℤ) * ((j : ℕ).choose l : ℤ)) M,
    ← Finset.sum_subset (range_subset_range.2 (show (i : ℕ) + 1 ≤ M from i.2))]
  · exact_mod_cast sum_choose_mul_choose i j
  · intro l _ hl
    rw [Nat.choose_eq_zero_of_lt (by simp at hl; omega)]
    simp

/-- `P` は対角が 1 の下三角なので `det P = 1`（X 134–135, 138 行の `m = 1` の場合）。 -/
theorem det_binP (M : ℕ) : (binP M).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [binP]
  · intro i j hij
    have : (i : ℕ) < j := by
      have := OrderDual.toDual_lt_toDual.mp hij; exact this
    simp [binP, Nat.choose_eq_zero_of_lt this]

/-- `m = 1` の塊の `C = [(-1)^i C(i+j, i)]`（X 36 行の `m = 1`）は `ℤ` 上で可逆
（X 138–139 行：`C = (符号の対角) · P Pᵀ`、`det = ±1`）。 -/
theorem crossC_one_isUnit (M : ℕ) :
    IsUnit (Matrix.of fun i j : Fin M => (-1 : ℤ) ^ (i : ℕ) * (((i : ℕ) + j).choose i : ℤ)) := by
  have h : (Matrix.of fun i j : Fin M => (-1 : ℤ) ^ (i : ℕ) * (((i : ℕ) + j).choose i : ℤ)) =
      Matrix.diagonal (fun i : Fin M => (-1 : ℤ) ^ (i : ℕ)) * (binP M * (binP M).transpose) := by
    rw [binP_mul_transpose]
    ext i j
    simp [Matrix.diagonal_mul]
  rw [h, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_binP, Matrix.det_diagonal, mul_one, mul_one]
  exact IsUnit.prod_univ_iff.2 fun i => (isUnit_neg_one (α := ℤ)).pow _
/-! ## `m = 2` の交差の恒等式の真空成分：二項係数の部分 -/

/-- 上側の Vandermonde：`Σ_{t=0}^{T} C(t,a) C(T-t,b) = C(T+1, a+b+1)`。 -/
theorem sum_choose_mul_choose_sub (a b T : ℕ) :
    ∑ t ∈ range (T + 1), t.choose a * (T - t).choose b = (T + 1).choose (a + b + 1) := by
  induction b generalizing T with
  | zero =>
    simp only [Nat.choose_zero_right, mul_one, add_zero]
    induction T with
    | zero =>
      cases a with
      | zero => simp
      | succ a => simp [Nat.choose_eq_zero_of_lt (show 1 < a + 1 + 1 by omega)]
    | succ T ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (T + 1) a]
      ring
  | succ b ihb =>
    induction T with
    | zero => simp [Nat.choose_eq_zero_of_lt]
    | succ T ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hsplit : ∀ t ∈ range (T + 1), t.choose a * (T + 1 - t).choose (b + 1) =
          t.choose a * (T - t).choose b + t.choose a * (T - t).choose (b + 1) := by
        intro t ht
        have ht' : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
        rw [show T + 1 - t = (T - t) + 1 by omega, Nat.choose_succ_succ]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ihb, ih,
        show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, Nat.choose_succ_succ (T + 1) (a + b + 1)]

/-- `C(-1-y, n) = (-1)^n C(y+n, n)`（一般化二項係数の上の引数の符号反転）。 -/
theorem choose_neg_one_sub (y n : ℕ) :
    Ring.choose (-1 - (y : ℤ)) n = (-1) ^ n * ((y + n).choose n : ℤ) := by
  rw [show (-1 - (y : ℤ)) = -((y + 1 : ℕ) : ℤ) by push_cast; ring, Ring.choose_neg,
    show ((y + 1 : ℕ) : ℤ) + n - 1 = ((y + n : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast,
    Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]

/-- `C(x, j) C(-1-x, i) = (-1)^i C(i+j, i) C(x+i, i+j)`。 -/
theorem choose_mul_choose_neg (x i j : ℕ) :
    (x.choose j : ℤ) * Ring.choose (-1 - (x : ℤ)) i =
      (-1) ^ i * (((i + j).choose i : ℤ) * ((x + i).choose (i + j) : ℤ)) := by
  rw [choose_neg_one_sub]
  have := Nat.choose_mul (n := x + i) (k := i + j) (s := i) (by omega)
  rw [show x + i - i = x by omega, show i + j - i = j by omega] at this
  have h' : ((x + i).choose i : ℤ) * (x.choose j : ℤ) =
      ((x + i).choose (i + j) : ℤ) * ((i + j).choose i : ℤ) := by exact_mod_cast this.symm
  linear_combination (-1 : ℤ) ^ i * h'

/-- 上側の Vandermonde のずらした形：`Σ_{x=0}^{R} C(x+i₂, i₂+j₁) C(R-x+i₁, i₁+j₂) = C(R+i₁+i₂+1, L)`。 -/
theorem sum_choose_shift (i₁ i₂ j₁ j₂ R : ℕ) :
    ∑ x ∈ range (R + 1), (x + i₂).choose (i₂ + j₁) * (R - x + i₁).choose (i₁ + j₂) =
      (R + i₁ + i₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) := by
  have hV := sum_choose_mul_choose_sub (i₂ + j₁) (i₁ + j₂) (R + i₁ + i₂)
  rw [show R + i₁ + i₂ + 1 = i₂ + (R + 1) + i₁ by ring, Finset.sum_range_add,
    Finset.sum_range_add] at hV
  rw [show (i₂ + j₁) + (i₁ + j₂) + 1 = i₁ + i₂ + j₁ + j₂ + 1 by ring,
    show i₂ + (R + 1) + i₁ = R + i₁ + i₂ + 1 by ring] at hV
  rw [← hV]
  have h1 : ∑ k ∈ range i₂, k.choose (i₂ + j₁) * (R + i₁ + i₂ - k).choose (i₁ + j₂) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), zero_mul]
  have h3 : ∑ k ∈ range i₁, (i₂ + (R + 1) + k).choose (i₂ + j₁) *
      (R + i₁ + i₂ - (i₂ + (R + 1) + k)).choose (i₁ + j₂) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (n := R + i₁ + i₂ - (i₂ + (R + 1) + k))
        (by simp at hk; omega), mul_zero]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ≤ R := Nat.lt_succ_iff.mp (mem_range.mp hx)
  rw [show R + i₁ + i₂ - (i₂ + x) = R - x + i₁ by omega, add_comm i₂ x]

/-- 2 つの縮約の積を内部の分け方 `x + y = R` で足した値（`m = 2` の真空期待値の和）：
`Σ_x C(x,j₁) C(y,j₂) C(-1-y,i₁) C(-1-x,i₂) = (-1)^{i₁+i₂} C(i₂+j₁,i₂) C(i₁+j₂,i₁) C(R+i₁+i₂+1, L)`、
`L = i₁+i₂+j₁+j₂+1`（X 69–71 行の「全マッチングの極の位数は `L+1`」の係数の形）。 -/
theorem sum_four_choose (i₁ i₂ j₁ j₂ R : ℕ) :
    ∑ x ∈ range (R + 1), ((x.choose j₁ : ℤ) * ((R - x).choose j₂ : ℤ) *
      (Ring.choose (-1 - ((R - x : ℕ) : ℤ)) i₁ * Ring.choose (-1 - (x : ℤ)) i₂)) =
      (-1) ^ (i₁ + i₂) * (((i₂ + j₁).choose i₂ : ℤ) * ((i₁ + j₂).choose i₁ : ℤ)) *
        ((R + i₁ + i₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) : ℤ) := by
  have h := sum_choose_shift i₁ i₂ j₁ j₂ R
  have hz : ((R + i₁ + i₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) : ℤ) =
      ∑ x ∈ range (R + 1), ((x + i₂).choose (i₂ + j₁) : ℤ) * ((R - x + i₁).choose (i₁ + j₂) : ℤ) := by
    rw [← h]; push_cast; rfl
  rw [hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 := choose_mul_choose_neg x i₂ j₁
  have e2 := choose_mul_choose_neg (R - x) i₁ j₂
  rw [pow_add]
  linear_combination ((R - x).choose j₂ * Ring.choose (-1 - ((R - x : ℕ) : ℤ)) i₁ : ℤ) * e1 +
    ((-1) ^ i₂ * (((i₂ + j₁).choose i₂ : ℤ) * ((x + i₂).choose (i₂ + j₁) : ℤ))) * e2
/-! ## `m = 2`：真空成分（空集合 `∅` の行と列）の計算 -/

/-- 消滅 `φ_l`（`l < 0`）は真空 `∅` を 0 に送る。 -/
theorem mul_phi_vac {l : ℤ} (hl : l < 0) (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R)
    (T : Finset (Fin N)) : (M * phi l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) T ∅ = 0 := by
  unfold phi
  rw [dif_neg (by omega)]
  split_ifs with h
  · rw [mul_Dm]; simp
  · simp

/-- 生成 `φ_k`（`k ≥ 0`）は左から真空 `∅` の行に当たると 0。 -/
theorem phi_mul_vac {k : ℤ} (hk : 0 ≤ k) (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R)
    (S : Finset (Fin N)) : (phi k * M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ S = 0 := by
  unfold phi
  split_ifs with h h'
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun U _ => ?_
    simp only [Lm]
    rw [if_neg (fun h => Finset.insert_ne_empty _ _ h.2.symm), zero_mul]
  · omega
  · simp

/-- 真空の 2 点関数 `⟨φ_k φ_l⟩ = [0 ≤ l < N, k + l = -1]`。 -/
def om2 (k l : ℤ) : R := if 0 ≤ l ∧ l < (N : ℤ) ∧ k + l = -1 then 1 else 0

theorem anticomm_cre (k l : ℤ) (hl0 : 0 ≤ l) :
    (phi k * phi l + phi l * phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (om2 (N := N) k l : R) • 1 := by
  rw [phi_anticomm]; unfold om2
  split_ifs <;> first | omega | simp

theorem vac_phi_phi (k l : ℤ) :
    (phi k * phi l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ = om2 (N := N) k l := by
  by_cases hl : l < 0
  · rw [mul_phi_vac hl]; unfold om2; rw [if_neg (by omega)]
  · have h := eq_sub_of_add_eq (anticomm_cre (R := R) (N := N) k l (by omega))
    rw [h, Matrix.sub_apply, Matrix.smul_apply, phi_mul_vac (k := l) (by omega)]
    simp

/-- 4 つの積で、最後の因子を左端へ反交換で運ぶ式。 -/
theorem move_last (a b c d : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (e1 e2 e3 : R)
    (h1 : a * d + d * a = e1 • 1) (h2 : b * d + d * b = e2 • 1) (h3 : c * d + d * c = e3 • 1) :
    a * b * c * d = e3 • (a * b) - e2 • (a * c) + e1 • (b * c) - d * a * b * c := by
  have hc : c * d = e3 • 1 - d * c := eq_sub_of_add_eq h3
  have hb : b * d = e2 • 1 - d * b := eq_sub_of_add_eq h2
  have ha : a * d = e1 • 1 - d * a := eq_sub_of_add_eq h1
  calc a * b * c * d = a * b * (c * d) := by rw [mul_assoc]
    _ = e3 • (a * b) - a * (b * d) * c := by
        rw [hc, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, ← mul_assoc, mul_assoc a b d]
    _ = e3 • (a * b) - (e2 • (a * c) - (a * d) * b * c) := by
        rw [hb, mul_sub, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc, ← mul_assoc]
    _ = _ := by
        rw [ha, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        abel

/-- 真空の 4 点関数（Wick）。 -/
theorem vac_phi4 (k1 k2 k3 k4 : ℤ) :
    (phi k1 * phi k2 * phi k3 * phi k4 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      om2 (N := N) k3 k4 * om2 (N := N) k1 k2 - om2 (N := N) k2 k4 * om2 (N := N) k1 k3 +
        om2 (N := N) k1 k4 * om2 (N := N) k2 k3 := by
  by_cases h4 : k4 < 0
  · rw [mul_phi_vac h4]; simp [om2, show ¬ (0 ≤ k4) by omega]
  · rw [move_last _ _ _ _ _ _ _ (anticomm_cre k1 k4 (by omega)) (anticomm_cre k2 k4 (by omega))
      (anticomm_cre k3 k4 (by omega))]
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, vac_phi_phi, vac_phi_phi, vac_phi_phi, mul_assoc (phi k4 * phi k1),
      mul_assoc (phi k4), phi_mul_vac (k := k4) (by omega)]
    simp only [smul_eq_mul, sub_zero]

/-- 正規積 `:φ_k φ_l:`（X 21–23 行）：消滅（`k < 0`）が生成（`l ≥ 0`）の左にあるときだけ
入れ替えて符号 `-1` を付ける。 -/
def nord (k l : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  if k < 0 ∧ 0 ≤ l then -(phi l * phi k) else phi k * phi l

/-- 正規積 2 つの積の真空成分：左の 2 つが消滅、右の 2 つが生成のときだけ残り、
2 通りの縮約の差になる。 -/
theorem vac_nord_nord (k1 l1 k2 l2 : ℤ) :
    (nord k1 l1 * nord k2 l2 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      if k1 < 0 ∧ l1 < 0 ∧ 0 ≤ k2 ∧ 0 ≤ l2 then
        om2 (N := N) k1 l2 * om2 (N := N) l1 k2 - om2 (N := N) k1 k2 * om2 (N := N) l1 l2
      else 0 := by
  have nA : ∀ k l : ℤ, ¬ (k < 0 ∧ 0 ≤ l) →
      (nord k l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = phi k * phi l :=
    fun k l h => if_neg h
  have nB : ∀ k l : ℤ, k < 0 → 0 ≤ l →
      (nord k l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = -(phi l * phi k) :=
    fun k l h1 h2 => if_pos ⟨h1, h2⟩
  by_cases hl2 : l2 < 0
  · rw [if_neg (by omega), nA k2 l2 (by omega), ← mul_assoc, mul_phi_vac hl2]
  by_cases hk2 : k2 < 0
  · rw [if_neg (by omega), nB k2 l2 hk2 (by omega), mul_neg, ← mul_assoc, Matrix.neg_apply,
      mul_phi_vac hk2, neg_zero]
  rw [nA k2 l2 (by omega)]
  by_cases hk1 : 0 ≤ k1
  · rw [if_neg (by omega), nA k1 l1 (by omega), mul_assoc, phi_mul_vac hk1]
  by_cases hl1 : 0 ≤ l1
  · rw [if_neg (by omega), nB k1 l1 (by omega) hl1, neg_mul, Matrix.neg_apply, mul_assoc,
      phi_mul_vac hl1, neg_zero]
  rw [if_pos ⟨by omega, by omega, by omega, by omega⟩, nA k1 l1 (by omega), ← mul_assoc,
    vac_phi4]
  have h0 : (om2 (N := N) k1 l1 : R) = 0 := by unfold om2; rw [if_neg (by omega)]
  have h0' : (om2 (N := N) k2 l2 : R) = 0 := by unfold om2; rw [if_neg (by omega)]
  rw [h0, h0']; ring
/-- 2 個の場の正規積の係数の重み `C(κ, i₁) C(T-κ, i₂)`（`κ, T-κ` は 2 つの `φ` の添字）。 -/
def cY (i₁ i₂ : ℕ) (T κ : ℤ) : ℤ := Ring.choose κ i₁ * Ring.choose (T - κ) i₂

/-- 添字の和 `T` で書いた `|I| = 2` の場の係数：`Σ_κ C(κ,i₁) C(T-κ,i₂) :φ_κ φ_{T-κ}:`。
`κ = k - N`（`k < 2N`）は `φ` が 0 でない添字 `[-N, N)` を走る。 -/
def Yt (i₁ i₂ : ℕ) (T : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ k ∈ range (2 * N), ((cY i₁ i₂ T ((k : ℤ) - N) : ℤ) : R) •
    nord ((k : ℤ) - N) (T - ((k : ℤ) - N))

/-- `I = {i₁, i₂}` の正規積の場 `Y_I(z) = :ψ_{i₁}(z) ψ_{i₂}(z):`（X 17 行）の `[z^b]` 係数。
`[z^p]ψ_{i₁} = C(p+i₁,i₁) φ_{p+i₁}` と `[z^{b-p}]ψ_{i₂}` の正規積を `p` で足したもので、
`φ` の添字の和は `T = b + i₁ + i₂`。原典は `p` をすべての整数で足すが、範囲外の `φ` は 0。 -/
def Y2 (i₁ i₂ : ℕ) (b : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R := Yt i₁ i₂ (b + i₁ + i₂)

theorem vac_Yt_expand (i₁ i₂ j₁ j₂ : ℕ) (T T' : ℤ) :
    (Yt i₁ i₂ T * Yt j₁ j₂ T' : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ∑ k1 ∈ range (2 * N), ∑ k2 ∈ range (2 * N),
        ((cY i₁ i₂ T ((k1 : ℤ) - N) : ℤ) : R) * ((cY j₁ j₂ T' ((k2 : ℤ) - N) : ℤ) : R) *
          (nord ((k1 : ℤ) - N) (T - ((k1 : ℤ) - N)) * nord ((k2 : ℤ) - N) (T' - ((k2 : ℤ) - N)) :
            Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ := by
  unfold Yt
  rw [Finset.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]

/-- 真空成分の各項：2 つの縮約のどちらかが `κ₁` を決める。 -/
theorem vac_pt (c1 : ℤ → R) (c2 : R) (κ1 κ2 : ℤ) (R' : ℕ) (hN : (R' : ℤ) < N) (hk2 : κ2 < N) :
    c1 κ1 * c2 * (nord κ1 (-2 - R' - κ1) * nord κ2 (R' - κ2) :
      Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      if 0 ≤ κ2 ∧ κ2 ≤ R' then
        (if κ1 = κ2 - R' - 1 then c1 (κ2 - R' - 1) * c2 else 0) -
          (if κ1 = -1 - κ2 then c1 (-1 - κ2) * c2 else 0)
      else 0 := by
  rw [vac_nord_nord]
  unfold om2
  split_ifs <;> first | omega | (subst_vars; ring1) | ring1 | (subst_vars; rename_i h; rw [h]; ring1)

theorem sum_range_ite_eq (A : R) (u : ℤ) (hu1 : -(N : ℤ) ≤ u) (hu2 : u < N) :
    ∑ k ∈ range (2 * N), (if (k : ℤ) - N = u then A else 0) = A := by
  rw [Finset.sum_eq_single_of_mem (u + N).toNat (by simp; omega)]
  · rw [if_pos (by omega)]
  · intro k _ hk
    rw [if_neg]; intro h; apply hk; omega

theorem sum_range_window (g : ℤ → R) (R' : ℕ) (hN : R' < N) :
    ∑ k ∈ range (2 * N), (if 0 ≤ (k : ℤ) - N ∧ (k : ℤ) - N ≤ R' then g ((k : ℤ) - N) else 0) =
      ∑ x ∈ range (R' + 1), g x := by
  rw [← Finset.sum_filter]
  have : (range (2 * N)).filter (fun k : ℕ => 0 ≤ (k : ℤ) - N ∧ (k : ℤ) - N ≤ R') =
      Ico N (N + R' + 1) := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, show N + R' + 1 - N = R' + 1 by omega]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1; push_cast; ring

/-- `m = 2` の真空期待値 `⟨Y_I Y_J⟩`（`Y_J` の添字の和 `R' ≥ 0`、`R' < N`）。 -/
theorem vac_Yt_pos (i₁ i₂ j₁ j₂ R' : ℕ) (hN : R' < N) :
    (Yt i₁ i₂ (-2 - R') * Yt j₁ j₂ R' : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ∑ x ∈ range (R' + 1), (((cY i₁ i₂ (-2 - R') ((x : ℤ) - R' - 1) -
        cY i₁ i₂ (-2 - R') (-1 - x)) * cY j₁ j₂ R' x : ℤ) : R) := by
  rw [vac_Yt_expand, Finset.sum_comm]
  have hin : ∀ k2 ∈ range (2 * N), (∑ k1 ∈ range (2 * N),
      ((cY i₁ i₂ (-2 - R') ((k1 : ℤ) - N) : ℤ) : R) * ((cY j₁ j₂ R' ((k2 : ℤ) - N) : ℤ) : R) *
        (nord ((k1 : ℤ) - N) ((-2 - R') - ((k1 : ℤ) - N)) * nord ((k2 : ℤ) - N) (R' - ((k2 : ℤ) - N)) :
          Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅) =
      if 0 ≤ (k2 : ℤ) - N ∧ (k2 : ℤ) - N ≤ R' then
        (fun κ2 : ℤ => (((cY i₁ i₂ (-2 - R') (κ2 - R' - 1) - cY i₁ i₂ (-2 - R') (-1 - κ2)) *
          cY j₁ j₂ R' κ2 : ℤ) : R)) ((k2 : ℤ) - N) else 0 := by
    intro k2 hk2
    have hk2' : (k2 : ℤ) - N < N := by simp at hk2; omega
    refine Eq.trans (Finset.sum_congr rfl fun k1 _ => vac_pt (fun κ => ((cY i₁ i₂ (-2 - R') κ : ℤ) : R))
      ((cY j₁ j₂ R' ((k2 : ℤ) - N) : ℤ) : R) ((k1 : ℤ) - N) ((k2 : ℤ) - N) R' (by omega) hk2') ?_
    split_ifs with hP
    · rw [Finset.sum_sub_distrib, sum_range_ite_eq _ _ (by omega) (by omega),
        sum_range_ite_eq _ _ (by omega) (by omega)]
      push_cast; ring
    · simp
  rw [Finset.sum_congr rfl hin]
  refine Eq.trans (sum_range_window (fun κ2 : ℤ => (((cY i₁ i₂ (-2 - R') (κ2 - R' - 1) -
    cY i₁ i₂ (-2 - R') (-1 - κ2)) * cY j₁ j₂ R' κ2 : ℤ) : R)) R' hN) ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only

/-- `Y_J` の添字の和が負なら真空期待値は 0。 -/
theorem vac_Yt_neg (i₁ i₂ j₁ j₂ : ℕ) (T T' : ℤ) (hT' : T' < 0) :
    (Yt i₁ i₂ T * Yt j₁ j₂ T' : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ = 0 := by
  rw [vac_Yt_expand]
  refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 _ => ?_
  rw [vac_nord_nord, if_neg (by omega), mul_zero]
/-- `det [C(i+j, i)]`（`I = {i₁, i₂}`, `J = {j₁, j₂}`、X 37 行の行列式）。 -/
def detIJ (i₁ i₂ j₁ j₂ : ℕ) : ℤ :=
  ((i₁ + j₁).choose i₁ : ℤ) * ((i₂ + j₂).choose i₂ : ℤ) -
    ((i₁ + j₂).choose i₁ : ℤ) * ((i₂ + j₁).choose i₂ : ℤ)

/-- `C_{IJ} = (-1)^{C(2,2) + i₁ + i₂} det [C(i+j, i)]`（X 36–37 行の `m = 2`）。 -/
def CIJ2 (i₁ i₂ j₁ j₂ : ℕ) : ℤ := (-1) ^ (1 + i₁ + i₂) * detIJ i₁ i₂ j₁ j₂

/-- 真空期待値の閉じた形：`⟨Y_I Y_J⟩ = C_{IJ} · C(R'+i₁+i₂+1, L)`（`Y_J` の添字の和 `R' ≥ 0`）。 -/
theorem vac_closed (i₁ i₂ j₁ j₂ R' : ℕ) (hN : R' < N) :
    (Yt i₁ i₂ (-2 - R') * Yt j₁ j₂ R' : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((CIJ2 i₁ i₂ j₁ j₂ * ((R' + i₁ + i₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) : ℤ) : ℤ) : R) := by
  rw [vac_Yt_pos _ _ _ _ _ hN, ← Int.cast_sum]
  congr 1
  have hpt : ∀ x ∈ range (R' + 1),
      (cY i₁ i₂ (-2 - R') ((x : ℤ) - R' - 1) - cY i₁ i₂ (-2 - R') (-1 - x)) * cY j₁ j₂ R' x =
        (x.choose j₁ : ℤ) * ((R' - x).choose j₂ : ℤ) *
          (Ring.choose (-1 - ((R' - x : ℕ) : ℤ)) i₁ * Ring.choose (-1 - (x : ℤ)) i₂) -
        (x.choose j₁ : ℤ) * ((R' - x).choose j₂ : ℤ) *
          (Ring.choose (-1 - ((R' - x : ℕ) : ℤ)) i₂ * Ring.choose (-1 - (x : ℤ)) i₁) := by
    intro x hx
    have hx' : x ≤ R' := Nat.lt_succ_iff.mp (mem_range.mp hx)
    unfold cY
    rw [show (x : ℤ) - R' - 1 = -1 - ((R' - x : ℕ) : ℤ) by omega,
      show (-2 - (R' : ℤ)) - (-1 - ((R' - x : ℕ) : ℤ)) = -1 - x by omega,
      show (-2 - (R' : ℤ)) - (-1 - x) = -1 - ((R' - x : ℕ) : ℤ) by omega,
      show (R' : ℤ) - x = ((R' - x : ℕ) : ℤ) by omega]
    simp only [Ring.choose_natCast]
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, sum_four_choose, sum_four_choose,
    show R' + i₂ + i₁ + 1 = R' + i₁ + i₂ + 1 by ring,
    show i₂ + i₁ + j₁ + j₂ + 1 = i₁ + i₂ + j₁ + j₂ + 1 by ring, show i₂ + i₁ = i₁ + i₂ by ring]
  unfold CIJ2 detIJ
  rw [pow_add, pow_add, pow_add]
  ring

/-- 2 つの順序の真空期待値の差：`⟨Y_I(b) Y_J(b')⟩ - ⟨Y_J(b') Y_I(b)⟩ = C_{IJ} C(b'+L, L)`
（`b + b' = -(L+1)`。一般化二項係数なので、`b' ≥ 0` 側と `b' ≤ -L-1` 側が 1 つの多項式で
つながる。X 72–73 行の「`1/(z-w)` の 2 通りの展開の差」の係数の形）。 -/
theorem vac_Y2_sub (i₁ i₂ j₁ j₂ : ℕ) (b b' : ℤ) (hb : b + b' = -((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) + 1))
    (h1 : b' + j₁ + j₂ < N) (h2 : b + i₁ + i₂ < N) :
    (Y2 i₁ i₂ b * Y2 j₁ j₂ b' - Y2 j₁ j₂ b' * Y2 i₁ i₂ b :
      Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((CIJ2 i₁ i₂ j₁ j₂ * Ring.choose (b' + (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) (i₁ + i₂ + j₁ + j₂ + 1) :
        ℤ) : R) := by
  rw [Matrix.sub_apply]
  unfold Y2
  push_cast at hb
  rcases le_or_gt 0 (b' + j₁ + j₂) with hp | hn
  · obtain ⟨R', hR'⟩ := Int.eq_ofNat_of_zero_le hp
    rw [hR', show b + i₁ + i₂ = -2 - (R' : ℤ) by omega, vac_closed _ _ _ _ R' (by omega),
      vac_Yt_neg _ _ _ _ _ _ (by omega), sub_zero,
      show b' + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) = ((R' + i₁ + i₂ + 1 : ℕ) : ℤ) by push_cast; omega,
      Ring.choose_natCast]
  · rcases le_or_gt 0 (b + i₁ + i₂) with hp2 | hn2
    · obtain ⟨R', hR'⟩ := Int.eq_ofNat_of_zero_le hp2
      rw [hR', show b' + j₁ + j₂ = -2 - (R' : ℤ) by omega, vac_closed _ _ _ _ R' (by omega),
        vac_Yt_neg _ _ _ _ _ _ (by omega), zero_sub,
        show b' + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) = -((R' : ℤ) + 1 - i₁ - i₂) by push_cast; omega,
        Ring.choose_neg,
        show (R' : ℤ) + 1 - i₁ - i₂ + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) - 1 =
          ((R' + j₁ + j₂ + 1 : ℕ) : ℤ) by push_cast; ring,
        Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]
      have hs : ∀ a c : ℕ, (a + c).choose a = (c + a).choose c := fun a c => by
        rw [Nat.choose_symm_add, add_comm]
      unfold CIJ2 detIJ
      rw [hs j₁ i₁, hs j₂ i₂, hs j₁ i₂, hs j₂ i₁,
        show j₁ + j₂ + i₁ + i₂ + 1 = i₁ + i₂ + j₁ + j₂ + 1 by ring]
      have hsgn : ((-1 : ℤ) ^ (1 + i₁ + i₂)) * (-1) ^ (i₁ + i₂ + j₁ + j₂ + 1) =
          -(-1) ^ (1 + j₁ + j₂) := by
        rw [← pow_add, show 1 + i₁ + i₂ + (i₁ + i₂ + j₁ + j₂ + 1) = 2 * (i₁ + i₂ + 1) + (j₁ + j₂) by
          ring, pow_add, pow_mul, show 1 + j₁ + j₂ = 1 + (j₁ + j₂) by ring, pow_add]
        simp only [even_two, Even.neg_one_pow, one_pow, one_mul, pow_one]
        ring
      rw [← Int.cast_neg]
      congr 1
      linear_combination (-((((i₁ + j₁).choose i₁ : ℤ) * ((i₂ + j₂).choose i₂ : ℤ) -
        ((i₁ + j₂).choose i₁ : ℤ) * ((i₂ + j₁).choose i₂ : ℤ)) *
          ((R' + j₁ + j₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) : ℤ))) * hsgn
    · rw [vac_Yt_neg _ _ _ _ _ _ hn, vac_Yt_neg _ _ _ _ _ _ hn2, sub_zero,
        show b' + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) = ((i₁ + i₂ : ℕ) : ℤ) by push_cast; omega,
        Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
/-- `m = 2` の交差の作用素：`(z-w)^L (Y_I(z) Y_J(w) - Y_J(w) Y_I(z))` の `[z^{-s-1} w^s]` 係数
（`m = 2` なので `(-1)^{m²} = 1`、`L = h + h' - 1 = i₁ + i₂ + j₁ + j₂ + 1`、X 28–33 行）。 -/
def crossTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1),
    (((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) : ℤ) : R) •
      (Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) * Y2 j₁ j₂ (s - t) -
        Y2 j₁ j₂ (s - t) * Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)))

/-- 交差の恒等式（`m = |I| = |J| = 2`、有限 `N`）の真空成分：打ち切りが効かない範囲
（`s + j₁ + j₂ < N`, `i₁ + i₂ ≤ s + N`）で、`[z^{-s-1} w^s]` 係数の `(∅, ∅)` 成分は
`C_{IJ} = (-1)^{1+i₁+i₂} det [C(i+j, i)]_{i∈I, j∈J}`（X 30–38 行の `m = 2` の場合）。
原典は作用素としての等式（全成分）を述べる。有限 `N` では高いモードを含む状態で打ち切りの
誤差が残る（数値で確認、`N = 8`）ので、ここで示すのは真空成分だけ。 -/
theorem crossing_two_vacuum (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) (h1 : s + j₁ + j₂ < N)
    (h2 : (i₁ : ℤ) + i₂ ≤ s + N) :
    (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) := by
  unfold crossTwo
  rw [Matrix.sum_apply]
  have hterm : ∀ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1),
      ((((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) : ℤ) : R) •
        (Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) * Y2 j₁ j₂ (s - t) -
          Y2 j₁ j₂ (s - t) * Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ))) :
            Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
        ((((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ)) * (CIJ2 i₁ i₂ j₁ j₂ *
          Ring.choose ((s - t) + (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) (i₁ + i₂ + j₁ + j₂ + 1)) : ℤ) : R) := by
    intro t ht
    have ht' : t ≤ i₁ + i₂ + j₁ + j₂ + 1 := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [Matrix.smul_apply, vac_Y2_sub _ _ _ _ _ _ (by push_cast; ring) (by omega)
      (by push_cast; omega), smul_eq_mul]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Int.cast_sum]
  congr 1
  have key := binom_key 0 (i₁ + i₂ + j₁ + j₂ + 1) s
  simp only [zero_add, Ring.choose_zero_right, one_mul, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one] at key
  calc ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1), (-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) *
        (CIJ2 i₁ i₂ j₁ j₂ * Ring.choose ((s - t) + (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) (i₁ + i₂ + j₁ + j₂ + 1))
      = CIJ2 i₁ i₂ j₁ j₂ * ∑ a ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1), (-1 : ℤ) ^ a *
          ((i₁ + i₂ + j₁ + j₂ + 1).choose a : ℤ) *
            Ring.choose (s + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) - a) (i₁ + i₂ + j₁ + j₂ + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show s - t + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) = s + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) - t
          by ring]
        ring
    _ = CIJ2 i₁ i₂ j₁ j₂ := by rw [key, mul_one]


/-! ## `m = 2`：低いモードの状態の上での作用素の等式

方針：(1) 交差の作用素はエネルギーを保つので、真空の列は真空成分だけ（`crossTwo_col_vac`）。
(2) 低いモード `b` の生成 `c_b = φ_b` と交差の作用素は可換（`crossTwo_comm`）。交換子
`[Y_I, φ_k]` は `φ` 1 個に比例し（`Yt_comm`）、二重の交換子の係数は `t` の多項式で次数 `< L`、
`L` 階の差分で消える（`gT_alt_sum`）。(3) 低いモードの状態は真空に `c_b` を掛けたものなので、
列ごとに帰納法（`crossing_two_low`）。 -/

/-- 作用素 `M` は 2 倍のエネルギー `e2` を `d` だけずらす（0 でない成分 `(T, S)` で `e2 T = e2 S + d`）。 -/
def Shifts (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (d : ℤ) : Prop :=
  ∀ T S, M T S ≠ 0 → e2 T = e2 S + d

theorem Shifts.of_eq {M : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d d' : ℤ} (h : Shifts M d)
    (e : d = d') : Shifts M d' := e ▸ h

theorem Shifts.zero (d : ℤ) : Shifts (0 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) d :=
  fun T S h => (h (Matrix.zero_apply T S)).elim

theorem Shifts.add {A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d : ℤ} (hA : Shifts A d)
    (hB : Shifts B d) : Shifts (A + B) d := by
  intro T S h
  rw [Matrix.add_apply] at h
  by_cases ha : A T S = 0
  · rw [ha, zero_add] at h; exact hB T S h
  · exact hA T S ha

theorem Shifts.neg {A : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d : ℤ} (hA : Shifts A d) :
    Shifts (-A) d := by
  intro T S h; rw [Matrix.neg_apply, neg_ne_zero] at h; exact hA T S h

theorem Shifts.sub {A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d : ℤ} (hA : Shifts A d)
    (hB : Shifts B d) : Shifts (A - B) d := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem Shifts.smul {A : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d : ℤ} (c : R)
    (hA : Shifts A d) : Shifts (c • A) d := by
  intro T S h; rw [Matrix.smul_apply, smul_eq_mul] at h; exact hA T S (right_ne_zero_of_mul h)

theorem Shifts.mul {A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d₁ d₂ : ℤ}
    (hA : Shifts A d₁) (hB : Shifts B d₂) : Shifts (A * B) (d₁ + d₂) := by
  intro T S h
  rw [Matrix.mul_apply] at h
  obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hA T γ (left_ne_zero_of_mul hγ), hB γ S (right_ne_zero_of_mul hγ)]; ring

theorem Shifts.sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Finset (Fin N)) (Finset (Fin N)) R)
    {d : ℤ} (h : ∀ i ∈ s, Shifts (f i) d) : Shifts (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Shifts.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Shifts_phi (k : ℤ) : Shifts (phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (2 * k + 1) :=
  fun _ _ h => by have := phi_energy (R := R) h; omega

theorem Shifts_nord (k l : ℤ) :
    Shifts (nord k l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (2 * (k + l) + 2) := by
  unfold nord
  split_ifs
  · exact ((Shifts_phi l).mul (Shifts_phi k)).neg.of_eq (by ring)
  · exact ((Shifts_phi k).mul (Shifts_phi l)).of_eq (by ring)

theorem Shifts_Yt (i₁ i₂ : ℕ) (T : ℤ) :
    Shifts (Yt i₁ i₂ T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (2 * T + 2) :=
  Shifts.sum _ _ fun _ _ => ((Shifts_nord _ _).smul _).of_eq (by ring)

/-- 交差の作用素はエネルギーを保つ（X 24–26 行：`[z^b]Y_I` は `b + h(I)` だけずらす）。 -/
theorem Shifts_crossTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) :
    Shifts (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) 0 := by
  unfold crossTwo Y2
  refine Shifts.sum _ _ fun t _ => Shifts.smul _ (Shifts.sub ?_ ?_)
  · exact ((Shifts_Yt _ _ _).mul (Shifts_Yt _ _ _)).of_eq (by push_cast; ring)
  · exact ((Shifts_Yt _ _ _).mul (Shifts_Yt _ _ _)).of_eq (by push_cast; ring)

theorem e2_eq_zero {S : Finset (Fin N)} (h : e2 S = 0) : S = ∅ := by
  by_contra hS
  have : 0 < e2 S :=
    Finset.sum_pos (fun i _ => by positivity) (Finset.nonempty_iff_ne_empty.2 hS)
  omega

/-- 真空の列：`X α ∅ = C_{IJ} [α = ∅]`（真空成分とエネルギーの保存から）。 -/
theorem crossTwo_col_vac (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) (h1 : s + j₁ + j₂ < N)
    (h2 : (i₁ : ℤ) + i₂ ≤ s + N) (α : Finset (Fin N)) :
    (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅ =
      if α = ∅ then ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) else 0 := by
  split_ifs with hα
  · subst hα; exact crossing_two_vacuum i₁ i₂ j₁ j₂ s h1 h2
  · by_contra hne
    have := Shifts_crossTwo (R := R) i₁ i₂ j₁ j₂ s α ∅ hne
    have h0 : e2 (∅ : Finset (Fin N)) = 0 := by simp [e2]
    exact hα (e2_eq_zero (by omega))

/-! ### 交換子 `[Y_I, φ_k]` -/

theorem phi_eq_zero_of {k : ℤ} (h : ¬ (-(N : ℤ) ≤ k ∧ k < N)) :
    (phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = 0 := by
  unfold phi; rw [dif_neg (by omega), dif_neg (by omega)]

/-- 反交換子のスカラー `{φ_x, φ_k} = [x + k = -1, -N ≤ x < N]`。 -/
def ac (x k : ℤ) : R := if x + k = -1 ∧ -(N : ℤ) ≤ x ∧ x < N then 1 else 0

theorem phi_ac (x k : ℤ) :
    (phi x * phi k + phi k * phi x : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (ac (N := N) x k : R) • 1 := by
  rw [phi_anticomm]; unfold ac; split_ifs <;> simp

theorem comm_bil (a b c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (e₁ e₂ : R)
    (h1 : a * c + c * a = e₁ • 1) (h2 : b * c + c * b = e₂ • 1) :
    a * b * c - c * (a * b) = e₂ • a - e₁ • b := by
  have hb : b * c = e₂ • 1 - c * b := eq_sub_of_add_eq h2
  have ha : a * c = e₁ • 1 - c * a := eq_sub_of_add_eq h1
  calc a * b * c - c * (a * b) = a * (b * c) - c * (a * b) := by rw [mul_assoc]
    _ = e₂ • a - (a * c) * b - c * (a * b) := by
        rw [hb, mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
    _ = e₂ • a - e₁ • b := by
        rw [ha, sub_mul, smul_mul_assoc, one_mul, mul_assoc]; abel

/-- 正規積と `φ_k` の交換子：`[:φ_κ φ_l:, φ_k] = {φ_l, φ_k} φ_κ - {φ_κ, φ_k} φ_l`。 -/
theorem nord_comm (κ l k : ℤ) :
    (nord κ l * phi k - phi k * nord κ l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (ac (N := N) l k : R) • phi κ - (ac (N := N) κ k : R) • phi l := by
  unfold nord
  split_ifs
  · have h := comm_bil (phi l) (phi κ) (phi k) _ _ (phi_ac (N := N) (R := R) l k) (phi_ac κ k)
    calc (-(phi l * phi κ) * phi k - phi k * -(phi l * phi κ) :
          Matrix (Finset (Fin N)) (Finset (Fin N)) R)
        = -(phi l * phi κ * phi k - phi k * (phi l * phi κ)) := by
          rw [neg_mul, mul_neg, sub_neg_eq_add]; abel
      _ = _ := by rw [h, neg_sub]
  · exact comm_bil _ _ _ _ _ (phi_ac κ k) (phi_ac l k)

theorem term_comm (i₁ i₂ : ℕ) (T k κ : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    ((cY i₁ i₂ T κ : ℤ) : R) • ((ac (N := N) (T - κ) k : R) •
      (phi κ : Matrix (Finset (Fin N)) (Finset (Fin N)) R) - (ac (N := N) κ k : R) • phi (T - κ)) =
      (if κ = T + 1 + k then ((cY i₁ i₂ T (T + 1 + k) : ℤ) : R) • phi (T + 1 + k) else 0) -
      (if κ = -1 - k then ((cY i₁ i₂ T (-1 - k) : ℤ) : R) • phi (T + 1 + k) else 0) := by
  rw [smul_sub]
  congr 1
  · unfold ac
    split_ifs with h1 h2 <;> first | (exfalso; omega) | (subst h2; simp) | simp
  · unfold ac
    split_ifs with h1 h2 <;>
      first | (exfalso; omega) | (subst h2; rw [show T - (-1 - k) = T + 1 + k by ring]; simp) | simp

theorem sum_window {M : Type*} [AddCommMonoid M] (A : M) (u : ℤ) :
    ∑ k ∈ range (2 * N), (if (k : ℤ) - N = u then A else 0) =
      if -(N : ℤ) ≤ u ∧ u < N then A else 0 := by
  split_ifs with hu
  · rw [Finset.sum_eq_single_of_mem (u + N).toNat (by simp; omega)]
    · rw [if_pos (by omega)]
    · intro k _ hk; rw [if_neg]; intro h; apply hk; omega
  · refine Finset.sum_eq_zero fun k hk => if_neg ?_
    simp at hk; omega

/-- `[Y_I, φ_k]` の係数：`C(T+1+k, i₁) C(-1-k, i₂) - C(-1-k, i₁) C(T+1+k, i₂)`。 -/
def dY (i₁ i₂ : ℕ) (T k : ℤ) : ℤ := cY i₁ i₂ T (T + 1 + k) - cY i₁ i₂ T (-1 - k)

/-- `[Y_I, φ_k] = dY · φ_{T+1+k}`（`T` は `Y_I` の添字の和、`-N ≤ k < N`）。 -/
theorem Yt_comm (i₁ i₂ : ℕ) (T k : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    (Yt i₁ i₂ T * phi k - phi k * Yt i₁ i₂ T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      ((dY i₁ i₂ T k : ℤ) : R) • phi (T + 1 + k) := by
  unfold Yt
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k' ∈ range (2 * N),
      (((cY i₁ i₂ T ((k' : ℤ) - N) : ℤ) : R) • nord ((k' : ℤ) - N) (T - ((k' : ℤ) - N)) * phi k -
        phi k * (((cY i₁ i₂ T ((k' : ℤ) - N) : ℤ) : R) • nord ((k' : ℤ) - N) (T - ((k' : ℤ) - N))) :
          Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (if (k' : ℤ) - N = T + 1 + k then ((cY i₁ i₂ T (T + 1 + k) : ℤ) : R) • phi (T + 1 + k) else 0) -
      (if (k' : ℤ) - N = -1 - k then ((cY i₁ i₂ T (-1 - k) : ℤ) : R) • phi (T + 1 + k) else 0) := by
    intro k' _
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, nord_comm, term_comm i₁ i₂ T k _ hk1 hk2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_window, sum_window,
    if_pos (show -(N : ℤ) ≤ -1 - k ∧ -1 - k < N from ⟨by omega, by omega⟩)]
  unfold dY
  split_ifs with hu
  · rw [Int.cast_sub, sub_smul]
  · rw [phi_eq_zero_of hu]; simp

theorem comm_comm (A B c c₁ c₂ c₃ : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (dA dB dA' dB' : R)
    (hB : B * c - c * B = dB • c₁) (hA : A * c - c * A = dA • c₂)
    (hA' : A * c₁ - c₁ * A = dA' • c₃) (hB' : B * c₂ - c₂ * B = dB' • c₃) :
    (A * B - B * A) * c - c * (A * B - B * A) = (dB * dA' - dA * dB') • c₃ := by
  calc (A * B - B * A) * c - c * (A * B - B * A)
      = A * (B * c - c * B) - (B * c - c * B) * A -
          (B * (A * c - c * A) - (A * c - c * A) * B) := by noncomm_ring
    _ = dB • (A * c₁ - c₁ * A) - dA • (B * c₂ - c₂ * B) := by
        rw [hB, hA, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_sub, smul_sub]
    _ = _ := by rw [hA', hB', smul_smul, smul_smul, ← sub_smul]

/-- 二重の交換子：`[[Y_I(T), Y_J(T')], φ_k]`（`T + T' = -2`）は `φ_k` に比例する。 -/
theorem Yt_Yt_comm (i₁ i₂ j₁ j₂ : ℕ) (T T' k : ℤ) (hTT : T + T' = -2)
    (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) (hu1 : -(N : ℤ) ≤ T' + 1 + k) (hu2 : T' + 1 + k < N)
    (hv1 : -(N : ℤ) ≤ T + 1 + k) (hv2 : T + 1 + k < N) :
    ((Yt i₁ i₂ T * Yt j₁ j₂ T' - Yt j₁ j₂ T' * Yt i₁ i₂ T) * phi k -
      phi k * (Yt i₁ i₂ T * Yt j₁ j₂ T' - Yt j₁ j₂ T' * Yt i₁ i₂ T) :
        Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      ((dY j₁ j₂ T' k * dY i₁ i₂ T (T' + 1 + k) - dY i₁ i₂ T k * dY j₁ j₂ T' (T + 1 + k) : ℤ) : R) •
        phi k := by
  have hA' := Yt_comm (R := R) i₁ i₂ T (T' + 1 + k) hu1 hu2
  have hB' := Yt_comm (R := R) j₁ j₂ T' (T + 1 + k) hv1 hv2
  rw [show T + 1 + (T' + 1 + k) = k by omega] at hA'
  rw [show T' + 1 + (T + 1 + k) = k by omega] at hB'
  rw [comm_comm _ _ _ _ _ _ _ _ _ _ (Yt_comm j₁ j₂ T' k hk1 hk2) (Yt_comm i₁ i₂ T k hk1 hk2) hA' hB']
  push_cast; rfl

/-! ### 有限差分で消える係数 -/

/-- `g : ℕ → ℚ` は次数 `≤ d` の多項式の値。 -/
def PolyLe (d : ℕ) (g : ℕ → ℚ) : Prop :=
  ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧ ∀ t : ℕ, g t = P.eval (t : ℚ)

theorem PolyLe.mono {d d' : ℕ} {g : ℕ → ℚ} (h : PolyLe d g) (hd : d ≤ d') : PolyLe d' g := by
  obtain ⟨P, h1, h2⟩ := h; exact ⟨P, h1.trans hd, h2⟩

theorem PolyLe.congr {d : ℕ} {f g : ℕ → ℚ} (h : PolyLe d f) (he : ∀ t, f t = g t) : PolyLe d g := by
  obtain ⟨P, h1, h2⟩ := h; exact ⟨P, h1, fun t => by rw [← he, h2]⟩

theorem PolyLe.mul {d₁ d₂ : ℕ} {f g : ℕ → ℚ} (hf : PolyLe d₁ f) (hg : PolyLe d₂ g) :
    PolyLe (d₁ + d₂) (fun t => f t * g t) := by
  obtain ⟨P, hP1, hP2⟩ := hf; obtain ⟨Q, hQ1, hQ2⟩ := hg
  exact ⟨P * Q, Polynomial.natDegree_mul_le.trans (add_le_add hP1 hQ1),
    fun t => by rw [Polynomial.eval_mul, ← hP2, ← hQ2]⟩

theorem PolyLe.sub {d : ℕ} {f g : ℕ → ℚ} (hf : PolyLe d f) (hg : PolyLe d g) :
    PolyLe d (fun t => f t - g t) := by
  obtain ⟨P, hP1, hP2⟩ := hf; obtain ⟨Q, hQ1, hQ2⟩ := hg
  exact ⟨P - Q, (Polynomial.natDegree_sub_le P Q).trans (max_le hP1 hQ1),
    fun t => by rw [Polynomial.eval_sub, ← hP2, ← hQ2]⟩

/-- `t ↦ C(a t + c, n)` は次数 `≤ n` の多項式。 -/
theorem PolyLe.choose (a c : ℤ) (n : ℕ) (f : ℕ → ℤ) (hf : ∀ t : ℕ, f t = a * t + c) :
    PolyLe n (fun t => ((Ring.choose (f t) n : ℤ) : ℚ)) := by
  open Polynomial in
  refine ⟨C ((n.factorial : ℚ)⁻¹) * (descPochhammer ℚ n).comp (C (a : ℚ) * X + C (c : ℚ)), ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [descPochhammer_natDegree]
    calc n * (C (a : ℚ) * X + C (c : ℚ)).natDegree ≤ n * 1 := Nat.mul_le_mul_left _ natDegree_linear_le
      _ = n := mul_one n
  · intro t
    have h := factorial_mul_choose (f t) n
    have h' : (n.factorial : ℚ) * ((Ring.choose (f t) n : ℤ) : ℚ) =
        (descPochhammer ℚ n).eval ((f t : ℤ) : ℚ) := by
      rw [← descPochhammer_eval_cast ℚ n (f t), ← h, Int.cast_mul, Int.cast_natCast]
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X]
    rw [show (a : ℚ) * (t : ℚ) + c = ((f t : ℤ) : ℚ) by rw [hf t]; push_cast; ring, ← h']
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp

/-- 次数 `< L` の多項式の `L` 階の交代和は 0。 -/
theorem PolyLe.diff_zero {d L : ℕ} {g : ℕ → ℚ} (h : PolyLe d g) (hd : d < L) :
    ∑ t ∈ range (L + 1), (-1 : ℚ) ^ t * (L.choose t : ℚ) * g t = 0 := by
  obtain ⟨P, hPd, hP⟩ := h
  have hΔ := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (lt_of_le_of_lt hPd hd)) 0
  rw [fwdDiff_iter_eq_sum_shift] at hΔ
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at hΔ
  have hsum : ∑ t ∈ range (L + 1), (-1 : ℚ) ^ t * (L.choose t : ℚ) * g t =
      (-1) ^ L * ∑ k ∈ range (L + 1), (((-1 : ℤ) ^ (L - k) * L.choose k : ℤ) • P.eval (k : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hsign : (-1 : ℚ) ^ t = (-1) ^ L * (-1) ^ (L - t) := by
      rw [← pow_add, show L + (L - t) = t + 2 * (L - t) by omega, pow_add, pow_mul]
      simp
    rw [hP t, zsmul_eq_mul, hsign]
    push_cast
    ring
  rw [hsum, hΔ, mul_zero]

theorem polyLe_dY (i₁ i₂ : ℕ) (T k : ℕ → ℤ) (a b c e : ℤ) (hT : ∀ t : ℕ, T t = a * t + b)
    (hk : ∀ t : ℕ, k t = c * t + e) :
    PolyLe (i₁ + i₂) (fun t => ((dY i₁ i₂ (T t) (k t) : ℤ) : ℚ)) := by
  have p1 := PolyLe.choose (a + c) (b + 1 + e) i₁ (fun t => T t + 1 + k t)
    (fun t => by simp only [hT, hk]; ring)
  have p2 := PolyLe.choose (-c) (-1 - e) i₂ (fun t => T t - (T t + 1 + k t))
    (fun t => by simp only [hT, hk]; ring)
  have p3 := PolyLe.choose (-c) (-1 - e) i₁ (fun t => -1 - k t) (fun t => by simp only [hk]; ring)
  have p4 := PolyLe.choose (a + c) (b + 1 + e) i₂ (fun t => T t - (-1 - k t))
    (fun t => by simp only [hT, hk]; ring)
  refine ((p1.mul p2).sub (p3.mul p4)).congr fun t => ?_
  simp only [dY, cY, Int.cast_sub, Int.cast_mul]

/-- 交差の作用素の `t` 番目の項：`Y_I` の添字の和。 -/
def Tt (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) (t : ℕ) : ℤ :=
  (t : ℤ) - s - 1 - ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) + i₁ + i₂

/-- 交差の作用素の `t` 番目の項：`Y_J` の添字の和。 -/
def Tpt (j₁ j₂ : ℕ) (s : ℤ) (t : ℕ) : ℤ := s - t + j₁ + j₂

/-- `t` 番目の項と `φ_k` の二重の交換子の係数。 -/
def gT (i₁ i₂ j₁ j₂ : ℕ) (s k : ℤ) (t : ℕ) : ℤ :=
  dY j₁ j₂ (Tpt j₁ j₂ s t) k * dY i₁ i₂ (Tt i₁ i₂ j₁ j₂ s t) (Tpt j₁ j₂ s t + 1 + k) -
    dY i₁ i₂ (Tt i₁ i₂ j₁ j₂ s t) k * dY j₁ j₂ (Tpt j₁ j₂ s t) (Tt i₁ i₂ j₁ j₂ s t + 1 + k)

/-- `gT` は `t` の次数 `≤ i₁+i₂+j₁+j₂ < L` の多項式なので、`L` 階の交代和は 0。 -/
theorem gT_alt_sum (i₁ i₂ j₁ j₂ : ℕ) (s k : ℤ) :
    ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1), (-1 : ℤ) ^ t *
      ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) * gT i₁ i₂ j₁ j₂ s k t = 0 := by
  have q1 := polyLe_dY j₁ j₂ (Tpt j₁ j₂ s) (fun _ => k) (-1) (s + j₁ + j₂) 0 k
    (fun t => by unfold Tpt; ring) (fun t => by ring)
  have q2 := polyLe_dY i₁ i₂ (Tt i₁ i₂ j₁ j₂ s) (fun t => Tpt j₁ j₂ s t + 1 + k) 1
    (-s - 1 - ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) + i₁ + i₂) (-1) (s + j₁ + j₂ + 1 + k)
    (fun t => by unfold Tt; ring) (fun t => by unfold Tpt; ring)
  have q3 := polyLe_dY i₁ i₂ (Tt i₁ i₂ j₁ j₂ s) (fun _ => k) 1
    (-s - 1 - ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) + i₁ + i₂) 0 k
    (fun t => by unfold Tt; ring) (fun t => by ring)
  have q4 := polyLe_dY j₁ j₂ (Tpt j₁ j₂ s) (fun t => Tt i₁ i₂ j₁ j₂ s t + 1 + k) (-1) (s + j₁ + j₂) 1
    (-s - 1 - ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) + i₁ + i₂ + 1 + k)
    (fun t => by unfold Tpt; ring) (fun t => by unfold Tt; ring)
  have hP : PolyLe (i₁ + i₂ + j₁ + j₂) (fun t => ((gT i₁ i₂ j₁ j₂ s k t : ℤ) : ℚ)) := by
    refine (((q1.mul q2).mono (by omega)).sub ((q3.mul q4).mono (by omega))).congr fun t => ?_
    simp only [gT, Int.cast_sub, Int.cast_mul]
  have := hP.diff_zero (L := i₁ + i₂ + j₁ + j₂ + 1) (by omega)
  have h : ((∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1), (-1 : ℤ) ^ t *
      ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) * gT i₁ i₂ j₁ j₂ s k t : ℤ) : ℚ) = 0 := by
    push_cast; exact this
  exact_mod_cast h

/-- 低いモードの `φ_k`（`0 ≤ k`、`s + j₁ + j₂ + k + 1 < N`、`i₁ + i₂ + k < s + N`）は
`m = 2` の交差の作用素と可換。 -/
theorem crossTwo_comm (i₁ i₂ j₁ j₂ : ℕ) (s k : ℤ) (hk : 0 ≤ k) (h1 : s + j₁ + j₂ + k + 1 < N)
    (h2 : (i₁ : ℤ) + i₂ + k < s + N) :
    (crossTwo i₁ i₂ j₁ j₂ s * phi k - phi k * crossTwo i₁ i₂ j₁ j₂ s :
      Matrix (Finset (Fin N)) (Finset (Fin N)) R) = 0 := by
  unfold crossTwo
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (g := fun t => (((((-1 : ℤ) ^ t *
      ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ)) * gT i₁ i₂ j₁ j₂ s k t : ℤ) : R) •
        (phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R))) ?_]
  · rw [← Finset.sum_smul, ← Int.cast_sum, gT_alt_sum, Int.cast_zero, zero_smul]
  · intro t ht
    have ht' : t ≤ i₁ + i₂ + j₁ + j₂ + 1 := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub,
      show Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) =
        (Yt i₁ i₂ (Tt i₁ i₂ j₁ j₂ s t) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) from rfl,
      show Y2 j₁ j₂ (s - t) = (Yt j₁ j₂ (Tpt j₁ j₂ s t) : Matrix (Finset (Fin N)) (Finset (Fin N)) R)
        from rfl,
      Yt_Yt_comm i₁ i₂ j₁ j₂ _ _ k (by unfold Tt Tpt; push_cast; ring) (by omega) (by omega)
        (by unfold Tpt; omega) (by unfold Tpt; omega) (by unfold Tt; push_cast; omega)
        (by unfold Tt; push_cast; omega),
      smul_smul, ← Int.cast_mul]
    rfl

/-- 交差の恒等式（`m = |I| = |J| = 2`、有限 `N`）を、低いモードの入力の上で作用素として：
入力 `β` のモードがすべて `M` 未満で、`s + j₁ + j₂ + M < N`、`i₁ + i₂ + M ≤ s + N` なら、
`[z^{-s-1} w^s]` 係数の列 `β` は `C_{IJ} e_β`（出力 `α` には制限なし。X 30–38 行の `m = 2`）。
原典にない限定：モードの打ち切り `N` と入力のモードの上界 `M`（原典は無限モードで全成分）。
この範囲の外では、ずれる列が実際にある（`N = 5, 6`、`i, j ≤ 2` の数値で、範囲は多くの場合ちょうど）。 -/
theorem crossing_two_low (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) (M : ℕ)
    (h1 : s + j₁ + j₂ + M < N) (h2 : (i₁ : ℤ) + i₂ + M ≤ s + N)
    (α β : Finset (Fin N)) (hβ : ∀ b ∈ β, (b : ℕ) < M) :
    (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      if α = β then ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) else 0 := by
  induction β using Finset.induction_on generalizing α with
  | empty => exact crossTwo_col_vac i₁ i₂ j₁ j₂ s (by omega) (by omega) α
  | insert b β hb ih =>
    have hb' : (b : ℕ) < M := hβ b (mem_insert_self b β)
    have ih' : ∀ γ, (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) γ β =
        if γ = β then ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) else 0 :=
      fun γ => ih γ (fun x hx => hβ x (mem_insert_of_mem hx))
    have hc := crossTwo_comm (R := R) (N := N) i₁ i₂ j₁ j₂ s ((b : ℕ) : ℤ) (by omega) (by omega)
      (by omega)
    have hphi : (phi ((b : ℕ) : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Lm b := by
      unfold phi
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1
    rw [hphi] at hc
    have hc' := congrFun (congrFun (sub_eq_zero.1 hc) α) β
    rw [mul_Lm, if_pos hb, Matrix.mul_apply] at hc'
    simp only [ih', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hc'
    calc (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α (insert b β)
        = (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α (insert b β) *
            sgn b β * sgn b β := by rw [mul_assoc, sgn_mul_self, mul_one]
      _ = Lm b α β * ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) * sgn b β := by rw [hc']
      _ = _ := by
        unfold Lm
        by_cases hα : α = insert b β
        · rw [if_pos ⟨hb, hα⟩, if_pos hα, mul_comm (sgn b β), mul_assoc, sgn_mul_self, mul_one]
        · rw [if_neg (fun h => hα h.2), if_neg hα, zero_mul, zero_mul]

/-! ## `m = 2`：分解 `C_{IJ} · Id = T_+ + T_-`、階数の上界、状態数の不等式（X 97–126 行） -/

/-- `T_+`（`m = 2`）：`Y_I Y_J` の部分（`β` にまず `[w^{s-t}] Y_J` が作用）。 -/
def TplusTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1),
    ((((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) : ℤ) : R) •
      Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ))) * Y2 j₁ j₂ (s - t)

/-- `T_-`（`m = 2`）：逆順の積 `Y_J Y_I` の部分（`-(-1)^{m²} = -1` の符号つき。
`β` にまず `[z^{t-s-1-L}] Y_I` が作用）。 -/
def TminusTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1),
    (-((((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) : ℤ) : R)) •
      Y2 j₁ j₂ (s - t)) * Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ))

/-- `T_+ + T_- = X`（`X` は `m = 2` の交差の作用素。仮定なし）。 -/
theorem TplusTwo_add_TminusTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) :
    (TplusTwo i₁ i₂ j₁ j₂ s + TminusTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      crossTwo i₁ i₂ j₁ j₂ s := by
  rw [TplusTwo, TminusTwo, crossTwo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mul_assoc, neg_smul, neg_mul, smul_mul_assoc, smul_sub, ← sub_eq_add_neg]

/-- 一般の分解：各 `B t` がエネルギー `≤ E` の入力を `e2 ≤ D` の状態へ送るなら、入力を
`e2 ≤ E` に制限した `Σ_{t<n} A_t B_t` の階数は `n · #{γ : e2 γ ≤ D}` 以下。 -/
theorem rank_sum_mul_le {K : Type*} [Field K] (n : ℕ)
    (A B : ℕ → Matrix (Finset (Fin N)) (Finset (Fin N)) K) (E D : ℤ)
    (hB : ∀ t < n, ∀ γ β : Finset (Fin N), e2 β ≤ E → B t γ β ≠ 0 → e2 γ ≤ D) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ E}) =>
      (∑ t ∈ range n, A t * B t) α β.1).rank ≤ n * stateCount (N := N) D := by
  let G := {γ : Finset (Fin N) // e2 γ ≤ D}
  let A' : Matrix (Finset (Fin N)) (Fin n × G) K := fun α ag => A ag.1 α ag.2.1
  let B' : Matrix (Fin n × G) {β : Finset (Fin N) // e2 β ≤ E} K := fun ag β => B ag.1 ag.2.1 β.1
  have hAB : (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ E}) =>
      (∑ t ∈ range n, A t * B t) α β.1) = A' * B' := by
    ext α β
    rw [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun t => (A t * B t) α β.1)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne (p := fun γ => e2 γ ≤ D)]
    · rw [Finset.sum_subtype (p := fun γ : Finset (Fin N) => e2 γ ≤ D)
        (univ.filter fun γ : Finset (Fin N) => e2 γ ≤ D) (by simp)]
    · intro γ _ hne
      exact hB t t.2 γ β.1 β.2 (right_ne_zero_of_mul hne)
  rw [hAB]
  refine (Matrix.rank_mul_le_left A' B').trans ((Matrix.rank_le_card_width A').trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, stateCount]

/-- 入力を `e2 ≤ 2E` に制限した `T_+`（`m = 2`）の階数は `(L+1) · D(E+H+s)` 以下
（`h(J) = j₁ + j₂ + 1 ≤ H`。X 103–105, 110–112 行）。 -/
theorem TplusTwo_rank_le {K : Type*} [Field K] (i₁ i₂ j₁ j₂ : ℕ) (s E H : ℤ)
    (hJ : (j₁ : ℤ) + j₂ + 1 ≤ H) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (TplusTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1).rank ≤
      (i₁ + i₂ + j₁ + j₂ + 1 + 1) * stateCount (N := N) (2 * (E + H + s)) := by
  refine rank_sum_mul_le _ _ (fun t => Y2 j₁ j₂ (s - t)) _ _ fun t _ γ β hβ hne => ?_
  have := Shifts_Yt (R := K) j₁ j₂ (s - t + j₁ + j₂) γ β hne
  have ht : (0 : ℤ) ≤ t := by positivity
  omega

/-- 入力を `e2 ≤ 2E` に制限した `T_-`（`m = 2`）の階数は `(L+1) · D(E+H-s)` 以下
（`h(I) = i₁ + i₂ + 1 ≤ H`。X 105–107, 112–113 行）。 -/
theorem TminusTwo_rank_le {K : Type*} [Field K] (i₁ i₂ j₁ j₂ : ℕ) (s E H : ℤ)
    (hI : (i₁ : ℤ) + i₂ + 1 ≤ H) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (TminusTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1).rank ≤
      (i₁ + i₂ + j₁ + j₂ + 1 + 1) * stateCount (N := N) (2 * (E + H - s)) := by
  refine rank_sum_mul_le _ _
    (fun t => Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ))) _ _
    fun t ht γ β hβ hne => ?_
  have := Shifts_Yt (R := K) i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ) + i₁ + i₂)
    γ β hne
  push_cast at this
  omega

/-- 行列の階数の劣加法性。 -/
theorem rank_add_le' {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- `e2 β ≤ 2E` の状態のモードは `E` 未満。 -/
theorem mode_lt_of_e2 {β : Finset (Fin N)} {E : ℕ} (hβ : e2 β ≤ 2 * (E : ℤ)) :
    ∀ b ∈ β, (b : ℕ) < E := by
  intro b hb
  have : 2 * ((b : ℕ) : ℤ) + 1 ≤ e2 β :=
    Finset.single_le_sum (f := fun i : Fin N => 2 * (i : ℤ) + 1) (fun i _ => by positivity) hb
  omega

/-- 状態数の不等式（`m = 2`、X 110–126 行の 1 つの塊 `(I, J)` の版）：体 `K` で `C_{IJ} ≠ 0`、
`h(I), h(J) ≤ H`、`s + j₁ + j₂ + E < N`、`i₁ + i₂ + E ≤ s + N` なら
`D(E) ≤ (L+1) (D(E+H+s) + D(E+H-s))`（`D(x) = stateCount (2x)`、`L + 1 = i₁+i₂+j₁+j₂+2`）。
原典にない限定：有限 `N`、塊は 1 つ（原典は `|I|,|J| ≤ 2` の全塊の和を `C ⊗ Id` として使う）。 -/
theorem crossing_two_count {K : Type*} [Field K] (i₁ i₂ j₁ j₂ : ℕ) (s H : ℤ) (E : ℕ)
    (hC : ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : K) ≠ 0) (hI : (i₁ : ℤ) + i₂ + 1 ≤ H)
    (hJ : (j₁ : ℤ) + j₂ + 1 ≤ H) (h1 : s + j₁ + j₂ + E < N) (h2 : (i₁ : ℤ) + i₂ + E ≤ s + N) :
    stateCount (N := N) (2 * E) ≤ (i₁ + i₂ + j₁ + j₂ + 1 + 1) *
      (stateCount (N := N) (2 * (E + H + s)) + stateCount (N := N) (2 * (E + H - s))) := by
  set c : K := ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : K)
  let X : Matrix (Finset (Fin N)) {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)} K :=
    Matrix.of fun α β => (crossTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1
  have hX : ∀ α β, X α β = if α = β.1 then c else 0 := fun α β =>
    crossing_two_low i₁ i₂ j₁ j₂ s E h1 h2 α β.1 (mode_lt_of_e2 β.2)
  let Q : Matrix {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)} (Finset (Fin N)) K :=
    fun β α => if β.1 = α then c⁻¹ else 0
  have hQX : Q * X = 1 := by
    ext β β'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Q, hX, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : β = β'
    · subst h; rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ hC]
    · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h, mul_zero]
  have hcard : stateCount (N := N) (2 * E) ≤ X.rank := by
    have := Matrix.rank_mul_le_right Q X
    rw [hQX, Matrix.rank_one, Fintype.card_subtype] at this
    exact this
  have hsum : X = (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)}) =>
      (TplusTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1) +
      (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)}) =>
      (TminusTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1) := by
    ext α β
    simp only [X, Matrix.of_apply, Matrix.add_apply, ← TplusTwo_add_TminusTwo (R := K)]
  have hp := TplusTwo_rank_le (K := K) (N := N) i₁ i₂ j₁ j₂ s E H hJ
  have hm := TminusTwo_rank_le (K := K) (N := N) i₁ i₂ j₁ j₂ s E H hI
  rw [Nat.mul_add]
  exact hcard.trans ((hsum ▸ rank_add_le' _ _).trans (Nat.add_le_add hp hm))


/-! ## Cauchy–Binet と複合行列（X 131–141 行の一般の `m` の段）

Mathlib には `Matrix.det_mul`（正方行列どうし）はあるが、長方行列の Cauchy–Binet と
複合行列（小行列式の行列）の乗法性は無いので、ここで証明する。 -/

/-- `det (A B)` を `B` の列の選び方 `p` で展開した形。 -/
theorem det_mul_expand {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ p : m → n, (∏ i, B (p i) i) * (A.submatrix id p).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ, Matrix.submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- Cauchy–Binet：`A : m × n`、`B : n × m` で、`det (A B) = Σ_{|K| = m} det A_{·,K} det B_{K,·}`
（`K` は増加順に並べる）。 -/
theorem cauchy_binet {m : ℕ} {n : Type*} [Fintype n] [LinearOrder n]
    (A : Matrix (Fin m) n R) (B : Matrix n (Fin m) R) :
    (A * B).det = ∑ K : {K : Finset n // K.card = m},
      (A.submatrix id (K.1.orderEmbOfFin K.2)).det * (B.submatrix (K.1.orderEmbOfFin K.2) id).det := by
  classical
  rw [det_mul_expand]
  set G : (Fin m → n) → R := fun p => (∏ i, B (p i) i) * (A.submatrix id p).det with hG
  have h0 : ∀ p : Fin m → n, ¬ Function.Injective p → G p = 0 := by
    intro p hp
    simp only [Function.Injective, not_forall] at hp
    obtain ⟨i, j, hij, hne⟩ := hp
    simp only [hG]
    rw [Matrix.det_zero_of_column_eq hne (fun k => by simp [hij]), mul_zero]
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun p _ hp => by
    by_contra h; exact hp (h0 p h))]
  have hK : ∀ K : {K : Finset n // K.card = m},
      (A.submatrix id (K.1.orderEmbOfFin K.2)).det * (B.submatrix (K.1.orderEmbOfFin K.2) id).det =
        ∑ τ : Equiv.Perm (Fin m), G ((K.1.orderEmbOfFin K.2) ∘ τ) := by
    intro K
    rw [Matrix.det_apply' (B.submatrix _ id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hG]
    have : A.submatrix id ((K.1.orderEmbOfFin K.2) ∘ τ) =
        (A.submatrix id (K.1.orderEmbOfFin K.2)).submatrix id τ := by
      ext a b; simp
    rw [this, Matrix.det_permute']
    simp only [Matrix.submatrix_apply, id, Function.comp_apply]
    ring
  rw [Finset.sum_congr rfl fun K _ => hK K, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => (x.1.1.orderEmbOfFin x.1.2) ∘ x.2) ?_ ?_ ?_ ?_
  · intro x _
    simp only [mem_filter, mem_univ, true_and]
    exact (x.1.1.orderEmbOfFin x.1.2).injective.comp x.2.injective
  · rintro ⟨K, τ⟩ _ ⟨K', τ'⟩ _ h
    simp only at h
    have hr : (K.1 : Set n) = K'.1 := by
      rw [← Finset.range_orderEmbOfFin K.1 K.2, ← Finset.range_orderEmbOfFin K'.1 K'.2,
        ← τ.surjective.range_comp, h, τ'.surjective.range_comp]
    have hKK : K = K' := Subtype.ext (Finset.coe_inj.1 hr)
    subst hKK
    have : τ = τ' := by
      ext a
      have := congrFun h a
      simp only [Function.comp_apply] at this
      rw [(K.1.orderEmbOfFin K.2).injective this]
    rw [this]
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    let K : {K : Finset n // K.card = m} :=
      ⟨univ.image p, by rw [Finset.card_image_of_injective _ hp, card_univ, Fintype.card_fin]⟩
    have hmem : ∀ i, p i ∈ Set.range (K.1.orderEmbOfFin K.2) := by
      intro i; rw [Finset.range_orderEmbOfFin]; simp [K]
    let τ0 : Fin m → Fin m := fun i => (hmem i).choose
    have hτ0 : ∀ i, K.1.orderEmbOfFin K.2 (τ0 i) = p i := fun i => (hmem i).choose_spec
    have hinj : Function.Injective τ0 := by
      intro a b hab
      apply hp
      rw [← hτ0 a, ← hτ0 b, hab]
    refine ⟨(K, Equiv.ofBijective τ0 (Finite.injective_iff_bijective.mp hinj)), mem_univ _, ?_⟩
    funext i
    simp [hτ0]
  · intro x _; rfl

/-- `m` 次の複合行列：`(I, J)` 成分は小行列式 `det A_{I,J}`（`I, J` は `m` 元部分集合、増加順）。 -/
def cmpd (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] (A : Matrix n n R) :
    Matrix {K : Finset n // K.card = m} {K : Finset n // K.card = m} R :=
  fun I J => (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

/-- 複合行列の乗法性（Cauchy–Binet）。 -/
theorem cmpd_mul (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] (A B : Matrix n n R) :
    cmpd m (A * B) = cmpd m A * cmpd m B := by
  ext I J
  rw [Matrix.mul_apply]
  have : (A * B).submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) =
      A.submatrix (I.1.orderEmbOfFin I.2) id * B.submatrix id (J.1.orderEmbOfFin J.2) := by
    ext a b; simp [Matrix.mul_apply]
  unfold cmpd
  rw [this, cauchy_binet]
  rfl

theorem cmpd_one (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] :
    cmpd m (1 : Matrix n n R) = 1 := by
  ext I J
  unfold cmpd
  by_cases h : I = J
  · subst h
    rw [Matrix.one_apply_eq]
    rw [show (1 : Matrix n n R).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 from by
      ext a b; simp [Matrix.one_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff], Matrix.det_one]
  · obtain ⟨x, hxI, hxJ⟩ : ∃ x ∈ I.1, x ∉ J.1 := by
      by_contra hc
      push Not at hc
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [I.2, J.2])))
    obtain ⟨k, hk⟩ : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxI
    rw [Matrix.one_apply_ne h]
    apply Matrix.det_eq_zero_of_row_eq_zero k
    intro l
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rw [if_neg]
    intro he
    apply hxJ
    rw [← hk, he]
    exact Finset.orderEmbOfFin_mem J.1 J.2 l

theorem cmpd_transpose (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] (A : Matrix n n R) :
    cmpd m A.transpose = (cmpd m A).transpose := by
  ext I J
  unfold cmpd
  rw [Matrix.transpose_apply, ← Matrix.det_transpose, Matrix.transpose_submatrix,
    Matrix.transpose_transpose]

theorem cmpd_mul_inv (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] (A : Matrix n n R)
    (hA : IsUnit A.det) : cmpd m A * cmpd m A⁻¹ = 1 := by
  rw [← cmpd_mul, Matrix.mul_nonsing_inv A hA, cmpd_one]

/-- 制限と積の交換：`Q I K ≠ 0` が `D I → D K` を保つなら、`D` への制限は積と交換する。 -/
theorem restrict_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (Q Q' : Matrix ι ι R)
    (D : ι → Prop) [DecidablePred D] (hD : ∀ I K, D I → Q I K ≠ 0 → D K) :
    (Q * Q').submatrix (Subtype.val : {I // D I} → ι) (Subtype.val : {I // D I} → ι) =
      Q.submatrix (Subtype.val : {I // D I} → ι) (Subtype.val : {I // D I} → ι) *
        Q'.submatrix (Subtype.val : {I // D I} → ι) (Subtype.val : {I // D I} → ι) := by
  ext I J
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply]
  rw [← Finset.sum_subtype (univ.filter D) (by simp) (fun K => Q I.1 K * Q' K J.1),
    Finset.sum_filter_of_ne (fun K _ hne => hD I.1 K I.2 (left_ne_zero_of_mul hne))]

/-! ## 一般の `m` の定数の行列 `C = (C_{IJ})` の可逆性（X 36–37, 127–141 行） -/

/-- 一般の `m` の定数 `C_{IJ} = (-1)^{C(m,2) + Σ_{i∈I} i} det [C(i+j, i)]_{i∈I, j∈J}`（X 36–37 行）。
`I, J` はモード `< M` の `m` 元部分集合、行列式は `I, J` を増加順に並べた `m × m` 行列。
`m = 2` では `CIJ2` と同じ約束（`C(2,2) = 1`）。`m = 1` では `(-1)^i C(i+j, i)`（`crossC_one_isUnit`）。 -/
def crossC (m M : ℕ) :
    Matrix {K : Finset (Fin M) // K.card = m} {K : Finset (Fin M) // K.card = m} ℤ :=
  fun I J => (-1) ^ (m.choose 2 + ∑ i ∈ I.1, (i : ℕ)) *
    (Matrix.of fun a b : Fin m => (((I.1.orderEmbOfFin I.2 a : ℕ) +
      (J.1.orderEmbOfFin J.2 b : ℕ)).choose (I.1.orderEmbOfFin I.2 a : ℕ) : ℤ)).det

/-- `C = (行の符号の対角) · P^{[m]} (P^{[m]})ᵀ`（X 131–137 行、`P^{[m]}` は `P = [C(i,ℓ)]` の
`m` 次の複合行列。Cauchy–Binet による）。 -/
theorem crossC_eq (m M : ℕ) : crossC m M =
    Matrix.diagonal (fun I : {K : Finset (Fin M) // K.card = m} =>
      (-1 : ℤ) ^ (m.choose 2 + ∑ i ∈ I.1, (i : ℕ))) *
      (cmpd m (binP M) * (cmpd m (binP M)).transpose) := by
  rw [← cmpd_transpose, ← cmpd_mul, binP_mul_transpose]
  ext I J
  rw [Matrix.diagonal_mul]
  rfl

theorem isUnit_det_cmpd_binP (m M : ℕ) : IsUnit (cmpd m (binP M)).det := by
  have hP : IsUnit (binP M).det := by rw [det_binP]; exact isUnit_one
  have h := congrArg Matrix.det (cmpd_mul_inv m (binP M) hP)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- 一般の `m` の `C`（モード `< M` の `m` 元部分集合すべてを添字とする）は `ℤ` 上で可逆。 -/
theorem crossC_isUnit (m M : ℕ) : IsUnit (crossC m M) := by
  rw [crossC_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  exact (IsUnit.prod_univ_iff.2 fun I => (isUnit_neg_one (α := ℤ)).pow _).mul
    ((isUnit_det_cmpd_binP m M).mul (isUnit_det_cmpd_binP m M))

theorem sum_orderEmb {M m : ℕ} (K : Finset (Fin M)) (h : K.card = m) (f : Fin M → ℤ) :
    ∑ x ∈ K, f x = ∑ i, f (K.orderEmbOfFin h i) := by
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ K h]
  rw [Finset.sum_image (fun a _ b _ hab => (K.orderEmbOfFin h).injective hab)]

/-- `P` は下三角なので、`P^{[m]}` の `(I, K)` 成分が 0 でなければ `K` のエネルギーは `I` 以下
（X 133–136 行の「列のリストは行のリストで成分ごとに抑えられる」の、エネルギーの和の形）。 -/
theorem e2_le_of_cmpd_binP_ne {m M : ℕ} (I K : {K : Finset (Fin M) // K.card = m})
    (h : cmpd m (binP M) I K ≠ 0) : e2 K.1 ≤ e2 I.1 := by
  unfold cmpd at h
  rw [Matrix.det_apply] at h
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hprod : ∏ a, (binP M).submatrix (I.1.orderEmbOfFin I.2) (K.1.orderEmbOfFin K.2) (σ a) a ≠ 0 := by
    intro h0; apply hσ; rw [h0, smul_zero]
  have hle : ∀ a, (K.1.orderEmbOfFin K.2 a : ℕ) ≤ (I.1.orderEmbOfFin I.2 (σ a) : ℕ) := by
    intro a
    have := (Finset.prod_ne_zero_iff.1 hprod) a (mem_univ a)
    simp only [Matrix.submatrix_apply, binP] at this
    by_contra hlt
    exact this (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
  unfold e2
  rw [sum_orderEmb K.1 K.2, sum_orderEmb I.1 I.2,
    ← Equiv.sum_comp σ (fun i => 2 * ((I.1.orderEmbOfFin I.2 i : ℕ) : ℤ) + 1)]
  exact Finset.sum_le_sum fun a _ => by have := hle a; omega

/-- エネルギーで切った塊（X 132–141 行：`2h(I) ≤ E` の `m` 元部分集合だけを添字にする）でも
`C` は `ℤ` 上で可逆。下三角性のため Cauchy–Binet の項は切った範囲の外へ出ない。 -/
theorem crossC_restrict_isUnit (m M : ℕ) (E : ℤ) :
    IsUnit ((crossC m M).submatrix
      (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E} → _)
      (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E} → _)) := by
  classical
  have hD : ∀ I K : {K : Finset (Fin M) // K.card = m}, e2 I.1 ≤ E → cmpd m (binP M) I K ≠ 0 →
      e2 K.1 ≤ E := fun I K hI hne => (e2_le_of_cmpd_binP_ne I K hne).trans hI
  have hP : IsUnit (binP M).det := by rw [det_binP]; exact isUnit_one
  have hQr := restrict_mul (cmpd m (binP M)) (cmpd m (binP M)⁻¹) (fun I => e2 I.1 ≤ E) hD
  rw [cmpd_mul_inv m _ hP, Matrix.submatrix_one _ Subtype.val_injective] at hQr
  have hu : IsUnit ((cmpd m (binP M)).submatrix
      (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E} → _)
      (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E} → _)).det := by
    have h := congrArg Matrix.det hQr
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact IsUnit.of_mul_eq_one _ h.symm
  have hS : ∀ I K : {K : Finset (Fin M) // K.card = m}, e2 I.1 ≤ E →
      (Matrix.diagonal (fun I : {K : Finset (Fin M) // K.card = m} =>
        (-1 : ℤ) ^ (m.choose 2 + ∑ i ∈ I.1, (i : ℕ)))) I K ≠ 0 → e2 K.1 ≤ E := by
    intro I K hI hne
    by_cases h : I = K
    · rw [← h]; exact hI
    · exact absurd (Matrix.diagonal_apply_ne _ h) hne
  have e1 := restrict_mul (Matrix.diagonal (fun I : {K : Finset (Fin M) // K.card = m} =>
      (-1 : ℤ) ^ (m.choose 2 + ∑ i ∈ I.1, (i : ℕ))))
    (cmpd m (binP M) * (cmpd m (binP M)).transpose) (fun I => e2 I.1 ≤ E) hS
  have e3 := restrict_mul (cmpd m (binP M)) (cmpd m (binP M)).transpose (fun I => e2 I.1 ≤ E) hD
  rw [crossC_eq, e1, e3, ← Matrix.transpose_submatrix,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
  exact (IsUnit.prod_univ_iff.2 fun I => (isUnit_neg_one (α := ℤ)).pow _).mul (hu.mul hu)

/-- 平坦化の目標 `C ⊗ Id`（X 120–121 行。`m` を固定し `2h(I) ≤ E'` で切った塊、状態の添字 `β`）は
任意の体で満階数：階数 ＝ 塊の添字の個数 × 状態の個数。原典は `m` も動かして束ねる
（`|I| ≠ |J|` は `C_{IJ} = 0` なので `m` ごとの塊の直和で、各塊がこの形）。 -/
theorem rank_crossC_kron {K : Type*} [Field K] (m M : ℕ) (E' : ℤ) (β : Type*) [Fintype β]
    [DecidableEq β] :
    (Matrix.kronecker (((crossC m M).submatrix
        (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E'} → _)
        (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E'} → _)).map
          (Int.cast : ℤ → K)) (1 : Matrix β β K)).rank =
      Fintype.card {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E'} * Fintype.card β := by
  have h := (crossC_restrict_isUnit m M E').map (Int.castRingHom K).mapMatrix
  rw [Matrix.isUnit_iff_isUnit_det] at h
  rw [Matrix.rank_of_isUnit, Fintype.card_prod]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.kronecker, Matrix.det_kronecker, Matrix.det_one, one_pow,
    mul_one]
  exact h.pow _

/-! ## 状態数の下界（X 143–169 行の下からの評価の初等版） -/

theorem sum_range_odd (n : ℕ) : ∑ x ∈ range n, (2 * (x : ℤ) + 1) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- モードがすべて `n` 未満の状態は `e2 ≤ n²`。 -/
theorem e2_le_sq (n : ℕ) (S : Finset (Fin N)) (hS : ∀ i ∈ S, (i : ℕ) < n) : e2 S ≤ (n : ℤ) ^ 2 := by
  have h1 : e2 S = ∑ x ∈ S.map Fin.valEmbedding, (2 * (x : ℤ) + 1) := by
    rw [e2, Finset.sum_map]; rfl
  have h2 : S.map Fin.valEmbedding ⊆ range n := by
    intro x hx
    simp only [Finset.mem_map, Fin.valEmbedding_apply] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact mem_range.2 (hS i hi)
  rw [h1, ← sum_range_odd n]
  exact Finset.sum_le_sum_of_subset_of_nonneg h2 (fun x _ _ => by positivity)

theorem stateCount_mono {K K' : ℤ} (h : K ≤ K') :
    stateCount (N := N) K ≤ stateCount (N := N) K' := by
  unfold stateCount
  exact Finset.card_le_card fun S hS => by
    rw [mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.trans h⟩

/-- `n ≤ N` なら `D ≥ 2^n`（`e2 ≤ n²`）：モード `< n` の部分集合はすべて `e2 ≤ n²`。 -/
theorem stateCount_ge_pow (n : ℕ) (hn : n ≤ N) : 2 ^ n ≤ stateCount (N := N) ((n : ℤ) ^ 2) := by
  set A : Finset (Fin N) := (univ : Finset (Fin N)).filter (fun i : Fin N => (i : ℕ) < n) with hAdef
  have hA : A.card = n := by
    have : A = (univ : Finset (Fin n)).map (Fin.castLEEmb hn) := by
      ext i
      simp only [hAdef, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      constructor
      · intro h; exact ⟨⟨i, h⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; simp
    rw [this, card_map, card_univ, Fintype.card_fin]
  have hle : A.powerset.card ≤ stateCount (N := N) ((n : ℤ) ^ 2) := by
    unfold stateCount
    apply Finset.card_le_card
    intro S hS
    rw [mem_powerset] at hS
    rw [mem_filter]
    refine ⟨mem_univ _, e2_le_sq n S fun i hi => ?_⟩
    have := hS hi
    simp only [hAdef, mem_filter, mem_univ, true_and] at this
    exact this
  rwa [Finset.card_powerset, hA] at hle

/-- `D(K) ≥ 2^{⌊√K⌋}`（`⌊√K⌋ ≤ N`）。 -/
theorem stateCount_ge_two_pow_sqrt (K : ℕ) (hK : Nat.sqrt K ≤ N) :
    2 ^ Nat.sqrt K ≤ stateCount (N := N) K :=
  (stateCount_ge_pow _ hK).trans (stateCount_mono (by exact_mod_cast Nat.sqrt_le' K))

/-- 状態数の両側の評価：`2^{√K - 1} ≤ D ≤ e^{2√K}`（`K ≥ 1`、`⌊√K⌋ ≤ N`）。原典の
`log₂ D(H) ∼ c√H`（X 168 行、`c = 2√A / ln 2`、`A = π²/12`）の両側を、定数を粗くして
（下側 `√2`、上側 `2√2 / ln 2`。`D(H) = stateCount (2H)`）有限 `N` で示したもの。
原典の漸近（定数 `c` そのもの）は出していない。 -/
theorem stateCount_sqrt_bounds (K : ℕ) (hK1 : 1 ≤ K) (hK : Nat.sqrt K ≤ N) :
    (2 : ℝ) ^ (Real.sqrt K - 1) ≤ stateCount (N := N) K ∧
      (stateCount (N := N) K : ℝ) ≤ Real.exp (2 * Real.sqrt K) := by
  refine ⟨?_, stateCount_le_exp_sqrt K hK1⟩
  have h := stateCount_ge_two_pow_sqrt (N := N) K hK
  have hs : Real.sqrt K - 1 ≤ ((Nat.sqrt K : ℕ) : ℝ) := by
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := K); linarith
  calc (2 : ℝ) ^ (Real.sqrt K - 1) ≤ (2 : ℝ) ^ (((Nat.sqrt K : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
    _ = (2 : ℝ) ^ (Nat.sqrt K) := Real.rpow_natCast _ _
    _ ≤ stateCount (N := N) K := by exact_mod_cast h

/-! ## 一般の `m` の交差の恒等式について（未形式化）

* 符号の約束は `crossC`（X 36 行の `(-1)^{C(m,2) + Σ_{i∈I} i}`、`det` は `I, J` を増加順）。
  `m = 3` で数値確認した（`N = 7`、`I, J ⊆ {0,1,2,3}` の 16 組、`s = 0, 1`）：正規積
  `Y_I = Σ Π_a C(k_a, i_a) :φ_{k_1} ⋯ φ_{k_m}:`（`:` は生成を左へ移す置換の符号だけを付ける）、
  `L = Σ i + Σ j + m - 1`、反交換子（`(-1)^{m²} = -1`）で、真空の列はちょうど `C_{IJ} e_∅`。
* 作用素としての一般の `m` の等式はこのファイルに無い。`m ≥ 3` では `[Y_I, φ_k]` が `φ` 1 個ではなく
  `m - 1` 個の場の正規積になるので、`m = 2` の `crossTwo_comm` の型の議論は、大きさの違う
  `(I, J)` の局所性（`|I| ≠ |J|` で `(z-w)^L` を掛けると 0）と合わせた帰納法が要る。 -/

/-! ## 一般の `m`：場 `Y_i[T]` と誤差なしの超交換子（計画 `PLAN_CROSSING.md` §2.2、段 A1–A3）

計画の (Yc)・(Xc) を有限 `N` で、誤差なしで示す。場は自然数の**任意の列** `i`（並べ替え・相異を
仮定しない）について再帰で定義する（原典 X 17 行の `Y_I` は増加列 `I` の場合）。原典にない言い換え：
原典は Wick 展開（X 39–74 行）で示すが、ここでは超交換子の帰納法（計画 §2.1 の「真空で決まる」型）。 -/

/-- 超交換子 `[A, B}_m := A B - (-1)^m B A`（`m` は `A` の大きさ）。 -/
def scomm (m : ℕ) (A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) R := A * B - ((-1 : R) ^ m) • (B * A)

/-- 一般の大きさの場の係数 `Y_i[T]`（`i` は自然数の列、`T` は `φ` の添字の和）。
`Y_{()}[T] = [T = 0]`、`Y_{i₀ :: r}[T] = Σ_{κ ∈ [-N, N)} C(κ, i₀) · N_κ`、
`N_κ = φ_κ Y_r[T-κ]`（`κ ≥ 0`、生成は左）、`N_κ = (-1)^{|r|} Y_r[T-κ] φ_κ`（`κ < 0`、消滅は右）。
原典 X 17–23 行の正規積 `Y_I = :Π ψ_i:` の `[z^b]` 係数は `T = b + Σ_{i∈I} i`（`Yg_one_eq_psiC`・`Yg_two_eq_Y2`）。 -/
noncomputable def Yg : List ℕ → ℤ → Matrix (Finset (Fin N)) (Finset (Fin N)) R
  | [], T => if T = 0 then 1 else 0
  | i₀ :: r, T => ∑ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i₀ : ℤ) : R) •
      (if 0 ≤ κ then phi κ * Yg r (T - κ) else ((-1 : R) ^ r.length) • (Yg r (T - κ) * phi κ))

theorem Yg_cons (i₀ : ℕ) (r : List ℕ) (T : ℤ) :
    (Yg (i₀ :: r) T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      ∑ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i₀ : ℤ) : R) •
        (if 0 ≤ κ then phi κ * Yg (R := R) (N := N) r (T - κ) else ((-1 : R) ^ r.length) • (Yg r (T - κ) * phi κ)) := by
  rw [Yg]

/-- (Yc) の右辺：`Σ_{a < |i|} (-1)^{|i|-1-a} C(-1-k, i_a) Y_{i∖a}[T+1+k]`。 -/
noncomputable def dYg (i : List ℕ) (T k : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range i.length, ((-1 : R) ^ (i.length - 1 - a) * ((Ring.choose (-1 - k) (i.getD a 0) : ℤ) : R)) •
    Yg (i.eraseIdx a) (T + 1 + k)

theorem scomm_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → Matrix (Finset (Fin N)) (Finset (Fin N)) R) (c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) :
    scomm m (∑ x ∈ s, f x) c = ∑ x ∈ s, scomm m (f x) c := by
  unfold scomm; rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]

theorem scomm_smul (m : ℕ) (a : R) (A c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) :
    scomm m (a • A) c = a • scomm m A c := by
  unfold scomm; rw [smul_mul_assoc, mul_smul_comm, smul_comm, ← smul_sub]

theorem scomm_cre (m : ℕ) (x Y c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (e : R)
    (h : x * c + c * x = e • 1) :
    scomm (m + 1) (x * Y) c = x * scomm m Y c + ((-1 : R) ^ m * e) • Y := by
  have hx : x * c = e • 1 - c * x := eq_sub_of_add_eq h
  unfold scomm
  rw [show (-1 : R) ^ (m + 1) = -(-1) ^ m by ring, neg_smul, sub_neg_eq_add, mul_sub, mul_smul_comm,
    ← mul_assoc x c Y, hx]
  simp only [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul, mul_assoc]
  abel

theorem scomm_ann (m : ℕ) (x Y c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (e : R)
    (h : x * c + c * x = e • 1) :
    scomm (m + 1) (((-1 : R) ^ m) • (Y * x)) c =
      ((-1 : R) ^ m * e) • Y - ((-1 : R) ^ m) • (scomm m Y c * x) := by
  have hx : x * c = e • 1 - c * x := eq_sub_of_add_eq h
  unfold scomm
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, hx, mul_one]
  module

/-- **(Yc) 誤差なしの超交換子**（計画 §2.2）：`-N ≤ k < N` なら、有限 `N` で誤差なく
`[Y_i[T], φ_k}_{|i|} = Σ_{a < |i|} (-1)^{|i|-1-a} C(-1-k, i_a) Y_{i∖a}[T+1+k]`。
`m = 2` は既存の `Yt_comm`。原典にない限定：モードの打ち切り `N`（`k` の範囲だけを仮定）。 -/
theorem Yg_scomm (i : List ℕ) (T k : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    scomm i.length (Yg i T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (phi k) = dYg i T k := by
  induction i generalizing T with
  | nil =>
    simp only [Yg, dYg, List.length_nil, range_zero, sum_empty, scomm, pow_zero, one_smul]
    split_ifs <;> simp
  | cons i₀ r ih =>
    have hterm : ∀ κ ∈ Ico (-(N : ℤ)) N,
        scomm (r.length + 1) ((((Ring.choose κ i₀ : ℤ) : R)) •
          (if 0 ≤ κ then phi κ * Yg (R := R) (N := N) r (T - κ) else ((-1 : R) ^ r.length) • (Yg r (T - κ) * phi κ)))
          (phi k) =
        (((Ring.choose κ i₀ : ℤ) : R)) • ((if 0 ≤ κ then phi κ * dYg (R := R) (N := N) r (T - κ) k
            else -(((-1 : R) ^ r.length) • (dYg (R := R) (N := N) r (T - κ) k * phi κ))) +
          ((-1 : R) ^ r.length * (ac (N := N) κ k : R)) • Yg r (T - κ)) := by
      intro κ _
      rw [scomm_smul]
      congr 1
      split_ifs with hκ
      · rw [scomm_cre _ _ _ _ _ (phi_ac κ k), ih]
      · rw [scomm_ann _ _ _ _ _ (phi_ac κ k), ih]; abel
    show scomm (r.length + 1) (∑ κ ∈ Ico (-(N : ℤ)) N, _) (phi k) = _
    rw [scomm_sum, Finset.sum_congr rfl hterm]
    simp only [smul_add, Finset.sum_add_distrib]
    have hac : ∑ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i₀ : ℤ) : R) •
        (((-1 : R) ^ r.length * (ac (N := N) κ k : R)) • Yg (R := R) (N := N) r (T - κ)) =
        ((-1 : R) ^ r.length * ((Ring.choose (-1 - k) i₀ : ℤ) : R)) • Yg r (T + 1 + k) := by
      rw [Finset.sum_eq_single (-1 - k)]
      · unfold ac
        rw [if_pos ⟨by ring, by omega, by omega⟩, smul_smul, show T - (-1 - k) = T + 1 + k by ring]
        congr 1; ring
      · intro κ _ hne
        unfold ac; rw [if_neg (fun h => hne (by omega)), mul_zero, zero_smul, smul_zero]
      · intro h; exact absurd (mem_Ico.2 ⟨by omega, by omega⟩) h
    have hκ : ∀ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i₀ : ℤ) : R) •
        (if 0 ≤ κ then phi κ * dYg (R := R) (N := N) r (T - κ) k
          else -(((-1 : R) ^ r.length) • (dYg (R := R) (N := N) r (T - κ) k * phi κ))) =
        ∑ a ∈ range r.length, ((-1 : R) ^ (r.length + 1 - 1 - (a + 1)) *
          ((Ring.choose (-1 - k) (r.getD a 0) : ℤ) : R)) • (((Ring.choose κ i₀ : ℤ) : R) •
          (if 0 ≤ κ then phi κ * Yg (R := R) (N := N) (r.eraseIdx a) (T + 1 + k - κ)
            else ((-1 : R) ^ (r.eraseIdx a).length) • (Yg (r.eraseIdx a) (T + 1 + k - κ) * phi κ))) := by
      intro κ _
      unfold dYg
      split_ifs with h0
      · rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm, smul_comm, show r.length + 1 - 1 - (a + 1) = r.length - 1 - a by omega,
          show T - κ + 1 + k = T + 1 + k - κ by ring]
      · rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a < r.length := mem_range.1 ha
        rw [List.length_eraseIdx_of_lt ha', show r.length + 1 - 1 - (a + 1) = r.length - 1 - a by omega,
          show T - κ + 1 + k = T + 1 + k - κ by ring]
        obtain ⟨m, hm⟩ : ∃ m, r.length = m + 1 := ⟨r.length - 1, by omega⟩
        rw [hm, show m + 1 - 1 = m by omega, smul_mul_assoc, pow_succ]
        module
    rw [hac, Finset.sum_congr rfl hκ, Finset.sum_comm, dYg, List.length_cons, Finset.sum_range_succ']
    simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [show r.length + 1 - 1 - 0 = r.length by omega]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.smul_sum, Yg_cons]

/-- `m = 1`：`Y_{(i)}[T] = C(T, i) φ_T`。 -/
theorem Yg_single (i : ℕ) (T : ℤ) :
    (Yg [i] T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = ((Ring.choose T i : ℤ) : R) • phi T := by
  simp only [Yg, List.length_nil, pow_zero, one_smul]
  have hterm : ∀ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i : ℤ) : R) •
      (if 0 ≤ κ then phi κ * (if T - κ = 0 then (1 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) else 0)
        else (if T - κ = 0 then (1 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) else 0) * phi κ) =
      if κ = T then ((Ring.choose T i : ℤ) : R) • phi T else 0 := by
    intro κ _
    by_cases h : κ = T
    · subst h; simp
    · have h' : T - κ ≠ 0 := by omega
      simp [h, h']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [phi_eq_zero_of (fun h' => h (mem_Ico.2 h')), smul_zero]

/-- `m = 1` は既存の `psiC`：`Y_{(i)}[p+i] = [z^p] ψ_i`。 -/
theorem Yg_one_eq_psiC (i : ℕ) (p : ℤ) :
    (Yg [i] (p + i) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = psiC i p := by
  rw [Yg_single]; rfl

theorem sum_range_eq_Ico {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ k ∈ range (2 * N), f ((k : ℤ) - N) = ∑ κ ∈ Ico (-(N : ℤ)) N, f κ := by
  refine Finset.sum_nbij' (fun k => (k : ℤ) - N) (fun κ => (κ + N).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_range] at hk; simp only [mem_Ico]; omega
  · intro κ hκ; simp only [mem_Ico] at hκ; simp only [mem_range]; omega
  · intro k _; show ((k : ℤ) - N + N).toNat = k; omega
  · intro κ hκ; simp only [mem_Ico] at hκ; show (((κ + N).toNat : ℕ) : ℤ) - N = κ; omega
  · intro k _; rfl

/-- `m = 2` は既存の `Yt`（正規積 `nord`）：`Y_{(i₁, i₂)}[T] = Yt i₁ i₂ T`。消滅どうしの順序の違いは
反交換関係で吸収される（`κ, l < 0` なら `φ_κ φ_l = -φ_l φ_κ`）。 -/
theorem Yg_two_eq_Yt (i₁ i₂ : ℕ) (T : ℤ) :
    (Yg [i₁, i₂] T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Yt i₁ i₂ T := by
  rw [Yt, sum_range_eq_Ico (fun κ => ((cY i₁ i₂ T κ : ℤ) : R) • nord κ (T - κ))]
  rw [Yg_cons]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Yg_single]
  simp only [List.length_singleton, pow_one, cY, Int.cast_mul, nord]
  by_cases h0 : 0 ≤ κ
  · rw [if_pos h0, if_neg (by omega), mul_smul_comm]; module
  · rw [if_neg h0]
    by_cases h1 : 0 ≤ T - κ
    · rw [if_pos ⟨by omega, h1⟩, smul_mul_assoc]; module
    · rw [if_neg (by omega)]
      have hac := phi_anticomm (R := R) (N := N) κ (T - κ)
      rw [if_neg (by omega)] at hac
      rw [eq_neg_of_add_eq_zero_left hac, smul_mul_assoc]; module

/-- `m = 2` は既存の `Y2`：`Y_{(i₁, i₂)}[b + i₁ + i₂] = Y2 i₁ i₂ b`。 -/
theorem Yg_two_eq_Y2 (i₁ i₂ : ℕ) (b : ℤ) :
    (Yg [i₁, i₂] (b + i₁ + i₂) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Y2 i₁ i₂ b := by
  rw [Yg_two_eq_Yt]; rfl

/-- 一般の交差の作用素（有限 `N`、`L` と `A, B` は自由）：
`X(i, j; L; A, B) = Σ_{a ≤ L} (-1)^a C(L, a) (Y_i[A+a] Y_j[B-a] - (-1)^{|i||j|} Y_j[B-a] Y_i[A+a])`。
`(z-w)^L (Y_I(z) Y_J(w) - (-1)^{m m'} Y_J(w) Y_I(z))` の係数（X 28–33 行、計画 §2.2 の (Xc)）。 -/
noncomputable def Xg (i j : List ℕ) (L : ℕ) (A B : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range (L + 1), ((((-1 : ℤ) ^ a * (L.choose a : ℤ) : ℤ) : R)) •
    (Yg i (A + a) * Yg j (B - a) - ((-1 : R) ^ (i.length * j.length)) • (Yg j (B - a) * Yg i (A + a)))

/-- 積の超交換子の抽象形（`v² = 1`）：`dA = Ac - u cA`、`dB = Bc - v cB` なら
`(AB - s BA) c - uv c (AB - s BA) = (A dB - su dB A) + v (dA B - sv B dA)`。 -/
theorem scomm_mul_gen (u v s : R) (hv : v * v = 1) (A B c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) :
    (A * B - s • (B * A)) * c - (u * v) • (c * (A * B - s • (B * A))) =
      (A * (B * c - v • (c * B)) - (s * u) • ((B * c - v • (c * B)) * A)) +
        v • ((A * c - u • (c * A)) * B - (s * v) • (B * (A * c - u • (c * A)))) := by
  have key : (A * B - s • (B * A)) * c - (u * v) • (c * (A * B - s • (B * A))) =
      (A * (B * c - v • (c * B)) - (s * u) • ((B * c - v • (c * B)) * A)) +
        v • ((A * c - u • (c * A)) * B - (s * v) • (B * (A * c - u • (c * A)))) +
        (1 - v * v) • ((s * u) • (B * (c * A)) - s • (B * (A * c))) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    module
  rw [key, hv, sub_self, zero_smul, add_zero]

theorem neg_one_sq' (q : ℕ) : (-1 : R) ^ q * (-1) ^ q = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem neg_one_pow_mul_succ (p q : ℕ) : (-1 : R) ^ (p * (q + 1)) * (-1) ^ p = (-1) ^ (p * q) := by
  rw [mul_add, mul_one, pow_add, mul_assoc, neg_one_sq', mul_one]

/-- 2 つの場の積の超交換子（計画 §2.2 の (Xc) の 1 項）。誤差なし。 -/
theorem scomm_YY (i j : List ℕ) (S T k : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    scomm (i.length + j.length) ((Yg i S * Yg j T - ((-1 : R) ^ (i.length * j.length)) • (Yg j T * Yg i S) :
      Matrix (Finset (Fin N)) (Finset (Fin N)) R)) (phi k) =
      ∑ b ∈ range j.length, ((-1 : R) ^ (j.length - 1 - b) * ((Ring.choose (-1 - k) (j.getD b 0) : ℤ) : R)) •
          (Yg i S * Yg (j.eraseIdx b) (T + 1 + k) - ((-1 : R) ^ (i.length * (j.eraseIdx b).length)) •
            (Yg (j.eraseIdx b) (T + 1 + k) * Yg i S)) +
        ((-1 : R) ^ j.length) • ∑ a ∈ range i.length,
          ((-1 : R) ^ (i.length - 1 - a) * ((Ring.choose (-1 - k) (i.getD a 0) : ℤ) : R)) •
            (Yg (i.eraseIdx a) (S + 1 + k) * Yg j T - ((-1 : R) ^ ((i.eraseIdx a).length * j.length)) •
              (Yg j T * Yg (i.eraseIdx a) (S + 1 + k))) := by
  have hP := Yg_scomm (R := R) i S k hk1 hk2
  have hQ := Yg_scomm (R := R) j T k hk1 hk2
  unfold scomm at hP hQ ⊢
  rw [pow_add, scomm_mul_gen _ _ _ (neg_one_sq' _), hP, hQ]
  unfold dYg
  congr 1
  · simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b < j.length := mem_range.1 hb
    obtain ⟨q, hq⟩ : ∃ q, j.length = q + 1 := ⟨j.length - 1, by omega⟩
    rw [List.length_eraseIdx_of_lt hb', hq, show q + 1 - 1 = q by omega, neg_one_pow_mul_succ,
      mul_smul_comm, smul_mul_assoc]
    module
  · congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < i.length := mem_range.1 ha
    obtain ⟨p, hp⟩ : ∃ p, i.length = p + 1 := ⟨i.length - 1, by omega⟩
    rw [List.length_eraseIdx_of_lt ha', hp, show p + 1 - 1 = p by omega,
      show (p + 1) * j.length = j.length * (p + 1) by ring, neg_one_pow_mul_succ,
      show j.length * p = p * j.length by ring,
      mul_smul_comm, smul_mul_assoc]
    module

/-- **(Xc) 交差の作用素の超交換子**（計画 §2.2、誤差なし）：`-N ≤ k < N` なら
`[X(i,j;L;A,B), φ_k}_{|i|+|j|}` は、`j` から 1 つ除いた `X(i, j∖b; L; A, B+1+k)` と、
`i` から 1 つ除いた `X(i∖a, j; L; A+1+k, B)` の整数係数の和。 -/
theorem Xg_scomm (i j : List ℕ) (L : ℕ) (A B k : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    scomm (i.length + j.length) (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (phi k) =
      ∑ b ∈ range j.length, ((-1 : R) ^ (j.length - 1 - b) * ((Ring.choose (-1 - k) (j.getD b 0) : ℤ) : R)) •
          Xg i (j.eraseIdx b) L A (B + 1 + k) +
        ((-1 : R) ^ j.length) • ∑ a ∈ range i.length,
          ((-1 : R) ^ (i.length - 1 - a) * ((Ring.choose (-1 - k) (i.getD a 0) : ℤ) : R)) •
            Xg (i.eraseIdx a) j L (A + 1 + k) B := by
  unfold Xg
  rw [scomm_sum]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := range j.length), Finset.sum_comm (s := range i.length),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [scomm_smul, scomm_YY _ _ _ _ _ hk1 hk2, smul_add]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show B - (t : ℤ) + 1 + k = B + 1 + k - t by ring]
    module
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show A + (t : ℤ) + 1 + k = A + 1 + k + t by ring]
    module

/-! ## 一般の `m`：真空期待値（計画 §2.3 の (V1)、段 A4） -/

/-- `Q(W, x) = [x ≥ 0] · multichoose W x`（`W` 個から重複を許して `x` 個。`W = 0` は `[x = 0]`）。 -/
def Qm (W : ℕ) (x : ℤ) : ℤ := if 0 ≤ x then (Nat.multichoose W x.toNat : ℤ) else 0

/-- 真空期待値の定数（`j` の先頭で展開する再帰の行列式）：`K(i, ()) = [i = ()]`、
`K(i, j₀ :: r) = Σ_a (-1)^{|i|-1-a} (-1)^{i_a} C(i_a + j₀, i_a) K(i∖a, r)`。
`|i| ≠ |j|` なら 0（`Kg_length_ne`）、`|i| = |j|` なら符号つきの行列式（`Kg_det`）。 -/
def Kg : List ℕ → List ℕ → ℤ
  | i, [] => if i = [] then 1 else 0
  | i, j₀ :: r => ∑ a ∈ range i.length, (-1) ^ (i.length - 1 - a) * (-1) ^ (i.getD a 0) *
      ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) * Kg (i.eraseIdx a) r

theorem sum_eraseIdx_add : ∀ (l : List ℕ) (a : ℕ), a < l.length →
    (l.eraseIdx a).sum + l.getD a 0 = l.sum
  | [], a, h => absurd h (by simp)
  | x :: l, 0, _ => by simp [add_comm]
  | x :: l, a + 1, h => by
    simp only [List.eraseIdx_cons_succ, List.sum_cons, List.getD_cons_succ]
    have := sum_eraseIdx_add l a (by simp at h; omega)
    omega

/-- `Σ_{x ≤ n} C(x+i, i+j) · multichoose W (n-x) = [j ≤ n] multichoose (W+i+j+1) (n-j)`。 -/
theorem sum_choose_multichoose (i j W n : ℕ) :
    ∑ x ∈ range (n + 1), (x + i).choose (i + j) * Nat.multichoose W (n - x) =
      if j ≤ n then Nat.multichoose (W + i + j + 1) (n - j) else 0 := by
  rcases W with _ | w
  · rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, Nat.multichoose_zero_right, mul_one]
      split_ifs with h
      · have e : n + i = (n - j) + (i + j) := by omega
        rw [Nat.multichoose_eq, show 0 + i + j + 1 + (n - j) - 1 = n + i by omega,
          Nat.choose_symm_of_eq_add e]
      · exact Nat.choose_eq_zero_of_lt (by omega)
    · intro x hx hne
      have hx' : x ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hx)
      obtain ⟨d, hd⟩ : ∃ d, n - x = d + 1 := ⟨n - x - 1, by omega⟩
      rw [hd, Nat.multichoose_zero_succ, mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self n)) h
  · have h := sum_choose_shift w i j 0 n
    have hs : ∀ x ∈ range (n + 1), (x + i).choose (i + j) * Nat.multichoose (w + 1) (n - x) =
        (x + i).choose (i + j) * (n - x + w).choose (w + 0) := by
      intro x hx
      have hx' : x ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [Nat.multichoose_eq, add_zero, Nat.choose_symm_of_eq_add (n := w + 1 + (n - x) - 1)
        (a := n - x) (b := w) (by omega), show w + 1 + (n - x) - 1 = n - x + w by omega]
    rw [Finset.sum_congr rfl hs, h]
    split_ifs with hj
    · have e : n + w + i + 1 = (n - j) + (w + i + j + 0 + 1) := by omega
      rw [Nat.multichoose_eq, show w + 1 + i + j + 1 + (n - j) - 1 = n + w + i + 1 by omega,
        Nat.choose_symm_of_eq_add e]
    · exact Nat.choose_eq_zero_of_lt (by omega)

/-- 真空期待値の畳み込み：`n < N₀` なら
`Σ_{κ ∈ [-N₀, N₀), κ ≥ 0} C(κ, j) C(-1-κ, i) Q(W, n-κ) = (-1)^i C(i+j, i) Q(W+i+j+1, n-j)`。 -/
theorem conv_Qm (i j W N₀ : ℕ) (n : ℤ) (hn : n < N₀) :
    ∑ κ ∈ Ico (-(N₀ : ℤ)) N₀, (if 0 ≤ κ then Ring.choose κ j * Ring.choose (-1 - κ) i * Qm W (n - κ)
      else 0) = (-1) ^ i * ((i + j).choose i : ℤ) * Qm (W + i + j + 1) (n - j) := by
  by_cases hn0 : n < 0
  · rw [Finset.sum_eq_zero, Qm, if_neg (by omega), mul_zero]
    intro κ _
    split_ifs with h
    · rw [Qm, if_neg (by omega), mul_zero]
    · rfl
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' := ⟨n.toNat, by omega⟩
  have hsub : (range (n' + 1)).map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩ ⊆ Ico (-(N₀ : ℤ)) N₀ := by
    intro κ hκ
    simp only [Finset.mem_map, mem_range, Function.Embedding.coeFn_mk] at hκ
    obtain ⟨x, hx, rfl⟩ := hκ
    simp only [mem_Ico]; omega
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · have hterm : ∀ x ∈ range (n' + 1),
        (if 0 ≤ ((x : ℕ) : ℤ) then Ring.choose ((x : ℕ) : ℤ) j * Ring.choose (-1 - ((x : ℕ) : ℤ)) i *
          Qm W ((n' : ℤ) - (x : ℕ)) else 0) =
        (-1) ^ i * ((i + j).choose i : ℤ) * (((x + i).choose (i + j) * Nat.multichoose W (n' - x) : ℕ) : ℤ) := by
      intro x hx
      have hx' : x ≤ n' := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [if_pos (by positivity), Ring.choose_natCast, choose_mul_choose_neg, Qm, if_pos (by omega),
        show ((n' : ℤ) - (x : ℕ)).toNat = n' - x by omega]
      push_cast; ring
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, sum_choose_multichoose]
    unfold Qm
    split_ifs with h1 h2 h2
    · rw [show ((n' : ℤ) - (j : ℤ)).toNat = n' - j by omega]
    · omega
    · omega
    · rfl
  · intro κ _ hκ
    split_ifs with h0
    · have : ¬ (κ ≤ n') := by
        intro h; apply hκ
        simp only [Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
        exact ⟨κ.toNat, by omega, by omega⟩
      rw [Qm, if_neg (by omega), mul_zero]
    · rfl

/-- 長さ 1 以上の場の真空成分は 0（生成は左、消滅は右にあるので）。 -/
theorem Yg_vac (i₀ : ℕ) (r : List ℕ) (T : ℤ) :
    (Yg (i₀ :: r) T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ = 0 := by
  rw [Yg_cons, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun κ _ => ?_
  rw [Matrix.smul_apply]
  split_ifs with h
  · rw [phi_mul_vac h, smul_zero]
  · rw [Matrix.smul_apply, mul_phi_vac (by omega), smul_zero, smul_zero]

/-- **(V1) 2 つの場の積の真空期待値**（計画 §2.3、有限 `N` で誤差なし）：`B < N` なら
`⟨Y_i[A] Y_j[B]⟩ = [A + B = -|j|] K(i, j) Q(Σi + Σj + |j|, B - Σj)`（`A` には条件なし）。 -/
theorem Yg_mul_Yg_vac (j i : List ℕ) (A B : ℤ) (hB : B < N) :
    (Yg i A * Yg j B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((if A + B = -(j.length : ℤ) then Kg i j * Qm (i.sum + j.sum + j.length) (B - j.sum) else 0 : ℤ) : R) := by
  induction j generalizing i A B with
  | nil =>
    simp only [Yg, List.length_nil, List.sum_nil, Nat.cast_zero, neg_zero, add_zero, sub_zero, Kg]
    by_cases hB0 : B = 0
    · subst hB0
      rw [if_pos rfl, mul_one, add_zero]
      cases i with
      | nil =>
        simp only [Yg, List.sum_nil, if_true]
        by_cases hA : A = 0
        · subst hA; simp [Qm]
        · simp [hA]
      | cons i₀ r => rw [Yg_vac]; simp
    · rw [if_neg hB0, mul_zero, Matrix.zero_apply]
      split_ifs with h1 h2
      · subst h2
        simp only [List.sum_nil, Qm, mul_ite, mul_one, mul_zero]
        split_ifs with h3
        · obtain ⟨d, hd⟩ : ∃ d : ℕ, B.toNat = d + 1 := ⟨B.toNat - 1, by omega⟩
          rw [hd, Nat.multichoose_zero_succ]; simp
        · simp
      · simp
      · simp
  | cons j₀ r ih =>
    rw [Yg_cons, Finset.mul_sum, Matrix.sum_apply]
    by_cases hAB : A + B = -((r.length : ℤ) + 1)
    · have hterm : ∀ κ ∈ Ico (-(N : ℤ)) N,
          (Yg i A * (((Ring.choose κ j₀ : ℤ) : R) • (if 0 ≤ κ then phi κ * Yg r (B - κ)
            else ((-1 : R) ^ r.length) • (Yg r (B - κ) * phi κ))) :
            Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
          ((∑ a ∈ range i.length, ((-1) ^ (i.length - 1 - a) * Kg (i.eraseIdx a) r) *
            (if 0 ≤ κ then Ring.choose κ j₀ * Ring.choose (-1 - κ) (i.getD a 0) *
              Qm ((i.eraseIdx a).sum + r.sum + r.length) ((B - r.sum) - κ) else 0) : ℤ) : R) := by
        intro κ hκ
        have hκ' := mem_Ico.1 hκ
        rw [mul_smul_comm, Matrix.smul_apply]
        split_ifs with h0
        · have hc := Yg_scomm (R := R) i A κ hκ'.1 hκ'.2
          unfold scomm at hc
          rw [← mul_assoc, eq_add_of_sub_eq hc, add_mul, Matrix.add_apply, smul_mul_assoc, mul_assoc,
            Matrix.smul_apply, phi_mul_vac h0, smul_zero, add_zero, dYg, Finset.sum_mul, Matrix.sum_apply,
            Finset.smul_sum, Int.cast_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_mul_assoc, Matrix.smul_apply, ih _ _ _ (by omega),
            if_pos (by push_cast at hAB ⊢; omega), smul_eq_mul, smul_eq_mul,
            show B - κ - (r.sum : ℤ) = B - r.sum - κ by ring]
          push_cast
          ring
        · rw [mul_smul_comm, Matrix.smul_apply, ← mul_assoc, mul_phi_vac (by omega), smul_zero,
            smul_zero]
          simp
      rw [Finset.sum_congr rfl hterm, ← Int.cast_sum, Finset.sum_comm]
      congr 1
      rw [if_pos (by simp only [List.length_cons]; push_cast; omega), Kg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a < i.length := mem_range.1 ha
      rw [← Finset.mul_sum, conv_Qm _ _ _ _ _ (by have h0 : (0 : ℤ) ≤ r.sum := Nat.cast_nonneg _; omega)]
      have hs := sum_eraseIdx_add i a ha'
      rw [show (i.eraseIdx a).sum + r.sum + r.length + i.getD a 0 + j₀ + 1 =
          i.sum + (j₀ :: r).sum + (j₀ :: r).length by simp only [List.sum_cons, List.length_cons]; omega,
        show B - (r.sum : ℤ) - (j₀ : ℤ) = B - ((j₀ :: r).sum : ℕ) by simp only [List.sum_cons]; push_cast; ring]
      ring
    · rw [if_neg (by simp only [List.length_cons]; push_cast; omega), Int.cast_zero]
      refine Finset.sum_eq_zero fun κ hκ => ?_
      have hκ' := mem_Ico.1 hκ
      rw [mul_smul_comm, Matrix.smul_apply]
      split_ifs with h0
      · have hc := Yg_scomm (R := R) i A κ hκ'.1 hκ'.2
        unfold scomm at hc
        rw [← mul_assoc, eq_add_of_sub_eq hc, add_mul, Matrix.add_apply, smul_mul_assoc, mul_assoc,
          Matrix.smul_apply, phi_mul_vac h0, smul_zero, add_zero, dYg, Finset.sum_mul, Matrix.sum_apply]
        rw [Finset.sum_eq_zero, smul_zero]
        intro a _
        rw [smul_mul_assoc, Matrix.smul_apply, ih _ _ _ (by omega), if_neg (by omega)]
        simp
      · rw [mul_smul_comm, Matrix.smul_apply, ← mul_assoc, mul_phi_vac (by omega), smul_zero,
          smul_zero]

/-! ## 一般の `m`：定数 `K(i, j)` と行列式、交差の作用素の真空成分（計画 §2.3 の (V2)） -/

/-- `|i| ≠ |j|` なら `K(i, j) = 0`。 -/
theorem Kg_length_ne : ∀ (j i : List ℕ), i.length ≠ j.length → Kg i j = 0
  | [], i, h => by
    rw [Kg, if_neg]
    rintro rfl; exact h rfl
  | j₀ :: r, i, h => by
    rw [Kg]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' : a < i.length := mem_range.1 ha
    rw [Kg_length_ne r (i.eraseIdx a) (by rw [List.length_eraseIdx_of_lt ha']; simp at h; omega),
      mul_zero]

theorem getD_eraseIdx : ∀ (l : List ℕ) (a b : ℕ),
    (l.eraseIdx a).getD b 0 = if b < a then l.getD b 0 else l.getD (b + 1) 0
  | [], a, b => by simp
  | x :: l, 0, b => by simp
  | x :: l, a + 1, 0 => by simp
  | x :: l, a + 1, b + 1 => by
    simp only [List.eraseIdx_cons_succ, List.getD_cons_succ, getD_eraseIdx l a b]
    split_ifs <;> first | rfl | omega

theorem val_succAbove' {n : ℕ} (a : Fin (n + 1)) (b : Fin n) :
    ((a.succAbove b : Fin (n + 1)) : ℕ) = if (b : ℕ) < (a : ℕ) then (b : ℕ) else (b : ℕ) + 1 := by
  by_cases h : b.castSucc < a
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h),
      if_neg (fun h' => h (by simpa [Fin.lt_def] using h'))]; rfl

/-- **`K` は符号つきの行列式**：`|i| = |j| = n` なら
`K(i, j) = (-1)^{C(n,2) + Σi} det [C(i_a + j_b, i_a)]_{a,b < n}`（原典 X 36–37 行の `C_{IJ}` の形）。 -/
theorem Kg_det : ∀ (n : ℕ) (j i : List ℕ), j.length = n → i.length = n →
    Kg i j = (-1) ^ (n.choose 2 + i.sum) *
      (Matrix.of fun a b : Fin n => ((i.getD a 0 + j.getD b 0).choose (i.getD a 0) : ℤ)).det
  | 0, j, i, hj, hi => by
    rw [List.length_eq_zero_iff] at hj hi
    subst hj hi
    simp [Kg]
  | n + 1, [], i, hj, _ => by simp at hj
  | n + 1, j₀ :: r, i, hj, hi => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hj
    rw [Matrix.det_succ_column_zero, Kg, hi]
    have hsub : ∀ a : Fin (n + 1),
        (Matrix.of fun a b : Fin (n + 1) => ((i.getD a 0 + (j₀ :: r).getD b 0).choose (i.getD a 0) : ℤ)).submatrix
          a.succAbove Fin.succ =
        Matrix.of fun b c : Fin n => (((i.eraseIdx a).getD b 0 + r.getD c 0).choose ((i.eraseIdx a).getD b 0) : ℤ) := by
      intro a
      ext b c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, List.getD_cons_succ,
        val_succAbove', getD_eraseIdx]
      split_ifs <;> rfl
    have hIH : ∀ a : Fin (n + 1),
        (Matrix.of fun b c : Fin n => (((i.eraseIdx a).getD b 0 + r.getD c 0).choose ((i.eraseIdx a).getD b 0) : ℤ)).det =
          (-1) ^ (n.choose 2 + (i.eraseIdx a).sum) * Kg (i.eraseIdx a) r := by
      intro a
      rw [Kg_det n r (i.eraseIdx a) hj (by rw [List.length_eraseIdx_of_lt (by omega)]; omega), ← mul_assoc,
        neg_one_sq', one_mul]
    simp only [hsub, hIH, Matrix.of_apply, Fin.val_zero, List.getD_cons_zero]
    rw [Fin.sum_univ_eq_sum_range (fun a => (-1 : ℤ) ^ a * ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) *
      ((-1) ^ (n.choose 2 + (i.eraseIdx a).sum) * Kg (i.eraseIdx a) r)) (n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < n + 1 := mem_range.1 ha
    have hs := sum_eraseIdx_add i a (by omega)
    have e : (n + 1).choose 2 + i.sum + (a + (n.choose 2 + (i.eraseIdx a).sum)) =
        (n + 1 - 1 - a + i.getD a 0) + 2 * (n.choose 2 + (i.eraseIdx a).sum + a) := by
      have hc : (n + 1).choose 2 = n + n.choose 2 := by
        have := Nat.choose_succ_succ n 1
        simpa using this
      omega
    calc (-1 : ℤ) ^ (n + 1 - 1 - a) * (-1) ^ i.getD a 0 * ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) *
          Kg (i.eraseIdx a) r
        = (-1) ^ ((n + 1 - 1 - a + i.getD a 0) + 2 * (n.choose 2 + (i.eraseIdx a).sum + a)) *
            ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) * Kg (i.eraseIdx a) r := by
          rw [pow_add, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1) ^ ((n + 1).choose 2 + i.sum + (a + (n.choose 2 + (i.eraseIdx a).sum))) *
            ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) * Kg (i.eraseIdx a) r := by rw [e]
      _ = _ := by rw [pow_add, pow_add]; ring

/-- `K` の転置：`|i| = |j|` なら `K(j, i) = (-1)^{Σi + Σj} K(i, j)`（行列式の転置不変性から）。 -/
theorem Kg_swap (i j : List ℕ) (h : i.length = j.length) :
    Kg j i = (-1) ^ (i.sum + j.sum) * Kg i j := by
  rw [Kg_det j.length i j (by rw [h]) rfl, Kg_det j.length j i rfl h]
  have ht : (Matrix.of fun a b : Fin j.length => ((j.getD a 0 + i.getD b 0).choose (j.getD a 0) : ℤ)) =
      (Matrix.of fun a b : Fin j.length => ((i.getD a 0 + j.getD b 0).choose (i.getD a 0) : ℤ)).transpose := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [add_comm (j.getD a 0), Nat.choose_symm_add]
  rw [ht, Matrix.det_transpose, ← mul_assoc, ← pow_add,
    show i.sum + j.sum + (j.length.choose 2 + i.sum) = (j.length.choose 2 + j.sum) + 2 * i.sum by ring,
    pow_add (-1 : ℤ) (j.length.choose 2 + j.sum) (2 * i.sum), pow_mul, neg_one_sq, one_pow, mul_one]

/-- `Q(0, y) = [y = 0]`。 -/
theorem Qm_zero_left (y : ℤ) : Qm 0 y = if y = 0 then 1 else 0 := by
  unfold Qm
  split_ifs with h1 h2 h2
  · subst h2; simp
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, y.toNat = d + 1 := ⟨y.toNat - 1, by omega⟩
    rw [hd, Nat.multichoose_zero_succ, Nat.cast_zero]
  · omega
  · rfl

/-- `Q(L+1, x) + (-1)^L Q(L+1, -x-L-1) = C(x+L, L)`（`x` の 3 つの範囲で確かめる）。 -/
theorem Qm_add_Qm (L : ℕ) (x : ℤ) :
    Qm (L + 1) x + (-1) ^ L * Qm (L + 1) (-x - L - 1) = Ring.choose (x + L) L := by
  unfold Qm
  by_cases h1 : 0 ≤ x
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n := ⟨x.toNat, by omega⟩
    rw [if_pos h1, if_neg (by omega), mul_zero, add_zero, Int.toNat_natCast, Nat.multichoose_eq,
      show L + 1 + n - 1 = n + L by omega, Nat.choose_symm_add, show (n : ℤ) + L = ((n + L : ℕ) : ℤ) by push_cast; ring,
      Ring.choose_natCast]
  · by_cases h2 : -(L : ℤ) ≤ x
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, x + L = n := ⟨(x + L).toNat, by omega⟩
      rw [if_neg h1, if_neg (by omega), mul_zero, add_zero, hn, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · obtain ⟨y, hy⟩ : ∃ y : ℕ, -x - L - 1 = y := ⟨(-x - L - 1).toNat, by omega⟩
      rw [if_neg h1, if_pos (by omega), zero_add, hy, Int.toNat_natCast, Nat.multichoose_eq,
        show x + L = -1 - (y : ℤ) by omega, choose_neg_one_sub, show L + 1 + y - 1 = y + L by omega,
        Nat.choose_symm_add]

/-- `L` 階の交代和：`L₀ ≤ L` なら `Σ_{t ≤ L} (-1)^t C(L,t) C(x - t + L₀, L₀) = [L = L₀]`。 -/
theorem alt_sum_choose (L L₀ : ℕ) (x : ℤ) (h : L₀ ≤ L) :
    ∑ t ∈ range (L + 1), (-1 : ℤ) ^ t * (L.choose t : ℤ) * Ring.choose (x - t + L₀) L₀ =
      if L = L₀ then 1 else 0 := by
  split_ifs with hL
  · subst hL
    have key := binom_key 0 L x
    simp only [zero_add, Ring.choose_zero_right, one_mul, pow_zero, Nat.choose_zero_right,
      Nat.cast_one] at key
    refine (Finset.sum_congr rfl fun t _ => ?_).trans key
    rw [show x - (t : ℤ) + L = x + L - t by ring]
  · have hp := PolyLe.choose (-1) (x + L₀) L₀ (fun t => x - t + L₀) (fun t => by ring)
    have hz := PolyLe.diff_zero (L := L) hp (lt_of_le_of_ne h (Ne.symm hL))
    have : ((∑ t ∈ range (L + 1), (-1 : ℤ) ^ t * (L.choose t : ℤ) * Ring.choose (x - t + L₀) L₀ : ℤ) : ℚ) = 0 := by
      push_cast; exact hz
    exact_mod_cast this

/-- **(V2) 交差の作用素の真空成分**（計画 §2.3、有限 `N` で誤差なし）：`B < N`、`A + L < N`、
`Λ = Σi + Σj + min(|i|,|j|) ≤ L + 1`、`L + 1 = Λ → |i| = |j|` なら
`⟨X(i, j; L; A, B)⟩ = [L + 1 = Λ ∧ A + B = -|i|] K(i, j)`。 -/
theorem Xg_vac (i j : List ℕ) (L : ℕ) (A B : ℤ) (hB : B < N) (hA : A + L < N)
    (hΛ : i.sum + j.sum + min i.length j.length ≤ L + 1)
    (hcrit : L + 1 = i.sum + j.sum + min i.length j.length → i.length = j.length) :
    (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ) then Kg i j else 0 : ℤ) : R) := by
  unfold Xg
  rw [Matrix.sum_apply]
  by_cases hlen : i.length = j.length
  · by_cases hAB : A + B = -(i.length : ℤ)
    · have hterm : ∀ t ∈ range (L + 1),
          (((((-1 : ℤ) ^ t * (L.choose t : ℤ) : ℤ) : R)) •
            (Yg i (A + t) * Yg j (B - t) - ((-1 : R) ^ (i.length * j.length)) • (Yg j (B - t) * Yg i (A + t))) :
            Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
          (((-1 : ℤ) ^ t * (L.choose t : ℤ) * (Kg i j * (Qm (i.sum + j.sum + j.length) (B - j.sum - t) -
            (-1) ^ (j.length + i.sum + j.sum) * Qm (i.sum + j.sum + j.length) (t - (B - j.sum) - (i.sum + j.sum + j.length)))) : ℤ) : R) := by
        intro t ht
        have ht' : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ht)
        rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Yg_mul_Yg_vac _ _ _ _ (by omega),
          Yg_mul_Yg_vac _ _ _ _ (by omega), if_pos (by rw [← hlen]; omega), if_pos (by rw [hlen] at hAB; omega),
          Kg_swap i j hlen, hlen, smul_eq_mul, smul_eq_mul]
        have e1 : (-1 : R) ^ (j.length * j.length) = (-1) ^ j.length := by
          rcases Nat.even_or_odd j.length with he | ho
          · rw [he.neg_one_pow, (he.mul_right _).neg_one_pow]
          · rw [ho.neg_one_pow, (ho.mul ho).neg_one_pow]
        rw [e1, show A + (t : ℤ) - (i.sum : ℕ) = t - (B - j.sum) - (i.sum + j.sum + j.length : ℕ) by
          push_cast; rw [hlen] at hAB; omega,
          show j.sum + i.sum + j.length = i.sum + j.sum + j.length by ring,
          show B - (t : ℤ) - (j.sum : ℕ) = B - j.sum - t by ring]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Int.cast_sum]
      congr 1
      rcases Nat.eq_zero_or_pos j.length with h0 | hpos
      · have hj : j = [] := List.length_eq_zero_iff.1 h0
        have hi : i = [] := List.length_eq_zero_iff.1 (hlen.trans h0)
        subst hj hi
        simp only [List.sum_nil, List.length_nil, add_zero, min_self, Nat.cast_zero, neg_zero]
        rw [if_neg (by omega)]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [Qm_zero_left, Qm_zero_left]
        split_ifs <;> first | omega | simp
      · obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, i.sum + j.sum + j.length = L₀ + 1 := ⟨i.sum + j.sum + j.length - 1, by omega⟩
        have hsum : ∀ t ∈ range (L + 1), (-1 : ℤ) ^ t * (L.choose t : ℤ) * (Kg i j *
            (Qm (i.sum + j.sum + j.length) (B - j.sum - t) - (-1) ^ (j.length + i.sum + j.sum) *
              Qm (i.sum + j.sum + j.length) (t - (B - j.sum) - (i.sum + j.sum + j.length)))) =
            Kg i j * ((-1 : ℤ) ^ t * (L.choose t : ℤ) * Ring.choose ((B - j.sum) - t + L₀) L₀) := by
          intro t _
          rw [show (t : ℤ) - (B - j.sum) - ((i.sum : ℤ) + j.sum + j.length) = -(B - j.sum - t) - L₀ - 1 by
            omega, hL₀, ← Qm_add_Qm L₀ (B - j.sum - t)]
          have e2 : -((-1 : ℤ) ^ (j.length + i.sum + j.sum)) = (-1) ^ L₀ := by
            rw [show j.length + i.sum + j.sum = L₀ + 1 by omega, pow_succ]; ring
          linear_combination (-1 : ℤ) ^ t * (L.choose t : ℤ) * Kg i j * Qm (L₀ + 1) (-(B - ↑j.sum - ↑t) - ↑L₀ - 1) * e2
        rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, alt_sum_choose L L₀ _ (by rw [hlen, min_self] at hΛ; omega)]
        rw [hlen, min_self]
        by_cases hc : L + 1 = i.sum + j.sum + j.length
        · rw [if_pos (by omega), if_pos ⟨hc, by rw [hlen] at hAB; exact hAB⟩, mul_one]
        · rw [if_neg (by omega), if_neg (fun h => hc h.1), mul_zero]
    · rw [if_neg (fun h => hAB h.2), Int.cast_zero]
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht' : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Yg_mul_Yg_vac _ _ _ _ (by omega),
        Yg_mul_Yg_vac _ _ _ _ (by omega), if_neg (by rw [← hlen]; omega), if_neg (by omega)]
      simp
  · rw [if_neg (fun h => hlen (hcrit h.1)), Int.cast_zero]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Yg_mul_Yg_vac _ _ _ _ (by omega),
      Yg_mul_Yg_vac _ _ _ _ (by omega), Kg_length_ne j i hlen, Kg_length_ne i j (Ne.symm hlen)]
    simp

/-! ## 一般の `m`：低いモードの状態の上での作用素の等式（計画 §2.4 の定理 T、段 A5） -/

/-- 消滅を左から掛けた成分：`(a_a Y)(T, S) = [a ∉ T] sgn(a, T ∪ {a}) Y(T ∪ {a}, S)`。 -/
theorem Dm_mul (a : Fin N) (Y : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (T S : Finset (Fin N)) :
    (Dm a * Y : Matrix _ _ R) T S = if a ∉ T then sgn a (insert a T) * Y (insert a T) S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : a ∈ T
  · rw [if_neg (not_not.2 h)]
    refine Finset.sum_eq_zero fun U _ => ?_
    unfold Dm
    rw [if_neg, zero_mul]
    rintro ⟨_, rfl⟩
    exact Finset.notMem_erase a U h
  · rw [if_pos h, Finset.sum_eq_single (insert a T)]
    · unfold Dm
      rw [if_pos ⟨Finset.mem_insert_self a T, (Finset.erase_insert h).symm⟩]
    · intro U _ hU
      unfold Dm
      rw [if_neg, zero_mul]
      rintro ⟨hU1, rfl⟩
      exact hU (Finset.insert_erase hU1).symm
    · simp

theorem phi_neg (a : Fin N) : (phi (-1 - ((a : ℕ) : ℤ)) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Dm a := by
  unfold phi
  rw [dif_neg (by omega), dif_pos ⟨by omega, by omega⟩]
  congr 1
  ext
  simp only
  omega

theorem phi_pos (b : Fin N) : (phi ((b : ℕ) : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Lm b := by
  unfold phi
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 1

/-- 定理 T の本体：`[X, φ_k}` の成分が（`k + 1 ≤ M` の範囲で、低いモードの列で）0 なら、
`X` は低いモードの列の上で `λ · Id`（真空の列は (V2)、それ以外は列の帰納法）。 -/
theorem Xg_low_core (i j : List ℕ) (L : ℕ) (A B : ℤ) (M : ℕ) (hB : B < N) (hA : A + L < N)
    (hΛ : i.sum + j.sum + min i.length j.length ≤ L + 1)
    (hcrit : L + 1 = i.sum + j.sum + min i.length j.length → i.length = j.length)
    (hsmall : ∀ k : ℤ, -(N : ℤ) ≤ k → k < N → k + 1 ≤ M → ∀ α β : Finset (Fin N),
      (∀ b ∈ β, (b : ℕ) < M) →
      (scomm (i.length + j.length) (Xg i j L A B) (phi k) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β = 0)
    (α β : Finset (Fin N)) (hβ : ∀ b ∈ β, (b : ℕ) < M) :
    (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      if α = β then ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ)
        then Kg i j else 0 : ℤ) : R) else 0 := by
  have hcol : ∀ α : Finset (Fin N), (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅ =
      if α = ∅ then ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ)
        then Kg i j else 0 : ℤ) : R) else 0 := by
    intro α
    by_cases hα : α = ∅
    · subst hα
      rw [if_pos rfl, Xg_vac _ _ _ _ _ hB hA hΛ hcrit]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hα
      rw [if_neg hα]
      have hs := hsmall (-1 - ((a : ℕ) : ℤ)) (by omega) (by omega) (by omega) (α.erase a) ∅ (by simp)
      unfold scomm at hs
      rw [Matrix.sub_apply, mul_phi_vac (by omega), zero_sub, neg_eq_zero, Matrix.smul_apply,
        smul_eq_mul, phi_neg, Dm_mul, if_pos (Finset.notMem_erase a α), Finset.insert_erase ha] at hs
      calc (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅
          = (((-1 : R) ^ (i.length + j.length) * (-1) ^ (i.length + j.length)) * (sgn a α * sgn a α)) *
              (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅ := by
            rw [neg_one_sq', sgn_mul_self, one_mul, one_mul]
        _ = ((-1 : R) ^ (i.length + j.length) * sgn a α) * ((-1 : R) ^ (i.length + j.length) *
              (sgn a α * (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅)) := by ring
        _ = 0 := by rw [hs, mul_zero]
  have hlam : ((-1 : R) ^ (i.length + j.length)) * ((if L + 1 = i.sum + j.sum + min i.length j.length ∧
      A + B = -(i.length : ℤ) then Kg i j else 0 : ℤ) : R) =
      ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ) then Kg i j else 0 : ℤ) : R) := by
    split_ifs with h
    · rw [← hcrit h.1, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [Int.cast_zero, mul_zero]
  induction β using Finset.induction_on generalizing α with
  | empty => exact hcol α
  | insert b β hb ih =>
    have hb' : (b : ℕ) < M := hβ b (mem_insert_self b β)
    have ih' : ∀ γ, (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) γ β =
        if γ = β then ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ)
          then Kg i j else 0 : ℤ) : R) else 0 :=
      fun γ => ih γ (fun x hx => hβ x (mem_insert_of_mem hx))
    have hs := hsmall ((b : ℕ) : ℤ) (by omega) (by omega) (by omega) α β
      (fun x hx => hβ x (mem_insert_of_mem hx))
    unfold scomm at hs
    rw [phi_pos, Matrix.sub_apply, mul_Lm, if_pos hb, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul] at hs
    simp only [ih', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
    calc (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α (insert b β)
        = (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α (insert b β) *
            sgn b β * sgn b β := by rw [mul_assoc, sgn_mul_self, mul_one]
      _ = (-1 : R) ^ (i.length + j.length) * (Lm b α β * ((if L + 1 = i.sum + j.sum + min i.length j.length ∧
            A + B = -(i.length : ℤ) then Kg i j else 0 : ℤ) : R)) * sgn b β := by rw [sub_eq_zero.1 hs]
      _ = _ := by
        rw [mul_left_comm, hlam]
        unfold Lm
        by_cases hα : α = insert b β
        · rw [if_pos ⟨hb, hα⟩, if_pos hα, mul_comm (sgn b β), mul_assoc, sgn_mul_self, mul_one]
        · rw [if_neg (fun h => hα h.2), if_neg hα, zero_mul, zero_mul]

/-- **定理 T（一般の `m`、有限 `N`）**：`n = |i| + |j|`、`Λ = Σi + Σj + min(|i|, |j|) ≤ L + 1`、
`L + 1 = Λ → |i| = |j|`、`B + n(M+1) < N`、`A + L + n(M+1) < N` なら、入力 `β` のモードが
すべて `M` 未満のとき `X(i, j; L; A, B) e_β = λ e_β`、`λ = [L + 1 = Λ ∧ A + B = -|i|] K(i, j)`
（出力 `α` には制限なし）。`m + m'` の帰納法：`[X, φ_k}` は小さい対の `X` の和（`Xg_scomm`）で、
小さい対はいつも `L + 1 > Λ'`（`λ' = 0`）。原典にない限定：有限 `N`、入力のモードの上界 `M`、
打ち切りの十分条件 `n(M+1)`（最良とは限らない）。 -/
theorem Xg_low (n : ℕ) : ∀ (i j : List ℕ) (L : ℕ) (A B : ℤ) (M : ℕ), i.length + j.length = n →
    B + ((n * (M + 1) : ℕ) : ℤ) < N → A + L + ((n * (M + 1) : ℕ) : ℤ) < N →
    i.sum + j.sum + min i.length j.length ≤ L + 1 →
    (L + 1 = i.sum + j.sum + min i.length j.length → i.length = j.length) →
    ∀ α β : Finset (Fin N), (∀ b ∈ β, (b : ℕ) < M) →
    (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      if α = β then ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ)
        then Kg i j else 0 : ℤ) : R) else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i j L A B M hn hB hA hΛ hcrit α β hβ
  have hD : (0 : ℤ) ≤ ((n * (M + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
  refine Xg_low_core i j L A B M (by linarith) (by linarith) hΛ hcrit ?_ α β hβ
  intro k hk1 hk2 hkM α' β' hβ'
  rw [Xg_scomm _ _ _ _ _ _ hk1 hk2, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
    Finset.sum_eq_zero, Finset.sum_eq_zero, smul_zero, add_zero]
  · intro a ha
    have ha' : a < i.length := mem_range.1 ha
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmul : (((n' + 1) * (M + 1) : ℕ) : ℤ) = ((n' * (M + 1) : ℕ) : ℤ) + M + 1 := by push_cast; ring
    have hs := sum_eraseIdx_add i a ha'
    have hlen := List.length_eraseIdx_of_lt ha'
    have hstrict : (i.eraseIdx a).sum + j.sum + min (i.eraseIdx a).length j.length < L + 1 := by
      by_cases hl : i.length = j.length
      · rw [hlen]; omega
      · have : L + 1 ≠ i.sum + j.sum + min i.length j.length := fun h => hl (hcrit h)
        rw [hlen]; omega
    rw [Matrix.smul_apply, ih n' (by omega) (i.eraseIdx a) j L (A + 1 + k) B M (by omega)
      (by push_cast at hB hA ⊢; linarith) (by push_cast at hB hA ⊢; linarith) hstrict.le (fun h => absurd h.symm hstrict.ne) α' β' hβ']
    simp [hstrict.ne']
  · intro b hb
    have hb' : b < j.length := mem_range.1 hb
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmul : (((n' + 1) * (M + 1) : ℕ) : ℤ) = ((n' * (M + 1) : ℕ) : ℤ) + M + 1 := by push_cast; ring
    have hs := sum_eraseIdx_add j b hb'
    have hlen := List.length_eraseIdx_of_lt hb'
    have hstrict : i.sum + (j.eraseIdx b).sum + min i.length (j.eraseIdx b).length < L + 1 := by
      by_cases hl : i.length = j.length
      · rw [hlen]; omega
      · have : L + 1 ≠ i.sum + j.sum + min i.length j.length := fun h => hl (hcrit h)
        rw [hlen]; omega
    rw [Matrix.smul_apply, ih n' (by omega) i (j.eraseIdx b) L A (B + 1 + k) M (by omega)
      (by push_cast at hB hA ⊢; linarith) (by push_cast at hB hA ⊢; linarith) hstrict.le (fun h => absurd h.symm hstrict.ne) α' β' hβ']
    simp [hstrict.ne']

/-- `m` 元部分集合 `I`（モード `< M`）のモードを増加順に並べた列。 -/
def modeList {m M : ℕ} (I : {K : Finset (Fin M) // K.card = m}) : List ℕ :=
  List.ofFn fun a : Fin m => ((I.1.orderEmbOfFin I.2 a : Fin M) : ℕ)

theorem modeList_length {m M : ℕ} (I : {K : Finset (Fin M) // K.card = m}) : (modeList I).length = m := by
  simp [modeList]

theorem modeList_getD {m M : ℕ} (I : {K : Finset (Fin M) // K.card = m}) (a : Fin m) :
    (modeList I).getD a 0 = ((I.1.orderEmbOfFin I.2 a : Fin M) : ℕ) := by
  simp [modeList, List.getD_eq_getElem?_getD]

theorem modeList_sum {m M : ℕ} (I : {K : Finset (Fin M) // K.card = m}) :
    (modeList I).sum = ∑ x ∈ I.1, (x : ℕ) := by
  rw [modeList, List.sum_ofFn]
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ I.1 I.2]
  rw [Finset.sum_image (fun a _ b _ hab => (I.1.orderEmbOfFin I.2).injective hab)]

/-- `K(i_I, j_J) = C_{IJ}`（`crossC`、原典 X 36–37 行の定数）。 -/
theorem Kg_modeList {m M : ℕ} (I J : {K : Finset (Fin M) // K.card = m}) :
    Kg (modeList I) (modeList J) = crossC m M I J := by
  rw [Kg_det m _ _ (modeList_length J) (modeList_length I), crossC, modeList_sum]
  simp only [modeList_getD]

/-- **一般の `m` の交差の恒等式（低いモードの状態の上、有限 `N` で誤差なし）**：
`I, J` をモード `< M` の `m` 元部分集合、`i, j` をその増加列、`L + 1 = Σi + Σj + m`、`A + B = -m`、
`B + 2m(M+1) < N`、`A + L + 2m(M+1) < N` とすると、入力 `β` のモードがすべて `M` 未満なら
`X(i, j; L; A, B) e_β = C_{IJ} e_β`（`crossing_two_low` の一般化、定数は `crossC`）。
原典にない限定：有限 `N`、入力のモードの上界 `M`、打ち切りの十分条件 `2m(M+1)`（最良とは限らない）。
`m = 0` では `L + 1 = 0` となり仮定が満たされない（空の主張）。 -/
theorem crossing_low_gen (m M : ℕ) (I J : {K : Finset (Fin M) // K.card = m}) (L : ℕ) (A B : ℤ)
    (hL : L + 1 = ∑ x ∈ I.1, (x : ℕ) + ∑ x ∈ J.1, (x : ℕ) + m) (hAB : A + B = -(m : ℤ))
    (hB : B + ((2 * m * (M + 1) : ℕ) : ℤ) < N) (hA : A + L + ((2 * m * (M + 1) : ℕ) : ℤ) < N)
    (α β : Finset (Fin N)) (hβ : ∀ b ∈ β, (b : ℕ) < M) :
    (Xg (modeList I) (modeList J) L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      if α = β then ((crossC m M I J : ℤ) : R) else 0 := by
  have hΛ : (modeList I).sum + (modeList J).sum + min (modeList I).length (modeList J).length = L + 1 := by
    rw [modeList_sum, modeList_sum, modeList_length, modeList_length, min_self, hL]
  rw [Xg_low (2 * m) _ _ L A B M (by rw [modeList_length, modeList_length]; ring) hB hA hΛ.le
    (fun _ => by rw [modeList_length, modeList_length]) α β hβ,
    if_pos (show L + 1 = (modeList I).sum + (modeList J).sum + min (modeList I).length (modeList J).length ∧
      A + B = -((modeList I).length : ℤ) from ⟨hΛ.symm, by rw [modeList_length]; exact hAB⟩), Kg_modeList]

/-! ## 一般の `m`：1 つの塊の分解と状態数の不等式（段 B2、`crossing_two_count` の一般化） -/

/-- `[w^T] Y_i` は 2 倍のエネルギーを `2T + |i|` だけずらす（X 24–26 行）。 -/
theorem Shifts_Yg : ∀ (i : List ℕ) (T : ℤ),
    Shifts (Yg i T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (2 * T + i.length)
  | [], T => by
    rw [Yg]
    split_ifs with h
    · subst h
      intro A B hAB
      rw [Matrix.one_apply] at hAB
      split_ifs at hAB with h'
      · subst h'; simp
      · exact absurd rfl hAB
    · exact Shifts.zero _
  | i₀ :: r, T => by
    rw [Yg_cons]
    refine Shifts.sum _ _ fun κ _ => Shifts.smul _ ?_
    split_ifs
    · exact ((Shifts_phi κ).mul (Shifts_Yg r (T - κ))).of_eq (by simp only [List.length_cons]; push_cast; ring)
    · exact (((Shifts_Yg r (T - κ)).mul (Shifts_phi κ)).smul _).of_eq
        (by simp only [List.length_cons]; push_cast; ring)

/-- `T_+`（一般の `m`）：`Y_i Y_j` の部分。 -/
noncomputable def TplusG (i j : List ℕ) (L : ℕ) (A B : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (L + 1), ((((-1 : ℤ) ^ t * (L.choose t : ℤ) : ℤ) : R) • Yg (R := R) (N := N) i (A + t)) *
    Yg (R := R) (N := N) j (B - t)

/-- `T_-`（一般の `m`）：逆順の積 `Y_j Y_i` の部分（符号 `-(-1)^{|i||j|}` つき）。 -/
noncomputable def TminusG (i j : List ℕ) (L : ℕ) (A B : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (L + 1), (-((((-1 : ℤ) ^ t * (L.choose t : ℤ) : ℤ) : R) * (-1 : R) ^ (i.length * j.length)) •
    Yg (R := R) (N := N) j (B - t)) * Yg (R := R) (N := N) i (A + t)

/-- `T_+ + T_- = X`（仮定なし）。 -/
theorem TplusG_add_TminusG (i j : List ℕ) (L : ℕ) (A B : ℤ) :
    (TplusG i j L A B + TminusG i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Xg i j L A B := by
  rw [TplusG, TminusG, Xg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]

/-- 入力を `e2 ≤ 2E` に制限した `T_+` の階数は `(L+1) · D(2E + 2B + |j|)` 以下。 -/
theorem TplusG_rank_le {K : Type*} [Field K] (i j : List ℕ) (L : ℕ) (A B E : ℤ) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (TplusG i j L A B : Matrix _ _ K) α β.1).rank ≤
      (L + 1) * stateCount (N := N) (2 * E + 2 * B + j.length) := by
  refine rank_sum_mul_le _ _ (fun t => Yg j (B - t)) _ _ fun t _ γ β hβ hne => ?_
  have := Shifts_Yg (R := K) (N := N) j (B - t) γ β hne
  have ht : (0 : ℤ) ≤ t := by positivity
  omega

/-- 入力を `e2 ≤ 2E` に制限した `T_-` の階数は `(L+1) · D(2E + 2(A+L) + |i|)` 以下。 -/
theorem TminusG_rank_le {K : Type*} [Field K] (i j : List ℕ) (L : ℕ) (A B E : ℤ) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (TminusG i j L A B : Matrix _ _ K) α β.1).rank ≤
      (L + 1) * stateCount (N := N) (2 * E + 2 * (A + L) + i.length) := by
  refine rank_sum_mul_le _ _ (fun t => Yg i (A + t)) _ _ fun t ht γ β hβ hne => ?_
  have := Shifts_Yg (R := K) (N := N) i (A + t) γ β hne
  have ht' : t ≤ L := Nat.lt_succ_iff.mp ht
  omega

/-- **状態数の不等式（一般の `m`、1 つの塊）**：体 `K` で `C_{IJ} ≠ 0`（`crossC`）、
`crossing_low_gen` の仮定（`M = E`）のもとで
`D(2E) ≤ (L+1) (D(2E + 2B + m) + D(2E + 2(A+L) + m))`（`D = stateCount`、`L + 1 = Σi + Σj + m`）。
原典にない限定：有限 `N`、塊は 1 つ（原典は全塊の和を `C ⊗ Id` として使う）、打ち切りの十分条件 `2m(E+1)`。 -/
theorem crossing_count_gen {K : Type*} [Field K] (m : ℕ) (E : ℕ)
    (I J : {S : Finset (Fin E) // S.card = m}) (L : ℕ) (A B : ℤ)
    (hC : ((crossC m E I J : ℤ) : K) ≠ 0)
    (hL : L + 1 = ∑ x ∈ I.1, (x : ℕ) + ∑ x ∈ J.1, (x : ℕ) + m) (hAB : A + B = -(m : ℤ))
    (hB : B + ((2 * m * (E + 1) : ℕ) : ℤ) < N) (hA : A + L + ((2 * m * (E + 1) : ℕ) : ℤ) < N) :
    stateCount (N := N) (2 * E) ≤ (L + 1) *
      (stateCount (N := N) (2 * E + 2 * B + m) + stateCount (N := N) (2 * E + 2 * (A + L) + m)) := by
  set c : K := ((crossC m E I J : ℤ) : K)
  let X : Matrix (Finset (Fin N)) {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)} K :=
    Matrix.of fun α β => (Xg (modeList I) (modeList J) L A B : Matrix _ _ K) α β.1
  have hX : ∀ α β, X α β = if α = β.1 then c else 0 := fun α β =>
    crossing_low_gen m E I J L A B hL hAB hB hA α β.1 (mode_lt_of_e2 β.2)
  let Q : Matrix {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)} (Finset (Fin N)) K :=
    fun β α => if β.1 = α then c⁻¹ else 0
  have hQX : Q * X = 1 := by
    ext β β'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Q, hX, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : β = β'
    · subst h; rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ hC]
    · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h, mul_zero]
  have hcard : stateCount (N := N) (2 * E) ≤ X.rank := by
    have := Matrix.rank_mul_le_right Q X
    rw [hQX, Matrix.rank_one, Fintype.card_subtype] at this
    exact this
  have hsum : X = (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)}) =>
      (TplusG (modeList I) (modeList J) L A B : Matrix _ _ K) α β.1) +
      (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)}) =>
      (TminusG (modeList I) (modeList J) L A B : Matrix _ _ K) α β.1) := by
    ext α β
    simp only [X, Matrix.of_apply, Matrix.add_apply, ← TplusG_add_TminusG (R := K)]
  have hp := TplusG_rank_le (K := K) (N := N) (modeList I) (modeList J) L A B E
  have hm := TminusG_rank_le (K := K) (N := N) (modeList I) (modeList J) L A B E
  rw [modeList_length] at hp hm
  rw [Nat.mul_add]
  exact hcard.trans ((hsum ▸ rank_add_le' _ _).trans (Nat.add_le_add hp hm))
end CopyCrossingIdentity

/-! ## 写し（元：StateCountLimit.lean、L3–L18 の冒頭の説明と L22–L650 の本体を一字も変えずに写す。
`e2`・`stateCount` の写しが上と重なるので、名前空間 `SCL` に入れる） -/

namespace SCL
/-!
# 状態数の漸近：`log D(K) / √K` の極限の存在

出典：`crossing-appendix.tex` 143–174 行（状態数の数え上げと、最後のパラメータ選び）。
証明の道：`PLAN_CROSSING.md` §4.2（母関数の評価 (Z1) を 3 つの `λ` で使う。原典の平均・分散・
Chebyshev の不等式は使わない）。

## 記号の対応と、原典に無い限定
* エネルギーは 2 倍して整数にする：`K = 2H`。原典の `h(I) = Σ (i+1/2)` に対し `2 h(I) = Σ (2i+1)`。
  原典の `D(H)` そのもの（`H` は実数）は `srcD H`。`D K` は相異なる正の奇数の有限集合で和が `K` 以下の
  ものの個数で、`srcD H = D ⌊2H⌋₊`（`srcD_eq`、`H ≥ 0`）。
* 母関数の変数も 2 倍の目盛り：ここの `Z l` は原典の `𝒵(2l)`。`A = ½ ∫₀^∞ ln(1+e^{-x}) dx` は原典の
  `A` の半分（置換すれば `∫₀^∞ ln(1+e^{-2x}) dx`）。`A` の値（原典の側で `π²/12`）は求めていない。
* 下界は原典（Chebyshev）と別の証明。
* 2^{o(n)} の因子（原典の `poly(H+1)`）はここでは扱わない。
-/
open Finset Filter Topology MeasureTheory

variable {N : ℕ}

/-! ## 写し（元：CrossingIdentity.lean） -/

/-- 写し（元：CrossingIdentity.lean）。状態 `S` のエネルギーの 2 倍 `Σ_{i∈S} (2i+1)`。 -/
def e2 (S : Finset (Fin N)) : ℤ := ∑ i ∈ S, (2 * (i : ℤ) + 1)

/-- 写し（元：CrossingIdentity.lean）。状態数：2 倍したエネルギー `e2` が `K` 以下の状態
（`Fin N` の部分集合）の個数。 -/
def stateCount (K : ℤ) : ℕ := (univ.filter (fun S : Finset (Fin N) => e2 S ≤ K)).card

/-! ## `N` に依らない状態数 -/

/-- 相異なる正の奇数の有限集合で、和が `K` 以下のものの個数。 -/
noncomputable def D (K : ℕ) : ℕ :=
  {T : Finset ℕ | (∀ t ∈ T, Odd t) ∧ ∑ t ∈ T, t ≤ K}.ncard

/-- 原典の `D(H)`（98 行）：エネルギー `h(I) = Σ_{i∈I} (i+1/2)` が `H` 以下の状態
（`ℕ` の有限部分集合）の個数。`H < 0` では 0。 -/
noncomputable def srcD (H : ℝ) : ℕ :=
  {I : Finset ℕ | ∑ i ∈ I, ((i : ℝ) + 1 / 2) ≤ H}.ncard

/-- モード `i` を奇数 `2i+1` へ送る埋め込み。 -/
def oddEmb : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun a b h => by simpa using h⟩

/-- `D K` はモードの有限集合で数えても同じ。 -/
theorem D_eq_modes (K : ℕ) : D K = {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K}.ncard := by
  have h : {T : Finset ℕ | (∀ t ∈ T, Odd t) ∧ ∑ t ∈ T, t ≤ K} =
      (fun I : Finset ℕ => I.map oddEmb) '' {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K} := by
    ext T
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hodd, hsum⟩
      have hT : (T.image (fun t => t / 2)).map oddEmb = T := by
        ext t
        simp only [Finset.mem_map, mem_image, oddEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          have := hodd s hs
          rwa [Nat.two_mul_div_two_add_one_of_odd this]
        · intro ht
          exact ⟨_, ⟨t, ht, rfl⟩, Nat.two_mul_div_two_add_one_of_odd (hodd t ht)⟩
      refine ⟨_, ?_, hT⟩
      calc _ = ∑ t ∈ (T.image (fun t => t / 2)).map oddEmb, t := by rw [sum_map]; rfl
        _ ≤ K := by rw [hT]; exact hsum
    · rintro ⟨I, hI, rfl⟩
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 ht
        exact ⟨i, rfl⟩
      · rw [sum_map]; exact hI
  rw [D, h, Set.ncard_image_of_injective _ (Finset.map_injective oddEmb)]

/-- `K ≤ 2N` なら打ち切りは効かない：`D K = stateCount K`（`Fin N` で数えたもの）。 -/
theorem D_eq_stateCount (K : ℕ) (hN : K ≤ 2 * N) : D K = stateCount (N := N) K := by
  have h : {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K} =
      (fun S : Finset (Fin N) => S.map Fin.valEmbedding) ''
        ((univ.filter (fun S : Finset (Fin N) => e2 S ≤ K) : Finset (Finset (Fin N))) :
          Set (Finset (Fin N))) := by
    have key : ∀ S : Finset (Fin N),
        e2 S = ((∑ i ∈ S.map Fin.valEmbedding, (2 * i + 1) : ℕ) : ℤ) := by
      intro S; rw [sum_map]; simp [e2]
    ext I
    simp only [Set.mem_setOf_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · intro hI
      have hlt : ∀ i ∈ I, i < N := fun i hi => by
        have : 2 * i + 1 ≤ ∑ i ∈ I, (2 * i + 1) := single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hi
        omega
      have hS : (univ.filter (fun i : Fin N => (i : ℕ) ∈ I)).map Fin.valEmbedding = I := by
        ext i
        simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
        exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi => ⟨⟨i, hlt i hi⟩, hi, rfl⟩⟩
      refine ⟨_, ?_, hS⟩
      rw [key, hS]; exact_mod_cast hI
    · rintro ⟨S, hS, rfl⟩
      rw [key] at hS; exact_mod_cast hS
  rw [D_eq_modes, h, Set.ncard_image_of_injective _ (Finset.map_injective _), Set.ncard_coe_finset]
  rfl

/-- 原典の `D(H)` と `D` の関係（`H ≥ 0`）。 -/
theorem srcD_eq {H : ℝ} (hH : 0 ≤ H) : srcD H = D ⌊2 * H⌋₊ := by
  rw [D_eq_modes, srcD]
  congr 1
  ext I
  simp only [Set.mem_setOf_eq]
  rw [Nat.le_floor_iff (by positivity)]
  have : ((∑ i ∈ I, (2 * i + 1) : ℕ) : ℝ) = 2 * ∑ i ∈ I, ((i : ℝ) + 1 / 2) := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  constructor <;> intro h <;> linarith

theorem one_le_D (K : ℕ) : 1 ≤ D K := by
  rw [D_eq_stateCount (N := K) K (by omega), stateCount, Nat.one_le_iff_ne_zero, Ne, card_eq_zero,
    ← Ne, ← nonempty_iff_ne_empty]
  exact ⟨∅, by simp [e2]⟩

/-! ## 母関数の評価 (Z1) -/

/-- `g(x) = ln(1 + e^{-x})`。 -/
noncomputable def g (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

theorem g_pos (x : ℝ) : 0 < g x := Real.log_pos (by linarith [Real.exp_pos (-x)])

theorem g_antitone : Antitone g := fun x y h => by
  unfold g
  apply Real.log_le_log (by positivity)
  gcongr

theorem g_continuous : Continuous g := by
  unfold g
  exact Continuous.log (by fun_prop) fun x => by positivity

theorem g_le_exp (x : ℝ) : g x ≤ Real.exp (-x) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  unfold g; linarith

theorem g_le_log_two {x : ℝ} (hx : 0 ≤ x) : g x ≤ Real.log 2 := by
  have h := g_antitone hx
  have h0 : g 0 = Real.log 2 := by simp [g]; norm_num
  rwa [h0] at h

theorem g_integrableOn : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_neg_Ioi 0)
    g_continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (g_pos x).le]
  exact g_le_exp x

/-- `A = ½ ∫₀^∞ ln(1+e^{-x}) dx`（原典の `A` の半分。値は求めない）。 -/
noncomputable def A : ℝ := (∫ x in Set.Ioi (0 : ℝ), g x) / 2

theorem A_pos : 0 < A := by
  have : 0 < ∫ x in Set.Ioi (0 : ℝ), g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (g_pos x).le) g_integrableOn]
    have : Function.support g = Set.univ := by
      ext x; simp [(g_pos x).ne']
    rw [this, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  unfold A; linarith

/-- モード `< n` の母関数の対数 `Σ_{i<n} ln(1 + e^{-l(2i+1)})`。 -/
noncomputable def zeta (n : ℕ) (l : ℝ) : ℝ := ∑ i ∈ range n, g (l * (2 * (i : ℝ) + 1))

theorem shifted_antitone {l : ℝ} (hl : 0 < l) : Antitone fun t : ℝ => g (l * (2 * t + 1)) :=
  fun a b h => g_antitone (by gcongr)

theorem shifted_integral {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∫ t in (0 : ℝ)..0 + n, g (l * (2 * t + 1)) =
      (2 * l)⁻¹ * ∫ x in l..2 * l * n + l, g x := by
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := (n : ℝ)) g
    (show (2 * l) ≠ 0 by positivity) l
  rw [mul_zero, zero_add, smul_eq_mul] at h
  rw [← h, zero_add]
  congr 1
  ext t
  congr 1
  ring

/-- (Z1) の上側。打ち切り `n` に依らない。 -/
theorem zeta_le (n : ℕ) {l : ℝ} (hl : 0 < l) : zeta n l ≤ A / l + Real.log 2 := by
  have h1 : zeta n l ≤ zeta (n + 1) l := by
    unfold zeta; rw [sum_range_succ]; linarith [g_pos (l * (2 * (n : ℝ) + 1))]
  have h2 : zeta (n + 1) l ≤ (∫ t in (0 : ℝ)..0 + n, g (l * (2 * t + 1))) + Real.log 2 := by
    unfold zeta
    rw [sum_range_succ']
    have := ((shifted_antitone hl).antitoneOn (Set.Icc (0 : ℝ) (0 + n))).sum_le_integral
    simp only [zero_add] at this
    have h0 : g (l * (2 * ((0 : ℕ) : ℝ) + 1)) ≤ Real.log 2 := g_le_log_two (by positivity)
    simp only [zero_add]
    linarith
  have h3 : ∫ x in l..2 * l * n + l, g x ≤ ∫ x in Set.Ioi (0 : ℝ), g x := by
    rw [intervalIntegral.integral_of_le (by nlinarith [mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) n)])]
    exact setIntegral_mono_set g_integrableOn (ae_of_all _ fun x => (g_pos x).le)
      (Filter.Eventually.of_forall fun x hx => lt_trans hl hx.1)
  rw [shifted_integral hl] at h2
  have h4 : (2 * l)⁻¹ * ∫ x in l..2 * l * n + l, g x ≤ A / l := by
    calc _ ≤ (2 * l)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x := by gcongr
      _ = A / l := by unfold A; field_simp
  linarith

/-- 有限の打ち切りでの (Z1) の下側（積分の区間つき）。 -/
theorem le_zeta (n : ℕ) {l : ℝ} (hl : 0 < l) :
    (2 * l)⁻¹ * (∫ x in (0 : ℝ)..2 * l * n + l, g x) - Real.log 2 / 2 ≤ zeta n l := by
  have h1 := ((shifted_antitone hl).antitoneOn (Set.Icc (0 : ℝ) (0 + n))).integral_le_sum
  rw [shifted_integral hl] at h1
  simp only [zero_add] at h1
  have h2 : ∫ x in (0 : ℝ)..l, g x ≤ l * Real.log 2 := by
    have := intervalIntegral.integral_mono_on hl.le (g_continuous.intervalIntegrable 0 l)
      (intervalIntegrable_const (μ := volume) (c := Real.log 2)) (fun x hx => g_le_log_two hx.1)
    simpa using this
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (g_continuous.intervalIntegrable (μ := volume) 0 l)
    (g_continuous.intervalIntegrable (μ := volume) l (2 * l * n + l))
  rw [← h3, mul_add]
  have h4 : (2 * l)⁻¹ * ∫ x in (0 : ℝ)..l, g x ≤ Real.log 2 / 2 := by
    calc _ ≤ (2 * l)⁻¹ * (l * Real.log 2) := by gcongr
      _ = Real.log 2 / 2 := by field_simp
  unfold zeta
  linarith

theorem tendsto_lower {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => (2 * l)⁻¹ * (∫ x in (0 : ℝ)..2 * l * n + l, g x) - Real.log 2 / 2) atTop
      (𝓝 (A / l - Real.log 2 / 2)) := by
  have hb : Tendsto (fun n : ℕ => 2 * l * (n : ℝ) + l) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have h := ((intervalIntegral_tendsto_integral_Ioi 0 g_integrableOn hb).const_mul
    (2 * l)⁻¹).sub_const (Real.log 2 / 2)
  have e : (2 * l)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x = A / l := by unfold A; field_simp
  rwa [e] at h

/-- 打ち切り `n` が大きければ (Z1) の下側が成り立つ。 -/
theorem eventually_le_zeta {l : ℝ} (hl : 0 < l) :
    ∀ᶠ n in atTop, A / l - Real.log 2 ≤ zeta n l := by
  have hlog := Real.log_pos (one_lt_two (α := ℝ))
  filter_upwards [(tendsto_lower hl).eventually (lt_mem_nhds
    (show A / l - Real.log 2 < A / l - Real.log 2 / 2 by linarith))] with n hn
  exact hn.le.trans (le_zeta n hl)

theorem summable_g {l : ℝ} (hl : 0 < l) : Summable fun i : ℕ => g (l * (2 * (i : ℝ) + 1)) :=
  summable_of_sum_range_le (fun _ => (g_pos _).le) (fun n => zeta_le n hl)

/-- 母関数 `𝒵(l) = ∏_{i≥0} (1 + e^{-l(2i+1)})`（原典 147 行の `𝒵(2l)`）。 -/
noncomputable def Z (l : ℝ) : ℝ := ∏' i : ℕ, (1 + Real.exp (-(l * (2 * (i : ℝ) + 1))))

theorem log_Z {l : ℝ} (hl : 0 < l) :
    Real.log (Z l) = ∑' i : ℕ, g (l * (2 * (i : ℝ) + 1)) := by
  rw [Z, ← Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl), Real.log_exp]
  rfl

/-- 母関数は状態の和：`𝒵(l) = Σ_I e^{-l Σ_{i∈I}(2i+1)}`（`I` は `ℕ` の有限部分集合の全体）。 -/
theorem Z_eq_tsum {l : ℝ} (hl : 0 < l) :
    Z l = ∑' I : Finset ℕ, Real.exp (-(l * ∑ i ∈ I, (2 * (i : ℝ) + 1))) := by
  have hs : Summable fun i : ℕ => Real.exp (-(l * (2 * (i : ℝ) + 1))) := by
    have h := (Real.summable_exp_nat_mul_iff (a := -(2 * l))).2 (by linarith)
    refine (h.mul_left (Real.exp (-l))).congr fun i => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hp := summable_finsetProd_of_summable_nonneg (fun i => (Real.exp_pos _).le) hs
  rw [Z, tprod_one_add hp]
  refine tsum_congr fun I => ?_
  rw [← Real.exp_sum, sum_neg_distrib, mul_sum]

/-- **(Z1)** `|ln 𝒵(l) − A/l| ≤ ln 2`（すべての `l > 0`）。 -/
theorem abs_log_Z_sub_le {l : ℝ} (hl : 0 < l) : |Real.log (Z l) - A / l| ≤ Real.log 2 := by
  have hlog := Real.log_pos (one_lt_two (α := ℝ))
  have ht : Tendsto (fun n => zeta n l) atTop (𝓝 (Real.log (Z l))) := by
    rw [log_Z hl]; exact (summable_g hl).hasSum.tendsto_sum_nat
  have h1 := le_of_tendsto' ht fun n => zeta_le n hl
  have h2 := ge_of_tendsto ht (eventually_le_zeta hl)
  rw [abs_le]; constructor <;> linarith

/-! ## 有限の打ち切りでの状態の和 -/

/-- `Σ_{S ⊆ Fin N} e^{-l e2(S)} = e^{zeta N l}`。 -/
theorem sum_states (l : ℝ) :
    ∑ S : Finset (Fin N), Real.exp (-(l * (e2 S : ℝ))) = Real.exp (zeta N l) := by
  have hcast : ∀ S : Finset (Fin N), ((e2 S : ℤ) : ℝ) = ∑ i ∈ S, (2 * ((i : ℕ) : ℝ) + 1) := by
    intro S; simp [e2]
  have h : Real.exp (zeta N l) = ∏ i : Fin N, (1 + Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1)))) := by
    rw [zeta, Real.exp_sum,
      ← Fin.prod_univ_eq_prod_range (fun i => Real.exp (g (l * (2 * (i : ℝ) + 1)))) N]
    exact prod_congr rfl fun i _ => by rw [g, Real.exp_log (by positivity)]
  rw [h, Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hcast, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- `D(K) ≤ e^{lK} 𝒵(l)`（原典 159 行の形そのまま）。 -/
theorem D_le_exp_mul_Z (K : ℕ) {l : ℝ} (hl : 0 < l) : (D K : ℝ) ≤ Real.exp (l * K) * Z l := by
  have hZ : Real.exp (∑' i : ℕ, g (l * (2 * (i : ℝ) + 1))) = Z l :=
    Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl)
  rw [← hZ, ← Real.exp_add]
  rw [D_eq_stateCount (N := K) K (by omega)]
  calc (stateCount (N := K) K : ℝ)
      = ∑ S ∈ univ.filter (fun S : Finset (Fin K) => e2 S ≤ K), (1 : ℝ) := by simp [stateCount]
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin K) => e2 S ≤ K),
          Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS' : (e2 S : ℝ) ≤ K := by exact_mod_cast (mem_filter.1 hS).2
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    _ ≤ ∑ S : Finset (Fin K), Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => by positivity
    _ = Real.exp (l * K + zeta K l) := by rw [← mul_sum, sum_states, Real.exp_add]
    _ ≤ _ := by
        gcongr
        exact (summable_g hl).sum_le_tsum _ fun i _ => (g_pos _).le

/-- (Z2)：`D(K) ≤ e^{lK + A/l + ln 2}`。 -/
theorem D_le_exp (K : ℕ) {l : ℝ} (hl : 0 < l) :
    (D K : ℝ) ≤ Real.exp (l * K + (A / l + Real.log 2)) := by
  have hZ : 0 < Z l := by
    rw [Z, ← Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl)]
    exact Real.exp_pos _
  refine (D_le_exp_mul_Z K hl).trans ?_
  rw [Real.exp_add]
  gcongr
  rw [← Real.log_le_iff_le_exp hZ]
  linarith [(abs_le.1 (abs_log_Z_sub_le hl)).2]

/-- 3 つの傾き `l, l/(1-η), l/(1+η)` による分割（低い側・高い側・窓）。
`h₀ = (1-η)² A/l²`、`K = (1+η)² A/l²`。 -/
theorem three_tilts (K : ℕ) (hN : K ≤ 2 * N) {l h₀ m₁ m₂ : ℝ} (hl : 0 < l) (h1 : l ≤ m₁)
    (h2 : m₂ ≤ l) :
    Real.exp (zeta N l) ≤ Real.exp ((m₁ - l) * h₀ + zeta N m₁) +
      Real.exp (-((l - m₂) * K) + zeta N m₂) + Real.exp (-(l * h₀)) * D K := by
  have hD : (D K : ℝ) = ∑ S : Finset (Fin N), if e2 S ≤ K then (1 : ℝ) else 0 := by
    rw [D_eq_stateCount (N := N) K hN, stateCount]; simp
  rw [hD, Real.exp_add, Real.exp_add, ← sum_states, ← sum_states, ← sum_states, mul_sum, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  have p1 := Real.exp_pos ((m₁ - l) * h₀ + -(m₁ * (e2 S : ℝ)))
  have p2 := Real.exp_pos (-((l - m₂) * K) + -(m₂ * (e2 S : ℝ)))
  have p3 := Real.exp_pos (-(l * h₀))
  by_cases hK : e2 S ≤ K
  · rw [if_pos hK, mul_one]
    by_cases h0 : (e2 S : ℝ) ≤ h₀
    · have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp ((m₁ - l) * h₀ + -(m₁ * (e2 S : ℝ))) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp (-(l * h₀)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
  · rw [if_neg hK, mul_zero]
    have hK' : (K : ℝ) ≤ e2 S := by exact_mod_cast (not_le.1 hK).le
    have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp (-((l - m₂) * K) + -(m₂ * (e2 S : ℝ))) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith

/-- (Z3)：`l² K = (1+η)² A` で `η² A/l ≥ 4 ln 2` なら
`ln D(K) ≥ (1 + (1-η)²) A/l − 2 ln 2`。 -/
theorem log_D_ge (K : ℕ) {l η : ℝ} (hl : 0 < l) (h0 : 0 < η) (h1 : η < 1)
    (hK : l * K = (1 + η) ^ 2 * (A / l)) (hbig : 4 * Real.log 2 ≤ η ^ 2 * (A / l)) :
    (1 + (1 - η) ^ 2) * (A / l) - 2 * Real.log 2 ≤ Real.log (D K) := by
  have hη : 0 < 1 - η := by linarith
  have hη' : 0 < 1 + η := by linarith
  obtain ⟨N, hzN, hKN⟩ := ((eventually_le_zeta hl).and (eventually_ge_atTop K)).exists
  set X := A / l with hX
  have hm₁ : 0 < l / (1 - η) := by positivity
  have hm₂ : 0 < l / (1 + η) := by positivity
  have h3 := three_tilts (N := N) K (by omega) (h₀ := (1 - η) ^ 2 * X / l) (m₁ := l / (1 - η))
    (m₂ := l / (1 + η)) hl ((le_div_iff₀ hη).2 (by nlinarith)) ((div_le_iff₀ hη').2 (by nlinarith))
  have hz₁ : zeta N (l / (1 - η)) ≤ (1 - η) * X + Real.log 2 := by
    have := zeta_le N hm₁
    have e : A / (l / (1 - η)) = (1 - η) * X := by rw [hX]; field_simp
    rwa [e] at this
  have hz₂ : zeta N (l / (1 + η)) ≤ (1 + η) * X + Real.log 2 := by
    have := zeta_le N hm₂
    have e : A / (l / (1 + η)) = (1 + η) * X := by rw [hX]; field_simp
    rwa [e] at this
  have e1 : (l / (1 - η) - l) * ((1 - η) ^ 2 * X / l) = η * (1 - η) * X := by
    field_simp; ring
  have e2' : (l - l / (1 + η)) * K = η * (1 + η) * X := by
    have : (l - l / (1 + η)) * K = η / (1 + η) * (l * K) := by field_simp; ring
    rw [this, hK]; field_simp
  have e3 : l * ((1 - η) ^ 2 * X / l) = (1 - η) ^ 2 * X := by field_simp
  rw [e1, e2', e3] at h3
  have hlog4 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log two_pos]; norm_num
  have hlog2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  -- 低い側・高い側はそれぞれ全体の 1/4 以下
  have q1 : Real.exp (η * (1 - η) * X + zeta N (l / (1 - η))) ≤
      1 / 4 * Real.exp (X - Real.log 2) := by
    rw [← hlog4, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have q2 : Real.exp (-(η * (1 + η) * X) + zeta N (l / (1 + η))) ≤
      1 / 4 * Real.exp (X - Real.log 2) := by
    rw [← hlog4, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have q3 : Real.exp (X - Real.log 2) ≤ Real.exp (zeta N l) := Real.exp_le_exp.2 hzN
  have q4 : Real.exp (X - Real.log 2) * Real.exp (-Real.log 2) ≤
      Real.exp (-((1 - η) ^ 2 * X)) * D K := by rw [hlog2]; linarith
  have hDpos : (0 : ℝ) < D K := by exact_mod_cast one_le_D K
  have q5 := Real.log_le_log (by positivity) q4
  rw [← Real.exp_add, Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hDpos.ne', Real.log_exp] at q5
  linarith

/-! ## 両側の評価と極限 -/

/-- 上界：`ln D(K) ≤ 2√A √K + ln 2`（`K ≥ 1`）。 -/
theorem log_D_le_sqrt (K : ℕ) (hK : 1 ≤ K) :
    Real.log (D K) ≤ 2 * Real.sqrt A * Real.sqrt K + Real.log 2 := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  have hr2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt A_pos.le
  have hs2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
  have h := Real.log_le_log (by exact_mod_cast one_le_D K)
    (D_le_exp K (show 0 < Real.sqrt A / Real.sqrt K by positivity))
  rw [Real.log_exp] at h
  have e1 : Real.sqrt A / Real.sqrt K * K = Real.sqrt A * Real.sqrt K := by
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc, hs2]
  have e2' : A / (Real.sqrt A / Real.sqrt K) = Real.sqrt A * Real.sqrt K := by
    rw [div_div_eq_mul_div, div_eq_iff hr.ne']
    nlinarith
  rw [e1, e2'] at h
  linarith

/-- 下界：`0 < η < 1` と `η² √A √K ≥ 4(1+η) ln 2` で
`ln D(K) ≥ (2 − 4η) √A √K − 2 ln 2`。 -/
theorem log_D_ge_sqrt (K : ℕ) (hK : 1 ≤ K) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (hbig : 4 * (1 + η) * Real.log 2 ≤ η ^ 2 * (Real.sqrt A * Real.sqrt K)) :
    (2 - 4 * η) * (Real.sqrt A * Real.sqrt K) - 2 * Real.log 2 ≤ Real.log (D K) := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  have hr2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt A_pos.le
  have hs2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
  have hη' : 0 < 1 + η := by linarith
  set r := Real.sqrt A
  set s := Real.sqrt K
  have hl : 0 < (1 + η) * r / s := by positivity
  have eX : A / ((1 + η) * r / s) = r * s / (1 + η) := by
    rw [← hr2]; field_simp
  have h := log_D_ge K hl h0 h1 (by rw [eX, ← hs2]; field_simp)
    (by rw [eX, ← mul_div_assoc, le_div_iff₀ hη']; linarith)
  rw [eX] at h
  have : (2 - 4 * η) * (r * s) ≤ (1 + (1 - η) ^ 2) * (r * s / (1 + η)) := by
    rw [← mul_div_assoc, le_div_iff₀ hη']
    nlinarith [mul_pos hr hs, mul_nonneg (sq_nonneg η) (mul_pos hr hs).le]
  linarith

theorem tendsto_sqrt_natCast : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- **極限の形**：`ln D(K) / √K → 2√A`。 -/
theorem tendsto_log_D :
    Tendsto (fun K : ℕ => Real.log (D K) / Real.sqrt K) atTop (𝓝 (2 * Real.sqrt A)) := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hinv : ∀ C : ℝ, Tendsto (fun K : ℕ => C / Real.sqrt K) atTop (𝓝 0) := fun C =>
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- 下側：`η` を小さく取る
    obtain ⟨η, h0, h1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ a < (2 - 4 * η) * Real.sqrt A := by
      refine ⟨min (1 / 2) ((2 * Real.sqrt A - a) / (8 * Real.sqrt A)), ?_, ?_, ?_⟩
      · exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      · exact (min_le_left _ _).trans_lt (by norm_num)
      · have h := min_le_right (1 / 2 : ℝ) ((2 * Real.sqrt A - a) / (8 * Real.sqrt A))
        rw [le_div_iff₀ (by positivity)] at h
        nlinarith
    have ht : Tendsto (fun K : ℕ => (2 - 4 * η) * Real.sqrt A - 2 * Real.log 2 / Real.sqrt K) atTop
        (𝓝 ((2 - 4 * η) * Real.sqrt A)) := by
      simpa using tendsto_const_nhds.sub (hinv (2 * Real.log 2))
    filter_upwards [ht.eventually (lt_mem_nhds hη), eventually_ge_atTop 1,
      (tendsto_sqrt_natCast.const_mul_atTop (show 0 < η ^ 2 * Real.sqrt A by positivity)).eventually
        (eventually_ge_atTop (4 * (1 + η) * Real.log 2))] with K h2 hK h3
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
    refine h2.trans_le ?_
    rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    have := log_D_ge_sqrt K hK h0 h1 (by linarith)
    linarith
  · have ht : Tendsto (fun K : ℕ => 2 * Real.sqrt A + Real.log 2 / Real.sqrt K) atTop
        (𝓝 (2 * Real.sqrt A)) := by
      simpa using tendsto_const_nhds.add (hinv (Real.log 2))
    filter_upwards [ht.eventually (gt_mem_nhds ha), eventually_ge_atTop 1] with K h2 hK
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
    refine lt_of_le_of_lt ?_ h2
    rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    exact log_D_le_sqrt K hK

/-- **目標 1**：`ln D(K) / √K` は正の極限を持つ。 -/
theorem exists_limit : ∃ c > 0, Tendsto (fun K : ℕ => Real.log (D K) / Real.sqrt K) atTop (𝓝 c) :=
  ⟨2 * Real.sqrt A, by have := Real.sqrt_pos.2 A_pos; positivity, tendsto_log_D⟩

/-- 打ち切り `N(K)` つきの版：`K ≤ 2 N(K)` なら有限の状態数 `stateCount` でも同じ極限。 -/
theorem tendsto_log_stateCount (N : ℕ → ℕ) (hN : ∀ K, K ≤ 2 * N K) :
    Tendsto (fun K : ℕ => Real.log (stateCount (N := N K) K) / Real.sqrt K) atTop
      (𝓝 (2 * Real.sqrt A)) :=
  tendsto_log_D.congr fun K => by rw [D_eq_stateCount (N := N K) K (hN K)]

/-! ## 原典の形（168–174 行） -/

/-- 原典の定数 `c = 2√A_原典 / ln 2`（168 行）。ここの `A` は原典の半分なので `2√(2A) / ln 2`。 -/
noncomputable def c : ℝ := 2 * Real.sqrt (2 * A) / Real.log 2

theorem c_pos : 0 < c := by
  have := Real.sqrt_pos.2 (show 0 < 2 * A by linarith [A_pos])
  have := Real.log_pos (one_lt_two (α := ℝ))
  unfold c; positivity

/-- `c` は原典の式そのまま：`c = 2 √(∫₀^∞ ln(1+e^{-x}) dx) / ln 2`。 -/
theorem c_eq : c = 2 * Real.sqrt (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x))) /
    Real.log 2 := by
  have : 2 * A = ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x)) := by
    unfold A; rw [mul_div_cancel₀ _ (two_ne_zero)]; rfl
  rw [c, this]

/-- 原典 168 行：`log₂ D(H) ∼ c √H`（`H` は実数のまま `→ ∞`）。 -/
theorem tendsto_logb_srcD :
    Tendsto (fun H : ℝ => Real.logb 2 (srcD H) / Real.sqrt H) atTop (𝓝 c) := by
  have hfl : Tendsto (fun H : ℝ => ⌊2 * H⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have h1 := tendsto_log_D.comp hfl
  have h2 : Tendsto (fun H : ℝ => Real.sqrt ((⌊2 * H⌋₊ : ℝ) / H)) atTop (𝓝 (Real.sqrt 2)) :=
    (Real.continuous_sqrt.tendsto 2).comp (tendsto_nat_floor_mul_div_atTop (by norm_num))
  have h3 := (h1.mul h2).div_const (Real.log 2)
  have e : 2 * Real.sqrt A * Real.sqrt 2 / Real.log 2 = c := by
    rw [c, Real.sqrt_mul (by norm_num)]; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hf : 0 < (⌊2 * H⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_pos.2 (by linarith)
  have hs := Real.sqrt_pos.2 hf
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.2 (by linarith)
  simp only [Function.comp]
  rw [srcD_eq (by linarith), Real.logb, Real.sqrt_div hf.le]
  field_simp

/-- 同じことを `o(√H)` で：`log₂ D(H) − c√H = o(√H)`。 -/
theorem logb_srcD_isLittleO :
    (fun H : ℝ => Real.logb 2 (srcD H) - c * Real.sqrt H) =o[atTop] fun H : ℝ => Real.sqrt H := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with H hH h
    exact absurd h (Real.sqrt_pos.2 hH).ne')]
  have h := tendsto_logb_srcD.sub_const c
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  have := Real.sqrt_pos.2 hH
  field_simp

/-- エネルギーの上界が `x_n / n² → a > 0` なら `log₂ D(x_n) / n → c √a`。 -/
theorem tendsto_logb_srcD_of_sq {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : Tendsto (fun n : ℕ => x n / (n : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => Real.logb 2 (srcD (x n)) / n) atTop (𝓝 (c * Real.sqrt a)) := by
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hxt : Tendsto x atTop atTop := by
    refine (hx.pos_mul_atTop ha hsq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  refine ((tendsto_logb_srcD.comp hxt).mul ((Real.continuous_sqrt.tendsto a).comp hx)).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hxt.eventually (eventually_gt_atTop 0)] with n hn hxn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.sqrt_pos.2 hxn
  simp only [Function.comp]
  rw [Real.sqrt_div hxn.le, Real.sqrt_sq hn'.le]
  field_simp

/-- `D(x_n) − 1`（空でない状態の個数。原典 172 行の `d_X`）でも同じ極限。 -/
theorem tendsto_logb_srcD_sub_one {x : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun n : ℕ => Real.logb 2 (srcD (x n)) / n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => Real.logb 2 ((srcD (x n) : ℝ) - 1) / n) atTop (𝓝 b) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlow := h.sub hinv
  rw [sub_zero] at hlow
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (2 : ℝ) ≤ srcD (x n) := by
    filter_upwards [eventually_gt_atTop 0, hlow.eventually (lt_mem_nhds hb)] with n hn h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨hn, ?_⟩
    rw [← sub_div, lt_div_iff₀ hn', zero_mul, sub_pos] at h1
    by_contra hlt
    have hlt' : srcD (x n) < 2 := by exact_mod_cast not_le.1 hlt
    interval_cases hd : srcD (x n) <;> norm_num at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h ?_ ?_
  · filter_upwards [hev] with n ⟨hn, h2⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← sub_div]
    gcongr
    have : Real.logb 2 ((srcD (x n) : ℝ) / 2) ≤ Real.logb 2 ((srcD (x n) : ℝ) - 1) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    rwa [Real.logb_div (by linarith) two_ne_zero, Real.logb_self_eq_one one_lt_two] at this
  · filter_upwards [hev] with n ⟨hn, h2⟩
    gcongr
    · exact one_lt_two
    · linarith
    · linarith

/-- **原典の最後のパラメータ選び**（170–174 行）。`H = (nt/c)²`、`E = (nu/c)²`、`s = ⌊δn²/c²⌋` と
置くと、`log₂ d_X / n → t`（`d_X = D(H) − 1`）、`log₂ d_Y / n → u`（`d_Y = D(E)`）、
`log₂ D(E+H±s) / n → √(t²+u²±δ)`。
限定：`t, u > 0`、`|δ| < t² + u²`（2 つのずらしたエネルギーが `n → ∞` で正になる条件、原典 171 行）。
原典の `poly(H+1)` の因子はここに含めていない。 -/
theorem source_parameters {t u δ : ℝ} (ht : 0 < t) (hu : 0 < u) (hδ : |δ| < t ^ 2 + u ^ 2) :
    Tendsto (fun n : ℕ => Real.logb 2 ((srcD ((n * t / c) ^ 2) : ℝ) - 1) / n) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (srcD ((n * u / c) ^ 2)) / n) atTop (𝓝 u) ∧
    Tendsto (fun n : ℕ => Real.logb 2
      (srcD ((n * u / c) ^ 2 + (n * t / c) ^ 2 + ⌊δ * n ^ 2 / c ^ 2⌋)) / n) atTop
      (𝓝 (Real.sqrt (t ^ 2 + u ^ 2 + δ))) ∧
    Tendsto (fun n : ℕ => Real.logb 2
      (srcD ((n * u / c) ^ 2 + (n * t / c) ^ 2 - ⌊δ * n ^ 2 / c ^ 2⌋)) / n) atTop
      (𝓝 (Real.sqrt (t ^ 2 + u ^ 2 - δ))) := by
  have hc := c_pos
  obtain ⟨hδ1, hδ2⟩ := abs_lt.1 hδ
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hone : ∀ v : ℝ, Tendsto (fun n : ℕ => ((n : ℝ) * v / c) ^ 2 / (n : ℝ) ^ 2) atTop
      (𝓝 (v ^ 2 / c ^ 2)) := fun v => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hs : Tendsto (fun n : ℕ => ((⌊δ * (n : ℝ) ^ 2 / c ^ 2⌋ : ℤ) : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (δ / c ^ 2)) := by
    have hlow : Tendsto (fun n : ℕ => δ / c ^ 2 - 1 / (n : ℝ) ^ 2) atTop (𝓝 (δ / c ^ 2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hsq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      have := Int.sub_one_lt_floor (δ * (n : ℝ) ^ 2 / c ^ 2)
      have e : δ / c ^ 2 * (n : ℝ) ^ 2 = δ * (n : ℝ) ^ 2 / c ^ 2 := by ring
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      have := Int.floor_le (δ * (n : ℝ) ^ 2 / c ^ 2)
      have e : δ / c ^ 2 * (n : ℝ) ^ 2 = δ * (n : ℝ) ^ 2 / c ^ 2 := by ring
      linarith
  have hval : ∀ v : ℝ, c * Real.sqrt (v / c ^ 2) = Real.sqrt v := fun v => by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc.le]; field_simp
  have one : ∀ v : ℝ, 0 < v →
      Tendsto (fun n : ℕ => Real.logb 2 (srcD ((n * v / c) ^ 2)) / n) atTop (𝓝 v) := fun v hv => by
    have := tendsto_logb_srcD_of_sq (by positivity) (hone v)
    rwa [hval, Real.sqrt_sq hv.le] at this
  refine ⟨tendsto_logb_srcD_sub_one ht (one t ht), one u hu, ?_, ?_⟩
  · rw [← hval (t ^ 2 + u ^ 2 + δ)]
    refine tendsto_logb_srcD_of_sq (div_pos (by linarith) (by positivity)) ?_
    have := ((hone u).add (hone t)).add hs
    refine (this.congr fun n => by ring).trans (le_of_eq ?_)
    congr 1; ring
  · rw [← hval (t ^ 2 + u ^ 2 - δ)]
    refine tendsto_logb_srcD_of_sq (div_pos (by linarith) (by positivity)) ?_
    have := ((hone u).add (hone t)).sub hs
    refine (this.congr fun n => by ring).trans (le_of_eq ?_)
    congr 1; ring

end SCL

/-! ## 写し（元：TensorCrossing.lean の L895–L905、L1061–L1074、L1207–L1224。定義は一字も変えない） -/

section CopyTensorCrossing
open Finset Filter Topology
variable {K : Type*} [Field K]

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

end CopyTensorCrossing

/-! ## 新しい部分：有限の `H, E, s` での明示の分解（計画書 §2.5 の段 B1） -/

section FiniteDecomp
open Finset

/-- `e2 S = 2 Σ S + |S|`。 -/
theorem e2_eq_sum {N : ℕ} (S : Finset (Fin N)) :
    e2 S = 2 * ((∑ x ∈ S, (x : ℕ) : ℕ) : ℤ) + S.card := by
  unfold e2; push_cast; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

/-- 増加列（`modeList` を基数の証明 `rfl` で取ったもの）。 -/
def ml {M : ℕ} (S : Finset (Fin M)) : List ℕ :=
  modeList (⟨S, rfl⟩ : {K : Finset (Fin M) // K.card = S.card})

theorem modeList_eq_ml {M m : ℕ} (S : Finset (Fin M)) (h : S.card = m) :
    modeList (⟨S, h⟩ : {K : Finset (Fin M) // K.card = m}) = ml S := by subst h; rfl

theorem ml_length {M : ℕ} (S : Finset (Fin M)) : (ml S).length = S.card := modeList_length _

/-- `C` を制限する塊の添字（`crossC_restrict_isUnit` と同じ型）。 -/
abbrev Blk (m M : ℕ) (P : ℤ) := {J : {K : Finset (Fin M) // K.card = m} // e2 J.1 ≤ P}

/-- 制限した `C` を体 `K` へ写したもの。 -/
noncomputable def Cmat (K : Type*) [Field K] (m M : ℕ) (P : ℤ) : Matrix (Blk m M P) (Blk m M P) K :=
  ((crossC m M).submatrix Subtype.val Subtype.val).map (Int.cast : ℤ → K)

/-- 制限した `C` の逆（計画書 §2.5 の `C̃⁻¹`）。 -/
noncomputable def Cinv (K : Type*) [Field K] (m M : ℕ) (P : ℤ) : Matrix (Blk m M P) (Blk m M P) K :=
  (Cmat K m M P)⁻¹

/-- `C̃⁻¹ C̃ = 1`（どの体でも：制限した `crossC` は `ℤ` 上で可逆、`crossC_restrict_isUnit`）。 -/
theorem Cinv_mul {K : Type*} [Field K] (m M : ℕ) (P : ℤ) : Cinv K m M P * Cmat K m M P = 1 := by
  apply Matrix.nonsing_inv_mul
  have h := ((Matrix.isUnit_iff_isUnit_det _).mp (crossC_restrict_isUnit m M P)).map
    (Int.castRingHom K)
  rw [RingHom.map_det] at h
  exact h

/-- 二項係数つきの符号 `(-1)^t C(L, t)`。 -/
def cf (K : Type*) [Field K] (L t : ℕ) : K := (((-1 : ℤ) ^ t * (L.choose t : ℤ) : ℤ) : K)

theorem cf_eq_zero {K : Type*} [Field K] {L t : ℕ} (h : L < t) : cf K L t = 0 := by
  simp [cf, Nat.choose_eq_zero_of_lt h]

/-- 和 `Σ_{t ≤ L} (c_t X_t) Y_t` の成分を、`t < T0` と中間状態 `γ`（`e2 γ ≤ G`）の和に書き直す。 -/
theorem entry_sum_restrict {K : Type*} [Field K] {N : ℕ} (L T0 : ℕ) (hT : L + 1 ≤ T0) (c : ℕ → K)
    (X Y : ℕ → Matrix (Finset (Fin N)) (Finset (Fin N)) K) (G : ℤ) (α β : Finset (Fin N))
    (hY : ∀ t ≤ L, ∀ γ, Y t γ β ≠ 0 → e2 γ ≤ G) (hc : ∀ t, L < t → c t = 0) :
    (∑ t ∈ range (L + 1), (c t • X t) * Y t) α β =
      ∑ t : Fin T0, ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G}, c t * (X t α γ.1 * Y t γ.1 β) := by
  rw [Matrix.sum_apply, Fin.sum_univ_eq_sum_range
      (fun t => ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G}, c t * (X t α γ.1 * Y t γ.1 β)) T0,
    ← Finset.sum_subset (Finset.range_subset_range.mpr hT) (fun t _ ht => by
      rw [Finset.mem_range, not_lt] at ht
      rw [hc t (by omega)]; simp)]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [Matrix.mul_apply,
    ← Finset.sum_filter_of_ne (p := fun γ => e2 γ ≤ G)
      (fun γ _ hne => hY t (by omega) γ (right_ne_zero_of_mul hne)),
    Finset.sum_subtype (univ.filter fun γ : Finset (Fin N) => e2 γ ≤ G) (p := fun γ => e2 γ ≤ G)
      (fun γ => by simp)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- `T_+` の成分を `t < T0` と `e2 γ ≤ G` の和に書く。 -/
theorem TplusG_entry {K : Type*} [Field K] {N : ℕ} (i j : List ℕ) (L T0 : ℕ) (A B G : ℤ)
    (hT : L + 1 ≤ T0) (α β : Finset (Fin N))
    (hY : ∀ t ≤ L, ∀ γ, (Yg j (B - t) : Matrix _ _ K) γ β ≠ 0 → e2 γ ≤ G) :
    (TplusG i j L A B : Matrix _ _ K) α β =
      ∑ t : Fin T0, ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G},
        cf K L t * ((Yg i (A + t) : Matrix _ _ K) α γ.1 * (Yg j (B - t) : Matrix _ _ K) γ.1 β) :=
  entry_sum_restrict L T0 hT (cf K L) (fun t => Yg i (A + t)) (fun t => Yg j (B - t)) G α β hY
    (fun _ ht => cf_eq_zero ht)

/-- `T_-` の成分を `t < T0` と `e2 γ ≤ G` の和に書く。 -/
theorem TminusG_entry {K : Type*} [Field K] {N : ℕ} (i j : List ℕ) (L T0 : ℕ) (A B G : ℤ)
    (hT : L + 1 ≤ T0) (α β : Finset (Fin N))
    (hY : ∀ t ≤ L, ∀ γ, (Yg i (A + t) : Matrix _ _ K) γ β ≠ 0 → e2 γ ≤ G) :
    (TminusG i j L A B : Matrix _ _ K) α β =
      ∑ t : Fin T0, ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G},
        -(cf K L t * (-1 : K) ^ (i.length * j.length)) *
          ((Yg j (B - t) : Matrix _ _ K) α γ.1 * (Yg i (A + t) : Matrix _ _ K) γ.1 β) :=
  entry_sum_restrict L T0 hT (fun t => -(cf K L t * (-1 : K) ^ (i.length * j.length)))
    (fun t => Yg j (B - t)) (fun t => Yg i (A + t)) G α β hY
    (fun _ ht => by simp [cf_eq_zero ht])

/-- 3 重和の入れ替え。 -/
theorem sum_swap3 {K : Type*} [Field K] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (a : ι → K) (b : ι → κ → μ → K) (v : κ → μ → K) :
    ∑ k, ∑ l, (∑ i, a i * b i k l) * v k l = ∑ i, a i * ∑ k, ∑ l, b i k l * v k l := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc _ = ∑ k, ∑ i, ∑ l, a i * (b i k l * v k l) := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-! ### 添字の型への書き直し -/

/-- 有限型の添字で書いた分解を `ℕ` の添字へ移すための延長（範囲外は 0）。 -/
noncomputable def ext3 {K : Type*} [Field K] {X Y ι : Type*} {a b r : ℕ} (eX : Fin a ≃ X)
    (eY : Fin b ≃ Y) (eι : Fin r ≃ ι) (F : X → Y → ι → K) : ℕ → ℕ → ℕ → K := fun i j k =>
  if h : i < a ∧ j < b ∧ k < r then F (eX ⟨i, h.1⟩) (eY ⟨j, h.2.1⟩) (eι ⟨k, h.2.2⟩) else 0

theorem sum_ext3 {K : Type*} [Field K] {X Y ι : Type*} [Fintype ι] {a b r : ℕ} (eX : Fin a ≃ X)
    (eY : Fin b ≃ Y) (eι : Fin r ≃ ι) (F G : X → Y → ι → K) {i j i' j' : ℕ} (hi : i < a)
    (hj : j < b) (hi' : i' < a) (hj' : j' < b) :
    ∑ k ∈ range r, ext3 eX eY eι F i j k * ext3 eX eY eι G i' j' k =
      ∑ k : ι, F (eX ⟨i, hi⟩) (eY ⟨j, hj⟩) k * G (eX ⟨i', hi'⟩) (eY ⟨j', hj'⟩) k := by
  rw [Finset.sum_range, ← Equiv.sum_comp eι]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ext3, dif_pos (And.intro hi (And.intro hj k.2)), dif_pos (And.intro hi' (And.intro hj' k.2))]

/-- 有限型の添字で書いた分解から `CrossDecomp` を得る。 -/
theorem crossDecomp_of_fintype {K : Type*} [Field K] {X Y ιP ιM : Type*} [Fintype X] [Fintype Y]
    [Fintype ιP] [Fintype ιM] [DecidableEq X] [DecidableEq Y]
    (UP VP : X → Y → ιP → K) (UM VM : X → Y → ιM → K)
    (h : ∀ I I' α α', (if I = I' ∧ α = α' then (1 : K) else 0) =
      ∑ k, UP I α k * VP I' α' k + ∑ k, UM I α' k * VM I' α k) :
    CrossDecomp K (Fintype.card X) (Fintype.card Y) (Fintype.card ιP) (Fintype.card ιM) := by
  let eX := (Fintype.equivFin X).symm
  let eY := (Fintype.equivFin Y).symm
  let eP := (Fintype.equivFin ιP).symm
  let eM := (Fintype.equivFin ιM).symm
  refine ⟨ext3 eX eY eP UP, ext3 eX eY eP VP, ext3 eX eY eM UM, ext3 eX eY eM VM,
    fun I I' α α' hI hI' hα hα' => ?_⟩
  rw [sum_ext3 eX eY eP UP VP hI hα hI' hα', sum_ext3 eX eY eM UM VM hI hα' hI' hα,
    ← h (eX ⟨I, hI⟩) (eX ⟨I', hI'⟩) (eY ⟨α, hα⟩) (eY ⟨α', hα'⟩)]
  simp only [Equiv.apply_eq_iff_eq, Fin.mk.injEq]

/-- 分解の大きさは大きくしてよい（0 で埋める）。 -/
theorem CrossDecomp.mono {K : Type*} [Field K] {a b r r' R R' : ℕ} (hd : CrossDecomp K a b r r')
    (hr : r ≤ R) (hr' : r' ≤ R') : CrossDecomp K a b R R' := by
  obtain ⟨UP, VP, UM, VM, h⟩ := hd
  refine ⟨UP, fun i j k => if k < r then VP i j k else 0, UM, fun i j k => if k < r' then VM i j k else 0,
    fun I I' α α' hI hI' hα hα' => ?_⟩
  rw [h I I' α α' hI hI' hα hα']
  congr 1
  · rw [← Finset.sum_subset (Finset.range_subset_range.mpr hr)
      (f := fun k => UP I α k * (if k < r then VP I' α' k else 0))
      (fun k _ hk => by rw [Finset.mem_range] at hk; simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; simp [hk]
  · rw [← Finset.sum_subset (Finset.range_subset_range.mpr hr')
      (f := fun k => UM I α' k * (if k < r' then VM I' α k else 0))
      (fun k _ hk => by rw [Finset.mem_range] at hk; simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; simp [hk]

/-- `1 × 1` の自明な分解。 -/
theorem crossDecomp_one {K : Type*} [Field K] : CrossDecomp K 1 1 1 1 := by
  refine ⟨fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ _ => 0,
    fun I I' α α' hI hI' hα hα' => ?_⟩
  obtain rfl : I = 0 := by omega
  obtain rfl : I' = 0 := by omega
  obtain rfl : α = 0 := by omega
  obtain rfl : α' = 0 := by omega
  simp

/-! ### 段 B1 の分解（計画書 §2.5）

`M = P + Q`、`I` 側は `Fin (P+Q)` の空でない状態で `e2 ≤ P`、`α` 側は `Fin N` の状態で `e2 ≤ Q`。
中間の添字は `(m', σ', t, γ)`：`m'` は塊の大きさ、`σ' = Σ I'`、`t` は `T_±` の和の添字、
`γ` は中間状態（`T_+` では `e2 γ ≤ Q + P + 2s`、`T_-` では `e2 γ ≤ Q + P - 2s`）。 -/

/-- `I` 側の添字：モード `< P+Q` の空でない状態で `e2 ≤ P`。 -/
abbrev XIdx (P Q : ℕ) := {I : Finset (Fin (P + Q)) // I ≠ ∅ ∧ e2 I ≤ (P : ℤ)}

/-- `α` 側の添字：`e2 ≤ Q` の状態。 -/
abbrev YIdx (N Q : ℕ) := {α : Finset (Fin N) // e2 α ≤ (Q : ℤ)}

/-- 中間の添字 `((m', σ'), (t, γ))`。 -/
abbrev Mid (N P : ℕ) (G : ℤ) :=
  (Fin (P + 1) × Fin (P + 1)) × (Fin (P + 1) × {γ : Finset (Fin N) // e2 γ ≤ G})

/-- `L = ΣJ + σ + m - 1`。 -/
def Lv {M : ℕ} (J : Finset (Fin M)) (σ m : ℕ) : ℕ := (∑ x ∈ J, (x : ℕ)) + σ + m - 1

/-- `A = -s - σ - m`。 -/
def Av (s : ℤ) (σ m : ℕ) : ℤ := -s - σ - m

/-- `B = s + σ`。 -/
def Bv (s : ℤ) (σ : ℕ) : ℤ := s + σ

/-- `U₊[(I,α),(m',σ',t,γ)] = [|I| = m'] Σ_J C̃⁻¹_{IJ} (-1)^t C(L_J,t) Y_J[A+t]_{αγ}`。 -/
noncomputable def UPf (K : Type*) [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ) (I : XIdx P Q) (α : YIdx N Q)
    (k : Mid N P (Q + P + 2 * s)) : K :=
  if I.1.card = (k.1.1 : ℕ) then
    ∑ J : Blk I.1.card (P + Q) P, Cinv K I.1.card (P + Q) P ⟨⟨I.1, rfl⟩, I.2.2⟩ J *
      (cf K (Lv J.1.1 k.1.2 I.1.card) k.2.1 *
        (Yg (modeList J.1) (Av s k.1.2 I.1.card + (k.2.1 : ℕ)) : Matrix _ _ K) α.1 k.2.2.1)
  else 0

/-- `V₊[(I',α'),(m',σ',t,γ)] = [|I'| = m', ΣI' = σ'] Y_{I'}[B-t]_{γα'}`。 -/
noncomputable def VPf (K : Type*) [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ) (I' : XIdx P Q) (α' : YIdx N Q)
    (k : Mid N P (Q + P + 2 * s)) : K :=
  if I'.1.card = (k.1.1 : ℕ) ∧ (∑ x ∈ I'.1, (x : ℕ)) = (k.1.2 : ℕ) then
    (Yg (ml I'.1) (Bv s k.1.2 - (k.2.1 : ℕ)) : Matrix _ _ K) k.2.2.1 α'.1
  else 0

/-- `U₋[(I,α'),(m',σ',t,γ)] = [|I| = m'] Σ_J C̃⁻¹_{IJ} (-(-1)^t C(L_J,t) (-1)^{m m}) Y_J[A+t]_{γα'}`。 -/
noncomputable def UMf (K : Type*) [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ) (I : XIdx P Q) (α' : YIdx N Q)
    (k : Mid N P (Q + P - 2 * s)) : K :=
  if I.1.card = (k.1.1 : ℕ) then
    ∑ J : Blk I.1.card (P + Q) P, Cinv K I.1.card (P + Q) P ⟨⟨I.1, rfl⟩, I.2.2⟩ J *
      (-(cf K (Lv J.1.1 k.1.2 I.1.card) k.2.1 * (-1 : K) ^ (I.1.card * I.1.card)) *
        (Yg (modeList J.1) (Av s k.1.2 I.1.card + (k.2.1 : ℕ)) : Matrix _ _ K) k.2.2.1 α'.1)
  else 0

/-- `V₋[(I',α),(m',σ',t,γ)] = [|I'| = m', ΣI' = σ'] Y_{I'}[B-t]_{αγ}`。 -/
noncomputable def VMf (K : Type*) [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ) (I' : XIdx P Q) (α : YIdx N Q)
    (k : Mid N P (Q + P - 2 * s)) : K :=
  if I'.1.card = (k.1.1 : ℕ) ∧ (∑ x ∈ I'.1, (x : ℕ)) = (k.1.2 : ℕ) then
    (Yg (ml I'.1) (Bv s k.1.2 - (k.2.1 : ℕ)) : Matrix _ _ K) α.1 k.2.2.1
  else 0

/-- **段 B1 の恒等式（有限の `P, Q, s`、添字の型で）**：
`δ_{II'} δ_{αα'} = Σ_k U₊[(I,α),k] V₊[(I',α'),k] + Σ_k U₋[(I,α'),k] V₋[(I',α),k]`。
`C̃⁻¹ X = Id` を `X = T₊ + T₋` に分けて中間状態で書いたもの。 -/
theorem typed_decomp {K : Type*} [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ)
    (hN : (P : ℤ) + 2 * P * (P + Q + 1) + |s| < N) (I I' : XIdx P Q) (α α' : YIdx N Q) :
    (if I = I' ∧ α = α' then (1 : K) else 0) =
      ∑ k, UPf K P Q s I α k * VPf K P Q s I' α' k +
        ∑ k, UMf K P Q s I α' k * VMf K P Q s I' α k := by
  have hI := e2_eq_sum I.1
  have hI' := e2_eq_sum I'.1
  have hIP := I.2.2
  have hI'P := I'.2.2
  have hα := α.2
  have hα' := α'.2
  have hm1 : 1 ≤ I.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr I.2.1)
  by_cases hc : I.1.card = I'.1.card
  swap
  · rw [if_neg (fun h => hc (by rw [h.1]))]
    symm
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro k _
      unfold UMf VMf
      by_cases h1 : I.1.card = (k.1.1 : ℕ)
      · rw [if_neg (fun h : I'.1.card = (k.1.1 : ℕ) ∧ _ => hc (h1.trans h.1.symm)), mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro k _
      unfold UPf VPf
      by_cases h1 : I.1.card = (k.1.1 : ℕ)
      · rw [if_neg (fun h : I'.1.card = (k.1.1 : ℕ) ∧ _ => hc (h1.trans h.1.symm)), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hmP : I'.1.card < P + 1 := by omega
  have hσP : (∑ x ∈ I'.1, (x : ℕ)) < P + 1 := by omega
  let p₀ : Fin (P + 1) × Fin (P + 1) := (⟨I'.1.card, hmP⟩, ⟨∑ x ∈ I'.1, (x : ℕ), hσP⟩)
  have collapse : ∀ {G : ℤ} (F : Mid N P G → K), (∀ k : Mid N P G, k.1 ≠ p₀ → F k = 0) →
      ∑ k, F k = ∑ t : Fin (P + 1), ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G}, F (p₀, (t, γ)) := by
    intro G F hF
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single p₀
      (fun p hp => Finset.sum_eq_zero fun q _ => hF (p, q) hp), Fintype.sum_prod_type]
  have hP0 : ∀ k : Mid N P (Q + P + 2 * s), k.1 ≠ p₀ →
      UPf K P Q s I α k * VPf K P Q s I' α' k = 0 := by
    intro k hk
    unfold VPf
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hk (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
  have hM0 : ∀ k : Mid N P (Q + P - 2 * s), k.1 ≠ p₀ →
      UMf K P Q s I α' k * VMf K P Q s I' α k = 0 := by
    intro k hk
    unfold VMf
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hk (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
  rw [collapse _ hP0, collapse _ hM0]
  simp only [UPf, VPf, UMf, VMf, p₀, if_pos hc, and_self, if_true]
  rw [sum_swap3, sum_swap3, ← Finset.sum_add_distrib]
  have hβ : ∀ b ∈ α'.1, (b : ℕ) < P + Q := mode_lt_of_e2 (by push_cast; omega)
  have hW : ((2 * I.1.card * (P + Q + 1) : ℕ) : ℤ) ≤ 2 * P * (P + Q + 1) := by
    have : 2 * I.1.card * (P + Q + 1) ≤ 2 * P * (P + Q + 1) := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this
  have habs := le_abs_self s
  have habs' := neg_abs_le s
  have hc0 : (0 : ℤ) ≤ I'.1.card := by positivity
  let y : Blk I.1.card (P + Q) P := ⟨⟨I'.1, hc.symm⟩, I'.2.2⟩
  symm
  refine (Finset.sum_congr rfl (g := fun J => Cinv K I.1.card (P + Q) P ⟨⟨I.1, rfl⟩, I.2.2⟩ J *
      Cmat K I.1.card (P + Q) P J y * (if α = α' then 1 else 0)) fun J _ => ?_).trans ?_
  · rw [← mul_add, mul_assoc]
    congr 1
    have hJ := e2_eq_sum J.1.1
    have hJP := J.2
    have hJm := J.1.2
    have hJ0 : (0 : ℤ) ≤ J.1.1.card := by positivity
    have hT : Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card + 1 ≤ P + 1 := by unfold Lv; omega
    have hL : Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card + 1 =
        ∑ x ∈ J.1.1, (x : ℕ) + ∑ x ∈ I'.1, (x : ℕ) + I.1.card := by unfold Lv; omega
    have hLz : ((Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card : ℕ) : ℤ) =
        ((∑ x ∈ J.1.1, (x : ℕ) : ℕ) : ℤ) + ((∑ x ∈ I'.1, (x : ℕ) : ℕ) : ℤ) + I.1.card - 1 := by
      unfold Lv; omega
    have hAB : Av s (∑ x ∈ I'.1, (x : ℕ)) I.1.card + Bv s (∑ x ∈ I'.1, (x : ℕ)) = -(I.1.card : ℤ) := by
      unfold Av Bv; ring
    have hB : Bv s (∑ x ∈ I'.1, (x : ℕ)) + ((2 * I.1.card * (P + Q + 1) : ℕ) : ℤ) < N := by
      unfold Bv; linarith
    have hA : Av s (∑ x ∈ I'.1, (x : ℕ)) I.1.card + (Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card : ℕ) +
        ((2 * I.1.card * (P + Q + 1) : ℕ) : ℤ) < N := by
      unfold Av; rw [hLz]; linarith
    have hY1 : ∀ t ≤ Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card, ∀ γ,
        (Yg (ml I'.1) (Bv s (∑ x ∈ I'.1, (x : ℕ)) - t) : Matrix _ _ K) γ α'.1 ≠ 0 →
          e2 γ ≤ (Q : ℤ) + P + 2 * s := fun t _ γ hne => by
      have h := Shifts_Yg (R := K) (N := N) (ml I'.1) _ γ α'.1 hne
      rw [ml_length] at h; unfold Bv at h; omega
    have hY2 : ∀ t ≤ Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card, ∀ γ,
        (Yg (modeList J.1) (Av s (∑ x ∈ I'.1, (x : ℕ)) I.1.card + t) : Matrix _ _ K) γ α'.1 ≠ 0 →
          e2 γ ≤ (Q : ℤ) + P - 2 * s := fun t ht γ hne => by
      have h := Shifts_Yg (R := K) (N := N) (modeList J.1) _ γ α'.1 hne
      rw [modeList_length] at h; unfold Av at h; unfold Lv at ht; omega
    have hX := crossing_low_gen (R := K) (N := N) I.1.card (P + Q) J.1 ⟨I'.1, hc.symm⟩
      (Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card) (Av s (∑ x ∈ I'.1, (x : ℕ)) I.1.card)
      (Bv s (∑ x ∈ I'.1, (x : ℕ))) hL hAB hB hA α.1 α'.1 hβ
    have hexp : (modeList J.1).length * (ml I'.1).length = I.1.card * I.1.card := by
      rw [modeList_length, ml_length, ← hc]
    rw [← TplusG_add_TminusG, Matrix.add_apply, modeList_eq_ml I'.1 hc.symm,
      TplusG_entry (modeList J.1) (ml I'.1) _ (P + 1) _ _ ((Q : ℤ) + P + 2 * s) hT α.1 α'.1 hY1,
      TminusG_entry (modeList J.1) (ml I'.1) _ (P + 1) _ _ ((Q : ℤ) + P - 2 * s) hT α.1 α'.1 hY2,
      hexp] at hX
    have hC : Cmat K I.1.card (P + Q) P J y * (if α = α' then 1 else 0) =
        if α.1 = α'.1 then ((crossC I.1.card (P + Q) J.1 ⟨I'.1, hc.symm⟩ : ℤ) : K) else 0 := by
      by_cases h : α = α'
      · rw [if_pos h, if_pos (congrArg Subtype.val h), mul_one]; rfl
      · rw [if_neg h, if_neg (fun e => h (Subtype.ext e)), mul_zero]
    rw [hC, ← hX]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun γ _ => by ring
  · beta_reduce
    rw [← Finset.sum_mul, ← Matrix.mul_apply, Cinv_mul, Matrix.one_apply]
    by_cases h1 : I = I'
    · subst h1; simp [y]
    · have hxy : ¬ ((⟨⟨I.1, rfl⟩, I.2.2⟩ : Blk I.1.card (P + Q) P) = y) := fun h =>
        h1 (Subtype.ext (congrArg (fun z : Blk I.1.card (P + Q) P => z.1.1) h))
      rw [if_neg hxy, if_neg (show ¬ (I = I' ∧ α = α') from fun h => h1 h.1), zero_mul]

theorem card_Mid (N P : ℕ) (G : ℤ) :
    Fintype.card (Mid N P G) = (P + 1) * (P + 1) * ((P + 1) * stateCount (N := N) G) := by
  simp only [Mid, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, stateCount]

/-- **有限の `P, Q, s` での交差の分解（どの体でも）**：`(P:ℤ) + 2P(P+Q+1) + |s| < N` なら
`CrossDecomp K (#X) (#Y) ((P+1)³ D_N(Q+P+2s)) ((P+1)³ D_N(Q+P-2s))`
（`#X` は `XIdx P Q`、`#Y` は `YIdx N Q` の個数、`D_N = stateCount`）。 -/
theorem crossDecomp_finite (K : Type*) [Field K] (P Q : ℕ) (s : ℤ) (N : ℕ)
    (hN : (P : ℤ) + 2 * P * (P + Q + 1) + |s| < N) :
    CrossDecomp K (Fintype.card (XIdx P Q)) (Fintype.card (YIdx N Q))
      ((P + 1) * (P + 1) * ((P + 1) * stateCount (N := N) ((Q : ℤ) + P + 2 * s)))
      ((P + 1) * (P + 1) * ((P + 1) * stateCount (N := N) ((Q : ℤ) + P - 2 * s))) := by
  rw [← card_Mid N P ((Q : ℤ) + P + 2 * s), ← card_Mid N P ((Q : ℤ) + P - 2 * s)]
  exact crossDecomp_of_fintype (UPf K P Q s) (VPf K P Q s) (UMf K P Q s) (VMf K P Q s)
    (typed_decomp P Q s hN)

/-- `#X = D(P) - 1`（空でない状態の個数）。 -/
theorem card_XIdx (P Q : ℕ) (h : P ≤ 2 * (P + Q)) : Fintype.card (XIdx P Q) = SCL.D P - 1 := by
  have hf : (univ.filter fun I : Finset (Fin (P + Q)) => I ≠ ∅ ∧ e2 I ≤ (P : ℤ)) =
      (univ.filter fun I : Finset (Fin (P + Q)) => e2 I ≤ (P : ℤ)).erase ∅ := by
    ext I; simp [Finset.mem_erase]
  have h0 : (∅ : Finset (Fin (P + Q))) ∈ univ.filter fun I : Finset (Fin (P + Q)) => e2 I ≤ (P : ℤ) := by
    simp [e2]
  rw [Fintype.card_subtype, hf, Finset.card_erase_of_mem h0, SCL.D_eq_stateCount (N := P + Q) P h]
  rfl

/-- `#Y = D(Q)`。 -/
theorem card_YIdx (N Q : ℕ) (h : Q ≤ 2 * N) : Fintype.card (YIdx N Q) = SCL.D Q := by
  rw [Fintype.card_subtype, SCL.D_eq_stateCount (N := N) Q h]
  rfl

/-- `z ≤ x` なら `D_N(z) ≤ D(⌊x⌋₊)`（`⌊x⌋₊ ≤ 2N`）。 -/
theorem stateCount_le_D (N : ℕ) (z : ℤ) (x : ℝ) (hz : (z : ℝ) ≤ x) (hx : ⌊x⌋₊ ≤ 2 * N) :
    stateCount (N := N) z ≤ SCL.D ⌊x⌋₊ := by
  have h1 : (z : ℝ) < ((⌊x⌋₊ : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Nat.lt_floor_add_one x]
  have h2 : z < (⌊x⌋₊ : ℤ) + 1 := by exact_mod_cast h1
  rw [SCL.D_eq_stateCount (N := N) _ hx]
  exact stateCount_mono (by omega)

end FiniteDecomp

/-! ## 新しい部分：極限（原典 170–174 行のパラメータ選び） -/

section Limit
open Filter Topology

/-- `P_n = ⌊2 (n t / c)²⌋₊`（2 倍のエネルギーの上界、`H = (nt/c)²`）。 -/
noncomputable def Pn (t : ℝ) (n : ℕ) : ℕ := ⌊2 * ((n : ℝ) * t / SCL.c) ^ 2⌋₊

/-- `s_n = ⌊δ n² / c²⌋`。 -/
noncomputable def sn (δ : ℝ) (n : ℕ) : ℤ := ⌊δ * (n : ℝ) ^ 2 / SCL.c ^ 2⌋

/-- 打ち切り `N_n`。 -/
noncomputable def Nn (t u δ : ℝ) (n : ℕ) : ℕ :=
  Pn t n + 2 * Pn t n * (Pn t n + Pn u n + 1) + (sn δ n).natAbs + Pn u n + 2

/-- `E + H + s`。 -/
noncomputable def yP (t u δ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * u / SCL.c) ^ 2 + ((n : ℝ) * t / SCL.c) ^ 2 + (sn δ n : ℝ)

/-- `E + H - s`。 -/
noncomputable def yM (t u δ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * u / SCL.c) ^ 2 + ((n : ℝ) * t / SCL.c) ^ 2 - (sn δ n : ℝ)

/-- `a_n`（`P_n ≥ 1` なら `#X = D(H) - 1`、そうでなければ 1）。 -/
noncomputable def aS (t u : ℝ) (n : ℕ) : ℕ :=
  if 1 ≤ Pn t n then Fintype.card (XIdx (Pn t n) (Pn u n)) else 1

/-- `b_n`（`P_n ≥ 1` なら `#Y = D(E)`、そうでなければ 1）。 -/
noncomputable def bS (t u δ : ℝ) (n : ℕ) : ℕ :=
  if 1 ≤ Pn t n then Fintype.card (YIdx (Nn t u δ n) (Pn u n)) else 1

/-- `r₊_n = (P_n+1)³ D(⌊2(E+H+s)⌋₊)`。 -/
noncomputable def rPS (t u δ : ℝ) (n : ℕ) : ℕ := (Pn t n + 1) ^ 3 * SCL.D ⌊2 * yP t u δ n⌋₊

/-- `r₋_n = (P_n+1)³ D(⌊2(E+H-s)⌋₊)`。 -/
noncomputable def rMS (t u δ : ℝ) (n : ℕ) : ℕ := (Pn t n + 1) ^ 3 * SCL.D ⌊2 * yM t u δ n⌋₊

theorem Pn_le (t : ℝ) (n : ℕ) : (Pn t n : ℝ) ≤ 2 * ((n : ℝ) * t / SCL.c) ^ 2 :=
  Nat.floor_le (by positivity)

theorem Pn_lt (t : ℝ) (n : ℕ) : 2 * ((n : ℝ) * t / SCL.c) ^ 2 < Pn t n + 1 :=
  Nat.lt_floor_add_one _

theorem floor_yP_le (t u δ : ℝ) (n : ℕ) : ⌊2 * yP t u δ n⌋₊ ≤ 2 * Nn t u δ n := by
  apply Nat.floor_le_of_le
  have h1 := Pn_lt t n
  have h2 := Pn_lt u n
  have h3 : ((sn δ n : ℤ) : ℝ) ≤ ((sn δ n).natAbs : ℝ) := by
    have h : ((sn δ n : ℤ) : ℝ) ≤ (((sn δ n).natAbs : ℤ) : ℝ) := Int.cast_le.mpr Int.le_natAbs
    rwa [Int.cast_natCast] at h
  have h4 : (0 : ℝ) ≤ (2 * Pn t n * (Pn t n + Pn u n + 1) : ℕ) := Nat.cast_nonneg _
  unfold yP Nn
  push_cast at h4 ⊢
  linarith

theorem floor_yM_le (t u δ : ℝ) (n : ℕ) : ⌊2 * yM t u δ n⌋₊ ≤ 2 * Nn t u δ n := by
  apply Nat.floor_le_of_le
  have h1 := Pn_lt t n
  have h2 := Pn_lt u n
  have h3 : -((sn δ n : ℤ) : ℝ) ≤ ((sn δ n).natAbs : ℝ) := by
    have := Int.le_natAbs (a := -sn δ n); rw [Int.natAbs_neg] at this
    have h : ((-sn δ n : ℤ) : ℝ) ≤ (((sn δ n).natAbs : ℤ) : ℝ) := Int.cast_le.mpr this
    rwa [Int.cast_natCast, Int.cast_neg] at h
  have h4 : (0 : ℝ) ≤ (2 * Pn t n * (Pn t n + Pn u n + 1) : ℕ) := Nat.cast_nonneg _
  unfold yM Nn
  push_cast at h4 ⊢
  linarith

/-- 各 `n` での分解。 -/
theorem crossDecomp_n (K : Type*) [Field K] (t u δ : ℝ) (n : ℕ) :
    CrossDecomp K (aS t u n) (bS t u δ n) (rPS t u δ n) (rMS t u δ n) := by
  have hDP := SCL.one_le_D ⌊2 * yP t u δ n⌋₊
  have hDM := SCL.one_le_D ⌊2 * yM t u δ n⌋₊
  have hpow : 1 ≤ (Pn t n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  unfold aS bS
  split_ifs with hP
  · have hN : (Pn t n : ℤ) + 2 * Pn t n * (Pn t n + Pn u n + 1) + |sn δ n| < Nn t u δ n := by
      unfold Nn; push_cast; linarith
    refine (crossDecomp_finite K (Pn t n) (Pn u n) (sn δ n) (Nn t u δ n) hN).mono ?_ ?_
    · have hz := stateCount_le_D (Nn t u δ n) ((Pn u n : ℤ) + Pn t n + 2 * sn δ n) (2 * yP t u δ n)
        (by have := Pn_le t n; have := Pn_le u n; unfold yP; push_cast; linarith) (floor_yP_le t u δ n)
      unfold rPS
      calc _ = (Pn t n + 1) ^ 3 * stateCount (N := Nn t u δ n) ((Pn u n : ℤ) + Pn t n + 2 * sn δ n) := by
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ hz
    · have hz := stateCount_le_D (Nn t u δ n) ((Pn u n : ℤ) + Pn t n - 2 * sn δ n) (2 * yM t u δ n)
        (by have := Pn_le t n; have := Pn_le u n; unfold yM; push_cast; linarith) (floor_yM_le t u δ n)
      unfold rMS
      calc _ = (Pn t n + 1) ^ 3 * stateCount (N := Nn t u δ n) ((Pn u n : ℤ) + Pn t n - 2 * sn δ n) := by
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ hz
  · exact crossDecomp_one.mono (by unfold rPS; nlinarith) (by unfold rMS; nlinarith)

/-- 多項式の因子：`3 log₂ (P_n + 1) / n → 0`。 -/
theorem tendsto_logb_Pn (t : ℝ) :
    Tendsto (fun n : ℕ => 3 * Real.logb 2 ((Pn t n : ℝ) + 1) / n) atTop (𝓝 0) := by
  set κ : ℝ := 2 * (t / SCL.c) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hlog1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr fun n => ?_
    simp
  have hU : Tendsto (fun n : ℕ => 3 / Real.log 2 *
      (Real.log (κ + 1) / n + 2 * (Real.log ((n : ℝ) + 1) / n))) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (Real.log (κ + 1))).add
      (hlog1.const_mul 2)).const_mul (3 / Real.log 2)
    rw [show (3 / Real.log 2 * (0 + 2 * 0) : ℝ) = 0 by ring] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards with n
    have h1 : (1 : ℝ) ≤ (Pn t n : ℝ) + 1 := by
      have := (Nat.cast_nonneg (Pn t n) : (0 : ℝ) ≤ _); linarith
    have := Real.logb_nonneg one_lt_two h1
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hP := Pn_le t n
    have hle : (Pn t n : ℝ) + 1 ≤ (κ + 1) * ((n : ℝ) + 1) ^ 2 := by
      have e : 2 * ((n : ℝ) * t / SCL.c) ^ 2 = κ * (n : ℝ) ^ 2 := by rw [hκ]; ring
      nlinarith [mul_nonneg hκ0 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1), sq_nonneg (n : ℝ)]
    have hlog : Real.log ((Pn t n : ℝ) + 1) ≤ Real.log (κ + 1) + 2 * Real.log ((n : ℝ) + 1) := by
      have := Real.log_le_log (by positivity) hle
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    have e1 : 3 * Real.logb 2 ((Pn t n : ℝ) + 1) / n =
        3 / Real.log 2 / n * Real.log ((Pn t n : ℝ) + 1) := by
      rw [Real.logb]; ring
    have e2 : 3 / Real.log 2 * (Real.log (κ + 1) / n + 2 * (Real.log ((n : ℝ) + 1) / n)) =
        3 / Real.log 2 / n * (Real.log (κ + 1) + 2 * Real.log ((n : ℝ) + 1)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hlog (by have := Real.log_pos one_lt_two; positivity)

/-- **ずらした交差（1 つの `(t, u, δ)`、`|δ| < t² + u²`、どの体でも）**。 -/
theorem shiftedAt (K : Type*) [Field K] {t u δ : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hδ : |δ| < t ^ 2 + u ^ 2) : ShiftedAt K t u δ := by
  obtain ⟨sa, sb, sp, sm⟩ := SCL.source_parameters ht hu hδ
  obtain ⟨hδ1, hδ2⟩ := abs_lt.mp hδ
  have hc := SCL.c_pos
  have hPev : ∀ᶠ n : ℕ in atTop, 1 ≤ Pn t n := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) * t / SCL.c) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos ht hc)).congr fun n => by ring
    have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * t / SCL.c) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp h0).const_mul_atTop two_pos
    filter_upwards [h1.eventually_ge_atTop 1] with n hn
    unfold Pn
    exact (Nat.one_le_floor_iff _).mpr hn
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  refine ⟨aS t u, bS t u δ, rPS t u δ, rMS t u δ, fun n => ⟨?_, ?_, ?_, ?_⟩, crossDecomp_n K t u δ,
    ?_, ?_, ?_, ?_⟩
  · unfold aS
    split_ifs with hP
    · exact Fintype.card_pos_iff.mpr ⟨⟨{⟨0, by omega⟩}, Finset.singleton_ne_empty _,
        by simp [e2]; exact_mod_cast hP⟩⟩
    · exact le_rfl
  · unfold bS
    split_ifs
    · exact Fintype.card_pos_iff.mpr ⟨⟨∅, by simp [e2]⟩⟩
    · exact le_rfl
  · unfold rPS
    nlinarith [SCL.one_le_D ⌊2 * yP t u δ n⌋₊, Nat.one_le_pow 3 (Pn t n + 1) (Nat.succ_pos _)]
  · unfold rMS
    nlinarith [SCL.one_le_D ⌊2 * yM t u δ n⌋₊, Nat.one_le_pow 3 (Pn t n + 1) (Nat.succ_pos _)]
  · refine sa.congr' ?_
    filter_upwards [hPev] with n hn
    unfold aS
    rw [if_pos hn, card_XIdx _ _ (by omega), Nat.cast_sub (SCL.one_le_D _), Nat.cast_one,
      SCL.srcD_eq (by positivity)]
    rfl
  · refine sb.congr' ?_
    filter_upwards [hPev] with n hn
    unfold bS
    rw [if_pos hn, card_YIdx _ _ (by unfold Nn; generalize 2 * Pn t n * (Pn t n + Pn u n + 1) = w; omega),
      SCL.srcD_eq (by positivity)]
    rfl
  · intro ε hε
    have hsum := sp.add (tendsto_logb_Pn t)
    rw [add_zero] at hsum
    have hk : 0 < (u ^ 2 + t ^ 2 + δ) / SCL.c ^ 2 := div_pos (by linarith) (by positivity)
    have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ((u ^ 2 + t ^ 2 + δ) / SCL.c ^ 2) + -1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (hsq.atTop_mul_const hk)
    filter_upwards [hsum.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      hy.eventually_ge_atTop 0, eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hyP : 0 ≤ yP t u δ n := by
      unfold yP sn
      have := Int.sub_one_lt_floor (δ * (n : ℝ) ^ 2 / SCL.c ^ 2)
      have e : ((n : ℝ) * u / SCL.c) ^ 2 + ((n : ℝ) * t / SCL.c) ^ 2 + δ * (n : ℝ) ^ 2 / SCL.c ^ 2 - 1 =
          (n : ℝ) ^ 2 * ((u ^ 2 + t ^ 2 + δ) / SCL.c ^ 2) + -1 := by ring
      linarith
    have hD : (SCL.D ⌊2 * yP t u δ n⌋₊ : ℝ) = SCL.srcD (yP t u δ n) := by rw [SCL.srcD_eq hyP]
    have hD0 : (SCL.D ⌊2 * yP t u δ n⌋₊ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := SCL.one_le_D ⌊2 * yP t u δ n⌋₊; omega)
    have hlog : Real.logb 2 (rPS t u δ n : ℝ) =
        3 * Real.logb 2 ((Pn t n : ℝ) + 1) + Real.logb 2 (SCL.srcD (yP t u δ n) : ℝ) := by
      unfold rPS
      push_cast
      rw [Real.logb_mul (by positivity) hD0, Real.logb_pow, hD]
      norm_num
    have h1' : Real.logb 2 (SCL.srcD (yP t u δ n) : ℝ) / n + 3 * Real.logb 2 ((Pn t n : ℝ) + 1) / n <
        Real.sqrt (t ^ 2 + u ^ 2 + δ) + ε := h1
    rw [← add_div, div_lt_iff₀ hn'] at h1'
    rw [hlog]
    linarith
  · intro ε hε
    have hsum := sm.add (tendsto_logb_Pn t)
    rw [add_zero] at hsum
    have hk : 0 < (u ^ 2 + t ^ 2 - δ) / SCL.c ^ 2 := div_pos (by linarith) (by positivity)
    filter_upwards [hsum.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      eventually_gt_atTop 0] with n h1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hyM : 0 ≤ yM t u δ n := by
      unfold yM sn
      have := Int.floor_le (δ * (n : ℝ) ^ 2 / SCL.c ^ 2)
      have h0 : 0 ≤ (n : ℝ) ^ 2 * ((u ^ 2 + t ^ 2 - δ) / SCL.c ^ 2) := mul_nonneg (sq_nonneg _) hk.le
      have e : ((n : ℝ) * u / SCL.c) ^ 2 + ((n : ℝ) * t / SCL.c) ^ 2 - δ * (n : ℝ) ^ 2 / SCL.c ^ 2 =
          (n : ℝ) ^ 2 * ((u ^ 2 + t ^ 2 - δ) / SCL.c ^ 2) := by ring
      linarith
    have hD : (SCL.D ⌊2 * yM t u δ n⌋₊ : ℝ) = SCL.srcD (yM t u δ n) := by rw [SCL.srcD_eq hyM]
    have hD0 : (SCL.D ⌊2 * yM t u δ n⌋₊ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := SCL.one_le_D ⌊2 * yM t u δ n⌋₊; omega)
    have hlog : Real.logb 2 (rMS t u δ n : ℝ) =
        3 * Real.logb 2 ((Pn t n : ℝ) + 1) + Real.logb 2 (SCL.srcD (yM t u δ n) : ℝ) := by
      unfold rMS
      push_cast
      rw [Real.logb_mul (by positivity) hD0, Real.logb_pow, hD]
      norm_num
    have h1' : Real.logb 2 (SCL.srcD (yM t u δ n) : ℝ) / n + 3 * Real.logb 2 ((Pn t n : ℝ) + 1) / n <
        Real.sqrt (t ^ 2 + u ^ 2 - δ) + ε := h1
    rw [← add_div, div_lt_iff₀ hn'] at h1'
    rw [hlog]
    linarith

/-- **ずらした交差（全範囲、どの体でも）**：`ShiftedCrossing K` の実体。 -/
theorem shiftedCrossing (K : Type*) [Field K] : ShiftedCrossing K :=
  fun _ _ _ ht hu h1 h2 => shiftedAt K ht hu (abs_lt.mpr ⟨h1, h2⟩)

/-- **ずらした交差（中身のある範囲 `-2tu < δ < 2tu`、どの体でも）**：`ShiftedCrossingCore K` の実体。 -/
theorem shiftedCrossingCore (K : Type*) [Field K] : ShiftedCrossingCore K :=
  (shiftedCrossing K).core

end Limit


end Fermi

/-! # 結び：分解の列の存在（`Fermi.shiftedCrossingCore`）と `crossing_of_shiftedCore` をつなぐ -/

/-- `Fermi` の側に写した `ShiftedCrossingCore` は、こちらの定義と同じ式。 -/
theorem shiftedCrossingCore_final (K : Type*) [Field K] : ShiftedCrossingCore K := by
  intro t u δ ht hu h1 h2
  obtain ⟨a, b, rP, rM, h0, hD, ha, hb, hP, hM⟩ := Fermi.shiftedCrossingCore K t u δ ht hu h1 h2
  exact ⟨a, b, rP, rM, h0, fun n => hD n, ha, hb, hP, hM⟩

/-- **どの spectral point の線の距離も、交差の 8 点の不等式を満たす**（者が互いに異なる場合）。
原典に無い限定：`CrossingDistinct`（6 者ずつが互いに異なる）。 -/
theorem spectral_crossing {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) : CrossingDistinct P.d :=
  crossing_of_shiftedCore (shiftedCrossingCore_final K) P

/-! # 重なりの解消：者の複製（計画書 PLAN_CROSSING.md §1 の comapPoint の道を、合流した延長の繰り返しで実現） -/

/-! ## 写し（元：TensorGeodesic.lean。定義・証明は一字も変えず写した） -/

def inclMatL (n m : J → ℕ) (j : J) : Matrix (Fin (n j + m j)) (Fin (n j)) K :=
  fun x k => if (x : ℕ) = k then 1 else 0

def inclMatR (n m : J → ℕ) (j : J) : Matrix (Fin (n j + m j)) (Fin (m j)) K :=
  fun x k => if (x : ℕ) = n j + k then 1 else 0

theorem padL_restricts {n : J → ℕ} (T : Tensor K n) (m : J → ℕ) : Restricts (padL T m) T := by
  refine ⟨inclMatL n m, fun i' => ?_⟩
  unfold padL
  split_ifs with h
  · rw [Fintype.sum_eq_single (fun j => ⟨i' j, h j⟩)]
    · simp [inclMatL]
    · intro i hi
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      have : (i' j : ℕ) ≠ i j := fun e => hj (Fin.ext e.symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclMatL, this]), zero_mul]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    have : (i' j : ℕ) ≠ i j := by have := (i j).2; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclMatL, this]), zero_mul]

theorem padR_restricts (n : J → ℕ) {m : J → ℕ} (S : Tensor K m) : Restricts (padR n S) S := by
  refine ⟨inclMatR n m, fun i' => ?_⟩
  unfold padR
  split_ifs with h
  · rw [Fintype.sum_eq_single (fun j => (⟨(i' j : ℕ) - n j, by
        have h1 : (i' j : ℕ) < n j + m j := (i' j).2; have := h j; omega⟩ : Fin (m j)))]
    · have : ∀ j, (i' j : ℕ) = n j + ((i' j : ℕ) - n j) := fun j => by have := h j; omega
      rw [Finset.prod_eq_one (fun j _ => by simp only [inclMatR]; exact if_pos (this j)), one_mul]
    · intro i hi
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      have : (i' j : ℕ) ≠ n j + i j := fun e => hj (Fin.ext (by simp; omega))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclMatR, this]), zero_mul]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    have : (i' j : ℕ) ≠ n j + i j := by omega
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclMatR, this]), zero_mul]

/-- 添字の付け替え（局所写像 `e j`、単射でなくてよい）による制限。 -/
theorem restricts_of_comp {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (e : ∀ j, Fin (n' j) → Fin (n j)) (h : ∀ i', T' i' = T (fun j => e j (i' j))) :
    Restricts T' T := by
  refine ⟨fun j x k => if e j x = k then 1 else 0, fun i' => ?_⟩
  rw [Fintype.sum_eq_single (fun j => e j (i' j))]
  · simp [h]
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj]), zero_mul]


/-- 階数 1 のテンソル `c · ⊗ⱼ v j` は単位テンソルの制限（係数は当事者 `j₀` に載せる）。 -/
theorem rankOne_restricts_unit (j₀ : J) {n : J → ℕ} (c : K) (v : ∀ j, Fin (n j) → K) :
    Restricts (fun i : ∀ j, Fin (n j) => c * ∏ j, v j (i j)) (unitT K) := by
  refine ⟨fun j a _ => (if j = j₀ then c else 1) * v j a, fun i' => ?_⟩
  rw [Fintype.sum_unique]
  simp only [unitT, mul_one, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, if_true]

/-- 成分 `i₀` が 1 のテンソルからは単位テンソルが制限で得られる（`J` が空でもよい）。 -/
theorem unit_restricts_of_entry {n : J → ℕ} (T : Tensor K n) (i₀ : ∀ j, Fin (n j))
    (h : T i₀ = 1) : Restricts (unitT K) T := by
  refine ⟨fun j _ k => if k = i₀ j then 1 else 0, fun i' => ?_⟩
  rw [Fintype.sum_eq_single i₀]
  · simp [unitT, h]
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]


/-! ### 新規：新しい者を古い者 `x` に合流させる -/

theorem diagShape_single_of_eq {x j : J} (h : j = x) (N : ℕ) : diagShape {x} N j = N := by
  subst h; simp [diagShape]

theorem diagShape_single_ne {x j : J} (h : j ≠ x) (N : ℕ) : diagShape {x} N j = 1 := by
  simp [diagShape, h]

/-- 合流後の形：当事者 `j` は古い脚 `n' (some j)` と、`j = x` のときだけ新しい者の脚 `n' none` を持つ。 -/
abbrev mshape (x : J) (n' : Option J → ℕ) : J → ℕ :=
  fun j => n' (some j) * diagShape {x} (n' none) j

/-- 合流後の添字から `Option J` 上の添字への対応。 -/
def mergeIdx (x : J) (n' : Option J → ℕ) (i : ∀ j, Fin (mshape x n' j)) : ∀ o, Fin (n' o)
  | none => Fin.cast (diagShape_single_of_eq rfl _) (finProdFinEquiv.symm (i x)).2
  | some j => (finProdFinEquiv.symm (i j)).1

/-- `mergeIdx` の逆。 -/
def unmergeIdx (x : J) (n' : Option J → ℕ) (k : ∀ o, Fin (n' o)) : ∀ j, Fin (mshape x n' j) :=
  fun j => finProdFinEquiv (k (some j),
    if h : j = x then Fin.cast (diagShape_single_of_eq h _).symm (k none)
    else ⟨0, by rw [diagShape_single_ne h]; omega⟩)

def mergeEquiv (x : J) (n' : Option J → ℕ) : (∀ j, Fin (mshape x n' j)) ≃ (∀ o, Fin (n' o)) where
  toFun := mergeIdx x n'
  invFun := unmergeIdx x n'
  left_inv i := by
    funext j
    apply finProdFinEquiv.symm.injective
    simp only [unmergeIdx, Equiv.symm_apply_apply]
    refine Prod.ext rfl ?_
    by_cases h : j = x
    · subst h
      apply Fin.ext
      simp [mergeIdx]
    · simp only [dif_neg h]
      apply Fin.ext
      have := lt_of_lt_of_eq (finProdFinEquiv.symm (i j)).2.2 (diagShape_single_ne h _)
      show 0 = _
      omega
  right_inv k := by
    funext o
    cases o with
    | none => apply Fin.ext; simp [mergeIdx, unmergeIdx]
    | some j => simp [mergeIdx, unmergeIdx]

/-- 合流：新しい者 `none` の脚を古い者 `x` の脚に束ねる（係数の配列は変えない）。 -/
def merge (x : J) {n' : Option J → ℕ} (T' : Tensor K n') : Tensor K (mshape x n') :=
  fun i => T' (mergeIdx x n' i)

/-- 制限は合流で保たれる（`x` では `A (some x)` と `A none` のクロネッカー積）。 -/
theorem restricts_merge (x : J) {n' m' : Option J → ℕ} {T' : Tensor K n'} {S' : Tensor K m'}
    (h : Restricts T' S') : Restricts (merge x T') (merge x S') := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j a b => A (some j) (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
      (if hj : j = x then A none (Fin.cast (diagShape_single_of_eq hj _) (finProdFinEquiv.symm a).2)
        (Fin.cast (diagShape_single_of_eq hj _) (finProdFinEquiv.symm b).2) else 1), fun i' => ?_⟩
  have hprod : ∀ b : ∀ j, Fin (mshape x m' j),
      (∏ j, (A (some j) (finProdFinEquiv.symm (i' j)).1 (finProdFinEquiv.symm (b j)).1 *
        (if hj : j = x then
          A none (Fin.cast (diagShape_single_of_eq hj _) (finProdFinEquiv.symm (i' j)).2)
            (Fin.cast (diagShape_single_of_eq hj _) (finProdFinEquiv.symm (b j)).2) else 1)))
      = ∏ o, A o (mergeIdx x n' i' o) (mergeIdx x m' b o) := by
    intro b
    rw [Finset.prod_mul_distrib, Fintype.prod_option, Finset.prod_dite_eq',
      if_pos (Finset.mem_univ x), mul_comm]
    rfl
  calc merge x T' i' = ∑ k, (∏ o, A o (mergeIdx x n' i' o) (k o)) * S' k := hA _
    _ = ∑ b, (∏ o, A o (mergeIdx x n' i' o) (mergeIdx x m' b o)) * S' (mergeIdx x m' b) :=
        ((mergeEquiv x m').sum_comp (fun k => (∏ o, A o (mergeIdx x n' i' o) (k o)) * S' k)).symm
    _ = _ := Finset.sum_congr rfl fun b _ => by rw [← hprod b]; rfl

/-- 当事者ごとの添字の全単射による付け替えは、両向きの制限。 -/
theorem restricts_of_equiv' {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (e : ∀ j, Fin (n' j) ≃ Fin (n j)) (h : ∀ i', T' i' = T (fun j => e j (i' j))) :
    Restricts T' T ∧ Restricts T T' :=
  ⟨restricts_of_comp T' T (fun j => e j) h,
   restricts_of_comp T T' (fun j => (e j).symm) (fun i => by rw [h]; simp)⟩

theorem F_eq_of_equiv' (P : SpectralPoint K J) {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (e : ∀ j, Fin (n' j) ≃ Fin (n j)) (h : ∀ i', T' i' = T (fun j => e j (i' j))) :
    P.F T' = P.F T :=
  le_antisymm (P.mono _ _ (restricts_of_equiv' T' T e h).1)
    (P.mono _ _ (restricts_of_equiv' T' T e h).2)

/-! ### 合流と積 -/

/-- 新しい者の脚の積の分解（`j = x` で `Fin (N*M) ≃ Fin N × Fin M`、それ以外は `Fin 1`）。 -/
def wMul (x : J) (N M : ℕ) (j : J) :
    Fin (diagShape {x} (N * M) j) ≃ Fin (diagShape {x} N j) × Fin (diagShape {x} M j) :=
  if h : j = x then
    (finCongr (diagShape_single_of_eq h (N * M))).trans (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (finCongr (diagShape_single_of_eq h N).symm)
        (finCongr (diagShape_single_of_eq h M).symm)))
  else
    (finCongr (diagShape_single_ne h (N * M))).trans ((Equiv.prodUnique (Fin 1) (Fin 1)).symm.trans
      (Equiv.prodCongr (finCongr (diagShape_single_ne h N).symm)
        (finCongr (diagShape_single_ne h M).symm)))

def mulIdxEquiv (x : J) (n' m' : Option J → ℕ) (j : J) :
    Fin (mshape x (fun o => n' o * m' o) j) ≃ Fin (mshape x n' j * mshape x m' j) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr finProdFinEquiv.symm (wMul x (n' none) (m' none) j)).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans
        ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv)))

theorem merge_tprod_apply (x : J) {n' m' : Option J → ℕ} (T' : Tensor K n') (S' : Tensor K m')
    (i : ∀ j, Fin (mshape x (fun o => n' o * m' o) j)) :
    merge x (tprod T' S') i =
      tprod (merge x T') (merge x S') (fun j => mulIdxEquiv x n' m' j (i j)) := by
  simp only [merge, tprod]
  congr 1
  · congr 1
    funext o
    cases o with
    | none =>
      apply Fin.ext
      simp only [mergeIdx, mulIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodProdProdComm_apply, Equiv.symm_apply_apply]
      simp [wMul]
    | some j =>
      simp only [mergeIdx, mulIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodProdProdComm_apply, Equiv.symm_apply_apply]
  · congr 1
    funext o
    cases o with
    | none =>
      apply Fin.ext
      simp only [mergeIdx, mulIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodProdProdComm_apply, Equiv.symm_apply_apply]
      simp [wMul]
    | some j =>
      simp only [mergeIdx, mulIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodProdProdComm_apply, Equiv.symm_apply_apply]

theorem F_merge_tprod (P : SpectralPoint K J) (x : J) {n' m' : Option J → ℕ} (T' : Tensor K n')
    (S' : Tensor K m') : P.F (merge x (tprod T' S')) = P.F (merge x T') * P.F (merge x S') := by
  rw [F_eq_of_equiv' P _ _ (mulIdxEquiv x n' m') (merge_tprod_apply x T' S'), P.mul]

/-! ### 合流と直和 -/

def wL (x : J) (N M : ℕ) (j : J) : Fin (diagShape {x} N j) → Fin (diagShape {x} (N + M) j) :=
  if h : j = x then fun w => Fin.cast (diagShape_single_of_eq h (N + M)).symm
      (Fin.castAdd M (Fin.cast (diagShape_single_of_eq h N) w))
  else fun _ => ⟨0, by rw [diagShape_single_ne h]; omega⟩

def wR (x : J) (N M : ℕ) (j : J) : Fin (diagShape {x} M j) → Fin (diagShape {x} (N + M) j) :=
  if h : j = x then fun w => Fin.cast (diagShape_single_of_eq h (N + M)).symm
      (Fin.natAdd N (Fin.cast (diagShape_single_of_eq h M) w))
  else fun _ => ⟨0, by rw [diagShape_single_ne h]; omega⟩

theorem wL_self (x : J) (N M : ℕ) (w : Fin (diagShape {x} N x)) : (wL x N M x w : ℕ) = w := by
  simp [wL]

theorem wR_self (x : J) (N M : ℕ) (w : Fin (diagShape {x} M x)) :
    (wR x N M x w : ℕ) = N + w := by
  simp [wR]

/-- 直和の合流への埋め込み（左の塊は左へ、右の塊は右へ）。 -/
def addIdx (x : J) (n' m' : Option J → ℕ) (j : J) (z : Fin (mshape x n' j + mshape x m' j)) :
    Fin (mshape x (fun o => n' o + m' o) j) :=
  if h : (z : ℕ) < mshape x n' j then
    finProdFinEquiv
      (Fin.castAdd (m' (some j)) (finProdFinEquiv.symm (⟨z, h⟩ : Fin (mshape x n' j))).1,
       wL x (n' none) (m' none) j (finProdFinEquiv.symm (⟨z, h⟩ : Fin (mshape x n' j))).2)
  else
    finProdFinEquiv
      (Fin.natAdd (n' (some j)) (finProdFinEquiv.symm (⟨z - mshape x n' j,
        Nat.sub_lt_left_of_lt_add (not_lt.mp h) z.2⟩ : Fin (mshape x m' j))).1,
       wR x (n' none) (m' none) j (finProdFinEquiv.symm (⟨z - mshape x n' j,
        Nat.sub_lt_left_of_lt_add (not_lt.mp h) z.2⟩ : Fin (mshape x m' j))).2)

theorem addIdx_symm_L (x : J) (n' m' : Option J → ℕ) (j : J)
    (z : Fin (mshape x n' j + mshape x m' j)) (h : (z : ℕ) < mshape x n' j) :
    finProdFinEquiv.symm (addIdx x n' m' j z) =
      (Fin.castAdd (m' (some j)) (finProdFinEquiv.symm (⟨z, h⟩ : Fin (mshape x n' j))).1,
       wL x (n' none) (m' none) j (finProdFinEquiv.symm (⟨z, h⟩ : Fin (mshape x n' j))).2) := by
  rw [addIdx, dif_pos h, Equiv.symm_apply_apply]

theorem addIdx_symm_R (x : J) (n' m' : Option J → ℕ) (j : J)
    (z : Fin (mshape x n' j + mshape x m' j)) (h : mshape x n' j ≤ (z : ℕ)) :
    finProdFinEquiv.symm (addIdx x n' m' j z) =
      (Fin.natAdd (n' (some j)) (finProdFinEquiv.symm (⟨z - mshape x n' j,
        Nat.sub_lt_left_of_lt_add h z.2⟩ : Fin (mshape x m' j))).1,
       wR x (n' none) (m' none) j (finProdFinEquiv.symm (⟨z - mshape x n' j,
        Nat.sub_lt_left_of_lt_add h z.2⟩ : Fin (mshape x m' j))).2) := by
  rw [addIdx, dif_neg (not_lt.mpr h), Equiv.symm_apply_apply]

theorem addCoord_some_L (x : J) (n' m' : Option J → ℕ)
    (z : ∀ j, Fin (mshape x n' j + mshape x m' j)) (j : J) (h : (z j : ℕ) < mshape x n' j) :
    (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) (some j) : ℕ) =
      ((finProdFinEquiv.symm (⟨z j, h⟩ : Fin (mshape x n' j))).1 : ℕ) := by
  show ((finProdFinEquiv.symm (addIdx x n' m' j (z j))).1 : ℕ) = _
  simp only [addIdx_symm_L x n' m' j (z j) h, Fin.coe_castAdd]

theorem addCoord_none_L (x : J) (n' m' : Option J → ℕ)
    (z : ∀ j, Fin (mshape x n' j + mshape x m' j)) (h : (z x : ℕ) < mshape x n' x) :
    (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) none : ℕ) =
      ((finProdFinEquiv.symm (⟨z x, h⟩ : Fin (mshape x n' x))).2 : ℕ) := by
  show ((finProdFinEquiv.symm (addIdx x n' m' x (z x))).2 : ℕ) = _
  simp only [addIdx_symm_L x n' m' x (z x) h, wL_self]

theorem addCoord_some_R (x : J) (n' m' : Option J → ℕ)
    (z : ∀ j, Fin (mshape x n' j + mshape x m' j)) (j : J) (h : mshape x n' j ≤ (z j : ℕ)) :
    (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) (some j) : ℕ) =
      n' (some j) + ((finProdFinEquiv.symm (⟨z j - mshape x n' j,
        Nat.sub_lt_left_of_lt_add h (z j).2⟩ : Fin (mshape x m' j))).1 : ℕ) := by
  show ((finProdFinEquiv.symm (addIdx x n' m' j (z j))).1 : ℕ) = _
  simp only [addIdx_symm_R x n' m' j (z j) h, Fin.coe_natAdd]

theorem addCoord_none_R (x : J) (n' m' : Option J → ℕ)
    (z : ∀ j, Fin (mshape x n' j + mshape x m' j)) (h : mshape x n' x ≤ (z x : ℕ)) :
    (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) none : ℕ) =
      n' none + ((finProdFinEquiv.symm (⟨z x - mshape x n' x,
        Nat.sub_lt_left_of_lt_add h (z x).2⟩ : Fin (mshape x m' x))).2 : ℕ) := by
  show ((finProdFinEquiv.symm (addIdx x n' m' x (z x))).2 : ℕ) = _
  simp only [addIdx_symm_R x n' m' x (z x) h, wR_self]

/-- 合流したものの直和は、直和の合流の制限（局所的な包含）。 -/
theorem dsum_merge_restricts (x : J) {n' m' : Option J → ℕ} (T' : Tensor K n') (S' : Tensor K m') :
    Restricts (dsum (merge x T') (merge x S')) (merge x (dsum T' S')) := by
  refine restricts_of_comp _ _ (addIdx x n' m') (fun z => ?_)
  show dsum (merge x T') (merge x S') z =
    dsum T' S' (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)))
  set c := mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) with hc
  by_cases hL : ∀ j, (z j : ℕ) < mshape x n' j
  · have hlt : ∀ o, (c o : ℕ) < n' o := by
      intro o
      cases o with
      | none =>
        rw [hc, addCoord_none_L x n' m' z (hL x)]
        exact lt_of_lt_of_eq (finProdFinEquiv.symm (⟨z x, hL x⟩ : Fin (mshape x n' x))).2.2
          (diagShape_single_of_eq rfl _)
      | some j =>
        rw [hc, addCoord_some_L x n' m' z j (hL j)]
        exact (finProdFinEquiv.symm _).1.2
    simp only [dsum, dif_pos hL, dif_pos hlt]
    show T' (mergeIdx x n' _) = T' _
    congr 1
    funext o
    apply Fin.ext
    cases o with
    | none => show _ = (c none : ℕ); rw [hc, addCoord_none_L x n' m' z (hL x)]; rfl
    | some j => show _ = (c (some j) : ℕ); rw [hc, addCoord_some_L x n' m' z j (hL j)]; rfl
  · by_cases hR : ∀ j, mshape x n' j ≤ (z j : ℕ)
    · have hnlt : ¬ ∀ o, (c o : ℕ) < n' o := fun h => by
        have := h (some x)
        rw [hc, addCoord_some_R x n' m' z x (hR x)] at this
        omega
      have hge : ∀ o, n' o ≤ (c o : ℕ) := by
        intro o
        cases o with
        | none => rw [hc, addCoord_none_R x n' m' z (hR x)]; exact Nat.le_add_right _ _
        | some j => rw [hc, addCoord_some_R x n' m' z j (hR j)]; exact Nat.le_add_right _ _
      simp only [dsum, dif_neg hL, dif_pos hR, dif_neg hnlt, dif_pos hge]
      show S' (mergeIdx x m' _) = S' _
      congr 1
      funext o
      apply Fin.ext
      cases o with
      | none =>
        show _ = (c none : ℕ) - n' none
        rw [hc, addCoord_none_R x n' m' z (hR x), Nat.add_sub_cancel_left]; rfl
      | some j =>
        show _ = (c (some j) : ℕ) - n' (some j)
        rw [hc, addCoord_some_R x n' m' z j (hR j), Nat.add_sub_cancel_left]; rfl
    · obtain ⟨j1, hj1⟩ := not_forall.mp hL
      obtain ⟨j2, hj2⟩ := not_forall.mp hR
      have h1 : ¬ ∀ o, (c o : ℕ) < n' o := fun h => by
        have := h (some j1)
        rw [hc, addCoord_some_R x n' m' z j1 (not_lt.mp hj1)] at this
        omega
      have h2 : ¬ ∀ o, n' o ≤ (c o : ℕ) := fun h => by
        have := h (some j2)
        rw [hc, addCoord_some_L x n' m' z j2 (not_le.mp hj2)] at this
        have := (finProdFinEquiv.symm (⟨z j2, not_le.mp hj2⟩ : Fin (mshape x n' j2))).1.2
        omega
      simp only [dsum, dif_neg hL, dif_neg hR, dif_neg h1, dif_neg h2]

theorem F_merge_dsum (P : SpectralPoint K J) (x : J) {n' m' : Option J → ℕ} (T' : Tensor K n')
    (S' : Tensor K m') : P.F (merge x (dsum T' S')) = P.F (merge x T') + P.F (merge x S') := by
  apply le_antisymm
  · rw [dsum_eq_pad]
    exact (P.F_add_le (merge x (padL T' m')) (merge x (padR n' S'))).trans
      (add_le_add (P.mono _ _ (restricts_merge x (padL_restricts T' m')))
        (P.mono _ _ (restricts_merge x (padR_restricts n' S'))))
  · rw [← P.add]
    exact P.mono _ _ (dsum_merge_restricts x T' S')

theorem F_merge_unit (P : SpectralPoint K J) (x : J) :
    P.F (merge x (unitT K (J := Option J))) = 1 := by
  apply le_antisymm
  · have h := P.mono _ _ (restricts_of_comp (merge x (unitT K (J := Option J))) (unitT K (J := J))
      (fun _ _ => ⟨0, Nat.one_pos⟩) (fun _ => rfl))
    rwa [P.unit] at h
  · have h := P.mono _ _ (unit_restricts_of_entry (merge x (unitT K (J := Option J)))
      (fun j => ⟨0, by simp [diagShape]⟩) rfl)
    rwa [P.unit] at h

/-- 新規の構成：`T' ↦ P(merge x T')` は `Option J` 上の spectral point（新しい者を `x` に置く）。 -/
noncomputable def mergePoint (P : SpectralPoint K J) (x : J) : SpectralPoint K (Option J) where
  F T' := P.F (merge x T')
  nonneg T' := P.nonneg _
  mono T' S' h := P.mono _ _ (restricts_merge x h)
  mul T' S' := F_merge_tprod P x T' S'
  add T' S' := F_merge_dsum P x T' S'
  unit := F_merge_unit P x
  zero n' := P.zero _

/-! ### 新しい点の距離 -/

/-- 脚が `x` にしかないテンソルは単位テンソルの制限（階数 1）。 -/
def localVec (x : J) {n : J → ℕ} (hn : ∀ j, j ≠ x → n j = 1) (T : Tensor K n) (j : J)
    (a : Fin (n j)) : K :=
  if h : j = x then
    T (fun j' => if h' : j' = x then Fin.cast (by rw [h', h]) a
      else ⟨0, by rw [hn j' h']; omega⟩)
  else 1

theorem restricts_unit_of_local (x : J) {n : J → ℕ} (hn : ∀ j, j ≠ x → n j = 1)
    (T : Tensor K n) : Restricts T (unitT K) := by
  have key : T = fun i => (1 : K) * ∏ j, localVec x hn T j (i j) := by
    funext i
    rw [one_mul, Finset.prod_eq_single x (fun j _ hj => by simp [localVec, hj])
      (fun h => absurd (Finset.mem_univ x) h)]
    unfold localVec
    rw [dif_pos rfl]
    congr 1
    funext j'
    by_cases h' : j' = x
    · subst h'; simp
    · rw [dif_neg h']
      apply Fin.ext
      have := lt_of_lt_of_eq (i j').2 (hn j' h')
      show (i j' : ℕ) = 0
      omega
  rw [key]
  exact rankOne_restricts_unit x 1 _

theorem pair_cond_iff {α β : Type*} [DecidableEq α] (a b : α) (f : α → β) :
    (∀ u ∈ ({a, b} : Finset α), ∀ v ∈ ({a, b} : Finset α), f u = f v) ↔ f a = f b := by
  constructor
  · intro h; exact h a (by simp) b (by simp)
  · intro h u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl

theorem diagShape_pos {α : Type*} [DecidableEq α] (S : Finset α) {q : ℕ} (hq : 1 ≤ q) (a : α) :
    0 < diagShape S q a := by
  unfold diagShape; split_ifs <;> omega

/-- 新しい者と `x` の間の線は、合流すると `x` だけの脚になり、値は 1。 -/
theorem F_merge_diag_self (P : SpectralPoint K J) (x : J) {q : ℕ} (hq : 1 ≤ q) :
    P.F (merge x (diag K ({some x, none} : Finset (Option J)) q)) = 1 := by
  apply le_antisymm
  · have h := P.mono _ _ (restricts_unit_of_local x (fun j hj => by simp [diagShape, hj])
      (merge x (diag K ({some x, none} : Finset (Option J)) q)))
    rwa [P.unit] at h
  · have h := P.mono _ _ (unit_restricts_of_entry
      (merge x (diag K ({some x, none} : Finset (Option J)) q))
      (fun j => ⟨0, Nat.mul_pos (diagShape_pos _ hq _) (diagShape_pos _ (diagShape_pos _ hq _) _)⟩)
      (by
        simp only [merge, diag]
        refine if_pos ?_
        intro a _ b _
        cases a <;> cases b <;>
          simp [mergeIdx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]))
    rwa [P.unit] at h

theorem mshape_diag_other {z w : J} (hzw : z ≠ w) (q : ℕ) (j : J) :
    mshape z (diagShape ({none, some w} : Finset (Option J)) q) j =
      diagShape ({z, w} : Finset J) q j := by
  by_cases h1 : j = z
  · subst h1; simp [mshape, diagShape, hzw]
  · by_cases h2 : j = w
    · subst h2; simp [mshape, diagShape, h1]
    · simp [mshape, diagShape, h1, h2]

theorem merge_diag_other_apply {z w : J} (hzw : z ≠ w) (q : ℕ)
    (i : ∀ j, Fin (mshape z (diagShape ({none, some w} : Finset (Option J)) q) j)) :
    merge z (diag K ({none, some w} : Finset (Option J)) q) i =
      diag K ({z, w} : Finset J) q (fun j => finCongr (mshape_diag_other hzw q j) (i j)) := by
  have hz : (mergeIdx z _ i none : ℕ) = (i z : ℕ) := by
    show ((finProdFinEquiv.symm (i z)).2 : ℕ) = _
    rw [finProdFinEquiv_symm_apply, Fin.coe_modNat]
    apply Nat.mod_eq_of_lt
    have h2 : diagShape ({none, some w} : Finset (Option J)) q (some z) = 1 := by
      simp [mshape, diagShape, hzw]
    exact lt_of_lt_of_eq (i z).2 (by simp only [mshape, h2, one_mul])
  have hw : (mergeIdx z _ i (some w) : ℕ) = (i w : ℕ) := by
    show ((finProdFinEquiv.symm (i w)).1 : ℕ) = _
    rw [finProdFinEquiv_symm_apply, Fin.coe_divNat]
    have h2 : diagShape ({z} : Finset J) (diagShape ({none, some w} : Finset (Option J)) q none) w
        = 1 := by simp [diagShape, Ne.symm hzw]
    exact (congrArg (fun d => (i w : ℕ) / d) h2).trans (Nat.div_one _)
  have e1 : (∀ u ∈ ({none, some w} : Finset (Option J)), ∀ v ∈ ({none, some w} : Finset (Option J)),
      ((mergeIdx z _ i u : Fin _) : ℕ) = (mergeIdx z _ i v : ℕ)) ↔ (i z : ℕ) = (i w : ℕ) := by
    rw [pair_cond_iff none (some w) (fun u => ((mergeIdx z _ i u : Fin _) : ℕ)), hz, hw]
  have e2 : (∀ u ∈ ({z, w} : Finset J), ∀ v ∈ ({z, w} : Finset J),
      ((finCongr (mshape_diag_other hzw q u) (i u) : Fin _) : ℕ) =
        ((finCongr (mshape_diag_other hzw q v) (i v) : Fin _) : ℕ)) ↔ (i z : ℕ) = (i w : ℕ) := by
    rw [pair_cond_iff z w (fun u => ((finCongr (mshape_diag_other hzw q u) (i u) : Fin _) : ℕ))]
    simp
  simp only [merge, diag]
  by_cases h : (i z : ℕ) = (i w : ℕ)
  · rw [if_pos (e1.mpr h), if_pos (e2.mpr h)]
  · rw [if_neg (mt e1.mp h), if_neg (mt e2.mp h)]

/-- 新しい者と他の当事者 `w` の線は、合流すると `z` と `w` の線。 -/
theorem F_merge_diag_other (P : SpectralPoint K J) {z w : J} (hzw : z ≠ w) (q : ℕ) :
    P.F (merge z (diag K ({none, some w} : Finset (Option J)) q)) =
      P.F (diag K ({z, w} : Finset J) q) :=
  F_eq_of_equiv' P _ _ (fun j => finCongr (mshape_diag_other hzw q j)) (merge_diag_other_apply hzw q)

theorem d_comm' (P : SpectralPoint K J) (a b : J) : P.d a b = P.d b a := by
  unfold SpectralPoint.d wire
  rw [Finset.pair_comm]

theorem mergePoint_d_new_self (P : SpectralPoint K J) (x : J) :
    (mergePoint P x).d (some x) none = 0 := by
  show Real.logb 2 (P.F (merge x (diag K ({some x, none} : Finset (Option J)) 2))) = 0
  rw [F_merge_diag_self P x one_le_two, Real.logb_one]

theorem mergePoint_d_self_new (P : SpectralPoint K J) (x : J) :
    (mergePoint P x).d none (some x) = 0 := by
  show Real.logb 2 (P.F (merge x (diag K ({none, some x} : Finset (Option J)) 2))) = 0
  rw [Finset.pair_comm, F_merge_diag_self P x one_le_two, Real.logb_one]

theorem mergePoint_d_new_other (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    (mergePoint P x).d none (some y) = P.d x y := by
  show Real.logb 2 (P.F (merge x (diag K ({none, some y} : Finset (Option J)) 2))) =
    Real.logb 2 (P.F (diag K ({x, y} : Finset J) 2))
  rw [F_merge_diag_other P hxy 2]

theorem mergePoint_d_other_new (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    (mergePoint P x).d (some y) none = P.d x y := by
  show Real.logb 2 (P.F (merge x (diag K ({some y, none} : Finset (Option J)) 2))) =
    Real.logb 2 (P.F (diag K ({x, y} : Finset J) 2))
  rw [Finset.pair_comm, F_merge_diag_other P hxy 2]

/-! ### 新規：合流した延長の、古い者どうしの距離と自分自身との距離 -/

namespace SpectralPoint

/-- 自分自身との距離は 0（`wire X X` は `X` だけの脚を持ち、値は単位テンソルと同じ大きさ）。 -/
theorem d_self (P : SpectralPoint K J) (X : J) : P.d X X = 0 := by
  have h1 : P.F (wire K X X 2) ≤ 1 := by
    have h := P.mono _ _ (restricts_unit_of_local X (fun j hj => by simp [diagShape, hj])
      (wire K X X 2))
    rwa [P.unit] at h
  have h2 := P.F_wire_ge_one (K := K) X X one_le_two
  unfold d
  rw [le_antisymm h1 h2, Real.logb_one]

end SpectralPoint

theorem mshape_diag_some (x a b : J) (q : ℕ) (j : J) :
    mshape x (diagShape ({some a, some b} : Finset (Option J)) q) j =
      diagShape ({a, b} : Finset J) q j := by
  simp [mshape, diagShape]

theorem merge_diag_some_apply (x a b : J) (q : ℕ)
    (i : ∀ j, Fin (mshape x (diagShape ({some a, some b} : Finset (Option J)) q) j)) :
    merge x (diag K ({some a, some b} : Finset (Option J)) q) i =
      diag K ({a, b} : Finset J) q (fun j => finCongr (mshape_diag_some x a b q j) (i j)) := by
  have hv : ∀ j, (mergeIdx x _ i (some j) : ℕ) = (i j : ℕ) := by
    intro j
    show ((finProdFinEquiv.symm (i j)).1 : ℕ) = _
    rw [finProdFinEquiv_symm_apply, Fin.coe_divNat]
    have h2 : diagShape ({x} : Finset J)
        (diagShape ({some a, some b} : Finset (Option J)) q none) j = 1 := by
      simp [diagShape]
    exact (congrArg (fun d => (i j : ℕ) / d) h2).trans (Nat.div_one _)
  have e1 : (∀ u ∈ ({some a, some b} : Finset (Option J)),
      ∀ v ∈ ({some a, some b} : Finset (Option J)),
      ((mergeIdx x _ i u : Fin _) : ℕ) = (mergeIdx x _ i v : ℕ)) ↔ (i a : ℕ) = (i b : ℕ) := by
    rw [pair_cond_iff (some a) (some b) (fun u => ((mergeIdx x _ i u : Fin _) : ℕ)), hv, hv]
  have e2 : (∀ u ∈ ({a, b} : Finset J), ∀ v ∈ ({a, b} : Finset J),
      ((finCongr (mshape_diag_some x a b q u) (i u) : Fin _) : ℕ) =
        ((finCongr (mshape_diag_some x a b q v) (i v) : Fin _) : ℕ)) ↔ (i a : ℕ) = (i b : ℕ) := by
    rw [pair_cond_iff a b (fun u => ((finCongr (mshape_diag_some x a b q u) (i u) : Fin _) : ℕ))]
    simp
  simp only [merge, diag]
  by_cases h : (i a : ℕ) = (i b : ℕ)
  · rw [if_pos (e1.mpr h), if_pos (e2.mpr h)]
  · rw [if_neg (mt e1.mp h), if_neg (mt e2.mp h)]

/-- 合流した延長でも、古い者どうしの距離は変わらない（`a = b` でもよい）。 -/
theorem mergePoint_d_some (P : SpectralPoint K J) (x a b : J) :
    (mergePoint P x).d (some a) (some b) = P.d a b := by
  show Real.logb 2 (P.F (merge x (diag K ({some a, some b} : Finset (Option J)) 2))) =
    Real.logb 2 (P.F (diag K ({a, b} : Finset J) 2))
  rw [F_eq_of_equiv' P _ _ (fun j => finCongr (mshape_diag_some x a b 2 j))
    (merge_diag_some_apply x a b 2)]

/-- 新しい者と古い者 `y` の距離は `d(x, y)`（`y = x` でもよい）。 -/
theorem mergePoint_d_none_some (P : SpectralPoint K J) (x y : J) :
    (mergePoint P x).d none (some y) = P.d x y := by
  by_cases h : x = y
  · subst h; rw [mergePoint_d_self_new, P.d_self]
  · exact mergePoint_d_new_other P h

/-! ### 新規：者の複製（重なった者を、距離を変えずに互いに異なる者へ分ける） -/

universe uJ in
/-- 者の複製：`J` の上の spectral point `P` と者の列 `v : Fin n → J` に対し、合流した延長を
`n` 回重ねて、互いに異なる者の列 `g : Fin n → J'` を作る。`g` どうし、`g` と古い者（`φ` の像）、
古い者どうしの距離は、元の `v` と `J` の距離と一致する。
原典に無い限定（備考）：延長の型は `Option` の `n` 重ね（同じ宇宙 `Type uJ` の中）で、
存在の形で述べた（型そのものは命題の外に出していない）。 -/
theorem exists_separated (n : ℕ) :
    ∀ {J : Type uJ} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) (v : Fin n → J),
    ∃ (J' : Type uJ) (_ : Fintype J') (_ : DecidableEq J') (P' : SpectralPoint K J')
      (φ : J → J') (g : Fin n → J'), Function.Injective g ∧
      (∀ a b, P'.d (φ a) (φ b) = P.d a b) ∧ (∀ i b, P'.d (g i) (φ b) = P.d (v i) b) ∧
      (∀ i k, P'.d (g i) (g k) = P.d (v i) (v k)) := by
  induction n with
  | zero =>
    intro J _ _ P v
    exact ⟨J, inferInstance, inferInstance, P, id, Fin.elim0, fun i => Fin.elim0 i,
      fun _ _ => rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro J _ _ P v
    obtain ⟨J', hF, hD, P', φ, g, hg, h1, h2, h3⟩ := ih P (fun i => v i.succ)
    have Dss : ∀ a b : J', (mergePoint P' (φ (v 0))).d (some a) (some b) = P'.d a b :=
      mergePoint_d_some P' (φ (v 0))
    have Dns : ∀ y : J', (mergePoint P' (φ (v 0))).d none (some y) = P'.d (φ (v 0)) y :=
      mergePoint_d_none_some P' (φ (v 0))
    have Dsn : ∀ y : J', (mergePoint P' (φ (v 0))).d (some y) none = P'.d y (φ (v 0)) :=
      fun y => by rw [SpectralPoint.d_comm, Dns, P'.d_comm]
    refine ⟨Option J', inferInstance, inferInstance, mergePoint P' (φ (v 0)), fun a => some (φ a),
      Fin.cons none (fun i => some (g i)), ?_, ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      exact ⟨by simp, fun a b h => hg (Option.some_injective _ h)⟩
    · intro a b; rw [Dss, h1]
    · intro i b
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [Fin.cons_zero, Dns, h1]
      · rw [Fin.cons_succ, Dss, h2]
    · intro i k
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · rw [Fin.cons_zero, SpectralPoint.d_self, P.d_self]
      · rw [Fin.cons_zero, Fin.cons_succ, Dns, P'.d_comm, h2, P.d_comm]
      · rw [Fin.cons_zero, Fin.cons_succ, Dsn, h2]
      · rw [Fin.cons_succ, Fin.cons_succ, Dss, h3]

/-! ### 新規：者の重なりを許す交差の不等式 -/

universe uJ in
/-- 重なりの解消：互いに異なる者についての交差の不等式（`CrossingDistinct`）がすべての
spectral point で成り立てば、重なりを許す交差の不等式（`Crossing`）も成り立つ。
8 者を `exists_separated` で互いに異なる複製に分け、複製の上で `CrossingDistinct` を使う
（複製どうしの距離は元の者の距離と一致し、同じ者の複製どうしは距離 0）。 -/
theorem crossing_all_of_distinct
    (hsc : ∀ {J : Type uJ} [Fintype J] [DecidableEq J] (P : SpectralPoint K J), CrossingDistinct P.d)
    {J : Type uJ} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) : Crossing P.d := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ :=
    exists_separated 8 P ![Xp, Xm, Yp, Ym, p, q, p', q']
  have n1 : [g 0, g 1, g 2, g 3, g 4, g 5].Nodup :=
    List.Nodup.map hg (show ([0, 1, 2, 3, 4, 5] : List (Fin 8)).Nodup by decide)
  have n2 : [g 0, g 1, g 2, g 3, g 6, g 7].Nodup :=
    List.Nodup.map hg (show ([0, 1, 2, 3, 6, 7] : List (Fin 8)).Nodup by decide)
  have key := hsc P' (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) t u δ n1 n2 ht hu h1 h2
  simp only [h3] at key
  exact key

/-- **どの spectral point の線の距離も、交差の 8 点の不等式を満たす（者の重なりを許す、制限なし）**。
`spectral_crossing`（互いに異なる者）と `crossing_all_of_distinct`（者の複製による重なりの解消）から。 -/
theorem spectral_crossing_all {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) : Crossing P.d :=
  crossing_all_of_distinct (fun P => spectral_crossing P) P

end DIMENTION.CrossingFinal
