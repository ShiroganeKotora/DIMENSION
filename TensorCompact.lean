import Mathlib

/-!
# スペクトル点の空間のコンパクト性（PLAN_CURVATURE.md の D）

原典: Euclidean geometry in the asymptotic spectrum of tensors, `prices.tex` 31 行付近
（スペクトル点の全体がコンパクトであること）・205 行付近（整数の上界によるコンパクト凸集合）。
文面は写していない。

前半は `TensorExtend.lean` からの写し（元：TensorExtend.lean、定義・証明とも変更なし。
ただし `wire_join`・`diag_tree`・`d_triangle`・`delta_triple_le_tree` とその補題は不要なので写していない）。
後半（`section Compact` 以降）が新規。

新規部分の主な結果:
* `SpectralPoint.nonempty_J` : スペクトル点があれば `J` は空でない（`J` が空だと `dsum T S` の値が
  `T` と同じになり、加法性と単調性が両立しない）。
* `SpectralPoint.F_le_card` : `P.F T ≤ ∏ j, n j`（成分の個数）。
* `SpectralPoint.F_diag_le` : `P.F (diag K S q) ≤ q`。`d_le_one`・`delta_le_one`・`d_nonneg`・`delta_nonneg`。
* `isClosed_specSet` : スペクトル点の条件は各点収束で閉じている。
* `isCompact_range_eval` : `P ↦ (σ ↦ P.F σ.2)` の像は `(Σ n, Tensor K n) → ℝ`（積位相）の中でコンパクト。
* `isCompact_range_dδ` : `P ↦ ((a, b) ↦ P.d a b, S ↦ P.δ S)` の像は `(J × J → ℝ) × (Finset J → ℝ)` でコンパクト。
* `range_eval_nonempty` : 切断ランクの点（写し `cutRankPoint`）により像は空でない。

原典にない限定（備考）:
* コンパクト性は「全ての形 `n` とテンソル `T` を `Σ n : J → ℕ, Tensor K n` で束ねた添字集合上の
  実数値関数の空間（積位相）」の中での像として述べる。`SpectralPoint` 自体には位相を入れていない。
* 写しの備考（元：TensorExtend.lean）: `dsum` が原典の直和と同じ意味になるのは `J` が空でないとき。
  `cutRankPoint` は自明でない切断に限る。`range_eval_nonempty` はそのような切断の存在を仮定する。
-/

namespace DIMENTION.TensorCompact

set_option linter.unusedSectionVars false

open Finset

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

theorem delta_mono {S' S : Finset J} (hsub : S' ⊆ S) (hS' : S'.Nonempty) : P.δ S' ≤ P.δ S :=
  Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one hS' one_le_two))
    (P.mono _ _ (diag_restricts_sub hsub hS' 2))

theorem delta_pair (a b : J) : P.δ {a, b} = P.d a b := rfl


theorem diam_le_delta {S : Finset J} {a b : J} (ha : a ∈ S) (hb : b ∈ S) :
    P.d a b ≤ P.δ S := by
  rw [← delta_pair]
  exact P.delta_mono (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    ⟨a, by simp⟩


end SpectralPoint

/-! 以下も写し（元：TensorExtend.lean） -/

section RankLemmas

variable {m n ι : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem rank_ge_of_mul_eq_one [Fintype ι] [DecidableEq ι] (A : Matrix m n K)
    (L : Matrix ι m K) (R : Matrix n ι K) (h : L * A * R = 1) : Fintype.card ι ≤ A.rank := by
  have h1 := Matrix.rank_mul_le_left (L * A) R
  have h2 := Matrix.rank_mul_le_right L A
  rw [h, Matrix.rank_one] at h1
  omega

theorem rank_le_of_eq_mul [Fintype ι] (A : Matrix m n K) (U : Matrix m ι K) (V : Matrix ι n K)
    (h : A = U * V) : A.rank ≤ Fintype.card ι := by
  rw [h]; exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

theorem exists_rank_normal (A : Matrix m n K) :
    ∃ (r : ℕ) (U : Matrix m (Fin r) K) (V : Matrix (Fin r) n K) (L : Matrix (Fin r) m K)
      (R : Matrix n (Fin r) K), r = A.rank ∧ A = U * V ∧ L * A * R = 1 := by
  set W := LinearMap.range A.mulVecLin
  have hW : Module.finrank K W = A.rank := rfl
  let b := Module.finBasisOfFinrankEq K W hW
  let u : (Fin A.rank → K) →ₗ[K] (m → K) := W.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let v : (n → K) →ₗ[K] (Fin A.rank → K) := b.equivFun.toLinearMap ∘ₗ A.mulVecLin.rangeRestrict
  have huv : A.mulVecLin = u ∘ₗ v := by
    refine LinearMap.ext fun x => ?_
    simp [u, v]
  have hu : LinearMap.ker u = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun x y hxy => b.equivFun.symm.injective (Subtype.ext hxy)
  have hv : LinearMap.range v = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun y => ?_
    obtain ⟨x, hx⟩ := A.mulVecLin.surjective_rangeRestrict (b.equivFun.symm y)
    refine ⟨x, ?_⟩
    change b.equivFun (A.mulVecLin.rangeRestrict x) = y
    rw [hx]; exact b.equivFun.apply_symm_apply y
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective u hu
  obtain ⟨h, hh⟩ := LinearMap.exists_rightInverse_of_surjective v hv
  have hA : A = LinearMap.toMatrix' u * LinearMap.toMatrix' v := by
    rw [← LinearMap.toMatrix'_comp, ← huv, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  refine ⟨A.rank, LinearMap.toMatrix' u, LinearMap.toMatrix' v, LinearMap.toMatrix' g,
    LinearMap.toMatrix' h, rfl, hA, ?_⟩
  have e : LinearMap.toMatrix' g * A * LinearMap.toMatrix' h = LinearMap.toMatrix' g *
      (LinearMap.toMatrix' u * LinearMap.toMatrix' v) * LinearMap.toMatrix' h := by rw [← hA]
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (LinearMap.toMatrix' g),
    ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hg, hh, LinearMap.toMatrix'_id,
    Matrix.one_mul]

theorem rank_kronecker {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    (A : Matrix m n K) (B : Matrix m' n' K) :
    (Matrix.kroneckerMap (· * ·) A B).rank = A.rank * B.rank := by
  obtain ⟨r, U, V, L, R, hr, hA, hA'⟩ := exists_rank_normal A
  obtain ⟨s, U', V', L', R', hs, hB, hB'⟩ := exists_rank_normal B
  rw [← hr, ← hs]
  apply le_antisymm
  · have := rank_le_of_eq_mul (Matrix.kroneckerMap (· * ·) A B) (Matrix.kroneckerMap (· * ·) U U')
      (Matrix.kroneckerMap (· * ·) V V') (by rw [← Matrix.mul_kronecker_mul, ← hA, ← hB])
    simpa using this
  · have := rank_ge_of_mul_eq_one (Matrix.kroneckerMap (· * ·) A B)
      (Matrix.kroneckerMap (· * ·) L L') (Matrix.kroneckerMap (· * ·) R R')
      (by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA', hB',
        Matrix.one_kronecker_one])
    simpa using this

theorem rank_add_le' (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  obtain ⟨r, U, V, L, R, hr, hA, -⟩ := exists_rank_normal A
  obtain ⟨s, U', V', L', R', hs, hB, -⟩ := exists_rank_normal B
  have := rank_le_of_eq_mul (A + B) (Matrix.fromCols U U') (Matrix.fromRows V V')
    (by rw [Matrix.fromCols_mul_fromRows, ← hA, ← hB])
  simpa [hr, hs] using this

theorem rank_fromBlocks_ge {m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂] [DecidableEq m₂]
    [DecidableEq n₂] (A : Matrix m n K) (D : Matrix m₂ n₂ K) :
    A.rank + D.rank ≤ (Matrix.fromBlocks A 0 0 D).rank := by
  obtain ⟨r, U, V, L, R, hr, -, hA'⟩ := exists_rank_normal A
  obtain ⟨s, U', V', L', R', hs, -, hD'⟩ := exists_rank_normal D
  have := rank_ge_of_mul_eq_one (Matrix.fromBlocks A 0 0 D) (Matrix.fromBlocks L 0 0 L')
    (Matrix.fromBlocks R 0 0 R') (by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hA', hD', Matrix.fromBlocks_one])
  simpa [hr, hs] using this

end RankLemmas

section CutRank

/-- 切断 `C` に沿った平坦化: 行は `C` の当事者の添字、列は補集合の当事者の添字。 -/
def flatten (C : Finset J) {n : J → ℕ} (T : Tensor K n) :
    Matrix (∀ j : {j // j ∈ C}, Fin (n j)) (∀ j : {j // j ∉ C}, Fin (n j)) K :=
  fun r c => T ((Equiv.piEquivPiSubtypeProd (· ∈ C) (fun j => Fin (n j))).symm (r, c))

/-- 切断 `C` に沿った平坦化の階数。 -/
noncomputable def cutRank (C : Finset J) {n : J → ℕ} (T : Tensor K n) : ℕ := (flatten C T).rank

omit [Fintype J] in
@[simp] theorem split_symm_pos {C : Finset J} {β : J → Type*} (r : ∀ j : {j // j ∈ C}, β j)
    (c : ∀ j : {j // j ∉ C}, β j) (j : {j // j ∈ C}) :
    (Equiv.piEquivPiSubtypeProd (· ∈ C) β).symm (r, c) j = r j := by
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, j.2]

omit [Fintype J] in
@[simp] theorem split_symm_neg {C : Finset J} {β : J → Type*} (r : ∀ j : {j // j ∈ C}, β j)
    (c : ∀ j : {j // j ∉ C}, β j) (j : {j // j ∉ C}) :
    (Equiv.piEquivPiSubtypeProd (· ∈ C) β).symm (r, c) j = c j := by
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, j.2]

def leftMat (C : Finset J) {n' n : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K) :
    Matrix (∀ j : {j // j ∈ C}, Fin (n' j)) (∀ j : {j // j ∈ C}, Fin (n j)) K :=
  Matrix.of fun r' r => ∏ j, A j.1 (r' j) (r j)

def rightMat (C : Finset J) {n' n : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K) :
    Matrix (∀ j : {j // j ∉ C}, Fin (n j)) (∀ j : {j // j ∉ C}, Fin (n' j)) K :=
  Matrix.of fun c c' => ∏ j, A j.1 (c' j) (c j)

theorem prod_split (C : Finset J) (f : J → K) :
    ∏ j, f j = (∏ j : {j // j ∈ C}, f j) * ∏ j : {j // j ∉ C}, f j :=
  by convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ C) f).symm

theorem flatten_of_restricts (C : Finset J) {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K)
    (hA : ∀ i', T' i' = ∑ i, (∏ j, A j (i' j) (i j)) * T i) :
    flatten C T' = leftMat C A * flatten C T * rightMat C A := by
  ext r' c'
  simp only [flatten, hA, Matrix.mul_apply, leftMat, rightMat, Matrix.of_apply]
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ C) (fun j => Fin (n j))).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  rw [prod_split C]
  simp only [split_symm_pos, split_symm_neg]
  ring

theorem cutRank_mono (C : Finset J) {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) : cutRank C T' ≤ cutRank C T := by
  obtain ⟨A, hA⟩ := h
  unfold cutRank
  rw [flatten_of_restricts C A hA]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem cutRank_zero (C : Finset J) (n : J → ℕ) : cutRank C (0 : Tensor K n) = 0 := by
  unfold cutRank
  have : flatten C (0 : Tensor K n) = 0 := by ext r c; rfl
  rw [this, Matrix.rank_zero]

theorem cutRank_unit (C : Finset J) : cutRank C (unitT K (J := J)) = 1 := by
  unfold cutRank
  apply le_antisymm
  · refine (Matrix.rank_le_card_width _).trans ?_
    simp
  · have := rank_ge_of_mul_eq_one (flatten C (unitT K (J := J)))
      (Matrix.of fun (_ : Fin 1) _ => (1 : K)) (Matrix.of fun _ (_ : Fin 1) => (1 : K)) (by
        ext x y
        simp [Matrix.mul_apply, flatten, unitT, Matrix.one_apply, Subsingleton.elim x y])
    simpa using this

def prodSplit {ι : Type*} (n m : ι → ℕ) :
    (∀ j, Fin (n j * m j)) ≃ (∀ j, Fin (n j)) × (∀ j, Fin (m j)) where
  toFun r := (fun j => (finProdFinEquiv.symm (r j)).1, fun j => (finProdFinEquiv.symm (r j)).2)
  invFun p := fun j => finProdFinEquiv (p.1 j, p.2 j)
  left_inv r := by funext j; exact finProdFinEquiv.apply_symm_apply (r j)
  right_inv p := by ext j <;> simp

theorem flatten_tprod (C : Finset J) {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    flatten C (tprod T S) = (Matrix.kroneckerMap (· * ·) (flatten C T) (flatten C S)).submatrix
      (prodSplit (fun j : {j // j ∈ C} => n j) (fun j => m j))
      (prodSplit (fun j : {j // j ∉ C} => n j) (fun j => m j)) := by
  ext r c
  simp only [flatten, tprod, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, prodSplit,
    Equiv.coe_fn_mk]
  congr 1 <;> congr 1 <;> funext j <;> by_cases hj : j ∈ C <;>
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]

theorem cutRank_tprod (C : Finset J) {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    cutRank C (tprod T S) = cutRank C T * cutRank C S := by
  unfold cutRank
  rw [flatten_tprod, Matrix.rank_submatrix, rank_kronecker]

end CutRank

section DirectSumRank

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

theorem cutRank_dsum_le (C : Finset J) [Nonempty J] {n m : J → ℕ} (T : Tensor K n)
    (S : Tensor K m) : cutRank C (dsum T S) ≤ cutRank C T + cutRank C S := by
  have e : flatten C (dsum T S) = flatten C (padL T m) + flatten C (padR n S) := by
    rw [dsum_eq_pad]; rfl
  unfold cutRank
  rw [e]
  exact (rank_add_le' _ _).trans (add_le_add (cutRank_mono C (padL_restricts T m))
    (cutRank_mono C (padR_restricts n S)))

theorem cutRank_dsum_ge (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) {n m : J → ℕ}
    (T : Tensor K n) (S : Tensor K m) : cutRank C T + cutRank C S ≤ cutRank C (dsum T S) := by
  obtain ⟨j₀, hj₀⟩ := hC
  obtain ⟨j₁, hj₁⟩ := hC'
  let f : (∀ j : {j // j ∈ C}, Fin (n j)) ⊕ (∀ j : {j // j ∈ C}, Fin (m j)) →
      ∀ j : {j // j ∈ C}, Fin (n j + m j) :=
    Sum.elim (fun r j => Fin.castAdd (m j) (r j)) (fun r j => Fin.natAdd (n j) (r j))
  let g : (∀ j : {j // j ∉ C}, Fin (n j)) ⊕ (∀ j : {j // j ∉ C}, Fin (m j)) →
      ∀ j : {j // j ∉ C}, Fin (n j + m j) :=
    Sum.elim (fun r j => Fin.castAdd (m j) (r j)) (fun r j => Fin.natAdd (n j) (r j))
  have hsub : (flatten C (dsum T S)).submatrix f g =
      Matrix.fromBlocks (flatten C T) 0 0 (flatten C S) := by
    ext (r | r) (c | c)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, flatten, dsum, f, g,
        Sum.elim_inl]
      rw [dif_pos (by
        intro j; by_cases hj : j ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj])]
      congr 1; funext j; apply Fin.ext
      by_cases hj : j ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, flatten, dsum, f, g,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
      rw [dif_neg (by
        intro h; have := h j₁; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₁] at this; try exact absurd this (not_le.mpr (Fin.is_lt _))),
        dif_neg (by
        intro h; have := h j₀; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₀] at this; try exact absurd this (not_le.mpr (Fin.is_lt _)))]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, flatten, dsum, f, g,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
      rw [dif_neg (by
        intro h; have := h j₀; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₀] at this; try exact absurd this (not_le.mpr (Fin.is_lt _))),
        dif_neg (by
        intro h; have := h j₁; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₁] at this; try exact absurd this (not_le.mpr (Fin.is_lt _)))]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, flatten, dsum, f, g,
        Sum.elim_inr]
      rw [dif_neg (by
        intro h; have := h j₀; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₀] at this; try exact absurd this (not_le.mpr (Fin.is_lt _))),
        dif_pos (by
        intro j; by_cases hj : j ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj])]
      congr 1; funext j; apply Fin.ext
      by_cases hj : j ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  unfold cutRank
  calc cutRank C T + cutRank C S ≤ (Matrix.fromBlocks (flatten C T) 0 0 (flatten C S)).rank :=
        rank_fromBlocks_ge _ _
    _ = ((flatten C (dsum T S)).submatrix f g).rank := by rw [hsub]
    _ ≤ (flatten C (dsum T S)).rank := Matrix.rank_submatrix_le _ _ _

/-- 自明でない切断では、切断階数は直和で加法的。 -/
theorem cutRank_dsum (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) {n m : J → ℕ}
    (T : Tensor K n) (S : Tensor K m) : cutRank C (dsum T S) = cutRank C T + cutRank C S := by
  haveI : Nonempty J := ⟨hC.choose⟩
  exact le_antisymm (cutRank_dsum_le C T S) (cutRank_dsum_ge C hC hC' T S)

end DirectSumRank

variable (K) in
/-- 切断階数のスペクトル点。備考: 原典にない限定として、切断 `C` は自明でない（`C` も補集合も空でない）。 -/
noncomputable def cutRankPoint (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) :
    SpectralPoint K J where
  F := fun {_} T => (cutRank C T : ℝ)
  nonneg := fun _ => Nat.cast_nonneg _
  mono := fun _ _ h => by exact_mod_cast cutRank_mono C h
  mul := fun T S => by rw [cutRank_tprod]; push_cast; ring
  add := fun T S => by rw [cutRank_dsum C hC hC']; push_cast; ring
  unit := by rw [cutRank_unit]; simp
  zero := fun n => by rw [cutRank_zero]; simp


/-! ## 新規：上界・閉性・コンパクト性 -/

section Bound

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

/-- 同じ形の二つのテンソルの和は、その直和の制限（`J` が空でないとき）。 -/
def foldMat (n : J → ℕ) (j : J) : Matrix (Fin (n j)) (Fin (n j + n j)) K :=
  fun x k => (if (k : ℕ) = x then 1 else 0) + (if (k : ℕ) = n j + x then 1 else 0)

theorem restricts_add_dsum [Nonempty J] {n : J → ℕ} (T S : Tensor K n) :
    Restricts (T + S) (dsum T S) := by
  refine ⟨foldMat n, fun i' => ?_⟩
  rw [dsum_eq_pad]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_eq_single (fun j => Fin.castAdd (n j) (i' j))]
    · have hlt : ∀ j, ((Fin.castAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) < n j :=
        fun j => by simp
      rw [Finset.prod_eq_one (fun j _ => by
        have := (i' j).2
        have h0 : n j ≠ 0 := by omega
        simp [foldMat, h0])]
      simp only [padL, one_mul]
      rw [dif_pos hlt]
      rfl
    · intro i hi
      by_cases h : ∀ j, (i j : ℕ) < n j
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have h1 : (i j : ℕ) ≠ i' j := fun e => hj (Fin.ext (by simpa using e))
        have h2 : (i j : ℕ) ≠ n j + i' j := by have := h j; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [foldMat, h1, h2]), zero_mul]
      · simp only [padL]; rw [dif_neg h, mul_zero]
  · rw [Fintype.sum_eq_single (fun j => Fin.natAdd (n j) (i' j))]
    · have hle : ∀ j, n j ≤ ((Fin.natAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) :=
        fun j => by simp
      rw [Finset.prod_eq_one (fun j _ => by
        have := (i' j).2
        have h0 : n j ≠ 0 := by omega
        simp [foldMat, h0, add_comm])]
      simp only [padR, one_mul]
      rw [dif_pos hle]
      congr 1; funext j; apply Fin.ext; simp
    · intro i hi
      by_cases h : ∀ j, n j ≤ (i j : ℕ)
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have h1 : (i j : ℕ) ≠ n j + i' j := fun e => hj (Fin.ext (by simp; omega))
        have h2 : (i j : ℕ) ≠ i' j := by have := h j; have := (i' j).2; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [foldMat, h1, h2]), zero_mul]
      · simp only [padR]; rw [dif_neg h, mul_zero]

/-- 成分 `x` だけを取り出したテンソル（`T x` 倍の基底テンソル）。 -/
def pointT {n : J → ℕ} (T : Tensor K n) (x : ∀ j, Fin (n j)) : Tensor K n :=
  fun i => T x * ∏ j, (if i j = x j then (1 : K) else 0)

theorem sum_pointT {n : J → ℕ} (T : Tensor K n) : ∑ x, pointT T x = T := by
  funext i
  rw [Finset.sum_apply, Fintype.sum_eq_single i]
  · simp [pointT]
  · intro x hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    simp only [pointT]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj]), mul_zero]

end Bound

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- スペクトル点があれば当事者の集合は空でない。 -/
theorem nonempty_J (P : SpectralPoint K J) : Nonempty J := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : Restricts (dsum (unitT K) (unitT K)) (unitT K (J := J)) := by
    refine ⟨fun j => isEmptyElim j, fun i' => ?_⟩
    rw [Fintype.sum_unique]
    simp [dsum, unitT]
  have := P.mono _ _ h1
  rw [P.add, P.unit] at this
  linarith

theorem F_add_le {n : J → ℕ} (T S : Tensor K n) : P.F (T + S) ≤ P.F T + P.F S := by
  haveI := P.nonempty_J
  rw [← P.add]
  exact P.mono _ _ (restricts_add_dsum T S)

theorem F_sum_le {ι : Type*} (s : Finset ι) {n : J → ℕ} (f : ι → Tensor K n) :
    P.F (∑ x ∈ s, f x) ≤ ∑ x ∈ s, P.F (f x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [P.zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (P.F_add_le _ _).trans (by linarith)

theorem F_rankOne_le {n : J → ℕ} (c : K) (v : ∀ j, Fin (n j) → K) :
    P.F (fun i : ∀ j, Fin (n j) => c * ∏ j, v j (i j)) ≤ 1 := by
  obtain ⟨j₀⟩ := P.nonempty_J
  have := P.mono _ _ (rankOne_restricts_unit j₀ c v)
  rwa [P.unit] at this

/-- 上界: `P.F T` は成分の個数 `∏ j, n j` 以下。 -/
theorem F_le_card {n : J → ℕ} (T : Tensor K n) : P.F T ≤ ∏ j, (n j : ℝ) := by
  calc P.F T = P.F (∑ x, pointT T x) := by rw [sum_pointT]
    _ ≤ ∑ x, P.F (pointT T x) := P.F_sum_le _ _
    _ ≤ ∑ _x : (∀ j, Fin (n j)), (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => P.F_rankOne_le (T x) (fun j a => if a = x j then 1 else 0)
    _ = ∏ j, (n j : ℝ) := by simp [Fintype.card_pi]

/-- GHZ テンソルの値は階数以下。 -/
theorem F_diag_le (S : Finset J) {q : ℕ} (hq : 1 ≤ q) : P.F (diag K S q) ≤ q := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h : diag K (∅ : Finset J) q =
        fun i => (1 : K) * ∏ j, (fun j (_ : Fin (diagShape (∅ : Finset J) q j)) => (1 : K)) j (i j) := by
      funext i; simp [diag]
    rw [h]
    exact (P.F_rankOne_le 1 (fun j (_ : Fin (diagShape (∅ : Finset J) q j)) => (1 : K))).trans
      (Nat.one_le_cast.mpr hq)
  · have h : diag K S q = ∑ s ∈ range q,
        (fun i => (1 : K) * ∏ j, (fun j (a : Fin (diagShape S q j)) => dker (K := K) S s j a) j (i j)) := by
      funext i; rw [diag_eq_sum hS le_rfl i, Finset.sum_apply]; simp
    rw [h]
    refine (P.F_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => P.F_rankOne_le 1
      (fun j (a : Fin (diagShape S q j)) => dker (K := K) S s j a)).trans ?_
    simp

/-- GHZ テンソルの値は 1 以上（`S` が空でもよい）。 -/
theorem F_diag_ge_one' (S : Finset J) {q : ℕ} (hq : 1 ≤ q) : 1 ≤ P.F (diag K S q) := by
  have hpos : ∀ j, 0 < diagShape S q j := fun j => by unfold diagShape; split_ifs <;> omega
  have := P.mono _ _ (unit_restricts_of_entry (diag K S q) (fun j => ⟨0, hpos j⟩)
    (by simp [diag]))
  rwa [P.unit] at this

theorem d_nonneg (a b : J) : 0 ≤ P.d a b :=
  Real.logb_nonneg one_lt_two (P.F_diag_ge_one' _ one_le_two)

theorem d_le_one (a b : J) : P.d a b ≤ 1 := by
  unfold d wire
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one' _ one_le_two))
    (by exact_mod_cast P.F_diag_le _ one_le_two)

theorem delta_nonneg (S : Finset J) : 0 ≤ P.δ S :=
  Real.logb_nonneg one_lt_two (P.F_diag_ge_one' _ one_le_two)

theorem delta_le_one (S : Finset J) : P.δ S ≤ 1 := by
  unfold δ
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one' _ one_le_two))
    (by exact_mod_cast P.F_diag_le _ one_le_two)

end SpectralPoint

section Compact

variable (K J) in
/-- 全ての形とテンソルを束ねた添字集合。 -/
abbrev Idx := Σ n : J → ℕ, Tensor K n

/-- スペクトル点を、束ねた添字集合上の実数値関数と見る。 -/
def eval (P : SpectralPoint K J) : Idx K J → ℝ := fun σ => P.F σ.2

/-- 実数値関数がスペクトル点の条件を満たすこと。 -/
def IsSpec (f : Idx K J → ℝ) : Prop :=
  (∀ σ, 0 ≤ f σ) ∧
  (∀ (n' n : J → ℕ) (T' : Tensor K n') (T : Tensor K n), Restricts T' T → f ⟨n', T'⟩ ≤ f ⟨n, T⟩) ∧
  (∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m), f ⟨_, tprod T S⟩ = f ⟨n, T⟩ * f ⟨m, S⟩) ∧
  (∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m), f ⟨_, dsum T S⟩ = f ⟨n, T⟩ + f ⟨m, S⟩) ∧
  f ⟨_, unitT K⟩ = 1 ∧
  (∀ n : J → ℕ, f ⟨n, 0⟩ = 0)

/-- 条件を満たす関数から作るスペクトル点。 -/
def ofIsSpec (f : Idx K J → ℝ) (hf : IsSpec f) : SpectralPoint K J where
  F := fun {n} T => f ⟨n, T⟩
  nonneg := fun T => hf.1 ⟨_, T⟩
  mono := fun T' T h => hf.2.1 _ _ T' T h
  mul := fun T S => hf.2.2.1 _ _ T S
  add := fun T S => hf.2.2.2.1 _ _ T S
  unit := hf.2.2.2.2.1
  zero := hf.2.2.2.2.2

theorem range_eval : Set.range (eval (K := K) (J := J)) = {f | IsSpec f} := by
  ext f
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨fun σ => P.nonneg σ.2, fun _ _ T' T h => P.mono T' T h, fun _ _ T S => P.mul T S,
      fun _ _ T S => P.add T S, P.unit, P.zero⟩
  · intro hf
    exact ⟨ofIsSpec f hf, funext fun σ => rfl⟩

/-- スペクトル点の条件は各点収束で閉じている。 -/
theorem isClosed_specSet : IsClosed {f : Idx K J → ℝ | IsSpec f} := by
  have h1 : IsClosed {f : Idx K J → ℝ | ∀ σ, 0 ≤ f σ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun σ => isClosed_le continuous_const (continuous_apply σ)
  have h2 : IsClosed {f : Idx K J → ℝ | ∀ (n' n : J → ℕ) (T' : Tensor K n') (T : Tensor K n),
      Restricts T' T → f ⟨n', T'⟩ ≤ f ⟨n, T⟩} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply _) (continuous_apply _)
  have h3 : IsClosed {f : Idx K J → ℝ | ∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m),
      f ⟨_, tprod T S⟩ = f ⟨n, T⟩ * f ⟨m, S⟩} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  have h4 : IsClosed {f : Idx K J → ℝ | ∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m),
      f ⟨_, dsum T S⟩ = f ⟨n, T⟩ + f ⟨m, S⟩} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  have h5 : IsClosed {f : Idx K J → ℝ | f ⟨_, unitT K⟩ = 1} :=
    isClosed_eq (continuous_apply _) continuous_const
  have h6 : IsClosed {f : Idx K J → ℝ | ∀ n : J → ℕ, f ⟨n, 0⟩ = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- スペクトル点の全体（の像）は積位相でコンパクト。 -/
theorem isCompact_range_eval : IsCompact (Set.range (eval (K := K) (J := J))) := by
  refine (isCompact_univ_pi fun σ : Idx K J => isCompact_Icc
    (a := (0 : ℝ)) (b := ∏ j, (σ.1 j : ℝ))).of_isClosed_subset ?_ ?_
  · rw [range_eval]; exact isClosed_specSet
  · rintro _ ⟨P, rfl⟩ σ _
    exact ⟨P.nonneg _, P.F_le_card _⟩

/-- 距離と共有の値段の組。 -/
noncomputable def dδ (f : Idx K J → ℝ) : (J × J → ℝ) × (Finset J → ℝ) :=
  (fun p => Real.logb 2 (f ⟨_, wire K p.1 p.2 2⟩), fun S => Real.logb 2 (f ⟨_, diag K S 2⟩))

/-- 距離の族と共有の値段の族の取りうる値の集合はコンパクト。 -/
theorem isCompact_range_dδ : IsCompact (Set.range fun P : SpectralPoint K J =>
    ((fun p : J × J => P.d p.1 p.2), fun S : Finset J => P.δ S)) := by
  have e : (Set.range fun P : SpectralPoint K J =>
      ((fun p : J × J => P.d p.1 p.2), fun S : Finset J => P.δ S)) =
      dδ '' Set.range (eval (K := K) (J := J)) := by
    rw [← Set.range_comp]; rfl
  rw [e]
  refine isCompact_range_eval.image_of_continuousOn ?_
  have hne : ∀ f ∈ Set.range (eval (K := K) (J := J)), ∀ S : Finset J,
      f ⟨_, diag K S 2⟩ ≠ 0 := by
    rintro _ ⟨P, rfl⟩ S
    exact ne_of_gt (lt_of_lt_of_le one_pos (P.F_diag_ge_one' S one_le_two))
  unfold dδ
  simp only [Real.logb]
  refine ContinuousOn.prodMk ?_ ?_
  · refine continuousOn_pi.mpr fun p => ?_
    exact ((continuous_apply _).continuousOn.log fun f hf => hne f hf _).div_const _
  · refine continuousOn_pi.mpr fun S => ?_
    exact ((continuous_apply _).continuousOn.log fun f hf => hne f hf _).div_const _

theorem isClosed_range_dδ : IsClosed (Set.range fun P : SpectralPoint K J =>
    ((fun p : J × J => P.d p.1 p.2), fun S : Finset J => P.δ S)) :=
  isCompact_range_dδ.isClosed

/-- 自明でない切断があれば、スペクトル点の全体は空でない（切断ランクの点）。 -/
theorem range_eval_nonempty (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) :
    (Set.range (eval (K := K) (J := J))).Nonempty :=
  ⟨_, cutRankPoint K C hC hC', rfl⟩

/-- 当事者が 2 人以上なら、スペクトル点が存在する。 -/
theorem nonempty_spectralPoint [Nontrivial J] : Nonempty (SpectralPoint K J) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne J
  exact ⟨cutRankPoint K {a} ⟨a, by simp⟩ ⟨b, by simp [Ne.symm hab]⟩⟩

end Compact

end DIMENTION.TensorCompact
