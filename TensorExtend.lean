import Mathlib

/-!
# テンソルの制限とスペクトル点（prices.tex 1–62 行の形式化）

原典: Euclidean geometry in the asymptotic spectrum of tensors, `prices.tex` 1–62 行。
定義は自分の言葉で書き直したもので、原典の文面は写していない。

* 当事者の集合 `J` は有限、各当事者 `j` の局所次元は `n j`。テンソルは添字の組から係数体 `K` への関数。
* 制限 `Restricts T' T` は、当事者ごとの線形写像（行列）`A j` を局所的に掛けて `T'` が得られること。
* `tprod` はクロネッカー積（各当事者で添字を `finProdFinEquiv` で対にする）、`dsum` はブロック直和。
* `diag K S q` は当事者集合 `S` 上の階数 `q` の GHZ（対角）テンソル。`S` の外の当事者は次元 1。
  `wire K a b q = diag K {a, b} q` は当事者 `a, b` の間の EPR 対。
* `SpectralPoint` は単調・乗法的・加法的で、単位テンソルで 1、零テンソルで 0 をとる実数値関数。
* `d a b = log₂ F(wire a b 2)`、`δ S = log₂ F(diag S 2)`。
* 切断 `C` に沿った平坦化の階数 `cutRank C` はスペクトル点になる（`cutRankPoint`）。

原典にない限定（備考）:
* `dsum` が原典の直和と同じ意味になるのは `J` が空でないとき（原典は当事者 2 人以上）。
  `J` が空だと添字が 1 つしかなく、`dsum T S = T` になる。加法性の証明（`cutRank_dsum`）は
  `C` と補集合がともに空でない切断で行っており、ここから `J` が空でないことが従う。
* `cutRankPoint` は自明でない切断（`C` も補集合も空でない）に限る。自明な切断では
  平坦化が 1 行または 1 列になり、直和で加法的にならない。
* `diag_restricts_*`・`unit_restricts_diag`・`F_diag_ge_one` は `S` が空でないことを仮定する。
* `d_triangle`・`diag_tree`・`wire_join`・`delta_triple_le_tree` は `a, b, c` が相異なることを仮定する。
-/

namespace DIMENTION.TensorExtend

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

theorem diag_tree {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (q : ℕ) :
    Restricts (diag K {a, b, c} q) (tprod (wire K a b q) (wire K b c q)) := by
  refine ⟨joinMat a b c true (diagShape {a, b, c} q) (diagShape {a, b} q) (diagShape {b, c} q),
    fun i' => ?_⟩
  rw [contract_of_sum (tprod (wire K a b q) (wire K b c q)) (range q ×ˢ range q)
      (fun p j (k : Fin (diagShape {a, b} q j * diagShape {b, c} q j)) =>
        dker (K := K) {a, b} p.1 j (finProdFinEquiv.symm k).1 *
      dker (K := K) {b, c} p.2 j (finProdFinEquiv.symm k).2) (tprod_wire_eq_sum a b c q),
    diag_eq_sum ⟨a, by simp⟩ le_rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.mp hs
  have hq : 1 ≤ q := by omega
  rw [Finset.sum_eq_single s]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [join_local hab hbc hac true _ j (i' j) (val_lt_of_shape hq j _) hs' hs']
    by_cases hja : j = a
    · subst hja; simp [dker]
    · by_cases hjb : j = b
      · subst hjb; simp [dker, hja]
      · by_cases hjc : j = c
        · subst hjc; simp [dker, hja, hjb]
        · simp [dker, hja, hjb, hjc]
  · intro t ht hts
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    rw [join_local hab hbc hac true _ b (i' b) (val_lt_of_shape hq b _) hs'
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

theorem delta_mono {S' S : Finset J} (hsub : S' ⊆ S) (hS' : S'.Nonempty) : P.δ S' ≤ P.δ S :=
  Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one hS' one_le_two))
    (P.mono _ _ (diag_restricts_sub hsub hS' 2))

theorem delta_pair (a b : J) : P.δ {a, b} = P.d a b := rfl

theorem d_triangle {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    P.d a c ≤ P.d a b + P.d b c := by
  have h1 := P.F_wire_ge_one (K := K) a b one_le_two
  have h2 := P.F_wire_ge_one (K := K) b c one_le_two
  have h3 := P.F_wire_ge_one (K := K) a c one_le_two
  unfold d
  rw [← Real.logb_mul (by positivity) (by positivity), ← P.mul]
  exact Real.logb_le_logb_of_le one_lt_two (by positivity)
    (P.mono _ _ (wire_join hab hbc hac 2))

theorem diam_le_delta {S : Finset J} {a b : J} (ha : a ∈ S) (hb : b ∈ S) :
    P.d a b ≤ P.δ S := by
  rw [← delta_pair]
  exact P.delta_mono (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    ⟨a, by simp⟩

theorem delta_triple_le_tree {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    P.δ {a, b, c} ≤ P.d a b + P.d b c := by
  have h1 := P.F_wire_ge_one (K := K) a b one_le_two
  have h2 := P.F_wire_ge_one (K := K) b c one_le_two
  have h3 := P.F_diag_ge_one (K := K) (S := {a, b, c}) ⟨a, by simp⟩ one_le_two
  unfold d δ
  rw [← Real.logb_mul (by positivity) (by positivity), ← P.mul]
  exact Real.logb_le_logb_of_le one_lt_two (by positivity)
    (P.mono _ _ (diag_tree hab hbc hac 2))

end SpectralPoint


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


section CutRankWire

theorem pair_cond (a b : J) (v : J → ℕ) :
    (∀ j ∈ ({a, b} : Finset J), ∀ k ∈ ({a, b} : Finset J), v j = v k) ↔ v a = v b := by
  constructor
  · intro h; exact h a (by simp) b (by simp)
  · intro h j hj k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [h]

theorem flatten_wire_apply (C : Finset J) (a b : J) (q : ℕ)
    (r : ∀ j : {j // j ∈ C}, Fin (diagShape ({a, b} : Finset J) q j))
    (c : ∀ j : {j // j ∉ C}, Fin (diagShape ({a, b} : Finset J) q j)) :
    flatten C (wire K a b q) r c =
      if ((Equiv.piEquivPiSubtypeProd (· ∈ C)
            (fun j => Fin (diagShape ({a, b} : Finset J) q j))).symm (r, c) a : ℕ) =
          ((Equiv.piEquivPiSubtypeProd (· ∈ C)
            (fun j => Fin (diagShape ({a, b} : Finset J) q j))).symm (r, c) b : ℕ)
      then 1 else 0 := by
  unfold flatten wire diag
  exact if_congr (pair_cond a b _) rfl rfl

def wIdx (a b : J) (s : Fin 2) : ∀ j, Fin (diagShape ({a, b} : Finset J) 2 j) :=
  fun j => ⟨if j ∈ ({a, b} : Finset J) then (s : ℕ) else 0, by
    have := s.2; unfold diagShape; split_ifs <;> omega⟩

def wRow (C : Finset J) (a b : J) (s : Fin 2) :
    ∀ j : {j // j ∈ C}, Fin (diagShape ({a, b} : Finset J) 2 j) := fun j => wIdx a b s j

def wCol (C : Finset J) (a b : J) (s : Fin 2) :
    ∀ j : {j // j ∉ C}, Fin (diagShape ({a, b} : Finset J) 2 j) := fun j => wIdx a b s j

theorem cutRank_wire_sep {C : Finset J} {a b : J} (ha : a ∈ C) (hb : b ∉ C) :
    cutRank C (wire K a b 2) = 2 := by
  unfold cutRank
  apply le_antisymm
  · have h := rank_le_of_eq_mul (flatten C (wire K a b 2))
      (fun r (s : Fin 2) => if ((r ⟨a, ha⟩ : ℕ) = s) then (1 : K) else 0)
      (fun (s : Fin 2) c => if ((c ⟨b, hb⟩ : ℕ) = s) then (1 : K) else 0) ?_
    · simpa using h
    · ext r c
      have hx := val_lt_of_shape (by norm_num) a (r ⟨a, ha⟩)
      have hy := val_lt_of_shape (by norm_num) b (c ⟨b, hb⟩)
      simp only [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, ha, hb,
        dite_true, dite_false, Matrix.mul_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      generalize ((r ⟨a, ha⟩ : ℕ)) = x at hx ⊢
      generalize ((c ⟨b, hb⟩ : ℕ)) = y at hy ⊢
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
        rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> simp
  · have e : (flatten C (wire K a b 2)).submatrix (wRow C a b) (wCol C a b) =
        (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext s t
      simp [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, ha, hb, wRow, wCol,
        wIdx, Matrix.one_apply]
      exact if_congr Fin.val_inj rfl rfl
    have h := Matrix.rank_submatrix_le (flatten C (wire K a b 2)) (wRow C a b) (wCol C a b)
    rw [e, Matrix.rank_one] at h
    simpa using h

theorem cutRank_wire_one_lower (C : Finset J) (a b : J) :
    1 ≤ cutRank C (wire K a b 2) := by
  unfold cutRank
  have e : (flatten C (wire K a b 2)).submatrix (fun _ : Fin 1 => wRow C a b 0)
      (fun _ : Fin 1 => wCol C a b 0) = (1 : Matrix (Fin 1) (Fin 1) K) := by
    ext s t
    fin_cases s; fin_cases t
    simp [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, wRow, wCol, wIdx]
    split_ifs <;> split <;> rfl
  have h := Matrix.rank_submatrix_le (flatten C (wire K a b 2))
    (fun _ : Fin 1 => wRow C a b 0) (fun _ : Fin 1 => wCol C a b 0)
  rw [e, Matrix.rank_one] at h
  simpa using h

theorem cutRank_wire_in {C : Finset J} {a b : J} (ha : a ∈ C) (hb : b ∈ C) :
    cutRank C (wire K a b 2) = 1 := by
  refine le_antisymm ?_ (cutRank_wire_one_lower C a b)
  unfold cutRank
  have h := rank_le_of_eq_mul (flatten C (wire K a b 2))
    (fun r (_ : Fin 1) => if ((r ⟨a, ha⟩ : ℕ) = r ⟨b, hb⟩) then (1 : K) else 0)
    (fun (_ : Fin 1) _ => (1 : K)) ?_
  · simpa using h
  · ext r c
    simp [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, ha, hb, Matrix.mul_apply]

theorem cutRank_wire_out {C : Finset J} {a b : J} (ha : a ∉ C) (hb : b ∉ C) :
    cutRank C (wire K a b 2) = 1 := by
  refine le_antisymm ?_ (cutRank_wire_one_lower C a b)
  unfold cutRank
  have h := rank_le_of_eq_mul (flatten C (wire K a b 2))
    (fun _ (_ : Fin 1) => (1 : K))
    (fun (_ : Fin 1) c => if ((c ⟨a, ha⟩ : ℕ) = c ⟨b, hb⟩) then (1 : K) else 0) ?_
  · simpa using h
  · ext r c
    simp [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, ha, hb, Matrix.mul_apply]

/-- EPR 対の切断階数: 切断が `a` と `b` を分けるなら 2、分けないなら 1。 -/
theorem cutRank_wire (C : Finset J) (a b : J) :
    cutRank C (wire K a b 2) = if (a ∈ C ↔ b ∈ C) then 1 else 2 := by
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
  · simp [ha, hb, cutRank_wire_in (K := K) ha hb]
  · simp [ha, hb, cutRank_wire_sep (K := K) ha hb]
  · have h := cutRank_wire_sep (K := K) hb ha
    unfold wire at h ⊢
    rw [Finset.pair_comm a b]
    simp [ha, hb, h]
  · simp [ha, hb, cutRank_wire_out (K := K) ha hb]

end CutRankWire


/-! ## 追記：対角テンソルの値の尺度と、三角形から対角への制限

原典: `prices.tex` L36–62（`H(Δ_S(q)) = δ(S) log₂ q`）、`ew.tex` L119–138（三角形の 3 本の線から
大きさ `n^{2−o(1)}` の対角テンソルへの制限、3 項等差数列を含まない集合を使う）。自分の言葉で書き直した。

原典にない限定（備考）:
* 尺度 `logF_diag`・`F_diag_eq_rpow` は `S` が空でなく `1 ≤ q` のとき。
* 三角形の制限 `triangle_restricts_diag` は、線の次元を `3 * m`、等差数列を含まない集合を
  `B ⊆ range m` とし、対角の大きさを `m * B.card` とした形（原典は `B ⊆ [⌊n/3⌋]`、大きさ `⌊n/3⌋·|B|`）。
* `two_delta_le_perimeter` は `a, b, z` が相異なることを仮定しない（証明に使わない）。
-/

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

section Triangle

theorem wire_apply (a b : J) (q : ℕ) (f : ∀ j, Fin (diagShape ({a, b} : Finset J) q j)) :
    wire K a b q f = if (f a : ℕ) = f b then 1 else 0 := by
  unfold wire diag; exact if_congr (pair_cond a b _) rfl rfl

theorem triple_cond (a b c : J) (v : J → ℕ) :
    (∀ j ∈ ({a, b, c} : Finset J), ∀ k ∈ ({a, b, c} : Finset J), v j = v k) ↔
      v a = v b ∧ v b = v c := by
  constructor
  · intro h; exact ⟨h a (by simp) b (by simp), h b (by simp) c (by simp)⟩
  · rintro ⟨h1, h2⟩ j hj k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> omega

theorem diag3_apply (a b c : J) (q : ℕ) (f : ∀ j, Fin (diagShape ({a, b, c} : Finset J) q j)) :
    diag K {a, b, c} q f = if (f a : ℕ) = f b ∧ (f b : ℕ) = f c then 1 else 0 := by
  unfold diag; exact if_congr (triple_cond a b c _) rfl rfl

theorem ite_one_mul_ite_one (p p' : Prop) [Decidable p] [Decidable p'] :
    (if p then (1 : K) else 0) * (if p' then 1 else 0) = if p ∧ p' then 1 else 0 := by
  by_cases hp : p <;> by_cases hp' : p' <;> simp [hp, hp']

/-- `S` の当事者にだけ値 `v` を置き、外では 0 にした局所添字。 -/
def lab (S : Finset J) (q : ℕ) (j : J) (v : ℕ) (hv : j ∈ S → v < q) : Fin (diagShape S q j) :=
  ⟨if j ∈ S then v else 0, by unfold diagShape; split_ifs with h; exacts [hv h, Nat.one_pos]⟩

theorem lab_val_of_mem {S : Finset J} {q : ℕ} {j : J} {v : ℕ} {hv : j ∈ S → v < q} (hj : j ∈ S) :
    (lab S q j v hv : ℕ) = v := by
  simp [lab, hj]

/-- 三角形から対角へ（符号化つきの形）。`e x = (i, β)` は `x < N` で単射、`β ∈ B`、`i + 2β < n`。
辺 `ab`・`bz`・`za` のラベルを `i`・`i + β`・`i + 2β` とする。`B` が 3 項等差数列を含まないので、
3 つの当事者のラベルが整合するのは同じ `x` のときに限る。 -/
theorem triangle_restricts_diag_of_code (a b z : J) {N n : ℕ} {B : Finset ℕ}
    (hB : ThreeAPFree (B : Set ℕ)) (e : ℕ → ℕ × ℕ)
    (he : ∀ x y, x < N → y < N → e x = e y → x = y)
    (heB : ∀ x, x < N → (e x).2 ∈ B) (hen : ∀ x, x < N → (e x).1 + 2 * (e x).2 < n) :
    Restricts (diag K {a, b, z} N)
      (tprod (tprod (wire K a b n) (wire K b z n)) (wire K z a n)) := by
  have hlt : ∀ j, j ∈ ({a, b, z} : Finset J) →
      ∀ x : Fin (diagShape ({a, b, z} : Finset J) N j), (x : ℕ) < N := by
    intro j hj x
    have := x.2; simp only [diagShape, hj, ↓reduceIte] at this; exact this
  refine restricts_of_select _ _ (fun j x => finProdFinEquiv (finProdFinEquiv
      (lab {a, b} n j (e x).1 (fun hj => by
        have := hen _ (hlt j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto) x)
        omega),
       lab {b, z} n j ((e x).1 + (e x).2) (fun hj => by
        have := hen _ (hlt j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto) x)
        omega)),
      lab {z, a} n j ((e x).1 + 2 * (e x).2) (fun hj => by
        have := hen _ (hlt j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto) x)
        omega)))
    fun i' => ?_
  have hxa := hlt a (by simp) (i' a)
  have hxb := hlt b (by simp) (i' b)
  have hxz := hlt z (by simp) (i' z)
  rw [diag3_apply]
  simp only [tprod, Equiv.symm_apply_apply, wire_apply]
  rw [lab_val_of_mem (by simp), lab_val_of_mem (by simp), lab_val_of_mem (by simp),
    lab_val_of_mem (by simp), lab_val_of_mem (by simp), lab_val_of_mem (by simp),
    ite_one_mul_ite_one, ite_one_mul_ite_one]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hap : (e (i' b)).2 + (e (i' z)).2 = (e (i' a)).2 + (e (i' a)).2 := by omega
    have hb : (e (i' b)).2 = (e (i' a)).2 :=
      hB (Finset.mem_coe.mpr (heB _ hxb)) (Finset.mem_coe.mpr (heB _ hxa))
        (Finset.mem_coe.mpr (heB _ hxz)) hap
    have eab : e (i' a) = e (i' b) := Prod.ext h1 hb.symm
    have eza : e (i' z) = e (i' a) := Prod.ext (by omega) (by omega)
    exact ⟨he _ _ hxa hxb eab, he _ _ hxb hxz (eab.symm.trans eza.symm)⟩

/-- 三角形から対角へ（ew.tex L119–138）。線の次元 `3 m`、`B ⊆ range m` は 3 項等差数列を含まない。
残る 3 つ組 `(i, i + β, i + 2β)`（`i < m`、`β ∈ B`）の個数 `m * B.card` の対角テンソルが、
3 本の線の積の制限になる。 -/
theorem triangle_restricts_diag (a b z : J) {m : ℕ} {B : Finset ℕ} (hBm : B ⊆ range m)
    (hB : ThreeAPFree (B : Set ℕ)) :
    Restricts (diag K {a, b, z} (m * B.card))
      (tprod (tprod (wire K a b (3 * m)) (wire K b z (3 * m))) (wire K z a (3 * m))) := by
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · refine triangle_restricts_diag_of_code a b z hB (fun _ => (0, 0)) ?_ ?_ ?_ <;>
      intro x <;> simp [h0]
  · refine triangle_restricts_diag_of_code a b z hB
      (fun x => (x / B.card, if h : x % B.card < B.card then
        B.orderEmbOfFin rfl ⟨x % B.card, h⟩ else 0)) ?_ ?_ ?_
    · intro x y _ _ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      rw [dif_pos (Nat.mod_lt _ hpos), dif_pos (Nat.mod_lt _ hpos)] at h2
      have h3 := (B.orderEmbOfFin rfl).injective h2
      have h4 : x % B.card = y % B.card := congrArg Fin.val h3
      rw [← Nat.div_add_mod x B.card, ← Nat.div_add_mod y B.card, h1, h4]
    · intro x _
      simp only [dif_pos (Nat.mod_lt _ hpos)]
      exact Finset.orderEmbOfFin_mem B rfl _
    · intro x hx
      have h1 : x / B.card < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hx)
      have h2 : (if h : x % B.card < B.card then B.orderEmbOfFin rfl ⟨x % B.card, h⟩ else 0) < m := by
        rw [dif_pos (Nat.mod_lt _ hpos)]
        exact Finset.mem_range.mp (hBm (Finset.orderEmbOfFin_mem B rfl _))
      dsimp only
      omega

/-- 実数の補題：任意に大きい `s` で `D (2 s² − 4 s) ≤ p (log 3 + s²)` なら `2 D ≤ p`。 -/
theorem two_le_of_growth {D p : ℝ} (hp : 0 ≤ p)
    (h : ∀ t : ℝ, ∃ s : ℝ, t ≤ s ∧ D * (2 * s ^ 2 - 4 * s) ≤ p * (Real.log 3 + s ^ 2)) :
    2 * D ≤ p := by
  by_contra hlt
  push Not at hlt
  have hc : 0 < 2 * D - p := by linarith
  have hA : 0 ≤ p * Real.log 3 := mul_nonneg hp (Real.log_nonneg (by norm_num))
  obtain ⟨s, hs, hineq⟩ := h (max 1 ((p * Real.log 3 + 4 * D) / (2 * D - p) + 1))
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hs2 : (p * Real.log 3 + 4 * D) / (2 * D - p) ≤ s - 1 := by
    have := le_trans (le_max_right _ _) hs; linarith
  rw [div_le_iff₀ hc] at hs2
  nlinarith [mul_le_mul_of_nonneg_left hs1 hA, mul_pos hc (by linarith : (0 : ℝ) < s),
    mul_le_mul_of_nonneg_left hs2 (by linarith : (0 : ℝ) ≤ s)]

end Triangle

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem triangle_log_bound (a b z : J) {m : ℕ} (hm : 1 ≤ m) {B : Finset ℕ} (hBm : B ⊆ range m)
    (hB : ThreeAPFree (B : Set ℕ)) (hc : 1 ≤ B.card) :
    P.δ {a, b, z} * Real.log ((m * B.card : ℕ) : ℝ) ≤
      (P.d a b + P.d b z + P.d z a) * Real.log ((3 * m : ℕ) : ℝ) := by
  have hN : 1 ≤ m * B.card := by simpa using Nat.mul_le_mul hm hc
  have hn : 1 ≤ 3 * m := by omega
  have hNpos : (0 : ℝ) < ((m * B.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr := P.mono _ _ (triangle_restricts_diag (K := K) a b z hBm hB)
  rw [P.mul, P.mul, P.F_diag_eq_rpow ⟨a, by simp⟩ hN, P.F_wire_eq_rpow a b hn,
    P.F_wire_eq_rpow b z hn, P.F_wire_eq_rpow z a hn, ← Real.rpow_add hnpos,
    ← Real.rpow_add hnpos] at hr
  have := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hr
  rwa [Real.log_rpow hNpos, Real.log_rpow hnpos] at this

/-- 3 点の条項（ew.tex L119–138）：`2 δ({a, b, z}) ≤ d(a,b) + d(b,z) + d(z,a)`。 -/
theorem two_delta_le_perimeter (a b z : J) :
    2 * P.δ {a, b, z} ≤ P.d a b + P.d b z + P.d z a := by
  have hD : 0 ≤ P.δ {a, b, z} :=
    Real.logb_nonneg one_lt_two (P.F_diag_ge_one ⟨a, by simp⟩ one_le_two)
  have hd : ∀ x y : J, 0 ≤ P.d x y := fun x y =>
    Real.logb_nonneg one_lt_two (P.F_wire_ge_one x y one_le_two)
  refine two_le_of_growth (by linarith [hd a b, hd b z, hd z a]) fun t => ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Real.exp (max t 0 ^ 2) ≤ m := ⟨_, Nat.le_ceil _⟩
  obtain ⟨B, hBm, hBc, hB⟩ := rothNumberNat_spec m
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hmpos
  have hroth : (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log m)) ≤ B.card := by
    rw [hBc]; exact Behrend.roth_lower_bound
  have hcpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hroth
  have hc1 : 1 ≤ B.card := Nat.cast_pos.mp hcpos
  have hbound := P.triangle_log_bound a b z hm1 hBm hB hc1
  push_cast at hbound
  rw [Real.log_mul hmpos.ne' hcpos.ne', Real.log_mul (by norm_num) hmpos.ne'] at hbound
  have hL : max t 0 ^ 2 ≤ Real.log m := by
    rw [← Real.log_exp (max t 0 ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hm
  have hL0 : 0 ≤ Real.log m := le_trans (sq_nonneg _) hL
  have hlogc : Real.log m - 4 * Real.sqrt (Real.log m) ≤ Real.log B.card := by
    have h2 := Real.log_le_log (by positivity) hroth
    rw [Real.log_mul hmpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  refine ⟨Real.sqrt (Real.log m), ?_, ?_⟩
  · refine le_trans (le_max_left t 0) ?_
    rw [← Real.sqrt_sq (le_max_right t 0)]
    exact Real.sqrt_le_sqrt hL
  · rw [Real.sq_sqrt hL0]
    nlinarith [mul_le_mul_of_nonneg_left hlogc hD]

theorem delta_empty : P.δ ∅ = 0 := by
  unfold δ; rw [P.F_diag_empty]; simp

theorem delta_nonneg (S : Finset J) : 0 ≤ P.δ S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [P.delta_empty]
  · exact Real.logb_nonneg one_lt_two (P.F_diag_ge_one hS one_le_two)

/-- δ の単調性（空集合も含む。`δ ∅ = 0`）。 -/
theorem delta_mono' {S' S : Finset J} (h : S' ⊆ S) : P.δ S' ≤ P.δ S := by
  rcases S'.eq_empty_or_nonempty with rfl | hS'
  · rw [P.delta_empty]; exact P.delta_nonneg S
  · exact P.delta_mono h hS'

theorem d_comm (a b : J) : P.d a b = P.d b a := by
  unfold d wire; rw [Finset.pair_comm]

/-- 仮定の束 `Shared` の 5 条項のうち、定義から出たもの（単調性・2 点・3 点・対称性）。
劣モジュラ性は含まない（未証明）。 -/
theorem shared_parts :
    (∀ S T : Finset J, S ⊆ T → P.δ S ≤ P.δ T) ∧
    (∀ a b : J, a ≠ b → P.δ {a, b} = P.d a b) ∧
    (∀ a b z : J, a ≠ b → b ≠ z → a ≠ z → 2 * P.δ {a, b, z} ≤ P.d a b + P.d b z + P.d z a) ∧
    (∀ a b : J, P.d a b = P.d b a) :=
  ⟨fun _ _ h => P.delta_mono' h, fun a b _ => P.delta_pair a b,
    fun a b z _ _ _ => P.two_delta_le_perimeter a b z, P.d_comm⟩

end SpectralPoint


/-! # 劣モジュラ性（元：TensorSubmod.lean の写しでない部分。重複する 7 つの名前は `_s` を付けた） -/


/-! ## 土台に足す補題 -/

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

/-- 各当事者の述語で切り出した部分（対角 0/1 行列を掛ける）は制限。 -/
theorem mask_restricts {n : J → ℕ} (T : Tensor K n) (p : ∀ j, Fin (n j) → Prop)
    [∀ j x, Decidable (p j x)] :
    Restricts (fun i => if ∀ j, p j (i j) then T i else 0) T := by
  refine ⟨fun j x k => if x = k then (if p j x then 1 else 0) else 0, fun i' => ?_⟩
  rw [Fintype.sum_eq_single i']
  · simp only [if_true]
    rw [Finset.prod_boole]
    simp
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj]), zero_mul]

/-- スカラー倍は制限で保たれる（`J` が空でないとき）。 -/
theorem Restricts.smul [Nonempty J] {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) (c : K) : Restricts (c • T') T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨fun j => if j = j₀ then c • A j else A j, fun i' => ?_⟩
  have hp : ∀ i : ∀ j, Fin (n j), (∏ j, (if j = j₀ then c • A j else A j) (i' j) (i j))
      = c * ∏ j, A j (i' j) (i j) := by
    intro i
    have : ∀ j, (if j = j₀ then c • A j else A j) (i' j) (i j)
        = (if j = j₀ then c else 1) * A j (i' j) (i j) := by
      intro j; split_ifs <;> simp
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp only [Pi.smul_apply, smul_eq_mul, hA, hp, Finset.mul_sum, mul_assoc]

theorem smul_restricts [Nonempty J] {n : J → ℕ} (T : Tensor K n) (c : K) :
    Restricts (c • T) T := (restricts_refl T).smul c

/-- 写し（元：TensorPrice.lean、切断ランクの節の `prodSplit_s`）。 -/
def prodSplit_s {ι : Type*} (n m : ι → ℕ) :
    (∀ j, Fin (n j * m j)) ≃ (∀ j, Fin (n j)) × (∀ j, Fin (m j)) where
  toFun r := (fun j => (finProdFinEquiv.symm (r j)).1, fun j => (finProdFinEquiv.symm (r j)).2)
  invFun p := fun j => finProdFinEquiv (p.1 j, p.2 j)
  left_inv r := by funext j; exact finProdFinEquiv.apply_symm_apply (r j)
  right_inv p := by ext j <;> simp

/-- T1：制限は積で保たれる（局所行列のクロネッカー積）。 -/
theorem Restricts.tprod {n' n m' m : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    {S' : Tensor K m'} {S : Tensor K m} (hT : Restricts T' T) (hS : Restricts S' S) :
    Restricts (tprod T' S') (tprod T S) := by
  obtain ⟨A, hA⟩ := hT
  obtain ⟨B, hB⟩ := hS
  refine ⟨fun j x k => A j (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm k).1 *
    B j (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm k).2, fun i' => ?_⟩
  rw [← (prodSplit_s n m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [DIMENTION.TensorExtend.tprod, hA, hB, Finset.sum_mul_sum, prodSplit_s,
    Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]; ring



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

/-- 局所写像を「値で同じ添字」へ送る形の付け替え（形が数として等しいとき）。 -/
theorem restricts_of_cast {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (hn : ∀ j, n' j = n j) (h : ∀ i', T' i' = T (fun j => Fin.cast (hn j) (i' j))) :
    Restricts T' T := restricts_of_comp T' T _ h

theorem diagShape_mul_s (S : Finset J) (a b : ℕ) (j : J) :
    diagShape S (a * b) j = diagShape S a j * diagShape S b j := by
  unfold diagShape; split_ifs <;> simp

/-- T16 の核：`diag S (a*b)` の値は、添字を `(商, 余り)` に分けた `diag S a ⊗ diag S b` の値。 -/
theorem diag_mul_apply_s (S : Finset J) (a b : ℕ) (i : ∀ j, Fin (diagShape S (a * b) j)) :
    diag K S (a * b) i =
      tprod (diag K S a) (diag K S b) (fun j => Fin.cast (diagShape_mul_s S a b j) (i j)) := by
  simp only [tprod, diag, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
    Fin.val_cast]
  have key : (∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) = i k) ↔
      ((∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) / diagShape S b j = i k / diagShape S b k) ∧
       (∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) % diagShape S b j = i k % diagShape S b k)) := by
    constructor
    · intro h
      refine ⟨fun j hj k hk => ?_, fun j hj k hk => ?_⟩ <;>
        simp only [diagShape, hj, hk, if_true, h j hj k hk]
    · rintro ⟨h1, h2⟩ j hj k hk
      have e1 := h1 j hj k hk
      have e2 := h2 j hj k hk
      simp only [diagShape, hj, hk, if_true] at e1 e2
      rw [← Nat.div_add_mod (i j : ℕ) b, ← Nat.div_add_mod (i k : ℕ) b, e1, e2]
  by_cases h : ∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) = i k
  · rw [if_pos h, if_pos (key.mp h).1, if_pos (key.mp h).2, mul_one]
  · rw [if_neg h]
    rw [key, not_and_or] at h
    rcases h with h | h
    · rw [if_neg h, zero_mul]
    · rw [if_neg h, mul_zero]

/-- T16：`diag S (a*b)` は `diag S a ⊗ diag S b` の制限。 -/
theorem diag_mul_restricts_s (S : Finset J) (a b : ℕ) :
    Restricts (diag K S (a * b)) (tprod (diag K S a) (diag K S b)) :=
  restricts_of_cast _ _ (diagShape_mul_s S a b) (diag_mul_apply_s S a b)

/-- T16：`diag S a ⊗ diag S b` は `diag S (a*b)` の制限。 -/
theorem tprod_diag_restricts (S : Finset J) (a b : ℕ) :
    Restricts (tprod (diag K S a) (diag K S b)) (diag K S (a * b)) := by
  refine restricts_of_cast _ _ (fun j => (diagShape_mul_s S a b j).symm) (fun i' => ?_)
  rw [diag_mul_apply_s]
  congr 1

/-- `diag S 1` と単位テンソルは互いに制限（値はどこでも 1）。 -/
theorem diag_one_apply (S : Finset J) (i : ∀ j, Fin (diagShape S 1 j)) : diag K S 1 i = 1 := by
  have h0 : ∀ j, (i j : ℕ) = 0 := fun j => by
    have := (i j).2; simp only [diagShape] at this; split_ifs at this <;> omega
  unfold diag; rw [if_pos]; intro j _ k _; rw [h0, h0]

namespace SpectralPoint

variable (P : SpectralPoint K J)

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

/-- T3（有限和版）。 -/
theorem F_sum_le {n : J → ℕ} {σ : Type*} (s : Finset σ) (f : σ → Tensor K n) :
    P.F (∑ x ∈ s, f x) ≤ ∑ x ∈ s, P.F (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (P.F_add_le _ _).trans (by gcongr)

/-- T4：スカラー倍 `F(c • X) ≤ F X`。 -/
theorem F_smul_le {n : J → ℕ} (c : K) (X : Tensor K n) : P.F (c • X) ≤ P.F X := by
  haveI := P.nonempty
  exact P.mono _ _ (smul_restricts X c)

/-- T16：`F(diag S (a*b)) = F(diag S a) * F(diag S b)`。 -/
theorem F_diag_mul_s (S : Finset J) (a b : ℕ) :
    P.F (diag K S (a * b)) = P.F (diag K S a) * P.F (diag K S b) := by
  rw [← P.mul]
  exact le_antisymm (P.mono _ _ (diag_mul_restricts_s S a b)) (P.mono _ _ (tprod_diag_restricts S a b))

theorem F_diag_one_s (S : Finset J) : P.F (diag K S 1) = 1 := by
  rw [← P.unit]
  refine le_antisymm (P.mono _ _ (restricts_of_comp _ _ (fun _ _ => 0) (fun i' => ?_)))
    (P.mono _ _ (restricts_of_comp _ _
      (fun j _ => ⟨0, by unfold diagShape; split_ifs <;> omega⟩) (fun i' => ?_)))
  · rw [diag_one_apply]; rfl
  · rw [diag_one_apply]; rfl

/-- T16：`F(diag S (q^m)) = F(diag S q)^m`。 -/
theorem F_diag_pow_s (S : Finset J) (q m : ℕ) : P.F (diag K S (q ^ m)) = P.F (diag K S q) ^ m := by
  induction m with
  | zero => simpa using P.F_diag_one_s S
  | succ m ih => rw [pow_succ, P.F_diag_mul_s, ih, pow_succ]

/-- `δ` の形：`log₂ F(diag S (2^m)) = m · δ(S)`。 -/
theorem logb_F_diag_two_pow (S : Finset J) (m : ℕ) :
    Real.logb 2 (P.F (diag K S (2 ^ m))) = m * P.δ S := by
  rw [P.F_diag_pow_s, Real.logb_pow]; rfl

end SpectralPoint


/-! ## 水準切り出し（計画 §5.1 の補題 LE、T5〜T8） -/

/-- T5：全 `m ≥ 1` で `a^m ≤ D · m^k · b^m` なら `a ≤ b`。 -/
theorem le_of_pow_le_poly {a b D : ℝ} (hb : 0 ≤ b) (k : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → a ^ m ≤ D * (m : ℝ) ^ k * b ^ m) : a ≤ b := by
  by_contra hab
  push Not at hab
  rcases hb.eq_or_lt with hb0 | hb0
  · have := h 1 le_rfl
    rw [← hb0] at this; simp at this; linarith
  · have h1 := h 1 le_rfl
    simp only [pow_one, Nat.cast_one, one_pow, mul_one] at h1
    have hD : 0 < D := by
      by_contra hD; push Not at hD
      nlinarith
    have hr : 1 < a / b := (one_lt_div hb0).mpr hab
    have ht := tendsto_pow_const_div_const_pow_of_one_lt k hr
    obtain ⟨m, hm1, hm2⟩ :=
      ((ht.eventually (gt_mem_nhds (inv_pos.mpr hD))).and (Filter.eventually_ge_atTop 1)).exists
    have h3 := h m hm2
    have hpos : 0 < (a / b) ^ m := by positivity
    rw [div_lt_iff₀ hpos] at hm1
    have h4 : D * (m : ℝ) ^ k < (a / b) ^ m := by
      have := mul_lt_mul_of_pos_left hm1 hD
      rwa [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at this
    rw [div_pow, lt_div_iff₀ (by positivity)] at h4
    linarith

/-- 水準切り出し：局所的な整数の重み `w` の和が `c` の所だけ残す。 -/
def levelCut {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (c : ℤ) : Tensor K n :=
  fun i => if ∑ j, w j (i j) = c then S i else 0

/-- 側面図 `ω`（各当事者の重みの値）での切り出し。 -/
def profileCut {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (ω : J → ℤ) : Tensor K n :=
  fun i => if ∀ j, w j (i j) = ω j then S i else 0

/-- 台の上で重みの和が 0 以上。 -/
def NonnegOn {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) : Prop :=
  ∀ i, S i ≠ 0 → 0 ≤ ∑ j, w j (i j)

theorem profileCut_restricts {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (ω : J → ℤ) :
    Restricts (profileCut S w ω) S := mask_restricts S (fun j x => w j x = ω j)

theorem levelCut_eq_sum {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (R : ℕ)
    (hw : ∀ j x, |w j x| ≤ R) (c : ℤ) :
    levelCut S w c = ∑ ω ∈ (Fintype.piFinset (fun _ : J => Finset.Icc (-(R : ℤ)) R)).filter
      (fun ω => ∑ j, ω j = c), profileCut S w ω := by
  funext i
  rw [Finset.sum_apply]
  simp only [profileCut]
  have e : ∀ ω : J → ℤ, (∀ j, w j (i j) = ω j) ↔ (fun j => w j (i j)) = ω :=
    fun ω => funext_iff.symm
  simp only [e]
  rw [Finset.sum_ite_eq]
  have hb : ∀ j, -(R : ℤ) ≤ w j (i j) ∧ w j (i j) ≤ R := fun j => abs_le.mp (hw j (i j))
  simp [levelCut, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, hb]

/-- T6：重みが `[-R, R]` に入れば `F(levelCut S w c) ≤ (2R+1)^|J| · F(S)`（計画は当事者ごとの幅
`R_j` で書くが、一様な幅にした）。 -/
theorem SpectralPoint.F_levelCut_le_card (P : SpectralPoint K J) {n : J → ℕ} (S : Tensor K n)
    (w : ∀ j, Fin (n j) → ℤ) (R : ℕ) (hw : ∀ j x, |w j x| ≤ R) (c : ℤ) :
    P.F (levelCut S w c) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ Fintype.card J * P.F S := by
  rw [levelCut_eq_sum S w R hw c]
  refine (P.F_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun ω _ => P.mono _ _ (profileCut_restricts S w ω)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (P.nonneg S)
  have h := Finset.card_filter_le (Fintype.piFinset (fun _ : J => Finset.Icc (-(R : ℤ)) R))
    (fun ω => ∑ j, ω j = c)
  rw [Fintype.card_piFinset] at h
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ] at h
  have e : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [e] at h
  exact_mod_cast h

/-- 形の冪：`pshape n m j = n j ^ m`（再帰で定義して型の付け替えを避ける）。 -/
def pshape (n : J → ℕ) : ℕ → J → ℕ
  | 0 => fun _ => 1
  | m + 1 => fun j => pshape n m j * n j

/-- テンソル冪 `T^{⊗m}`。 -/
def tpow {n : J → ℕ} (T : Tensor K n) : (m : ℕ) → Tensor K (pshape n m)
  | 0 => unitT K
  | m + 1 => tprod (tpow T m) T

/-- 積の重み（因子ごとの重みの和）。 -/
def wprod {n m : J → ℕ} (w : ∀ j, Fin (n j) → ℤ) (w' : ∀ j, Fin (m j) → ℤ) :
    ∀ j, Fin (n j * m j) → ℤ :=
  fun j x => w j (finProdFinEquiv.symm x).1 + w' j (finProdFinEquiv.symm x).2

/-- 冪の重み。 -/
def wpow {n : J → ℕ} (w : ∀ j, Fin (n j) → ℤ) : (m : ℕ) → ∀ j, Fin (pshape n m j) → ℤ
  | 0 => fun _ _ => 0
  | m + 1 => wprod (wpow w m) w

/-- T2：`F(T^{⊗m}) = F(T)^m`。 -/
theorem SpectralPoint.F_tpow (P : SpectralPoint K J) {n : J → ℕ} (T : Tensor K n) (m : ℕ) :
    P.F (tpow T m) = P.F T ^ m := by
  induction m with
  | zero => rw [pow_zero]; exact P.unit
  | succ m ih =>
    show P.F (tprod (tpow T m) T) = _
    rw [P.mul, ih, pow_succ]

theorem cut_mul (x y : K) (s t : ℤ) (hx : x ≠ 0 → 0 ≤ s) (hy : y ≠ 0 → 0 ≤ t) :
    (if s = 0 then x else 0) * (if t = 0 then y else 0) = if s + t = 0 then x * y else 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have h1 := hx hx0
  have h2 := hy hy0
  split_ifs <;> first | (exfalso; omega) | simp

theorem tprod_levelCut {n m : J → ℕ} (S : Tensor K n) (S' : Tensor K m) (w : ∀ j, Fin (n j) → ℤ)
    (w' : ∀ j, Fin (m j) → ℤ) (hS : NonnegOn S w) (hS' : NonnegOn S' w') :
    tprod (levelCut S w 0) (levelCut S' w' 0) = levelCut (tprod S S') (wprod w w') 0 := by
  funext i
  simp only [tprod, levelCut, wprod, Finset.sum_add_distrib]
  exact cut_mul _ _ _ _ (hS _) (hS' _)

theorem nonnegOn_tprod {n m : J → ℕ} {S : Tensor K n} {S' : Tensor K m} {w : ∀ j, Fin (n j) → ℤ}
    {w' : ∀ j, Fin (m j) → ℤ} (hS : NonnegOn S w) (hS' : NonnegOn S' w') :
    NonnegOn (tprod S S') (wprod w w') := by
  intro i hi
  simp only [tprod] at hi
  have h1 := hS _ (left_ne_zero_of_mul hi)
  have h2 := hS' _ (right_ne_zero_of_mul hi)
  simp only [wprod, Finset.sum_add_distrib]
  exact add_nonneg h1 h2

/-- T7：`(levelCut S w 0)^{⊗m} = levelCut (S^{⊗m}) (wpow w m) 0`（台で重みが 0 以上のとき）。 -/
theorem tpow_levelCut {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (hS : NonnegOn S w)
    (m : ℕ) : NonnegOn (tpow S m) (wpow w m) ∧
      tpow (levelCut S w 0) m = levelCut (tpow S m) (wpow w m) 0 := by
  induction m with
  | zero =>
    refine ⟨fun i _ => by simp [wpow], ?_⟩
    funext i; simp [tpow, levelCut, wpow]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨nonnegOn_tprod h1 hS, ?_⟩
    show tprod (tpow (levelCut S w 0) m) (levelCut S w 0) =
      levelCut (tprod (tpow S m) S) (wprod (wpow w m) w) 0
    rw [h2, tprod_levelCut _ _ _ _ h1 hS]

theorem wpow_bound {n : J → ℕ} (w : ∀ j, Fin (n j) → ℤ) (R : ℕ) (hw : ∀ j x, |w j x| ≤ R)
    (m : ℕ) : ∀ j x, |wpow w m j x| ≤ ((m * R : ℕ) : ℤ) := by
  induction m with
  | zero => intro j x; simp [wpow]
  | succ m ih =>
    intro j x
    show |wprod (wpow w m) w j x| ≤ _
    simp only [wprod]
    refine (abs_add_le _ _).trans ?_
    have := ih j (finProdFinEquiv.symm x).1
    have := hw j (finProdFinEquiv.symm x).2
    push_cast at *
    linarith

/-- T8（補題 LE、水準切り出し）：台で重みの和が 0 以上なら、重み 0 の部分 `S₀` について
`F(S₀) ≤ F(S)`。体に条件なし。 -/
theorem SpectralPoint.F_levelCut_le (P : SpectralPoint K J) {n : J → ℕ} (S : Tensor K n)
    (w : ∀ j, Fin (n j) → ℤ) (hS : NonnegOn S w) : P.F (levelCut S w 0) ≤ P.F S := by
  let R : ℕ := ∑ j, ∑ x, (w j x).natAbs
  have hw : ∀ j x, |w j x| ≤ (R : ℤ) := by
    intro j x
    have h1 : (w j x).natAbs ≤ ∑ x, (w j x).natAbs :=
      Finset.single_le_sum (f := fun x => (w j x).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    have h2 : ∑ x, (w j x).natAbs ≤ R :=
      Finset.single_le_sum (f := fun j => ∑ x, (w j x).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1.trans h2
  refine le_of_pow_le_poly (P.nonneg _) (D := ((2 * R + 1 : ℕ) : ℝ) ^ Fintype.card J)
    (Fintype.card J) fun m hm => ?_
  obtain ⟨_, hE⟩ := tpow_levelCut S w hS m
  rw [← P.F_tpow, hE, ← P.F_tpow]
  refine (P.F_levelCut_le_card (tpow S m) (wpow w m) (m * R) (wpow_bound w R hw m) 0).trans ?_
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : ((2 * (m * R) + 1 : ℕ) : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) * m := by push_cast; nlinarith
  have hF := P.nonneg (tpow S m)
  calc ((2 * (m * R) + 1 : ℕ) : ℝ) ^ Fintype.card J * P.F (tpow S m)
      ≤ (((2 * R + 1 : ℕ) : ℝ) * m) ^ Fintype.card J * P.F (tpow S m) := by gcongr
    _ = _ := by rw [mul_pow]


/-! ## 段 3：係数抽出による制限（計画 T9・T10） -/

/-- T9：相異なる `L` 点 `α` に対し、係数 `c` があって次数 `< L` の単項式 `t^e` で
`∑ s, c s * α s ^ e = [e = d]`（Vandermonde 行列の逆の第 `d` 行）。 -/
theorem vandermonde_coeff {L : ℕ} (α : Fin L → K) (hα : Function.Injective α) (d : Fin L) :
    ∃ c : Fin L → K, ∀ e : Fin L, ∑ s, c s * α s ^ (e : ℕ) = if e = d then 1 else 0 := by
  have hV : IsUnit (Matrix.vandermonde α).det := by
    rw [isUnit_iff_ne_zero]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hα
  refine ⟨fun s => (Matrix.vandermonde α)⁻¹ d s, fun e => ?_⟩
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ hV) d) e
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] at this
  rw [this]
  by_cases h : e = d
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- 目標の添字 `(x, y)`・源の添字 `(a, b)`（値）で書いた局所核から作る行列。 -/
def kerMat {n₁ n₂ m₁ m₂ : J → ℕ} (κ : J → ℕ → ℕ → ℕ → ℕ → K) (j : J) :
    Matrix (Fin (n₁ j * n₂ j)) (Fin (m₁ j * m₂ j)) K :=
  fun x k => κ j (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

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

/-- 対角の積 `diag A q ⊗ diag U L` を局所核で縮約すると、共通ラベル `(h, s)` の和になる。 -/
theorem contract_tprod_diag {n₁ n₂ : J → ℕ} {A U : Finset J} (hA : A.Nonempty) (hU : U.Nonempty)
    (q L : ℕ) (κ : J → ℕ → ℕ → ℕ → ℕ → K) (i' : ∀ j, Fin (n₁ j * n₂ j)) :
    ∑ i, (∏ j, kerMat (n₁ := n₁) (n₂ := n₂) (m₁ := diagShape A q) (m₂ := diagShape U L) κ j
        (i' j) (i j)) * tprod (diag K A q) (diag K U L) i
      = ∑ h ∈ range q, ∑ s ∈ range L, ∏ j, κ j (finProdFinEquiv.symm (i' j)).1
          (finProdFinEquiv.symm (i' j)).2 (if j ∈ A then h else 0) (if j ∈ U then s else 0) := by
  rw [contract_of_sum _ (range q ×ˢ range L)
    (fun p j (k : Fin (diagShape A q j * diagShape U L j)) =>
      dker (K := K) A p.1 j (finProdFinEquiv.symm k).1 * dker (K := K) U p.2 j (finProdFinEquiv.symm k).2)
    (tprod_eq_sum _ _ _ _ (fun s j k => dker A s j k) (fun s j k => dker U s j k)
      (diag_eq_sum hA le_rfl) (diag_eq_sum hU le_rfl)), Finset.sum_product]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun s hs =>
    Finset.prod_congr rfl fun j _ => ?_
  rw [sum_finProd]
  simp only [kerMat, Equiv.symm_apply_apply]
  have e1 : ∀ y : Fin (diagShape A q j),
      (∑ z : Fin (diagShape U L j), κ j (finProdFinEquiv.symm (i' j)).1
          (finProdFinEquiv.symm (i' j)).2 y z * (dker (K := K) A h j y * dker (K := K) U s j z))
        = κ j (finProdFinEquiv.symm (i' j)).1 (finProdFinEquiv.symm (i' j)).2 y
            (if j ∈ U then s else 0) * dker (K := K) A h j y := by
    intro y
    rw [← sum_dker (S := U) (Finset.mem_range.mp hs) j (fun z => κ j (finProdFinEquiv.symm (i' j)).1
      (finProdFinEquiv.symm (i' j)).2 y z * dker (K := K) A h j y)]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [Finset.sum_congr rfl fun y _ => e1 y]
  exact sum_dker (K := K) (S := A) (Finset.mem_range.mp hh) j (fun y => κ j
    (finProdFinEquiv.symm (i' j)).1 (finProdFinEquiv.symm (i' j)).2 y (if j ∈ U then s else 0))

/-- 段 3 の指数。当事者 `j`、目標の添字の値 `(x, y)`（`x` は第 1 成分、`z` では `g`）、
共通ラベル `h` の値 `a`。`r = |I|`。 -/
def copyEx (I : Finset J) (i₀ z : J) (q : ℕ) (j : J) (x y a : ℕ) : ℕ :=
  (if j = i₀ then (q - 1 - a) + (I.card - 1) * y else 0) +
  (if j ∈ I.erase i₀ then q - 1 - y else 0) + (if j = z then x else 0)

variable (K) in
/-- 段 3 の出力 `T_1`（計画の `copyT`）。形は `diag (A ∪ {z}) q ⊗ diag I q` と同じ。
成分は「`A` 上で第 1 成分が一致」かつ「指数の和 `= r(q-1)`」の指示関数。
計画は整数の等式 `g = h + Σ_{j∈I∖i₀} v_j − (r−1) v_{i₀}` で書くが、ここでは同値な自然数の
指数の等式で定義した（同値性は `copyT_levelCut` の証明の中で使う）。 -/
def copyT (A I : Finset J) (i₀ z : J) (q : ℕ) :
    Tensor K (fun j => diagShape (A ∪ {z}) q j * diagShape I q j) :=
  fun i => if (∀ j ∈ A, ∀ k ∈ A, ((finProdFinEquiv.symm (i j)).1 : ℕ) = (finProdFinEquiv.symm (i k)).1)
      ∧ ∑ j, copyEx I i₀ z q j (finProdFinEquiv.symm (i j)).1 (finProdFinEquiv.symm (i j)).2
          (finProdFinEquiv.symm (i i₀)).1 = I.card * (q - 1)
    then 1 else 0

/-- 段 3 の局所核（`c` は補間の重み、`α` は評価点）。 -/
def copyKer (A I : Finset J) (i₀ z : J) (q : ℕ) (c α : ℕ → K) (j : J) (x y a b : ℕ) : K :=
  (if j ∈ A then (if x = a then 1 else 0) else 1) * (if j = i₀ then c b else 1) *
    α b ^ copyEx I i₀ z q j x y a

theorem sum_copyEx (I : Finset J) (i₀ z : J) (q : ℕ) (X Y : J → ℕ) (a : ℕ) :
    ∑ j, copyEx I i₀ z q j (X j) (Y j) a =
      ((q - 1 - a) + (I.card - 1) * Y i₀) + ∑ j ∈ I.erase i₀, (q - 1 - Y j) + X z := by
  simp only [copyEx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_mem, Finset.univ_inter]

theorem sum_copyEx_le (I : Finset J) (i₀ z : J) (hi₀ : i₀ ∈ I) (q : ℕ) (X Y : J → ℕ) (a : ℕ)
    (hY : Y i₀ ≤ q - 1) (hX : X z ≤ q - 1) :
    ∑ j, copyEx I i₀ z q j (X j) (Y j) a ≤ 2 * I.card * (q - 1) := by
  rw [sum_copyEx I i₀ z]
  have hs : ∑ j ∈ I.erase i₀, (q - 1 - Y j) ≤ (I.card - 1) * (q - 1) := by
    rw [← Finset.card_erase_of_mem hi₀]
    exact Finset.sum_le_card_nsmul _ _ _ (fun j _ => Nat.sub_le _ _)
  obtain ⟨r', hr'⟩ : ∃ r', I.card = r' + 1 := ⟨I.card - 1, by
    have := Finset.card_pos.mpr ⟨i₀, hi₀⟩; omega⟩
  rw [hr', Nat.add_sub_cancel] at hs ⊢
  have h1 := Nat.mul_le_mul_left r' hY
  have h2 : q - 1 - a ≤ q - 1 := Nat.sub_le _ _
  nlinarith

/-- 段 3 の縮約の値（共通ラベル `h, s` の和を実行したもの）。 -/
theorem copy_sum_eval {A I : Finset J} {i₀ z : J} (hIA : I ⊆ A) (hi₀ : i₀ ∈ I)
    {q L : ℕ} (c α : ℕ → K)
    (hvan : ∀ e < L, ∑ s ∈ range L, c s * α s ^ e = if e = I.card * (q - 1) then 1 else 0)
    (X Y : J → ℕ) (hX0 : X i₀ < q) (hbound : ∀ h < q, ∑ j, copyEx I i₀ z q j (X j) (Y j) h < L) :
    ∑ h ∈ range q, ∑ s ∈ range L, ∏ j, copyKer A I i₀ z q c α j (X j) (Y j)
        (if j ∈ A then h else 0) (if j ∈ I ∪ {z} then s else 0)
      = if (∀ j ∈ A, ∀ k ∈ A, X j = X k) ∧ ∑ j, copyEx I i₀ z q j (X j) (Y j) (X i₀) =
          I.card * (q - 1) then 1 else 0 := by
  have hi₀A : i₀ ∈ A := hIA hi₀
  have hi₀U : i₀ ∈ I ∪ {z} := Finset.mem_union_left _ hi₀
  have hprod : ∀ h s, ∏ j, copyKer A I i₀ z q c α j (X j) (Y j)
      (if j ∈ A then h else 0) (if j ∈ I ∪ {z} then s else 0)
      = (if ∀ j ∈ A, X j = h then 1 else 0) *
          (c s * α s ^ ∑ j, copyEx I i₀ z q j (X j) (Y j) h) := by
    intro h s
    simp only [copyKer, Finset.prod_mul_distrib]
    rw [mul_assoc]
    congr 1
    · have : ∀ j, (if j ∈ A then (if X j = (if j ∈ A then h else 0) then (1 : K) else 0) else 1)
          = if (j ∈ A → X j = h) then 1 else 0 := by
        intro j; by_cases hj : j ∈ A <;> simp [hj]
      rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_boole]
      simp
    · congr 1
      · rw [Finset.prod_ite_eq']; simp [hi₀]
      · rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hjU : j ∈ I ∪ {z}
        · rw [if_pos hjU]
          congr 1
          by_cases hj0 : j = i₀
          · subst hj0; simp [copyEx, hi₀A]
          · simp [copyEx, hj0]
        · have h1 : j ≠ i₀ := fun e => hjU (e ▸ hi₀U)
          have h2 : j ∉ I.erase i₀ := fun e => hjU (Finset.mem_union_left _ (Finset.mem_of_mem_erase e))
          have h3 : j ≠ z := fun e => hjU (by simp [e])
          simp [copyEx, h1, h2, h3]
  simp only [hprod]
  rw [Finset.sum_congr rfl fun h hh => by
    rw [show (∑ s ∈ range L, (if ∀ j ∈ A, X j = h then (1 : K) else 0) *
        (c s * α s ^ ∑ j, copyEx I i₀ z q j (X j) (Y j) h)) =
        (if ∀ j ∈ A, X j = h then (1 : K) else 0) *
        ∑ s ∈ range L, c s * α s ^ ∑ j, copyEx I i₀ z q j (X j) (Y j) h from
      (Finset.mul_sum _ _ _).symm, hvan _ (hbound h (Finset.mem_range.mp hh))]]
  by_cases hall : ∀ j ∈ A, ∀ k ∈ A, X j = X k
  · rw [Finset.sum_eq_single (X i₀)]
    · have : ∀ j ∈ A, X j = X i₀ := fun j hj => hall j hj i₀ hi₀A
      rw [if_pos this, one_mul]
      by_cases hE : ∑ j, copyEx I i₀ z q j (X j) (Y j) (X i₀) = I.card * (q - 1)
      · rw [if_pos hE, if_pos ⟨hall, hE⟩]
      · rw [if_neg hE, if_neg (fun e => hE e.2)]
    · intro h _ hne
      have : ¬ ∀ j ∈ A, X j = h := fun e => hne (e i₀ hi₀A).symm
      simp [this]
    · intro hn; exact absurd (Finset.mem_range.mpr hX0) hn
  · rw [if_neg (fun e => hall e.1)]
    refine Finset.sum_eq_zero fun h _ => ?_
    have : ¬ ∀ j ∈ A, X j = h := fun e => hall fun j hj k hk => by rw [e j hj, e k hk]
    simp [this]

/-- T10（段 3）：`I ⊆ A`、`i₀ ∈ I`、`K` に相異なる `L > 2r(q-1)` 個の元があれば
`copyT A I i₀ z q ≤ diag A q ⊗ diag (I ∪ {z}) L`。 -/
theorem copyT_restricts {A I : Finset J} {i₀ z : J} (hIA : I ⊆ A) (hi₀ : i₀ ∈ I)
    {q : ℕ} (hq : 1 ≤ q) {L : ℕ} (hL : 2 * I.card * (q - 1) < L) (α : Fin L → K)
    (hα : Function.Injective α) :
    Restricts (copyT K A I i₀ z q) (tprod (diag K A q) (diag K (I ∪ {z}) L)) := by
  have hdL : I.card * (q - 1) < L := by
    refine lt_of_le_of_lt ?_ hL
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ two_pos
  obtain ⟨c, hc⟩ := vandermonde_coeff α hα ⟨I.card * (q - 1), hdL⟩
  let α' : ℕ → K := fun b => if hb : b < L then α ⟨b, hb⟩ else 0
  let c' : ℕ → K := fun b => if hb : b < L then c ⟨b, hb⟩ else 0
  have hvan : ∀ e < L, ∑ s ∈ range L, c' s * α' s ^ e =
      if e = I.card * (q - 1) then 1 else 0 := by
    intro e he
    rw [Finset.sum_range (fun s => c' s * α' s ^ e)]
    have := hc ⟨e, he⟩
    simp only [c', α', Fin.is_lt, dif_pos, Fin.eta]
    rw [this]
    by_cases h : e = I.card * (q - 1)
    · simp [h]
    · rw [if_neg h, if_neg (fun e' => h (by simpa using congrArg Fin.val e'))]
  refine ⟨kerMat (copyKer A I i₀ z q c' α'), fun i' => ?_⟩
  rw [contract_tprod_diag ⟨i₀, hIA hi₀⟩ ⟨z, by simp⟩ q L _ i']
  have hdim1 : ∀ j, ((finProdFinEquiv.symm (i' j)).1 : ℕ) < diagShape (A ∪ {z}) q j :=
    fun j => (finProdFinEquiv.symm (i' j)).1.2
  have hdim2 : ∀ j, ((finProdFinEquiv.symm (i' j)).2 : ℕ) < diagShape I q j :=
    fun j => (finProdFinEquiv.symm (i' j)).2.2
  have hX0 : ((finProdFinEquiv.symm (i' i₀)).1 : ℕ) < q := by
    have := hdim1 i₀; simpa [diagShape, hIA hi₀] using this
  have hXz : ((finProdFinEquiv.symm (i' z)).1 : ℕ) ≤ q - 1 := by
    have := hdim1 z
    have h1 : diagShape (A ∪ {z}) q z = q := by simp [diagShape]
    omega
  have hY0 : ((finProdFinEquiv.symm (i' i₀)).2 : ℕ) ≤ q - 1 := by
    have := hdim2 i₀
    have h2 : diagShape I q i₀ = q := by simp [diagShape, hi₀]
    omega
  exact (copy_sum_eval hIA hi₀ c' α' hvan (fun j => ((finProdFinEquiv.symm (i' j)).1 : ℕ))
    (fun j => ((finProdFinEquiv.symm (i' j)).2 : ℕ)) hX0
    (fun h _ => lt_of_le_of_lt (sum_copyEx_le I i₀ z hi₀ q _ _ h hY0 hXz) hL)).symm


/-! ## 段 4・5：重み 0 の部分の同定（計画 T11） -/

/-- 計画 §5.1 の定数 `N = (r-1)(q-1)^2 + 1`（`r - 1 = |I ∖ {i₀}|`）。 -/
def copyN (I : Finset J) (i₀ : J) (q : ℕ) : ℤ := ((I.erase i₀).card : ℤ) * ((q : ℤ) - 1) ^ 2 + 1

/-- 段 4・5 をまとめた重み（計画 §5.1）。`x` は第 1 成分（`z` では `g`、`I` では `h`）、
`y` は第 2 成分（`v_j`）。 -/
def copyWt (I : Finset J) (i₀ z : J) (q : ℕ) (j : J) (x y : ℤ) : ℤ :=
  (if j = z then copyN I i₀ q * x ^ 2 else 0) +
  (if j = i₀ then copyN I i₀ q * (-x ^ 2 + 2 * ((I.erase i₀).card : ℤ) * x * y) -
    ((I.erase i₀).card : ℤ) * y ^ 2 else 0) +
  (if j ∈ I.erase i₀ then -2 * copyN I i₀ q * x * y + y ^ 2 else 0)

/-- `copyT` の形の上の重み。 -/
def copyW (A I : Finset J) (i₀ z : J) (q : ℕ) :
    ∀ j, Fin (diagShape (A ∪ {z}) q j * diagShape I q j) → ℤ :=
  fun j x => copyWt I i₀ z q j ((finProdFinEquiv.symm x).1 : ℕ) ((finProdFinEquiv.symm x).2 : ℕ)

/-- 段 4・5 の整数の恒等式と評価（計画 §5.1 の場合分け）。`W` は重みの和。 -/
theorem copy_int {N r g h y0 P1 P2 c Q : ℤ} (hN : N = r * c ^ 2 + 1) (hr : 0 ≤ r) (hy0 : 0 ≤ y0)
    (hyc : y0 ≤ c) (hKE : P1 = r * y0 + (g - h)) (hQ : Q = P2 - 2 * y0 * P1 + r * y0 ^ 2)
    (hP2 : 0 ≤ P2) :
    (g = h → N * g ^ 2 + (N * (-h ^ 2 + 2 * r * h * y0) - r * y0 ^ 2) + (-2 * N * h * P1 + P2) = Q) ∧
    (g ≠ h → 1 ≤ N * g ^ 2 + (N * (-h ^ 2 + 2 * r * h * y0) - r * y0 ^ 2) + (-2 * N * h * P1 + P2)) := by
  have hW : N * g ^ 2 + (N * (-h ^ 2 + 2 * r * h * y0) - r * y0 ^ 2) + (-2 * N * h * P1 + P2) =
      N * (g - h) ^ 2 + P2 - r * y0 ^ 2 := by rw [hKE]; ring
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [hW, hQ, hKE, e]; ring
  · have h0 : 0 < (g - h) ^ 2 := by positivity [sub_ne_zero.mpr e]
    have h1 : 1 ≤ (g - h) ^ 2 := h0
    have h3 : y0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hy0 hyc 2
    have h4 : r * y0 ^ 2 ≤ r * c ^ 2 := mul_le_mul_of_nonneg_left h3 hr
    have hN0 : 0 ≤ N := by rw [hN]; nlinarith [mul_nonneg hr (sq_nonneg c)]
    have h5 : N * 1 ≤ N * (g - h) ^ 2 := mul_le_mul_of_nonneg_left h1 hN0
    rw [hW]; linarith

/-- 段 4・5 の整数の計算：`copyT` の台の上で重みの和は 0 以上、0 になるのは
`g = h` かつ `I` 上の `v_j` がすべて等しいときだけ。 -/
theorem copy_arith {A I : Finset J} {i₀ z : J} (hIA : I ⊆ A) (hi₀ : i₀ ∈ I) {q : ℕ} (hq : 1 ≤ q)
    (X Y : J → ℕ) (hA : ∀ j ∈ A, X j = X i₀) (hX0 : X i₀ ≤ q - 1) (hY : ∀ j ∈ I, Y j ≤ q - 1)
    (hE : ∑ j, copyEx I i₀ z q j (X j) (Y j) (X i₀) = I.card * (q - 1)) :
    0 ≤ ∑ j, copyWt I i₀ z q j (X j) (Y j) ∧
      (∑ j, copyWt I i₀ z q j (X j) (Y j) = 0 ↔ X z = X i₀ ∧ ∀ j ∈ I, Y j = Y i₀) := by
  have hcard : I.card = (I.erase i₀).card + 1 := (Finset.card_erase_add_one hi₀).symm
  have e1 : ∑ j ∈ I.erase i₀, (q - 1 - Y j) + ∑ j ∈ I.erase i₀, Y j =
      (I.erase i₀).card * (q - 1) := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun j hj => show q - 1 - Y j + Y j = q - 1 by
      have := hY j (Finset.mem_of_mem_erase hj); omega]
    rw [Finset.sum_const, smul_eq_mul]
  rw [sum_copyEx, hcard, Nat.add_sub_cancel, add_mul, one_mul] at hE
  have hKEn : ∑ j ∈ I.erase i₀, Y j + X i₀ = (I.erase i₀).card * Y i₀ + X z := by omega
  have hKE : ∑ j ∈ I.erase i₀, (Y j : ℤ) =
      ((I.erase i₀).card : ℤ) * (Y i₀ : ℤ) + ((X z : ℤ) - (X i₀ : ℤ)) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hKEn
    push_cast at this
    linarith
  have hs : ∑ j ∈ I.erase i₀, -2 * copyN I i₀ q * (X j : ℤ) * (Y j : ℤ) =
      -2 * copyN I i₀ q * (X i₀ : ℤ) * ∑ j ∈ I.erase i₀, (Y j : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hA j (hIA (Finset.mem_of_mem_erase hj))]
  have hW : ∑ j, copyWt I i₀ z q j (X j) (Y j) =
      copyN I i₀ q * (X z : ℤ) ^ 2 + (copyN I i₀ q * (-(X i₀ : ℤ) ^ 2 +
        2 * ((I.erase i₀).card : ℤ) * (X i₀ : ℤ) * (Y i₀ : ℤ)) - ((I.erase i₀).card : ℤ) *
        (Y i₀ : ℤ) ^ 2) + (-2 * copyN I i₀ q * (X i₀ : ℤ) * ∑ j ∈ I.erase i₀, (Y j : ℤ) +
        ∑ j ∈ I.erase i₀, (Y j : ℤ) ^ 2) := by
    simp only [copyWt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter]
    rw [hs]
  have hQ : ∑ j ∈ I.erase i₀, ((Y j : ℤ) - (Y i₀ : ℤ)) ^ 2 =
      ∑ j ∈ I.erase i₀, (Y j : ℤ) ^ 2 - 2 * (Y i₀ : ℤ) * ∑ j ∈ I.erase i₀, (Y j : ℤ) +
        ((I.erase i₀).card : ℤ) * (Y i₀ : ℤ) ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => show ((Y j : ℤ) - (Y i₀ : ℤ)) ^ 2 =
        (Y j : ℤ) ^ 2 - 2 * (Y i₀ : ℤ) * (Y j : ℤ) + (Y i₀ : ℤ) ^ 2 by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  have hQ0 : 0 ≤ ∑ j ∈ I.erase i₀, ((Y j : ℤ) - (Y i₀ : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hP20 : 0 ≤ ∑ j ∈ I.erase i₀, (Y j : ℤ) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hyc : (Y i₀ : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast hY i₀ hi₀
  have hN : copyN I i₀ q = ((I.erase i₀).card : ℤ) * (((q - 1 : ℕ) : ℤ)) ^ 2 + 1 := by
    rw [copyN]; push_cast [Nat.cast_sub hq]; ring
  obtain ⟨hEq, hNe⟩ := copy_int hN (Nat.cast_nonneg _) (Nat.cast_nonneg _) hyc hKE hQ hP20
  rw [hW]
  refine ⟨?_, ?_, ?_⟩
  · by_cases e : (X z : ℤ) = X i₀
    · rw [hEq e]; exact hQ0
    · linarith [hNe e]
  · intro hW0
    have e : (X z : ℤ) = X i₀ := by
      by_contra e; linarith [hNe e]
    refine ⟨by exact_mod_cast e, fun j hj => ?_⟩
    by_cases hj0 : j = i₀
    · rw [hj0]
    · rw [hEq e] at hW0
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg ((Y j : ℤ) - (Y i₀ : ℤ)))).mp hW0 j
        (Finset.mem_erase.mpr ⟨hj0, hj⟩)
      have : (Y j : ℤ) = Y i₀ := by nlinarith
      exact_mod_cast this
  · rintro ⟨e1, e2⟩
    have e : (X z : ℤ) = X i₀ := by rw [e1]
    rw [hEq e]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [e2 j (Finset.mem_of_mem_erase hj)]; ring

/-- T11（段 4・5）：`copyT` の台で重み `copyW` の和は 0 以上、重み 0 の部分は
`diag (A ∪ {z}) q ⊗ diag I q`。 -/
theorem copyT_levelCut {A I : Finset J} {i₀ z : J} (hIA : I ⊆ A) (hi₀ : i₀ ∈ I) {q : ℕ}
    (hq : 1 ≤ q) :
    NonnegOn (copyT K A I i₀ z q) (copyW A I i₀ z q) ∧
      levelCut (copyT K A I i₀ z q) (copyW A I i₀ z q) 0 =
        tprod (diag K (A ∪ {z}) q) (diag K I q) := by
  have hi₀A : i₀ ∈ A := hIA hi₀
  -- 添字の値の範囲
  have hX : ∀ i : ∀ j, Fin (diagShape (A ∪ {z}) q j * diagShape I q j), ∀ j ∈ A ∪ {z},
      ((finProdFinEquiv.symm (i j)).1 : ℕ) ≤ q - 1 := by
    intro i j hj
    have := (finProdFinEquiv.symm (i j)).1.2
    have e : diagShape (A ∪ {z}) q j = q := by simp only [diagShape, if_pos hj]
    omega
  have hYb : ∀ i : ∀ j, Fin (diagShape (A ∪ {z}) q j * diagShape I q j), ∀ j ∈ I,
      ((finProdFinEquiv.symm (i j)).2 : ℕ) ≤ q - 1 := by
    intro i j hj
    have := (finProdFinEquiv.symm (i j)).2.2
    have e : diagShape I q j = q := by simp only [diagShape, if_pos hj]
    omega
  have harith := fun (i : ∀ j, Fin (diagShape (A ∪ {z}) q j * diagShape I q j))
      (hA : ∀ j ∈ A, ∀ k ∈ A, ((finProdFinEquiv.symm (i j)).1 : ℕ) = (finProdFinEquiv.symm (i k)).1)
      (hE : ∑ j, copyEx I i₀ z q j (finProdFinEquiv.symm (i j)).1 (finProdFinEquiv.symm (i j)).2
          (finProdFinEquiv.symm (i i₀)).1 = I.card * (q - 1)) =>
    copy_arith (z := z) hIA hi₀ hq (fun j => ((finProdFinEquiv.symm (i j)).1 : ℕ))
      (fun j => ((finProdFinEquiv.symm (i j)).2 : ℕ)) (fun j hj => hA j hj i₀ hi₀A)
      (hX i i₀ (Finset.mem_union_left _ hi₀A)) (hYb i) hE
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold copyT at hi
    split_ifs at hi with hc
    · exact_mod_cast (harith i hc.1 hc.2).1
    · exact absurd rfl hi
  · funext i
    simp only [levelCut, tprod, diag]
    unfold copyT
    by_cases hc : (∀ j ∈ A, ∀ k ∈ A, ((finProdFinEquiv.symm (i j)).1 : ℕ) =
        (finProdFinEquiv.symm (i k)).1) ∧ ∑ j, copyEx I i₀ z q j (finProdFinEquiv.symm (i j)).1
          (finProdFinEquiv.symm (i j)).2 (finProdFinEquiv.symm (i i₀)).1 = I.card * (q - 1)
    · rw [if_pos hc]
      have hiff := (harith i hc.1 hc.2).2
      have hW : ∑ j, copyW A I i₀ z q j (i j) = ∑ j, copyWt I i₀ z q j
          ((finProdFinEquiv.symm (i j)).1 : ℕ) ((finProdFinEquiv.symm (i j)).2 : ℕ) := rfl
      rw [hW]
      have t1 : (∀ j ∈ A ∪ {z}, ∀ k ∈ A ∪ {z}, ((finProdFinEquiv.symm (i j)).1 : ℕ) =
          (finProdFinEquiv.symm (i k)).1) ↔
          ((finProdFinEquiv.symm (i z)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1 := by
        constructor
        · intro h; exact h z (by simp) i₀ (Finset.mem_union_left _ hi₀A)
        · intro h j hj k hk
          have hj' : ((finProdFinEquiv.symm (i j)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1 := by
            rcases Finset.mem_union.mp hj with hj | hj
            · exact hc.1 j hj i₀ hi₀A
            · rw [Finset.mem_singleton.mp hj]; exact h
          have hk' : ((finProdFinEquiv.symm (i k)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1 := by
            rcases Finset.mem_union.mp hk with hk | hk
            · exact hc.1 k hk i₀ hi₀A
            · rw [Finset.mem_singleton.mp hk]; exact h
          rw [hj', hk']
      have t2 : (∀ j ∈ I, ∀ k ∈ I, ((finProdFinEquiv.symm (i j)).2 : ℕ) =
          (finProdFinEquiv.symm (i k)).2) ↔
          ∀ j ∈ I, ((finProdFinEquiv.symm (i j)).2 : ℕ) = (finProdFinEquiv.symm (i i₀)).2 := by
        constructor
        · intro h j hj; exact h j hj i₀ hi₀
        · intro h j hj k hk; rw [h j hj, h k hk]
      by_cases hz0 : ∑ j, copyWt I i₀ z q j ((finProdFinEquiv.symm (i j)).1 : ℕ)
          ((finProdFinEquiv.symm (i j)).2 : ℕ) = 0
      · obtain ⟨a1, a2⟩ := hiff.mp hz0
        rw [if_pos hz0, if_pos (t1.mpr a1), if_pos (t2.mpr a2), mul_one]
      · rw [if_neg hz0]
        by_cases a1 : ((finProdFinEquiv.symm (i z)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1
        · have a2 : ¬ ∀ j ∈ I, ((finProdFinEquiv.symm (i j)).2 : ℕ) =
              (finProdFinEquiv.symm (i i₀)).2 := fun a2 => hz0 (hiff.mpr ⟨a1, a2⟩)
          rw [if_neg (fun h => a2 (t2.mp h)), mul_zero]
        · rw [if_neg (fun h => a1 (t1.mp h)), zero_mul]
    · rw [if_neg hc, ite_self]
      symm
      by_contra hne
      have hne' : (∀ j ∈ A ∪ {z}, ∀ k ∈ A ∪ {z}, ((finProdFinEquiv.symm (i j)).1 : ℕ) =
          (finProdFinEquiv.symm (i k)).1) ∧ (∀ j ∈ I, ∀ k ∈ I, ((finProdFinEquiv.symm (i j)).2 : ℕ) =
          (finProdFinEquiv.symm (i k)).2) := by
        by_contra h'
        rw [not_and_or] at h'
        rcases h' with h' | h'
        · exact hne (by rw [if_neg h', zero_mul])
        · exact hne (by rw [if_neg h', mul_zero])
      apply hc
      refine ⟨fun j hj k hk => hne'.1 j (Finset.mem_union_left _ hj) k
        (Finset.mem_union_left _ hk), ?_⟩
      rw [sum_copyEx]
      have hg : ((finProdFinEquiv.symm (i z)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1 :=
        hne'.1 z (by simp) i₀ (Finset.mem_union_left _ hi₀A)
      have hv : ∀ j ∈ I.erase i₀, ((finProdFinEquiv.symm (i j)).2 : ℕ) =
          (finProdFinEquiv.symm (i i₀)).2 :=
        fun j hj => hne'.2 j (Finset.mem_of_mem_erase hj) i₀ hi₀
      rw [Finset.sum_congr rfl fun j hj => by rw [hv j hj], Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem hi₀, hg]
      have b1 := hX i i₀ (Finset.mem_union_left _ hi₀A)
      have b2 := hYb i i₀ hi₀
      have hc1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      obtain ⟨r', hr'⟩ : ∃ r', I.card = r' + 1 := ⟨I.card - 1, by omega⟩
      rw [hr', Nat.add_sub_cancel, add_mul, one_mul]
      have : r' * ((finProdFinEquiv.symm (i i₀)).2 : ℕ) +
          r' * (q - 1 - ((finProdFinEquiv.symm (i i₀)).2 : ℕ)) = r' * (q - 1) := by
        rw [← mul_add]; congr 1; omega
      omega

/-! ## 1 点の拡大と劣モジュラ性（計画 T12・T17〜T19） -/

/-- T12：`I ⊆ A`、`i₀ ∈ I` のとき
`F(diag (A ∪ {z}) q) · F(diag I q) ≤ F(diag A q) · F(diag (I ∪ {z}) (2r(q-1)+1))`。
**原典に無い限定**：`[Infinite K]`（段 3 の補間に相異なる `2r(q-1)+1` 個の元を使うため。
有限体への降下（計画 T13〜T15）は未証明）。 -/
theorem SpectralPoint.F_copy_le [Infinite K] (P : SpectralPoint K J) {A I : Finset J} {i₀ z : J}
    (hIA : I ⊆ A) (hi₀ : i₀ ∈ I) {q : ℕ} (hq : 1 ≤ q) :
    P.F (diag K (A ∪ {z}) q) * P.F (diag K I q) ≤
      P.F (diag K A q) * P.F (diag K (I ∪ {z}) (2 * I.card * (q - 1) + 1)) := by
  obtain ⟨hnn, hlc⟩ := copyT_levelCut (K := K) (z := z) hIA hi₀ hq
  rw [← P.mul, ← P.mul, ← hlc]
  refine (P.F_levelCut_le _ _ hnn).trans (P.mono _ _ ?_)
  exact copyT_restricts hIA hi₀ hq (Nat.lt_succ_self _) (fun s => Infinite.natEmbedding K s)
    (fun a b h => Fin.ext ((Infinite.natEmbedding K).injective h))

/-- T17（1 点の拡大）：`I ⊆ A`、`I ≠ ∅` のとき `δ(A ∪ {z}) + δ(I) ≤ δ(A) + δ(I ∪ {z})`。
**原典に無い限定**：`[Infinite K]`。 -/
theorem SpectralPoint.delta_step [Infinite K] (P : SpectralPoint K J) {A I : Finset J} (z : J)
    (hIA : I ⊆ A) (hI : I.Nonempty) :
    P.δ (A ∪ {z}) + P.δ I ≤ P.δ A + P.δ (I ∪ {z}) := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hA : A.Nonempty := ⟨i₀, hIA hi₀⟩
  have hAz : (A ∪ {z}).Nonempty := ⟨z, by simp⟩
  have hIz : (I ∪ {z}).Nonempty := ⟨z, by simp⟩
  set C : ℕ := 2 * I.card + 1 with hC
  have pos : ∀ {S : Finset J}, S.Nonempty → 0 < P.F (diag K S 2) := fun hS =>
    lt_of_lt_of_le one_pos (P.F_diag_ge_one hS one_le_two)
  have key : P.F (diag K (A ∪ {z}) 2) * P.F (diag K I 2) ≤
      P.F (diag K A 2) * P.F (diag K (I ∪ {z}) 2) := by
    refine le_of_pow_le_poly (D := P.F (diag K (I ∪ {z}) C))
      (mul_nonneg (P.nonneg _) (P.nonneg _)) 0 fun m _ => ?_
    have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1 := P.F_copy_le (z := z) hIA hi₀ hq
    have hL : 2 * I.card * (2 ^ m - 1) + 1 ≤ C * 2 ^ m := by
      rw [hC, Nat.mul_sub, mul_one, add_mul, one_mul]
      have : 2 * I.card ≤ 2 * I.card * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have h2 := P.mono _ _ (diag_restricts_le (K := K) hIz hL)
    rw [P.F_diag_mul_s] at h2
    rw [mul_pow, mul_pow, pow_zero, mul_one, ← P.F_diag_pow_s, ← P.F_diag_pow_s, ← P.F_diag_pow_s,
      ← P.F_diag_pow_s]
    calc P.F (diag K (A ∪ {z}) (2 ^ m)) * P.F (diag K I (2 ^ m))
        ≤ P.F (diag K A (2 ^ m)) * P.F (diag K (I ∪ {z}) (2 * I.card * (2 ^ m - 1) + 1)) := h1
      _ ≤ P.F (diag K A (2 ^ m)) * (P.F (diag K (I ∪ {z}) C) * P.F (diag K (I ∪ {z}) (2 ^ m))) :=
          mul_le_mul_of_nonneg_left h2 (P.nonneg _)
      _ = _ := by ring
  have hl := Real.logb_le_logb_of_le one_lt_two (mul_pos (pos hAz) (pos ⟨i₀, hi₀⟩)) key
  rw [Real.logb_mul (pos hAz).ne' (pos ⟨i₀, hi₀⟩).ne',
    Real.logb_mul (pos hA).ne' (pos hIz).ne'] at hl
  exact hl

/-- T18（望遠鏡和）：`I ⊆ A`、`I ≠ ∅` のとき、任意の有限集合 `C` に対し
`δ(A ∪ C) + δ(I) ≤ δ(A) + δ(I ∪ C)`。**原典に無い限定**：`[Infinite K]`。 -/
theorem SpectralPoint.delta_telescope [Infinite K] (P : SpectralPoint K J) {A I : Finset J}
    (hIA : I ⊆ A) (hI : I.Nonempty) (C : Finset J) :
    P.δ (A ∪ C) + P.δ I ≤ P.δ A + P.δ (I ∪ C) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert z C _ ih =>
    have hs := P.delta_step z (Finset.union_subset_union hIA (subset_refl C))
      (hI.mono Finset.subset_union_left)
    have e1 : A ∪ insert z C = A ∪ C ∪ {z} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have e2 : I ∪ insert z C = I ∪ C ∪ {z} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e1, e2]
    linarith

/-- T19（劣モジュラ性）：`A ∩ B ≠ ∅` のとき `δ(A ∪ B) + δ(A ∩ B) ≤ δ(A) + δ(B)`。
**原典に無い限定**：`[Infinite K]`（有限体への降下は未証明）。 -/
theorem SpectralPoint.delta_submodular [Infinite K] (P : SpectralPoint K J) {A B : Finset J}
    (hAB : (A ∩ B).Nonempty) :
    P.δ (A ∪ B) + P.δ (A ∩ B) ≤ P.δ A + P.δ B := by
  have h := P.delta_telescope Finset.inter_subset_left hAB B
  rwa [Finset.union_eq_right.mpr Finset.inter_subset_right] at h



/-! # `Shared`（写し。元：OmegaBound.lean） -/

section SharedCopy

variable {X : Type*} [DecidableEq X]

/-- 仮定の束：(S1) 単調、(S2) 交わる集合での劣モジュラ性、(S3) 2 点、(S4) 3 点、`d` の対称性。 -/
structure Shared (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

/-- 1 点を足したときの増分の上界。(S2) を `I` と `{a, b, z}` に当てる。 -/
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

/-- 互いに異なる 5 点についての不等式。 -/
theorem five_point {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {a₁ a₂ a₃ p q : X}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q) :
    2 * δ {a₁, a₂, a₃} + d p q ≤
      (d a₁ p + d a₁ q) + (d a₂ p + d a₂ q) + (d a₃ p + d a₃ q) := by
  -- p を {a₁, a₂} に足す
  have e1 := copy_increment h (I := {a₁, a₂}) (a := a₁) (b := a₂) (z := p)
    (by simp) (by simp) h12 (by simp [h1p.symm, h2p.symm])
  -- q を {p, a₁, a₂} に足す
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


end SharedCopy

/-! ## まとめ：どの spectral point も 5 条項を満たす -/

/-- どの spectral point の線の距離 `d` と共有の値段 `δ` も、`Shared` の 5 条項を全部満たす。
原典に無い限定：体 `K` が無限（劣モジュラ性 `delta_submodular` の証明で、相異なる評価点を取るため）。 -/
theorem spectral_shared [Infinite K] (P : SpectralPoint K J) : Shared P.d P.δ where
  mono := fun _ _ h => P.delta_mono' h
  submod := fun _ _ h => P.delta_submodular h
  two := fun a b _ => P.delta_pair a b
  three := fun a b z _ _ _ => P.two_delta_le_perimeter a b z
  symm := P.d_comm

/-- 5 点の不等式：どの spectral point についても成り立つ（原典に無い限定：`K` が無限）。 -/
theorem spectral_five_point [Infinite K] (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q) :
    2 * P.δ {a₁, a₂, a₃} + P.d p q ≤
      (P.d a₁ p + P.d a₁ q) + (P.d a₂ p + P.d a₂ q) + (P.d a₃ p + P.d a₃ q) :=
  five_point (spectral_shared P) h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq

/-- 実体：有理数体の上、5 者の切断ランクの点は spectral point で、5 条項を満たす。 -/
theorem spectral_shared_witness : ∃ P : SpectralPoint ℚ (Fin 5), Shared P.d P.δ :=
  ⟨cutRankPoint ℚ {0} ⟨0, by simp⟩ ⟨1, by decide⟩, spectral_shared _⟩


/-! # 有限次拡大からの降下と、体を限定しない劣モジュラ性（計画 T13〜T15）

原典 prices.tex L255–270 の後半（拡大体の基底で展開し、`1 ↦ 1` となる線形汎関数で
`K` に戻す議論）を、自分の言葉で書き直したもの。
* `Tensor.map E T`：係数を `algebraMap K E` で `E` に広げたテンソル。
* `SpectralPoint.F_le_of_restricts_map_card`（補題 D の一段目）：`E/K` が有限次（次元 `D`）で、
  `E` 上で `X_E ≤ Y_E` なら `F X ≤ D^|J| · F Y`。
* `SpectralPoint.F_le_of_restricts_map`（補題 D）：同じ仮定で `F X ≤ F Y`（冪を取って定数を消す）。
* `SpectralPoint.F_copy_le'` 以下：段 3 の補間を `K` の代数閉包の中の有限次部分体で行い、
  補題 D で `K` に戻す。`K` に条件を付けない。
-/

section Descent

variable (E : Type*) [Field E] [Algebra K E]

/-- 係数の拡大：成分を `algebraMap K E` で写す。 -/
def Tensor.map {n : J → ℕ} (T : Tensor K n) : Tensor E n := fun i => algebraMap K E (T i)

theorem Tensor.map_tprod {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Tensor.map E (tprod T S) = tprod (Tensor.map E T) (Tensor.map E S) := by
  funext i; simp [Tensor.map, tprod]

theorem Tensor.map_unitT : Tensor.map E (unitT K (J := J)) = unitT E := by
  funext i; simp [Tensor.map, unitT]

theorem Tensor.map_tpow {n : J → ℕ} (T : Tensor K n) (m : ℕ) :
    Tensor.map E (tpow T m) = tpow (Tensor.map E T) m := by
  induction m with
  | zero => exact Tensor.map_unitT E
  | succ m ih =>
    show Tensor.map E (tprod (tpow T m) T) = tprod (tpow (Tensor.map E T) m) (Tensor.map E T)
    rw [Tensor.map_tprod, ih]

theorem Tensor.map_diag (S : Finset J) (q : ℕ) :
    Tensor.map E (diag K S q) = diag E S q := by
  funext i; simp only [Tensor.map, diag]; split_ifs <;> simp

theorem Tensor.map_copyT (A I : Finset J) (i₀ z : J) (q : ℕ) :
    Tensor.map E (copyT K A I i₀ z q) = copyT E A I i₀ z q := by
  funext i; simp only [Tensor.map, copyT]; split_ifs <;> simp

variable {E}

/-- 制限は冪で保たれる。 -/
theorem Restricts.tpow {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) (m : ℕ) : Restricts (DIMENTION.TensorExtend.tpow T' m)
      (DIMENTION.TensorExtend.tpow T m) := by
  induction m with
  | zero => exact restricts_refl _
  | succ m ih => exact Restricts.tprod ih h

variable (K E) in
/-- `1 ↦ 1` となる `K` 線形汎関数 `E → K`（基底の座標を正規化したもの）。 -/
theorem exists_functional_one : ∃ l : E →ₗ[K] K, l 1 = 1 := by
  let b := Module.Free.chooseBasis K E
  have h1 : b.repr 1 ≠ 0 := by
    intro h; exact one_ne_zero (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ⟩ := Finsupp.ne_iff.mp h1
  refine ⟨(b.repr 1 β)⁻¹ • b.coord β, ?_⟩
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (by simpa using hβ)

/-- 補題 D の一段目：`E/K` が有限次（次元 `D`）で `E` 上 `X_E ≤ Y_E` なら `F X ≤ D^|J| · F Y`。
`E` の基底で局所行列を展開し、`1 ↦ 1` の汎関数で `K` に戻すと、`X` は `Y` の `K` 上の制限の
スカラー倍 `D^|J|` 個の和になる。 -/
theorem SpectralPoint.F_le_of_restricts_map_card [FiniteDimensional K E] (P : SpectralPoint K J)
    {n' n : J → ℕ} {X : Tensor K n'} {Y : Tensor K n}
    (h : Restricts (Tensor.map E X) (Tensor.map E Y)) :
    P.F X ≤ (Module.finrank K E : ℝ) ^ Fintype.card J * P.F Y := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨l, hl⟩ := exists_functional_one K E
  set D := Module.finrank K E
  let b := Module.finBasis K E
  -- `β : J → Fin D` ごとの `K` 上の制限
  let Z : (J → Fin D) → Tensor K n' :=
    fun β i' => ∑ i, (∏ j, b.repr (B j (i' j) (i j)) (β j)) * Y i
  have hZ : ∀ β, Restricts (Z β) Y := fun β =>
    ⟨fun j x y => b.repr (B j x y) (β j), fun i' => rfl⟩
  have hl' : ∀ (a : K) (e : E), l (algebraMap K E a * e) = a * l e := by
    intro a e; rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hprod : ∀ (i' : ∀ j, Fin (n' j)) (i : ∀ j, Fin (n j)),
      ∏ j, B j (i' j) (i j) = ∑ β : J → Fin D,
        algebraMap K E (∏ j, b.repr (B j (i' j) (i j)) (β j)) * ∏ j, b (β j) := by
    intro i' i
    conv_lhs => enter [2, j]; rw [← b.sum_repr (B j (i' j) (i j))]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
  have hX : X = ∑ β : J → Fin D, l (∏ j, b (β j)) • Z β := by
    funext i'
    have e1 : X i' = l (algebraMap K E (X i')) := by
      rw [← mul_one (algebraMap K E (X i')), hl', hl, mul_one]
    have e2 := hB i'
    simp only [Tensor.map] at e2
    rw [e1, e2]
    simp only [hprod, Finset.sum_mul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Z,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← map_mul, hl']; ring
  calc P.F X ≤ ∑ β : J → Fin D, P.F (l (∏ j, b (β j)) • Z β) := by
        rw [hX]; exact P.F_sum_le _ _
    _ ≤ ∑ _β : J → Fin D, P.F Y :=
        Finset.sum_le_sum fun β _ => (P.F_smul_le _ _).trans (P.mono _ _ (hZ β))
    _ = (D : ℝ) ^ Fintype.card J * P.F Y := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        push_cast; ring

/-- 補題 D（計画 T14）：`E/K` が有限次で `E` 上 `X_E ≤ Y_E` なら `F X ≤ F Y`。
冪 `X^{⊗m}` に一段目を当て、`F(X)^m ≤ D^|J| F(Y)^m` から定数を消す。 -/
theorem SpectralPoint.F_le_of_restricts_map [FiniteDimensional K E] (P : SpectralPoint K J)
    {n' n : J → ℕ} {X : Tensor K n'} {Y : Tensor K n}
    (h : Restricts (Tensor.map E X) (Tensor.map E Y)) : P.F X ≤ P.F Y := by
  refine le_of_pow_le_poly (D := (Module.finrank K E : ℝ) ^ Fintype.card J) (P.nonneg Y) 0
    fun m _ => ?_
  have hm := h.tpow m
  rw [← Tensor.map_tpow, ← Tensor.map_tpow] at hm
  have := P.F_le_of_restricts_map_card hm
  rw [P.F_tpow, P.F_tpow] at this
  simpa using this

/-- 任意の `L` について、`K` 上有限次の拡大体で相異なる `L` 個の元をもつものがある
（`K` の代数閉包は無限なので、その中の `L` 個の元を `K` に添加する）。 -/
theorem exists_finite_ext_injective (L : ℕ) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
      (α : Fin L → E), Function.Injective α := by
  let α₀ : Fin L → AlgebraicClosure K := fun s => Infinite.natEmbedding (AlgebraicClosure K) s
  have hα₀ : Function.Injective α₀ :=
    fun a b h => Fin.ext ((Infinite.natEmbedding (AlgebraicClosure K)).injective h)
  let E := IntermediateField.adjoin K (Set.range α₀)
  have hfin : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E, hfin, fun s => ⟨α₀ s, IntermediateField.subset_adjoin K _ ⟨s, rfl⟩⟩, ?_⟩
  intro a b h
  exact hα₀ (congrArg Subtype.val h)

/-- T15：`F_copy_le` を体の限定なしで。段 3 の制限を有限次拡大 `E` の上で作り、補題 D で戻す。 -/
theorem SpectralPoint.F_copy_le' (P : SpectralPoint K J) {A I : Finset J} {i₀ z : J}
    (hIA : I ⊆ A) (hi₀ : i₀ ∈ I) {q : ℕ} (hq : 1 ≤ q) :
    P.F (diag K (A ∪ {z}) q) * P.F (diag K I q) ≤
      P.F (diag K A q) * P.F (diag K (I ∪ {z}) (2 * I.card * (q - 1) + 1)) := by
  obtain ⟨hnn, hlc⟩ := copyT_levelCut (K := K) (z := z) hIA hi₀ hq
  rw [← P.mul, ← P.mul, ← hlc]
  refine (P.F_levelCut_le _ _ hnn).trans ?_
  obtain ⟨E, hE, α, hα⟩ := exists_finite_ext_injective (K := K) (2 * I.card * (q - 1) + 1)
  refine P.F_le_of_restricts_map (E := E) ?_
  rw [Tensor.map_copyT, Tensor.map_tprod, Tensor.map_diag, Tensor.map_diag]
  exact copyT_restricts hIA hi₀ hq (Nat.lt_succ_self _) α hα

/-- T17（体の限定なし）：`I ⊆ A`、`I ≠ ∅` のとき `δ(A ∪ {z}) + δ(I) ≤ δ(A) + δ(I ∪ {z})`。 -/
theorem SpectralPoint.delta_step' (P : SpectralPoint K J) {A I : Finset J} (z : J)
    (hIA : I ⊆ A) (hI : I.Nonempty) :
    P.δ (A ∪ {z}) + P.δ I ≤ P.δ A + P.δ (I ∪ {z}) := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hA : A.Nonempty := ⟨i₀, hIA hi₀⟩
  have hAz : (A ∪ {z}).Nonempty := ⟨z, by simp⟩
  have hIz : (I ∪ {z}).Nonempty := ⟨z, by simp⟩
  set C : ℕ := 2 * I.card + 1 with hC
  have pos : ∀ {S : Finset J}, S.Nonempty → 0 < P.F (diag K S 2) := fun hS =>
    lt_of_lt_of_le one_pos (P.F_diag_ge_one hS one_le_two)
  have key : P.F (diag K (A ∪ {z}) 2) * P.F (diag K I 2) ≤
      P.F (diag K A 2) * P.F (diag K (I ∪ {z}) 2) := by
    refine le_of_pow_le_poly (D := P.F (diag K (I ∪ {z}) C))
      (mul_nonneg (P.nonneg _) (P.nonneg _)) 0 fun m _ => ?_
    have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1 := P.F_copy_le' (z := z) hIA hi₀ hq
    have hL : 2 * I.card * (2 ^ m - 1) + 1 ≤ C * 2 ^ m := by
      rw [hC, Nat.mul_sub, mul_one, add_mul, one_mul]
      have : 2 * I.card ≤ 2 * I.card * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have h2 := P.mono _ _ (diag_restricts_le (K := K) hIz hL)
    rw [P.F_diag_mul_s] at h2
    rw [mul_pow, mul_pow, pow_zero, mul_one, ← P.F_diag_pow_s, ← P.F_diag_pow_s, ← P.F_diag_pow_s,
      ← P.F_diag_pow_s]
    calc P.F (diag K (A ∪ {z}) (2 ^ m)) * P.F (diag K I (2 ^ m))
        ≤ P.F (diag K A (2 ^ m)) * P.F (diag K (I ∪ {z}) (2 * I.card * (2 ^ m - 1) + 1)) := h1
      _ ≤ P.F (diag K A (2 ^ m)) * (P.F (diag K (I ∪ {z}) C) * P.F (diag K (I ∪ {z}) (2 ^ m))) :=
          mul_le_mul_of_nonneg_left h2 (P.nonneg _)
      _ = _ := by ring
  have hl := Real.logb_le_logb_of_le one_lt_two (mul_pos (pos hAz) (pos ⟨i₀, hi₀⟩)) key
  rw [Real.logb_mul (pos hAz).ne' (pos ⟨i₀, hi₀⟩).ne',
    Real.logb_mul (pos hA).ne' (pos hIz).ne'] at hl
  exact hl

/-- T18（体の限定なし）。 -/
theorem SpectralPoint.delta_telescope' (P : SpectralPoint K J) {A I : Finset J}
    (hIA : I ⊆ A) (hI : I.Nonempty) (C : Finset J) :
    P.δ (A ∪ C) + P.δ I ≤ P.δ A + P.δ (I ∪ C) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert z C _ ih =>
    have hs := P.delta_step' z (Finset.union_subset_union hIA (subset_refl C))
      (hI.mono Finset.subset_union_left)
    have e1 : A ∪ insert z C = A ∪ C ∪ {z} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have e2 : I ∪ insert z C = I ∪ C ∪ {z} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e1, e2]
    linarith

/-- T19（劣モジュラ性、体の限定なし）：`A ∩ B ≠ ∅` のとき `δ(A ∪ B) + δ(A ∩ B) ≤ δ(A) + δ(B)`。 -/
theorem SpectralPoint.delta_submodular' (P : SpectralPoint K J) {A B : Finset J}
    (hAB : (A ∩ B).Nonempty) :
    P.δ (A ∪ B) + P.δ (A ∩ B) ≤ P.δ A + P.δ B := by
  have h := P.delta_telescope' Finset.inter_subset_left hAB B
  rwa [Finset.union_eq_right.mpr Finset.inter_subset_right] at h

/-- どの spectral point も `Shared` の 5 条項を満たす（体の限定なし）。 -/
theorem spectral_shared' (P : SpectralPoint K J) : Shared P.d P.δ where
  mono := fun _ _ h => P.delta_mono' h
  submod := fun _ _ h => P.delta_submodular' h
  two := fun a b _ => P.delta_pair a b
  three := fun a b z _ _ _ => P.two_delta_le_perimeter a b z
  symm := P.d_comm

/-- 5 点の不等式（体の限定なし）。 -/
theorem spectral_five_point' (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q) :
    2 * P.δ {a₁, a₂, a₃} + P.d p q ≤
      (P.d a₁ p + P.d a₁ q) + (P.d a₂ p + P.d a₂ q) + (P.d a₃ p + P.d a₃ q) :=
  five_point (spectral_shared' P) h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq

end Descent

/-- 実体：2 元体 `ZMod 2` の上、5 者の切断ランクの点は spectral point で、5 条項を満たす。 -/
theorem spectral_shared_witness_zmod2 : ∃ P : SpectralPoint (ZMod 2) (Fin 5), Shared P.d P.δ :=
  ⟨cutRankPoint (ZMod 2) {0} ⟨0, by simp⟩ ⟨1, by decide⟩, spectral_shared' _⟩

/-- 実体：`ZMod 2` の上の 5 点の不等式（切断ランクの点）。 -/
theorem spectral_five_point_zmod2 :
    2 * (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).δ {0, 1, 2} +
        (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 3 4 ≤
      ((cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 0 3 +
        (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 0 4) +
      ((cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 1 3 +
        (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 1 4) +
      ((cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 2 3 +
        (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 2 4) :=
  spectral_five_point' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! # 追記：ω（行列の掛け算の指数）の述語と「周長 ≤ ω × 共有の値段」の証明

出典：intro.tex L151–153（3 本の独立な線の三角形が行列の掛け算を表し、その漸近階数の上界が
3 本の線の値段を縛る）。原典には ω の定義式そのものは無いので、`OmegaLE` は Strassen の標準的な
定義（`⟨q,q,q⟩` の階数が `q^{τ+ε}` 以下）を、3 者 `{a, b, z}` 上の対角テンソルへの制限で述べ直したもの。

原典に無い限定（備考）:
* `HasRankLE.restricts_diag` は `J` が空でないことを仮定する（`J` が空だと対角テンソルの唯一の値が 1 で、
  階数 `r` の和の値 `r` と合わない）。
* `OmegaLE` は係数体 `K` と 3 者 `a, b, z` に依存する。`J` の他の当事者は `MM` でも
  `diag K {a, b, z} r` でも次元 1 で、制限の行列は 1×1 になる。`a, b, z` が相異なることは定義には入れていない。
* `omega_of_book_spectral` は体に限定を置かない（`spectral_five_point'` 経由）。
-/

section Omega

/-- 一般形：`S` 上の対角テンソルへの制限。`T` が `σ`（大きさ `r`）で添字づけた単純テンソルの和で、
`S` の外の当事者の因子が `s` によらなければ、`T` は `diag K S r` の制限。 -/
theorem restricts_diag_of_decomp {S : Finset J} (hS : S.Nonempty) {n : J → ℕ} {r : ℕ}
    {σ : Type*} [Fintype σ] (e : σ ≃ Fin r) (T : Tensor K n) (v : σ → ∀ j, Fin (n j) → K)
    (w : ∀ j, Fin (n j) → K) (hw : ∀ j, j ∉ S → ∀ s, v s j = w j)
    (hT : ∀ i, T i = ∑ s, ∏ j, v s j (i j)) :
    Restricts T (diag K S r) := by
  have hlt : ∀ j, j ∈ S → ∀ k : Fin (diagShape S r j), (k : ℕ) < r := by
    intro j hj k; have := k.2; simp only [diagShape, hj, if_true] at this; exact this
  let A : ∀ j, Matrix (Fin (n j)) (Fin (diagShape S r j)) K :=
    fun j x k => if h : j ∈ S then v (e.symm ⟨k, hlt j h k⟩) j x else w j x
  refine ⟨A, fun i' => ?_⟩
  rw [contract_of_sum (diag K S r) (range r) (fun s j k => dker S s j k) (diag_eq_sum hS le_rfl)
    A i', Finset.sum_range, hT, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · have hx : (s : ℕ) < diagShape S r j := by simp only [diagShape, hj, if_true]; exact s.2
    rw [Fintype.sum_eq_single (⟨s, hx⟩ : Fin (diagShape S r j))]
    · simp [A, dker, hj]
    · intro k hk
      have : (k : ℕ) ≠ s := fun h => hk (Fin.ext h)
      simp [A, dker, hj, this]
  · rw [sum_fin_one (by simp [diagShape, hj])]
    simp [A, dker, hj, hw j hj]

/-- テンソルの階数 `≤ r`：`r` 個の単純テンソル（当事者ごとのベクトルの積）の和で書ける。 -/
def HasRankLE {n : J → ℕ} (T : Tensor K n) (r : ℕ) : Prop :=
  ∃ v : Fin r → ∀ j, Fin (n j) → K, ∀ i, T i = ∑ s, ∏ j, v s j (i j)

/-- 階数 `r` 以下なら、全員が共有する大きさ `r` の対角テンソルの制限（原典に無い限定：`J` が空でない）。 -/
theorem HasRankLE.restricts_diag [Nonempty J] {n : J → ℕ} {T : Tensor K n} {r : ℕ}
    (h : HasRankLE T r) : Restricts T (diag K Finset.univ r) := by
  obtain ⟨v, hv⟩ := h
  exact restricts_diag_of_decomp Finset.univ_nonempty (Equiv.refl _) T v (fun _ _ => 0)
    (fun j hj => absurd (Finset.mem_univ j) hj) hv

variable (K) in
/-- 3 者 `a, b, z` の行列の掛け算のテンソル：三角形の 3 本の線（intro.tex L151）。
当事者 `j` の局所添字は `((ab の線, bz の線), za の線)` の対。 -/
def MM (a b z : J) (q : ℕ) :
    Tensor K (fun j => diagShape ({a, b} : Finset J) q j * diagShape ({b, z} : Finset J) q j *
      diagShape ({z, a} : Finset J) q j) :=
  tprod (tprod (wire K a b q) (wire K b z q)) (wire K z a q)

/-- 標準の行列の掛け算テンソル `⟨q,q,q⟩` の成分：当事者 a の添字 `(i, j)`、b の `(k, l)`、z の `(m, p)` に
対して `[j = k][l = m][p = i]`。 -/
def mmStd (x y w : ℕ × ℕ) : K := if x.2 = y.1 ∧ y.2 = w.1 ∧ w.2 = x.1 then 1 else 0

/-- 三角形の線は標準の `⟨q,q,q⟩` と添字の付け替えで一致する：当事者 a の添字を `(za の線, ab の線)`、
b を `(ab の線, bz の線)`、z を `(bz の線, za の線)` と読む（局所空間の対への分解は `finProdFinEquiv`）。 -/
theorem MM_eq_std (a b z : J) (q : ℕ) (i : ∀ j, Fin (diagShape ({a, b} : Finset J) q j *
      diagShape ({b, z} : Finset J) q j * diagShape ({z, a} : Finset J) q j)) :
    MM K a b z q i =
      mmStd ((finProdFinEquiv.symm (i a)).2.val,
          (finProdFinEquiv.symm (finProdFinEquiv.symm (i a)).1).1.val)
        ((finProdFinEquiv.symm (finProdFinEquiv.symm (i b)).1).1.val,
          (finProdFinEquiv.symm (finProdFinEquiv.symm (i b)).1).2.val)
        ((finProdFinEquiv.symm (finProdFinEquiv.symm (i z)).1).2.val,
          (finProdFinEquiv.symm (i z)).2.val) := by
  simp only [MM, tprod, wire_apply, mmStd, ite_one_mul_ite_one]
  exact if_congr (by tauto) rfl rfl

theorem wire_eq_sum_fin (a b : J) (q : ℕ) (i : ∀ j, Fin (diagShape ({a, b} : Finset J) q j)) :
    wire K a b q i = ∑ s : Fin q, ∏ j, dker (K := K) {a, b} s j (i j) := by
  rw [← Finset.sum_range (fun s => ∏ j, dker (K := K) {a, b} s j (i j))]
  exact diag_eq_sum ⟨a, by simp⟩ le_rfl i

theorem MM_eq_sum (a b z : J) (q : ℕ) (i : ∀ j, Fin (diagShape ({a, b} : Finset J) q j *
      diagShape ({b, z} : Finset J) q j * diagShape ({z, a} : Finset J) q j)) :
    MM K a b z q i = ∑ s : (Fin q × Fin q) × Fin q, ∏ j,
      (dker (K := K) {a, b} s.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm (i j)).1).1 *
        dker (K := K) {b, z} s.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm (i j)).1).2) *
      dker (K := K) {z, a} s.2 j (finProdFinEquiv.symm (i j)).2 := by
  unfold MM
  rw [tprod_eq_sum _ _ (univ : Finset (Fin q × Fin q)) (univ : Finset (Fin q))
    (fun s j k => dker (K := K) {a, b} s.1 j (finProdFinEquiv.symm k).1 *
      dker (K := K) {b, z} s.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) {z, a} s j k) ?_ (wire_eq_sum_fin z a q)]
  · simp only [Finset.univ_product_univ]
  · intro i'
    rw [tprod_eq_sum _ _ univ univ (fun (s : Fin q) j k => dker (K := K) {a, b} s j k)
      (fun (s : Fin q) j k => dker (K := K) {b, z} s j k) (wire_eq_sum_fin a b q)
      (wire_eq_sum_fin b z q)]
    simp only [Finset.univ_product_univ]

/-- 自明な上界：三角形の線は大きさ `q^3` の 3 者対角テンソルの制限。 -/
theorem MM_restricts_diag_cube (a b z : J) (q : ℕ) :
    Restricts (MM K a b z q) (diag K {a, b, z} (q ^ 3)) := by
  refine restricts_diag_of_decomp ⟨a, by simp⟩
    (((finProdFinEquiv.prodCongr (Equiv.refl (Fin q))).trans finProdFinEquiv).trans
      (finCongr (show q * q * q = q ^ 3 by ring))) (MM K a b z q)
    (fun (s : (Fin q × Fin q) × Fin q) j x =>
      (dker (K := K) {a, b} s.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1 *
        dker (K := K) {b, z} s.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2) *
      dker (K := K) {z, a} s.2 j (finProdFinEquiv.symm x).2)
    (fun _ _ => 1) ?_ (MM_eq_sum a b z q)
  intro j hj s
  have h1 : j ∉ ({a, b} : Finset J) := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto
  have h2 : j ∉ ({b, z} : Finset J) := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto
  have h3 : j ∉ ({z, a} : Finset J) := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto
  funext x
  simp only [dker, h1, h2, h3, if_false, mul_one]

variable (K) in
/-- 「行列の掛け算の指数 ≤ τ」：どの `ε > 0` にも `q₀` があり、`q ≥ q₀` なら、三角形の線 `MM q` が
大きさ `r ≤ q^{τ+ε}` の 3 者 `{a, b, z}` の対角テンソルの制限になる（`⟨q,q,q⟩` の階数 `≤ q^{τ+ε}`）。 -/
def OmegaLE (a b z : J) (τ : ℝ) : Prop :=
  ∀ ε > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ r : ℕ, (r : ℝ) ≤ (q : ℝ) ^ (τ + ε) ∧
    Restricts (MM K a b z q) (diag K {a, b, z} r)

/-- 実体：`OmegaLE 3`（`r = q^3`）。 -/
theorem omegaLE_three (a b z : J) : OmegaLE K a b z 3 := by
  intro ε hε
  refine ⟨1, fun q hq => ⟨q ^ 3, ?_, MM_restricts_diag_cube a b z q⟩⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hq1 (by push_cast; linarith)

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- `F(MM q) = q^{d(a,b) + d(b,z) + d(z,a)}`。 -/
theorem F_MM (a b z : J) {q : ℕ} (hq : 1 ≤ q) :
    P.F (MM K a b z q) = (q : ℝ) ^ (P.d a b + P.d b z + P.d z a) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold MM
  rw [P.mul, P.mul, P.F_wire_eq_rpow a b hq, P.F_wire_eq_rpow b z hq, P.F_wire_eq_rpow z a hq,
    ← Real.rpow_add hq', ← Real.rpow_add hq']

theorem F_diag_zero {S : Finset J} (hS : S.Nonempty) : P.F (diag K S 0) = 0 := by
  obtain ⟨j₀, hj₀⟩ := hS
  have : diag K S 0 = 0 := by
    funext i
    exact absurd (i j₀).2 (by simp [diagShape, hj₀])
  rw [this, P.zero]

/-- 主定理：`OmegaLE τ` のもとで、どの spectral point でも周長 `≤ τ · δ({a, b, z})`。 -/
theorem perimeter_le_omega_delta {a b z : J} {τ : ℝ} (hω : OmegaLE K a b z τ) :
    P.d a b + P.d b z + P.d z a ≤ τ * P.δ {a, b, z} := by
  have hD : 0 ≤ P.δ {a, b, z} := P.delta_nonneg _
  have key : ∀ ε > 0, P.d a b + P.d b z + P.d z a ≤ (τ + ε) * P.δ {a, b, z} := by
    intro ε hε
    obtain ⟨q₀, hq₀⟩ := hω ε hε
    obtain ⟨r, hr, hres⟩ := hq₀ (max q₀ 2) (le_max_left _ _)
    have hq2 : 2 ≤ max q₀ 2 := le_max_right _ _
    have hq1 : (1 : ℝ) < (max q₀ 2 : ℕ) := by exact_mod_cast (by omega : 1 < max q₀ 2)
    have hq0 : (0 : ℝ) < (max q₀ 2 : ℕ) := by linarith
    have hm := P.mono _ _ hres
    rw [P.F_MM a b z (by omega)] at hm
    rcases Nat.eq_zero_or_pos r with h0 | hrpos
    · subst h0
      rw [P.F_diag_zero ⟨a, by simp⟩] at hm
      exact absurd hm (not_le.mpr (Real.rpow_pos_of_pos hq0 _))
    · rw [P.F_diag_eq_rpow ⟨a, by simp⟩ hrpos] at hm
      have h2 : (r : ℝ) ^ P.δ {a, b, z} ≤ (((max q₀ 2 : ℕ) : ℝ) ^ (τ + ε)) ^ P.δ {a, b, z} :=
        Real.rpow_le_rpow (by positivity) hr hD
      rw [← Real.rpow_mul hq0.le] at h2
      exact (Real.rpow_le_rpow_left_iff hq1).mp (hm.trans h2)
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  have h := key (ε' / (P.δ {a, b, z} + 1)) (by positivity)
  have : ε' / (P.δ {a, b, z} + 1) * P.δ {a, b, z} ≤ ε' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

end SpectralPoint

/-- `OmegaLE τ` なら `2 ≤ τ`。切断 `{a}` の切断ランクの点で `δ({a, b, z}) ≥ d(a, b) = 1 > 0` を使う。 -/
theorem two_le_of_omegaLE {a b z : J} (hab : a ≠ b) {τ : ℝ} (hω : OmegaLE K a b z τ) : 2 ≤ τ := by
  let P := cutRankPoint K {a} ⟨a, by simp⟩ ⟨b, by simp [Ne.symm hab]⟩
  have hd : P.d a b = 1 := by
    show Real.logb 2 ((cutRank {a} (wire K a b 2) : ℕ) : ℝ) = 1
    rw [cutRank_wire_sep (by simp) (by simp [Ne.symm hab])]
    simp
  have hD : 1 ≤ P.δ {a, b, z} := by
    have := P.delta_mono' (S' := {a, b}) (S := {a, b, z})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    rwa [P.delta_pair, hd] at this
  have h1 := P.perimeter_le_omega_delta hω
  have h2 := P.two_delta_le_perimeter a b z
  by_contra hlt
  have hlt' : τ < 2 := not_le.mp hlt
  nlinarith

/-- つなぎ（`omega_of_book` の spectral point 版）：`OmegaLE τ` で、spectral point `P` の距離が「本」の
5 点の配置（先端どうし `2h`、先端と背 `√(h² + s²)`、背どうし `2s`、`s = h√2/4`）に一致するなら `3/√2 ≤ τ`。

注意：この配置を実現する spectral point が存在するかは未解決。存在しなければこの定理は空。
体についての限定は無い。 -/
theorem omega_of_book_spectral (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q)
    {τ : ℝ} (hω : OmegaLE K a₁ a₂ a₃ τ) {h : ℝ} (hh : 0 < h)
    (d12 : P.d a₁ a₂ = 2 * h) (d13 : P.d a₁ a₃ = 2 * h) (d23 : P.d a₂ a₃ = 2 * h)
    (d1p : P.d a₁ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d2p : P.d a₂ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d3p : P.d a₃ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d1q : P.d a₁ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d2q : P.d a₂ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d3q : P.d a₃ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (dpq : P.d p q = 2 * (h * Real.sqrt 2 / 4)) :
    3 / Real.sqrt 2 ≤ τ := by
  have hper := P.perimeter_le_omega_delta hω
  rw [P.d_comm a₃ a₁, d12, d23, d13] at hper
  have h5 := spectral_five_point' P h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq
  rw [d1p, d2p, d3p, d1q, d2q, d3q, dpq] at h5
  have hD := P.delta_nonneg {a₁, a₂, a₃}
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : h ^ 2 + (h * t / 4) ^ 2 = (3 * h * t / 4) ^ 2 := by
    linear_combination (-(h ^ 2) / 2) * ht2
  rw [hsq, Real.sqrt_sq (by positivity)] at h5
  have hb : P.δ {a₁, a₂, a₃} ≤ 2 * h * t := by nlinarith
  rw [div_le_iff₀ ht0]
  rcases le_or_gt 0 τ with hτ | hτ
  · have := mul_le_mul_of_nonneg_left hb hτ
    nlinarith
  · have := mul_nonpos_of_nonpos_of_nonneg hτ.le hD
    linarith

end Omega


/-! # 追記：1 者を足す延長（prices.tex 281–288 行）

ここから下は追記部分。上の複製部分は `TensorFinite.lean` と同じで、名前空間だけを
`DIMENTION.TensorExtend` に変えた。

* 新しい者は `none : Option J`（原典の `p`）。`extShape n` は `none` で次元 1、`some j` で `n j`。
* `embed T`（原典の `ι T`）は新しい者に自明な脚を付けたテンソル。
* `SpectralPoint.restrictF P'`：`Option J` 上の spectral point `P'` を古いテンソルに当てた値 `T ↦ P'(ι T)`。
* `Extends P' P`（原典 284–285 行）：すべての古いテンソルで `P'(ι T) = P(T)`。
* 実体：`cutRank_embed`・`cutRank_extends`（切断 `C` の切断ランクの点は、切断 `C.map some` の
  切断ランクの点に延長される）。

原典にない限定・計画書との違い（備考）:
* 新しい者の型を `Option J` に固定した（原典は「追加の者 p」）。
* 計画書（PLAN_CURVATURE.md §6.1 D6）と依頼の「`Option J` 上の spectral point を J に制限すると
  spectral point になる」は、正規化なしでは成り立たない。`restrictF` は非負・単調・乗法的・単位 1・
  零 0・劣加法的（`restrictF_*`）だが、加法性は一般に崩れる（反例 `restrict_not_additive`：
  切断 `{none}` の切断ランクでは `ι` の像がすべて階数 1 以下）。原典は部分集合への制限を
  `G^{1/e}`（`e = δ(S)`）で正規化し、加法性を n 乗の極限で示す（prices.tex 87–107 行）。
  その正規化と極限はここでは形式化していない。加法性を仮定すれば spectral point になる
  （`restrictOfAdd`）。延長 `Extends P' P` があれば加法性は自動的に成り立つ（`Extends.restrict_add`）。
* `restrictF_add_le`・`restrict_not_additive` は `J` が空でないことを仮定する（`J` が空だと
  spectral point が無い：`SpectralPoint.nonempty`）。
-/
section Extend

/-- 新しい者 `none` では次元 1、古い者 `some j` では `n j`。 -/
def extShape (n : J → ℕ) : Option J → ℕ := fun o => Option.elim o 1 n

/-- 原典の `ι`：新しい者に自明な脚を付ける。 -/
def embed {n : J → ℕ} (T : Tensor K n) : Tensor K (extShape n) := fun i => T (fun j => i (some j))

/-- `Option J` 上の添字の組と `J` 上の添字の組の対応（`none` の成分は `Fin 1`）。 -/
def optEquiv (n : J → ℕ) : (∀ o : Option J, Fin (extShape n o)) ≃ (∀ j, Fin (n j)) where
  toFun i j := i (some j)
  invFun x o := match o with
    | none => ⟨0, by simp [extShape]⟩
    | some j => x j
  left_inv i := by
    funext o
    cases o with
    | none => exact Subsingleton.elim (α := Fin 1) _ _
    | some j => rfl
  right_inv x := rfl

/-- 制限は `ι` で保たれる（新しい者では `1 × 1` の単位行列）。 -/
theorem Restricts.embed {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) : Restricts (embed T') (embed T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun o => match o with
    | none => fun _ _ => 1
    | some j => A j, fun i' => ?_⟩
  rw [← (optEquiv n).symm.sum_comp]
  simp only [DIMENTION.TensorExtend.embed, Fintype.prod_option, one_mul]
  rw [hA]
  rfl

theorem embed_add {n : J → ℕ} (X Y : Tensor K n) : embed (X + Y) = embed X + embed Y := rfl

theorem embed_zero (n : J → ℕ) : embed (0 : Tensor K n) = 0 := rfl

theorem embed_tprod_restricts {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (embed (tprod T S)) (tprod (embed T) (embed S)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem tprod_embed_restricts {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (tprod (embed T) (embed S)) (embed (tprod T S)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem embed_unit_restricts : Restricts (embed (unitT K (J := J))) (unitT K (J := Option J)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem unit_embed_restricts : Restricts (unitT K (J := Option J)) (embed (unitT K (J := J))) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

namespace SpectralPoint

/-- `Option J` 上の spectral point を古いテンソルに当てた値 `T ↦ P'(ι T)`。 -/
noncomputable def restrictF (P' : SpectralPoint K (Option J)) {n : J → ℕ} (T : Tensor K n) : ℝ :=
  P'.F (embed T)

variable (P' : SpectralPoint K (Option J))

theorem restrictF_nonneg {n : J → ℕ} (T : Tensor K n) : 0 ≤ P'.restrictF T := P'.nonneg _

theorem restrictF_mono {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n} (h : Restricts T' T) :
    P'.restrictF T' ≤ P'.restrictF T := P'.mono _ _ h.embed

theorem restrictF_mul {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    P'.restrictF (tprod T S) = P'.restrictF T * P'.restrictF S := by
  unfold restrictF
  rw [← P'.mul]
  exact le_antisymm (P'.mono _ _ (embed_tprod_restricts T S))
    (P'.mono _ _ (tprod_embed_restricts T S))

theorem restrictF_unit : P'.restrictF (unitT K (J := J)) = 1 := by
  unfold restrictF
  rw [← P'.unit]
  exact le_antisymm (P'.mono _ _ embed_unit_restricts) (P'.mono _ _ unit_embed_restricts)

theorem restrictF_zero (n : J → ℕ) : P'.restrictF (0 : Tensor K n) = 0 := by
  unfold restrictF; rw [embed_zero]; exact P'.zero _

/-- 劣加法性 `P'(ι(T ⊕ S)) ≤ P'(ι T) + P'(ι S)`（`J` が空でないとき）。 -/
theorem restrictF_add_le [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    P'.restrictF (dsum T S) ≤ P'.restrictF T + P'.restrictF S := by
  unfold restrictF
  rw [dsum_eq_pad, embed_add]
  exact (P'.F_add_le _ _).trans (add_le_add (P'.mono _ _ (padL_restricts T m).embed)
    (P'.mono _ _ (padR_restricts n S).embed))

/-- 加法性があれば `restrictF` は `J` 上の spectral point。 -/
noncomputable def restrictOfAdd
    (hadd : ∀ {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m),
      P'.restrictF (dsum T S) = P'.restrictF T + P'.restrictF S) : SpectralPoint K J where
  F := fun T => P'.restrictF T
  nonneg := fun T => P'.restrictF_nonneg T
  mono := fun _ _ h => P'.restrictF_mono h
  mul := fun T S => P'.restrictF_mul T S
  add := fun T S => hadd T S
  unit := P'.restrictF_unit
  zero := fun n => P'.restrictF_zero n

end SpectralPoint

/-- 延長（原典 284–285 行）：すべての古いテンソルで `P'(ι T) = P(T)`。 -/
def Extends (P' : SpectralPoint K (Option J)) (P : SpectralPoint K J) : Prop :=
  ∀ {n : J → ℕ} (T : Tensor K n), P'.F (embed T) = P.F T

theorem Extends.restrict_add {P' : SpectralPoint K (Option J)} {P : SpectralPoint K J}
    (h : Extends P' P) {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    P'.restrictF (dsum T S) = P'.restrictF T + P'.restrictF S := by
  simp only [SpectralPoint.restrictF]; rw [h, h, h, P.add]

/-! ## 実体：切断ランクの点の延長 -/

/-- 一般の行と列の選び方による部分行列の階数は、元の行列の階数以下。 -/
theorem rank_submatrix_le' {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq m] [DecidableEq n] (A : Matrix m n K) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  have h : A.submatrix f g = (Matrix.of fun i k => if f i = k then (1 : K) else 0) * A *
      (Matrix.of fun k j => if g j = k then (1 : K) else 0) := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_mul, ite_mul]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- `ι T` の平坦化（切断 `C.map some`）は `T` の平坦化（切断 `C`）の行と列の付け替え。 -/
theorem flatten_embed (C : Finset J) {n : J → ℕ} (T : Tensor K n) :
    flatten (C.map Function.Embedding.some) (embed T) =
      (flatten C T).submatrix
        (fun r j => r ⟨some j.1, Finset.mem_map_of_mem _ j.2⟩)
        (fun c j => c ⟨some j.1, by simpa using j.2⟩) := by
  ext r c
  simp only [flatten, embed, Matrix.submatrix_apply]
  congr 1
  funext j
  by_cases hj : j ∈ C
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]

/-- 行の持ち上げ（`none` は切断 `C.map some` の行に現れない）。 -/
def liftRow (C : Finset J) (n : J → ℕ) (r : ∀ j : {j // j ∈ C}, Fin (n j)) :
    ∀ o : {o // o ∈ C.map Function.Embedding.some}, Fin (extShape n o.1) := fun o =>
  match o with
  | ⟨none, h⟩ => absurd h (by simp)
  | ⟨some j, h⟩ => r ⟨j, by simpa using h⟩

/-- 列の持ち上げ（`none` の成分は `Fin 1` の 0）。 -/
def liftCol (C : Finset J) (n : J → ℕ) (c : ∀ j : {j // j ∉ C}, Fin (n j)) :
    ∀ o : {o // o ∉ C.map Function.Embedding.some}, Fin (extShape n o.1) := fun o =>
  match o with
  | ⟨none, _⟩ => ⟨0, by simp [extShape]⟩
  | ⟨some j, h⟩ => c ⟨j, by simpa using h⟩

theorem flatten_of_embed (C : Finset J) {n : J → ℕ} (T : Tensor K n) :
    flatten C T = (flatten (C.map Function.Embedding.some) (embed T)).submatrix
      (liftRow C n) (liftCol C n) := by
  ext r c
  simp only [flatten, embed, Matrix.submatrix_apply]
  congr 1
  funext j
  by_cases hj : j ∈ C
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj, liftRow]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj, liftCol]

/-- 切断ランクは `ι` で変わらない（切断 `C` を `C.map some` に移す）。 -/
theorem cutRank_embed (C : Finset J) {n : J → ℕ} (T : Tensor K n) :
    cutRank (C.map Function.Embedding.some) (embed T) = cutRank C T := by
  unfold cutRank
  apply le_antisymm
  · rw [flatten_embed]; exact rank_submatrix_le' _ _ _
  · conv_lhs => rw [flatten_of_embed]
    exact rank_submatrix_le' _ _ _

/-- 実体：切断 `C` の切断ランクの点は、切断 `C.map some` の切断ランクの点に延長される。 -/
theorem cutRank_extends (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) :
    Extends (cutRankPoint K (C.map Function.Embedding.some) (hC.map) ⟨none, by simp⟩)
      (cutRankPoint K C hC hC') := by
  intro n T
  show (cutRank _ (embed T) : ℝ) = (cutRank C T : ℝ)
  rw [cutRank_embed]

/-- 反例：切断 `{none}` の切断ランクの点を古いテンソルに当てると、`ι` の像の行は 1 本なので
値は 1 以下になり、`unit ⊕ unit` で加法性が崩れる。 -/
theorem restrict_not_additive [Nonempty J] :
    let P' := cutRankPoint K ({none} : Finset (Option J)) ⟨none, by simp⟩
      ⟨some (Classical.arbitrary J), by simp⟩
    P'.restrictF (dsum (unitT K (J := J)) (unitT K)) ≠
      P'.restrictF (unitT K (J := J)) + P'.restrictF (unitT K (J := J)) := by
  intro P'
  have hle : P'.restrictF (dsum (unitT K (J := J)) (unitT K)) ≤ 1 := by
    show (cutRank ({none} : Finset (Option J)) (embed (dsum (unitT K (J := J)) (unitT K))) : ℝ) ≤ 1
    have : cutRank ({none} : Finset (Option J)) (embed (dsum (unitT K (J := J)) (unitT K))) ≤ 1 := by
      unfold cutRank
      refine (Matrix.rank_le_card_height _).trans (le_of_eq ?_)
      rw [Fintype.card_pi]
      refine Finset.prod_eq_one fun o _ => ?_
      obtain ⟨o, ho⟩ := o
      simp only [Finset.mem_singleton] at ho
      subst ho
      rfl
    exact_mod_cast this
  rw [P'.restrictF_unit]
  intro h
  rw [h] at hle
  norm_num at hle

end Extend



/-! # 片端の凸性（原典 prices.tex L450–491 の補題「One index」、線の場合）

原典の証明（L459–486）を自分の言葉で書き直したもの。`oneSided_convex` が仮定に取っていた
分解不等式 `DecompIneq` を、spectral point の公理（`mono`・`mul`・`add`）と線のテンソルから実際に出す。

* `OneIndex.wire_split`（L459–468）：`E_zC(Q) ⊗ E_AB(R)` は 2 つの配列 `arrOne`・`arrTwo` の和。
  成分はそれぞれ `(D_k L_i)_{βα}`・`(L_i D_k)_{βα}` で、外積の恒等式
  `D_k L_i + L_i D_k = δ_{ik} I`（L427–448、`anticomm_apply`）から和が元の線になる。
* `OneIndex.arrOne_restricts`・`arrTwo_restricts`（L469–479）：各配列は 3 本の線の積
  `(E_zB(Q) ⊗ E_AC(R)) ⊗ E_CB(R₊)`・`(E_zA(Q) ⊗ E_AC(R₋)) ⊗ E_CB(R)` からの制限。
* `SpectralPoint.F_wire_split`（L482–486）：上の 2 つと `F_add_le`・`mono`・`mul` から
  `Q^{d(z,C)} R^{d(A,B)} ≤ Q^{d(z,B)} R^{d(A,C)} R₊^{d(C,B)} + Q^{d(z,A)} R₋^{d(A,C)} R^{d(C,B)}`。
* `SpectralPoint.decompIneq_of_between`：これを `R^{t}` で割って `DecompIneq` の形にする。
* `SpectralPoint.oneIndex_wire`（L450–453 と L487–491）：仮定なしの片端の凸性。
* `Extends.oneIndex_wire`：延長 `P'` で足した点 `C = none` に当てた形。
* `oneIndex_wire_witness`：切断ランクの点での実例。

原典にない限定（すべて docstring に再掲）：
* 印の付いた一般のテンソル `T` ではなく、線 `T_X = E_{zX}` の場合だけを扱う。
* `z, A, B, C` は相異なる（原典は区別しない）。
* 原典の添字集合 `\binom{[Q]}{b}` を、`lvl Q b`（`powersetCard` の `equivFin` による番号付け）で
  `ℕ` の番号に置き換えている。
* 外積の部分（`sgn`・`Lm`・`Dm`・`anticomm_apply`・`DecompIneq`・`oneIndex_core`・`oneSided_convex` など）は
  写し（元：ExteriorIdentity.lean）。証明ごと写した。
-/

namespace OneIndex
open Filter Topology

/-! ## 写し（元：ExteriorIdentity.lean） -/
section ExtCopy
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
end ExtCopy

/-! ## 次数 `b` の部分集合の番号付けと、値で添字づけた `L_i`・`D_j` -/

/-- 値 `x < C(Q,b)` に、`x` 番目の `b` 元部分集合（範囲外は `∅`）。 -/
noncomputable def lvl (Q b x : ℕ) : Finset (Fin Q) :=
  if h : x < (powersetCard b (univ : Finset (Fin Q))).card then
    ((powersetCard b (univ : Finset (Fin Q))).equivFin.symm ⟨x, h⟩).1 else ∅

theorem card_lvlSet (Q b : ℕ) : (powersetCard b (univ : Finset (Fin Q))).card = Q.choose b := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]

theorem lvl_card {Q b x : ℕ} (hx : x < Q.choose b) : (lvl Q b x).card = b := by
  rw [← card_lvlSet] at hx
  unfold lvl; rw [dif_pos hx]
  exact (mem_powersetCard.mp ((powersetCard b (univ : Finset (Fin Q))).equivFin.symm ⟨x, hx⟩).2).2

theorem lvl_inj {Q b x y : ℕ} (hx : x < Q.choose b) (hy : y < Q.choose b)
    (h : lvl Q b x = lvl Q b y) : x = y := by
  rw [← card_lvlSet] at hx hy
  unfold lvl at h; rw [dif_pos hx, dif_pos hy] at h
  have := (powersetCard b (univ : Finset (Fin Q))).equivFin.symm.injective (Subtype.ext h)
  exact congrArg Fin.val this

theorem lvl_surj {Q b : ℕ} {S : Finset (Fin Q)} (hS : S.card = b) :
    ∃ x < Q.choose b, lvl Q b x = S := by
  have hm : S ∈ powersetCard b (univ : Finset (Fin Q)) := mem_powersetCard.mpr ⟨subset_univ _, hS⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (powersetCard b (univ : Finset (Fin Q))).equivFin ⟨S, hm⟩ := ⟨_, rfl⟩
  refine ⟨y.1, by rw [← card_lvlSet]; exact y.2, ?_⟩
  unfold lvl; rw [dif_pos y.2]
  have : (⟨y.1, y.2⟩ : Fin _) = y := rfl
  rw [this, hy, Equiv.symm_apply_apply]

/-- 次数 `b` の外で 0 になる関数の和は、番号 `x < C(Q,b)` の和に付け替えられる。 -/
theorem sum_level {M : Type*} [AddCommMonoid M] {Q b : ℕ} (f : Finset (Fin Q) → M)
    (hf : ∀ S : Finset (Fin Q), S.card ≠ b → f S = 0) :
    ∑ S, f S = ∑ x ∈ range (Q.choose b), f (lvl Q b x) := by
  have himg := Finset.sum_image (f := f) (s := range (Q.choose b)) (g := lvl Q b) (by
    intro x hx y hy h
    exact lvl_inj (mem_range.mp hx) (mem_range.mp hy) h)
  rw [← himg]
  refine (Finset.sum_subset (subset_univ _) fun S _ hS => hf S ?_).symm
  intro hc
  obtain ⟨x, hx, rfl⟩ := lvl_surj hc
  exact hS (mem_image.mpr ⟨x, mem_range.mpr hx, rfl⟩)

/-- 値 `x` で添字づけた `L_x`（`x ≥ Q` なら 0）。 -/
def Lv (Q x : ℕ) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K :=
  if h : x < Q then Lm ⟨x, h⟩ else 0

/-- 値 `x` で添字づけた `D_x`（`x ≥ Q` なら 0）。 -/
def Dv (Q x : ℕ) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K :=
  if h : x < Q then Dm ⟨x, h⟩ else 0

theorem Lv_grade {Q x : ℕ} {T S : Finset (Fin Q)} (h : (Lv Q x T S : K) ≠ 0) :
    T.card = S.card + 1 := by
  unfold Lv at h
  split_ifs at h with hx
  · exact Lm_grade h
  · exact absurd rfl h

theorem Dv_grade {Q x : ℕ} {T S : Finset (Fin Q)} (h : (Dv Q x T S : K) ≠ 0) :
    T.card + 1 = S.card := by
  unfold Dv at h
  split_ifs at h with hx
  · exact Dm_grade h
  · exact absurd rfl h

/-! ## 三重積の局所縮約 -/

/-- 目標の添字 `(x, y)`・源の添字 `((a, c), e)`（値）で書いた局所核から作る行列。 -/
def kerMat3 {n₁ n₂ m₁ m₂ m₃ : J → ℕ} (κ : J → ℕ → ℕ → ℕ → ℕ → ℕ → K) (j : J) :
    Matrix (Fin (n₁ j * n₂ j)) (Fin (m₁ j * m₂ j * m₃ j)) K :=
  fun x k => κ j (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 (finProdFinEquiv.symm k).2

/-- 対角の三重積 `(diag S₁ q₁ ⊗ diag S₂ q₂) ⊗ diag S₃ q₃` を局所核で縮約すると、
共通ラベル `(h, s, g)` の和になる。 -/
theorem contract_tprod3_diag {n₁ n₂ : J → ℕ} {S₁ S₂ S₃ : Finset J} (h₁ : S₁.Nonempty)
    (h₂ : S₂.Nonempty) (h₃ : S₃.Nonempty) (q₁ q₂ q₃ : ℕ) (κ : J → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (i' : ∀ j, Fin (n₁ j * n₂ j)) :
    ∑ i, (∏ j, kerMat3 (n₁ := n₁) (n₂ := n₂) (m₁ := diagShape S₁ q₁) (m₂ := diagShape S₂ q₂)
        (m₃ := diagShape S₃ q₃) κ j (i' j) (i j)) *
        tprod (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃) i
      = ∑ h ∈ range q₁, ∑ s ∈ range q₂, ∑ g ∈ range q₃, ∏ j, κ j
          (finProdFinEquiv.symm (i' j)).1 (finProdFinEquiv.symm (i' j)).2
          (if j ∈ S₁ then h else 0) (if j ∈ S₂ then s else 0) (if j ∈ S₃ then g else 0) := by
  have h12 := tprod_eq_sum (diag K S₁ q₁) (diag K S₂ q₂) (range q₁) (range q₂)
    (fun s j k => dker (K := K) S₁ s j k) (fun s j k => dker (K := K) S₂ s j k)
    (diag_eq_sum h₁ le_rfl) (diag_eq_sum h₂ le_rfl)
  have h123 := tprod_eq_sum (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃)
    (range q₁ ×ˢ range q₂) (range q₃)
    (fun (p : ℕ × ℕ) j (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j)) =>
      dker (K := K) S₁ p.1 j (finProdFinEquiv.symm k).1 *
        dker (K := K) S₂ p.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₃ s j k) h12 (diag_eq_sum h₃ le_rfl)
  rw [contract_of_sum _ ((range q₁ ×ˢ range q₂) ×ˢ range q₃)
    (fun (p : (ℕ × ℕ) × ℕ) j (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j * diagShape S₃ q₃ j)) =>
      dker (K := K) S₁ p.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 *
        dker (K := K) S₂ p.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₃ p.2 j (finProdFinEquiv.symm k).2) h123,
    Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun s hs =>
    Finset.sum_congr rfl fun g hg => Finset.prod_congr rfl fun j _ => ?_
  rw [sum_finProd]
  simp only [kerMat3, Equiv.symm_apply_apply]
  rw [sum_finProd]
  simp only [Equiv.symm_apply_apply]
  set x := ((finProdFinEquiv.symm (i' j)).1 : ℕ)
  set y := ((finProdFinEquiv.symm (i' j)).2 : ℕ)
  have e3 : ∀ (a : Fin (diagShape S₁ q₁ j)) (c : Fin (diagShape S₂ q₂ j)),
      ∑ e : Fin (diagShape S₃ q₃ j), κ j x y a c e *
        (dker (K := K) S₁ h j a * dker (K := K) S₂ s j c * dker (K := K) S₃ g j e)
      = κ j x y a c (if j ∈ S₃ then g else 0) * (dker (K := K) S₁ h j a * dker (K := K) S₂ s j c) := by
    intro a c
    rw [← sum_dker (S := S₃) (Finset.mem_range.mp hg) j
      (fun e => κ j x y a c e * (dker (K := K) S₁ h j a * dker (K := K) S₂ s j c))]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [e3]
  have e2 : ∀ (a : Fin (diagShape S₁ q₁ j)),
      ∑ c : Fin (diagShape S₂ q₂ j), κ j x y a c (if j ∈ S₃ then g else 0) *
        (dker (K := K) S₁ h j a * dker (K := K) S₂ s j c)
      = κ j x y a (if j ∈ S₂ then s else 0) (if j ∈ S₃ then g else 0) * dker (K := K) S₁ h j a := by
    intro a
    rw [← sum_dker (S := S₂) (Finset.mem_range.mp hs) j
      (fun c => κ j x y a c (if j ∈ S₃ then g else 0) * dker (K := K) S₁ h j a)]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [e2]
  exact sum_dker (S := S₁) (Finset.mem_range.mp hh) j
    (fun a => κ j x y a (if j ∈ S₂ then s else 0) (if j ∈ S₃ then g else 0))

/-- 4 者 `z, A, B, C` の外で 1 になる関数の積。 -/
theorem prod_four {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (f : J → K)
    (hf : ∀ j, j ≠ z → j ≠ A → j ≠ B → j ≠ C → f j = 1) :
    ∏ j, f j = f z * f A * f B * f C := by
  rw [← Finset.prod_subset (Finset.subset_univ ({z, A, B, C} : Finset J)) (fun j _ hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hf j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)]
  rw [prod_insert (by simp [hzA, hzB, hzC]), prod_insert (by simp [hAB, hAC]),
    prod_insert (by simp [hBC]), prod_singleton]
  ring

theorem sum_delta {N k : ℕ} (hk : k < N) (F : ℕ → K) :
    ∑ h ∈ range N, (if k = h then 1 else 0) * F h = F k := by
  rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp
  · intro h _ hh; simp [Ne.symm hh]

/-! ## 2 つの配列（原典 L459–476） -/

/-- 1 つ目の配列の局所核（原典 L470–476 の表の上の行）。源は `(E_zB(Q) ⊗ E_AC(R)) ⊗ E_CB(R₊)`。
`z` では古い印の添字をそのまま、`A` では `α` をそのまま、`C` では `L_i`、`B` では `D_j`。 -/
noncomputable def kerOne (z A B C : J) (Q b : ℕ) (j : J) (x y a c e : ℕ) : K :=
  if j = z then (if x = a then 1 else 0)
  else if j = A then (if y = c then 1 else 0)
  else if j = C then Lv Q x (lvl Q (b + 1) e) (lvl Q b c)
  else if j = B then Dv Q a (lvl Q b y) (lvl Q (b + 1) e)
  else 1

/-- 2 つ目の配列の局所核（原典 L470–476 の表の下の行）。源は `(E_zA(Q) ⊗ E_AC(R₋)) ⊗ E_CB(R)`。
`A` では `D_j`、`C` では `L_i`、`B` では `β` をそのまま。 -/
noncomputable def kerTwo (z A B C : J) (Q b : ℕ) (j : J) (x y a c e : ℕ) : K :=
  if j = z then (if x = a then 1 else 0)
  else if j = A then Dv Q a (lvl Q (b - 1) c) (lvl Q b y)
  else if j = C then Lv Q x (lvl Q b e) (lvl Q (b - 1) c)
  else if j = B then (if y = e then 1 else 0)
  else 1

variable (K) in
/-- 1 つ目の配列の源：`(E_zB(Q) ⊗ E_AC(R)) ⊗ E_CB(R₊)`。 -/
def bigOne (z A B C : J) (Q b : ℕ) :=
  tprod (tprod (wire K z B Q) (wire K A C (Q.choose b))) (wire K C B (Q.choose (b + 1)))

variable (K) in
/-- 2 つ目の配列の源：`(E_zA(Q) ⊗ E_AC(R₋)) ⊗ E_CB(R)`。 -/
def bigTwo (z A B C : J) (Q b : ℕ) :=
  tprod (tprod (wire K z A Q) (wire K A C (Q.choose (b - 1)))) (wire K C B (Q.choose b))

variable (K) in
/-- 1 つ目の配列（成分は `∑_j (D_j L_i)_{βα} [印の添字 = j]`）。`bigOne` の局所縮約として定義。 -/
noncomputable def arrOne (z A B C : J) (Q b : ℕ) :
    Tensor K (fun j => diagShape {z, C} Q j * diagShape {A, B} (Q.choose b) j) :=
  fun i' => ∑ i, (∏ j, kerMat3 (n₁ := diagShape {z, C} Q) (n₂ := diagShape {A, B} (Q.choose b))
    (m₁ := diagShape {z, B} Q) (m₂ := diagShape {A, C} (Q.choose b))
    (m₃ := diagShape {C, B} (Q.choose (b + 1))) (kerOne z A B C Q b) j (i' j) (i j)) *
      bigOne K z A B C Q b i

variable (K) in
/-- 2 つ目の配列（成分は `∑_j (L_i D_j)_{βα} [印の添字 = j]`）。`bigTwo` の局所縮約として定義。 -/
noncomputable def arrTwo (z A B C : J) (Q b : ℕ) :
    Tensor K (fun j => diagShape {z, C} Q j * diagShape {A, B} (Q.choose b) j) :=
  fun i' => ∑ i, (∏ j, kerMat3 (n₁ := diagShape {z, C} Q) (n₂ := diagShape {A, B} (Q.choose b))
    (m₁ := diagShape {z, A} Q) (m₂ := diagShape {A, C} (Q.choose (b - 1)))
    (m₃ := diagShape {C, B} (Q.choose b)) (kerTwo z A B C Q b) j (i' j) (i j)) *
      bigTwo K z A B C Q b i

/-- 局所的な実現（原典 L469–479）：1 つ目の配列は `bigOne` の制限。 -/
theorem arrOne_restricts (z A B C : J) (Q b : ℕ) :
    Restricts (arrOne K z A B C Q b) (bigOne K z A B C Q b) := ⟨_, fun _ => rfl⟩

/-- 局所的な実現（原典 L469–479）：2 つ目の配列は `bigTwo` の制限。 -/
theorem arrTwo_restricts (z A B C : J) (Q b : ℕ) :
    Restricts (arrTwo K z A B C Q b) (bigTwo K z A B C Q b) := ⟨_, fun _ => rfl⟩

section Arrays

variable {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C) (hAB : A ≠ B) (hAC : A ≠ C)
  (hCB : C ≠ B)
include hzA hzB hzC hAB hAC hCB

/-- 1 つ目の配列の成分：`(D_k L_i)_{βα}`（`k` は `z` の値、`i` は `C` の値、`α, β` は `A, B` の値）。 -/
theorem arrOne_apply {Q b : ℕ} (hQ : 1 ≤ Q) (hR : 1 ≤ Q.choose b)
    (i' : ∀ j, Fin (diagShape {z, C} Q j * diagShape {A, B} (Q.choose b) j)) :
    arrOne K z A B C Q b i' =
      (Dv Q ((finProdFinEquiv.symm (i' z)).1 : ℕ) * Lv Q ((finProdFinEquiv.symm (i' C)).1 : ℕ) :
        Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
        (lvl Q b ((finProdFinEquiv.symm (i' B)).2 : ℕ))
        (lvl Q b ((finProdFinEquiv.symm (i' A)).2 : ℕ)) := by
  have hk := val_lt_of_shape hQ z (finProdFinEquiv.symm (i' z)).1
  have hα := val_lt_of_shape hR A (finProdFinEquiv.symm (i' A)).2
  set k := ((finProdFinEquiv.symm (i' z)).1 : ℕ)
  set i := ((finProdFinEquiv.symm (i' C)).1 : ℕ)
  set α := ((finProdFinEquiv.symm (i' A)).2 : ℕ)
  set β := ((finProdFinEquiv.symm (i' B)).2 : ℕ)
  rw [Matrix.mul_apply, sum_level (b := b + 1) _ (fun S hS => by
    by_cases h0 : (Lv Q i S (lvl Q b α) : K) = 0
    · rw [h0, mul_zero]
    · exact absurd ((Lv_grade h0).trans (by rw [lvl_card hα])) hS)]
  unfold arrOne bigOne wire
  rw [contract_tprod3_diag ⟨z, by simp⟩ ⟨A, by simp⟩ ⟨C, by simp⟩]
  rw [show (∑ g ∈ range (Q.choose (b + 1)), Dv Q k (lvl Q b β) (lvl Q (b + 1) g) *
      Lv Q i (lvl Q (b + 1) g) (lvl Q b α) : K) =
      ∑ h ∈ range Q, (if k = h then 1 else 0) * ∑ s ∈ range (Q.choose b),
        (if α = s then 1 else 0) * ∑ g ∈ range (Q.choose (b + 1)),
          Dv Q h (lvl Q b β) (lvl Q (b + 1) g) * Lv Q i (lvl Q (b + 1) g) (lvl Q b s) from by
    rw [sum_delta hk]; rw [sum_delta hα]]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun g _ => ?_
  rw [prod_four hzA hzB hzC hAB hAC hCB.symm _ (fun j h1 h2 h3 h4 => by
    simp [kerOne, h1, h2, h3, h4])]
  simp [kerOne, hzB, hAC, hCB, hzA.symm, hzB.symm, hzC.symm, hAB.symm, hAC.symm,
    hCB.symm, k, i, α, β]

/-- 2 つ目の配列の成分：`(L_i D_k)_{βα}`。 -/
theorem arrTwo_apply {Q b : ℕ} (hQ : 1 ≤ Q) (hb : 1 ≤ b) (hR : 1 ≤ Q.choose b)
    (i' : ∀ j, Fin (diagShape {z, C} Q j * diagShape {A, B} (Q.choose b) j)) :
    arrTwo K z A B C Q b i' =
      (Lv Q ((finProdFinEquiv.symm (i' C)).1 : ℕ) * Dv Q ((finProdFinEquiv.symm (i' z)).1 : ℕ) :
        Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
        (lvl Q b ((finProdFinEquiv.symm (i' B)).2 : ℕ))
        (lvl Q b ((finProdFinEquiv.symm (i' A)).2 : ℕ)) := by
  have hk := val_lt_of_shape hQ z (finProdFinEquiv.symm (i' z)).1
  have hα := val_lt_of_shape hR A (finProdFinEquiv.symm (i' A)).2
  have hβ := val_lt_of_shape hR B (finProdFinEquiv.symm (i' B)).2
  set k := ((finProdFinEquiv.symm (i' z)).1 : ℕ)
  set i := ((finProdFinEquiv.symm (i' C)).1 : ℕ)
  set α := ((finProdFinEquiv.symm (i' A)).2 : ℕ)
  set β := ((finProdFinEquiv.symm (i' B)).2 : ℕ)
  rw [Matrix.mul_apply, sum_level (b := b - 1) _ (fun S hS => by
    by_cases h0 : (Dv Q k S (lvl Q b α) : K) = 0
    · rw [h0, mul_zero]
    · have := Dv_grade h0
      rw [lvl_card hα] at this
      exact absurd (by omega) hS)]
  unfold arrTwo bigTwo wire
  rw [contract_tprod3_diag ⟨z, by simp⟩ ⟨A, by simp⟩ ⟨C, by simp⟩]
  rw [show (∑ s ∈ range (Q.choose (b - 1)), Lv Q i (lvl Q b β) (lvl Q (b - 1) s) *
      Dv Q k (lvl Q (b - 1) s) (lvl Q b α) : K) =
      ∑ h ∈ range Q, (if k = h then 1 else 0) * ∑ s ∈ range (Q.choose (b - 1)),
        ∑ g ∈ range (Q.choose b), (if β = g then 1 else 0) *
          (Lv Q i (lvl Q b g) (lvl Q (b - 1) s) * Dv Q h (lvl Q (b - 1) s) (lvl Q b α)) from by
    rw [sum_delta hk]
    exact Finset.sum_congr rfl fun s _ => (sum_delta hβ (fun g => Lv Q i (lvl Q b g) (lvl Q (b - 1) s) *
      Dv Q k (lvl Q (b - 1) s) (lvl Q b α))).symm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun g _ => ?_
  rw [prod_four hzA hzB hzC hAB hAC hCB.symm _ (fun j h1 h2 h3 h4 => by
    simp [kerTwo, h1, h2, h3, h4])]
  simp [kerTwo, hzA, hAC, hCB, hzA.symm, hzB.symm, hzC.symm, hAB.symm, hAC.symm,
    hCB.symm, k, i, α, β]
  split_ifs <;> ring

/-- 原典 L459–468：`E_zC(Q) ⊗ E_AB(R)`（印の添字を `C` に置いた線の `n` 乗と、`A–B` の大きさ `R` の線）
は 2 つの配列の和。外積の恒等式 `D_j L_i + L_i D_j = δ_ij I`（`anticomm_apply`）による。 -/
theorem wire_split {Q b : ℕ} (hb : 1 ≤ b) (hbQ : b + 1 ≤ Q) :
    tprod (wire K z C Q) (wire K A B (Q.choose b)) =
      arrOne K z A B C Q b + arrTwo K z A B C Q b := by
  have hQ : 1 ≤ Q := by omega
  have hR : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
  funext i'
  rw [Pi.add_apply, arrOne_apply hzA hzB hzC hAB hAC hCB hQ hR,
    arrTwo_apply hzA hzB hzC hAB hAC hCB hQ hb hR, ← Matrix.add_apply]
  have hk := val_lt_of_shape hQ z (finProdFinEquiv.symm (i' z)).1
  have hi := val_lt_of_shape hQ C (finProdFinEquiv.symm (i' C)).1
  have hα := val_lt_of_shape hR A (finProdFinEquiv.symm (i' A)).2
  have hβ := val_lt_of_shape hR B (finProdFinEquiv.symm (i' B)).2
  rw [show Dv Q ((finProdFinEquiv.symm (i' z)).1 : ℕ) = (Dm ⟨_, hk⟩ : Matrix _ _ K) from dif_pos hk,
    show Lv Q ((finProdFinEquiv.symm (i' C)).1 : ℕ) = (Lm ⟨_, hi⟩ : Matrix _ _ K) from dif_pos hi,
    anticomm_apply]
  unfold tprod
  rw [wire_apply, wire_apply]
  by_cases h1 : ((finProdFinEquiv.symm (i' z)).1 : ℕ) = (finProdFinEquiv.symm (i' C)).1
  · by_cases h2 : ((finProdFinEquiv.symm (i' A)).2 : ℕ) = (finProdFinEquiv.symm (i' B)).2
    · rw [if_pos h1, if_pos h2, if_pos ⟨Fin.ext h1.symm, by rw [h2]⟩, mul_one]
    · rw [if_neg h2, mul_zero, if_neg]
      rintro ⟨_, h⟩
      exact h2 (lvl_inj hα hβ h.symm)
  · rw [if_neg h1, zero_mul, if_neg]
    rintro ⟨h, _⟩
    exact h1 (congrArg Fin.val h).symm

end Arrays

end OneIndex

/-! ## spectral point の値の不等式（原典 L477–486） -/

section OneIndexValues

open OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 劣加法性と局所実現から（原典 L477–483）：
`Q^{d(z,C)} R^{d(A,B)} ≤ Q^{d(z,B)} R^{d(A,C)} R₊^{d(C,B)} + Q^{d(z,A)} R₋^{d(A,C)} R^{d(C,B)}`。 -/
theorem F_wire_split {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C) (hAB : A ≠ B)
    (hAC : A ≠ C) (hCB : C ≠ B) {Q b : ℕ} (hb : 1 ≤ b) (hbQ : b + 1 ≤ Q) :
    (Q : ℝ) ^ P.d z C * ((Q.choose b : ℕ) : ℝ) ^ P.d A B ≤
      (Q : ℝ) ^ P.d z B * ((Q.choose b : ℕ) : ℝ) ^ P.d A C *
          ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d C B +
        (Q : ℝ) ^ P.d z A * ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A C *
          ((Q.choose b : ℕ) : ℝ) ^ P.d C B := by
  have hQ : 1 ≤ Q := by omega
  have hR : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
  have hRp : 1 ≤ Q.choose (b + 1) := Nat.choose_pos hbQ
  have hRm : 1 ≤ Q.choose (b - 1) := Nat.choose_pos (by omega)
  have e0 : P.F (tprod (wire K z C Q) (wire K A B (Q.choose b))) =
      (Q : ℝ) ^ P.d z C * ((Q.choose b : ℕ) : ℝ) ^ P.d A B := by
    rw [P.mul, P.F_wire_eq_rpow _ _ hQ, P.F_wire_eq_rpow _ _ hR]
  have e1 : P.F (bigOne K z A B C Q b) = (Q : ℝ) ^ P.d z B * ((Q.choose b : ℕ) : ℝ) ^ P.d A C *
      ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d C B := by
    unfold bigOne
    rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hQ, P.F_wire_eq_rpow _ _ hR, P.F_wire_eq_rpow _ _ hRp]
  have e2 : P.F (bigTwo K z A B C Q b) = (Q : ℝ) ^ P.d z A *
      ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A C * ((Q.choose b : ℕ) : ℝ) ^ P.d C B := by
    unfold bigTwo
    rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hQ, P.F_wire_eq_rpow _ _ hRm, P.F_wire_eq_rpow _ _ hR]
  rw [← e0, ← e1, ← e2, wire_split hzA hzB hzC hAB hAC hCB hb hbQ]
  exact (P.F_add_le _ _).trans (add_le_add (P.mono _ _ (arrOne_restricts z A B C Q b))
    (P.mono _ _ (arrTwo_restricts z A B C Q b)))

theorem two_pow_rpow (n : ℕ) (x : ℝ) : ((2 : ℝ) ^ n) ^ x = ((2 : ℝ) ^ x) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ x), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- 分解の不等式（原典 L484–486）を spectral point の値として出す。`T` は `z` と印の添字を結ぶ
次元 2 の線（`F(T_X) = 2^{d(z,X)}`）、`t = d(A,B)`、原典 Lemma "One index" の仮定
`d(A,C) = u·t`, `d(C,B) = (1-u)·t`（L450–452）。 -/
theorem decompIneq_of_between {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    DecompIneq 2 ((2 : ℝ) ^ P.d z A) ((2 : ℝ) ^ P.d z B) ((2 : ℝ) ^ P.d z C) (P.d A B) u := by
  intro n b _ hb hbQ
  have h := P.F_wire_split hzA hzB hzC hAB hAC hCB hb hbQ
  rw [hdAC, hdCB] at h
  rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_rpow, two_pow_rpow, two_pow_rpow] at h
  set t := P.d A B
  set R : ℝ := (((2 ^ n).choose b : ℕ) : ℝ)
  set Rp : ℝ := (((2 ^ n).choose (b + 1) : ℕ) : ℝ)
  set Rm : ℝ := (((2 ^ n).choose (b - 1) : ℕ) : ℝ)
  have hR : 0 < R := by
    simp only [R]; exact_mod_cast Nat.choose_pos (by omega)
  have hRp : 0 ≤ Rp := Nat.cast_nonneg _
  have hRm : 0 ≤ Rm := Nat.cast_nonneg _
  have hsplit : R ^ t = R ^ (u * t) * R ^ ((1 - u) * t) := by
    rw [← Real.rpow_add hR]; congr 1; ring
  rw [Real.div_rpow hRp hR.le, Real.div_rpow hRm hR.le]
  set r1 := R ^ (u * t)
  set r2 := R ^ ((1 - u) * t)
  have hr1 : 0 < r1 := Real.rpow_pos_of_pos hR _
  have hr2 : 0 < r2 := Real.rpow_pos_of_pos hR _
  rw [hsplit] at h
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hr2.ne' hr1.ne', le_div_iff₀ (by positivity)]
  calc ((2 : ℝ) ^ P.d z C) ^ n * (r2 * r1) = ((2 : ℝ) ^ P.d z C) ^ n * (r1 * r2) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- 片端の凸性（原典 Lemma "One index"、L450–492、`T` を `z` と印の添字を結ぶ次元 2 の線にした形）：
`d(A,C) = u·d(A,B)`, `d(C,B) = (1-u)·d(A,B)` なら `d(z,C) ≤ (1-u)·d(z,A) + u·d(z,B)`。
原典にない限定：`z, A, B, C` は相異なる。`T` は線（原典は印のある任意の零でないテンソル）。 -/
theorem oneIndex_wire {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    P.d z C ≤ (1 - u) * P.d z A + u * P.d z B := by
  have ht : 0 ≤ P.d A B :=
    Real.logb_nonneg one_lt_two (P.F_wire_ge_one A B one_le_two)
  have t1 := P.d_triangle hzB hAB.symm hzA
  have t2 := P.d_triangle hzA hAB hzB
  have hc := P.d_comm B A
  exact oneSided_convex ht (by linarith) (by linarith)
    (P.decompIneq_of_between hzA hzB hzC hAB hAC hCB hdAC hdCB)

end SpectralPoint

/-! ## 延長された点 `C = none` での形 -/

theorem extShape_wire (a b : J) (q : ℕ) (o : Option J) :
    extShape (diagShape ({a, b} : Finset J) q) o = diagShape ({some a, some b} : Finset (Option J)) q o := by
  cases o with
  | none => simp [extShape, diagShape]
  | some j => simp [extShape, diagShape]

theorem embed_wire_restricts (a b : J) (q : ℕ) :
    Restricts (embed (wire K a b q)) (wire K (some a) (some b) q) :=
  restricts_of_cast _ _ (extShape_wire a b q) (fun i' => by
    simp only [embed, wire_apply, Fin.val_cast]
    exact if_congr Iff.rfl rfl rfl)

theorem wire_embed_restricts (a b : J) (q : ℕ) :
    Restricts (wire K (some a) (some b) q) (embed (wire K a b q)) :=
  restricts_of_cast _ _ (fun o => (extShape_wire a b q o).symm) (fun i' => by
    simp only [embed, wire_apply, Fin.val_cast]
    exact if_congr Iff.rfl rfl rfl)

/-- 延長の下で古い者どうしの距離は変わらない。 -/
theorem Extends.d_some {P' : SpectralPoint K (Option J)} {P : SpectralPoint K J}
    (h : Extends P' P) (a b : J) : P'.d (some a) (some b) = P.d a b := by
  unfold SpectralPoint.d
  rw [← h (wire K a b 2)]
  congr 1
  exact le_antisymm (P'.mono _ _ (wire_embed_restricts a b 2)) (P'.mono _ _ (embed_wire_restricts a b 2))

/-- 片端の凸性を、延長 `P'`（`Option J` 上）で足した点 `C = none` に当てた形：
`d'(A,C) = u·d(A,B)`, `d'(C,B) = (1-u)·d(A,B)` なら `d'(z,C) ≤ (1-u)·d(z,A) + u·d(z,B)`。
原典にない限定：`z, A, B` は相異なる。新しい者を `none : Option J` に固定。 -/
theorem Extends.oneIndex_wire {P' : SpectralPoint K (Option J)} {P : SpectralPoint K J}
    (h : Extends P' P) {z A B : J} (hzA : z ≠ A) (hzB : z ≠ B) (hAB : A ≠ B) {u : ℝ}
    (hdAC : P'.d (some A) none = u * P.d A B) (hdCB : P'.d none (some B) = (1 - u) * P.d A B) :
    P'.d (some z) none ≤ (1 - u) * P.d z A + u * P.d z B := by
  have := P'.oneIndex_wire (z := some z) (A := some A) (B := some B) (C := none)
    (by simpa using hzA) (by simpa using hzB) (by simp) (by simpa using hAB) (by simp) (by simp)
    (u := u) (by rw [h.d_some]; exact hdAC) (by rw [h.d_some]; exact hdCB)
  rwa [h.d_some, h.d_some] at this

/-- 実体：有理数体の上、4 者 `Fin 4` の切断 `{1, 3}` の切断ランクの点で、
`z = 0, A = 1, B = 2, C = 3, u = 0` とすると `oneIndex_wire` の仮定がすべて成り立つ。
切断ランクの点は線の距離が `0` か `1` しか取らないので、仮定を満たす実例は
`u ∈ {0, 1}` か `d(A,B) = 0` の退化した場合に限られる（この実例は `u = 0`）。 -/
theorem oneIndex_wire_witness :
    let P := cutRankPoint ℚ ({1, 3} : Finset (Fin 4)) ⟨1, by simp⟩ ⟨0, by decide⟩
    P.d 1 3 = 0 * P.d 1 2 ∧ P.d 3 2 = (1 - 0) * P.d 1 2 ∧
      P.d 0 3 ≤ (1 - 0) * P.d 0 1 + 0 * P.d 0 2 := by
  intro P
  have hd : ∀ a b : Fin 4, P.d a b =
      Real.logb 2 ((if (a ∈ ({1, 3} : Finset (Fin 4)) ↔ b ∈ ({1, 3} : Finset (Fin 4))) then 1 else 2 : ℕ) : ℝ) :=
    fun a b => by
      show Real.logb 2 ((cutRank _ (wire ℚ a b 2) : ℕ) : ℝ) = _
      rw [cutRank_wire]
  have h13 : P.d 1 3 = 0 := by rw [hd]; simp
  refine ⟨by rw [h13]; ring, ?_, P.oneIndex_wire (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rw [h13]; ring) ?_⟩ <;>
  · rw [hd, hd]; simp

end OneIndexValues

/-! # 二つの印（原典 prices.tex L494–607：Proposition "Joint convexity of placement"・
Corollary "Geodesic extension" の式 (wire-busemann)）

原典の式 (wire-busemann)（L588–591）は、`C = [A,B]_u`・`C' = [A',B']_u`（L582–583 の記法）に対し
`d(C,C') ≤ (1-u) d(A,A') + u d(B,B')`。原典の証明（L594–597）は Proposition "Joint convexity"
（L502–579）を線の両端に「同じ端点の選び方」で当てる。その Proposition の証明は
外積の恒等式による分解を印ごとに繰り返し（L531–564）、葉のテンソル（補助の添字を含む一般のテンソル）に
「独立な移動」＝ Lemma "One index" を一般のテンソルで当てる（L572）。

ここにあるのは、One index（`oneIndex_wire`、線の場合）を 3 回使うだけで出る弱い形と、
`u ∈ {0, 1}` での (wire-busemann)、およびその実体。(wire-busemann) そのもの（`0 < u < 1`）は未証明。

原典にない限定（すべて docstring に再掲）：
* `A, B, C, A', B', C'` は相異なる（原典は区別しない）。
* `0 ≤ u ≤ 1` を仮定に置く（原典 L590 の `0 ≤ t ≤ 1`）。
-/

section TwoIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 二つの印の弱い形（One index を 3 回）：`C` が `A, B` の間、`C'` が `A', B'` の間（同じ比 `u`）なら
`d(C,C') ≤ (1-u)² d(A,A') + (1-u)u (d(A,B') + d(B,A')) + u² d(B,B')`。
原典 L496–498 の「一端ずつ動かすと、二つの端点を独立に選んだ平均になる」に当たる（原典は式にしていない）。
(wire-busemann)（L588–590）より弱い：交差項 `d(A,B')`, `d(B,A')` が残る。
原典にない限定：`A, B, C, A', B', C'` は相異なる。 -/
theorem busemann_wire_weak {A B C A' B' C' : J}
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) (hA'B' : A' ≠ B') (hA'C' : A' ≠ C')
    (hC'B' : C' ≠ B') (hAA' : A ≠ A') (hAB' : A ≠ B') (hAC' : A ≠ C') (hBA' : B ≠ A')
    (hBB' : B ≠ B') (hBC' : B ≠ C') (hCC' : C ≠ C')
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') :
    P.d C C' ≤ (1 - u) ^ 2 * P.d A A' + (1 - u) * u * (P.d A B' + P.d B A') +
      u ^ 2 * P.d B B' := by
  have h1 := P.oneIndex_wire (z := C') hAC'.symm hBC'.symm hCC'.symm hAB hAC hCB hdAC hdCB
  have h2 := P.oneIndex_wire (z := A) hAA' hAB' hAC' hA'B' hA'C' hC'B' hdAC' hdCB'
  have h3 := P.oneIndex_wire (z := B) hBA' hBB' hBC' hA'B' hA'C' hC'B' hdAC' hdCB'
  rw [P.d_comm C' A, P.d_comm C' B] at h1
  rw [P.d_comm C C']
  have e2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu1)
  have e3 := mul_le_mul_of_nonneg_left h3 hu0
  nlinarith [h1, e2, e3]

/-- (wire-busemann)（原典 L588–590）の端の場合 `u ∈ {0, 1}`：弱い形の交差項が消える。
原典にない限定：`A, B, C, A', B', C'` は相異なる。`0 < u < 1` の場合は含まない（未証明）。 -/
theorem busemann_wire_of_endpoint {A B C A' B' C' : J}
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) (hA'B' : A' ≠ B') (hA'C' : A' ≠ C')
    (hC'B' : C' ≠ B') (hAA' : A ≠ A') (hAB' : A ≠ B') (hAC' : A ≠ C') (hBA' : B ≠ A')
    (hBB' : B ≠ B') (hBC' : B ≠ C') (hCC' : C ≠ C')
    {u : ℝ} (hu : u = 0 ∨ u = 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') :
    P.d C C' ≤ (1 - u) * P.d A A' + u * P.d B B' := by
  have hu0 : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have hu1 : u ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
  have h := P.busemann_wire_weak hAB hAC hCB hA'B' hA'C' hC'B' hAA' hAB' hAC' hBA' hBB' hBC' hCC'
    hu0 hu1 hdAC hdCB hdAC' hdCB'
  rcases hu with rfl | rfl
  · ring_nf at h ⊢; linarith
  · ring_nf at h ⊢; linarith

end SpectralPoint

/-- 実体：有理数体の上、6 者 `Fin 6` の切断 `{0, 2, 3, 5}` の切断ランクの点で、
`A = 0, B = 1, C = 2, A' = 3, B' = 4, C' = 5, u = 0` とすると `busemann_wire_weak` の仮定が
すべて成り立つ。切断ランクの点は線の距離が `0` か `1` しか取らないので、
`0 < u < 1` で `d(A,B) > 0` の実例はこの種の点では作れない（この実例は退化した `u = 0`）。 -/
theorem busemann_wire_weak_witness :
    let P := cutRankPoint ℚ ({0, 2, 3, 5} : Finset (Fin 6)) ⟨0, by simp⟩ ⟨1, by decide⟩
    P.d 0 2 = 0 * P.d 0 1 ∧ P.d 2 1 = (1 - 0) * P.d 0 1 ∧
      P.d 3 5 = 0 * P.d 3 4 ∧ P.d 5 4 = (1 - 0) * P.d 3 4 ∧
      P.d 2 5 ≤ (1 - 0) ^ 2 * P.d 0 3 + (1 - 0) * 0 * (P.d 0 4 + P.d 1 3) + 0 ^ 2 * P.d 1 4 := by
  intro P
  have hd : ∀ a b : Fin 6, P.d a b =
      Real.logb 2 ((if (a ∈ ({0, 2, 3, 5} : Finset (Fin 6)) ↔ b ∈ ({0, 2, 3, 5} : Finset (Fin 6)))
        then 1 else 2 : ℕ) : ℝ) :=
    fun a b => by
      show Real.logb 2 ((cutRank _ (wire ℚ a b 2) : ℕ) : ℝ) = _
      rw [cutRank_wire]
  have h02 : P.d 0 2 = 0 * P.d 0 1 := by rw [hd, hd]; simp
  have h21 : P.d 2 1 = (1 - 0) * P.d 0 1 := by rw [hd, hd]; simp
  have h35 : P.d 3 5 = 0 * P.d 3 4 := by rw [hd, hd]; simp
  have h54 : P.d 5 4 = (1 - 0) * P.d 3 4 := by rw [hd, hd]; simp
  exact ⟨h02, h21, h35, h54, P.busemann_wire_weak (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) le_rfl zero_le_one h02 h21 h35 h54⟩

end TwoIndex

end DIMENTION.TensorExtend

namespace DIMENTION.TensorExtend

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section MarkedIndex

namespace OneIndex

variable (K) in
/-- 印の付いたテンソル：元の添字 `o`（者 `j` ごとに `Fin (n j)`）と、大きさ `Q` の印の添字 `k` の係数
（原典 L405–413 の「局所因子 `k^q` を指定したテンソル」）。
原典にない限定：印の添字は元の添字と別の引数 `Fin Q` として持ち、置いた者では
（元の添字, 印の添字）の対（`finProdFinEquiv`）で 1 本の添字にまとめる。 -/
abbrev MTensor {J : Type*} (n : J → ℕ) (Q : ℕ) := (∀ j, Fin (n j)) → Fin Q → K

theorem diagShape_self (X : J) (Q : ℕ) : diagShape ({X} : Finset J) Q X = Q := by
  simp [diagShape]

/-- 印を者 `X` に置いたテンソル `T_X`（原典 L410–413）：者 `j` の添字は対
（元の添字, 印の添字）で、印の添字は `X` だけで大きさ `Q`、他では大きさ 1。 -/
def place {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J) :
    Tensor K (fun j => n j * diagShape ({X} : Finset J) Q j) :=
  fun i => M (fun j => (finProdFinEquiv.symm (i j)).1)
    (Fin.cast (diagShape_self X Q) (finProdFinEquiv.symm (i X)).2)

/-- 印の付いたテンソルの積（元の添字は者ごとに対、印の添字も対）。 -/
def mprod {n n' : J → ℕ} {Q Q' : ℕ} (M : MTensor K n Q) (M' : MTensor K n' Q') :
    MTensor K (fun j => n j * n' j) (Q * Q') :=
  fun o k => M (fun j => (finProdFinEquiv.symm (o j)).1) (finProdFinEquiv.symm k).1 *
    M' (fun j => (finProdFinEquiv.symm (o j)).2) (finProdFinEquiv.symm k).2

/-- 印の付いたテンソルの冪（原典 L458 の `T^n`、印の大きさは `Q^m`）。 -/
def mpow {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) : (m : ℕ) → MTensor K (pshape n m) (Q ^ m)
  | 0 => fun _ _ => 1
  | m + 1 => mprod (mpow M m) M

theorem split_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (h : a * b = a' * b')
    (z : Fin (a * b)) :
    finProdFinEquiv.symm (Fin.cast h z) =
      (Fin.cast ha (finProdFinEquiv.symm z).1, Fin.cast hb (finProdFinEquiv.symm z).2) := by
  subst ha hb; rfl

theorem cast_join {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (h : a * b = a' * b')
    (x : Fin a) (y : Fin b) :
    Fin.cast h (finProdFinEquiv (x, y)) = finProdFinEquiv (Fin.cast ha x, Fin.cast hb y) := by
  subst ha hb; rfl

theorem split_mark (X : J) (Q Q' : ℕ) (z : Fin (diagShape ({X} : Finset J) (Q * Q') X)) :
    finProdFinEquiv.symm (Fin.cast (diagShape_self X (Q * Q')) z) =
      (Fin.cast (diagShape_self X Q) (finProdFinEquiv.symm (Fin.cast (diagShape_mul {X} Q Q' X) z)).1,
       Fin.cast (diagShape_self X Q')
        (finProdFinEquiv.symm (Fin.cast (diagShape_mul {X} Q Q' X) z)).2) := by
  rw [← split_cast (diagShape_self X Q) (diagShape_self X Q') (by rw [diagShape_self, diagShape_self])]
  rfl

theorem split_mark' (X : J) (Q Q' : ℕ) (a : Fin (diagShape ({X} : Finset J) Q X))
    (b : Fin (diagShape ({X} : Finset J) Q' X)) :
    finProdFinEquiv.symm (Fin.cast (diagShape_self X (Q * Q'))
        (Fin.cast (diagShape_mul {X} Q Q' X).symm (finProdFinEquiv (a, b)))) =
      (Fin.cast (diagShape_self X Q) a, Fin.cast (diagShape_self X Q') b) := by
  have : Fin.cast (diagShape_self X (Q * Q'))
      (Fin.cast (diagShape_mul {X} Q Q' X).symm (finProdFinEquiv (a, b))) =
      finProdFinEquiv (Fin.cast (diagShape_self X Q) a, Fin.cast (diagShape_self X Q') b) := by
    rw [← cast_join (diagShape_self X Q) (diagShape_self X Q')
      (by rw [diagShape_self, diagShape_self])]
    rfl
  rw [this, Equiv.symm_apply_apply]

theorem place_mprod_restricts {n n' : J → ℕ} {Q Q' : ℕ} (M : MTensor K n Q)
    (M' : MTensor K n' Q') (X : J) :
    Restricts (place (mprod M M') X) (tprod (place M X) (place M' X)) := by
  refine restricts_of_comp _ _ (fun j x =>
    finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
        (finProdFinEquiv.symm (Fin.cast (diagShape_mul {X} Q Q' j) (finProdFinEquiv.symm x).2)).1),
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
        (finProdFinEquiv.symm (Fin.cast (diagShape_mul {X} Q Q' j) (finProdFinEquiv.symm x).2)).2)))
    (fun i' => ?_)
  simp only [place, mprod, tprod, Equiv.symm_apply_apply, split_mark]

theorem mprod_place_restricts {n n' : J → ℕ} {Q Q' : ℕ} (M : MTensor K n Q)
    (M' : MTensor K n' Q') (X : J) :
    Restricts (tprod (place M X) (place M' X)) (place (mprod M M') X) := by
  refine restricts_of_comp _ _ (fun j x =>
    finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1),
      Fin.cast (diagShape_mul {X} Q Q' j).symm
        (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
          (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2))))
    (fun i' => ?_)
  simp only [place, mprod, tprod, Equiv.symm_apply_apply, split_mark']

theorem place_ne_zero {n : J → ℕ} {Q : ℕ} {M : MTensor K n Q} (hM : M ≠ 0) (X : J) :
    ∃ i, place M X i ≠ 0 := by
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hM
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ho
  refine ⟨fun j => finProdFinEquiv (o j, ⟨if j = X then k else 0, by
    by_cases hj : j = X
    · subst hj; simp [diagShape]
    · simp [diagShape, hj]⟩), ?_⟩
  have e : place M X (fun j => finProdFinEquiv (o j, ⟨if j = X then k else 0, by
      by_cases hj : j = X
      · subst hj; simp [diagShape]
      · simp [diagShape, hj]⟩)) = M o k := by
    simp only [place, Equiv.symm_apply_apply]
    congr 1
  rw [e]; exact hk

end OneIndex

namespace SpectralPoint

open OneIndex

variable (P : SpectralPoint K J)

/-- 印の付いたテンソルの積の値段は積（印を同じ者に置くとき）。 -/
theorem F_place_mprod {n n' : J → ℕ} {Q Q' : ℕ} (M : MTensor K n Q) (M' : MTensor K n' Q')
    (X : J) : P.F (place (mprod M M') X) = P.F (place M X) * P.F (place M' X) := by
  rw [← P.mul]
  exact le_antisymm (P.mono _ _ (place_mprod_restricts M M' X))
    (P.mono _ _ (mprod_place_restricts M M' X))

/-- `F((T^n)_X) = F(T_X)^n`。 -/
theorem F_place_mpow {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J) (m : ℕ) :
    P.F (place (mpow M m) X) = P.F (place M X) ^ m := by
  induction m with
  | zero =>
    rw [show P.F (place M X) ^ 0 = 1 from pow_zero _]
    exact P.F_eq_one _ (fun j => by simp only [pshape, pow_zero, diagShape_one, one_mul])
      (fun _ => rfl)
  | succ m ih =>
    show P.F (place (mprod (mpow M m) M) X) = _
    rw [P.F_place_mprod, ih, pow_succ]

/-- 零でないテンソルの値は 1 以上（零でない成分を単位へ縮める）。 -/
theorem one_le_F_of_ne {n : J → ℕ} (T : Tensor K n) {i₀ : ∀ j, Fin (n j)} (h : T i₀ ≠ 0)
    (j₀ : J) : 1 ≤ P.F T := by
  have hr : Restricts (unitT K (J := J)) T := by
    refine ⟨fun j _ k => if k = i₀ j then (if j = j₀ then (T i₀)⁻¹ else 1) else 0,
      fun i' => ?_⟩
    rw [Fintype.sum_eq_single i₀]
    · simp only [if_true, Finset.prod_ite_eq', Finset.mem_univ, unitT]
      rw [inv_mul_cancel₀ h]
    · intro i hi
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  have := P.mono _ _ hr
  rwa [P.unit] at this

theorem one_le_F_place {n : J → ℕ} {Q : ℕ} {M : MTensor K n Q} (hM : M ≠ 0) (X : J) :
    1 ≤ P.F (place M X) := by
  obtain ⟨i, hi⟩ := place_ne_zero hM X
  exact P.one_le_F_of_ne _ hi X

end SpectralPoint

end MarkedIndex

end DIMENTION.TensorExtend

namespace DIMENTION.TensorExtend

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section MarkedContract

namespace OneIndex

/-- `place M X` を積の和に分ける局所因子（`p = (o, k)`、係数 `M o k` は者 `X` に載せる）。 -/
def pv {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J) (p : (∀ j, Fin (n j)) × Fin Q) (j : J)
    (x : Fin (n j * diagShape ({X} : Finset J) Q j)) : K :=
  (if (finProdFinEquiv.symm x).1 = p.1 j then 1 else 0) *
    (if j = X then (if ((finProdFinEquiv.symm x).2 : ℕ) = p.2 then M p.1 p.2 else 0) else 1)

theorem place_eq_sum {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J)
    (i : ∀ j, Fin (n j * diagShape ({X} : Finset J) Q j)) :
    place M X i = ∑ p ∈ (univ : Finset ((∀ j, Fin (n j)) × Fin Q)), ∏ j, pv M X p j (i j) := by
  set o : ∀ j, Fin (n j) := fun j => (finProdFinEquiv.symm (i j)).1 with ho
  set k : Fin Q := Fin.cast (diagShape_self X Q) (finProdFinEquiv.symm (i X)).2 with hk
  rw [Finset.sum_eq_single (o, k)]
  · simp only [pv, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.prod_eq_one (fun j _ => if_pos rfl), one_mul, if_pos (by simp [k])]
    rfl
  · intro p _ hp
    by_cases h1 : p.1 = o
    · have h2 : p.2 ≠ k := fun h => hp (Prod.ext h1 h)
      refine Finset.prod_eq_zero (Finset.mem_univ X) ?_
      simp only [pv, if_true]
      rw [if_pos (show (finProdFinEquiv.symm (i X)).1 = p.1 X by rw [h1]),
        if_neg (fun h => h2 (Fin.ext (by rw [hk, Fin.val_cast]; exact h.symm))), mul_zero]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h1
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [pv]
      rw [if_neg (fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem place_local_sum {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J)
    (p : (∀ j, Fin (n j)) × Fin Q) (j : J) (f : Fin (n j) → ℕ → K) :
    ∑ y : Fin (n j * diagShape ({X} : Finset J) Q j),
        f (finProdFinEquiv.symm y).1 ((finProdFinEquiv.symm y).2 : ℕ) * pv M X p j y =
      (if j = X then M p.1 p.2 else 1) * f (p.1 j) (if j = X then (p.2 : ℕ) else 0) := by
  rw [sum_finProd]
  simp only [pv, Equiv.symm_apply_apply]
  rw [Fintype.sum_eq_single (p.1 j) (fun a ha => Finset.sum_eq_zero fun z _ => by simp [ha])]
  simp only [if_true, one_mul]
  by_cases hj : j = X
  · subst hj
    rw [Fintype.sum_eq_single ⟨p.2, by simp [diagShape]⟩]
    · simp [mul_comm]
    · intro z hz
      have : (z : ℕ) ≠ p.2 := fun e => hz (Fin.ext e)
      simp [this]
  · rw [sum_fin_one (by simp [diagShape, hj])]
    simp [hj]

theorem sum_dker_mul {S : Finset J} {q h : ℕ} (hh : h < q) (j : J) (f : ℕ → K) (c : K) :
    ∑ z : Fin (diagShape S q j), f z * (c * dker (K := K) S h j z) =
      f (if j ∈ S then h else 0) * c := by
  rw [← sum_dker hh j (fun z => f z * c)]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `place M X ⊗ diag S₂ q₂ ⊗ diag S₃ q₃` の局所縮約の行列（核 `κ` は目標の添字と
源の値 `(元の添字, 印の値, ラベル, ラベル)` で書く）。 -/
def kerP (n₁ : J → ℕ) (X : J) (Q : ℕ) (S₂ : Finset J) (q₂ : ℕ) (S₃ : Finset J) (q₃ : ℕ)
    {n' : J → ℕ} (κ : ∀ j, Fin (n' j) → Fin (n₁ j) → ℕ → ℕ → ℕ → K) (j : J) :
    Matrix (Fin (n' j))
      (Fin (n₁ j * diagShape ({X} : Finset J) Q j * diagShape S₂ q₂ j * diagShape S₃ q₃ j)) K :=
  fun x k => κ j x (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).1
    ((finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).2 : ℕ)
    ((finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 : ℕ) ((finProdFinEquiv.symm k).2 : ℕ)

theorem kerP_local {n' n₁ : J → ℕ} {Q : ℕ} (M : MTensor K n₁ Q) (X : J) {S₂ S₃ : Finset J}
    {q₂ q₃ : ℕ} (p : (∀ j, Fin (n₁ j)) × Fin Q) (j : J) (x : Fin (n' j))
    (κ : ∀ j, Fin (n' j) → Fin (n₁ j) → ℕ → ℕ → ℕ → K) {s g : ℕ} (hs : s < q₂) (hg : g < q₃) :
    ∑ k, kerP n₁ X Q S₂ q₂ S₃ q₃ κ j x k *
        (pv M X p j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 *
          dker (K := K) S₂ s j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
        dker (K := K) S₃ g j (finProdFinEquiv.symm k).2) =
      (if j = X then M p.1 p.2 else 1) * κ j x (p.1 j) (if j = X then (p.2 : ℕ) else 0)
        (if j ∈ S₂ then s else 0) (if j ∈ S₃ then g else 0) := by
  rw [sum_finProd]
  simp only [kerP, Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun y _ => sum_dker_mul hg j _ _]
  rw [sum_finProd]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun y1 _ => sum_dker_mul hs j
    (fun c => κ j x (finProdFinEquiv.symm y1).1 ((finProdFinEquiv.symm y1).2 : ℕ) c
      (if j ∈ S₃ then g else 0)) (pv M X p j y1)]
  exact place_local_sum M X p j (fun a1 a2 => κ j x a1 a2 (if j ∈ S₂ then s else 0)
    (if j ∈ S₃ then g else 0))

/-- `place M X ⊗ diag S₂ q₂ ⊗ diag S₃ q₃` を局所核で縮約すると、`(o, k)` と共通ラベル `(s, g)` の和。 -/
theorem contract_place2 {n' n₁ : J → ℕ} {Q : ℕ} (M : MTensor K n₁ Q) (X : J)
    {S₂ S₃ : Finset J} (h₂ : S₂.Nonempty) (h₃ : S₃.Nonempty) (q₂ q₃ : ℕ)
    (κ : ∀ j, Fin (n' j) → Fin (n₁ j) → ℕ → ℕ → ℕ → K) (i' : ∀ j, Fin (n' j)) :
    ∑ i, (∏ j, kerP n₁ X Q S₂ q₂ S₃ q₃ κ j (i' j) (i j)) *
        tprod (tprod (place M X) (diag K S₂ q₂)) (diag K S₃ q₃) i
      = ∑ p : (∀ j, Fin (n₁ j)) × Fin Q, M p.1 p.2 * ∑ s ∈ range q₂, ∑ g ∈ range q₃,
          ∏ j, κ j (i' j) (p.1 j) (if j = X then (p.2 : ℕ) else 0) (if j ∈ S₂ then s else 0)
            (if j ∈ S₃ then g else 0) := by
  have h12 := tprod_eq_sum (place M X) (diag K S₂ q₂)
    (univ : Finset ((∀ j, Fin (n₁ j)) × Fin Q)) (range q₂)
    (fun p j k => pv M X p j k) (fun s j k => dker (K := K) S₂ s j k)
    (place_eq_sum M X) (diag_eq_sum h₂ le_rfl)
  have h123 := tprod_eq_sum (tprod (place M X) (diag K S₂ q₂)) (diag K S₃ q₃)
    (univ ×ˢ range q₂) (range q₃)
    (fun pp j (k : Fin (n₁ j * diagShape ({X} : Finset J) Q j * diagShape S₂ q₂ j)) =>
      pv M X pp.1 j (finProdFinEquiv.symm k).1 *
        dker (K := K) S₂ pp.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₃ s j k) h12 (diag_eq_sum h₃ le_rfl)
  rw [contract_of_sum _ ((univ ×ˢ range q₂) ×ˢ range q₃)
    (fun ppp j (k : Fin (n₁ j * diagShape ({X} : Finset J) Q j * diagShape S₂ q₂ j *
        diagShape S₃ q₃ j)) =>
      pv M X ppp.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 *
        dker (K := K) S₂ ppp.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₃ ppp.2 j (finProdFinEquiv.symm k).2) h123,
    Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.prod_congr rfl fun j _ => kerP_local M X p j (i' j) κ (mem_range.mp hs)
    (mem_range.mp hg), Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (mem_univ _)]

end OneIndex

end MarkedContract

end DIMENTION.TensorExtend

namespace DIMENTION.TensorExtend

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section MarkedSplit

namespace OneIndex

/-- 目標の添字 `((元, 印), 線)` の元の添字。 -/
abbrev tO {a b c : ℕ} (x : Fin (a * b * c)) : Fin a :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1
/-- 目標の添字の印の値。 -/
abbrev tM {a b c : ℕ} (x : Fin (a * b * c)) : ℕ :=
  ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2 : ℕ)
/-- 目標の添字の線の値。 -/
abbrev tY {a b c : ℕ} (x : Fin (a * b * c)) : ℕ := ((finProdFinEquiv.symm x).2 : ℕ)

theorem prod_three {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) (f : J → K)
    (hf : ∀ j, j ≠ A → j ≠ B → j ≠ C → f j = 1) :
    ∏ j, f j = f A * f B * f C := by
  rw [← Finset.prod_subset (Finset.subset_univ ({A, B, C} : Finset J)) (fun j _ hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hf j hj.1 hj.2.1 hj.2.2)]
  rw [prod_insert (by simp [hAB, hAC]), prod_insert (by simp [hCB.symm]), prod_singleton]
  ring

theorem prod_two {A B : J} (hAB : A ≠ B) (f : J → K) (hf : ∀ j, j ≠ A → j ≠ B → f j = 1) :
    ∏ j, f j = f A * f B := by
  rw [← Finset.prod_subset (Finset.subset_univ ({A, B} : Finset J)) (fun j _ hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hf j hj.1 hj.2)]
  rw [prod_insert (by simp [hAB]), prod_singleton]

theorem Dv_fin {Q : ℕ} (k : Fin Q) : (Dv Q k : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) = Dm k := by
  unfold Dv; rw [dif_pos k.2]

theorem Lv_of_lt {Q x : ℕ} (h : x < Q) :
    (Lv Q x : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) = Lm ⟨x, h⟩ := by
  unfold Lv; rw [dif_pos h]

/-- 元の添字の一致の積。 -/
theorem prod_orig_eq {n : J → ℕ} (u : ∀ j, Fin (n j)) (o : ∀ j, Fin (n j)) :
    ∏ j, (if u j = o j then (1 : K) else 0) = if u = o then 1 else 0 := by
  rw [Finset.prod_boole]
  by_cases h : u = o
  · rw [if_pos (fun j _ => congrFun h j), if_pos h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [if_neg (fun h' => hj (h' j (mem_univ j))), if_neg h]

/-- `(o, k)` の和で、元の添字を固定する因子があれば `o` が決まる。 -/
theorem sum_pair_orig {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (u : ∀ j, Fin (n j))
    (G : Fin Q → K) :
    ∑ p : (∀ j, Fin (n j)) × Fin Q, M p.1 p.2 * ((if u = p.1 then 1 else 0) * G p.2) =
      ∑ k, M u k * G k := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single u]
  · simp
  · intro o ho
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg (Ne.symm ho)]; ring

/-! ### 一般の印での 2 つの配列（原典 L459–476） -/

/-- 1 つ目の配列の局所核。源は `(T_B ⊗ E_AC(R)) ⊗ E_CB(R₊)`。元の添字はそのまま、
`A` では `α` をそのまま、`C` では `L_i`（`i` は新しい印）、`B` では `D_k`（`k` は `T_B` の印）。 -/
noncomputable def kOne (A B C : J) (Q b : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({C} : Finset J) Q j * diagShape ({A, B} : Finset J) (Q.choose b) j))
    (a1 : Fin (n j)) (a2 c e : ℕ) : K :=
  (if (tO x) = a1 then 1 else 0) *
    (if j = A then (if (tY x) = c then 1 else 0)
    else if j = C then Lv Q (tM x) (lvl Q (b + 1) e) (lvl Q b c)
    else if j = B then Dv Q a2 (lvl Q b (tY x)) (lvl Q (b + 1) e)
    else 1)

/-- 2 つ目の配列の局所核。源は `(T_A ⊗ E_AC(R₋)) ⊗ E_CB(R)`。
`A` では `D_k`（`k` は `T_A` の印）、`C` では `L_i`、`B` では `β` をそのまま。 -/
noncomputable def kTwo (A B C : J) (Q b : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({C} : Finset J) Q j * diagShape ({A, B} : Finset J) (Q.choose b) j))
    (a1 : Fin (n j)) (a2 c e : ℕ) : K :=
  (if (tO x) = a1 then 1 else 0) *
    (if j = A then Dv Q a2 (lvl Q (b - 1) c) (lvl Q b (tY x))
    else if j = C then Lv Q (tM x) (lvl Q b e) (lvl Q (b - 1) c)
    else if j = B then (if (tY x) = e then 1 else 0)
    else 1)

/-- 1 つ目の配列の源 `(T_B ⊗ E_AC(R)) ⊗ E_CB(R₊)`。 -/
def bigOneG {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :=
  tprod (tprod (place M B) (wire K A C (Q.choose b))) (wire K C B (Q.choose (b + 1)))

/-- 2 つ目の配列の源 `(T_A ⊗ E_AC(R₋)) ⊗ E_CB(R)`。 -/
def bigTwoG {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :=
  tprod (tprod (place M A) (wire K A C (Q.choose (b - 1)))) (wire K C B (Q.choose b))

/-- 1 つ目の配列（`bigOneG` の局所縮約として定義）。 -/
noncomputable def arrOneG {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :
    Tensor K (fun j => n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j) :=
  fun i' => ∑ i, (∏ j, kerP n B Q {A, C} (Q.choose b) {C, B} (Q.choose (b + 1))
    (kOne A B C Q b n) j (i' j) (i j)) * bigOneG M A B C b i

/-- 2 つ目の配列（`bigTwoG` の局所縮約として定義）。 -/
noncomputable def arrTwoG {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :
    Tensor K (fun j => n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j) :=
  fun i' => ∑ i, (∏ j, kerP n A Q {A, C} (Q.choose (b - 1)) {C, B} (Q.choose b)
    (kTwo A B C Q b n) j (i' j) (i j)) * bigTwoG M A B C b i

theorem arrOneG_restricts {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :
    Restricts (arrOneG M A B C b) (bigOneG M A B C b) := ⟨_, fun _ => rfl⟩

theorem arrTwoG_restricts {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :
    Restricts (arrTwoG M A B C b) (bigTwoG M A B C b) := ⟨_, fun _ => rfl⟩

section ArraysG

variable {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
include hAB hAC hCB

theorem kOne_prod {n : J → ℕ} {Q b : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j))
    (o : ∀ j, Fin (n j)) (k : ℕ) (c e : ℕ) :
    ∏ j, kOne (K := K) A B C Q b n j (i' j) (o j) (if j = B then k else 0)
        (if j ∈ ({A, C} : Finset J) then c else 0) (if j ∈ ({C, B} : Finset J) then e else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        ((if (tY (i' A)) = c then 1 else 0) * Dv Q k (lvl Q b (tY (i' B))) (lvl Q (b + 1) e) *
          Lv Q (tM (i' C)) (lvl Q (b + 1) e) (lvl Q b c)) := by
  unfold kOne
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_three hAB hAC hCB _ (fun j h1 h2 h3 => by simp [h1, h2, h3])]
  simp [hAC, hCB, hAB.symm, hAC.symm, hCB.symm]

theorem kTwo_prod {n : J → ℕ} {Q b : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j))
    (o : ∀ j, Fin (n j)) (k : ℕ) (c e : ℕ) :
    ∏ j, kTwo (K := K) A B C Q b n j (i' j) (o j) (if j = A then k else 0)
        (if j ∈ ({A, C} : Finset J) then c else 0) (if j ∈ ({C, B} : Finset J) then e else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        (Dv Q k (lvl Q (b - 1) c) (lvl Q b (tY (i' A))) * (if (tY (i' B)) = e then 1 else 0) *
          Lv Q (tM (i' C)) (lvl Q b e) (lvl Q (b - 1) c)) := by
  unfold kTwo
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_three hAB hAC hCB _ (fun j h1 h2 h3 => by simp [h1, h2, h3])]
  simp [hAC, hCB, hAB.symm, hAC.symm, hCB.symm]

/-- 1 つ目の配列の成分：`∑_k T(…k…) (D_k L_i)_{βα}`（原典 L462–465 の左）。 -/
theorem arrOneG_apply {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hR : 1 ≤ Q.choose b)
    (i' : ∀ j, Fin (n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j)) :
    arrOneG M A B C b i' = ∑ k : Fin Q, M (fun j => tO (i' j)) k *
      (Dv Q k * Lv Q (tM (i' C)) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
        (lvl Q b (tY (i' B))) (lvl Q b (tY (i' A))) := by
  have hα : (tY (i' A)) < Q.choose b := val_lt_of_shape hR A _
  unfold arrOneG bigOneG wire
  rw [contract_place2 M B ⟨A, by simp⟩ ⟨C, by simp⟩]
  simp only [kOne_prod hAB hAC hCB]
  rw [← sum_pair_orig M (fun j => tO (i' j))]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Matrix.mul_apply, sum_level (b := b + 1) _ (fun S hS => by
    by_cases h0 : (Lv Q (tM (i' C)) S (lvl Q b (tY (i' A))) : K) = 0
    · rw [h0, mul_zero]
    · exact absurd ((Lv_grade h0).trans (by rw [lvl_card hα])) hS)]
  calc ∑ c ∈ range (Q.choose b), ∑ e ∈ range (Q.choose (b + 1)),
        (if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
          ((if (tY (i' A)) = c then 1 else 0) * Dv Q p.2 (lvl Q b (tY (i' B))) (lvl Q (b + 1) e) *
            Lv Q (tM (i' C)) (lvl Q (b + 1) e) (lvl Q b c))
      = ∑ c ∈ range (Q.choose b), (if (tY (i' A)) = c then 1 else 0) *
          ((if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
            ∑ e ∈ range (Q.choose (b + 1)), Dv Q p.2 (lvl Q b (tY (i' B))) (lvl Q (b + 1) e) *
              Lv Q (tM (i' C)) (lvl Q (b + 1) e) (lvl Q b c)) :=
        Finset.sum_congr rfl fun c _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
    _ = _ := sum_delta hα _

/-- 2 つ目の配列の成分：`∑_k T(…k…) (L_i D_k)_{βα}`（原典 L462–465 の右）。 -/
theorem arrTwoG_apply {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hb : 1 ≤ b)
    (hR : 1 ≤ Q.choose b)
    (i' : ∀ j, Fin (n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j)) :
    arrTwoG M A B C b i' = ∑ k : Fin Q, M (fun j => tO (i' j)) k *
      (Lv Q (tM (i' C)) * Dv Q k : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
        (lvl Q b (tY (i' B))) (lvl Q b (tY (i' A))) := by
  have hα : (tY (i' A)) < Q.choose b := val_lt_of_shape hR A _
  have hβ : (tY (i' B)) < Q.choose b := val_lt_of_shape hR B _
  unfold arrTwoG bigTwoG wire
  rw [contract_place2 M A ⟨A, by simp⟩ ⟨C, by simp⟩]
  simp only [kTwo_prod hAB hAC hCB]
  rw [← sum_pair_orig M (fun j => tO (i' j))]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Matrix.mul_apply, sum_level (b := b - 1) _ (fun S hS => by
    by_cases h0 : (Dv Q p.2 S (lvl Q b (tY (i' A))) : K) = 0
    · rw [h0, mul_zero]
    · have := Dv_grade h0
      rw [lvl_card hα] at this
      exact absurd (by omega) hS)]
  calc ∑ c ∈ range (Q.choose (b - 1)), ∑ e ∈ range (Q.choose b),
        (if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
          (Dv Q p.2 (lvl Q (b - 1) c) (lvl Q b (tY (i' A))) * (if (tY (i' B)) = e then 1 else 0) *
            Lv Q (tM (i' C)) (lvl Q b e) (lvl Q (b - 1) c))
      = ∑ c ∈ range (Q.choose (b - 1)), ∑ e ∈ range (Q.choose b),
          (if (tY (i' B)) = e then 1 else 0) *
          ((if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
            (Lv Q (tM (i' C)) (lvl Q b e) (lvl Q (b - 1) c) *
              Dv Q p.2 (lvl Q (b - 1) c) (lvl Q b (tY (i' A))))) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
    _ = ∑ c ∈ range (Q.choose (b - 1)),
          ((if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
            (Lv Q (tM (i' C)) (lvl Q b (tY (i' B))) (lvl Q (b - 1) c) *
              Dv Q p.2 (lvl Q (b - 1) c) (lvl Q b (tY (i' A))))) :=
        Finset.sum_congr rfl fun c _ => sum_delta hβ _
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- 一般の印での分解（原典 L459–468）：`T_C ⊗ E_AB(R)` は 2 つの配列の和。
外積の恒等式 `D_k L_i + L_i D_k = δ_{ik} I`（`anticomm_apply`）だけを使う。 -/
theorem wire_splitG {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hb : 1 ≤ b) (hbQ : b + 1 ≤ Q) :
    tprod (place M C) (wire K A B (Q.choose b)) = arrOneG M A B C b + arrTwoG M A B C b := by
  have hQ : 1 ≤ Q := by omega
  have hR : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
  funext i'
  rw [Pi.add_apply, arrOneG_apply hAB hAC hCB M hR, arrTwoG_apply hAB hAC hCB M hb hR,
    ← Finset.sum_add_distrib]
  have hi : (tM (i' C)) < Q := val_lt_of_shape hQ C _
  have hα : (tY (i' A)) < Q.choose b := val_lt_of_shape hR A _
  have hβ : (tY (i' B)) < Q.choose b := val_lt_of_shape hR B _
  simp only [← mul_add, Dv_fin, Lv_of_lt hi, ← Matrix.add_apply, anticomm_apply]
  rw [Fintype.sum_eq_single ⟨_, hi⟩ (fun k hk => by rw [if_neg (fun h => hk h.1.symm), mul_zero])]
  unfold tprod place
  rw [wire_apply]
  simp only [true_and]
  have hm : Fin.cast (diagShape_self C Q)
      (finProdFinEquiv.symm (finProdFinEquiv.symm (i' C)).1).2 = ⟨_, hi⟩ := rfl
  rw [hm]
  congr 1
  by_cases h : (tY (i' A)) = (tY (i' B))
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h (lvl_inj hβ hα h').symm)]

end ArraysG

end OneIndex

end MarkedSplit

end DIMENTION.TensorExtend

namespace DIMENTION.TensorExtend

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section MarkedMain

namespace OneIndex

/-- 添字の移動（原典 L418–420）の局所核。源は `(T_B ⊗ E_AB(Q)) ⊗ E_A(1)`。
`A` では新しい印の値を線のラベルへ、`B` では古い印の値を線のラベルへ合わせる。 -/
noncomputable def kMove (A B : J) (Q : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A} : Finset J) Q j)) (a1 : Fin (n j)) (a2 c _g : ℕ) : K :=
  (if (finProdFinEquiv.symm x).1 = a1 then 1 else 0) *
    (if j = A then (if ((finProdFinEquiv.symm x).2 : ℕ) = c then 1 else 0)
    else if j = B then (if a2 = c then 1 else 0)
    else 1)

theorem kMove_prod {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({A} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kMove (K := K) A B Q n j (i' j) (o j) (if j = B then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({A} : Finset J) then g else 0) =
      (if (fun j => (finProdFinEquiv.symm (i' j)).1) = o then 1 else 0) *
        ((if ((finProdFinEquiv.symm (i' A)).2 : ℕ) = s then 1 else 0) *
          (if k = s then 1 else 0)) := by
  unfold kMove
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB.symm]

/-- 添字の移動（原典 L418–420）：`T_A` は `T_B ⊗ E_AB(Q)`（と次元 1 の対角）の局所制限。 -/
theorem place_move_restricts {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q : ℕ} (hQ : 1 ≤ Q)
    (M : MTensor K n Q) :
    Restricts (place M A) (tprod (tprod (place M B) (wire K A B Q)) (diag K {A} 1)) := by
  refine ⟨kerP n B Q {A, B} Q {A} 1 (kMove A B Q n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M B ⟨A, by simp⟩ ⟨A, by simp⟩ Q 1]
  simp only [kMove_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => (finProdFinEquiv.symm (i' j)).1
  set m : ℕ := ((finProdFinEquiv.symm (i' A)).2 : ℕ)
  have hm : m < Q := val_lt_of_shape hQ A _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range Q, (if o = p.1 then (1 : K) else 0) *
        ((if m = s then 1 else 0) * (if (p.2 : ℕ) = s then 1 else 0)) =
      (if o = p.1 then (1 : K) else 0) * (if (p.2 : ℕ) = m then 1 else 0) := by
    intro p
    calc ∑ s ∈ range Q, (if o = p.1 then (1 : K) else 0) *
          ((if m = s then 1 else 0) * (if (p.2 : ℕ) = s then 1 else 0))
        = ∑ s ∈ range Q, (if m = s then 1 else 0) *
          ((if o = p.1 then (1 : K) else 0) * (if (p.2 : ℕ) = s then 1 else 0)) :=
          Finset.sum_congr rfl fun s _ => by ring
      _ = _ := sum_delta hm _
  rw [Finset.sum_congr rfl fun p _ => by rw [e p], sum_pair_orig M o (fun k => if (k : ℕ) = m then 1 else 0),
    Fintype.sum_eq_single ⟨m, hm⟩ (fun k hk => by
      rw [if_neg (fun h => hk (Fin.ext h)), mul_zero]), if_pos rfl, mul_one]
  rfl

theorem val_zero_of_not_mem {S : Finset J} {q : ℕ} {j : J} (hj : j ∉ S)
    (x : Fin (diagShape S q j)) : (x : ℕ) = 0 := by
  have := x.2; simp only [diagShape, if_neg hj] at this; omega

/-- 線を印のあるテンソルとして見たもの：元の添字は者 `z` に 1 本（次元 `q`）、印の値と一致で 1。 -/
def wireM (z : J) (q : ℕ) : MTensor K (diagShape ({z} : Finset J) q) q :=
  fun o k => if (o z : ℕ) = k then 1 else 0

theorem wireM_ne_zero (z : J) {q : ℕ} (hq : 1 ≤ q) : (wireM (K := K) z q) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun j => ⟨0, by unfold diagShape; split_ifs <;> omega⟩))
    ⟨0, by omega⟩
  simp [wireM] at this

/-- 照合：`place (wireM z q) X` は線 `wire X z q` の局所制限。 -/
theorem place_wireM_restricts {X z : J} (hXz : X ≠ z) {q : ℕ} :
    Restricts (place (wireM (K := K) z q) X) (wire K X z q) := by
  refine restricts_of_comp _ _ (fun j x => ⟨((finProdFinEquiv.symm x).1 : ℕ) +
      ((finProdFinEquiv.symm x).2 : ℕ), ?_⟩) (fun i' => ?_)
  · generalize finProdFinEquiv.symm x = y
    have h1 := y.1.2
    have h2 := y.2.2
    by_cases hj : j = z
    · subst hj; simp [diagShape, hXz.symm] at h1 h2 ⊢; omega
    · by_cases hX : j = X
      · subst hX; simp [diagShape, hj] at h1 h2 ⊢; omega
      · simp [diagShape, hj, hX] at h1 h2 ⊢; omega
  · have hz : ((finProdFinEquiv.symm (i' X)).1 : ℕ) = 0 :=
      val_zero_of_not_mem (S := {z}) (q := q) (by simpa using hXz) _
    have hX : ((finProdFinEquiv.symm (i' z)).2 : ℕ) = 0 :=
      val_zero_of_not_mem (S := {X}) (q := q) (by simpa using hXz.symm) _
    simp only [place, wireM, wire_apply, Fin.val_cast, hz, hX, zero_add, add_zero]
    by_cases h : ((finProdFinEquiv.symm (i' z)).1 : ℕ) = ((finProdFinEquiv.symm (i' X)).2 : ℕ)
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- 照合：線 `wire X z q` は `place (wireM z q) X` の局所制限。 -/
theorem wire_place_wireM_restricts {X z : J} (hXz : X ≠ z) {q : ℕ} :
    Restricts (wire K X z q) (place (wireM (K := K) z q) X) := by
  refine restricts_of_comp _ _ (fun j k => finProdFinEquiv
      (⟨if j = z then (k : ℕ) else 0, ?_⟩, ⟨if j = X then (k : ℕ) else 0, ?_⟩)) (fun i' => ?_)
  · have := k.2; unfold diagShape at this ⊢
    by_cases hj : j = z
    · subst hj; simp [hXz.symm] at this ⊢; omega
    · simp [hj]
  · have := k.2; unfold diagShape at this ⊢
    by_cases hj : j = X
    · subst hj; simp [hXz] at this ⊢; omega
    · simp [hj]
  · simp only [place, wireM, wire_apply, Equiv.symm_apply_apply, Fin.val_cast, if_true]
    by_cases h : (i' X : ℕ) = i' z
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

end OneIndex

open OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 照合：`F(place (wireM z q) X) = q^{d(X,z)}`。 -/
theorem F_place_wireM {X z : J} (hXz : X ≠ z) {q : ℕ} (hq : 1 ≤ q) :
    P.F (place (wireM (K := K) z q) X) = (q : ℝ) ^ P.d X z := by
  rw [← P.F_wire_eq_rpow X z hq]
  exact le_antisymm (P.mono _ _ (place_wireM_restricts hXz))
    (P.mono _ _ (wire_place_wireM_restricts hXz))

/-- 添字の移動の評価（原典 L418–420）：`F(T_A) ≤ Q^{d(A,B)} F(T_B)`。 -/
theorem F_place_move {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q : ℕ} (hQ : 1 ≤ Q)
    (M : MTensor K n Q) :
    P.F (place M A) ≤ (Q : ℝ) ^ P.d A B * P.F (place M B) := by
  have h := P.mono _ _ (place_move_restricts hAB hQ M)
  rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hQ, P.F_diag_one, mul_one] at h
  linarith

/-- 劣加法性と局所実現から（原典 L477–483、一般の印）：
`F(T_C) R^{d(A,B)} ≤ F(T_B) R^{d(A,C)} R₊^{d(C,B)} + F(T_A) R₋^{d(A,C)} R^{d(C,B)}`。 -/
theorem F_place_split {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hb : 1 ≤ b) (hbQ : b + 1 ≤ Q) :
    P.F (place M C) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B ≤
      P.F (place M B) * ((Q.choose b : ℕ) : ℝ) ^ P.d A C *
          ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d C B +
        P.F (place M A) * ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A C *
          ((Q.choose b : ℕ) : ℝ) ^ P.d C B := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
  have hRp : 1 ≤ Q.choose (b + 1) := Nat.choose_pos hbQ
  have hRm : 1 ≤ Q.choose (b - 1) := Nat.choose_pos (by omega)
  have e0 : P.F (tprod (place M C) (wire K A B (Q.choose b))) =
      P.F (place M C) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B := by
    rw [P.mul, P.F_wire_eq_rpow _ _ hR]
  have e1 : P.F (bigOneG M A B C b) = P.F (place M B) * ((Q.choose b : ℕ) : ℝ) ^ P.d A C *
      ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d C B := by
    unfold bigOneG
    rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hR, P.F_wire_eq_rpow _ _ hRp]
  have e2 : P.F (bigTwoG M A B C b) = P.F (place M A) *
      ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A C * ((Q.choose b : ℕ) : ℝ) ^ P.d C B := by
    unfold bigTwoG
    rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hRm, P.F_wire_eq_rpow _ _ hR]
  rw [← e0, ← e1, ← e2, wire_splitG hAB hAC hCB M hb hbQ]
  exact (P.F_add_le _ _).trans (add_le_add (P.mono _ _ (arrOneG_restricts M A B C b))
    (P.mono _ _ (arrTwoG_restricts M A B C b)))

/-- 実数の変形（`decompIneq_of_between` の後半と同じ計算）。 -/
theorem decomp_of_split {FA FB FC R Rp Rm t u : ℝ} (hR : 0 < R) (hRp : 0 ≤ Rp) (hRm : 0 ≤ Rm)
    (h : FC * R ^ t ≤ FB * R ^ (u * t) * Rp ^ ((1 - u) * t) +
      FA * Rm ^ (u * t) * R ^ ((1 - u) * t)) :
    FC ≤ FB * (Rp / R) ^ ((1 - u) * t) + FA * (Rm / R) ^ (u * t) := by
  have hsplit : R ^ t = R ^ (u * t) * R ^ ((1 - u) * t) := by
    rw [← Real.rpow_add hR]; congr 1; ring
  rw [Real.div_rpow hRp hR.le, Real.div_rpow hRm hR.le]
  set r1 := R ^ (u * t)
  set r2 := R ^ ((1 - u) * t)
  have hr1 : 0 < r1 := Real.rpow_pos_of_pos hR _
  have hr2 : 0 < r2 := Real.rpow_pos_of_pos hR _
  rw [hsplit] at h
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hr2.ne' hr1.ne', le_div_iff₀ (by positivity)]
  calc FC * (r2 * r1) = FC * (r1 * r2) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- 分解の不等式（原典 L484–486）を一般の印のあるテンソルで：`T^n`（印の次元 `q^n`）に
`F_place_split` を当て、`F((T^n)_X) = F(T_X)^n`（`F_place_mpow`）で戻す。 -/
theorem decompIneq_place {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    {n : J → ℕ} {q : ℕ} (M : MTensor K n q) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    DecompIneq q (P.F (place M A)) (P.F (place M B)) (P.F (place M C)) (P.d A B) u := by
  intro m b _ hb hbQ
  have h := P.F_place_split hAB hAC hCB (mpow M m) hb hbQ
  rw [P.F_place_mpow, P.F_place_mpow, P.F_place_mpow, hdAC, hdCB] at h
  have hR : (0 : ℝ) < (((q ^ m).choose b : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  exact decomp_of_split hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h

/-- 一般の Lemma "One index"（原典 L450–491）：`d(A,C) = u·d(A,B)`, `d(C,B) = (1-u)·d(A,B)` なら、
印のある零でないテンソル `M` について `F(T_C) ≤ F(T_A)^{1-u} F(T_B)^u`。
原典にない限定：`A, B, C` は相異なる（原典は同じ者でもよいとする）。印のあるテンソルは
`MTensor`（元の添字 × 印 `Fin q`）の形に限る。`0 ≤ u ≤ 1` は使わない（仮定から外した）。
`F(T_X)` の正値性は `one_le_F_place`（`M ≠ 0` から `1 ≤ F`）で出す。 -/
theorem oneIndex_place {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    {n : J → ℕ} {q : ℕ} (M : MTensor K n q) (hM : M ≠ 0) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    P.F (place M C) ≤ P.F (place M A) ^ (1 - u) * P.F (place M B) ^ u := by
  have hA := lt_of_lt_of_le one_pos (P.one_le_F_place hM A)
  have hB := lt_of_lt_of_le one_pos (P.one_le_F_place hM B)
  have hC := lt_of_lt_of_le one_pos (P.one_le_F_place hM C)
  rcases Nat.lt_or_ge q 2 with hq | hq
  · rcases Nat.lt_or_ge q 1 with hq0 | hq1
    · exact absurd (funext fun o => funext fun k => absurd k.2 (by omega)) hM
    · have h1 : q = 1 := by omega
      subst h1
      have mAB := P.F_place_move hAB le_rfl M
      have mBA := P.F_place_move hAB.symm le_rfl M
      have mCA := P.F_place_move hAC.symm le_rfl M
      have mAC := P.F_place_move hAC le_rfl M
      simp only [Nat.cast_one, Real.one_rpow, one_mul] at mAB mBA mCA mAC
      have eB : P.F (place M B) = P.F (place M A) := le_antisymm mBA mAB
      have eC : P.F (place M C) = P.F (place M A) := le_antisymm mCA mAC
      rw [eB, eC, ← Real.rpow_add hA]
      simp
  · have ht : 0 ≤ P.d A B :=
      Real.logb_nonneg one_lt_two (P.F_wire_ge_one A B one_le_two)
    have hq1 : 1 ≤ q := by omega
    have hc := P.d_comm A B
    have mAB := P.F_place_move hAB hq1 M
    have mBA := P.F_place_move hAB.symm hq1 M
    rw [← hc] at mBA
    exact oneIndex_core hq hA hB hC ht mAB mBA (P.decompIneq_place hAB hAC hCB M hdAC hdCB)

/-- `oneIndex_place` の対数形：`log F(T_C) ≤ (1-u) log F(T_A) + u log F(T_B)`。 -/
theorem oneIndex_place_log {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    {n : J → ℕ} {q : ℕ} (M : MTensor K n q) (hM : M ≠ 0) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    Real.log (P.F (place M C)) ≤
      (1 - u) * Real.log (P.F (place M A)) + u * Real.log (P.F (place M B)) := by
  have hA := lt_of_lt_of_le one_pos (P.one_le_F_place hM A)
  have hB := lt_of_lt_of_le one_pos (P.one_le_F_place hM B)
  have hC := lt_of_lt_of_le one_pos (P.one_le_F_place hM C)
  have h := Real.log_le_log hC (P.oneIndex_place hAB hAC hCB M hM hdAC hdCB)
  rwa [Real.log_mul (Real.rpow_pos_of_pos hA _).ne' (Real.rpow_pos_of_pos hB _).ne',
    Real.log_rpow hA, Real.log_rpow hB] at h

/-- 系：既存の `oneIndex_wire` を `oneIndex_place`（`M = wireM z 2`）から出し直したもの。 -/
theorem oneIndex_wire_of_place {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    P.d z C ≤ (1 - u) * P.d z A + u * P.d z B := by
  have h := P.oneIndex_place_log hAB hAC hCB (wireM (K := K) z 2) (wireM_ne_zero z one_le_two)
    hdAC hdCB
  rw [P.F_place_wireM hzA.symm one_le_two, P.F_place_wireM hzB.symm one_le_two,
    P.F_place_wireM hzC.symm one_le_two, Nat.cast_ofNat, Real.log_rpow two_pos,
    Real.log_rpow two_pos, Real.log_rpow two_pos, P.d_comm C z, P.d_comm A z, P.d_comm B z] at h
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

end SpectralPoint

end MarkedMain

end DIMENTION.TensorExtend


namespace DIMENTION.TensorExtend

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-!
## 2 印の同時凸性と Busemann 型不等式（PLAN_JOINT.md J1–J6、prices.tex 492–612 行の言い換え）

2 つの印 `X`（第 1 次元 `q₁`）・`Y`（第 2 次元 `q₂`）を持つテンソル `MTensor2` を置き、
`Claim(κ)`（`JClaim`）を `κ = 1`（積の評価）から `κ ↦ κ/2`（冪・分割・`exists_level` の極限）で
`κ = (1/2)^k` まで下げ、`k → ∞` で `jointConvex_two`、`wireV` に当てて `busemann_wire`、
`A = A'`, `B = B'` で `interval_point_unique` を得る。

原典に無い限定:
* 印は 2 つ、両方の比は同じ `u`（原典の一般の `μ` の選び方ではなく同じ選び方だけ）。
* 当事者集合 `J` は有限、次数の符号化は `lvl`（既存の `OneIndex` の形）。
* 印付きテンソルは `MTensor`／`MTensor2`（印の次元を最後の添字に置く形）で表す。
* 各三点組の中で `A ≠ B, A ≠ C, C ≠ B`（`A', B', C'` も同様）を仮定する。三点組をまたぐ
  相異は仮定しない（`C = C'` なども許す）。
-/
section JointMarks

namespace OneIndex

variable (K) in
/-- 印 2 個のテンソル：元の添字 `o` と、印 1 の値（`Fin Q₁`）・印 2 の値（`Fin Q₂`）の係数。 -/
abbrev MTensor2 {J : Type*} (n : J → ℕ) (Q₁ Q₂ : ℕ) := (∀ j, Fin (n j)) → Fin Q₁ → Fin Q₂ → K

/-- 印 2 を者 `Y` に置いて土台へ繰り込み、印 1 だけを残したもの。 -/
def at2 {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (Y : J) :
    MTensor K (fun j => n j * diagShape ({Y} : Finset J) Q₂ j) Q₁ :=
  fun o k => V (fun j => (finProdFinEquiv.symm (o j)).1) k
    (Fin.cast (diagShape_self Y Q₂) (finProdFinEquiv.symm (o Y)).2)

/-- 印 1 を者 `X` に置いて土台へ繰り込み、印 2 だけを残したもの。 -/
def at1 {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X : J) :
    MTensor K (fun j => n j * diagShape ({X} : Finset J) Q₁ j) Q₂ :=
  fun o l => V (fun j => (finProdFinEquiv.symm (o j)).1)
    (Fin.cast (diagShape_self X Q₁) (finProdFinEquiv.symm (o X)).2) l

/-- 3 つ組の添字の 2 番目と 3 番目の入れ替え。 -/
def swap23 {a b c : ℕ} (x : Fin (a * b * c)) : Fin (a * c * b) :=
  finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
    (finProdFinEquiv.symm x).2), (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2)

theorem place_at1_restricts {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X Y : J) :
    Restricts (place (at1 V X) Y) (place (at2 V Y) X) :=
  restricts_of_comp _ _ (fun _ x => swap23 x)
    (fun i' => by simp only [place, at1, at2, swap23, Equiv.symm_apply_apply])

theorem place_at2_restricts {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X Y : J) :
    Restricts (place (at2 V Y) X) (place (at1 V X) Y) :=
  restricts_of_comp _ _ (fun _ x => swap23 x)
    (fun i' => by simp only [place, at1, at2, swap23, Equiv.symm_apply_apply])

/-- 土台の添字の付け替え（局所写像 `e`）は、印を置いた後の制限を与える。 -/
theorem place_reindex {n n' : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (M' : MTensor K n' Q)
    (e : ∀ j, Fin (n' j) → Fin (n j)) (h : ∀ o k, M' o k = M (fun j => e j (o j)) k) (X : J) :
    Restricts (place M' X) (place M X) :=
  restricts_of_comp _ _ (fun j x => finProdFinEquiv (e j (finProdFinEquiv.symm x).1,
      (finProdFinEquiv.symm x).2)) (fun i' => by simp only [place, h, Equiv.symm_apply_apply])

/-- 印 2 個のテンソルの積。 -/
def mprod2 {n n' : J → ℕ} {Q₁ Q₂ Q₁' Q₂' : ℕ} (V : MTensor2 K n Q₁ Q₂)
    (V' : MTensor2 K n' Q₁' Q₂') : MTensor2 K (fun j => n j * n' j) (Q₁ * Q₁') (Q₂ * Q₂') :=
  fun o k l => V (fun j => (finProdFinEquiv.symm (o j)).1) (finProdFinEquiv.symm k).1
      (finProdFinEquiv.symm l).1 *
    V' (fun j => (finProdFinEquiv.symm (o j)).2) (finProdFinEquiv.symm k).2
      (finProdFinEquiv.symm l).2

/-- 印 2 個のテンソルの冪。 -/
def mpow2 {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) :
    (m : ℕ) → MTensor2 K (pshape n m) (Q₁ ^ m) (Q₂ ^ m)
  | 0 => fun _ _ _ => 1
  | m + 1 => mprod2 (mpow2 V m) V

/-- 積の土台の並べ替え（印 2 の対を分ける）。 -/
def eMul (Y : J) (n n' : J → ℕ) (Q₂ Q₂' : ℕ) (j : J)
    (x : Fin (n j * n' j * diagShape ({Y} : Finset J) (Q₂ * Q₂') j)) :
    Fin (n j * diagShape ({Y} : Finset J) Q₂ j * (n' j * diagShape ({Y} : Finset J) Q₂' j)) :=
  finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
      (finProdFinEquiv.symm (Fin.cast (diagShape_mul {Y} Q₂ Q₂' j) (finProdFinEquiv.symm x).2)).1),
    finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
      (finProdFinEquiv.symm (Fin.cast (diagShape_mul {Y} Q₂ Q₂' j) (finProdFinEquiv.symm x).2)).2))

/-- `eMul` の逆向き。 -/
def eMul' (Y : J) (n n' : J → ℕ) (Q₂ Q₂' : ℕ) (j : J)
    (z : Fin (n j * diagShape ({Y} : Finset J) Q₂ j * (n' j * diagShape ({Y} : Finset J) Q₂' j))) :
    Fin (n j * n' j * diagShape ({Y} : Finset J) (Q₂ * Q₂') j) :=
  finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm z).2).1),
    Fin.cast (diagShape_mul {Y} Q₂ Q₂' j).symm
      (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2,
        (finProdFinEquiv.symm (finProdFinEquiv.symm z).2).2)))

theorem at2_mprod_apply {n n' : J → ℕ} {Q₁ Q₂ Q₁' Q₂' : ℕ} (V : MTensor2 K n Q₁ Q₂)
    (V' : MTensor2 K n' Q₁' Q₂') (Y : J) (o) (k) :
    at2 (mprod2 V V') Y o k =
      mprod (at2 V Y) (at2 V' Y) (fun j => eMul Y n n' Q₂ Q₂' j (o j)) k := by
  simp only [at2, mprod, mprod2, eMul, Equiv.symm_apply_apply, split_mark]

theorem mprod_at2_apply {n n' : J → ℕ} {Q₁ Q₂ Q₁' Q₂' : ℕ} (V : MTensor2 K n Q₁ Q₂)
    (V' : MTensor2 K n' Q₁' Q₂') (Y : J) (o) (k) :
    mprod (at2 V Y) (at2 V' Y) o k =
      at2 (mprod2 V V') Y (fun j => eMul' Y n n' Q₂ Q₂' j (o j)) k := by
  simp only [at2, mprod, mprod2, eMul', Equiv.symm_apply_apply, split_mark']

theorem at2_ne_zero {n : J → ℕ} {Q₁ Q₂ : ℕ} {V : MTensor2 K n Q₁ Q₂} (hV : V ≠ 0) (Y : J) :
    at2 V Y ≠ 0 := by
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hV
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ho
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hk
  intro h
  have := congrFun (congrFun h (fun j => finProdFinEquiv (o j, ⟨if j = Y then (l : ℕ) else 0, by
    by_cases hj : j = Y
    · subst hj; simp [diagShape]
    · simp [diagShape, hj]⟩))) k
  simp [at2] at this
  exact hl this

theorem at1_ne_zero {n : J → ℕ} {Q₁ Q₂ : ℕ} {V : MTensor2 K n Q₁ Q₂} (hV : V ≠ 0) (X : J) :
    at1 V X ≠ 0 := by
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hV
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ho
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hk
  intro h
  have := congrFun (congrFun h (fun j => finProdFinEquiv (o j, ⟨if j = X then (k : ℕ) else 0, by
    by_cases hj : j = X
    · subst hj; simp [diagShape]
    · simp [diagShape, hj]⟩))) l
  simp [at1] at this
  exact hl this

end OneIndex

open OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem F_place_at1 {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X Y : J) :
    P.F (place (at1 V X) Y) = P.F (place (at2 V Y) X) :=
  le_antisymm (P.mono _ _ (place_at1_restricts V X Y)) (P.mono _ _ (place_at2_restricts V X Y))

theorem F_place2_mprod {n n' : J → ℕ} {Q₁ Q₂ Q₁' Q₂' : ℕ} (V : MTensor2 K n Q₁ Q₂)
    (V' : MTensor2 K n' Q₁' Q₂') (X Y : J) :
    P.F (place (at2 (mprod2 V V') Y) X) = P.F (place (at2 V Y) X) * P.F (place (at2 V' Y) X) := by
  rw [← P.F_place_mprod]
  exact le_antisymm (P.mono _ _ (place_reindex _ _ _ (at2_mprod_apply V V' Y) X))
    (P.mono _ _ (place_reindex _ _ _ (mprod_at2_apply V V' Y) X))

theorem F_place2_mpow {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X Y : J) (m : ℕ) :
    P.F (place (at2 (mpow2 V m) Y) X) = P.F (place (at2 V Y) X) ^ m := by
  induction m with
  | zero =>
    rw [show P.F (place (at2 V Y) X) ^ 0 = 1 from pow_zero _]
    exact P.F_eq_one _ (fun j => by simp only [pshape, pow_zero, diagShape_one, one_mul])
      (fun _ => rfl)
  | succ m ih =>
    show P.F (place (at2 (mprod2 (mpow2 V m) V) Y) X) = _
    rw [P.F_place2_mprod, ih, pow_succ]

end SpectralPoint

namespace OneIndex

/-- 子テンソルの係数行列 1：`D_k L_i`。 -/
noncomputable def gOne (Q : ℕ) (i k : ℕ) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K :=
  Dv Q k * Lv Q i

/-- 子テンソルの係数行列 2：`L_i D_k`。 -/
noncomputable def gTwo (Q : ℕ) (i k : ℕ) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K :=
  Lv Q i * Dv Q k

/-- 子テンソル：`A, B` に次元 `R = C(Q,b)` のラベル `α, β` を足し、印 `k` を新しい印 `i` に
`G i k` の `(β, α)` 成分で付け替える。 -/
noncomputable def insM {n : J → ℕ} {Q : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    MTensor K (fun j => n j * diagShape ({A, B} : Finset J) (Q.choose b) j) Q :=
  fun o i => ∑ k : Fin Q, M (fun j => (finProdFinEquiv.symm (o j)).1) k *
    G i k (lvl Q b ((finProdFinEquiv.symm (o B)).2 : ℕ))
      (lvl Q b ((finProdFinEquiv.symm (o A)).2 : ℕ))

theorem insM_add {n : J → ℕ} {Q b : ℕ} (A B : J) (M : MTensor K n Q) (o) (i : Fin Q) :
    insM A B b (gOne (K := K) Q) M o i + insM A B b (gTwo (K := K) Q) M o i =
      if lvl Q b ((finProdFinEquiv.symm (o B)).2 : ℕ) = lvl Q b ((finProdFinEquiv.symm (o A)).2 : ℕ)
      then M (fun j => (finProdFinEquiv.symm (o j)).1) i else 0 := by
  unfold insM gOne gTwo
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add, ← Matrix.add_apply, Dv_fin, Lv_of_lt i.2, Fin.eta, anticomm_apply]
  rw [Fintype.sum_eq_single i (fun k hk => by rw [if_neg (fun h => hk h.1.symm), mul_zero])]
  simp

/-- 分割（相異の仮定なし）：`T_C ⊗ E_AB(R)` は 2 つの子テンソルを `C` に置いたものの和の制限。 -/
theorem wire_split_ins {A B C : J} {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hbQ : b ≤ Q) :
    Restricts (tprod (place M C) (wire K A B (Q.choose b)))
      (place (insM A B b (gOne (K := K) Q) M) C + place (insM A B b (gTwo (K := K) Q) M) C) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine restricts_of_comp _ _ (fun _ x => swap23 x) (fun i' => ?_)
  rw [Pi.add_apply]
  unfold place
  rw [insM_add]
  unfold tprod
  rw [wire_apply]
  simp only [swap23, Equiv.symm_apply_apply]
  have hα : ((finProdFinEquiv.symm (i' A)).2 : ℕ) < Q.choose b := val_lt_of_shape hR A _
  have hβ : ((finProdFinEquiv.symm (i' B)).2 : ℕ) < Q.choose b := val_lt_of_shape hR B _
  by_cases h : ((finProdFinEquiv.symm (i' A)).2 : ℕ) = (finProdFinEquiv.symm (i' B)).2
  · rw [if_pos h, if_pos (by rw [h]), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (lvl_inj hβ hα h').symm), mul_zero]

/-- 標準の実現（印を `A` に置く）の局所核。源は `(T_A ⊗ E_AB(R)) ⊗ E_A(1)`。 -/
noncomputable def kStdA (A B : J) (Q b : ℕ) (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
    (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j * diagShape ({A} : Finset J) Q j))
    (a1 : Fin (n j)) (a2 c _e : ℕ) : K :=
  (if tO x = a1 then 1 else 0) *
    (if j = A then G (tY x) a2 (lvl Q b c) (lvl Q b (tM x))
    else if j = B then (if tM x = c then 1 else 0) else 1)

/-- 標準の実現（印を `B` に置く）の局所核。源は `(T_B ⊗ E_AB(R)) ⊗ E_B(1)`。 -/
noncomputable def kStdB (A B : J) (Q b : ℕ) (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
    (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j * diagShape ({B} : Finset J) Q j))
    (a1 : Fin (n j)) (a2 c _e : ℕ) : K :=
  (if tO x = a1 then 1 else 0) *
    (if j = B then G (tY x) a2 (lvl Q b (tM x)) (lvl Q b c)
    else if j = A then (if tM x = c then 1 else 0) else 1)

/-- 別の実現 1 の局所核。源は `(T_B ⊗ E_AB(R₊)) ⊗ E_A(1)`。 -/
noncomputable def kAltOne (A B : J) (Q b : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j * diagShape ({A} : Finset J) Q j))
    (a1 : Fin (n j)) (a2 c _e : ℕ) : K :=
  (if tO x = a1 then 1 else 0) *
    (if j = A then Lv Q (tY x) (lvl Q (b + 1) c) (lvl Q b (tM x))
    else if j = B then Dv Q a2 (lvl Q b (tM x)) (lvl Q (b + 1) c) else 1)

/-- 別の実現 2 の局所核。源は `(T_A ⊗ E_AB(R₋)) ⊗ E_B(1)`。 -/
noncomputable def kAltTwo (A B : J) (Q b : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j * diagShape ({B} : Finset J) Q j))
    (a1 : Fin (n j)) (a2 c _e : ℕ) : K :=
  (if tO x = a1 then 1 else 0) *
    (if j = B then Lv Q (tY x) (lvl Q b (tM x)) (lvl Q (b - 1) c)
    else if j = A then Dv Q a2 (lvl Q (b - 1) c) (lvl Q b (tM x)) else 1)

section Real

variable {A B : J} (hAB : A ≠ B)
include hAB

theorem kStdA_prod {n : J → ℕ} {Q b : ℕ} (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
    (i' : ∀ j, Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j *
      diagShape ({A} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kStdA A B Q b G n j (i' j) (o j) (if j = A then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({A} : Finset J) then g else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        (G (tY (i' A)) k (lvl Q b s) (lvl Q b (tM (i' A))) * (if tM (i' B) = s then 1 else 0)) := by
  unfold kStdA
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB.symm]

theorem kStdB_prod {n : J → ℕ} {Q b : ℕ} (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
    (i' : ∀ j, Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j *
      diagShape ({B} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kStdB A B Q b G n j (i' j) (o j) (if j = B then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({B} : Finset J) then g else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        ((if tM (i' A) = s then 1 else 0) * G (tY (i' B)) k (lvl Q b (tM (i' B))) (lvl Q b s)) := by
  unfold kStdB
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB, hAB.symm]

theorem kAltOne_prod {n : J → ℕ} {Q b : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j *
      diagShape ({A} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kAltOne (K := K) A B Q b n j (i' j) (o j) (if j = B then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({A} : Finset J) then g else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        (Lv Q (tY (i' A)) (lvl Q (b + 1) s) (lvl Q b (tM (i' A))) *
          Dv Q k (lvl Q b (tM (i' B))) (lvl Q (b + 1) s)) := by
  unfold kAltOne
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB, hAB.symm]

theorem kAltTwo_prod {n : J → ℕ} {Q b : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j *
      diagShape ({B} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kAltTwo (K := K) A B Q b n j (i' j) (o j) (if j = A then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({B} : Finset J) then g else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        (Dv Q k (lvl Q (b - 1) s) (lvl Q b (tM (i' A))) *
          Lv Q (tY (i' B)) (lvl Q b (tM (i' B))) (lvl Q (b - 1) s)) := by
  unfold kAltTwo
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB, hAB.symm]

/-- 標準の実現（`A`）：`(insM G M)_A ≤ (T_A ⊗ E_AB(R)) ⊗ E_A(1)`。 -/
theorem ins_std_A {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    Restricts (place (insM A B b G M) A)
      (tprod (tprod (place M A) (wire K A B (Q.choose b))) (diag K {A} 1)) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine ⟨kerP n A Q {A, B} (Q.choose b) {A} 1 (kStdA A B Q b G n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M A ⟨A, by simp⟩ ⟨A, by simp⟩ (Q.choose b) 1]
  simp only [kStdA_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => tO (i' j)
  have hβ : tM (i' B) < Q.choose b := val_lt_of_shape hR B _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range (Q.choose b), (if o = p.1 then (1 : K) else 0) *
        (G (tY (i' A)) p.2 (lvl Q b s) (lvl Q b (tM (i' A))) * (if tM (i' B) = s then 1 else 0)) =
      (if o = p.1 then (1 : K) else 0) *
        G (tY (i' A)) p.2 (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))) := by
    intro p
    rw [← sum_delta hβ (fun s => (if o = p.1 then (1 : K) else 0) *
      G (tY (i' A)) p.2 (lvl Q b s) (lvl Q b (tM (i' A))))]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun p _ => by rw [e p],
    sum_pair_orig M o (fun k => G (tY (i' A)) k (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))))]
  rfl

/-- 標準の実現（`B`）：`(insM G M)_B ≤ (T_B ⊗ E_AB(R)) ⊗ E_B(1)`。 -/
theorem ins_std_B {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    Restricts (place (insM A B b G M) B)
      (tprod (tprod (place M B) (wire K A B (Q.choose b))) (diag K {B} 1)) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine ⟨kerP n B Q {A, B} (Q.choose b) {B} 1 (kStdB A B Q b G n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M B ⟨A, by simp⟩ ⟨B, by simp⟩ (Q.choose b) 1]
  simp only [kStdB_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => tO (i' j)
  have hα : tM (i' A) < Q.choose b := val_lt_of_shape hR A _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range (Q.choose b), (if o = p.1 then (1 : K) else 0) *
        ((if tM (i' A) = s then 1 else 0) * G (tY (i' B)) p.2 (lvl Q b (tM (i' B))) (lvl Q b s)) =
      (if o = p.1 then (1 : K) else 0) *
        G (tY (i' B)) p.2 (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))) := by
    intro p
    rw [← sum_delta hα (fun s => (if o = p.1 then (1 : K) else 0) *
      G (tY (i' B)) p.2 (lvl Q b (tM (i' B))) (lvl Q b s))]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun p _ => by rw [e p],
    sum_pair_orig M o (fun k => G (tY (i' B)) k (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))))]
  rfl

/-- 別の実現 1：`(insM (D L) M)_A ≤ (T_B ⊗ E_AB(R₊)) ⊗ E_A(1)`（`R₊ = C(Q,b+1)`）。 -/
theorem ins_alt_one {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q) (M : MTensor K n Q) :
    Restricts (place (insM A B b (gOne (K := K) Q) M) A)
      (tprod (tprod (place M B) (wire K A B (Q.choose (b + 1)))) (diag K {A} 1)) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine ⟨kerP n B Q {A, B} (Q.choose (b + 1)) {A} 1 (kAltOne A B Q b n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M B ⟨A, by simp⟩ ⟨A, by simp⟩ (Q.choose (b + 1)) 1]
  simp only [kAltOne_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => tO (i' j)
  have hα : tM (i' A) < Q.choose b := val_lt_of_shape hR A _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range (Q.choose (b + 1)), (if o = p.1 then (1 : K) else 0) *
        (Lv Q (tY (i' A)) (lvl Q (b + 1) s) (lvl Q b (tM (i' A))) *
          Dv Q p.2 (lvl Q b (tM (i' B))) (lvl Q (b + 1) s)) =
      (if o = p.1 then (1 : K) else 0) *
        gOne Q (tY (i' A)) p.2 (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))) := by
    intro p
    unfold gOne
    rw [Matrix.mul_apply, sum_level (b := b + 1) _ (fun S hS => by
      by_cases h0 : (Lv Q (tY (i' A)) S (lvl Q b (tM (i' A))) : K) = 0
      · rw [h0, mul_zero]
      · exact absurd ((Lv_grade h0).trans (by rw [lvl_card hα])) hS), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun p _ => by rw [e p],
    sum_pair_orig M o (fun k => gOne Q (tY (i' A)) k (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))))]
  rfl

/-- 別の実現 2：`(insM (L D) M)_B ≤ (T_A ⊗ E_AB(R₋)) ⊗ E_B(1)`（`R₋ = C(Q,b-1)`）。 -/
theorem ins_alt_two {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q) (M : MTensor K n Q) :
    Restricts (place (insM A B b (gTwo (K := K) Q) M) B)
      (tprod (tprod (place M A) (wire K A B (Q.choose (b - 1)))) (diag K {B} 1)) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine ⟨kerP n A Q {A, B} (Q.choose (b - 1)) {B} 1 (kAltTwo A B Q b n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M A ⟨A, by simp⟩ ⟨B, by simp⟩ (Q.choose (b - 1)) 1]
  simp only [kAltTwo_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => tO (i' j)
  have hα : tM (i' A) < Q.choose b := val_lt_of_shape hR A _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range (Q.choose (b - 1)), (if o = p.1 then (1 : K) else 0) *
        (Dv Q p.2 (lvl Q (b - 1) s) (lvl Q b (tM (i' A))) *
          Lv Q (tY (i' B)) (lvl Q b (tM (i' B))) (lvl Q (b - 1) s)) =
      (if o = p.1 then (1 : K) else 0) *
        gTwo Q (tY (i' B)) p.2 (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))) := by
    intro p
    unfold gTwo
    rw [Matrix.mul_apply, sum_level (b := b - 1) _ (fun S hS => by
      by_cases h0 : (Dv Q p.2 S (lvl Q b (tM (i' A))) : K) = 0
      · rw [h0, mul_zero]
      · have := Dv_grade h0
        rw [lvl_card hα] at this
        exact absurd (by omega) hS), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun p _ => by rw [e p],
    sum_pair_orig M o (fun k => gTwo Q (tY (i' B)) k (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))))]
  rfl

end Real

/-- 印 2 個のテンソルの子：印 1 を `insM` と同じ規則で付け替え、印 2 はそのまま。 -/
noncomputable def ins2 {n : J → ℕ} {Q₁ Q₂ : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q₁)) (Finset (Fin Q₁)) K) (V : MTensor2 K n Q₁ Q₂) :
    MTensor2 K (fun j => n j * diagShape ({A, B} : Finset J) (Q₁.choose b) j) Q₁ Q₂ :=
  fun o i l => ∑ k : Fin Q₁, V (fun j => (finProdFinEquiv.symm (o j)).1) k l *
    G i k (lvl Q₁ b ((finProdFinEquiv.symm (o B)).2 : ℕ))
      (lvl Q₁ b ((finProdFinEquiv.symm (o A)).2 : ℕ))

theorem at2_ins2_apply {n : J → ℕ} {Q₁ Q₂ : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q₁)) (Finset (Fin Q₁)) K) (V : MTensor2 K n Q₁ Q₂) (Y : J)
    (o) (i) :
    at2 (ins2 A B b G V) Y o i = insM A B b G (at2 V Y) (fun j => swap23 (o j)) i := by
  simp only [at2, ins2, insM, swap23, Equiv.symm_apply_apply]

theorem insM_at2_apply {n : J → ℕ} {Q₁ Q₂ : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q₁)) (Finset (Fin Q₁)) K) (V : MTensor2 K n Q₁ Q₂) (Y : J)
    (o) (i) :
    insM A B b G (at2 V Y) o i = at2 (ins2 A B b G V) Y (fun j => swap23 (o j)) i := by
  simp only [at2, ins2, insM, swap23, Equiv.symm_apply_apply]

/-- 線を印 2 個のテンソルとして見たもの：元の添字は無し（次元 1）、2 つの印の値が等しいとき 1。 -/
def wireV : MTensor2 K (fun _ : J => 1) 2 2 := fun _ k l => if k = l then 1 else 0

theorem wireV_ne_zero : (wireV (K := K) (J := J)) ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrFun h (fun _ => ⟨0, Nat.one_pos⟩)) ⟨0, two_pos⟩) ⟨0, two_pos⟩
  simp [wireV] at this

theorem shape_pos {S : Finset J} {q : ℕ} (hq : 1 ≤ q) (j : J) : 0 < diagShape S q j := by
  unfold diagShape; split_ifs <;> omega

end OneIndex

open OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem F_ins_std_A {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    P.F (place (insM A B b G M) A) ≤ P.F (place M A) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B := by
  have h := P.mono _ _ (ins_std_A hAB hbQ G M)
  rwa [P.mul, P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos hbQ), P.F_diag_one, mul_one] at h

theorem F_ins_std_B {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    P.F (place (insM A B b G M) B) ≤ P.F (place M B) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B := by
  have h := P.mono _ _ (ins_std_B hAB hbQ G M)
  rwa [P.mul, P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos hbQ), P.F_diag_one, mul_one] at h

theorem F_ins_alt_one {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q b : ℕ} (hbQ : b + 1 ≤ Q)
    (M : MTensor K n Q) :
    P.F (place (insM A B b (gOne (K := K) Q) M) A) ≤
      P.F (place M B) * ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d A B := by
  have h := P.mono _ _ (ins_alt_one hAB (by omega : b ≤ Q) M)
  rwa [P.mul, P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos hbQ), P.F_diag_one, mul_one] at h

theorem F_ins_alt_two {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (M : MTensor K n Q) :
    P.F (place (insM A B b (gTwo (K := K) Q) M) B) ≤
      P.F (place M A) * ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A B := by
  have h := P.mono _ _ (ins_alt_two hAB hbQ M)
  rwa [P.mul, P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos (by omega)), P.F_diag_one,
    mul_one] at h

/-- 分割の評価（相異の仮定なし）：`F(T_C) R^{d(A,B)} ≤ F(子 1 を C に) + F(子 2 を C に)`。 -/
theorem F_split_ins {A B C : J} {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q) (M : MTensor K n Q) :
    P.F (place M C) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B ≤
      P.F (place (insM A B b (gOne (K := K) Q) M) C) +
        P.F (place (insM A B b (gTwo (K := K) Q) M) C) := by
  have h := P.mono _ _ (wire_split_ins (A := A) (B := B) (C := C) M hbQ)
  rw [P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos hbQ)] at h
  exact h.trans (P.F_add_le _ _)

theorem F_place_ins2 {n : J → ℕ} {Q₁ Q₂ : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q₁)) (Finset (Fin Q₁)) K) (V : MTensor2 K n Q₁ Q₂)
    (X Y : J) :
    P.F (place (at2 (ins2 A B b G V) Y) X) = P.F (place (insM A B b G (at2 V Y)) X) :=
  le_antisymm
    (P.mono _ _ (place_reindex _ _ (fun _ x => swap23 x) (fun o i => at2_ins2_apply A B b G V Y o i) X))
    (P.mono _ _ (place_reindex _ _ (fun _ x => swap23 x) (fun o i => insM_at2_apply A B b G V Y o i) X))

theorem F_place2_zero {n : J → ℕ} {q₁ q₂ : ℕ} (X Y : J) :
    P.F (place (at2 (0 : MTensor2 K n q₁ q₂) Y) X) = 0 := by
  have : place (at2 (0 : MTensor2 K n q₁ q₂) Y) X = 0 := by funext i; rfl
  rw [this, P.zero]

theorem F_pos_place2 {n : J → ℕ} {q₁ q₂ : ℕ} {V : MTensor2 K n q₁ q₂} (hV : V ≠ 0) (X Y : J) :
    0 < P.F (place (at2 V Y) X) :=
  lt_of_lt_of_le one_pos (P.one_le_F_place (at2_ne_zero hV Y) X)

/-- 実数の補題：`F ≤ F₀^p R^t`, `F₀ ≤ e^N` なら `F ≤ e^{pN + t log R}`。 -/
theorem le_exp_of_bound {F F0 R N t : ℝ} {p : ℕ} (hR : 0 < R) (hF0 : 0 ≤ F0)
    (h : F ≤ F0 ^ p * R ^ t) (h0 : F0 ≤ Real.exp N) :
    F ≤ Real.exp (p * N + t * Real.log R) := by
  calc F ≤ F0 ^ p * R ^ t := h
    _ ≤ Real.exp N ^ p * R ^ t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF0 h0 p) (Real.rpow_nonneg hR.le _)
    _ = _ := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hR, ← Real.exp_add, mul_comm (Real.log R) t]

/-- 実数の補題：`1/Q ≤ y ≤ Q` なら `|log y| ≤ log Q`。 -/
theorem abs_log_le_of {y Q : ℝ} (hQ : 1 ≤ Q) (h1 : 1 ≤ Q * y) (h2 : y ≤ Q) :
    |Real.log y| ≤ Real.log Q := by
  have hy : 0 < y := by
    by_contra h; have := not_lt.mp h; nlinarith
  rw [abs_le]
  constructor
  · have := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul (by linarith) hy.ne'] at this
    linarith
  · exact Real.log_le_log hy h2

/-- 二項係数の比の対数の評価：`|log R₊ − log R| ≤ log Q`。 -/
theorem abs_log_choose_succ {Q b : ℕ} (hb : b + 1 ≤ Q) :
    |Real.log ((Q.choose (b + 1) : ℕ) : ℝ) - Real.log ((Q.choose b : ℕ) : ℝ)| ≤ Real.log Q := by
  have hR : (0 : ℝ) < (Q.choose b : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hRp : (0 : ℝ) < (Q.choose (b + 1) : ℕ) := by exact_mod_cast Nat.choose_pos hb
  rw [← Real.log_div hRp.ne' hR.ne', choose_succ_div (by omega)]
  have hb' : (b : ℝ) + 1 ≤ Q := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine abs_log_le_of (by linarith) ?_ ?_
  · rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- 二項係数の比の対数の評価：`|log R₋ − log R| ≤ log Q`。 -/
theorem abs_log_choose_pred {Q b : ℕ} (hb1 : 1 ≤ b) (hb : b ≤ Q) :
    |Real.log ((Q.choose (b - 1) : ℕ) : ℝ) - Real.log ((Q.choose b : ℕ) : ℝ)| ≤ Real.log Q := by
  have hR : (0 : ℝ) < (Q.choose b : ℕ) := by exact_mod_cast Nat.choose_pos hb
  have hRm : (0 : ℝ) < (Q.choose (b - 1) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [← Real.log_div hRm.ne' hR.ne', choose_pred_div hb1 hb]
  have hb' : (b : ℝ) ≤ Q := by exact_mod_cast hb
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  refine abs_log_le_of (by linarith) ?_ ?_
  · rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- J2（積の評価）：印 1 で One index、続いて印 2 で One index（`A, B` それぞれ）を当てると
`log F(V[C,C']) ≤ (1-u)N₀₀ + uN₁₁ + u(1-u)(N₀₁ + N₁₀ − N₀₀ − N₁₁)`。
`V = 0` でも成り立つ（左辺が 0）。 -/
theorem jprod_bound {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B')
    {n : J → ℕ} {q₁ q₂ : ℕ} (V : MTensor2 K n q₁ q₂) {N₀₀ N₀₁ N₁₀ N₁₁ : ℝ}
    (h00 : P.F (place (at2 V A') A) ≤ Real.exp N₀₀) (h01 : P.F (place (at2 V B') A) ≤ Real.exp N₀₁)
    (h10 : P.F (place (at2 V A') B) ≤ Real.exp N₁₀) (h11 : P.F (place (at2 V B') B) ≤ Real.exp N₁₁) :
    P.F (place (at2 V C') C) ≤ Real.exp ((1 - u) * N₀₀ + u * N₁₁ +
      u * (1 - u) * (N₀₁ + N₁₀ - N₀₀ - N₁₁)) := by
  by_cases hV : V = 0
  · subst hV; rw [P.F_place2_zero]; exact (Real.exp_pos _).le
  have hlog : ∀ {X Y : J} {N : ℝ}, P.F (place (at2 V Y) X) ≤ Real.exp N →
      Real.log (P.F (place (at2 V Y) X)) ≤ N := fun h =>
    (Real.log_le_iff_le_exp (P.F_pos_place2 hV _ _)).mpr h
  rw [← Real.log_le_iff_le_exp (P.F_pos_place2 hV _ _)]
  have e1 := P.oneIndex_place_log hAB hAC hCB (at2 V C') (at2_ne_zero hV C') hdAC hdCB
  have eA := P.oneIndex_place_log hA'B' hA'C' hC'B' (at1 V A) (at1_ne_zero hV A) hdAC' hdCB'
  have eB := P.oneIndex_place_log hA'B' hA'C' hC'B' (at1 V B) (at1_ne_zero hV B) hdAC' hdCB'
  simp only [P.F_place_at1] at eA eB
  have l00 := hlog h00
  have l01 := hlog h01
  have l10 := hlog h10
  have l11 := hlog h11
  have hv : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have a1 := mul_le_mul_of_nonneg_left eA hv
  have a2 := mul_le_mul_of_nonneg_left eB hu0
  have b1 := mul_le_mul_of_nonneg_left l00 (mul_nonneg hv hv)
  have b2 := mul_le_mul_of_nonneg_left l01 (mul_nonneg hv hu0)
  have b3 := mul_le_mul_of_nonneg_left l10 (mul_nonneg hu0 hv)
  have b4 := mul_le_mul_of_nonneg_left l11 (mul_nonneg hu0 hu0)
  nlinarith

variable (K) in
/-- 主張 `Claim(κ)`（計画 §4.4）：任意の印 2 個のテンソル `V` と、角の評価
`F(V[X,Y]) ≤ e^{N_XY}`（`X ∈ {A,B}`, `Y ∈ {A',B'}`）、差の条件
`|N₀₀ − N₁₀|, |N₀₁ − N₁₁| ≤ d(A,B) log q₁` から
`F(V[C,C']) ≤ exp((1-u)N₀₀ + uN₁₁ + κ u(1-u) max(N₀₁ + N₁₀ − N₀₀ − N₁₁, 0))`。 -/
def JClaim (P : SpectralPoint K J) (A B C A' B' C' : J) (u κ : ℝ) : Prop :=
  ∀ (n : J → ℕ) (q₁ q₂ : ℕ) (V : MTensor2 K n q₁ q₂) (N₀₀ N₀₁ N₁₀ N₁₁ : ℝ),
    P.F (place (at2 V A') A) ≤ Real.exp N₀₀ → P.F (place (at2 V B') A) ≤ Real.exp N₀₁ →
    P.F (place (at2 V A') B) ≤ Real.exp N₁₀ → P.F (place (at2 V B') B) ≤ Real.exp N₁₁ →
    |N₀₀ - N₁₀| ≤ P.d A B * Real.log q₁ → |N₀₁ - N₁₁| ≤ P.d A B * Real.log q₁ →
    P.F (place (at2 V C') C) ≤ Real.exp ((1 - u) * N₀₀ + u * N₁₁ +
      κ * (u * (1 - u)) * max (N₀₁ + N₁₀ - N₀₀ - N₁₁) 0)

/-- J2：`Claim(1)`（積の評価から）。 -/
theorem jclaim_one {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') :
    JClaim K P A B C A' B' C' u 1 := by
  intro n q₁ q₂ V N₀₀ N₀₁ N₁₀ N₁₁ h00 h01 h10 h11 _ _
  refine (P.jprod_bound hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB' V
    h00 h01 h10 h11).trans (Real.exp_le_exp.mpr ?_)
  have hw : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
  have := mul_le_mul_of_nonneg_left (le_max_left (N₀₁ + N₁₀ - N₀₀ - N₁₁) 0) hw
  linarith

/-- J3 の 1 段（冪 `p`・次数 `b` を固定）：`V^p` に分割を当て、2 つの子に `Claim(κ)` を当てる。
子 1 の角 `[A,B']` は別の実現（`T_B ⊗ E_AB(R₊)`）、子 2 の角 `[B,A']` は別の実現
（`T_A ⊗ E_AB(R₋)`）、他の角は標準の実現で評価する。 -/
theorem jstep_level {A B C A' B' C' : J} (hAB : A ≠ B) {u κ : ℝ}
    (hκ : JClaim K P A B C A' B' C' u κ)
    {n : J → ℕ} {q₁ q₂ : ℕ} (V : MTensor2 K n q₁ q₂) (hV : V ≠ 0) {N₀₀ N₀₁ N₁₀ N₁₁ : ℝ}
    (h00 : P.F (place (at2 V A') A) ≤ Real.exp N₀₀) (h01 : P.F (place (at2 V B') A) ≤ Real.exp N₀₁)
    (h10 : P.F (place (at2 V A') B) ≤ Real.exp N₁₀) (h11 : P.F (place (at2 V B') B) ≤ Real.exp N₁₁)
    (hd0 : |N₀₀ - N₁₀| ≤ P.d A B * Real.log q₁) (hd1 : |N₀₁ - N₁₁| ≤ P.d A B * Real.log q₁)
    {p b : ℕ} (hb1 : 1 ≤ b) (hb2 : b + 1 ≤ q₁ ^ p) :
    p * Real.log (P.F (place (at2 V C') C)) ≤ Real.log 2 + p * ((1 - u) * N₀₀ + u * N₁₁) +
      max (κ * (u * (1 - u)) * max (p * (N₁₀ - N₀₀) + P.d A B *
            (Real.log (((q₁ ^ p).choose (b + 1) : ℕ) : ℝ) -
              Real.log (((q₁ ^ p).choose b : ℕ) : ℝ))) 0)
        (κ * (u * (1 - u)) * max (p * (N₀₁ - N₁₁) + P.d A B *
            (Real.log (((q₁ ^ p).choose (b - 1) : ℕ) : ℝ) -
              Real.log (((q₁ ^ p).choose b : ℕ) : ℝ))) 0) := by
  have hbQ : b ≤ q₁ ^ p := by omega
  have hR : (0 : ℝ) < ((q₁ ^ p).choose b : ℕ) := by exact_mod_cast Nat.choose_pos hbQ
  have hRp : (0 : ℝ) < ((q₁ ^ p).choose (b + 1) : ℕ) := by exact_mod_cast Nat.choose_pos hb2
  have hRm : (0 : ℝ) < ((q₁ ^ p).choose (b - 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have ht : 0 ≤ P.d A B := Real.logb_nonneg one_lt_two (P.F_wire_ge_one A B one_le_two)
  have hlogQ : Real.log (((q₁ ^ p : ℕ) : ℝ)) = p * Real.log q₁ := by
    rw [Nat.cast_pow, Real.log_pow]
  have hFV : ∀ X Y : J, P.F (place (at2 (mpow2 V p) Y) X) = P.F (place (at2 V Y) X) ^ p :=
    fun X Y => P.F_place2_mpow V X Y p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hF := P.F_pos_place2 hV C C'
  have hsuc := abs_log_choose_succ hb2
  have hpre := abs_log_choose_pred hb1 hbQ
  rw [hlogQ] at hsuc hpre
  set t := P.d A B with ht_def
  set lR := Real.log (((q₁ ^ p).choose b : ℕ) : ℝ) with hlR
  set lRp := Real.log (((q₁ ^ p).choose (b + 1) : ℕ) : ℝ) with hlRp
  set lRm := Real.log (((q₁ ^ p).choose (b - 1) : ℕ) : ℝ) with hlRm
  have c1 := hκ _ (q₁ ^ p) (q₂ ^ p) (ins2 A B b (gOne (K := K) (q₁ ^ p)) (mpow2 V p))
    (p * N₀₀ + t * lR) (p * N₁₁ + t * lRp) (p * N₁₀ + t * lR) (p * N₁₁ + t * lR)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_A hAB hbQ _ _) h00)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hRp (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_alt_one hAB hb2 _) h11)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_B hAB hbQ _ _) h10)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_B hAB hbQ _ _) h11)
    (by
      rw [hlogQ, show p * N₀₀ + t * lR - (p * N₁₀ + t * lR) = p * (N₀₀ - N₁₀) by ring, abs_mul,
        abs_of_nonneg hp0]
      exact (mul_le_mul_of_nonneg_left hd0 hp0).trans_eq (by ring))
    (by
      rw [hlogQ, show p * N₁₁ + t * lRp - (p * N₁₁ + t * lR) = t * (lRp - lR) by ring, abs_mul,
        abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hsuc ht)
  have c2 := hκ _ (q₁ ^ p) (q₂ ^ p) (ins2 A B b (gTwo (K := K) (q₁ ^ p)) (mpow2 V p))
    (p * N₀₀ + t * lR) (p * N₀₁ + t * lR) (p * N₀₀ + t * lRm) (p * N₁₁ + t * lR)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_A hAB hbQ _ _) h00)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_A hAB hbQ _ _) h01)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hRm (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_alt_two hAB hbQ _) h00)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_B hAB hbQ _ _) h11)
    (by
      rw [hlogQ, show p * N₀₀ + t * lR - (p * N₀₀ + t * lRm) = t * (lR - lRm) by ring, abs_mul,
        abs_of_nonneg ht, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hpre ht)
    (by
      rw [hlogQ, show p * N₀₁ + t * lR - (p * N₁₁ + t * lR) = p * (N₀₁ - N₁₁) by ring, abs_mul,
        abs_of_nonneg hp0]
      exact (mul_le_mul_of_nonneg_left hd1 hp0).trans_eq (by ring))
  rw [show p * N₁₁ + t * lRp + (p * N₁₀ + t * lR) - (p * N₀₀ + t * lR) - (p * N₁₁ + t * lR) =
    p * (N₁₀ - N₀₀) + t * (lRp - lR) by ring] at c1
  rw [show p * N₀₁ + t * lR + (p * N₀₀ + t * lRm) - (p * N₀₀ + t * lR) - (p * N₁₁ + t * lR) =
    p * (N₀₁ - N₁₁) + t * (lRm - lR) by ring] at c2
  have hs := P.F_split_ins (A := A) (B := B) (C := C) hbQ (at2 (mpow2 V p) C')
  rw [← P.F_place_ins2, ← P.F_place_ins2, hFV] at hs
  set Y := (1 - u) * (p * N₀₀ + t * lR) + u * (p * N₁₁ + t * lR) with hY
  set M1 := κ * (u * (1 - u)) * max (p * (N₁₀ - N₀₀) + t * (lRp - lR)) 0
  set M2 := κ * (u * (1 - u)) * max (p * (N₀₁ - N₁₁) + t * (lRm - lR)) 0
  have key : P.F (place (at2 V C') C) ^ p * (((q₁ ^ p).choose b : ℕ) : ℝ) ^ t ≤
      2 * Real.exp (Y + max M1 M2) := by
    calc _ ≤ _ := hs
      _ ≤ Real.exp (Y + M1) + Real.exp (Y + M2) := add_le_add c1 c2
      _ ≤ Real.exp (Y + max M1 M2) + Real.exp (Y + max M1 M2) :=
          add_le_add (Real.exp_le_exp.mpr (by linarith [le_max_left M1 M2]))
            (Real.exp_le_exp.mpr (by linarith [le_max_right M1 M2]))
      _ = _ := by ring
  have hl := Real.log_le_log (mul_pos (pow_pos hF p) (Real.rpow_pos_of_pos hR t)) key
  rw [Real.log_mul (pow_pos hF p).ne' (Real.rpow_pos_of_pos hR t).ne', Real.log_pow,
    Real.log_rpow hR, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hl
  have eY : Y = p * ((1 - u) * N₀₀ + u * N₁₁) + t * lR := by rw [hY]; ring
  linarith

open Filter Topology in
/-- J3（半減の段）：`Claim(κ) ⇒ Claim(κ/2)`。`m ≤ 0` は積の評価、`m > 0` では
`s = (D₀ + D₁)/(2 t log q₁)` の次数の列（`exists_level`）で `jstep_level` を `p → ∞` に送る。 -/
theorem jclaim_half {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') {κ : ℝ}
    (hκ : JClaim K P A B C A' B' C' u κ) : JClaim K P A B C A' B' C' u (κ / 2) := by
  intro n q₁ q₂ V N₀₀ N₀₁ N₁₀ N₁₁ h00 h01 h10 h11 hd0 hd1
  have hw : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
  rcases le_or_gt (N₀₁ + N₁₀ - N₀₀ - N₁₁) 0 with hm | hm
  · refine (P.jprod_bound hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB' V
      h00 h01 h10 h11).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_right hm]
    have := mul_nonpos_of_nonneg_of_nonpos hw hm
    linarith
  by_cases hV : V = 0
  · subst hV; rw [P.F_place2_zero]; exact (Real.exp_pos _).le
  have hF := P.F_pos_place2 hV C C'
  have ht0 : 0 ≤ P.d A B := Real.logb_nonneg one_lt_two (P.F_wire_ge_one A B one_le_two)
  obtain ⟨hd0l, hd0r⟩ := abs_le.mp hd0
  obtain ⟨hd1l, hd1r⟩ := abs_le.mp hd1
  have htL : 0 < P.d A B * Real.log q₁ := by linarith
  have hL : 0 < Real.log q₁ := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (not_lt.mp h) ht0
    linarith
  have hq : 1 < q₁ := by
    by_contra h
    have h1 : (q₁ : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp h
    have := Real.log_nonpos (Nat.cast_nonneg _) h1
    linarith
  set s := ((N₀₀ - N₁₀) + (N₀₁ - N₁₁)) / 2 / (P.d A B * Real.log q₁) with hs_def
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · rw [hs_def, le_div_iff₀ htL]; linarith
    · rw [hs_def, div_le_iff₀ htL]; linarith
  have hts : P.d A B * (Real.log q₁ * s) = ((N₀₀ - N₁₀) + (N₀₁ - N₁₁)) / 2 := by
    have htne : P.d A B ≠ 0 := by intro h; rw [h, zero_mul] at htL; exact lt_irrefl _ htL
    rw [← mul_assoc, hs_def]; field_simp
  obtain ⟨bf, hbev, hlimp, hlimm⟩ := exists_level s hs
  have hφ : Tendsto (fun p : ℕ => q₁ ^ p) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hev := hφ.eventually hbev
  have hlog1 : Tendsto (fun p : ℕ => (Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) + 1) : ℕ) : ℝ) -
      Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p) atTop
      (𝓝 (Real.log q₁ * s)) := by
    refine ((hlimp.comp hφ).const_mul (Real.log q₁)).congr' ?_
    filter_upwards [hev] with p hp
    have hR : (0 : ℝ) < (((q₁ ^ p).choose (bf (q₁ ^ p))) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hRp : (0 : ℝ) < (((q₁ ^ p).choose (bf (q₁ ^ p) + 1)) : ℕ) := by
      exact_mod_cast Nat.choose_pos hp.2
    simp only [Function.comp_apply, Real.logb, Nat.cast_pow, Real.log_pow]
    rw [Real.log_div hRp.ne' hR.ne', mul_comm (p : ℝ), ← mul_div_assoc,
      mul_div_mul_left _ _ hL.ne']
  have hlog2 : Tendsto (fun p : ℕ => (Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) - 1) : ℕ) : ℝ) -
      Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p) atTop
      (𝓝 (Real.log q₁ * -s)) := by
    refine ((hlimm.comp hφ).const_mul (Real.log q₁)).congr' ?_
    filter_upwards [hev] with p hp
    have hR : (0 : ℝ) < (((q₁ ^ p).choose (bf (q₁ ^ p))) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hRm : (0 : ℝ) < (((q₁ ^ p).choose (bf (q₁ ^ p) - 1)) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    simp only [Function.comp_apply, Real.logb, Nat.cast_pow, Real.log_pow]
    rw [Real.log_div hRm.ne' hR.ne', mul_comm (p : ℝ), ← mul_div_assoc,
      mul_div_mul_left _ _ hL.ne']
  have ha : Tendsto (fun p : ℕ => (N₁₀ - N₀₀) + P.d A B *
      ((Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) + 1) : ℕ) : ℝ) -
        Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p)) atTop
      (𝓝 ((N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2)) := by
    have := (tendsto_const_nhds (x := N₁₀ - N₀₀)).add (hlog1.const_mul (P.d A B))
    rwa [hts, show N₁₀ - N₀₀ + (N₀₀ - N₁₀ + (N₀₁ - N₁₁)) / 2 = (N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2 by
      ring] at this
  have hc : Tendsto (fun p : ℕ => (N₀₁ - N₁₁) + P.d A B *
      ((Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) - 1) : ℕ) : ℝ) -
        Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p)) atTop
      (𝓝 ((N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2)) := by
    have := (tendsto_const_nhds (x := N₀₁ - N₁₁)).add (hlog2.const_mul (P.d A B))
    have e : N₀₁ - N₁₁ + P.d A B * (Real.log q₁ * -s) = (N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2 := by
      rw [mul_neg, mul_neg, hts]; ring
    rwa [e] at this
  set w := u * (1 - u) with hw_def
  have hg := ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (Real.log 2)).add
    (tendsto_const_nhds (x := (1 - u) * N₀₀ + u * N₁₁))).add
    (((ha.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul (κ * w)).max
      ((hc.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul (κ * w)))
  have hbound : ∀ᶠ p : ℕ in atTop, Real.log (P.F (place (at2 V C') C)) ≤
      Real.log 2 / p + ((1 - u) * N₀₀ + u * N₁₁) +
        max (κ * w * max ((N₁₀ - N₀₀) + P.d A B *
            ((Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) + 1) : ℕ) : ℝ) -
              Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p)) 0)
          (κ * w * max ((N₀₁ - N₁₁) + P.d A B *
            ((Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) - 1) : ℕ) : ℝ) -
              Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p)) 0) := by
    filter_upwards [hev, eventually_ge_atTop 1] with p hp hp1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
    have h := P.jstep_level hAB hκ V hV h00 h01 h10 h11 hd0 hd1 (p := p) hp.1 hp.2
    have k : ∀ x y : ℝ, (p : ℝ) * x + P.d A B * y = p * (x + P.d A B * (y / p)) := by
      intro x y; field_simp
    have e1 : ∀ X : ℝ, κ * w * max (p * X) 0 = p * (κ * w * max X 0) := by
      intro X; rw [show (p : ℝ) * X = p * X + p * 0 - p * 0 by ring, mul_zero, sub_zero,
        add_zero]
      rw [show (0 : ℝ) = p * 0 by ring, ← mul_max_of_nonneg _ _ hp0.le]; ring
    rw [k, k, e1, e1, ← mul_max_of_nonneg _ _ hp0.le] at h
    refine le_of_mul_le_mul_left ?_ hp0
    have e2 : (p : ℝ) * (Real.log 2 / p) = Real.log 2 := by field_simp
    rw [mul_add, mul_add, e2]
    exact h
  have hlim := ge_of_tendsto hg hbound
  rw [max_self, max_eq_left (by linarith : (0 : ℝ) ≤ (N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2),
    zero_add] at hlim
  rw [← Real.log_le_iff_le_exp hF, max_eq_left hm.le]
  exact hlim.trans_eq (by ring)

/-- J4（反復）：`Claim((1/2)^k)`。 -/
theorem jclaim_pow {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') (k : ℕ) :
    JClaim K P A B C A' B' C' u ((1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact P.jclaim_one hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB'
  | succ k ih =>
    rw [show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 by ring]
    exact P.jclaim_half hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB' ih

/-- 印の移動の対数形：`|log F(M[A]) − log F(M[B])| ≤ d(A,B) log Q`。 -/
theorem abs_log_place_le {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q : ℕ} (hQ : 1 ≤ Q)
    (M : MTensor K n Q) (hA : 0 < P.F (place M A)) (hB : 0 < P.F (place M B)) :
    |Real.log (P.F (place M A)) - Real.log (P.F (place M B))| ≤ P.d A B * Real.log Q := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 := P.F_place_move hAB hQ M
  have h2 := P.F_place_move hAB.symm hQ M
  rw [P.d_comm B A] at h2
  have l1 := Real.log_le_log hA h1
  have l2 := Real.log_le_log hB h2
  rw [Real.log_mul (Real.rpow_pos_of_pos hQ0 _).ne' hB.ne', Real.log_rpow hQ0] at l1
  rw [Real.log_mul (Real.rpow_pos_of_pos hQ0 _).ne' hA.ne', Real.log_rpow hQ0] at l2
  rw [abs_le]; constructor <;> linarith

/-- J4（2 印の同時凸性、同じ比 `u`）：
`F(V[C,C']) ≤ F(V[A,A'])^(1−u) · F(V[B,B'])^u`。 -/
theorem jointConvex_two {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B')
    {n : J → ℕ} {q₁ q₂ : ℕ} (V : MTensor2 K n q₁ q₂) (hV : V ≠ 0) :
    P.F (place (at2 V C') C) ≤
      P.F (place (at2 V A') A) ^ (1 - u) * P.F (place (at2 V B') B) ^ u := by
  have hq1 : 1 ≤ q₁ := by
    rcases Nat.eq_zero_or_pos q₁ with h | h
    · exfalso; apply hV; subst h; funext o k; exact k.elim0
    · exact h
  have p00 := P.F_pos_place2 hV A A'
  have p01 := P.F_pos_place2 hV A B'
  have p10 := P.F_pos_place2 hV B A'
  have p11 := P.F_pos_place2 hV B B'
  have pC := P.F_pos_place2 hV C C'
  obtain ⟨N₀₀, e00⟩ : ∃ N, N = Real.log (P.F (place (at2 V A') A)) := ⟨_, rfl⟩
  obtain ⟨N₀₁, e01⟩ : ∃ N, N = Real.log (P.F (place (at2 V B') A)) := ⟨_, rfl⟩
  obtain ⟨N₁₀, e10⟩ : ∃ N, N = Real.log (P.F (place (at2 V A') B)) := ⟨_, rfl⟩
  obtain ⟨N₁₁, e11⟩ : ∃ N, N = Real.log (P.F (place (at2 V B') B)) := ⟨_, rfl⟩
  obtain ⟨cc, ecc⟩ : ∃ c : ℝ, c = u * (1 - u) * max (N₀₁ + N₁₀ - N₀₀ - N₁₁) 0 := ⟨_, rfl⟩
  have hk : ∀ k : ℕ, Real.log (P.F (place (at2 V C') C)) ≤
      (1 - u) * N₀₀ + u * N₁₁ + (1 / 2 : ℝ) ^ k * cc := by
    intro k
    have h := P.jclaim_pow hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB' k
      n q₁ q₂ V N₀₀ N₀₁ N₁₀ N₁₁
      (by rw [e00, Real.exp_log p00]) (by rw [e01, Real.exp_log p01])
      (by rw [e10, Real.exp_log p10]) (by rw [e11, Real.exp_log p11])
      (by rw [e00, e10]; exact P.abs_log_place_le hAB hq1 _ p00 p10)
      (by rw [e01, e11]; exact P.abs_log_place_le hAB hq1 _ p01 p11)
    rw [← Real.log_le_iff_le_exp pC] at h
    rw [ecc]; exact h.trans_eq (by ring)
  have hlim : Filter.Tendsto (fun k : ℕ => (1 - u) * N₀₀ + u * N₁₁ + (1 / 2 : ℝ) ^ k * cc)
      Filter.atTop (nhds ((1 - u) * N₀₀ + u * N₁₁ + 0 * cc)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).mul_const _)
  have hle := ge_of_tendsto' hlim hk
  rw [zero_mul, add_zero] at hle
  rw [Real.rpow_def_of_pos p00, Real.rpow_def_of_pos p11, ← Real.exp_add, ← e00, ← e11]
  calc _ = Real.exp (Real.log (P.F (place (at2 V C') C))) := (Real.exp_log pC).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end SpectralPoint

namespace OneIndex

theorem fpe_symm_snd_val {m q : ℕ} (x : Fin (m * q)) :
    ((finProdFinEquiv.symm x).2 : ℕ) = x % q := rfl

theorem fpe_symm_fst_val {m q : ℕ} (x : Fin (m * q)) :
    ((finProdFinEquiv.symm x).1 : ℕ) = x / q := rfl

theorem place_at2_wireV_restricts (X Y : J) :
    Restricts (place (at2 (wireV (K := K) (J := J)) Y) X) (place (wireM (K := K) Y 2) X) := by
  refine place_reindex _ _ (fun j x => Fin.cast (one_mul _) x) (fun o k => ?_) X
  have hlt : ((o Y : ℕ)) < diagShape ({Y} : Finset J) 2 Y := by
    have := (o Y).2; simp only [one_mul] at this; exact this
  have hm : ((o Y : ℕ)) % diagShape ({Y} : Finset J) 2 Y = o Y := Nat.mod_eq_of_lt hlt
  simp only [at2, wireV, wireM, Fin.ext_iff, Fin.val_cast, fpe_symm_snd_val, hm]
  by_cases h : (k : ℕ) = o Y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem place_wireM_at2_restricts (X Y : J) :
    Restricts (place (wireM (K := K) Y 2) X) (place (at2 (wireV (K := K) (J := J)) Y) X) := by
  refine place_reindex _ _ (fun j x => Fin.cast (one_mul _).symm x) (fun o k => ?_) X
  have hlt : ((o Y : ℕ)) < diagShape ({Y} : Finset J) 2 Y := (o Y).2
  have hm : ((o Y : ℕ)) % diagShape ({Y} : Finset J) 2 Y = o Y := Nat.mod_eq_of_lt hlt
  simp only [at2, wireV, wireM, Fin.ext_iff, Fin.val_cast, fpe_symm_snd_val, hm]
  by_cases h : (k : ℕ) = o Y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

end OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 1 つの当事者 `X` 以外の次元が 1 で、値 1 を取る添字があれば `F = 1`。 -/
theorem F_single {n : J → ℕ} (T : Tensor K n) (X : J) (hn : ∀ j, j ≠ X → n j = 1)
    (i₀ : ∀ j, Fin (n j)) (h1 : T i₀ = 1) : P.F T = 1 := by
  rw [← P.unit]
  apply le_antisymm
  · refine P.mono _ _ ⟨fun j x _ => if j = X then T (Function.update i₀ j x) else 1,
      fun i' => ?_⟩
    rw [Fintype.sum_unique, show unitT K default = (1 : K) from rfl, mul_one,
      Finset.prod_ite_eq' Finset.univ X, if_pos (Finset.mem_univ _)]
    · congr 1
      funext j
      by_cases hj : j = X
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        have := hn j hj
        exact Fin.ext (by have a := (i' j).2; have b := (i₀ j).2; omega)
  · exact P.mono _ _ (restricts_of_comp _ _ (fun j _ => i₀ j) (fun _ => h1.symm))

theorem d_self (X : J) : P.d X X = 0 := by
  have h : P.F (wire K X X 2) = 1 := by
    refine P.F_single _ X (fun j hj => by simp [diagShape, hj])
      (fun j => ⟨0, shape_pos one_le_two j⟩) ?_
    unfold wire diag; rw [if_pos]; intro _ _ _ _; rfl
  unfold d; rw [h, Real.logb_one]

theorem F_place_wireV_self (X : J) :
    P.F (place (at2 (wireV (K := K) (J := J)) X) X) = 1 := by
  refine P.F_single _ X (fun j hj => by simp [diagShape, hj])
    (fun j => ⟨0, Nat.mul_pos (Nat.mul_pos one_pos (shape_pos one_le_two j))
      (shape_pos one_le_two j)⟩) ?_
  simp [place, at2, wireV, Fin.ext_iff]

theorem F_place_wireV (X Y : J) :
    P.F (place (at2 (wireV (K := K) (J := J)) Y) X) = (2 : ℝ) ^ P.d X Y := by
  by_cases hXY : X = Y
  · subst hXY; rw [P.F_place_wireV_self, P.d_self, Real.rpow_zero]
  · have h := P.F_place_wireM (K := K) hXY (q := 2) one_le_two
    push_cast at h
    rw [← h]
    exact le_antisymm (P.mono _ _ (place_at2_wireV_restricts X Y))
      (P.mono _ _ (place_wireM_at2_restricts X Y))

/-- J5（Busemann 型の不等式、同じ比 `u`）：
`d(C,C') ≤ (1−u) d(A,A') + u d(B,B')`。 -/
theorem busemann_wire {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') :
    P.d C C' ≤ (1 - u) * P.d A A' + u * P.d B B' := by
  have h := P.jointConvex_two hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB'
    (wireV (K := K) (J := J)) wireV_ne_zero
  rw [P.F_place_wireV, P.F_place_wireV, P.F_place_wireV, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
    Real.rpow_le_rpow_left_iff one_lt_two] at h
  linarith

/-- J6（区間上の点の一意性）：`C, C'` がともに `A, B` を `u : 1−u` に分けるなら `d(C,C') = 0`。 -/
theorem interval_point_unique {A B C C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hAC' : A ≠ C') (hC'B : C' ≠ B) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A C' = u * P.d A B) (hdCB' : P.d C' B = (1 - u) * P.d A B) :
    P.d C C' = 0 := by
  have h := P.busemann_wire hAB hAC hCB hAB hAC' hC'B hu0 hu1 hdAC hdCB hdAC' hdCB'
  rw [P.d_self, P.d_self] at h
  have h0 : 0 ≤ P.d C C' := Real.logb_nonneg one_lt_two (P.F_wire_ge_one C C' one_le_two)
  linarith

end SpectralPoint

end JointMarks

end DIMENTION.TensorExtend
