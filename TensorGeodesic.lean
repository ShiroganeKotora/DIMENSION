import Mathlib

/-!
# 測地的な延長（TensorExtend.lean と TensorStrassen.lean の結合）

この検査環境ではファイル間の import ができないので、二つのファイルを 1 つに合わせた。

* 第 1 部：TensorExtend.lean（甲）を丸ごと（名前空間だけ `DIMENTION.TensorGeodesic` に変えた）。
  土台の定義（`Tensor`・`Restricts`・`tprod`・`dsum`・`diag`・`wire`・`SpectralPoint`・`d`・`δ`）、
  延長 `embed`・`Extends`、片端の凸性 `oneIndex_wire`、`busemann_wire`、`interval_point_unique`。
* 第 2 部：TensorStrassen.lean（乙）の `Duality`、`TensorSemiring`、`MergeExtend`、
  Strassen 前順序の補題、`ExactExtension`（`exact_extension` まで）。乙の土台の写し `Base` は捨て、
  甲の定義を使う。乙の `Base` にあって甲に無い補題だけを `section BaseExtra` に写した。
  乙の中の写し（元：TensorExtend.lean の `extShape`・`embed`・`Extends`・`tprod_eq_sum`〜`wire_join`・
  `optEquiv`〜`embed_wire_restricts`）は捨て、甲の本物を使う。
* 第 3 部（新規、`section Geodesic`）：`geodesic_extension`・`midpoint_extension`・
  `geodesic_extension_unique`・`geodesic_extension_busemann`・`exists_spectralPoint_half`。

原典にない限定（備考）：新しい者の型を `Option J`（新しい者は `none`）、2 回重ねた延長を
`Option (Option J)` に固定した。そのほかの限定は各定理の docstring と、甲・乙の各節の備考のとおり。
-/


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

namespace DIMENTION.TensorGeodesic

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
  simp only [DIMENTION.TensorGeodesic.tprod, hA, hB, Finset.sum_mul_sum, prodSplit_s,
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
    (h : Restricts T' T) (m : ℕ) : Restricts (DIMENTION.TensorGeodesic.tpow T' m)
      (DIMENTION.TensorGeodesic.tpow T m) := by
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
`DIMENTION.TensorGeodesic` に変えた。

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
  simp only [DIMENTION.TensorGeodesic.embed, Fintype.prod_option, one_mul]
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

end DIMENTION.TensorGeodesic

namespace DIMENTION.TensorGeodesic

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

end DIMENTION.TensorGeodesic

namespace DIMENTION.TensorGeodesic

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

end DIMENTION.TensorGeodesic

namespace DIMENTION.TensorGeodesic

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

end DIMENTION.TensorGeodesic

namespace DIMENTION.TensorGeodesic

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

end DIMENTION.TensorGeodesic


namespace DIMENTION.TensorGeodesic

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

end DIMENTION.TensorGeodesic

/-! # 第 2 部（元：TensorStrassen.lean）。乙の写し `Base` は捨て、上の甲の定義を使う。 -/

namespace DIMENTION.TensorGeodesic

/-! ## 写し（元：StrassenDuality.lean、25〜1057 行。定義・証明とも変更なし） -/

namespace Duality

open Finset

/-! ## 実数の補題 -/

/-- `0 ≤ u < s` なら `s^N ≤ C u^N` がすべての `N` で成り立つことはない。 -/
theorem not_pow_le_const_mul_pow {s u C : ℝ} (hu : 0 ≤ u) (hus : u < s)
    (h : ∀ N : ℕ, s ^ N ≤ C * u ^ N) : False := by
  rcases hu.lt_or_eq with hu0 | hu0
  · have h1 : 1 < s / u := (one_lt_div hu0).2 hus
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C h1
    rw [div_pow, lt_div_iff₀ (pow_pos hu0 N)] at hN
    linarith [h N]
  · subst hu0
    have := h 1
    simp at this
    linarith

/-- どの `ε > 0` にも `C` があって `s^N ≤ C (1+ε)^N t^N` なら `s ≤ t`。 -/
theorem le_of_pow_le_subexp {s t : ℝ} (ht : 0 ≤ t)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, s ^ N ≤ C * (1 + ε) ^ N * t ^ N) : s ≤ t := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc0, hc⟩ := exists_pos_mul_lt (sub_pos.2 hlt) t
  obtain ⟨C, hC⟩ := h c hc0
  refine not_pow_le_const_mul_pow (s := s) (u := (1 + c) * t) (C := C) (by positivity) (by nlinarith)
    (fun N => ?_)
  rw [mul_pow, ← mul_assoc]
  exact hC N

/-- `0 ≤ y, z` で、どの `δ > 0` でも `x ≤ (y+δ)(z+δ)` なら `x ≤ y z`。 -/
theorem le_mul_of_forall_add {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ (y + δ) * (z + δ)) : x ≤ y * z := by
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < x - y * z := by linarith
  have hpos : 0 < y + z + 2 := by linarith
  set δ := min 1 ((x - y * z) / (y + z + 2)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos he0 hpos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (y + z + 2) ≤ x - y * z := by
    calc δ * (y + z + 2) ≤ (x - y * z) / (y + z + 2) * (y + z + 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = x - y * z := div_mul_cancel₀ _ hpos.ne'
  have h1 := h δ hδ0
  have h2 : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0.le
  nlinarith

/-- `0 ≤ x, y, z` で、`0 ≤ t < y`, `0 ≤ t' < z` のどれでも `t t' ≤ x` なら `y z ≤ x`。 -/
theorem mul_le_of_forall_lt {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ t t' : ℝ, 0 ≤ t → t < y → 0 ≤ t' → t' < z → t * t' ≤ x) : y * z ≤ x := by
  by_contra hlt
  push_neg at hlt
  have hy0 : 0 < y := lt_of_le_of_ne hy (by rintro rfl; rw [zero_mul] at hlt; linarith)
  have hz0 : 0 < z := lt_of_le_of_ne hz (by rintro rfl; rw [mul_zero] at hlt; linarith)
  have h1 : x / z < y := by rw [div_lt_iff₀ hz0]; exact hlt
  obtain ⟨t, ht1, ht2⟩ := exists_between h1
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg hx hz) ht1
  have h2 : x / t < z := by
    rw [div_lt_iff₀ ht0]
    rw [div_lt_iff₀ hz0] at ht1
    linarith
  obtain ⟨t', ht3, ht4⟩ := exists_between h2
  have ht'0 : 0 ≤ t' := le_trans (div_nonneg hx ht0.le) ht3.le
  have h3 := h t t' ht0.le ht2 ht'0 ht4
  rw [div_lt_iff₀ ht0] at ht3
  linarith

/-- `0 ≤ x < y` なら、ある自然数 `r, s`（`0 < s`）で `x < r/s < y`。 -/
theorem exists_nat_div_btwn {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ r s : ℕ, 0 < s ∧ x < (r : ℝ) / s ∧ (r : ℝ) / s < y := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxy)
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hs] at hn
  refine ⟨⌊x * ((n : ℝ) + 1)⌋₊ + 1, n + 1, Nat.succ_pos n, ?_, ?_⟩
  · push_cast
    rw [lt_div_iff₀ hs]
    exact Nat.lt_floor_add_one _
  · push_cast
    rw [div_lt_iff₀ hs]
    have := Nat.floor_le (mul_nonneg hx hs.le)
    nlinarith

/-! ## 1. Strassen 前順序 -/

/-- Strassen 前順序：可換半環上の前順序で、
(i) `ℕ → R` が順序を保ち反映する、(ii) 和と積で単調、
(iii) `b ≠ 0` なら `a ≤ r·b` となる自然数 `r` がある。 -/
structure StrassenPreorder (R : Type*) [CommSemiring R] where
  /-- 順序関係 -/
  le : R → R → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  natCast_le_iff : ∀ m n : ℕ, le (m : R) (n : R) ↔ m ≤ n
  add_right : ∀ {a b : R} (c : R), le a b → le (a + c) (b + c)
  mul_right : ∀ {a b : R} (c : R), le a b → le (a * c) (b * c)
  archimedean : ∀ a b : R, b ≠ 0 → ∃ r : ℕ, le a ((r : R) * b)

namespace StrassenPreorder

variable {R : Type*} [CommSemiring R]

/-- 依頼の (iii) 型「`a ≠ 0` なら `1 ≤ a ≤ r`」から Strassen 前順序を作る。 -/
def ofUnitBounds (le : R → R → Prop) (le_refl : ∀ a, le a a)
    (le_trans : ∀ {a b c}, le a b → le b c → le a c)
    (natCast_le_iff : ∀ m n : ℕ, le (m : R) (n : R) ↔ m ≤ n)
    (add_right : ∀ {a b : R} (c : R), le a b → le (a + c) (b + c))
    (mul_right : ∀ {a b : R} (c : R), le a b → le (a * c) (b * c))
    (unit : ∀ a : R, a ≠ 0 → ∃ r : ℕ, le 1 a ∧ le a (r : R)) : StrassenPreorder R where
  le := le
  le_refl := le_refl
  le_trans := le_trans
  natCast_le_iff := natCast_le_iff
  add_right := add_right
  mul_right := mul_right
  archimedean := by
    intro a b hb
    by_cases ha : a = 0
    · exact ⟨0, by simpa [ha] using le_refl 0⟩
    · obtain ⟨r, -, hr⟩ := unit a ha
      obtain ⟨_, h1b, -⟩ := unit b hb
      refine ⟨r, le_trans hr ?_⟩
      have := mul_right (r : R) h1b
      simpa [mul_comm] using this

/-- 実体：`ℕ` の通常の順序（依頼の (iii) 型で作る）。 -/
def natPreorder : StrassenPreorder ℕ :=
  ofUnitBounds (· ≤ ·) _root_.le_refl (fun h1 h2 => _root_.le_trans h1 h2) (fun m n => by simp)
    (fun c h => Nat.add_le_add_right h c) (fun c h => Nat.mul_le_mul_right c h)
    (fun a ha => ⟨a, Nat.one_le_iff_ne_zero.2 ha, by simp⟩)

/-- 実体：`ℝ≥0` の通常の順序。 -/
def nnrealPreorder : StrassenPreorder NNReal where
  le := (· ≤ ·)
  le_refl := _root_.le_refl
  le_trans := fun h1 h2 => _root_.le_trans h1 h2
  natCast_le_iff := fun m n => Nat.cast_le
  add_right := fun c h => _root_.add_le_add h (_root_.le_refl c)
  mul_right := fun c h => mul_le_mul_of_nonneg_right h (by positivity)
  archimedean := by
    intro a b hb
    obtain ⟨r, hr⟩ := exists_nat_ge (a / b)
    refine ⟨r, ?_⟩
    calc a = a / b * b := (div_mul_cancel₀ a hb).symm
      _ ≤ r * b := mul_le_mul_of_nonneg_right hr (by positivity)

variable (P : StrassenPreorder R)

theorem add_left {a b : R} (c : R) (h : P.le a b) : P.le (c + a) (c + b) := by
  simpa [add_comm] using P.add_right c h

theorem mul_left {a b : R} (c : R) (h : P.le a b) : P.le (c * a) (c * b) := by
  simpa [mul_comm] using P.mul_right c h

theorem add_le_add {a b c d : R} (h1 : P.le a b) (h2 : P.le c d) : P.le (a + c) (b + d) :=
  P.le_trans (P.add_right c h1) (P.add_left b h2)

theorem mul_le_mul {a b c d : R} (h1 : P.le a b) (h2 : P.le c d) : P.le (a * c) (b * d) :=
  P.le_trans (P.mul_right c h1) (P.mul_left b h2)

theorem pow_le_pow {a b : R} (h : P.le a b) (n : ℕ) : P.le (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using P.le_refl 1
  | succ n ih => simpa [pow_succ] using P.mul_le_mul ih h

theorem natCast_mul_le {m n : ℕ} (h : m ≤ n) (c : R) : P.le ((m : R) * c) ((n : R) * c) :=
  P.mul_right c ((P.natCast_le_iff m n).2 h)

theorem le_of_eq {a b : R} (h : a = b) : P.le a b := h ▸ P.le_refl a

theorem sum_le_sum {ι : Type*} (s : Finset ι) {f g : ι → R}
    (h : ∀ i ∈ s, P.le (f i) (g i)) : P.le (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.le_refl 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact P.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem one_ne_zero' (P : StrassenPreorder R) : (1 : R) ≠ 0 := by
  intro h
  have h1 : P.le ((1 : ℕ) : R) ((0 : ℕ) : R) := by
    simp only [Nat.cast_one, Nat.cast_zero, h]
    exact P.le_refl 0
  have := (P.natCast_le_iff 1 0).1 h1
  omega

/-! ## 2. 漸近前順序 -/

/-- 準指数的な列：どの `ε > 0` にも `C` があって `x_N ≤ C (1+ε)^N`（`x_N = 2^{o(N)}` の言い換え）。 -/
def Subexp (x : ℕ → ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N, (x N : ℝ) ≤ C * (1 + ε) ^ N

theorem Subexp.const_nonneg {x : ℕ → ℕ} {ε C : ℝ} (h : ∀ N, (x N : ℝ) ≤ C * (1 + ε) ^ N) :
    0 ≤ C := by
  have := h 0
  simp only [pow_zero, mul_one] at this
  exact (Nat.cast_nonneg _).trans this

theorem subexp_one : Subexp (fun _ => 1) := fun ε hε =>
  ⟨1, fun N => by
    have : (1 : ℝ) ≤ (1 + ε) ^ N := one_le_pow₀ (by linarith)
    simpa using this⟩

theorem Subexp.mul {x y : ℕ → ℕ} (hx : Subexp x) (hy : Subexp y) :
    Subexp (fun N => x N * y N) := by
  intro ε hε
  have hη0 : 0 < min (ε / 3) 1 := lt_min (by linarith) one_pos
  have hη1 : min (ε / 3) 1 ≤ 1 := min_le_right _ _
  have hη3 : min (ε / 3) 1 ≤ ε / 3 := min_le_left _ _
  obtain ⟨C, hC⟩ := hx _ hη0
  obtain ⟨D, hD⟩ := hy _ hη0
  have hC0 := Subexp.const_nonneg hC
  have hD0 := Subexp.const_nonneg hD
  have hsq : (1 + min (ε / 3) 1) * (1 + min (ε / 3) 1) ≤ 1 + ε := by nlinarith
  refine ⟨C * D, fun N => ?_⟩
  push_cast
  calc (x N : ℝ) * y N ≤ (C * (1 + min (ε / 3) 1) ^ N) * (D * (1 + min (ε / 3) 1) ^ N) :=
        _root_.mul_le_mul (hC N) (hD N) (Nat.cast_nonneg _) (mul_nonneg hC0 (by positivity))
    _ = C * D * ((1 + min (ε / 3) 1) * (1 + min (ε / 3) 1)) ^ N := by rw [mul_pow]; ring
    _ ≤ C * D * (1 + ε) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq N) (mul_nonneg hC0 hD0)

/-- 畳み込み型の最大値 `max_{k ≤ N} x_k y_{N-k}` も準指数的。 -/
theorem Subexp.conv {x y : ℕ → ℕ} (hx : Subexp x) (hy : Subexp y) :
    Subexp (fun N => (Finset.range (N + 1)).sup (fun k => x k * y (N - k))) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hx ε hε
  obtain ⟨D, hD⟩ := hy ε hε
  have hC0 := Subexp.const_nonneg hC
  refine ⟨C * D, fun N => ?_⟩
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.range (N + 1)) ⟨0, by simp⟩
    (fun k => x k * y (N - k))
  have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  show (((Finset.range (N + 1)).sup (fun k => x k * y (N - k)) : ℕ) : ℝ) ≤ _
  rw [hkeq]
  push_cast
  calc (x k : ℝ) * y (N - k) ≤ (C * (1 + ε) ^ k) * (D * (1 + ε) ^ (N - k)) :=
        _root_.mul_le_mul (hC k) (hD (N - k)) (Nat.cast_nonneg _) (mul_nonneg hC0 (by positivity))
    _ = C * D * ((1 + ε) ^ k * (1 + ε) ^ (N - k)) := by ring
    _ = C * D * (1 + ε) ^ N := by rw [pow_mul_pow_sub _ hkN]

/-- 漸近前順序 `a ≲ b`：準指数的な `x` があって、すべての `N` で `a^N ≤ x_N · b^N`。 -/
def AsympLe (a b : R) : Prop := ∃ x : ℕ → ℕ, Subexp x ∧ ∀ N, P.le (a ^ N) ((x N : R) * b ^ N)

theorem asympLe_of_le {a b : R} (h : P.le a b) : P.AsympLe a b :=
  ⟨fun _ => 1, subexp_one, fun N => by simpa using P.pow_le_pow h N⟩

theorem asympLe_refl (a : R) : P.AsympLe a a := P.asympLe_of_le (P.le_refl a)

theorem asympLe_trans {a b c : R} (h1 : P.AsympLe a b) (h2 : P.AsympLe b c) :
    P.AsympLe a c := by
  obtain ⟨x, hx, h1⟩ := h1
  obtain ⟨y, hy, h2⟩ := h2
  refine ⟨fun N => x N * y N, hx.mul hy, fun N => ?_⟩
  refine P.le_trans (h1 N) (P.le_trans (P.mul_left (x N : R) (h2 N)) (P.le_of_eq ?_))
  push_cast
  ring

theorem asympLe_add {a b c d : R} (h1 : P.AsympLe a b) (h2 : P.AsympLe c d) :
    P.AsympLe (a + c) (b + d) := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hyc⟩ := h2
  refine ⟨fun N => (Finset.range (N + 1)).sup (fun k => x k * y (N - k)), hx.conv hy,
    fun N => ?_⟩
  show P.le _ (((Finset.range (N + 1)).sup (fun k => x k * y (N - k)) : ℕ) * _)
  rw [add_pow, add_pow, Finset.mul_sum]
  refine P.sum_le_sum _ (fun k hk => ?_)
  have hk' : x k * y (N - k) ≤ (Finset.range (N + 1)).sup (fun k => x k * y (N - k)) :=
    Finset.le_sup (f := fun k => x k * y (N - k)) hk
  have step1 : P.le (a ^ k * c ^ (N - k) * (N.choose k : R))
      (((x k * y (N - k) : ℕ) : R) * (b ^ k * d ^ (N - k) * (N.choose k : R))) := by
    refine P.le_trans (P.mul_right (N.choose k : R) (P.mul_le_mul (hxa k) (hyc (N - k))))
      (P.le_of_eq ?_)
    push_cast
    ring
  exact P.le_trans step1 (P.natCast_mul_le hk' _)

theorem asympLe_mul {a b c d : R} (h1 : P.AsympLe a b) (h2 : P.AsympLe c d) :
    P.AsympLe (a * c) (b * d) := by
  obtain ⟨x, hx, h1⟩ := h1
  obtain ⟨y, hy, h2⟩ := h2
  refine ⟨fun N => x N * y N, hx.mul hy, fun N => ?_⟩
  rw [mul_pow]
  refine P.le_trans (P.mul_le_mul (h1 N) (h2 N)) (P.le_of_eq ?_)
  push_cast
  ring

theorem asympLe_natCast {m n : ℕ} (h : P.AsympLe (m : R) (n : R)) : m ≤ n := by
  obtain ⟨x, hx, hle⟩ := h
  have key : ∀ N, (m : ℝ) ^ N ≤ x N * (n : ℝ) ^ N := by
    intro N
    have h1 := hle N
    have e1 : ((m : R)) ^ N = ((m ^ N : ℕ) : R) := (Nat.cast_pow m N).symm
    have e2 : ((x N : R)) * (n : R) ^ N = ((x N * n ^ N : ℕ) : R) := by push_cast; rfl
    rw [e1, e2, P.natCast_le_iff] at h1
    exact_mod_cast h1
  have : (m : ℝ) ≤ n := by
    refine le_of_pow_le_subexp (Nat.cast_nonneg _) (fun ε hε => ?_)
    obtain ⟨C, hC⟩ := hx ε hε
    exact ⟨C, fun N => (key N).trans (mul_le_mul_of_nonneg_right (hC N) (by positivity))⟩
  exact_mod_cast this

/-- 漸近前順序はそれ自身 Strassen 前順序である。 -/
def asymp : StrassenPreorder R where
  le := P.AsympLe
  le_refl := P.asympLe_refl
  le_trans := P.asympLe_trans
  natCast_le_iff := fun m n =>
    ⟨P.asympLe_natCast, fun h => P.asympLe_of_le ((P.natCast_le_iff m n).2 h)⟩
  add_right := fun c h => P.asympLe_add h (P.asympLe_refl c)
  mul_right := fun c h => P.asympLe_mul h (P.asympLe_refl c)
  archimedean := fun a b hb => by
    obtain ⟨r, hr⟩ := P.archimedean a b hb
    exact ⟨r, P.asympLe_of_le hr⟩

/-! ## 3. スペクトルと易しい向き -/

/-- 漸近スペクトル `X`：`P` に関して単調な半環準同型 `R →+* ℝ`。 -/
def spectralPoints : Set (R →+* ℝ) := {φ | ∀ a b, P.le a b → φ a ≤ φ b}

theorem spectralPoints_nonneg {φ : R →+* ℝ} (hφ : φ ∈ P.spectralPoints) (a : R) : 0 ≤ φ a := by
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨r, hr⟩ := P.archimedean 1 a ha
    have h1 := hφ _ _ hr
    rw [map_one, map_mul, map_natCast] at h1
    by_contra hneg
    push_neg at hneg
    have : (r : ℝ) * φ a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hneg.le
    linarith

/-- 易しい向き：`a ≲ b` ならすべての `φ ∈ X` で `φ a ≤ φ b`。 -/
theorem le_of_asympLe {a b : R} (h : P.AsympLe a b) {φ : R →+* ℝ}
    (hφ : φ ∈ P.spectralPoints) : φ a ≤ φ b := by
  obtain ⟨x, hx, hle⟩ := h
  refine le_of_pow_le_subexp (P.spectralPoints_nonneg hφ b) (fun ε hε => ?_)
  obtain ⟨C, hC⟩ := hx ε hε
  refine ⟨C, fun N => ?_⟩
  have h1 := hφ _ _ (hle N)
  rw [map_pow, map_mul, map_pow, map_natCast] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (hC N)
    (pow_nonneg (P.spectralPoints_nonneg hφ b) N))

/-- 延長すると点の集合は小さくなる。 -/
theorem spectralPoints_anti {Q : StrassenPreorder R} (hQ : ∀ a b, P.le a b → Q.le a b) :
    Q.spectralPoints ⊆ P.spectralPoints :=
  fun _ hφ a b h => hφ a b (hQ a b h)

/-! ## 4(b)(c). 全順序の Strassen 前順序から準同型を作る -/

/-- 上からの近似 `{r/s : s·a ≤ r}`。 -/
def upper (a : R) : Set ℝ := {q | ∃ r s : ℕ, 0 < s ∧ P.le ((s : R) * a) (r : R) ∧ q = (r : ℝ) / s}

/-- 下からの近似 `{r/s : r ≤ s·a}`。 -/
def lower (a : R) : Set ℝ := {q | ∃ r s : ℕ, 0 < s ∧ P.le (r : R) ((s : R) * a) ∧ q = (r : ℝ) / s}

/-- `φ(a) = inf {r/s : s·a ≤ r}`。 -/
noncomputable def rate (a : R) : ℝ := sInf (P.upper a)

theorem upper_nonempty (a : R) : (P.upper a).Nonempty := by
  obtain ⟨r, hr⟩ := P.archimedean a 1 P.one_ne_zero'
  exact ⟨(r : ℝ) / ((1 : ℕ) : ℝ), r, 1, one_pos, by simpa using hr, rfl⟩

theorem upper_nonneg {a : R} {q : ℝ} (hq : q ∈ P.upper a) : 0 ≤ q := by
  obtain ⟨r, s, -, -, rfl⟩ := hq
  positivity

theorem bddBelow_upper (a : R) : BddBelow (P.upper a) := ⟨0, fun _ hq => P.upper_nonneg hq⟩

theorem rate_le {a : R} {q : ℝ} (hq : q ∈ P.upper a) : P.rate a ≤ q :=
  csInf_le (P.bddBelow_upper a) hq

theorem rate_nonneg (a : R) : 0 ≤ P.rate a :=
  le_csInf (P.upper_nonempty a) fun _ hq => P.upper_nonneg hq

theorem lower_le_upper {a : R} {l u : ℝ} (hl : l ∈ P.lower a) (hu : u ∈ P.upper a) : l ≤ u := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hl
  obtain ⟨r', s', hs', h2, rfl⟩ := hu
  have h3 : P.le ((s' * r : ℕ) : R) ((s * r' : ℕ) : R) := by
    have e : (s' : R) * ((s : R) * a) = (s : R) * ((s' : R) * a) := by ring
    have := P.le_trans (P.mul_left (s' : R) h1) (e ▸ P.mul_left (s : R) h2)
    push_cast
    exact this
  rw [P.natCast_le_iff] at h3
  have h4 : ((s' * r : ℕ) : ℝ) ≤ ((s * r' : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at h4
  rw [div_le_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast hs')]
  calc (r : ℝ) * s' = s' * r := by ring
    _ ≤ s * r' := h4
    _ = r' * s := by ring

theorem le_rate {a : R} {l : ℝ} (hl : l ∈ P.lower a) : l ≤ P.rate a :=
  le_csInf (P.upper_nonempty a) fun _ hu => P.lower_le_upper hl hu

theorem upper_add {a b : R} {u u' : ℝ} (hu : u ∈ P.upper a) (hu' : u' ∈ P.upper b) :
    u + u' ∈ P.upper (a + b) := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hu
  obtain ⟨r', s', hs', h2, rfl⟩ := hu'
  refine ⟨s' * r + s * r', s * s', Nat.mul_pos hs hs', ?_, ?_⟩
  · refine P.le_trans (P.le_of_eq ?_)
      (P.le_trans (P.add_le_add (P.mul_left (s' : R) h1) (P.mul_left (s : R) h2)) (P.le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  · have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < s' := by exact_mod_cast hs'
    push_cast
    field_simp

theorem lower_add {a b : R} {l l' : ℝ} (hl : l ∈ P.lower a) (hl' : l' ∈ P.lower b) :
    l + l' ∈ P.lower (a + b) := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hl
  obtain ⟨r', s', hs', h2, rfl⟩ := hl'
  refine ⟨s' * r + s * r', s * s', Nat.mul_pos hs hs', ?_, ?_⟩
  · refine P.le_trans (P.le_of_eq ?_)
      (P.le_trans (P.add_le_add (P.mul_left (s' : R) h1) (P.mul_left (s : R) h2)) (P.le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  · have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < s' := by exact_mod_cast hs'
    push_cast
    field_simp

theorem upper_mul {a b : R} {u u' : ℝ} (hu : u ∈ P.upper a) (hu' : u' ∈ P.upper b) :
    u * u' ∈ P.upper (a * b) := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hu
  obtain ⟨r', s', hs', h2, rfl⟩ := hu'
  refine ⟨r * r', s * s', Nat.mul_pos hs hs', ?_, ?_⟩
  · refine P.le_trans (P.le_of_eq ?_) (P.le_trans (P.mul_le_mul h1 h2) (P.le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  · push_cast
    rw [div_mul_div_comm]

theorem lower_mul {a b : R} {l l' : ℝ} (hl : l ∈ P.lower a) (hl' : l' ∈ P.lower b) :
    l * l' ∈ P.lower (a * b) := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hl
  obtain ⟨r', s', hs', h2, rfl⟩ := hl'
  refine ⟨r * r', s * s', Nat.mul_pos hs hs', ?_, ?_⟩
  · refine P.le_trans (P.le_of_eq ?_) (P.le_trans (P.mul_le_mul h1 h2) (P.le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  · push_cast
    rw [div_mul_div_comm]

theorem lower_nonneg {a : R} {q : ℝ} (hq : q ∈ P.lower a) : 0 ≤ q := by
  obtain ⟨r, s, -, -, rfl⟩ := hq
  positivity

theorem rate_zero : P.rate 0 = 0 := by
  refine le_antisymm (P.rate_le ⟨0, 1, one_pos, ?_, by simp⟩) (P.rate_nonneg 0)
  simpa using P.le_refl 0

theorem rate_one : P.rate 1 = 1 := by
  have hu : (1 : ℝ) ∈ P.upper 1 := ⟨1, 1, one_pos, by simpa using P.le_refl 1, by simp⟩
  have hl : (1 : ℝ) ∈ P.lower 1 := ⟨1, 1, one_pos, by simpa using P.le_refl 1, by simp⟩
  exact le_antisymm (P.rate_le hu) (P.le_rate hl)

theorem rate_mono {a b : R} (h : P.le a b) : P.rate a ≤ P.rate b := by
  refine csInf_le_csInf (P.bddBelow_upper a) (P.upper_nonempty b) ?_
  rintro q ⟨r, s, hs, h1, rfl⟩
  exact ⟨r, s, hs, P.le_trans (P.mul_left (s : R) h) h1, rfl⟩

theorem exists_upper_lt (a : R) {δ : ℝ} (hδ : 0 < δ) : ∃ u ∈ P.upper a, u < P.rate a + δ :=
  exists_lt_of_csInf_lt (P.upper_nonempty a) (lt_add_of_pos_right _ hδ)

theorem rate_add_le (a b : R) : P.rate (a + b) ≤ P.rate a + P.rate b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨u, hu, hu1⟩ := P.exists_upper_lt a (half_pos hε)
  obtain ⟨u', hu', hu'1⟩ := P.exists_upper_lt b (half_pos hε)
  have := P.rate_le (P.upper_add hu hu')
  linarith

theorem rate_mul_le (a b : R) : P.rate (a * b) ≤ P.rate a * P.rate b := by
  refine le_mul_of_forall_add (P.rate_nonneg a) (P.rate_nonneg b) fun δ hδ => ?_
  obtain ⟨u, hu, hu1⟩ := P.exists_upper_lt a hδ
  obtain ⟨u', hu', hu'1⟩ := P.exists_upper_lt b hδ
  calc P.rate (a * b) ≤ u * u' := P.rate_le (P.upper_mul hu hu')
    _ ≤ (P.rate a + δ) * (P.rate b + δ) :=
        _root_.mul_le_mul hu1.le hu'1.le (P.upper_nonneg hu') (by linarith [P.rate_nonneg a])

section Total

variable (htot : ∀ a b : R, P.le a b ∨ P.le b a)
include htot

theorem zero_le_of_total (a : R) : P.le 0 a := by
  by_cases ha : a = 0
  · rw [ha]; exact P.le_refl 0
  · rcases htot 0 a with h | h
    · exact h
    · exfalso
      obtain ⟨r, hr⟩ := P.archimedean 1 a ha
      have h1 : P.le ((1 : ℕ) : R) ((0 : ℕ) : R) := by
        have := P.le_trans hr (P.mul_left (r : R) h)
        simpa using this
      have := (P.natCast_le_iff 1 0).1 h1
      omega

theorem zero_mem_lower (a : R) : (0 : ℝ) ∈ P.lower a :=
  ⟨0, 1, one_pos, by simpa using P.zero_le_of_total htot a, by simp⟩

theorem mem_lower_of_lt {a : R} {r s : ℕ} (hs : 0 < s) (h : (r : ℝ) / s < P.rate a) :
    (r : ℝ) / s ∈ P.lower a := by
  rcases htot ((s : R) * a) (r : R) with h1 | h1
  · exact absurd (P.rate_le ⟨r, s, hs, h1, rfl⟩) (not_le.2 h)
  · exact ⟨r, s, hs, h1, rfl⟩

theorem exists_lower_gt (a : R) {t : ℝ} (ht : 0 ≤ t) (htr : t < P.rate a) :
    ∃ l ∈ P.lower a, t < l := by
  obtain ⟨r, s, hs, h1, h2⟩ := exists_nat_div_btwn ht htr
  exact ⟨_, P.mem_lower_of_lt htot hs h2, h1⟩

theorem exists_lower_gt_sub (a : R) {δ : ℝ} (hδ : 0 < δ) : ∃ l ∈ P.lower a, P.rate a - δ < l := by
  by_cases h : P.rate a - δ < 0
  · exact ⟨0, P.zero_mem_lower htot a, h⟩
  · exact P.exists_lower_gt htot a (not_lt.1 h) (by linarith)

theorem le_rate_add (a b : R) : P.rate a + P.rate b ≤ P.rate (a + b) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨l, hl, hl1⟩ := P.exists_lower_gt_sub htot a (half_pos hε)
  obtain ⟨l', hl', hl'1⟩ := P.exists_lower_gt_sub htot b (half_pos hε)
  have := P.le_rate (P.lower_add hl hl')
  linarith

theorem le_rate_mul (a b : R) : P.rate a * P.rate b ≤ P.rate (a * b) := by
  refine mul_le_of_forall_lt (P.rate_nonneg _) (P.rate_nonneg a) (P.rate_nonneg b)
    fun t t' ht htr ht' ht'r => ?_
  obtain ⟨l, hl, hl1⟩ := P.exists_lower_gt htot a ht htr
  obtain ⟨l', hl', hl'1⟩ := P.exists_lower_gt htot b ht' ht'r
  calc t * t' ≤ l * l' := _root_.mul_le_mul hl1.le hl'1.le ht' (P.lower_nonneg hl)
    _ ≤ P.rate (a * b) := P.le_rate (P.lower_mul hl hl')

/-- 全順序の Strassen 前順序 `P` から作る半環準同型 `φ(a) = inf {r/s : s·a ≤ r}`。 -/
noncomputable def rateHom : R →+* ℝ where
  toFun := P.rate
  map_one' := P.rate_one
  map_mul' a b := le_antisymm (P.rate_mul_le a b) (P.le_rate_mul htot a b)
  map_zero' := P.rate_zero
  map_add' a b := le_antisymm (P.rate_add_le a b) (P.le_rate_add htot a b)

theorem rateHom_apply (a : R) : P.rateHom htot a = P.rate a := rfl

/-- `rateHom` は `P` に関して単調、すなわちスペクトルの点。 -/
theorem rateHom_mem : P.rateHom htot ∈ P.spectralPoints :=
  fun _ _ h => P.rate_mono h

end Total

/-! ## 4(a). Zorn の補題：極大な延長の存在 -/

/-- `Q` は `P` の延長（`P` で成り立つ不等式は `Q` でも成り立つ）。 -/
def Extends (Q : StrassenPreorder R) : Prop := ∀ a b, P.le a b → Q.le a b

/-- 延長全体の関係の集合（Zorn の補題用）。 -/
def extSets : Set (Set (R × R)) :=
  {T | ∃ Q : StrassenPreorder R, P.Extends Q ∧ T = {p | Q.le p.1 p.2}}

theorem exists_maximal_extension :
    ∃ M : StrassenPreorder R, P.Extends M ∧
      ∀ Q : StrassenPreorder R, M.Extends Q → Q.Extends M := by
  classical
  have H : ∀ c ⊆ P.extSets, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P.extSets, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain hne
    obtain ⟨T0, hT0⟩ := hne
    obtain ⟨Q0, hQ0, rfl⟩ := hc hT0
    -- 和集合で関係を作る
    let U : StrassenPreorder R :=
      { le := fun a b => ∃ T ∈ c, (a, b) ∈ T
        le_refl := fun a => ⟨_, hT0, Q0.le_refl a⟩
        le_trans := by
          rintro a b d ⟨T1, hT1, h1⟩ ⟨T2, hT2, h2⟩
          rcases hchain.total hT1 hT2 with h12 | h21
          · obtain ⟨Q2, -, rfl⟩ := hc hT2
            exact ⟨_, hT2, show Q2.le a d from Q2.le_trans (show Q2.le a b from h12 h1) h2⟩
          · obtain ⟨Q1, -, rfl⟩ := hc hT1
            exact ⟨_, hT1, show Q1.le a d from Q1.le_trans h1 (show Q1.le b d from h21 h2)⟩
        natCast_le_iff := by
          intro m n
          constructor
          · rintro ⟨T, hT, h⟩
            obtain ⟨Q, -, rfl⟩ := hc hT
            exact (Q.natCast_le_iff m n).1 h
          · intro h
            exact ⟨_, hT0, (Q0.natCast_le_iff m n).2 h⟩
        add_right := by
          rintro a b d ⟨T, hT, h⟩
          obtain ⟨Q, -, rfl⟩ := hc hT
          exact ⟨_, hT, show Q.le (a + d) (b + d) from Q.add_right d h⟩
        mul_right := by
          rintro a b d ⟨T, hT, h⟩
          obtain ⟨Q, -, rfl⟩ := hc hT
          exact ⟨_, hT, show Q.le (a * d) (b * d) from Q.mul_right d h⟩
        archimedean := by
          intro a b hb
          obtain ⟨r, hr⟩ := Q0.archimedean a b hb
          exact ⟨r, _, hT0, hr⟩ }
    refine ⟨{p | U.le p.1 p.2}, ⟨U, fun a b h => ⟨_, hT0, hQ0 a b h⟩, rfl⟩, ?_⟩
    intro s hs p hp
    exact ⟨s, hs, hp⟩
  obtain ⟨m, hPm, hmax⟩ := zorn_subset_nonempty P.extSets H {p | P.le p.1 p.2}
    ⟨P, fun _ _ h => h, rfl⟩
  obtain ⟨M, hM, rfl⟩ := hmax.prop
  refine ⟨M, hM, fun Q hQ a b hab => ?_⟩
  have hQS : {p : R × R | Q.le p.1 p.2} ∈ P.extSets := ⟨Q, fun a b h => hQ a b (hM a b h), rfl⟩
  have := hmax.eq_of_subset hQS (fun p hp => hQ p.1 p.2 hp)
  have hmem : (a, b) ∈ {p : R × R | Q.le p.1 p.2} := hab
  rw [← this] at hmem
  exact hmem

/-! ## 5. コンパクト性 -/

/-- `X` を関数 `R → ℝ` の集合として見たもの。 -/
def specSet : Set (R → ℝ) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ a b, f (a + b) = f a + f b) ∧ (∀ a b, f (a * b) = f a * f b) ∧
    ∀ a b, P.le a b → f a ≤ f b}

theorem mem_specSet_iff (f : R → ℝ) : f ∈ P.specSet ↔ ∃ φ ∈ P.spectralPoints, ⇑φ = f := by
  constructor
  · rintro ⟨h0, h1, hadd, hmul, hmono⟩
    exact ⟨{ toFun := f, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd },
      hmono, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨map_zero φ, map_one φ, map_add φ, map_mul φ, hφ⟩

theorem isClosed_specSet : IsClosed P.specSet := by
  have e : P.specSet = {f : R → ℝ | f 0 = 0} ∩ {f | f 1 = 1} ∩
      (⋂ a, ⋂ b, {f | f (a + b) = f a + f b}) ∩ (⋂ a, ⋂ b, {f | f (a * b) = f a * f b}) ∩
      (⋂ a, ⋂ b, ⋂ (_ : P.le a b), {f | f a ≤ f b}) := by
    ext f
    simp only [specSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [e]
  refine ((((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).add (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) (continuous_apply b)

/-- `X` は各点収束の位相でコンパクト。 -/
theorem isCompact_specSet : IsCompact P.specSet := by
  classical
  let B : R → ℝ := fun a => ((Classical.choose (P.archimedean a 1 P.one_ne_zero') : ℕ) : ℝ)
  have hK : IsCompact (Set.pi Set.univ fun a => Set.Icc (0 : ℝ) (B a)) :=
    isCompact_univ_pi fun a => isCompact_Icc
  refine hK.of_isClosed_subset P.isClosed_specSet ?_
  intro f hf a _
  obtain ⟨φ, hφ, rfl⟩ := (P.mem_specSet_iff f).1 hf
  refine ⟨P.spectralPoints_nonneg hφ a, ?_⟩
  have h := hφ _ _ (Classical.choose_spec (P.archimedean a 1 P.one_ne_zero'))
  rw [map_mul, map_one, mul_one, map_natCast] at h
  exact h


/-! ## 6. 双対定理の難しい向き

組み立て（Strassen 1988、Zuiddam 第 2 章の再構成）：
* `cancelClosure`：正の Strassen 前順序の「`t x + c ≤ t y + c`（`t ≠ 0`）」による閉包。
  極大な前順序はこれで閉じているので、加法と（零でない元による）乗法で打ち消せる。
* `extBy`：打ち消しの条件のもとで `B ≤ A` を付け足した延長 `u ≤' v :⇔ ∃ t, u + tA ≤ v + tB`。
* `total_of_maximal`：正で極大な Strassen 前順序は全順序。
* 漸近前順序の側：`asympLe_zero_left`（正）、`asympLe_of_pow_asympLe`（`x^N ≲ K y^N` なら `x ≲ y`）、
  `asympLe_cancel_mul`（`t x ≲ t y`, `t ≠ 0` なら `x ≲ y`）、`asymp_slack`（`k + d + tA ≲ k + tB`,
  `d ≥ 1` なら `A ≲ B`）。
* `asympLe_of_forall_spectral`：`a ≲ b` でなければ、ある `N` で `a^N ≲ 2 b^N` でなく、
  `2 b^N ≤ a^N` を足した延長の極大全順序から `rateHom` で `φ a > φ b` の点を作る。
-/

/-- 定数列は準指数的。 -/
theorem subexp_const (c : ℕ) : Subexp (fun _ => c) := fun ε hε =>
  ⟨c, fun N => le_mul_of_one_le_right (Nat.cast_nonneg c) (one_le_pow₀ (by linarith))⟩

/-- 零因子はない。 -/
theorem mul_ne_zero_of (P : StrassenPreorder R) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hxy
  obtain ⟨r, hr⟩ := P.archimedean 1 x hx
  obtain ⟨s, hs⟩ := P.archimedean 1 y hy
  have h1 : P.le ((1 : ℕ) : R) ((0 : ℕ) : R) := by
    refine P.le_trans (P.le_of_eq (by simp)) (P.le_trans (P.mul_le_mul hr hs) (P.le_of_eq ?_))
    calc (r : R) * x * ((s : R) * y) = (r : R) * s * (x * y) := by ring
      _ = ((0 : ℕ) : R) := by rw [hxy]; simp
  exact absurd ((P.natCast_le_iff 1 0).1 h1) (by norm_num)

theorem natCast_ne_zero_of (P : StrassenPreorder R) {d : ℕ} (hd : 0 < d) : (d : R) ≠ 0 := by
  intro h
  have h1 : P.le ((d : ℕ) : R) ((0 : ℕ) : R) := by rw [h, Nat.cast_zero]; exact P.le_refl 0
  have := (P.natCast_le_iff d 0).1 h1
  omega

/-- 正の Strassen 前順序では `u ≠ 0` なら `u + c ≤ c` にならない。 -/
theorem no_slack (hpos : ∀ x, P.le 0 x) {u c : R} (hu : u ≠ 0) (h : P.le (u + c) c) : False := by
  have hj : ∀ j : ℕ, P.le ((j : R) * u + c) c := by
    intro j
    induction j with
    | zero => exact P.le_of_eq (by simp)
    | succ j ih =>
      exact P.le_trans (P.le_of_eq (by push_cast; ring)) (P.le_trans (P.add_left u ih) h)
  obtain ⟨R0, hR⟩ := P.archimedean c 1 P.one_ne_zero'
  obtain ⟨r, hr⟩ := P.archimedean 1 u hu
  have h1 : P.le ((r * R0 + 1 : ℕ) : R) ((r * R0 : ℕ) : R) := by
    refine P.le_trans (P.le_of_eq (mul_one _).symm) (P.le_trans (P.mul_left _ hr) ?_)
    refine P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.mul_left (r : R) (P.add_left (((r * R0 + 1 : ℕ) : R) * u) (hpos c))) ?_)
    refine P.le_trans (P.mul_left (r : R) (hj (r * R0 + 1))) ?_
    exact P.le_trans (P.mul_left (r : R) hR) (P.le_of_eq (by push_cast; ring))
  exact absurd ((P.natCast_le_iff _ _).1 h1) (Nat.not_succ_le_self _)

/-- 打ち消しの閉包 `x ≤' y :⇔ ∃ t ≠ 0, ∃ c, t x + c ≤ t y + c`（`P` が正のとき Strassen 前順序）。 -/
def cancelClosure (hpos : ∀ x, P.le 0 x) : StrassenPreorder R where
  le x y := ∃ t : R, t ≠ 0 ∧ ∃ c : R, P.le (t * x + c) (t * y + c)
  le_refl x := ⟨1, P.one_ne_zero', 0, P.le_refl _⟩
  le_trans := by
    rintro x y z ⟨s, hs, c, h1⟩ ⟨t, ht, d, h2⟩
    refine ⟨t * s, P.mul_ne_zero_of ht hs, c * t + d * s, ?_⟩
    have h1' := P.add_right (d * s) (P.mul_right t h1)
    have h2' := P.add_right (c * t) (P.mul_right s h2)
    refine P.le_trans (P.le_of_eq ?_) (P.le_trans h1' (P.le_trans (P.le_of_eq ?_)
      (P.le_trans h2' (P.le_of_eq ?_))))
    · ring
    · ring
    · ring
  natCast_le_iff m n := by
    constructor
    · rintro ⟨t, ht, c, h⟩
      by_contra hmn
      push_neg at hmn
      obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
      exact P.no_slack hpos (u := t * d) (c := t * n + c)
        (P.mul_ne_zero_of ht (P.natCast_ne_zero_of (by omega)))
        (P.le_trans (P.le_of_eq (by push_cast; ring)) h)
    · intro h
      exact ⟨1, P.one_ne_zero', 0, by simpa using (P.natCast_le_iff m n).2 h⟩
  add_right := by
    rintro x y e ⟨t, ht, c, h⟩
    exact ⟨t, ht, c, P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.add_right (t * e) h) (P.le_of_eq (by ring)))⟩
  mul_right := by
    rintro x y e ⟨t, ht, c, h⟩
    exact ⟨t, ht, c * e, P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.mul_right e h) (P.le_of_eq (by ring)))⟩
  archimedean x y hy := by
    obtain ⟨r, hr⟩ := P.archimedean x y hy
    exact ⟨r, 1, P.one_ne_zero', 0, by simpa using hr⟩

/-- 正で極大な Strassen 前順序は打ち消しで閉じている。 -/
theorem le_of_maximal (hpos : ∀ x, P.le 0 x)
    (hmax : ∀ Q : StrassenPreorder R, P.Extends Q → Q.Extends P) {x y t c : R} (ht : t ≠ 0)
    (h : P.le (t * x + c) (t * y + c)) : P.le x y :=
  hmax (P.cancelClosure hpos) (fun a b hab => ⟨1, P.one_ne_zero', 0, by simpa using hab⟩) x y
    ⟨t, ht, c, h⟩

/-- `B ≤ A` を付け足した延長 `u ≤' v :⇔ ∃ t, u + t A ≤ v + t B`。
条件 `hH` は自然数の順序を反映させるためのもの。 -/
def extBy (A B : R)
    (hH : ∀ (t : R) (k d : ℕ), 0 < d → P.le ((k : R) + d + t * A) ((k : R) + t * B) → False) :
    StrassenPreorder R where
  le u v := ∃ t : R, P.le (u + t * A) (v + t * B)
  le_refl u := ⟨0, P.le_of_eq (by ring)⟩
  le_trans := by
    rintro u v w ⟨s, h1⟩ ⟨t, h2⟩
    exact ⟨s + t, P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.add_right (t * A) h1)
      (P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.add_right (s * B) h2)
        (P.le_of_eq (by ring)))))⟩
  natCast_le_iff m n := by
    constructor
    · rintro ⟨t, h⟩
      by_contra hmn
      push_neg at hmn
      obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
      exact hH t n d (by omega) (P.le_trans (P.le_of_eq (by push_cast; ring)) h)
    · intro h
      exact ⟨0, by simpa using (P.natCast_le_iff m n).2 h⟩
  add_right := by
    rintro u v c ⟨t, h⟩
    exact ⟨t, P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.add_right c h) (P.le_of_eq (by ring)))⟩
  mul_right := by
    rintro u v c ⟨t, h⟩
    exact ⟨t * c, P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.mul_right c h) (P.le_of_eq (by ring)))⟩
  archimedean u v hv := by
    obtain ⟨r, hr⟩ := P.archimedean u v hv
    exact ⟨r, 0, by simpa using hr⟩

theorem extends_extBy (A B : R)
    (hH : ∀ (t : R) (k d : ℕ), 0 < d → P.le ((k : R) + d + t * A) ((k : R) + t * B) → False) :
    P.Extends (P.extBy A B hH) := fun u v h => ⟨0, by simpa using h⟩

theorem extBy_le (A B : R)
    (hH : ∀ (t : R) (k d : ℕ), 0 < d → P.le ((k : R) + d + t * A) ((k : R) + t * B) → False) :
    (P.extBy A B hH).le B A := ⟨1, P.le_of_eq (by ring)⟩

/-- 正で極大な Strassen 前順序は全順序。 -/
theorem total_of_maximal (hpos : ∀ x, P.le 0 x)
    (hmax : ∀ Q : StrassenPreorder R, P.Extends Q → Q.Extends P) (a b : R) :
    P.le a b ∨ P.le b a := by
  by_cases hab : P.le a b
  · exact Or.inl hab
  · right
    have hH : ∀ (t : R) (k d : ℕ), 0 < d →
        P.le ((k : R) + d + t * a) ((k : R) + t * b) → False := by
      intro t k d hd h
      have h' : P.le ((d : R) + (t * a + k)) (t * b + k) :=
        P.le_trans (P.le_of_eq (by ring)) (P.le_trans h (P.le_of_eq (by ring)))
      have h'' : P.le (t * a + k) (t * b + k) :=
        P.le_trans (P.le_trans (P.le_of_eq (by ring)) (P.add_right (t * a + k) (hpos (d : R)))) h'
      by_cases ht : t = 0
      · subst ht
        exact P.no_slack hpos (u := (d : R)) (c := (k : R)) (P.natCast_ne_zero_of hd)
          (P.le_trans (P.le_of_eq (by ring)) (P.le_trans h' (P.le_of_eq (by ring))))
      · exact hab (P.le_of_maximal hpos hmax ht h'')
    exact hmax (P.extBy a b hH) (P.extends_extBy a b hH) b a (P.extBy_le a b hH)

/-- 漸近前順序は正：`0 ≲ x`。 -/
theorem asympLe_zero_left (x : R) : P.AsympLe 0 x := by
  by_cases hx : x = 0
  · rw [hx]; exact P.asympLe_refl 0
  obtain ⟨r, hr⟩ := P.archimedean 1 x hx
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      rw [h0] at hr
      have h1 : P.le ((1 : ℕ) : R) ((0 : ℕ) : R) := by simpa using hr
      exact absurd ((P.natCast_le_iff 1 0).1 h1) (by norm_num)
    · exact h0
  have h0 : P.le 0 ((r : R) * x) :=
    P.le_trans (by simpa using (P.natCast_le_iff 0 1).2 (by norm_num)) hr
  refine ⟨fun _ => r, subexp_const r, fun N => ?_⟩
  cases N with
  | zero => simpa using (P.natCast_le_iff 1 r).2 hr1
  | succ N =>
    exact P.le_trans (P.le_of_eq (by simp))
      (P.le_trans (P.mul_right (x ^ N) h0) (P.le_of_eq (by ring)))

/-- 漸近前順序の判定：どの `ε > 0` にも `C` があって、各 `M` で `x^M ≤ n y^M`, `n ≤ C(1+ε)^M`
となる `n` があれば `x ≲ y`（最小の `n` の列を取る）。 -/
theorem asympLe_of_bounds {x y : R}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ M : ℕ, ∃ n : ℕ,
      P.le (x ^ M) ((n : R) * y ^ M) ∧ (n : ℝ) ≤ C * (1 + ε) ^ M) : P.AsympLe x y := by
  classical
  have hne : ∀ M, ∃ n : ℕ, P.le (x ^ M) ((n : R) * y ^ M) := fun M => by
    obtain ⟨C, hC⟩ := h 1 one_pos
    obtain ⟨n, hn, -⟩ := hC M
    exact ⟨n, hn⟩
  refine ⟨fun M => Nat.find (hne M), fun ε hε => ?_, fun M => Nat.find_spec (hne M)⟩
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun M => ?_⟩
  obtain ⟨n, hn, hnC⟩ := hC M
  exact _root_.le_trans (by exact_mod_cast Nat.find_min' (hne M) hn) hnC

/-- 一般の Strassen 前順序で `t x ≤ t y`（`t ≠ 0`）なら、定数 `K` で `x^N ≤ K y^N`。 -/
theorem pow_le_of_mul_le {t x y : R} (ht : t ≠ 0) (h : P.le (t * x) (t * y)) :
    ∃ K : ℕ, ∀ N, P.le (x ^ N) ((K : R) * y ^ N) := by
  have hN : ∀ N : ℕ, P.le (t * x ^ N) (t * y ^ N) := by
    intro N
    induction N with
    | zero => exact P.le_of_eq (by simp)
    | succ N ih =>
      exact P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_right x ih)
        (P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_right (y ^ N) h)
          (P.le_of_eq (by ring)))))
  obtain ⟨r, hr⟩ := P.archimedean 1 t ht
  obtain ⟨q, hq⟩ := P.archimedean t 1 P.one_ne_zero'
  refine ⟨r * q, fun N => ?_⟩
  refine P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_right (x ^ N) hr) ?_)
  refine P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_left (r : R) (hN N)) ?_)
  refine P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_right ((r : R) * y ^ N) hq) ?_)
  exact P.le_of_eq (by push_cast; ring)

/-- すべての `N` で `x^N ≲ K y^N` なら `x ≲ y`。 -/
theorem asympLe_of_pow_asympLe (K : ℕ) {x y : R}
    (h : ∀ N, P.AsympLe (x ^ N) ((K : R) * y ^ N)) : P.AsympLe x y := by
  by_cases hy : y = 0
  · subst hy
    simpa using h 1
  obtain ⟨r, hr⟩ := P.archimedean x y hy
  refine P.asympLe_of_bounds fun ε hε => ?_
  obtain ⟨η, hη0, hsq⟩ : ∃ η : ℝ, 0 < η ∧ (1 + η) * (1 + η) ≤ 1 + ε := by
    refine ⟨min (ε / 3) 1, lt_min (by linarith) one_pos, ?_⟩
    have h1 : min (ε / 3) 1 ≤ 1 := min_le_right _ _
    have h3 : min (ε / 3) 1 ≤ ε / 3 := min_le_left _ _
    have h0 : 0 < min (ε / 3) 1 := lt_min (by linarith) one_pos
    nlinarith
  obtain ⟨N0, hN0⟩ := pow_unbounded_of_one_lt (K : ℝ) (by linarith : (1 : ℝ) < 1 + η)
  obtain ⟨N, hN, hKN⟩ : ∃ N : ℕ, 0 < N ∧ (K : ℝ) ≤ (1 + η) ^ N :=
    ⟨N0 + 1, Nat.succ_pos _, hN0.le.trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ N0))⟩
  obtain ⟨s, hs, hle⟩ := h N
  obtain ⟨D, hD⟩ := hs η hη0
  have hD0 := Subexp.const_nonneg hD
  have key : ∀ L i : ℕ, P.le (x ^ (N * L + i)) (((s L * K ^ L * r ^ i : ℕ) : R) * y ^ (N * L + i)) :=
    fun L i => P.le_trans (P.le_of_eq (by rw [pow_add, pow_mul]))
      (P.le_trans (P.mul_le_mul (hle L) (P.pow_le_pow hr i))
        (P.le_of_eq (by push_cast; rw [pow_add, pow_mul, mul_pow, mul_pow]; ring)))
  refine ⟨D * ((r : ℝ) + 1) ^ N, fun M => ⟨s (M / N) * K ^ (M / N) * r ^ (M % N), ?_, ?_⟩⟩
  · have hM : N * (M / N) + M % N = M := Nat.div_add_mod M N
    have := key (M / N) (M % N)
    rwa [hM] at this
  · have hLM : M / N ≤ M := Nat.div_le_self M N
    have hNL : N * (M / N) ≤ M := Nat.mul_div_le M N
    have hi : M % N < N := Nat.mod_lt M hN
    have e1 : (s (M / N) : ℝ) ≤ D * (1 + η) ^ M :=
      (hD _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hLM) hD0)
    have e2 : (K : ℝ) ^ (M / N) ≤ (1 + η) ^ M :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hKN _).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hNL)
    have e3 : (r : ℝ) ^ (M % N) ≤ ((r : ℝ) + 1) ^ N :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) hi.le)
    push_cast
    calc (s (M / N) : ℝ) * (K : ℝ) ^ (M / N) * (r : ℝ) ^ (M % N)
        ≤ (D * (1 + η) ^ M) * (1 + η) ^ M * ((r : ℝ) + 1) ^ N :=
          _root_.mul_le_mul (_root_.mul_le_mul e1 e2 (by positivity) (mul_nonneg hD0 (by positivity))) e3
            (by positivity) (mul_nonneg (mul_nonneg hD0 (by positivity)) (by positivity))
      _ = D * ((r : ℝ) + 1) ^ N * ((1 + η) * (1 + η)) ^ M := by rw [mul_pow]; ring
      _ ≤ D * ((r : ℝ) + 1) ^ N * (1 + ε) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq M)
            (mul_nonneg hD0 (by positivity))

/-- 漸近前順序での乗法の打ち消し：`t ≠ 0` で `t x ≲ t y` なら `x ≲ y`。 -/
theorem asympLe_cancel_mul {t x y : R} (ht : t ≠ 0) (h : P.AsympLe (t * x) (t * y)) :
    P.AsympLe x y := by
  obtain ⟨K, hK⟩ := P.asymp.pow_le_of_mul_le ht h
  exact P.asympLe_of_pow_asympLe K hK

/-- 漸近前順序での「ゆとり」の打ち消し：`d ≥ 1` で `k + d + tA ≲ k + tB` なら `A ≲ B`。 -/
theorem asymp_slack {A B : R} (hAB : ¬ P.AsympLe A B) (t : R) (k d : ℕ) (hd : 0 < d)
    (h : P.AsympLe ((k : R) + d + t * A) ((k : R) + t * B)) : False := by
  have hpos : ∀ x, P.asymp.le 0 x := P.asympLe_zero_left
  have h1d : P.asymp.le (1 : R) (d : R) := by simpa using (P.asymp.natCast_le_iff 1 d).2 hd
  have h1 : P.asymp.le ((k : R) + 1 + t * A) ((k : R) + t * B) :=
    P.asymp.le_trans (P.asymp.add_right (t * A) (P.asymp.add_left (k : R) h1d)) h
  by_cases hv : t * B = 0
  · refine P.asymp.no_slack hpos (u := 1) (c := (k : R) + t * A) P.one_ne_zero' ?_
    refine P.asymp.le_trans (P.asymp.le_of_eq (by ring)) (P.asymp.le_trans h1 ?_)
    refine P.asymp.le_trans
      (P.asymp.le_of_eq (show (k : R) + t * B = (k : R) + 0 by rw [hv])) ?_
    exact P.asymp.add_left _ (hpos _)
  have ht : t ≠ 0 := by rintro rfl; exact hv (zero_mul B)
  have hj : ∀ j : ℕ, P.asymp.le ((k : R) + j + j * (t * A)) ((k : R) + j * (t * B)) := by
    intro j
    induction j with
    | zero => exact P.asymp.le_of_eq (by simp)
    | succ j ih =>
      refine P.asymp.le_trans (P.asymp.le_of_eq (by push_cast; ring))
        (P.asymp.le_trans (P.asymp.add_right (1 + t * A) ih) ?_)
      exact P.asymp.le_trans (P.asymp.le_of_eq (by ring))
        (P.asymp.le_trans (P.asymp.add_right ((j : R) * (t * B)) h1)
          (P.asymp.le_of_eq (by push_cast; ring)))
  obtain ⟨R0, hR0⟩ := P.asymp.archimedean (t * A) 1 P.one_ne_zero'
  obtain ⟨r, hr⟩ := P.asymp.archimedean 1 (t * B) hv
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = R0 * k * r + 1 := ⟨_, rfl⟩
  have hnat : R0 * k * r + R0 * j ≤ (R0 + 1) * j := by
    calc R0 * k * r + R0 * j ≤ j + R0 * j := by
          rw [hjdef]; exact Nat.add_le_add_right (Nat.le_succ _) _
      _ = (R0 + 1) * j := by ring
  have key : P.asymp.le ((((R0 + 1) * j : ℕ) : R) * (t * A)) ((((R0 + 1) * j : ℕ) : R) * (t * B)) := by
    refine P.asymp.le_trans (P.asymp.le_of_eq (by push_cast; ring))
      (P.asymp.le_trans (P.asymp.add_left ((R0 : R) * ((j : R) * (t * A)))
        (P.asymp.mul_left (j : R) hR0)) ?_)
    refine P.asymp.le_trans (P.asymp.le_of_eq (by ring))
      (P.asymp.le_trans (P.asymp.mul_left (R0 : R)
        (P.asymp.add_right ((j : R) + (j : R) * (t * A)) (hpos (k : R)))) ?_)
    refine P.asymp.le_trans (P.asymp.le_of_eq (by ring))
      (P.asymp.le_trans (P.asymp.mul_left (R0 : R) (hj j)) ?_)
    refine P.asymp.le_trans (P.asymp.le_of_eq (by ring))
      (P.asymp.le_trans (P.asymp.add_right ((R0 : R) * ((j : R) * (t * B)))
        (P.asymp.mul_left (R0 : R) (P.asymp.mul_left (k : R) hr))) ?_)
    exact P.asymp.le_trans (P.asymp.le_of_eq (by push_cast; ring)) (P.asymp.natCast_mul_le hnat _)
  apply hAB
  refine P.asympLe_cancel_mul (t := (((R0 + 1) * j : ℕ) : R) * t)
    (P.mul_ne_zero_of (P.natCast_ne_zero_of
      (Nat.mul_pos (Nat.succ_pos R0) (by rw [hjdef]; exact Nat.succ_pos _))) ht) ?_
  rw [mul_assoc, mul_assoc]
  exact key

/-- `P.asymp` を延長する Strassen 前順序 `Q` は、さらに全順序の Strassen 前順序に延長できる。 -/
theorem exists_total_extension (Q : StrassenPreorder R) (hQ : P.asymp.Extends Q) :
    ∃ M : StrassenPreorder R, Q.Extends M ∧ ∀ a b, M.le a b ∨ M.le b a := by
  obtain ⟨M, hQM, hmax⟩ := Q.exists_maximal_extension
  exact ⟨M, hQM, M.total_of_maximal (fun x => hQM _ _ (hQ _ _ (P.asympLe_zero_left x))) hmax⟩

theorem rateHom_pos (htot : ∀ a b : R, P.le a b ∨ P.le b a) {a : R} (ha : a ≠ 0) :
    0 < P.rateHom htot a := by
  obtain ⟨r, hr⟩ := P.archimedean 1 a ha
  have h1 := P.rateHom_mem htot _ _ hr
  rw [map_one, map_mul, map_natCast] at h1
  by_contra hneg
  push_neg at hneg
  have : (r : ℝ) * P.rateHom htot a ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hneg
  linarith

/-- 双対定理の難しい向き：すべての `φ ∈ X` で `φ a ≤ φ b` なら `a ≲ b`。 -/
theorem asympLe_of_forall_spectral {a b : R} (h : ∀ φ ∈ P.spectralPoints, φ a ≤ φ b) :
    P.AsympLe a b := by
  by_contra hab
  have hPA : P.Extends P.asymp := fun x y hxy => P.asympLe_of_le hxy
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      rintro rfl
      exact hab (hb ▸ P.asympLe_refl 0)
    obtain ⟨M, hM, htot⟩ := P.exists_total_extension P.asymp (fun _ _ h => h)
    have hφ : M.rateHom htot ∈ P.spectralPoints :=
      fun x y hxy => M.rateHom_mem htot x y (hM x y (hPA x y hxy))
    have h1 := h _ hφ
    rw [hb, map_zero] at h1
    exact absurd h1 (not_le.2 (M.rateHom_pos htot ha))
  · obtain ⟨N, hN⟩ : ∃ N, ¬ P.AsympLe (a ^ N) (((2 : ℕ) : R) * b ^ N) := by
      by_contra hall
      push_neg at hall
      exact hab (P.asympLe_of_pow_asympLe 2 hall)
    have hH := P.asymp_slack hN
    obtain ⟨M, hM, htot⟩ :=
      P.exists_total_extension (P.asymp.extBy _ _ hH) (P.asymp.extends_extBy _ _ hH)
    have hφ : M.rateHom htot ∈ P.spectralPoints := fun x y hxy =>
      M.rateHom_mem htot x y (hM x y (P.asymp.extends_extBy _ _ hH x y (hPA x y hxy)))
    have h2 := M.rateHom_mem htot _ _ (hM _ _ (P.asymp.extBy_le _ _ hH))
    rw [map_mul, map_natCast, map_pow, map_pow] at h2
    have h1 := h _ hφ
    have ha0 : 0 ≤ M.rateHom htot a := by
      rw [rateHom_apply]; exact M.rate_nonneg a
    have hb0 := M.rateHom_pos htot hb
    have h3 : M.rateHom htot a ^ N ≤ M.rateHom htot b ^ N := pow_le_pow_left₀ ha0 h1 N
    have h4 : 0 < M.rateHom htot b ^ N := pow_pos hb0 N
    push_cast at h2
    linarith

/-- Strassen の双対定理：`a ≲ b` ⇔ すべての `φ ∈ X` で `φ a ≤ φ b`。 -/
theorem asympLe_iff {a b : R} : P.AsympLe a b ↔ ∀ φ ∈ P.spectralPoints, φ a ≤ φ b :=
  ⟨fun h _ hφ => P.le_of_asympLe h hφ, P.asympLe_of_forall_spectral⟩

end StrassenPreorder

end Duality

/-! ## 乙の `Base` にあって甲に無い補題（元：TensorStrassen.lean 1608〜1777 行。`F_add_le`・`F_sum_le`・
`delta_nonneg` は甲の同じ主張を使うので除いた） -/

section BaseExtra

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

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

theorem delta_le_one (S : Finset J) : P.δ S ≤ 1 := by
  unfold δ
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one' _ one_le_two))
    (by exact_mod_cast P.F_diag_le _ one_le_two)

end SpectralPoint

end BaseExtra


/-! ## 新規：テンソルの半環・Strassen 前順序・スペクトルの同一視・テンソルの双対定理 -/

section TensorSemiring

open Duality Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-! ### 制限についての補題（新規） -/

/-- 値がすべて 0 のテンソルは何の制限にもなる（零行列、`J` が空でないとき）。 -/
theorem restricts_of_zero [Nonempty J] {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (h : ∀ i, T' i = 0) : Restricts T' T := by
  refine ⟨fun _ => 0, fun i' => ?_⟩
  rw [h]; symm
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨j⟩ := ‹Nonempty J›
  rw [Finset.prod_eq_zero (Finset.mem_univ j) rfl, zero_mul]

theorem dsum_left {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) (i : ∀ j, Fin (n j + m j))
    (h : ∀ j, (i j : ℕ) < n j) : dsum T S i = T (fun j => ⟨i j, h j⟩) := by
  simp only [dsum]; rw [dif_pos h]

theorem dsum_right [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (i : ∀ j, Fin (n j + m j)) (h : ∀ j, n j ≤ (i j : ℕ)) :
    dsum T S i = S (fun j => ⟨(i j : ℕ) - n j, by have := (i j).2; have := h j; omega⟩) := by
  have h' : ¬ ∀ j, (i j : ℕ) < n j := by
    intro h'; obtain ⟨j⟩ := ‹Nonempty J›; have := h j; have := h' j; omega
  simp only [dsum]; rw [dif_neg h', dif_pos h]

theorem dsum_mixed {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) (i : ∀ j, Fin (n j + m j))
    (h1 : ¬ ∀ j, (i j : ℕ) < n j) (h2 : ¬ ∀ j, n j ≤ (i j : ℕ)) : dsum T S i = 0 := by
  simp only [dsum]; rw [dif_neg h1, dif_neg h2]

theorem dsum_castAdd {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) (a : ∀ j, Fin (n j)) :
    dsum T S (fun j => Fin.castAdd (m j) (a j)) = T a := by
  rw [dsum_left T S _ (fun j => by simp)]
  rfl

theorem dsum_natAdd [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (b : ∀ j, Fin (m j)) : dsum T S (fun j => Fin.natAdd (n j) (b j)) = S b := by
  rw [dsum_right T S _ (fun j => by simp)]
  congr 1; funext j; apply Fin.ext; simp

theorem sum_padL {n m : J → ℕ} (T : Tensor K n) (g : (∀ j, Fin (n j + m j)) → K) :
    ∑ i, g i * padL T m i = ∑ k, g (fun j => Fin.castAdd (m j) (k j)) * T k := by
  symm
  refine Fintype.sum_of_injective (fun k j => Fin.castAdd (m j) (k j)) ?_ _ _ ?_ ?_
  · intro a b hab; funext j; exact Fin.castAdd_injective _ _ (congrFun hab j)
  · intro i hi
    have : ¬ ∀ j, (i j : ℕ) < n j := by
      intro h; exact hi ⟨fun j => ⟨i j, h j⟩, funext fun j => Fin.ext rfl⟩
    simp only [padL]; rw [dif_neg this, mul_zero]
  · intro k
    simp only [padL]
    rw [dif_pos (fun j => by simp)]
    rfl

theorem sum_padR {n m : J → ℕ} (S : Tensor K m) (g : (∀ j, Fin (n j + m j)) → K) :
    ∑ i, g i * padR n S i = ∑ k, g (fun j => Fin.natAdd (n j) (k j)) * S k := by
  symm
  refine Fintype.sum_of_injective (fun k j => Fin.natAdd (n j) (k j)) ?_ _ _ ?_ ?_
  · intro a b hab; funext j; exact Fin.natAdd_injective _ _ (congrFun hab j)
  · intro i hi
    have : ¬ ∀ j, n j ≤ (i j : ℕ) := by
      intro h
      exact hi ⟨fun j => ⟨(i j : ℕ) - n j, by have := (i j).2; have := h j; omega⟩,
        funext fun j => Fin.ext (by simp; have := h j; omega)⟩
    simp only [padR]; rw [dif_neg this, mul_zero]
  · intro k
    simp only [padR]
    rw [dif_pos (fun j => by simp)]
    congr 2; funext j; apply Fin.ext; simp

/-- 直和の局所行列（ブロック対角）。 -/
def blockMat {n' n m' m : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K)
    (B : ∀ j, Matrix (Fin (m' j)) (Fin (m j)) K) (j : J) :
    Matrix (Fin (n' j + m' j)) (Fin (n j + m j)) K := fun x k =>
  if hx : (x : ℕ) < n' j then (if hk : (k : ℕ) < n j then A j ⟨x, hx⟩ ⟨k, hk⟩ else 0)
  else (if hk : n j ≤ (k : ℕ) then B j ⟨(x : ℕ) - n' j, by have := x.2; omega⟩
    ⟨(k : ℕ) - n j, by have := k.2; omega⟩ else 0)

theorem blockMat_castAdd {n' n m' m : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K)
    (B : ∀ j, Matrix (Fin (m' j)) (Fin (m j)) K) (j : J) (x : Fin (n' j + m' j)) (k : Fin (n j)) :
    blockMat A B j x (Fin.castAdd (m j) k) = if hx : (x : ℕ) < n' j then A j ⟨x, hx⟩ k else 0 := by
  unfold blockMat
  by_cases hx : (x : ℕ) < n' j
  · simp only [dif_pos hx]; rw [dif_pos (by simp)]; rfl
  · simp only [dif_neg hx]; rw [dif_neg (by have := k.2; simp only [Fin.val_castAdd]; omega)]

theorem blockMat_natAdd {n' n m' m : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K)
    (B : ∀ j, Matrix (Fin (m' j)) (Fin (m j)) K) (j : J) (x : Fin (n' j + m' j)) (k : Fin (m j)) :
    blockMat A B j x (Fin.natAdd (n j) k) =
      if hx : (x : ℕ) < n' j then 0 else B j ⟨(x : ℕ) - n' j, by have := x.2; omega⟩ k := by
  unfold blockMat
  by_cases hx : (x : ℕ) < n' j
  · simp only [dif_pos hx]; rw [dif_neg (by simp only [Fin.val_natAdd]; omega)]
  · simp only [dif_neg hx]; rw [dif_pos (by simp only [Fin.val_natAdd]; omega)]
    congr 1; apply Fin.ext; simp

/-- 制限は直和で単調（局所行列のブロック対角、`J` が空でないとき）。 -/
theorem restricts_dsum [Nonempty J] {n' n m' m : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    {S' : Tensor K m'} {S : Tensor K m} (hT : Restricts T' T) (hS : Restricts S' S) :
    Restricts (dsum T' S') (dsum T S) := by
  obtain ⟨A, hA⟩ := hT
  obtain ⟨B, hB⟩ := hS
  refine ⟨blockMat A B, fun i' => ?_⟩
  rw [dsum_eq_pad T S]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [sum_padL, sum_padR]
  beta_reduce
  by_cases hL : ∀ j, (i' j : ℕ) < n' j
  · have e1 : ∀ k : ∀ j, Fin (n j), ∏ j, blockMat A B j (i' j) (Fin.castAdd (m j) (k j)) =
        ∏ j, A j ⟨i' j, hL j⟩ (k j) := fun k =>
      Finset.prod_congr rfl fun j _ => by rw [blockMat_castAdd, dif_pos (hL j)]
    have e2 : ∀ k : ∀ j, Fin (m j), ∏ j, blockMat A B j (i' j) (Fin.natAdd (n j) (k j)) = 0 :=
      fun k => by
        obtain ⟨j₀⟩ := ‹Nonempty J›
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [blockMat_natAdd, dif_pos (hL j₀)])
    simp only [e1, e2, zero_mul, Finset.sum_const_zero, add_zero]
    rw [dsum_left _ _ _ hL, hA]
  · by_cases hR : ∀ j, n' j ≤ (i' j : ℕ)
    · have e1 : ∀ k : ∀ j, Fin (n j), ∏ j, blockMat A B j (i' j) (Fin.castAdd (m j) (k j)) = 0 :=
        fun k => by
          obtain ⟨j₀⟩ := ‹Nonempty J›
          exact Finset.prod_eq_zero (Finset.mem_univ j₀)
            (by rw [blockMat_castAdd, dif_neg (by have := hR j₀; omega)])
      have e2 : ∀ k : ∀ j, Fin (m j), ∏ j, blockMat A B j (i' j) (Fin.natAdd (n j) (k j)) =
          ∏ j, B j ⟨(i' j : ℕ) - n' j, by
            have : (i' j : ℕ) < n' j + m' j := (i' j).2; have := hR j; omega⟩ (k j) := fun k =>
        Finset.prod_congr rfl fun j _ => by
          rw [blockMat_natAdd, dif_neg (by have := hR j; omega)]
      simp only [e1, e2, zero_mul, Finset.sum_const_zero, zero_add]
      rw [dsum_right _ _ _ hR, hB]
    · have hL' := hL; have hR' := hR
      push Not at hL' hR'
      obtain ⟨j₁, hj₁⟩ := hL'
      obtain ⟨j₂, hj₂⟩ := hR'
      have e1 : ∀ k : ∀ j, Fin (n j), ∏ j, blockMat A B j (i' j) (Fin.castAdd (m j) (k j)) = 0 :=
        fun k => Finset.prod_eq_zero (Finset.mem_univ j₁)
          (by rw [blockMat_castAdd, dif_neg (by omega)])
      have e2 : ∀ k : ∀ j, Fin (m j), ∏ j, blockMat A B j (i' j) (Fin.natAdd (n j) (k j)) = 0 :=
        fun k => Finset.prod_eq_zero (Finset.mem_univ j₂)
          (by rw [blockMat_natAdd, dif_pos hj₂])
      simp only [e1, e2, zero_mul, Finset.sum_const_zero, add_zero]
      rw [dsum_mixed _ _ _ hL hR]

/-! ### 積の恒等式（添字の付け替え） -/

theorem tprod_comm_restricts {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (tprod T S) (tprod S T) :=
  restricts_of_comp _ _
    (fun j x => finProdFinEquiv ((finProdFinEquiv.symm x).2, (finProdFinEquiv.symm x).1))
    (fun i' => by simp only [tprod, Equiv.symm_apply_apply]; rw [mul_comm])

theorem tprod_assoc_restricts {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (tprod (tprod T S) U) (tprod T (tprod S U)) :=
  restricts_of_comp _ _
    (fun j x => finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
        (finProdFinEquiv.symm x).2)))
    (fun i' => by simp only [tprod, Equiv.symm_apply_apply]; rw [mul_assoc])

theorem tprod_assoc_restricts' {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (tprod T (tprod S U)) (tprod (tprod T S) U) :=
  restricts_of_comp _ _
    (fun j x => finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm x).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1),
        (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2))
    (fun i' => by simp only [tprod, Equiv.symm_apply_apply]; rw [mul_assoc])

theorem unit_tprod_restricts {n : J → ℕ} (T : Tensor K n) : Restricts (tprod (unitT K) T) T :=
  restricts_of_comp _ _ (fun j x => (finProdFinEquiv.symm x).2)
    (fun i' => by simp only [tprod, unitT, one_mul])

theorem restricts_unit_tprod {n : J → ℕ} (T : Tensor K n) : Restricts T (tprod (unitT K) T) :=
  restricts_of_comp _ _ (fun j x => finProdFinEquiv ((0 : Fin 1), x))
    (fun i' => by simp only [tprod, unitT, one_mul, Equiv.symm_apply_apply])

/-! ### 直和の恒等式 -/

/-- 直和の可換性（片方向。両方向はこれを 2 回使う）。 -/
theorem dsum_comm_restricts [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (dsum T S) (dsum S T) := by
  refine restricts_of_comp _ _ (fun j x => ⟨if (x : ℕ) < n j then (x : ℕ) + m j else (x : ℕ) - n j,
    by have := x.2; split_ifs <;> omega⟩) (fun i' => ?_)
  by_cases hL : ∀ j, (i' j : ℕ) < n j
  · rw [dsum_left _ _ _ hL, dsum_right S T]
    · congr 1; funext j; apply Fin.ext; simp [hL j]
    · intro j; simp [hL j]
  · by_cases hR : ∀ j, n j ≤ (i' j : ℕ)
    · rw [dsum_right _ _ _ hR, dsum_left S T]
      · congr 1; funext j; apply Fin.ext; simp [not_lt.mpr (hR j)]
      · intro j; have := (i' j).2; have := hR j; simp [not_lt.mpr (hR j)]; omega
    · rw [dsum_mixed _ _ _ hL hR, dsum_mixed S T]
      · intro h
        have hR' := hR; push Not at hR'
        obtain ⟨j, hj⟩ := hR'
        have := h j; simp [hj] at this
      · intro h
        have hL' := hL; push Not at hL'
        obtain ⟨j, hj⟩ := hL'
        have h1 := h j; have h2 : (i' j : ℕ) < n j + m j := (i' j).2
        simp [not_lt.mpr hj] at h1; omega

/-- 直和の結合性（値の等式）。 -/
theorem dsum_assoc_apply [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) (i : ∀ j, Fin (n j + m j + p j)) :
    dsum (dsum T S) U i =
      dsum T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) := by
  by_cases a1 : ∀ j, (i j : ℕ) < n j
  · have a2 : ∀ j, (i j : ℕ) < n j + m j := fun j => by have := a1 j; omega
    rw [dsum_left _ _ _ a2, dsum_left T S (fun j => ⟨i j, a2 j⟩) (fun j => a1 j),
      dsum_left T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) (fun j => a1 j)]
    all_goals try rfl
  · by_cases a3 : ∀ j, n j ≤ (i j : ℕ)
    · by_cases a2 : ∀ j, (i j : ℕ) < n j + m j
      · rw [dsum_left _ _ _ a2, dsum_right T S (fun j => ⟨i j, a2 j⟩) (fun j => a3 j),
          dsum_right T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) (fun j => a3 j),
          dsum_left S U]
        all_goals first
          | rfl
          | exact fun j => Nat.sub_lt_left_of_lt_add (a3 j) (a2 j)
      · by_cases a4 : ∀ j, n j + m j ≤ (i j : ℕ)
        · rw [dsum_right _ _ _ a4,
            dsum_right T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) (fun j => a3 j),
            dsum_right S U]
          all_goals first
            | exact fun j => by have := a4 j; show m j ≤ (i j : ℕ) - n j; omega
            | (congr 1; funext j; apply Fin.ext; simp only [Fin.val_mk, Fin.val_cast]; omega)
        · have h1 : ¬ ∀ j, (i j : ℕ) - n j < m j := fun h => a2 fun j => by
            have := h j; have := a3 j; omega
          have h2 : ¬ ∀ j, m j ≤ (i j : ℕ) - n j := fun h => a4 fun j => by
            have := h j; have := a3 j; omega
          rw [dsum_mixed _ _ _ a2 a4,
            dsum_right T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) (fun j => a3 j),
            dsum_mixed S U]
          all_goals first
            | exact h1
            | exact h2
    · rw [dsum_mixed T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) a1 a3]
      by_cases a2 : ∀ j, (i j : ℕ) < n j + m j
      · rw [dsum_left _ _ _ a2, dsum_mixed T S (fun j => ⟨i j, a2 j⟩) a1 a3]
      · have a4 : ¬ ∀ j, n j + m j ≤ (i j : ℕ) := fun h => a3 fun j => by have := h j; omega
        rw [dsum_mixed _ _ _ a2 a4]

theorem dsum_assoc_restricts [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (dsum (dsum T S) U) (dsum T (dsum S U)) :=
  restricts_of_cast _ _ (fun j => Nat.add_assoc _ _ _) (fun i' => dsum_assoc_apply T S U i')

theorem dsum_assoc_restricts' [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (dsum T (dsum S U)) (dsum (dsum T S) U) :=
  restricts_of_cast _ _ (fun j => (Nat.add_assoc _ _ _).symm) (fun i' => by
    rw [dsum_assoc_apply T S U]; rfl)

variable (K J) in
/-- 零テンソル（全当事者の次元 0）。 -/
def zeroT : Tensor K (fun _ : J => 0) := 0

theorem zero_dsum_apply [Nonempty J] {n : J → ℕ} (T : Tensor K n) (i : ∀ j, Fin (0 + n j)) :
    dsum (zeroT K J) T i = T (fun j => Fin.cast (Nat.zero_add _) (i j)) := by
  rw [dsum_right _ _ _ (fun j => Nat.zero_le _)]
  congr 1

theorem zero_dsum_restricts [Nonempty J] {n : J → ℕ} (T : Tensor K n) :
    Restricts (dsum (zeroT K J) T) T :=
  restricts_of_cast _ _ (fun j => Nat.zero_add _) (fun i' => zero_dsum_apply T i')

theorem restricts_zero_dsum [Nonempty J] {n : J → ℕ} (T : Tensor K n) :
    Restricts T (dsum (zeroT K J) T) :=
  restricts_of_cast _ _ (fun j => (Nat.zero_add _).symm) (fun i' => by
    rw [zero_dsum_apply]; rfl)

/-! ### 分配則 -/

/-- 分配則の添字の付け替え（右辺 `n*m + n*p` から左辺 `n*(m+p)` へ）。 -/
def distL (a b c : ℕ) (z : Fin (a * b + a * c)) : Fin (a * (b + c)) :=
  if hz : (z : ℕ) < a * b then
    finProdFinEquiv ((finProdFinEquiv.symm (⟨z, hz⟩ : Fin (a * b))).1,
      Fin.castAdd c (finProdFinEquiv.symm (⟨z, hz⟩ : Fin (a * b))).2)
  else
    finProdFinEquiv ((finProdFinEquiv.symm (⟨(z : ℕ) - a * b,
        Nat.sub_lt_left_of_lt_add (not_lt.mp hz) z.2⟩ : Fin (a * c))).1,
      Fin.natAdd b (finProdFinEquiv.symm (⟨(z : ℕ) - a * b,
        Nat.sub_lt_left_of_lt_add (not_lt.mp hz) z.2⟩ : Fin (a * c))).2)

theorem distL_symm_left {a b c : ℕ} (z : Fin (a * b + a * c)) (hz : (z : ℕ) < a * b) :
    finProdFinEquiv.symm (distL a b c z) =
      ((finProdFinEquiv.symm (⟨z, hz⟩ : Fin (a * b))).1,
        Fin.castAdd c (finProdFinEquiv.symm (⟨z, hz⟩ : Fin (a * b))).2) := by
  rw [distL, dif_pos hz, Equiv.symm_apply_apply]

theorem distL_symm_right {a b c : ℕ} (z : Fin (a * b + a * c)) (hz : ¬ (z : ℕ) < a * b) :
    finProdFinEquiv.symm (distL a b c z) =
      ((finProdFinEquiv.symm (⟨(z : ℕ) - a * b,
        Nat.sub_lt_left_of_lt_add (not_lt.mp hz) z.2⟩ : Fin (a * c))).1,
      Fin.natAdd b (finProdFinEquiv.symm (⟨(z : ℕ) - a * b,
        Nat.sub_lt_left_of_lt_add (not_lt.mp hz) z.2⟩ : Fin (a * c))).2) := by
  rw [distL, dif_neg hz, Equiv.symm_apply_apply]

/-- 分配則の添字の付け替え（左辺 `n*(m+p)` から右辺 `n*m + n*p` へ）。 -/
def distR (a b c : ℕ) (x : Fin (a * (b + c))) : Fin (a * b + a * c) :=
  if h : ((finProdFinEquiv.symm x).2 : ℕ) < b then
    Fin.castAdd (a * c) (finProdFinEquiv ((finProdFinEquiv.symm x).1, ⟨_, h⟩))
  else
    Fin.natAdd (a * b) (finProdFinEquiv ((finProdFinEquiv.symm x).1,
      ⟨((finProdFinEquiv.symm x).2 : ℕ) - b, by have := ((finProdFinEquiv.symm x).2).2; omega⟩))

theorem distR_left {a b c : ℕ} (x : Fin (a * (b + c))) (h : ((finProdFinEquiv.symm x).2 : ℕ) < b) :
    distR a b c x = Fin.castAdd (a * c) (finProdFinEquiv ((finProdFinEquiv.symm x).1, ⟨_, h⟩)) := by
  rw [distR, dif_pos h]

theorem distR_right {a b c : ℕ} (x : Fin (a * (b + c))) (h : ¬ ((finProdFinEquiv.symm x).2 : ℕ) < b) :
    distR a b c x = Fin.natAdd (a * b) (finProdFinEquiv ((finProdFinEquiv.symm x).1,
      ⟨((finProdFinEquiv.symm x).2 : ℕ) - b, by have := ((finProdFinEquiv.symm x).2).2; omega⟩)) := by
  rw [distR, dif_neg h]

theorem distrib_restricts [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (dsum (tprod T S) (tprod T U)) (tprod T (dsum S U)) := by
  refine restricts_of_comp _ _ (fun j z => distL (n j) (m j) (p j) z) (fun i' => ?_)
  by_cases hL : ∀ j, (i' j : ℕ) < n j * m j
  · rw [dsum_left _ _ _ hL]
    have e : (fun j => finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))) = fun j =>
        ((finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).1,
          Fin.castAdd (p j) (finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).2) :=
      funext fun j => distL_symm_left _ (hL j)
    simp only [tprod]
    rw [show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).2) =
      fun j => Fin.castAdd (p j) (finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).2 from
        funext fun j => by rw [distL_symm_left _ (hL j)],
      show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).1) =
      fun j => (finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).1 from
        funext fun j => by rw [distL_symm_left _ (hL j)], dsum_castAdd]
  · by_cases hR : ∀ j, n j * m j ≤ (i' j : ℕ)
    · rw [dsum_right _ _ _ hR]
      have hR' : ∀ j, ¬ (i' j : ℕ) < n j * m j := fun j => not_lt.mpr (hR j)
      simp only [tprod]
      rw [show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).2) =
        fun j => Fin.natAdd (m j) (finProdFinEquiv.symm (⟨(i' j : ℕ) - n j * m j,
          Nat.sub_lt_left_of_lt_add (hR j) (i' j).2⟩ : Fin (n j * p j))).2 from
          funext fun j => by rw [distL_symm_right _ (hR' j)],
        show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).1) =
        fun j => (finProdFinEquiv.symm (⟨(i' j : ℕ) - n j * m j,
          Nat.sub_lt_left_of_lt_add (hR j) (i' j).2⟩ : Fin (n j * p j))).1 from
          funext fun j => by rw [distL_symm_right _ (hR' j)], dsum_natAdd]
    · rw [dsum_mixed _ _ _ hL hR]
      simp only [tprod]
      rw [dsum_mixed S U, mul_zero]
      · intro h
        have hL' := hL; push Not at hL'
        obtain ⟨j, hj⟩ := hL'
        have := h j
        rw [distL_symm_right _ (not_lt.mpr hj)] at this
        simp at this
      · intro h
        have hR' := hR; push Not at hR'
        obtain ⟨j, hj⟩ := hR'
        have := h j
        rw [distL_symm_left _ hj] at this
        have := ((finProdFinEquiv.symm (⟨i' j, hj⟩ : Fin (n j * m j))).2).2
        simp at *; omega

theorem distrib_restricts' [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (tprod T (dsum S U)) (dsum (tprod T S) (tprod T U)) := by
  refine restricts_of_comp _ _ (fun j x => distR (n j) (m j) (p j) x) (fun i' => ?_)
  simp only [tprod]
  by_cases hL : ∀ j, ((finProdFinEquiv.symm (i' j)).2 : ℕ) < m j
  · rw [dsum_left _ _ _ hL]
    rw [show (fun j => distR (n j) (m j) (p j) (i' j)) = fun j => Fin.castAdd (n j * p j)
      (finProdFinEquiv ((finProdFinEquiv.symm (i' j)).1, ⟨_, hL j⟩)) from
        funext fun j => distR_left _ (hL j), dsum_castAdd]
    simp only [tprod, Equiv.symm_apply_apply]
  · by_cases hR : ∀ j, m j ≤ ((finProdFinEquiv.symm (i' j)).2 : ℕ)
    · rw [dsum_right _ _ _ hR]
      rw [show (fun j => distR (n j) (m j) (p j) (i' j)) = fun j => Fin.natAdd (n j * m j)
        (finProdFinEquiv ((finProdFinEquiv.symm (i' j)).1,
          ⟨((finProdFinEquiv.symm (i' j)).2 : ℕ) - m j,
            by have := ((finProdFinEquiv.symm (i' j)).2).2; have := hR j; omega⟩)) from
          funext fun j => distR_right _ (not_lt.mpr (hR j)), dsum_natAdd]
      simp only [tprod, Equiv.symm_apply_apply]
    · rw [dsum_mixed _ _ _ hL hR, mul_zero, dsum_mixed]
      · intro h
        have hL' := hL; push Not at hL'
        obtain ⟨j, hj⟩ := hL'
        have := h j
        rw [distR_right _ (not_lt.mpr hj)] at this
        simp at this
      · intro h
        have hR' := hR; push Not at hR'
        obtain ⟨j, hj⟩ := hR'
        have := h j
        rw [distR_left _ hj] at this
        simp only [Fin.val_castAdd] at this
        have := (finProdFinEquiv ((finProdFinEquiv.symm (i' j)).1, (⟨_, hj⟩ : Fin (m j)))).2
        omega

/-! ### 単位テンソルの直和と対角テンソル -/

theorem diagShape_univ (q : ℕ) (j : J) : diagShape (Finset.univ : Finset J) q j = q := by
  simp [diagShape]

theorem diag_univ_succ_apply [Nonempty J] (q : ℕ)
    (i : ∀ j, Fin (diagShape (Finset.univ : Finset J) q j + 1)) :
    dsum (diag K Finset.univ q) (unitT K) i =
      diag K Finset.univ (q + 1) (fun j => Fin.cast (by rw [diagShape_univ, diagShape_univ]) (i j)) := by
  have hs := diagShape_univ (J := J) q
  by_cases a1 : ∀ j, (i j : ℕ) < diagShape Finset.univ q j
  · rw [dsum_left _ _ _ a1]
    rfl
  · by_cases a3 : ∀ j, diagShape Finset.univ q j ≤ (i j : ℕ)
    · rw [dsum_right _ _ _ a3]
      simp only [diag, unitT]
      rw [if_pos]
      intro j _ k _
      have h1 := a3 j; have h2 := a3 k; have h3 := (i j).2; have h4 := (i k).2
      have := hs j; have := hs k
      simp only [Fin.val_cast]; omega
    · rw [dsum_mixed _ _ _ a1 a3]
      simp only [diag]
      rw [if_neg]
      intro hc
      push Not at a1 a3
      obtain ⟨j, hj⟩ := a1
      obtain ⟨k, hk⟩ := a3
      have e := hc j (Finset.mem_univ _) k (Finset.mem_univ _)
      simp only [Fin.val_cast] at e
      have := hs j; have := hs k
      omega

theorem diag_univ_succ_restricts [Nonempty J] (q : ℕ) :
    Restricts (dsum (diag K (Finset.univ : Finset J) q) (unitT K)) (diag K Finset.univ (q + 1)) :=
  restricts_of_cast _ _ (fun j => by rw [diagShape_univ, diagShape_univ]) (fun i' => diag_univ_succ_apply q i')

theorem restricts_diag_univ_succ [Nonempty J] (q : ℕ) :
    Restricts (diag K (Finset.univ : Finset J) (q + 1)) (dsum (diag K Finset.univ q) (unitT K)) :=
  restricts_of_cast _ _ (fun j => by rw [diagShape_univ, diagShape_univ]) (fun i' => by
    rw [diag_univ_succ_apply]; rfl)

theorem diag_univ_zero [Nonempty J] (i : ∀ j, Fin (diagShape (Finset.univ : Finset J) 0 j)) :
    False := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have h := (i j).2
  have := diagShape_univ (J := J) 0 j
  omega

/-! ### 商：テンソルの類 -/

variable (K J) in
/-- 形つきのテンソル（形とテンソルの組）。 -/
abbrev Idx := Σ n : J → ℕ, Tensor K n

/-- 互いに制限。 -/
def Equi (a b : Idx K J) : Prop := Restricts a.2 b.2 ∧ Restricts b.2 a.2

instance idxSetoid : Setoid (Idx K J) where
  r := Equi
  iseqv := ⟨fun _ => ⟨restricts_refl _, restricts_refl _⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨restricts_trans h1.1 h2.1, restricts_trans h2.2 h1.2⟩⟩

variable (K J) in
/-- テンソルの類：「互いに制限」で割った商。 -/
def TClass := Quotient (idxSetoid (K := K) (J := J))

/-- テンソルの類。 -/
def tmk {n : J → ℕ} (T : Tensor K n) : TClass K J := Quotient.mk _ ⟨n, T⟩

theorem mk_eq_of {n m : J → ℕ} {T : Tensor K n} {S : Tensor K m} (h1 : Restricts T S)
    (h2 : Restricts S T) : (tmk T : TClass K J) = tmk S := Quotient.sound ⟨h1, h2⟩

theorem mk_eq_iff {n m : J → ℕ} {T : Tensor K n} {S : Tensor K m} :
    (tmk T : TClass K J) = tmk S ↔ Restricts T S ∧ Restricts S T :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

section Ops

variable [Nontrivial J]

theorem add_wd : ∀ ⦃a₁ a₂ : Idx K J⦄, a₁ ≈ a₂ → ∀ ⦃b₁ b₂ : Idx K J⦄, b₁ ≈ b₂ →
    (⟨_, dsum a₁.2 b₁.2⟩ : Idx K J) ≈ ⟨_, dsum a₂.2 b₂.2⟩ :=
  fun _ _ ha _ _ hb => ⟨restricts_dsum ha.1 hb.1, restricts_dsum ha.2 hb.2⟩

theorem mul_wd : ∀ ⦃a₁ a₂ : Idx K J⦄, a₁ ≈ a₂ → ∀ ⦃b₁ b₂ : Idx K J⦄, b₁ ≈ b₂ →
    (⟨_, tprod a₁.2 b₁.2⟩ : Idx K J) ≈ ⟨_, tprod a₂.2 b₂.2⟩ :=
  fun _ _ ha _ _ hb => ⟨Restricts.tprod ha.1 hb.1, Restricts.tprod ha.2 hb.2⟩

instance : Zero (TClass K J) := ⟨tmk (zeroT K J)⟩
instance : One (TClass K J) := ⟨tmk (unitT K)⟩
instance : Add (TClass K J) := ⟨Quotient.map₂ (fun a b => ⟨_, dsum a.2 b.2⟩) add_wd⟩
instance : Mul (TClass K J) := ⟨Quotient.map₂ (fun a b => ⟨_, tprod a.2 b.2⟩) mul_wd⟩

theorem zero_def : (0 : TClass K J) = tmk (zeroT K J) := rfl
theorem one_def : (1 : TClass K J) = tmk (unitT K) := rfl
theorem mk_add {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    (tmk T + tmk S : TClass K J) = tmk (dsum T S) := rfl
theorem mk_mul {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    (tmk T * tmk S : TClass K J) = tmk (tprod T S) := rfl

/-- 値がすべて 0 のテンソルの類は 0（「形 0 または値 0」の零）。 -/
theorem mk_eq_zero_of {n : J → ℕ} (T : Tensor K n) (h : ∀ i, T i = 0) : (tmk T : TClass K J) = 0 :=
  mk_eq_of (restricts_of_zero _ _ h) (restricts_of_zero _ _ (fun _ => rfl))

theorem tc_add_assoc (a b c : TClass K J) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun a b c =>
    mk_eq_of (dsum_assoc_restricts a.2 b.2 c.2) (dsum_assoc_restricts' a.2 b.2 c.2)

theorem tc_add_comm (a b : TClass K J) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun a b =>
    mk_eq_of (dsum_comm_restricts a.2 b.2) (dsum_comm_restricts b.2 a.2)

theorem tc_zero_add (a : TClass K J) : 0 + a = a :=
  Quotient.inductionOn a fun a => mk_eq_of (zero_dsum_restricts a.2) (restricts_zero_dsum a.2)

theorem tc_mul_assoc (a b c : TClass K J) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun a b c =>
    mk_eq_of (tprod_assoc_restricts a.2 b.2 c.2) (tprod_assoc_restricts' a.2 b.2 c.2)

theorem tc_mul_comm (a b : TClass K J) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun a b =>
    mk_eq_of (tprod_comm_restricts a.2 b.2) (tprod_comm_restricts b.2 a.2)

theorem tc_one_mul (a : TClass K J) : 1 * a = a :=
  Quotient.inductionOn a fun a => mk_eq_of (unit_tprod_restricts a.2) (restricts_unit_tprod a.2)

theorem tc_zero_mul (a : TClass K J) : 0 * a = 0 :=
  Quotient.inductionOn a fun a => mk_eq_zero_of _ (fun i => by simp [tprod, zeroT])

theorem tc_left_distrib (a b c : TClass K J) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun a b c =>
    mk_eq_of (distrib_restricts' a.2 b.2 c.2) (distrib_restricts a.2 b.2 c.2)

/-- テンソルの類の可換半環（和は直和、積はクロネッカー積、0 は零テンソル、1 は単位テンソル）。 -/
instance instCommSemiring : CommSemiring (TClass K J) where
  add_assoc := tc_add_assoc
  zero_add := tc_zero_add
  add_zero a := by rw [tc_add_comm]; exact tc_zero_add a
  add_comm := tc_add_comm
  nsmul := nsmulRec
  left_distrib := tc_left_distrib
  right_distrib a b c := by
    rw [tc_mul_comm, tc_left_distrib, tc_mul_comm c a, tc_mul_comm c b]
  zero_mul := tc_zero_mul
  mul_zero a := by rw [tc_mul_comm]; exact tc_zero_mul a
  mul_assoc := tc_mul_assoc
  one_mul := tc_one_mul
  mul_one a := by rw [tc_mul_comm]; exact tc_one_mul a
  mul_comm := tc_mul_comm

theorem mk_tpow {n : J → ℕ} (T : Tensor K n) (N : ℕ) :
    (tmk (tpow T N) : TClass K J) = tmk T ^ N := by
  induction N with
  | zero => rw [pow_zero]; rfl
  | succ N ih => rw [pow_succ, ← ih]; rfl

/-- 自然数の埋め込みは全員が共有する対角テンソル `diag K univ q`。 -/
theorem natCast_eq_diag (q : ℕ) : ((q : ℕ) : TClass K J) = tmk (diag K Finset.univ q) := by
  induction q with
  | zero =>
    rw [Nat.cast_zero]
    exact (mk_eq_zero_of _ (fun i => (diag_univ_zero i).elim)).symm
  | succ q ih =>
    rw [Nat.cast_succ, ih, one_def, mk_add]
    exact mk_eq_of (diag_univ_succ_restricts q) (restricts_diag_univ_succ q)

/-! ### 順序 -/

/-- 制限から誘導した類の上の関係。 -/
def TLe : TClass K J → TClass K J → Prop :=
  Quotient.lift₂ (fun a b : Idx K J => Restricts a.2 b.2) (fun _ _ _ _ ha hb =>
    propext ⟨fun h => restricts_trans ha.2 (restricts_trans h hb.1),
      fun h => restricts_trans ha.1 (restricts_trans h hb.2)⟩)

theorem tle_mk {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    TLe (tmk T : TClass K J) (tmk S) ↔ Restricts T S := Iff.rfl

theorem tle_refl (a : TClass K J) : TLe a a := Quotient.inductionOn a fun a => restricts_refl a.2

theorem tle_trans {a b c : TClass K J} : TLe a b → TLe b c → TLe a c :=
  Quotient.inductionOn₃ a b c fun _ _ _ h1 h2 => restricts_trans h1 h2

theorem tle_add_right {a b : TClass K J} (c : TClass K J) : TLe a b → TLe (a + c) (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ c h => restricts_dsum h (restricts_refl c.2)

theorem tle_mul_right {a b : TClass K J} (c : TClass K J) : TLe a b → TLe (a * c) (b * c) :=
  Quotient.inductionOn₃ a b c fun _ _ c h => Restricts.tprod h (restricts_refl c.2)

theorem tle_add_left {a b : TClass K J} (c : TClass K J) (h : TLe a b) : TLe (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]; exact tle_add_right c h

theorem zero_tle (a : TClass K J) : TLe 0 a :=
  Quotient.inductionOn a fun _ => restricts_of_zero _ _ (fun _ => rfl)

/-! ### スペクトル点からの準同型 -/

/-- 土台のスペクトル点から作る類の上の半環準同型。 -/
noncomputable def SpectralPoint.toHom (P : SpectralPoint K J) : TClass K J →+* ℝ where
  toFun := Quotient.lift (fun a : Idx K J => P.F a.2)
    (fun _ _ h => le_antisymm (P.mono _ _ h.1) (P.mono _ _ h.2))
  map_one' := P.unit
  map_mul' a b := Quotient.inductionOn₂ a b fun a b => P.mul a.2 b.2
  map_zero' := P.zero _
  map_add' a b := Quotient.inductionOn₂ a b fun a b => P.add a.2 b.2

theorem SpectralPoint.toHom_mk (P : SpectralPoint K J) {n : J → ℕ} (T : Tensor K n) :
    P.toHom (tmk T) = P.F T := rfl

theorem SpectralPoint.toHom_mono (P : SpectralPoint K J) {a b : TClass K J} :
    TLe a b → P.toHom a ≤ P.toHom b :=
  Quotient.inductionOn₂ a b fun a b h => P.mono a.2 b.2 h

theorem natCast_tle_iff (m n : ℕ) : TLe ((m : ℕ) : TClass K J) ((n : ℕ) : TClass K J) ↔ m ≤ n := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne J
    have := (cutRankPoint K {a} ⟨a, by simp⟩ ⟨b, by simp [Ne.symm hab]⟩).toHom_mono h
    rw [map_natCast, map_natCast] at this
    exact_mod_cast this
  · intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add]
    have := tle_add_left ((m : ℕ) : TClass K J) (zero_tle ((k : ℕ) : TClass K J))
    rwa [add_zero] at this

/-- 零でないテンソルは単位テンソルを制限に持つ。 -/
theorem unit_restricts_of_ne {n : J → ℕ} (T : Tensor K n) (i₀ : ∀ j, Fin (n j)) (h : T i₀ ≠ 0) :
    Restricts (unitT K) T :=
  restricts_trans (unit_restricts_of_entry ((T i₀)⁻¹ • T) i₀ (by simp [h]))
    (smul_restricts T _)

theorem mk_sum_tle {ι : Type*} (s : Finset ι) {n : J → ℕ} (f : ι → Tensor K n)
    (hf : ∀ x ∈ s, Restricts (f x) (unitT K)) :
    TLe (tmk (∑ x ∈ s, f x) : TClass K J) ((s.card : ℕ) : TClass K J) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
      mk_eq_zero_of (0 : Tensor K n) (fun _ => rfl)]
    exact tle_refl _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    refine tle_trans (show TLe _ (tmk (f a) + tmk (∑ x ∈ s, f x)) from
      restricts_add_dsum (f a) (∑ x ∈ s, f x)) ?_
    rw [add_comm (((s.card : ℕ) : TClass K J))]
    exact tle_trans (tle_add_right _
        (show TLe (tmk (f a)) (tmk (unitT K)) from hf a (Finset.mem_insert_self a s)))
      (tle_add_left _ (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

/-- どのテンソルも成分の個数以下（成分ごとに分けて単位テンソルの直和で押さえる）。 -/
theorem mk_tle_card {n : J → ℕ} (T : Tensor K n) :
    TLe (tmk T : TClass K J) ((Fintype.card (∀ j, Fin (n j)) : ℕ) : TClass K J) := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  have h := mk_sum_tle (K := K) (J := J) Finset.univ (fun x => pointT T x)
    (fun x _ => rankOne_restricts_unit j₀ (T x) (fun j a => if a = x j then 1 else 0))
  rwa [sum_pointT, Finset.card_univ] at h

theorem ne_zero_iff_exists {n : J → ℕ} (T : Tensor K n) :
    (tmk T : TClass K J) ≠ 0 → ∃ i, T i ≠ 0 := by
  intro h
  by_contra hc
  push Not at hc
  exact h (mk_eq_zero_of T hc)

/-! ### Strassen 前順序 -/

variable (K J) in
/-- 制限から誘導した Strassen 前順序。 -/
noncomputable def strassen : StrassenPreorder (TClass K J) :=
  StrassenPreorder.ofUnitBounds TLe tle_refl tle_trans natCast_tle_iff
    (fun c h => tle_add_right c h) (fun c h => tle_mul_right c h)
    (fun a ha => by
      induction a using Quotient.inductionOn with
      | h a =>
        obtain ⟨i₀, hi₀⟩ := ne_zero_iff_exists a.2 ha
        exact ⟨_, unit_restricts_of_ne a.2 i₀ hi₀, mk_tle_card a.2⟩)

theorem strassen_le_mk {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    (strassen K J).le (tmk T) (tmk S) ↔ Restricts T S := Iff.rfl

/-- 自然数の埋め込みが順序を保ち反映すること（テンソルの言葉）：
`diag K univ m` が `diag K univ n` の制限 ⇔ `m ≤ n`。 -/
theorem diag_univ_restricts_iff (m n : ℕ) :
    Restricts (diag K (Finset.univ : Finset J) m) (diag K Finset.univ n) ↔ m ≤ n := by
  rw [← natCast_tle_iff (K := K) (J := J), natCast_eq_diag, natCast_eq_diag]
  exact Iff.rfl

/-! ### スペクトルの同一視 -/

theorem SpectralPoint.toHom_mem (P : SpectralPoint K J) :
    P.toHom ∈ (strassen K J).spectralPoints := fun _ _ h => P.toHom_mono h

/-- 単調な半環準同型から作る土台のスペクトル点。 -/
noncomputable def ofHom (φ : TClass K J →+* ℝ) (hφ : φ ∈ (strassen K J).spectralPoints) :
    SpectralPoint K J where
  F T := φ (tmk T)
  nonneg T := (strassen K J).spectralPoints_nonneg hφ _
  mono T' T h := hφ _ _ h
  mul T S := map_mul φ (tmk T) (tmk S)
  add T S := map_add φ (tmk T) (tmk S)
  unit := map_one φ
  zero n := by rw [mk_eq_zero_of (0 : Tensor K n) (fun _ => rfl)]; exact map_zero φ

theorem ofHom_F (φ : TClass K J →+* ℝ) (hφ : φ ∈ (strassen K J).spectralPoints)
    {n : J → ℕ} (T : Tensor K n) : (ofHom φ hφ).F T = φ (tmk T) := rfl

/-- 抽象のスペクトル（単調な半環準同型）と土台のスペクトル点の 1 対 1 対応。 -/
noncomputable def spectralEquiv : (strassen K J).spectralPoints ≃ SpectralPoint K J where
  toFun φ := ofHom φ.1 φ.2
  invFun P := ⟨P.toHom, P.toHom_mem⟩
  left_inv φ := by
    apply Subtype.ext
    apply RingHom.ext
    intro a
    induction a using Quotient.inductionOn with
    | h a => rfl
  right_inv P := by cases P; rfl

theorem spectralEquiv_apply (φ : (strassen K J).spectralPoints) {n : J → ℕ} (T : Tensor K n) :
    (spectralEquiv φ).F T = φ.1 (tmk T) := rfl

theorem spectralEquiv_symm_apply (P : SpectralPoint K J) {n : J → ℕ} (T : Tensor K n) :
    (spectralEquiv.symm P).1 (tmk T) = P.F T := rfl

/-! ### テンソルの双対定理 -/

/-- 漸近制限：`T` の `N` 乗が、`S` の `N` 乗と大きさ `x N = 2^{o(N)}` の対角テンソルの積の制限。 -/
def AsympRestricts {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) : Prop :=
  ∃ x : ℕ → ℕ, StrassenPreorder.Subexp x ∧
    ∀ N, Restricts (tpow T N) (tprod (diag K (Finset.univ : Finset J) (x N)) (tpow S N))

theorem asympRestricts_iff_asympLe {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    AsympRestricts T S ↔ (strassen K J).AsympLe (tmk T) (tmk S) := by
  have key : ∀ (x : ℕ → ℕ) (N : ℕ), (strassen K J).le (tmk T ^ N) (((x N : ℕ) : TClass K J) * tmk S ^ N)
      ↔ Restricts (tpow T N) (tprod (diag K (Finset.univ : Finset J) (x N)) (tpow S N)) := by
    intro x N
    rw [← mk_tpow, ← mk_tpow, natCast_eq_diag, mk_mul]
    exact Iff.rfl
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, fun N => (key x N).2 (h N)⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, fun N => (key x N).1 (h N)⟩

/-- テンソルの Strassen 双対定理：漸近制限 ⇔ すべてのスペクトル点で `F T ≤ F S`。 -/
theorem asymp_restricts_iff {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    AsympRestricts T S ↔ ∀ P : SpectralPoint K J, P.F T ≤ P.F S := by
  rw [asympRestricts_iff_asympLe, StrassenPreorder.asympLe_iff]
  constructor
  · intro h P
    exact h _ P.toHom_mem
  · intro h φ hφ
    exact h (ofHom φ hφ)

end Ops

end TensorSemiring


/-! ## 追記：1 者を足す延長（prices.tex 281–312 行 Theorem "Exact extension" (1) の端点の場合）

原典（prices.tex）:
* 283–287 行：新しい者 `p`、`ι` は古いテンソルに `p` で自明な脚を付ける埋め込み、
  `F'` が `F` を延長するとは古いテンソルすべてで `F'(ι T) = F(T)`。
* 289–295 行 (1)：`a ≠ b` と `λ_a + λ_b = d_F(a,b)`（`λ ≥ 0`）に対し、延長 `F'` で
  `d_{F'}(a,p) = λ_a`、`d_{F'}(p,b) = λ_b` となるものがある。
* 313–392 行：証明（生成元と目標値 `f`、`p` での縮約の上界、Lemma "Strict spectral comparison"
  による同時達成）。
* 73 行：「距離 0 の場所は同一視できる」。

ここで形式化したもの:
* `merge x T'`：新しい者 `none` の脚を古い者 `x` の脚に束ねたテンソル（係数の配列は同じ）。
* `mergePoint P x`：`T' ↦ P(merge x T')` は `Option J` 上の spectral point（新規の構成）。
* `mergePoint_extends`：これは `P` の延長（`Extends`）。`exists_extends`：延長はいつも在る。
* `mergePoint_d_*`：新しい点は `x` と距離 0、他の `y` とは `P.d x y`。
* `exact_extension_endpoint`：原典 (1) の `t = 0`（`λ_a = 0`）と `t = 1`（`λ_b = 0`）の場合。

原典にない限定・届いていない部分（備考）:
* 新しい者の型を `Option J`（新しい者は `none`）に固定した。
* `0 < t < 1` の場合（原典 (1) の一般の分割）は形式化していない。原典の証明（313–392 行）は、
  `p` での縮約の上界（323–331 行）、`C_m` の評価（333–346 行）、有限個の生成元への
  コンパクト性と Lemma "Strict spectral comparison" の適用（353–392 行）を要し、ここでは扱わない。
* 依頼の道（`TClass K J → TClass K (Option J)` を半環の準同型として延長定理を使う）は、
  `ι` が直和を保たない（`ι(T ⊕ S)` と `ι T ⊕ ι S` は新しい者の脚の次元が 1 と 2 で異なり、
  類として一致しない。TensorExtend.lean の `restrict_not_additive` 参照）ので取らなかった。
-/

section MergeExtend

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]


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

/-! ### 延長であること -/

def embedIdxEquiv (x : J) (n : J → ℕ) (j : J) : Fin (mshape x (extShape n) j) ≃ Fin (n j) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _)
    (finCongr (by simp [diagShape, extShape] : diagShape {x} (extShape n none) j = 1))).trans
      (Equiv.prodUnique (Fin (n j)) (Fin 1)))

theorem mergePoint_extends (P : SpectralPoint K J) (x : J) : Extends (mergePoint P x) P := by
  intro n T
  exact F_eq_of_equiv' P (merge x (embed T)) T (embedIdxEquiv x n) (fun i => by
    rfl)

/-- 延長はいつも在る（原典 (1) の距離の条件なしの部分）。 -/
theorem exists_extends (P : SpectralPoint K J) : ∃ P' : SpectralPoint K (Option J), Extends P' P := by
  obtain ⟨x⟩ := P.nonempty_J
  exact ⟨mergePoint P x, mergePoint_extends P x⟩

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

/-- 原典 Theorem "Exact extension" (1)（prices.tex 293–295 行）の端点の場合：
`λ_a = t · d(a,b)`、`λ_b = (1 - t) · d(a,b)` と書いて `t = 0` または `t = 1`。
`0 < t < 1` は形式化していない（節の冒頭の備考）。 -/
theorem exact_extension_endpoint (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ}
    (ht : t = 0 ∨ t = 1) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y := by
  rcases ht with rfl | rfl
  · exact ⟨mergePoint P x, mergePoint_extends P x,
      by rw [mergePoint_d_new_self]; ring, by rw [mergePoint_d_new_other P hxy]; ring⟩
  · refine ⟨mergePoint P y, mergePoint_extends P y, ?_, ?_⟩
    · rw [mergePoint_d_other_new P (Ne.symm hxy), d_comm' P y x]; ring
    · rw [mergePoint_d_self_new]; ring

end MergeExtend


/-! ## 追記：Theorem "Exact extension" (1) の一般の場合（prices.tex 289–295 行、証明 313–392 行）

計画 PLAN_EXTENSION.md の E1–E12。
* 抽象側（E1–E4）：`exists_finite_gap`（コンパクト性で有限個の生成元と一様な幅 `δ`）、
  `exists_spectral_matching`（定理 A：生成元のモノイド `Γ`、値 `val`、目標 `f`、部分モノイド `B`
  に対し、仮定 H から目標値を同時に達成するスペクトル点が在る）。
* テンソル側（E5–E8）：`restricts_dsum_split`（直和の制限の分解）、`UpB`（上界、`x` か `y` への
  合流 `mergePoint` から）、`LowB`（下界、`wire_join` と全員の対角の埋め込みから）、`ext_hH`（仮定 H）。
* 組み立て（E9–E12）：`exact_extension`。

原典にない限定（備考）：新しい者の型を `Option J`（新しい者は `none`）に固定した。
計画との違い：定理 A の窓は計画 E3 の `8s/4s` ではなく天井関数で取った。計画の `T = 0` の場合分けは
仮定 `hz`（目標 0 なら値 0）で置き換えた。計画にない補題として `ι(diag univ L) ≤ diag univ L`
（`embed_diag_univ_restricts`）が要った。
-/

namespace Duality.StrassenPreorder

variable {R : Type*} [CommSemiring R] (P : StrassenPreorder R)

/-- 一致するスペクトル点が無ければ、有限個の生成元と一様な幅 `δ` で、どのスペクトル点もどれかの
生成元で目標から `1 + δ` 倍以上ずれる（`isCompact_specSet` による）。 -/
theorem exists_finite_gap {Γ : Type*} (val : Γ → R) (f : Γ → ℝ) (hf0 : ∀ γ, 0 ≤ f γ)
    (hz : ∀ γ, f γ = 0 → val γ = 0)
    (hne : ∀ φ ∈ P.spectralPoints, ∃ γ, φ (val γ) ≠ f γ) :
    ∃ (t : Finset Γ) (δ : ℝ), 0 < δ ∧ (∀ γ ∈ t, 0 < f γ) ∧
      ∀ φ ∈ P.spectralPoints, ∃ γ ∈ t,
        (1 + δ) * f γ < φ (val γ) ∨ (1 + δ) * φ (val γ) < f γ := by
  classical
  let U : Γ × ℕ → Set (R → ℝ) := fun p =>
    {h | (1 + 1 / ((p.2 : ℝ) + 1)) * f p.1 < h (val p.1) ∨
      (1 + 1 / ((p.2 : ℝ) + 1)) * h (val p.1) < f p.1}
  have hU : ∀ p, IsOpen (U p) := fun p =>
    (isOpen_lt continuous_const (continuous_apply _)).union
      (isOpen_lt (continuous_const.mul (continuous_apply _)) continuous_const)
  have hcov : P.specSet ⊆ ⋃ p, U p := by
    intro h hh
    obtain ⟨φ, hφ, rfl⟩ := (P.mem_specSet_iff h).1 hh
    obtain ⟨γ, hγ⟩ := hne φ hφ
    have h0 := P.spectralPoints_nonneg hφ (val γ)
    rcases lt_or_gt_of_ne hγ with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt
        (show 0 < (f γ - φ (val γ)) / (φ (val γ) + 1) from div_pos (by linarith) (by linarith))
      refine Set.mem_iUnion.2 ⟨(γ, k), Or.inr ?_⟩
      show (1 + 1 / ((k : ℝ) + 1)) * φ (val γ) < f γ
      have h1 : 1 / ((k : ℝ) + 1) * φ (val γ) ≤
          (f γ - φ (val γ)) / (φ (val γ) + 1) * φ (val γ) :=
        mul_le_mul_of_nonneg_right hk.le h0
      have h2 : (f γ - φ (val γ)) / (φ (val γ) + 1) * φ (val γ) < f γ - φ (val γ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
    · have hfpos : 0 < f γ := by
        rcases (hf0 γ).lt_or_eq with h | h
        · exact h
        · exfalso
          rw [hz γ h.symm, map_zero, ← h] at hgt
          exact lt_irrefl _ hgt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hgt) hfpos)
      refine Set.mem_iUnion.2 ⟨(γ, k), Or.inl ?_⟩
      show (1 + 1 / ((k : ℝ) + 1)) * f γ < φ (val γ)
      rw [lt_div_iff₀ hfpos] at hk
      nlinarith
  obtain ⟨t, ht⟩ := P.isCompact_specSet.elim_finite_subcover U hU hcov
  refine ⟨(t.image Prod.fst).filter (fun γ => 0 < f γ), 1 / (((t.sup Prod.snd : ℕ) : ℝ) + 1),
    by positivity, fun γ hγ => (Finset.mem_filter.1 hγ).2, ?_⟩
  intro φ hφ
  have hmem : (φ : R → ℝ) ∈ P.specSet := (P.mem_specSet_iff _).2 ⟨φ, hφ, rfl⟩
  obtain ⟨p, hp, hpU⟩ := Set.mem_iUnion₂.1 (ht hmem)
  have hk : 1 / (((t.sup Prod.snd : ℕ) : ℝ) + 1) ≤ 1 / ((p.2 : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : p.2 ≤ t.sup Prod.snd := Finset.le_sup (f := Prod.snd) hp
    exact_mod_cast Nat.add_le_add_right this 1
  have h0 := P.spectralPoints_nonneg hφ (val p.1)
  simp only [U, Set.mem_setOf_eq] at hpU
  have hfpos : 0 < f p.1 := by
    rcases (hf0 p.1).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [hz p.1 h.symm, map_zero, ← h] at hpU
      rcases hpU with h1 | h1 <;> simp at h1
  refine ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hp, hfpos⟩, ?_⟩
  rcases hpU with h1 | h1
  · left; nlinarith [mul_le_mul_of_nonneg_right hk hfpos.le]
  · right; nlinarith [mul_le_mul_of_nonneg_right hk h0]

/-- 定理 A（計画 §1.3）：仮定 H（`B` の元 `γ` について、`L·val γ` が `val` の像の和に漸近的に
制限されるなら、目標値でも同じ不等式）の下で、すべての生成元で目標値を取るスペクトル点が在る。 -/
theorem exists_spectral_matching {Γ : Type*} [CommMonoid Γ] (val : Γ →* R) (f : Γ →* ℝ)
    (B : Submonoid Γ) (hf0 : ∀ γ, 0 ≤ f γ) (hz : ∀ γ, f γ = 0 → val γ = 0)
    (hcof : ∀ γ, ∃ γ', 0 < f γ' ∧ γ * γ' ∈ B)
    (hH : ∀ γ ∈ B, ∀ (L : ℕ) (m : MonoidAlgebra ℕ Γ),
      P.AsympLe ((L : R) * val γ) (MonoidAlgebra.lift ℕ R Γ val m) →
        (L : ℝ) * f γ ≤ MonoidAlgebra.lift ℕ ℝ Γ f m) :
    ∃ φ ∈ P.spectralPoints, ∀ γ, φ (val γ) = f γ := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨t, δ, hδ, htpos, hgap⟩ := P.exists_finite_gap val f hf0 hz hne
  obtain ⟨γ', hγ'pos, hγ'B⟩ := hcof (∏ g ∈ t, g)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (4 * (t.card : ℝ) + 1) (by linarith : (1 : ℝ) < 1 + δ)
  set q : ℝ := (1 + δ) ^ e with hq
  have hq0 : 0 < q := by positivity
  set M : Γ := ((∏ g ∈ t, g) * γ') ^ e with hM
  have hMB : M ∈ B := B.pow_mem hγ'B e
  set Mp : Γ → Γ := fun g => M * g ^ e with hMp
  set Mm : Γ → Γ := fun g => ((∏ g' ∈ t.erase g, g') * γ') ^ e with hMm
  have hMm1 : ∀ g ∈ t, Mm g * g ^ e = M := by
    intro g hg
    simp only [hMm, hM, ← mul_pow]
    congr 1
    rw [mul_right_comm, Finset.prod_erase_mul _ _ hg]
  have hfM : 0 < f M := by
    rw [hM, map_pow, map_mul, map_prod]
    exact pow_pos (mul_pos (Finset.prod_pos htpos) hγ'pos) e
  have hfMp : ∀ g ∈ t, 0 < f (Mp g) := fun g hg => by
    simp only [hMp, map_mul, map_pow]; exact mul_pos hfM (pow_pos (htpos g hg) e)
  have hfMm : ∀ g ∈ t, 0 < f (Mm g) := fun g hg => by
    simp only [hMm, map_mul, map_pow, map_prod]
    exact pow_pos (mul_pos (Finset.prod_pos fun g' hg' => htpos g' (Finset.mem_of_mem_erase hg'))
      hγ'pos) e
  set S : ℝ := ∑ g ∈ t, (f (Mp g) + f (Mm g)) with hS
  set L : ℕ := ⌈2 * S / f M⌉₊ + 1 with hL
  have hLgt : 2 * S < L * f M := by
    have h1 : 2 * S / f M < L := by
      rw [hL]; push_cast; exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
    rwa [div_lt_iff₀ hfM] at h1
  set cc : Γ → ℕ := fun v => ⌈(L : ℝ) * f M / (q * f v)⌉₊ with hcc
  -- 片側：φ の不等式
  have hkey : ∀ v, 0 < f v → ∀ φ ∈ P.spectralPoints,
      φ (val M) * q * f v ≤ φ (val v) * f M → (L : ℝ) * φ (val M) ≤ cc v * φ (val v) := by
    intro v hv φ hφ h
    have h0 := P.spectralPoints_nonneg hφ (val v)
    have hc : (L : ℝ) * f M / (q * f v) ≤ cc v := Nat.le_ceil _
    calc (L : ℝ) * φ (val M) ≤ (L : ℝ) * f M / (q * f v) * φ (val v) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hq0 hv)]
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left h hL0]
      _ ≤ cc v * φ (val v) := mul_le_mul_of_nonneg_right hc h0
  -- f の側
  have hfside : ∀ v, 0 < f v → (cc v : ℝ) * f v ≤ (L : ℝ) * f M / q + f v := by
    intro v hv
    have hc : (cc v : ℝ) < (L : ℝ) * f M / (q * f v) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    calc (cc v : ℝ) * f v ≤ ((L : ℝ) * f M / (q * f v) + 1) * f v :=
          mul_le_mul_of_nonneg_right hc.le hv.le
      _ = (L : ℝ) * f M / q + f v := by
          rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hv.ne']
  set m : MonoidAlgebra ℕ Γ := ∑ g ∈ t, (MonoidAlgebra.single (Mp g) (cc (Mp g)) +
    MonoidAlgebra.single (Mm g) (cc (Mm g))) with hm
  have hliftR : MonoidAlgebra.lift ℕ R Γ val m =
      ∑ g ∈ t, (cc (Mp g) • val (Mp g) + cc (Mm g) • val (Mm g)) := by
    simp [hm, map_sum, MonoidAlgebra.lift_single]
  have hliftF : MonoidAlgebra.lift ℕ ℝ Γ f m =
      ∑ g ∈ t, (cc (Mp g) • f (Mp g) + cc (Mm g) • f (Mm g)) := by
    simp [hm, map_sum, MonoidAlgebra.lift_single]
  have hasymp : P.AsympLe ((L : R) * val M) (MonoidAlgebra.lift ℕ R Γ val m) := by
    rw [P.asympLe_iff]
    intro φ hφ
    rw [hliftR, map_sum, map_mul, map_natCast]
    simp only [map_add, nsmul_eq_mul, map_mul, map_natCast]
    have hnn : ∀ g ∈ t, 0 ≤ (cc (Mp g) : ℝ) * φ (val (Mp g)) + (cc (Mm g) : ℝ) * φ (val (Mm g)) :=
      fun g _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (P.spectralPoints_nonneg hφ _))
        (mul_nonneg (Nat.cast_nonneg _) (P.spectralPoints_nonneg hφ _))
    obtain ⟨g, hg, hcase⟩ := hgap φ hφ
    refine _root_.le_trans ?_ (Finset.single_le_sum hnn hg)
    have hφg := P.spectralPoints_nonneg hφ (val g)
    have hφM := P.spectralPoints_nonneg hφ (val M)
    have hfg := htpos g hg
    rcases hcase with h | h
    · have hpow : q * f g ^ e ≤ φ (val g) ^ e := by
        rw [hq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h.le e
      have hk := hkey (Mp g) (hfMp g hg) φ hφ (by
        simp only [hMp, map_mul, map_pow]
        nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hφM hfM.le)])
      linarith [mul_nonneg (Nat.cast_nonneg (cc (Mm g))) (P.spectralPoints_nonneg hφ (val (Mm g)))]
    · have hpow : q * φ (val g) ^ e ≤ f g ^ e := by
        rw [hq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h.le e
      have hMeq : φ (val M) = φ (val (Mm g)) * φ (val g) ^ e := by
        rw [← hMm1 g hg]; simp only [map_mul, map_pow]
      have hfeq : f M = f (Mm g) * f g ^ e := by
        rw [← hMm1 g hg]; simp only [map_mul, map_pow]
      have hφMm := P.spectralPoints_nonneg hφ (val (Mm g))
      have hk := hkey (Mm g) (hfMm g hg) φ hφ (by
        rw [hMeq, hfeq]
        nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hφMm (hfMm g hg).le)])
      linarith [mul_nonneg (Nat.cast_nonneg (cc (Mp g))) (P.spectralPoints_nonneg hφ (val (Mp g)))]
  have h1 := hH M hMB L m hasymp
  rw [hliftF] at h1
  simp only [nsmul_eq_mul] at h1
  have h2 : ∑ g ∈ t, ((cc (Mp g) : ℝ) * f (Mp g) + (cc (Mm g) : ℝ) * f (Mm g)) ≤
      ∑ g ∈ t, (2 * ((L : ℝ) * f M / q) + (f (Mp g) + f (Mm g))) :=
    Finset.sum_le_sum fun g hg => by
      have := hfside (Mp g) (hfMp g hg)
      have := hfside (Mm g) (hfMm g hg)
      linarith
  rw [Finset.sum_add_distrib (s := t) (f := fun _ => 2 * ((L : ℝ) * f M / q)), Finset.sum_const, nsmul_eq_mul, ← hS] at h2
  have h3 : (t.card : ℝ) * (2 * ((L : ℝ) * f M / q)) ≤ (L : ℝ) * f M / 2 := by
    have e1 : (t.card : ℝ) * (2 * ((L : ℝ) * f M / q)) = 2 * t.card * ((L : ℝ) * f M) / q := by
      ring
    rw [e1, div_le_div_iff₀ hq0 two_pos]
    have hLM : 0 ≤ (L : ℝ) * f M := mul_nonneg (Nat.cast_nonneg _) hfM.le
    nlinarith [mul_le_mul_of_nonneg_left he.le hLM]
  linarith

end Duality.StrassenPreorder


section ExactExtension

open Duality Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-! ### 新規：直和の制限の分解・`ι` の逆向き・対角の埋め込み -/

/-- 直和の制限は、各成分の制限の和に分かれる（計画 E6）。 -/
theorem restricts_dsum_split [Nonempty J] {n' n m : J → ℕ} {Z : Tensor K n'} {X₁ : Tensor K n}
    {X₂ : Tensor K m} (h : Restricts Z (dsum X₁ X₂)) :
    ∃ Z₁ Z₂ : Tensor K n', Z = Z₁ + Z₂ ∧ Restricts Z₁ X₁ ∧ Restricts Z₂ X₂ := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun i' => ∑ k, (∏ j, A j (i' j) (Fin.castAdd (m j) (k j))) * X₁ k,
    fun i' => ∑ k, (∏ j, A j (i' j) (Fin.natAdd (n j) (k j))) * X₂ k, ?_,
    ⟨fun j x k => A j x (Fin.castAdd (m j) k), fun _ => rfl⟩,
    ⟨fun j x k => A j x (Fin.natAdd (n j) k), fun _ => rfl⟩⟩
  funext i'
  rw [hA, dsum_eq_pad]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_padL X₁ _) (sum_padR X₂ _)

/-- `ι` の逆向き（新しい者の脚は `Fin 1` なので添字を戻すだけ）。 -/
def unembed {n : J → ℕ} (Z : Tensor K (extShape n)) : Tensor K n := fun i => Z ((optEquiv n).symm i)

theorem embed_unembed {n : J → ℕ} (Z : Tensor K (extShape n)) : embed (unembed Z) = Z := by
  funext i
  show Z ((optEquiv n).symm (optEquiv n i)) = Z i
  rw [Equiv.symm_apply_apply]

theorem unembed_embed {n : J → ℕ} (Y : Tensor K n) : unembed (embed Y) = Y := rfl

theorem unembed_add {n : J → ℕ} (Z₁ Z₂ : Tensor K (extShape n)) :
    unembed (Z₁ + Z₂) = unembed Z₁ + unembed Z₂ := rfl

/-- 全員の対角は `ι` の下で全員（新しい者を含む）の対角の制限。 -/
theorem embed_diag_univ_restricts [Nonempty J] (L : ℕ) :
    Restricts (embed (diag K (univ : Finset J) L)) (diag K (univ : Finset (Option J)) L) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hsh : ∀ j, extShape (diagShape (univ : Finset J) L) (some j) =
      diagShape (univ : Finset (Option J)) L (some j) := fun j => by simp [extShape, diagShape]
  refine ⟨fun o => match o with
    | none => fun _ _ => 1
    | some j => fun a b => if b = Fin.cast (hsh j) a then 1 else 0, fun i' => ?_⟩
  rw [contract_of_sum (diag K (univ : Finset (Option J)) L) (range L)
    (fun s j k => dker (K := K) (univ : Finset (Option J)) s j k)
    (diag_eq_sum ⟨none, mem_univ _⟩ le_rfl)]
  simp only [embed]
  rw [diag_eq_sum ⟨j₀, mem_univ _⟩ le_rfl]
  refine sum_congr rfl fun s hs => ?_
  have hsL := mem_range.1 hs
  rw [Fintype.prod_option]
  have h1 : ∑ k : Fin (diagShape (univ : Finset (Option J)) L none),
      dker (K := K) (univ : Finset (Option J)) s none k = 1 := by
    have hs' : s < diagShape (univ : Finset (Option J)) L none := by simp [diagShape]; omega
    rw [Fintype.sum_eq_single ⟨s, hs'⟩]
    · simp [dker]
    · intro k hk
      have : (k : ℕ) ≠ s := fun h => hk (Fin.ext h)
      simp [dker, this]
  simp only [one_mul, h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Fintype.prod_congr _ _ fun j => ?_
  simp [dker]

section Ops

variable [Nontrivial J]

/-- `ι` を類の上の乗法的な写像にしたもの（積と単位は保つ。直和は保たない）。 -/
noncomputable def embedHom : TClass K J →* TClass K (Option J) where
  toFun := Quotient.map (fun a : Idx K J => (⟨_, embed a.2⟩ : Idx K (Option J)))
    (fun _ _ h => ⟨Restricts.embed h.1, Restricts.embed h.2⟩)
  map_one' := mk_eq_of embed_unit_restricts unit_embed_restricts
  map_mul' a b := Quotient.inductionOn₂ a b fun a b =>
    mk_eq_of (embed_tprod_restricts a.2 b.2) (tprod_embed_restricts a.2 b.2)

theorem embedHom_mk {n : J → ℕ} (T : Tensor K n) :
    (embedHom (tmk T : TClass K J)) = tmk (embed T) := rfl

variable (K) in
/-- 生成元の値（原典の生成元：古いテンソルの `ι`、新しい線 `x—p`、`p—y`）。 -/
noncomputable def extVal (x y : J) :
    TClass K J × Multiplicative ℕ × Multiplicative ℕ →* TClass K (Option J) where
  toFun γ := embedHom γ.1 * tmk (wire K (some x) none 2) ^ (Multiplicative.toAdd γ.2.1) *
    tmk (wire K none (some y) 2) ^ (Multiplicative.toAdd γ.2.2)
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, pow_add]
    ring

/-- 目標値（`D = P(wire x y 2)`、新しい線の値は `D^t` と `D^(1-t)`）。 -/
noncomputable def extF (P : SpectralPoint K J) (x y : J) (t : ℝ) :
    TClass K J × Multiplicative ℕ × Multiplicative ℕ →* ℝ where
  toFun γ := P.toHom γ.1 * (P.F (wire K x y 2) ^ t) ^ (Multiplicative.toAdd γ.2.1) *
    (P.F (wire K x y 2) ^ (1 - t)) ^ (Multiplicative.toAdd γ.2.2)
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, pow_add]
    ring

theorem extVal_apply (x y : J) (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) :
    extVal K x y γ = embedHom γ.1 * tmk (wire K (some x) none 2) ^ (Multiplicative.toAdd γ.2.1) *
      tmk (wire K none (some y) 2) ^ (Multiplicative.toAdd γ.2.2) := rfl

theorem extF_apply (P : SpectralPoint K J) (x y : J) (t : ℝ)
    (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) :
    extF P x y t γ = P.toHom γ.1 * (P.F (wire K x y 2) ^ t) ^ (Multiplicative.toAdd γ.2.1) *
      (P.F (wire K x y 2) ^ (1 - t)) ^ (Multiplicative.toAdd γ.2.2) := rfl

/-- 線の数が等しい生成元の部分モノイド（原典の `M`、`x—p` と `p—y` が同数）。 -/
def balanced : Submonoid (TClass K J × Multiplicative ℕ × Multiplicative ℕ) where
  carrier := {γ | γ.2.1 = γ.2.2}
  mul_mem' {a b} ha hb := by
    show a.2.1 * b.2.1 = a.2.2 * b.2.2
    rw [show a.2.1 = a.2.2 from ha, show b.2.1 = b.2.2 from hb]
  one_mem' := rfl

theorem rpow_split {D : ℝ} (hD : 1 ≤ D) (t : ℝ) (u v : ℕ) :
    (D ^ t) ^ u * (D ^ (1 - t)) ^ v = D ^ (t * u + (1 - t) * v) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]

/-! ### 上界：`ι Y ≤ a` なら `P(Y) ≤ c` -/

/-- `ι Y` が `a` の制限なら `P(Y) ≤ c`。 -/
def UpB (P : SpectralPoint K J) (a : TClass K (Option J)) (c : ℝ) : Prop :=
  ∀ (n : J → ℕ) (Y : Tensor K n), TLe (tmk (embed Y)) a → P.F Y ≤ c

theorem upB_of_extends {P : SpectralPoint K J} {Q : SpectralPoint K (Option J)} (hQ : Extends Q P)
    (a : TClass K (Option J)) : UpB P a (Q.toHom a) := fun _ Y h => by
  rw [← hQ Y]; exact Q.toHom_mono h

theorem UpB.mono {P : SpectralPoint K J} {a : TClass K (Option J)} {c d : ℝ} (h : UpB P a c)
    (hcd : c ≤ d) : UpB P a d := fun n Y hY => (h n Y hY).trans hcd

theorem UpB.add {P : SpectralPoint K J} {a b : TClass K (Option J)} {c d : ℝ} (ha : UpB P a c)
    (hb : UpB P b d) : UpB P (a + b) (c + d) := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      intro n Y h
      have h' : Restricts (embed Y) (dsum a.2 b.2) := h
      obtain ⟨Z₁, Z₂, hZ, h₁, h₂⟩ := restricts_dsum_split h'
      have hY : Y = unembed Z₁ + unembed Z₂ := by rw [← unembed_add, ← hZ]; rfl
      rw [hY]
      refine (P.F_add_le _ _).trans (add_le_add (ha n _ ?_) (hb n _ ?_))
      · show Restricts (embed (unembed Z₁)) a.2
        rw [embed_unembed]; exact h₁
      · show Restricts (embed (unembed Z₂)) b.2
        rw [embed_unembed]; exact h₂

theorem upB_zero (P : SpectralPoint K J) : UpB P 0 0 := by
  obtain ⟨x⟩ := P.nonempty_J
  have h := upB_of_extends (mergePoint_extends P x) 0
  rwa [map_zero] at h

theorem UpB.nsmul {P : SpectralPoint K J} {a : TClass K (Option J)} {c : ℝ} (h : UpB P a c)
    (k : ℕ) : UpB P (k • a) (k • c) := by
  induction k with
  | zero => rw [zero_smul, zero_smul]; exact upB_zero P
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem toHom_embedHom {P : SpectralPoint K J} {Q : SpectralPoint K (Option J)} (hQ : Extends Q P)
    (g : TClass K J) : Q.toHom (embedHom g) = P.toHom g := by
  induction g using Quotient.inductionOn with
  | h a => exact hQ a.2

/-- 生成元ごとの上界（計画 §1.3 補題 U：`x` か `y` への合流のどちらか）。 -/
theorem upB_val (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) :
    UpB P (extVal K x y γ) (extF P x y t γ) := by
  set D := P.F (wire K x y 2) with hD
  have hD1 : 1 ≤ D := P.F_wire_ge_one x y one_le_two
  have hA0 : 0 ≤ P.toHom γ.1 := (strassen K J).spectralPoints_nonneg P.toHom_mem _
  have hf : extF P x y t γ = P.toHom γ.1 *
      D ^ (t * (Multiplicative.toAdd γ.2.1 : ℕ) + (1 - t) * (Multiplicative.toAdd γ.2.2 : ℕ)) := by
    rw [extF_apply, ← hD]
    rw [mul_assoc, rpow_split hD1]
  set u : ℕ := Multiplicative.toAdd γ.2.1
  set v : ℕ := Multiplicative.toAdd γ.2.2
  rw [hf]
  by_cases huv : u ≤ v
  · -- `y` に合流：`x—p` が `D`、`p—y` が 1
    have h := upB_of_extends (mergePoint_extends P y) (extVal K x y γ)
    have e1 : (mergePoint P y).toHom (tmk (wire K (some x) none 2)) = D := by
      show P.F (merge y (diag K ({some x, none} : Finset (Option J)) 2)) = D
      rw [Finset.pair_comm, F_merge_diag_other P (Ne.symm hxy) 2, hD]
      unfold wire; rw [Finset.pair_comm]
    have e2 : (mergePoint P y).toHom (tmk (wire K none (some y) 2)) = 1 := by
      show P.F (merge y (diag K ({none, some y} : Finset (Option J)) 2)) = 1
      rw [Finset.pair_comm, F_merge_diag_self P y one_le_two]
    have e3 : (mergePoint P y).toHom (extVal K x y γ) = P.toHom γ.1 * D ^ u := by
      rw [extVal_apply]
      rw [map_mul, map_mul, map_pow, map_pow, e1, e2, one_pow, mul_one,
        toHom_embedHom (mergePoint_extends P y)]
    rw [e3] at h
    refine h.mono (mul_le_mul_of_nonneg_left ?_ hA0)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    nlinarith
  · -- `x` に合流：`x—p` が 1、`p—y` が `D`
    have h := upB_of_extends (mergePoint_extends P x) (extVal K x y γ)
    have e1 : (mergePoint P x).toHom (tmk (wire K (some x) none 2)) = 1 := by
      show P.F (merge x (diag K ({some x, none} : Finset (Option J)) 2)) = 1
      rw [F_merge_diag_self P x one_le_two]
    have e2 : (mergePoint P x).toHom (tmk (wire K none (some y) 2)) = D := by
      show P.F (merge x (diag K ({none, some y} : Finset (Option J)) 2)) = D
      rw [F_merge_diag_other P hxy 2, hD]; rfl
    have e3 : (mergePoint P x).toHom (extVal K x y γ) = P.toHom γ.1 * D ^ v := by
      rw [extVal_apply]
      rw [map_mul, map_mul, map_pow, map_pow, e1, e2, one_pow, mul_one,
        toHom_embedHom (mergePoint_extends P x)]
    rw [e3] at h
    refine h.mono (mul_le_mul_of_nonneg_left ?_ hA0)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
    have : (v : ℝ) ≤ u := by exact_mod_cast (le_of_not_ge huv)
    nlinarith

theorem upB_lift (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (m : MonoidAlgebra ℕ (TClass K J × Multiplicative ℕ × Multiplicative ℕ)) :
    UpB P (MonoidAlgebra.lift ℕ _ _ (extVal K x y) m) (MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m) := by
  induction m using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]; exact upB_zero P
  | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
  | single g k =>
    rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
    exact (upB_val P hxy ht0 ht1 g).nsmul k

/-! ### 下界：`ι Y ≤ a` かつ `c ≤ P(Y)` となる `Y` が在る -/

def LowB (P : SpectralPoint K J) (a : TClass K (Option J)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ (n : J → ℕ) (Y : Tensor K n), TLe (tmk (embed Y)) a ∧ c ≤ P.F Y

theorem LowB.mul {P : SpectralPoint K J} {a b : TClass K (Option J)} {c d : ℝ} (ha : LowB P a c)
    (hb : LowB P b d) : LowB P (a * b) (c * d) := by
  obtain ⟨hc, n, Y, hY, hcY⟩ := ha
  obtain ⟨hd, m, Z, hZ, hdZ⟩ := hb
  refine ⟨mul_nonneg hc hd, _, tprod Y Z, ?_, ?_⟩
  · refine tle_trans (show TLe (tmk (embed (tprod Y Z))) (tmk (embed Y) * tmk (embed Z)) from
      embed_tprod_restricts Y Z) ?_
    refine tle_trans (tle_mul_right _ hY) ?_
    rw [mul_comm a, mul_comm a]
    exact tle_mul_right _ hZ
  · rw [P.mul]; exact mul_le_mul hcY hdZ hd (P.nonneg Y)

theorem lowB_one (P : SpectralPoint K J) : LowB P 1 1 :=
  ⟨zero_le_one, _, unitT K, embed_unit_restricts, P.unit.ge⟩

theorem LowB.pow {P : SpectralPoint K J} {a : TClass K (Option J)} {c : ℝ} (h : LowB P a c)
    (N : ℕ) : LowB P (a ^ N) (c ^ N) := by
  induction N with
  | zero => rw [pow_zero, pow_zero]; exact lowB_one P
  | succ N ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem lowB_embed (P : SpectralPoint K J) (g : TClass K J) : LowB P (embedHom g) (P.toHom g) := by
  induction g using Quotient.inductionOn with
  | h a => exact ⟨P.nonneg _, _, a.2, tle_refl _, le_rfl⟩

theorem lowB_wire (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    LowB P (tmk (wire K (some x) none 2) * tmk (wire K none (some y) 2)) (P.F (wire K x y 2)) :=
  ⟨P.nonneg _, _, wire K x y 2, restricts_trans (embed_wire_restricts x y 2)
    (wire_join (Option.some_ne_none x) (Option.some_ne_none y).symm
      (fun h => hxy (Option.some_injective _ h)) 2), le_rfl⟩

theorem lowB_nat (P : SpectralPoint K J) (L : ℕ) : LowB P ((L : ℕ) : TClass K (Option J)) L := by
  refine ⟨Nat.cast_nonneg _, _, diag K (univ : Finset J) L, ?_, ?_⟩
  · rw [natCast_eq_diag]; exact embed_diag_univ_restricts L
  · rw [← P.toHom_mk, ← natCast_eq_diag, map_natCast]

theorem lowB_val (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) (t : ℝ)
    (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) (hγ : γ ∈ balanced) :
    LowB P (extVal K x y γ) (extF P x y t γ) := by
  have hγ' : γ.2.1 = γ.2.2 := hγ
  set D := P.F (wire K x y 2) with hD
  have hD1 : 1 ≤ D := P.F_wire_ge_one x y one_le_two
  have hv : extVal K x y γ = embedHom γ.1 *
      (tmk (wire K (some x) none 2) * tmk (wire K none (some y) 2)) ^
        (Multiplicative.toAdd γ.2.1) := by
    rw [extVal_apply]
    rw [hγ', mul_pow, mul_assoc]
  have hf : extF P x y t γ = P.toHom γ.1 * D ^ (Multiplicative.toAdd γ.2.1) := by
    rw [extF_apply, ← hD]
    rw [mul_assoc, rpow_split hD1, hγ', ← Real.rpow_natCast]
    congr 2; ring
  rw [hv, hf]
  exact (lowB_embed P γ.1).mul ((lowB_wire P hxy).pow _)

theorem lift_extF_nonneg (P : SpectralPoint K J) (x y : J) (t : ℝ)
    (m : MonoidAlgebra ℕ (TClass K J × Multiplicative ℕ × Multiplicative ℕ)) :
    0 ≤ MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m := by
  have hf0 : ∀ γ, 0 ≤ extF P x y t γ := fun γ => by
    have hD1 : 1 ≤ P.F (wire K x y 2) := P.F_wire_ge_one x y one_le_two
    show 0 ≤ P.toHom γ.1 * _ * _
    have := (strassen K J).spectralPoints_nonneg P.toHom_mem γ.1
    positivity
  induction m using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add]; exact add_nonneg ha hb
  | single g k => rw [MonoidAlgebra.lift_single]; exact nsmul_nonneg (hf0 g) k

/-- 計画 §1.3 の仮定 H（下界と上界から、生成元の漸近比較が目標値の比較を与える）。 -/
theorem ext_hH (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) (hγ : γ ∈ balanced)
    (L : ℕ) (m : MonoidAlgebra ℕ (TClass K J × Multiplicative ℕ × Multiplicative ℕ))
    (h : (strassen K (Option J)).AsympLe ((L : TClass K (Option J)) * extVal K x y γ)
      (MonoidAlgebra.lift ℕ _ _ (extVal K x y) m)) :
    (L : ℝ) * extF P x y t γ ≤ MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m := by
  obtain ⟨xs, hxs, hle⟩ := h
  have hlow := (lowB_nat P L).mul (lowB_val P hxy t γ hγ)
  have h0 := lift_extF_nonneg P x y t m
  apply le_of_pow_le_subexp h0
  intro ε hε
  obtain ⟨C, hC⟩ := hxs ε hε
  refine ⟨C, fun N => ?_⟩
  obtain ⟨-, n, Y, hY, hcY⟩ := hlow.pow N
  have hT : TLe (tmk (embed Y)) (MonoidAlgebra.lift ℕ _ _ (extVal K x y)
      (((xs N : ℕ) : MonoidAlgebra ℕ (TClass K J × Multiplicative ℕ × Multiplicative ℕ)) * m ^ N)) := by
    rw [map_mul, map_pow, map_natCast]; exact tle_trans hY (hle N)
  have hU := upB_lift P hxy ht0 ht1 _ n Y hT
  rw [map_mul, map_pow, map_natCast] at hU
  calc ((L : ℝ) * extF P x y t γ) ^ N ≤ P.F Y := hcY
    _ ≤ (xs N : ℝ) * (MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m) ^ N := hU
    _ ≤ C * (1 + ε) ^ N * (MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m) ^ N :=
      mul_le_mul_of_nonneg_right (hC N) (pow_nonneg h0 N)

end Ops

/-- 原典 Theorem "Exact extension" (1)（prices.tex 289–295 行）：`x ≠ y`、`0 ≤ t ≤ 1` に対し、
`P` の延長 `P'`（新しい者は `none`）で `d'(x, p) = t·d(x,y)`、`d'(p, y) = (1-t)·d(x,y)` となるもの。
原典 `λ_a = t·d(a,b)`、`λ_b = (1-t)·d(a,b)`（`λ ≥ 0`、`λ_a + λ_b = d(a,b)`）。
`d(x,y) = 0` のときも成り立つ（どの `t` でも両辺 0）。

原典にない限定（備考）：新しい者の型を `Option J`（新しい者は `none`）に固定した。 -/
theorem exact_extension (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y := by
  haveI : Nontrivial J := ⟨⟨x, y, hxy⟩⟩
  set D := P.F (wire K x y 2) with hD
  have hD1 : 1 ≤ D := P.F_wire_ge_one x y one_le_two
  have hDpos : 0 < D := by linarith
  have hA0 : ∀ g : TClass K J, 0 ≤ P.toHom g :=
    fun g => (strassen K J).spectralPoints_nonneg P.toHom_mem g
  have hf0 : ∀ γ, 0 ≤ extF P x y t γ := fun γ => by
    show 0 ≤ P.toHom γ.1 * _ * _
    have := hA0 γ.1
    positivity
  have hz : ∀ γ, extF P x y t γ = 0 → extVal K x y γ = 0 := by
    intro γ hγ
    have hγ' : P.toHom γ.1 * (D ^ t) ^ (Multiplicative.toAdd γ.2.1) *
        (D ^ (1 - t)) ^ (Multiplicative.toAdd γ.2.2) = 0 := hγ
    have hA : P.toHom γ.1 = 0 := by
      rcases mul_eq_zero.1 hγ' with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h (pow_ne_zero _ (Real.rpow_pos_of_pos hDpos _).ne')
      · exact absurd h (pow_ne_zero _ (Real.rpow_pos_of_pos hDpos _).ne')
    have hE : embedHom γ.1 = (0 : TClass K (Option J)) := by
      obtain ⟨g, u, v⟩ := γ
      induction g using Quotient.inductionOn with
      | h a =>
        show tmk (embed a.2) = 0
        refine mk_eq_zero_of _ fun i => ?_
        by_contra hne
        have h1 := P.mono _ _ (unit_restricts_of_ne a.2 _ hne)
        rw [P.unit] at h1
        have h2 : P.F a.2 = 0 := hA
        linarith
    rw [extVal_apply, hE, zero_mul, zero_mul]
  have hcof : ∀ γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ,
      ∃ γ', 0 < extF P x y t γ' ∧ γ * γ' ∈ balanced := by
    intro γ
    refine ⟨(1, γ.2.2, γ.2.1), ?_, ?_⟩
    · rw [extF_apply, map_one, one_mul, ← hD]
      have := Real.rpow_pos_of_pos hDpos t
      have := Real.rpow_pos_of_pos hDpos (1 - t)
      positivity
    · show γ.2.1 * γ.2.2 = γ.2.2 * γ.2.1
      exact mul_comm _ _
  obtain ⟨φ, hφ, hφv⟩ := (strassen K (Option J)).exists_spectral_matching (extVal K x y)
    (extF P x y t) balanced hf0 hz hcof (fun γ hγ L m h => ext_hH P hxy ht0 ht1 γ hγ L m h)
  have hvT : ∀ {n : J → ℕ} (T : Tensor K n),
      extVal K x y (tmk T, 1, 1) = tmk (embed T) := fun T => by
    rw [extVal_apply]
    simp only [toAdd_one, pow_zero, mul_one]
    rfl
  have hfT : ∀ {n : J → ℕ} (T : Tensor K n), extF P x y t (tmk T, 1, 1) = P.F T := fun T => by
    rw [extF_apply]
    simp only [toAdd_one, pow_zero, mul_one]
    rfl
  have hva : extVal K x y (1, Multiplicative.ofAdd 1, 1) = tmk (wire K (some x) none 2) := by
    rw [extVal_apply]
    simp only [map_one, toAdd_ofAdd, toAdd_one, pow_one, pow_zero, one_mul, mul_one]
  have hfa : extF P x y t (1, Multiplicative.ofAdd 1, 1) = D ^ t := by
    rw [extF_apply, ← hD]
    simp only [map_one, toAdd_ofAdd, toAdd_one, pow_one, pow_zero, one_mul, mul_one]
  have hvb : extVal K x y (1, 1, Multiplicative.ofAdd 1) = tmk (wire K none (some y) 2) := by
    rw [extVal_apply]
    simp only [map_one, toAdd_ofAdd, toAdd_one, pow_one, pow_zero, one_mul, mul_one]
  have hfb : extF P x y t (1, 1, Multiplicative.ofAdd 1) = D ^ (1 - t) := by
    rw [extF_apply, ← hD]
    simp only [map_one, toAdd_ofAdd, toAdd_one, pow_one, pow_zero, one_mul, mul_one]
  refine ⟨ofHom φ hφ, fun T => ?_, ?_, ?_⟩
  · show φ (tmk (embed T)) = P.F T
    rw [← hvT, hφv, hfT]
  · show Real.logb 2 (φ (tmk (wire K (some x) none 2))) = t * Real.logb 2 D
    rw [← hva, hφv, hfa, Real.logb_rpow_eq_mul_logb_of_pos hDpos]
  · show Real.logb 2 (φ (tmk (wire K none (some y) 2))) = (1 - t) * Real.logb 2 D
    rw [← hvb, hφv, hfb, Real.logb_rpow_eq_mul_logb_of_pos hDpos]

end ExactExtension

end DIMENTION.TensorGeodesic

/-! # 第 3 部（新規）：測地的な延長

`exact_extension`（どの spectral point にも、`x, y` を比 `t` で分ける新しい者を足した延長が在る）と、
片端の凸性 `Extends.oneIndex_wire`・`busemann_wire`・`interval_point_unique` を合わせる。 -/

namespace DIMENTION.TensorGeodesic

section Geodesic

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- 測地的な延長：J 上の spectral point `P`、`x ≠ y`、`0 ≤ t ≤ 1` に対し、`x` と `y` を
`t : 1 - t` に分ける新しい者 `none` を足した延長 `P'` が在り、新しい者から古い者 `z` への
距離は凸：`d'(z, none) ≤ (1 - t)·d(z, x) + t·d(z, y)`。
原典にない限定：新しい者の型を `Option J`（新しい者は `none`）に固定。凸性は `z ≠ x`・`z ≠ y`
の者についてだけ述べる（`oneIndex_wire` の仮定「者が相異なる」による）。 -/
theorem geodesic_extension (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y ∧
      ∀ z : J, z ≠ x → z ≠ y → P'.d (some z) none ≤ (1 - t) * P.d z x + t * P.d z y := by
  obtain ⟨P', hext, h1, h2⟩ := exact_extension P hxy ht0 ht1
  exact ⟨P', hext, h1, h2, fun z hzx hzy => hext.oneIndex_wire hzx hzy hxy h1 h2⟩

/-- 中点の延長（`geodesic_extension` の `t = 1/2`）。原典にない限定は `geodesic_extension` と同じ。 -/
theorem midpoint_extension (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = P.d x y / 2 ∧ P'.d none (some y) = P.d x y / 2 ∧
      ∀ z : J, z ≠ x → z ≠ y → P'.d (some z) none ≤ (P.d z x + P.d z y) / 2 := by
  obtain ⟨P', h0, h1, h2, h3⟩ :=
    geodesic_extension P hxy (t := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨P', h0, by rw [h1]; ring, by rw [h2]; ring, fun z hzx hzy => ?_⟩
  have := h3 z hzx hzy
  linarith

/-- 延長を 2 回重ねられる：1 回目で `x, y` を比 `t` で分ける者 `none` を足し、2 回目で
`x', y'`（古い者）を同じ比 `t` で分ける者 `none` を足す。
原典にない限定：新しい者の型を `Option J`・`Option (Option J)` に固定。 -/
theorem exists_two_extensions (P : SpectralPoint K J) {x y x' y' : J} (hxy : x ≠ y)
    (hxy' : x' ≠ y') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ (P' : SpectralPoint K (Option J)) (P'' : SpectralPoint K (Option (Option J))),
      Extends P' P ∧ P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y ∧
      Extends P'' P' ∧ P''.d (some (some x')) none = t * P.d x' y' ∧
      P''.d none (some (some y')) = (1 - t) * P.d x' y' := by
  obtain ⟨P', e1, h1, h2⟩ := exact_extension P hxy ht0 ht1
  obtain ⟨P'', e2, h1', h2'⟩ :=
    exact_extension P' (x := some x') (y := some y') (by simpa using hxy') ht0 ht1
  rw [e1.d_some] at h1' h2'
  exact ⟨P', P'', e1, h1, h2, e2, h1', h2'⟩

/-- 一意性：延長を 2 回重ねた `Option (Option J)` の上で、`x, y` を同じ比 `t` で分ける
2 つの新しい者（1 回目の `some none` と 2 回目の `none`）の距離は 0。
一意性は同じ spectral point（ここでは `P''`）の中の 2 点についてだけ言える
（計画 PLAN_EXTENSION.md の「帰結の注意」）。
原典にない限定：新しい者の型を `Option J`・`Option (Option J)` に固定。 -/
theorem geodesic_extension_unique (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {P' : SpectralPoint K (Option J)} (hP' : Extends P' P)
    (h1 : P'.d (some x) none = t * P.d x y) (h2 : P'.d none (some y) = (1 - t) * P.d x y)
    {P'' : SpectralPoint K (Option (Option J))} (hP'' : Extends P'' P')
    (h1' : P''.d (some (some x)) none = t * P.d x y)
    (h2' : P''.d none (some (some y)) = (1 - t) * P.d x y) :
    P''.d (some none) none = 0 :=
  P''.interval_point_unique (A := some (some x)) (B := some (some y)) (C := some none)
    (C' := none) (by simpa using hxy) (by simp) (by simp) (by simp) (by simp) ht0 ht1
    (by simp only [hP''.d_some, hP'.d_some, h1]) (by simp only [hP''.d_some, hP'.d_some, h2])
    (by simp only [hP''.d_some, hP'.d_some, h1']) (by simp only [hP''.d_some, hP'.d_some, h2'])

/-- Busemann 型：延長を 2 回重ね、1 回目で `x, y` を、2 回目で `x', y'` を同じ比 `t` で分ける
者を足すと、足した 2 点の距離は `(1 - t)·d(x, x') + t·d(y, y')` 以下。
原典にない限定：新しい者の型を `Option J`・`Option (Option J)` に固定。 -/
theorem geodesic_extension_busemann (P : SpectralPoint K J) {x y x' y' : J} (hxy : x ≠ y)
    (hxy' : x' ≠ y') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {P' : SpectralPoint K (Option J)} (hP' : Extends P' P)
    (h1 : P'.d (some x) none = t * P.d x y) (h2 : P'.d none (some y) = (1 - t) * P.d x y)
    {P'' : SpectralPoint K (Option (Option J))} (hP'' : Extends P'' P')
    (h1' : P''.d (some (some x')) none = t * P.d x' y')
    (h2' : P''.d none (some (some y')) = (1 - t) * P.d x' y') :
    P''.d (some none) none ≤ (1 - t) * P.d x x' + t * P.d y y' := by
  have h := P''.busemann_wire (A := some (some x)) (B := some (some y)) (C := some none)
    (A' := some (some x')) (B' := some (some y')) (C' := none)
    (by simpa using hxy) (by simp) (by simp) (by simpa using hxy') (by simp) (by simp) ht0 ht1
    (by simp only [hP''.d_some, hP'.d_some, h1]) (by simp only [hP''.d_some, hP'.d_some, h2])
    (by simp only [hP''.d_some, hP'.d_some, h1']) (by simp only [hP''.d_some, hP'.d_some, h2'])
  simpa only [hP''.d_some, hP'.d_some] using h

/-- 切断ランクの点の距離は 0 か 1。 -/
theorem cutRankPoint_d_eq_zero_or_one (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C)
    (a b : J) :
    (cutRankPoint K C hC hC').d a b = 0 ∨ (cutRankPoint K C hC hC').d a b = 1 := by
  show Real.logb 2 ((cutRank C (wire K a b 2) : ℕ) : ℝ) = 0 ∨
    Real.logb 2 ((cutRank C (wire K a b 2) : ℕ) : ℝ) = 1
  rw [cutRank_wire]
  split_ifs <;> simp

/-- 実体：有理数体の上、2 者 `Fin 2` の切断 `{0}` の切断ランクの点（`d(0, 1) = 1`）に
`midpoint_extension` を当てると、距離 `1/2` を持つ spectral point が得られる。
距離が 0 と 1 以外の値を取る spectral point が在る（切断ランクの点ではない：
`cutRankPoint_d_eq_zero_or_one`）。 -/
theorem exists_spectralPoint_half :
    ∃ P' : SpectralPoint ℚ (Option (Fin 2)),
      P'.d (some 0) none = 1 / 2 ∧ P'.d none (some 1) = 1 / 2 ∧
      ∀ (C : Finset (Option (Fin 2))) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C),
        P' ≠ cutRankPoint ℚ C hC hC' := by
  have hd : (cutRankPoint ℚ ({0} : Finset (Fin 2)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 0 1 = 1 := by
    show Real.logb 2 ((cutRank _ (wire ℚ (0 : Fin 2) 1 2) : ℕ) : ℝ) = 1
    rw [cutRank_wire_sep (by simp) (by decide)]
    simp
  obtain ⟨P', -, h1, h2, -⟩ :=
    midpoint_extension (cutRankPoint ℚ ({0} : Finset (Fin 2)) ⟨0, by simp⟩ ⟨1, by decide⟩)
      (x := 0) (y := 1) (by decide)
  rw [hd] at h1 h2
  refine ⟨P', h1, h2, fun C hC hC' hP => ?_⟩
  rcases cutRankPoint_d_eq_zero_or_one (K := ℚ) C hC hC' (some 0) none with h | h <;>
    · rw [← hP, h1] at h; norm_num at h

end Geodesic

/-!
## A 層：限定なしの凸性・部分集合への正規化・一様な一意性（計画 PLAN_MIDPOINT.md の A1–A8）

* `exists_separated`（写し、元：CrossingFinal.lean）：者の複製。これで `busemann_wire`・
  `interval_point_unique`・`oneIndex_wire`・`d_triangle` から「者が互いに異なる」仮定を外す
  （`spectral_triangle`・`spectral_busemann`・`spectral_interval_unique`・`spectral_oneIndex`）。
* `comap`：者の型の同値 `J₁ ≃ J₂` による spectral point の引き戻し。
* `normalize`：`I ⊕ C` 上の spectral point から、外の者 `C` を次元 1 にして `I` 上の値
  `G(T) = Q.F(ι T)` を取り、`G^{1/e}`（`e = δ(I)`）で加法的にした `I` 上の spectral point
  （原典 prices.tex L87–107 の「部分集合への正規化」、二項定理による上下の評価は計画 §3.3）。
* `uniform_between_four`（計画の補題 U）・`uniform_between`（A8）・`spectral_uniformBetween`。
-/

section MidpointA

open Finset

universe u

variable {K : Type*} [Field K]

section Metric

variable {X : Type*}

/-- 写し（元：CurvatureMetric.lean）。`p` は `a, b` を `t : 1 - t` に分ける区間点。 -/
def IsBetween (d : X → X → ℝ) (t : ℝ) (p a b : X) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ d a p = t * d a b ∧ d p b = (1 - t) * d a b

/-- 写し（元：CurvatureMetric.lean）。(B) 式：同じ比の区間点どうしの距離は端点の距離の凸結合以下。 -/
def Busemann (d : X → X → ℝ) : Prop :=
  ∀ (a b c e p q : X) (t : ℝ), IsBetween d t p a b → IsBetween d t q c e →
    d p q ≤ (1 - t) * d a c + t * d b e

/-- 写し（元：CurvatureMetric.lean）。区間点の一様な一意性。 -/
def UniformBetween (d : X → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (R t : ℝ) (a b p q : X), d a b ≤ R → IsBetween d t p a b →
    d a q ≤ t * d a b + η * R → d q b ≤ (1 - t) * d a b + η * R → d p q ≤ ε * R

end Metric

/-! ### A1–A3：者の複製で「者が互いに異なる」を外す -/

section Separate

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- 合流した延長でも古い者どうしの距離は変わらない（`a = b` でもよい）。 -/
theorem mergePoint_d_some' (P : SpectralPoint K J) (x a b : J) :
    (mergePoint P x).d (some a) (some b) = P.d a b :=
  Extends.d_some (mergePoint_extends P x) a b

/-- 新しい者と古い者 `y` の距離は `d(x, y)`（`y = x` でもよい）。 -/
theorem mergePoint_d_none_some (P : SpectralPoint K J) (x y : J) :
    (mergePoint P x).d none (some y) = P.d x y := by
  by_cases h : x = y
  · subst h; rw [mergePoint_d_self_new, P.d_self]
  · exact mergePoint_d_new_other P h

end Separate

/-- 写し（元：CrossingFinal.lean）。者の複製：`J` の上の spectral point `P` と者の列
`v : Fin n → J` に対し、合流した延長を `n` 回重ねて、互いに異なる者の列 `g : Fin n → J'` を作る。
`g` どうし、`g` と古い者（`φ` の像）、古い者どうしの距離は、元の `v` と `J` の距離と一致する。
原典に無い限定（備考）：延長の型は `Option` の `n` 重ね（同じ宇宙 `Type u` の中）で、
存在の形で述べた。 -/
theorem exists_separated (n : ℕ) :
    ∀ {J : Type u} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) (v : Fin n → J),
    ∃ (J' : Type u) (_ : Fintype J') (_ : DecidableEq J') (P' : SpectralPoint K J')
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
      mergePoint_d_some' P' (φ (v 0))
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

section Unrestricted

variable {J : Type u} [Fintype J] [DecidableEq J]

/-- A1：三角不等式（者の重なりを許す）。`d_triangle`（相異なる者）と者の複製から。 -/
theorem spectral_triangle (P : SpectralPoint K J) (a b c : J) : P.d a c ≤ P.d a b + P.d b c := by
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ := exists_separated 3 P ![a, b, c]
  have key := P'.d_triangle (a := g 0) (b := g 1) (c := g 2) (fun h => by simpa using hg h)
    (fun h => by simpa using hg h) (fun h => by simpa using hg h)
  simp only [h3] at key
  exact key

/-- A3：**どの spectral point の線の距離も Busemann 型の不等式を満たす（者の重なりを許す、制限なし）**。
`busemann_wire`（三点組の中で者が相異なる場合）と者の複製 `exists_separated` から。 -/
theorem spectral_busemann (P : SpectralPoint K J) : Busemann P.d := by
  rintro a b c e p q t ⟨ht0, ht1, h1, h2⟩ ⟨-, -, h1', h2'⟩
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ := exists_separated 6 P ![a, b, p, c, e, q]
  have key := P'.busemann_wire (A := g 0) (B := g 1) (C := g 2) (A' := g 3) (B' := g 4)
    (C' := g 5) (fun h => by simpa using hg h) (fun h => by simpa using hg h)
    (fun h => by simpa using hg h) (fun h => by simpa using hg h) (fun h => by simpa using hg h)
    (fun h => by simpa using hg h) ht0 ht1 (by rw [h3, h3]; exact h1) (by rw [h3, h3]; exact h2)
    (by rw [h3, h3]; exact h1') (by rw [h3, h3]; exact h2')
  simp only [h3] at key
  exact key

/-- 区間点の一意性（者の重なりを許す）：同じ対 `a, b` を同じ比 `t` で分ける 2 点の距離は 0。 -/
theorem spectral_interval_unique (P : SpectralPoint K J) {t : ℝ} {a b p q : J}
    (hp : IsBetween P.d t p a b) (hq : IsBetween P.d t q a b) : P.d p q = 0 := by
  have h := spectral_busemann P a b a b p q t hp hq
  rw [P.d_self, P.d_self] at h
  have h0 := P.d_nonneg p q
  linarith

/-- 片端の凸性（原典 Lemma "One index" の線の形、者の重なりを許す）：
`d(a,c) = u·d(a,b)`, `d(c,b) = (1-u)·d(a,b)` なら `d(z,c) ≤ (1-u)·d(z,a) + u·d(z,b)`。
`oneIndex_wire`（`z, a, b, c` が相異なる）と者の複製から。 -/
theorem spectral_oneIndex (P : SpectralPoint K J) {z a b c : J} {u : ℝ}
    (hac : P.d a c = u * P.d a b) (hcb : P.d c b = (1 - u) * P.d a b) :
    P.d z c ≤ (1 - u) * P.d z a + u * P.d z b := by
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ := exists_separated 4 P ![z, a, b, c]
  have key := P'.oneIndex_wire (z := g 0) (A := g 1) (B := g 2) (C := g 3)
    (fun h => by simpa using hg h) (fun h => by simpa using hg h) (fun h => by simpa using hg h)
    (fun h => by simpa using hg h) (fun h => by simpa using hg h) (fun h => by simpa using hg h)
    (u := u) (by rw [h3, h3]; exact hac) (by rw [h3, h3]; exact hcb)
  simp only [h3] at key
  exact key

end Unrestricted

/-! ### 者の型の同値による引き戻し -/

section Comap

variable {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]

/-- 添字の組の付け替え（`J₂` 側の添字の組から `J₁` 側へ）。 -/
def cIdx (e : J₁ ≃ J₂) (n : J₁ → ℕ) : (∀ j₂, Fin (n (e.symm j₂))) ≃ (∀ j₁, Fin (n j₁)) :=
  (Equiv.piCongrLeft' (fun j => Fin (n j)) e).symm

theorem cIdx_apply_symm (e : J₁ ≃ J₂) (n : J₁ → ℕ) (x : ∀ j₂, Fin (n (e.symm j₂))) (j₂ : J₂) :
    cIdx e n x (e.symm j₂) = x j₂ :=
  by unfold cIdx; exact Equiv.piCongrLeft'_symm_apply_apply (fun j => Fin (n j)) e x j₂

theorem val_congr_dep {α : Type*} {n : α → ℕ} (y : ∀ a, Fin (n a)) {a b : α} (h : a = b) :
    (y a : ℕ) = (y b : ℕ) := by
  subst h; rfl

theorem cIdx_val (e : J₁ ≃ J₂) (n : J₁ → ℕ) (x : ∀ j₂, Fin (n (e.symm j₂))) (j₁ : J₁) :
    (cIdx e n x j₁ : ℕ) = (x (e j₁) : ℕ) := by
  rw [← cIdx_apply_symm e n x (e j₁)]
  exact val_congr_dep (cIdx e n x) (e.symm_apply_apply j₁).symm

theorem cIdx_ext (e : J₁ ≃ J₂) {n : J₁ → ℕ} {y y' : ∀ j₁, Fin (n j₁)}
    (h : ∀ j₂, y (e.symm j₂) = y' (e.symm j₂)) : y = y' := by
  funext j₁
  have := h (e j₁)
  rwa [e.symm_apply_apply] at this

theorem cIdx_map (e : J₁ ≃ J₂) {n m : J₁ → ℕ} (f : ∀ j₁, Fin (n j₁) → Fin (m j₁))
    (x : ∀ j₂, Fin (n (e.symm j₂))) :
    cIdx e m (fun j₂ => f (e.symm j₂) (x j₂)) = fun j₁ => f j₁ (cIdx e n x j₁) :=
  cIdx_ext e (fun j₂ => by simp only [cIdx_apply_symm])

/-- テンソルの引き戻し（者 `j₂` の脚は `e.symm j₂` の脚）。 -/
def cpull (e : J₁ ≃ J₂) {n : J₁ → ℕ} (T : Tensor K n) : Tensor K (fun j₂ => n (e.symm j₂)) :=
  fun x => T (cIdx e n x)

theorem Restricts.cpull (e : J₁ ≃ J₂) {n' n : J₁ → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) : Restricts (cpull e T') (cpull e T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j₂ => A (e.symm j₂), fun x' => ?_⟩
  simp only [DIMENTION.TensorGeodesic.cpull]
  rw [hA]
  symm
  refine Fintype.sum_equiv (cIdx e n) _ _ (fun x => ?_)
  congr 1
  refine Fintype.prod_equiv e.symm _ _ (fun j₂ => ?_)
  simp only [cIdx_apply_symm]

theorem cpull_tprod (e : J₁ ≃ J₂) {n m : J₁ → ℕ} (T : Tensor K n) (S : Tensor K m) :
    cpull e (tprod T S) = tprod (cpull e T) (cpull e S) := by
  funext x
  have h1 := cIdx_map e (n := fun j => n j * m j) (m := n)
    (fun j k => (finProdFinEquiv.symm k).1) x
  have h2 := cIdx_map e (n := fun j => n j * m j) (m := m)
    (fun j k => (finProdFinEquiv.symm k).2) x
  simp only [DIMENTION.TensorGeodesic.cpull, tprod] at h1 h2 ⊢
  rw [h1, h2]

theorem cpull_dsum (e : J₁ ≃ J₂) {n m : J₁ → ℕ} (T : Tensor K n) (S : Tensor K m) :
    cpull e (dsum T S) = dsum (cpull e T) (cpull e S) := by
  funext x
  have c1 : (∀ j₁, (cIdx e (fun j => n j + m j) x j₁ : ℕ) < n j₁) ↔
      (∀ j₂, (x j₂ : ℕ) < n (e.symm j₂)) := by
    refine (e.symm.forall_congr_right
      (q := fun j₁ => (cIdx e (fun j => n j + m j) x j₁ : ℕ) < n j₁)).symm.trans ?_
    simp only [cIdx_apply_symm]
  have c2 : (∀ j₁, n j₁ ≤ (cIdx e (fun j => n j + m j) x j₁ : ℕ)) ↔
      (∀ j₂, n (e.symm j₂) ≤ (x j₂ : ℕ)) := by
    refine (e.symm.forall_congr_right
      (q := fun j₁ => n j₁ ≤ (cIdx e (fun j => n j + m j) x j₁ : ℕ))).symm.trans ?_
    simp only [cIdx_apply_symm]
  simp only [DIMENTION.TensorGeodesic.cpull, dsum]
  by_cases h1 : ∀ j₂, (x j₂ : ℕ) < n (e.symm j₂)
  · rw [dif_pos (c1.2 h1), dif_pos h1]
    congr 1
    exact cIdx_ext e (fun j₂ => Fin.ext (by simp only [cIdx_apply_symm]))
  · rw [dif_neg (mt c1.1 h1), dif_neg h1]
    by_cases h2 : ∀ j₂, n (e.symm j₂) ≤ (x j₂ : ℕ)
    · rw [dif_pos (c2.2 h2), dif_pos h2]
      congr 1
      exact cIdx_ext e (fun j₂ => Fin.ext (by simp only [cIdx_apply_symm]))
    · rw [dif_neg (mt c2.1 h2), dif_neg h2]

/-- 者の型の同値 `e : J₁ ≃ J₂` による spectral point の引き戻し `T ↦ Q.F(e_* T)`。 -/
noncomputable def comap (Q : SpectralPoint K J₂) (e : J₁ ≃ J₂) : SpectralPoint K J₁ where
  F := fun T => Q.F (cpull e T)
  nonneg := fun T => Q.nonneg _
  mono := fun T' T h => Q.mono _ _ (h.cpull e)
  mul := fun T S => by
    show Q.F (cpull e (tprod T S)) = Q.F (cpull e T) * Q.F (cpull e S)
    rw [cpull_tprod]; exact Q.mul _ _
  add := fun T S => by
    show Q.F (cpull e (dsum T S)) = Q.F (cpull e T) + Q.F (cpull e S)
    rw [cpull_dsum]; exact Q.add _ _
  unit := Q.unit
  zero := fun _ => Q.zero _

theorem comap_d (Q : SpectralPoint K J₂) (e : J₁ ≃ J₂) (a b : J₁) :
    (comap Q e).d a b = Q.d (e a) (e b) := by
  have hs : ∀ j₂, diagShape ({a, b} : Finset J₁) 2 (e.symm j₂) =
      diagShape ({e a, e b} : Finset J₂) 2 j₂ := by
    intro j₂
    simp only [diagShape, Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq]
  show Real.logb 2 (Q.F (cpull e (wire K a b 2))) = Real.logb 2 (Q.F (wire K (e a) (e b) 2))
  congr 1
  refine F_eq_of_equiv' Q _ _ (fun j₂ => finCongr (hs j₂)) (fun x => ?_)
  have e1 : (∀ u ∈ ({a, b} : Finset J₁), ∀ v ∈ ({a, b} : Finset J₁),
      ((cIdx e _ x u : Fin _) : ℕ) = (cIdx e _ x v : ℕ)) ↔ (x (e a) : ℕ) = (x (e b) : ℕ) := by
    rw [pair_cond_iff a b (fun u => ((cIdx e _ x u : Fin _) : ℕ)), cIdx_val, cIdx_val]
  have e2 : (∀ u ∈ ({e a, e b} : Finset J₂), ∀ v ∈ ({e a, e b} : Finset J₂),
      ((finCongr (hs u) (x u) : Fin _) : ℕ) = (finCongr (hs v) (x v) : ℕ)) ↔
      (x (e a) : ℕ) = (x (e b) : ℕ) := by
    rw [pair_cond_iff (e a) (e b) (fun u => ((finCongr (hs u) (x u) : Fin _) : ℕ))]
    simp
  simp only [DIMENTION.TensorGeodesic.cpull, wire, diag]
  exact if_congr (e1.trans e2.symm) rfl rfl

end Comap

/-! ### 外の者を次元 1 にした値 `G(T) = Q.F(ι T)`（`I ⊕ C` の上） -/

section SumEmbed

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- `I` の者では `n`、外の者 `C` では次元 1。 -/
def sShape (C : Type*) (n : I → ℕ) : I ⊕ C → ℕ := Sum.elim n (fun _ => 1)

/-- `I` 上のテンソルを `I ⊕ C` 上のテンソルと見る（外の者の脚は次元 1）。 -/
def sEmbed (C : Type*) {n : I → ℕ} (T : Tensor K n) : Tensor K (sShape C n) :=
  fun x => T (fun i => x (Sum.inl i))

/-- `I ⊕ C` 上の添字の組と `I` 上の添字の組の対応（外の者の成分は `Fin 1`）。 -/
def sEquiv (n : I → ℕ) : (∀ o : I ⊕ C, Fin (sShape C n o)) ≃ (∀ i, Fin (n i)) where
  toFun x i := x (Sum.inl i)
  invFun y o := match o with
    | Sum.inl i => y i
    | Sum.inr _ => ⟨0, Nat.one_pos⟩
  left_inv x := by
    funext o
    cases o with
    | inl i => rfl
    | inr c => exact Subsingleton.elim (α := Fin 1) _ _
  right_inv y := rfl

theorem Restricts.sEmbed {n' n : I → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) : Restricts (sEmbed C T') (sEmbed C T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun o => match o with
    | Sum.inl i => A i
    | Sum.inr _ => fun _ _ => 1, fun i' => ?_⟩
  rw [← (sEquiv (C := C) n).symm.sum_comp]
  simp only [DIMENTION.TensorGeodesic.sEmbed, Fintype.prod_sum_type, Finset.prod_const_one,
    mul_one]
  rw [hA]
  rfl

theorem sEmbed_tprod_restricts {n m : I → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (sEmbed C (tprod T S)) (tprod (sEmbed C T) (sEmbed C S)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem tprod_sEmbed_restricts {n m : I → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (tprod (sEmbed C T) (sEmbed C S)) (sEmbed C (tprod T S)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem sEmbed_unit_restricts :
    Restricts (sEmbed C (unitT K (J := I))) (unitT K (J := I ⊕ C)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem unit_sEmbed_restricts :
    Restricts (unitT K (J := I ⊕ C)) (sEmbed C (unitT K (J := I))) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem sShape_diag (S : Finset I) (q : ℕ) (o : I ⊕ C) :
    sShape C (diagShape S q) o = diagShape (S.map Function.Embedding.inl) q o := by
  cases o <;> simp [sShape, diagShape]

theorem sEmbed_diag_apply (S : Finset I) (q : ℕ) (x : ∀ o : I ⊕ C, Fin (sShape C (diagShape S q) o)) :
    sEmbed C (diag K S q) x =
      diag K (S.map Function.Embedding.inl) q (fun o => finCongr (sShape_diag S q o) (x o)) := by
  have e : (∀ j ∈ S, ∀ k ∈ S, ((x (Sum.inl j) : Fin _) : ℕ) = (x (Sum.inl k) : ℕ)) ↔
      (∀ u ∈ S.map Function.Embedding.inl, ∀ v ∈ S.map Function.Embedding.inl,
        ((finCongr (sShape_diag S q u) (x u) : Fin _) : ℕ) = (finCongr (sShape_diag S q v) (x v) : ℕ)) := by
    simp only [Finset.mem_map, Function.Embedding.inl_apply, finCongr_apply, Fin.val_cast,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp only [DIMENTION.TensorGeodesic.sEmbed, diag]
  exact if_congr e rfl rfl

section Values

variable (Q : SpectralPoint K (I ⊕ C))

theorem F_sEmbed_diag (S : Finset I) (q : ℕ) :
    Q.F (sEmbed C (diag K S q)) = Q.F (diag K (S.map Function.Embedding.inl) q) :=
  F_eq_of_equiv' Q _ _ (fun o => finCongr (sShape_diag S q o))
    (fun x => by rw [sEmbed_diag_apply])

theorem F_sEmbed_wire (a b : I) :
    Q.F (sEmbed C (wire K a b 2)) = Q.F (wire K (Sum.inl a : I ⊕ C) (Sum.inl b) 2) := by
  unfold wire
  rw [F_sEmbed_diag, Finset.map_insert, Finset.map_singleton]
  rfl

theorem F_sEmbed_unit : Q.F (sEmbed C (unitT K (J := I))) = 1 := by
  rw [← Q.unit]
  exact le_antisymm (Q.mono _ _ sEmbed_unit_restricts) (Q.mono _ _ unit_sEmbed_restricts)

theorem F_sEmbed_tprod {n m : I → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Q.F (sEmbed C (tprod T S)) = Q.F (sEmbed C T) * Q.F (sEmbed C S) := by
  rw [← Q.mul]
  exact le_antisymm (Q.mono _ _ (sEmbed_tprod_restricts T S))
    (Q.mono _ _ (tprod_sEmbed_restricts T S))

/-- (g3) 劣加法性 `G(T ⊕ S) ≤ G(T) + G(S)`（`I` が空でないとき）。 -/
theorem F_sEmbed_dsum_le [Nonempty I] {n m : I → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Q.F (sEmbed C (dsum T S)) ≤ Q.F (sEmbed C T) + Q.F (sEmbed C S) := by
  rw [dsum_eq_pad]
  show Q.F (sEmbed C (padL T m) + sEmbed C (padR n S)) ≤ _
  exact (Q.F_add_le _ _).trans (add_le_add (Q.mono _ _ (padL_restricts T m).sEmbed)
    (Q.mono _ _ (padR_restricts n S).sEmbed))

end Values

end SumEmbed

/-! ### 二項定理による加法化（抽象の形） -/

section Binomial

/-- `X^n ≤ (n+1)·Y^n` がすべての `n` で成り立てば `X ≤ Y`（`X, Y ≥ 0`）。 -/
theorem le_of_pow_le_succ_mul {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ n : ℕ, X ^ n ≤ ((n : ℝ) + 1) * Y ^ n) : X ≤ Y := by
  by_contra hlt
  push_neg at hlt
  rcases hY.eq_or_lt with hY0 | hYpos
  · have h1 := h 1
    rw [← hY0] at h1
    norm_num at h1
    linarith
  · have hr : 1 < X / Y := (one_lt_div hYpos).2 hlt
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (Filter.eventually_ge_atTop 1)
    obtain ⟨n, hn, hn1⟩ := hev.exists
    have hpos : 0 < (X / Y) ^ n := pow_pos (by linarith) n
    have h1 : (X / Y) ^ n ≤ (n : ℝ) + 1 := by
      rw [div_pow, div_le_iff₀ (pow_pos hYpos n)]
      exact h n
    rw [pow_one, div_lt_iff₀ hpos] at hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith

/-- 二項定理による加法化：可換半環 `R` の上の乗法的な `g`（非負、`g 0 = 0`、劣加法的、
`g x ≤ g (x + y)`、自然数で `g N = N^e`、`0 < e ≤ 1`）は `g (a + b) = (g a^{1/e} + g b^{1/e})^e`。
（計画 §3.3。`(a+b)^n` を二項定理で展開し、上は劣加法性、下は最大の項で押さえ、`n` 乗根の極限。） -/
theorem binomial_rpow_add {R : Type*} [CommSemiring R] (g : R →* ℝ) {e : ℝ} (he0 : 0 < e)
    (he1 : e ≤ 1) (hzero : g 0 = 0) (hnn : ∀ x, 0 ≤ g x) (hsub : ∀ x y, g (x + y) ≤ g x + g y)
    (hsup : ∀ x y, g x ≤ g (x + y)) (hnat : ∀ N : ℕ, g (N : R) = (N : ℝ) ^ e) (a b : R) :
    g (a + b) = (g a ^ e⁻¹ + g b ^ e⁻¹) ^ e := by
  obtain ⟨α, hαd⟩ : ∃ α, α = g a ^ e⁻¹ := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = g b ^ e⁻¹ := ⟨_, rfl⟩
  rw [← hαd, ← hβd]
  have hα0 : 0 ≤ α := hαd ▸ Real.rpow_nonneg (hnn a) _
  have hβ0 : 0 ≤ β := hβd ▸ Real.rpow_nonneg (hnn b) _
  have hs0 : 0 ≤ α + β := add_nonneg hα0 hβ0
  have ha : g a = α ^ e := by rw [hαd, Real.rpow_inv_rpow (hnn a) he0.ne']
  have hb : g b = β ^ e := by rw [hβd, Real.rpow_inv_rpow (hnn b) he0.ne']
  have hsum_le : ∀ (s : Finset ℕ) (f : ℕ → R), g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (hsub _ _).trans (add_le_add le_rfl ih)
  have hsingle : ∀ (s : Finset ℕ) (f : ℕ → R) (x : ℕ), x ∈ s → g (f x) ≤ g (∑ i ∈ s, f i) := by
    intro s f x hx
    rw [← Finset.add_sum_erase s f hx]
    exact hsup _ _
  have hpc : ∀ x : ℝ, 0 ≤ x → ∀ j : ℕ, (x ^ e) ^ j = (x ^ j) ^ e := by
    intro x hx j
    rw [← Real.rpow_natCast, ← Real.rpow_natCast x, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
      mul_comm]
  have hτ0 : ∀ n j : ℕ, 0 ≤ α ^ j * β ^ (n - j) * (n.choose j : ℝ) := fun n j =>
    mul_nonneg (mul_nonneg (pow_nonneg hα0 _) (pow_nonneg hβ0 _)) (Nat.cast_nonneg _)
  have hterm : ∀ n j : ℕ, g (a ^ j * b ^ (n - j) * (n.choose j : R)) =
      (α ^ j * β ^ (n - j) * (n.choose j : ℝ)) ^ e := by
    intro n j
    rw [map_mul, map_mul, map_pow, map_pow, hnat, ha, hb, hpc α hα0, hpc β hβ0,
      Real.mul_rpow (mul_nonneg (pow_nonneg hα0 _) (pow_nonneg hβ0 _)) (Nat.cast_nonneg _),
      Real.mul_rpow (pow_nonneg hα0 _) (pow_nonneg hβ0 _)]
  have hbin : ∀ n : ℕ, (α + β) ^ n =
      ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j) * (n.choose j : ℝ) := fun n => add_pow α β n
  have hX0 := hnn (a + b)
  have hY0 : 0 ≤ (α + β) ^ e := Real.rpow_nonneg hs0 _
  apply le_antisymm
  · apply le_of_pow_le_succ_mul hX0 hY0
    intro n
    calc g (a + b) ^ n = g ((a + b) ^ n) := (map_pow g _ _).symm
      _ = g (∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) * (n.choose j : R)) := by
          rw [add_pow]
      _ ≤ ∑ j ∈ Finset.range (n + 1), g (a ^ j * b ^ (n - j) * (n.choose j : R)) := hsum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), ((α + β) ^ n) ^ e := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [hterm]
          refine Real.rpow_le_rpow (hτ0 n j) ?_ he0.le
          rw [hbin]
          exact Finset.single_le_sum (fun i _ => hτ0 n i) hj
      _ = ((n : ℝ) + 1) * ((α + β) ^ e) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hpc _ hs0 n]
          push_cast
          ring
  · apply le_of_pow_le_succ_mul hY0 hX0
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
    obtain ⟨j, hj, hjle⟩ := Finset.exists_le_of_sum_le hne
      (f := fun _ => (α + β) ^ n / ((n : ℝ) + 1))
      (g := fun j => α ^ j * β ^ (n - j) * (n.choose j : ℝ)) (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hbin]
        apply le_of_eq
        push_cast
        field_simp)
    have h1 : ((α + β) ^ n / ((n : ℝ) + 1)) ^ e ≤ g (a + b) ^ n := by
      calc ((α + β) ^ n / ((n : ℝ) + 1)) ^ e
          ≤ (α ^ j * β ^ (n - j) * (n.choose j : ℝ)) ^ e :=
            Real.rpow_le_rpow (div_nonneg (pow_nonneg hs0 _) hn1.le) hjle he0.le
        _ = g (a ^ j * b ^ (n - j) * (n.choose j : R)) := (hterm n j).symm
        _ ≤ g ((a + b) ^ n) := by
            rw [add_pow]; exact hsingle _ (fun j => a ^ j * b ^ (n - j) * (n.choose j : R)) j hj
        _ = g (a + b) ^ n := map_pow g _ _
    rw [Real.div_rpow (pow_nonneg hs0 _) hn1.le, ← hpc _ hs0 n,
      div_le_iff₀ (Real.rpow_pos_of_pos hn1 _)] at h1
    have h2 : ((n : ℝ) + 1) ^ e ≤ (n : ℝ) + 1 := by
      calc ((n : ℝ) + 1) ^ e ≤ ((n : ℝ) + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) he1
        _ = (n : ℝ) + 1 := Real.rpow_one _
    calc ((α + β) ^ e) ^ n ≤ g (a + b) ^ n * ((n : ℝ) + 1) ^ e := h1
      _ ≤ g (a + b) ^ n * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hX0 n)
      _ = ((n : ℝ) + 1) * g (a + b) ^ n := by ring

end Binomial

/-! ### A5–A6：部分集合への正規化 -/

section Normalize

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Nontrivial I]

variable (Q : SpectralPoint K (I ⊕ C))

/-- 正規化の定数 `e = δ(I)`（`I` の者全員が共有する値段）。 -/
noncomputable def sE : ℝ := Q.δ (Finset.univ.map Function.Embedding.inl)

/-- テンソルの類の上の `G(T) = Q.F(ι T)`（乗法的、加法的とは限らない：`restrict_not_additive`）。 -/
noncomputable def sG : TClass K I →* ℝ where
  toFun := Quotient.lift (fun a : Idx K I => Q.F (sEmbed C a.2))
    (fun _ _ h => le_antisymm (Q.mono _ _ h.1.sEmbed) (Q.mono _ _ h.2.sEmbed))
  map_one' := F_sEmbed_unit Q
  map_mul' a b := Quotient.inductionOn₂ a b fun a b => F_sEmbed_tprod Q a.2 b.2

theorem sG_mk {n : I → ℕ} (T : Tensor K n) : sG Q (tmk T) = Q.F (sEmbed C T) := rfl

theorem sG_nonneg (x : TClass K I) : 0 ≤ sG Q x :=
  Quotient.inductionOn x fun a => Q.nonneg (sEmbed C a.2)

theorem sG_zero : sG Q 0 = 0 := by
  show Q.F (sEmbed C (zeroT K I)) = 0
  exact Q.zero _

theorem sG_mono {x y : TClass K I} (h : TLe x y) : sG Q x ≤ sG Q y := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b => exact Q.mono _ _ (Restricts.sEmbed (C := C) h)

theorem sG_add_le (x y : TClass K I) : sG Q (x + y) ≤ sG Q x + sG Q y :=
  Quotient.inductionOn₂ x y fun a b => F_sEmbed_dsum_le Q a.2 b.2

theorem sG_le_add (x y : TClass K I) : sG Q x ≤ sG Q (x + y) := by
  apply sG_mono
  have := tle_add_left x (zero_tle y)
  rwa [add_zero] at this

theorem sE_le_one : sE Q ≤ 1 := Q.delta_le_one _

theorem sG_nat (he : 0 < sE Q) (N : ℕ) : sG Q (N : TClass K I) = (N : ℝ) ^ sE Q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, Nat.cast_zero, sG_zero, Real.zero_rpow he.ne']
  · rw [natCast_eq_diag, sG_mk, F_sEmbed_diag]
    have hS : (Finset.univ.map (Function.Embedding.inl : I ↪ I ⊕ C)).Nonempty :=
      Finset.univ_nonempty.map
    exact Q.F_diag_eq_rpow hS hN

theorem sG_add_eq (he : 0 < sE Q) (x y : TClass K I) :
    sG Q (x + y) = (sG Q x ^ (sE Q)⁻¹ + sG Q y ^ (sE Q)⁻¹) ^ sE Q :=
  binomial_rpow_add (sG Q) he (sE_le_one Q) (sG_zero Q) (sG_nonneg Q) (sG_add_le Q) (sG_le_add Q)
    (sG_nat Q he) x y

/-- 加法化した準同型 `φ = G^{1/e}`。 -/
noncomputable def sPhi (he : 0 < sE Q) : TClass K I →+* ℝ where
  toFun x := sG Q x ^ (sE Q)⁻¹
  map_one' := by simp only [map_one, Real.one_rpow]
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (sG_nonneg Q x) (sG_nonneg Q y)
  map_zero' := by
    simp only [sG_zero]
    exact Real.zero_rpow (inv_ne_zero he.ne')
  map_add' x y := by
    rw [sG_add_eq Q he x y, Real.rpow_rpow_inv (add_nonneg (Real.rpow_nonneg (sG_nonneg Q x) _)
      (Real.rpow_nonneg (sG_nonneg Q y) _)) he.ne']

theorem sPhi_mem (he : 0 < sE Q) : sPhi Q he ∈ (strassen K I).spectralPoints :=
  fun _ _ h => Real.rpow_le_rpow (sG_nonneg Q _) (sG_mono Q h) (inv_nonneg.2 he.le)

/-- **A5（部分集合への正規化、原典 prices.tex L87–107）**：`I ⊕ C` 上の spectral point `Q` から、
外の者 `C` を次元 1 にした値 `G(T) = Q.F(ι T)` を `e = δ(I)` で正規化した `G^{1/e}` は
`I` 上の spectral point。
原典に無い限定（備考）：部分集合を `I ⊕ C` の左の成分として与える（一般の有限の者の集合からは
`comap` で同値に沿って移す）。`e > 0` を仮定（`e = 0` なら正規化できない）。`I` は 2 者以上。 -/
noncomputable def normalize (he : 0 < sE Q) : SpectralPoint K I :=
  ofHom (sPhi Q he) (sPhi_mem Q he)

theorem normalize_F (he : 0 < sE Q) {n : I → ℕ} (T : Tensor K n) :
    (normalize Q he).F T = Q.F (sEmbed C T) ^ (sE Q)⁻¹ := rfl

/-- **A6**：正規化した spectral point の線の距離は、元の距離を `e = δ(I)` で割ったもの。 -/
theorem normalize_d (he : 0 < sE Q) (a b : I) :
    (normalize Q he).d a b = Q.d (Sum.inl a) (Sum.inl b) / sE Q := by
  have h1 : 1 ≤ Q.F (wire K (Sum.inl a : I ⊕ C) (Sum.inl b) 2) := Q.F_wire_ge_one _ _ one_le_two
  show Real.logb 2 ((normalize Q he).F (wire K a b 2)) =
    Real.logb 2 (Q.F (wire K (Sum.inl a : I ⊕ C) (Sum.inl b) 2)) / sE Q
  rw [normalize_F, F_sEmbed_wire, Real.logb_rpow_eq_mul_logb_of_pos (by linarith), inv_mul_eq_div]

end Normalize

/-! ### A7：4 者の上の一様な一意性（コンパクト性） -/

section CompactD

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- 写し（元：TensorCompact.lean の `eval`）。スペクトル点を形つきテンソルの上の実数値関数と見る。 -/
def evalF (P : SpectralPoint K J) : Idx K J → ℝ := fun σ => P.F σ.2

/-- 写し（元：TensorCompact.lean の `IsSpec`）。 -/
def IsSpecF (f : Idx K J → ℝ) : Prop :=
  (∀ σ, 0 ≤ f σ) ∧
  (∀ (n' n : J → ℕ) (T' : Tensor K n') (T : Tensor K n), Restricts T' T → f ⟨n', T'⟩ ≤ f ⟨n, T⟩) ∧
  (∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m), f ⟨_, tprod T S⟩ = f ⟨n, T⟩ * f ⟨m, S⟩) ∧
  (∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m), f ⟨_, dsum T S⟩ = f ⟨n, T⟩ + f ⟨m, S⟩) ∧
  f ⟨_, unitT K⟩ = 1 ∧
  (∀ n : J → ℕ, f ⟨n, 0⟩ = 0)

/-- 写し（元：TensorCompact.lean の `ofIsSpec`）。 -/
def ofIsSpecF (f : Idx K J → ℝ) (hf : IsSpecF f) : SpectralPoint K J where
  F := fun {n} T => f ⟨n, T⟩
  nonneg := fun T => hf.1 ⟨_, T⟩
  mono := fun T' T h => hf.2.1 _ _ T' T h
  mul := fun T S => hf.2.2.1 _ _ T S
  add := fun T S => hf.2.2.2.1 _ _ T S
  unit := hf.2.2.2.2.1
  zero := hf.2.2.2.2.2

/-- 写し（元：TensorCompact.lean の `range_eval`）。 -/
theorem range_evalF : Set.range (evalF (K := K) (J := J)) = {f | IsSpecF f} := by
  ext f
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨fun σ => P.nonneg σ.2, fun _ _ T' T h => P.mono T' T h, fun _ _ T S => P.mul T S,
      fun _ _ T S => P.add T S, P.unit, P.zero⟩
  · intro hf
    exact ⟨ofIsSpecF f hf, funext fun σ => rfl⟩

/-- 写し（元：TensorCompact.lean の `isClosed_specSet`）。 -/
theorem isClosed_isSpecF : IsClosed {f : Idx K J → ℝ | IsSpecF f} := by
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

/-- 写し（元：TensorCompact.lean の `isCompact_range_eval`）。 -/
theorem isCompact_range_evalF : IsCompact (Set.range (evalF (K := K) (J := J))) := by
  refine (isCompact_univ_pi fun σ : Idx K J => isCompact_Icc
    (a := (0 : ℝ)) (b := ∏ j, (σ.1 j : ℝ))).of_isClosed_subset ?_ ?_
  · rw [range_evalF]; exact isClosed_isSpecF
  · rintro _ ⟨P, rfl⟩ σ _
    exact ⟨P.nonneg _, P.F_le_card _⟩

/-- 写し（元：TensorCompact.lean の `isCompact_range_dδ` の距離の成分だけ）。
距離の族の取りうる値の集合はコンパクト。 -/
theorem isCompact_range_d : IsCompact (Set.range fun P : SpectralPoint K J =>
    fun p : J × J => P.d p.1 p.2) := by
  have e : (Set.range fun P : SpectralPoint K J => fun p : J × J => P.d p.1 p.2) =
      (fun f : Idx K J → ℝ => fun p : J × J => Real.logb 2 (f ⟨_, wire K p.1 p.2 2⟩)) ''
        Set.range (evalF (K := K) (J := J)) := by
    rw [← Set.range_comp]; rfl
  rw [e]
  refine isCompact_range_evalF.image_of_continuousOn ?_
  have hne : ∀ f ∈ Set.range (evalF (K := K) (J := J)), ∀ p : J × J,
      f ⟨_, wire K p.1 p.2 2⟩ ≠ 0 := by
    rintro _ ⟨P, rfl⟩ p
    exact ne_of_gt (lt_of_lt_of_le one_pos (P.F_diag_ge_one' _ one_le_two))
  simp only [Real.logb]
  refine continuousOn_pi.mpr fun p => ?_
  exact ((continuous_apply _).continuousOn.log fun f hf => hne f hf _).div_const _

end CompactD

/-- **A7（計画の補題 U、4 者に正規化した形）**：`ε > 0` に対し `η > 0` が在って、`Fin 4` 上のどの
spectral point `Q`（者 `0, 1, 2, 3` を `a, b, p, q` と読む）、どの `t ∈ [0,1]` でも、
`p` が `a, b` を比 `t` で分け、`q` がほぼそうなら（誤差 `η`）、`d(p,q) < ε`。
証明：距離の組の集合のコンパクト性（`isCompact_range_d`）で、ずれの最小値が正であることを
`d_triangle` と `interval_point_unique` から示す。 -/
theorem uniform_between_four (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ (Q : SpectralPoint K (Fin 4)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      Q.d 0 2 = t * Q.d 0 1 → Q.d 2 1 = (1 - t) * Q.d 0 1 →
      Q.d 0 3 ≤ t * Q.d 0 1 + η → Q.d 3 1 ≤ (1 - t) * Q.d 0 1 + η → Q.d 2 3 < ε := by
  obtain ⟨D, hDd⟩ : ∃ D : Set (Fin 4 × Fin 4 → ℝ),
      D = Set.range fun Q : SpectralPoint K (Fin 4) => fun p : Fin 4 × Fin 4 => Q.d p.1 p.2 :=
    ⟨_, rfl⟩
  have hDc : IsCompact D := hDd ▸ isCompact_range_d
  obtain ⟨Z, hZd⟩ : ∃ Z : Set ((Fin 4 × Fin 4 → ℝ) × ℝ), Z = (D ×ˢ Set.Icc 0 1) ∩
      ({z | z.1 (0, 2) = z.2 * z.1 (0, 1)} ∩ ({z | z.1 (2, 1) = (1 - z.2) * z.1 (0, 1)} ∩
        {z | ε ≤ z.1 (2, 3)})) := ⟨_, rfl⟩
  have hZc : IsCompact Z := by
    rw [hZd]
    refine (hDc.prod isCompact_Icc).inter_right ?_
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  obtain ⟨f, hfd⟩ : ∃ f : (Fin 4 × Fin 4 → ℝ) × ℝ → ℝ, f = fun z =>
      max (z.1 (0, 3) - z.2 * z.1 (0, 1)) (z.1 (3, 1) - (1 - z.2) * z.1 (0, 1)) := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hfd]
    exact Continuous.max (by fun_prop) (by fun_prop)
  have hmem : ∀ (Q : SpectralPoint K (Fin 4)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      Q.d 0 2 = t * Q.d 0 1 → Q.d 2 1 = (1 - t) * Q.d 0 1 → ε ≤ Q.d 2 3 →
      ((fun p : Fin 4 × Fin 4 => Q.d p.1 p.2), t) ∈ Z := by
    intro Q t ht0 ht1 h1 h2 h3
    rw [hZd, hDd]
    exact ⟨⟨⟨Q, rfl⟩, ht0, ht1⟩, h1, h2, h3⟩
  have hfz : ∀ (Q : SpectralPoint K (Fin 4)) (t : ℝ),
      f ((fun p : Fin 4 × Fin 4 => Q.d p.1 p.2), t) =
        max (Q.d 0 3 - t * Q.d 0 1) (Q.d 3 1 - (1 - t) * Q.d 0 1) := by
    intro Q t; rw [hfd]
  have hpos : ∀ z ∈ Z, 0 < f z := by
    intro z hz
    rw [hZd, hDd] at hz
    obtain ⟨⟨⟨Q, hQ⟩, ht0, ht1⟩, h1, h2, h3⟩ := hz
    obtain ⟨D₀, t⟩ := z
    simp only [Set.mem_setOf_eq] at hQ ht0 ht1 h1 h2 h3
    subst hQ
    rw [hfz]
    by_contra hle
    push_neg at hle
    have hl1 := (max_le_iff.mp hle).1
    have hl2 := (max_le_iff.mp hle).2
    have htri := Q.d_triangle (a := 0) (b := 3) (c := 1) (by decide) (by decide) (by decide)
    have e1 : Q.d 0 3 = t * Q.d 0 1 := by linarith
    have e2 : Q.d 3 1 = (1 - t) * Q.d 0 1 := by linarith
    have h0 := Q.interval_point_unique (A := 0) (B := 1) (C := 2) (C' := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) ht0 ht1 h1 h2 e1 e2
    linarith
  by_cases hne : Z.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hZc.exists_isMinOn hne hfc.continuousOn
    have hm := hpos z₀ hz₀
    refine ⟨f z₀ / 2, by linarith, ?_⟩
    intro Q t ht0 ht1 h1 h2 h3 h4
    by_contra hge
    push_neg at hge
    have hz := hmem Q t ht0 ht1 h1 h2 hge
    have hle := isMinOn_iff.mp hmin _ hz
    rw [hfz] at hle
    have : max (Q.d 0 3 - t * Q.d 0 1) (Q.d 3 1 - (1 - t) * Q.d 0 1) ≤ f z₀ / 2 :=
      max_le (by linarith) (by linarith)
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro Q t ht0 ht1 h1 h2 _ _
    by_contra hge
    push_neg at hge
    exact hne ⟨_, hmem Q t ht0 ht1 h1 h2 hge⟩

/-! ### A8：一様な `UniformBetween`（`η` は者の集合にも spectral point にも依らない） -/

/-- **A8：区間点の一様な一意性**。`ε > 0` に対し `η > 0` が在って（`η` は `ε` と体 `K` だけで決まる）、
どの有限の者の集合 `J`、どの spectral point `P`、どの `a, b, p, q`、`R, t` でも、
`d(a,b) ≤ R`、`p` が `a, b` を比 `t` で分け、`d(a,q) ≤ t·d(a,b) + ηR`、`d(q,b) ≤ (1−t)·d(a,b) + ηR`
なら `d(p,q) ≤ εR`。
証明（計画 §3.4）：背理法。者の複製で `a, b, p, q` を相異なる者にし、同値 `Fin 4 ⊕ C ≃ J'` で
引き戻して `Fin 4` へ正規化（`normalize`、定数 `e = δ{a,b,p,q}`）。`d(p,q) ≤ e ≤ d(a,b) + d(p,q)`
（劣モジュラ性 `delta_submodular'` と `delta_triple_le_tree`）で尺度を直し、補題 U に矛盾。
原典に無い限定（備考）：者の型の宇宙 `Type u` を固定（`exists_separated` の延長が同じ宇宙に入る）。 -/
theorem uniform_between (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ {J : Type u} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) (R t : ℝ) (a b p q : J),
      P.d a b ≤ R → IsBetween P.d t p a b → P.d a q ≤ t * P.d a b + η * R →
      P.d q b ≤ (1 - t) * P.d a b + η * R → P.d p q ≤ ε * R := by
  obtain ⟨η₀, hη₀, hU⟩ := uniform_between_four (K := K) (ε / (1 + ε)) (by positivity)
  refine ⟨η₀ * ε, by positivity, ?_⟩
  intro J _ _ P R t a b p q hR hbet haq hqb
  obtain ⟨ht0, ht1, hap, hpb⟩ := hbet
  by_contra hlt
  push_neg at hlt
  have hR0 : 0 ≤ R := (P.d_nonneg a b).trans hR
  have hpq0 : 0 < P.d p q := lt_of_le_of_lt (mul_nonneg hε.le hR0) hlt
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ := exists_separated 4 P ![a, b, p, q]
  classical
  let e : Fin 4 ⊕ {j : J' // ¬ j ∈ Set.range g} ≃ J' :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range g))
  let Q : SpectralPoint K (Fin 4 ⊕ {j : J' // ¬ j ∈ Set.range g}) := comap P' e
  have hQ : ∀ i k : Fin 4, Q.d (Sum.inl i) (Sum.inl k) = P.d (![a, b, p, q] i) (![a, b, p, q] k) :=
    fun i k => by rw [comap_d]; exact h3 i k
  have dab : Q.d (Sum.inl 0) (Sum.inl 1) = P.d a b := hQ 0 1
  have dap : Q.d (Sum.inl 0) (Sum.inl 2) = P.d a p := hQ 0 2
  have dpb : Q.d (Sum.inl 2) (Sum.inl 1) = P.d p b := hQ 2 1
  have dpq : Q.d (Sum.inl 2) (Sum.inl 3) = P.d p q := hQ 2 3
  have daq : Q.d (Sum.inl 0) (Sum.inl 3) = P.d a q := hQ 0 3
  have dqb : Q.d (Sum.inl 3) (Sum.inl 1) = P.d q b := hQ 3 1
  -- 正規化の定数 `E = δ{a,b,p,q}` の上下の評価
  have hE1 : P.d p q ≤ sE Q := by
    rw [← dpq]
    exact Q.diam_le_delta (Finset.mem_map_of_mem _ (Finset.mem_univ _))
      (Finset.mem_map_of_mem _ (Finset.mem_univ _))
  have hEpos : 0 < sE Q := lt_of_lt_of_le hpq0 hE1
  have hUn : ({Sum.inl 0, Sum.inl 2, Sum.inl 1} ∪ {Sum.inl 2, Sum.inl 3} :
      Finset (Fin 4 ⊕ {j : J' // ¬ j ∈ Set.range g})) =
      Finset.univ.map Function.Embedding.inl := by
    ext x
    rcases x with i | c
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Finset.mem_map, Finset.mem_univ, Function.Embedding.inl_apply, true_and, exists_eq]
      fin_cases i <;> decide
    · simp
  have hIn : ({Sum.inl 0, Sum.inl 2, Sum.inl 1} ∩ {Sum.inl 2, Sum.inl 3} :
      Finset (Fin 4 ⊕ {j : J' // ¬ j ∈ Set.range g})) = {Sum.inl 2} := by
    ext x
    rcases x with i | c
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
      fin_cases i <;> decide
    · simp
  have hsub := Q.delta_submodular' (A := {Sum.inl 0, Sum.inl 2, Sum.inl 1})
    (B := {Sum.inl 2, Sum.inl 3}) (by rw [hIn]; exact Finset.singleton_nonempty _)
  rw [hUn, hIn] at hsub
  have htree := Q.delta_triple_le_tree (a := Sum.inl 0) (b := Sum.inl 2) (c := Sum.inl 1)
    (by simp) (by simp) (by simp)
  have hδ2 := Q.delta_nonneg {Sum.inl 2}
  have hpair : Q.δ {Sum.inl 2, Sum.inl 3} = Q.d (Sum.inl 2) (Sum.inl 3) := Q.delta_pair _ _
  have hE2 : sE Q ≤ R + P.d p q := by
    have : sE Q ≤ P.d a p + P.d p b + P.d p q := by
      unfold sE; rw [← dap, ← dpb, ← dpq]; linarith
    linarith
  have hεE : ε * R ≤ sE Q := by linarith
  -- 正規化して補題 U を当てる
  let N := normalize Q hEpos
  have hN : ∀ i k : Fin 4, N.d i k = Q.d (Sum.inl i) (Sum.inl k) / sE Q :=
    fun i k => normalize_d Q hEpos i k
  have hres := hU N t ht0 ht1
    (by rw [hN, hN, dap, dab, hap]; ring)
    (by rw [hN, hN, dpb, dab, hpb]; ring)
    (by
      rw [hN, hN, daq, dab, div_le_iff₀ hEpos]
      have : (t * (P.d a b / sE Q) + η₀) * sE Q = t * P.d a b + η₀ * sE Q := by
        field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hεE hη₀.le])
    (by
      rw [hN, hN, dqb, dab, div_le_iff₀ hEpos]
      have : ((1 - t) * (P.d a b / sE Q) + η₀) * sE Q = (1 - t) * P.d a b + η₀ * sE Q := by
        field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hεE hη₀.le])
  rw [hN, dpq, div_lt_div_iff₀ hEpos (by positivity)] at hres
  nlinarith [mul_le_mul_of_nonneg_left hE2 hε.le]

/-- **どの spectral point の線の距離も `UniformBetween` を満たす**（`uniform_between` の系。
`η` は `P` にも `J` にも依らずに取れる）。原典に無い限定は `uniform_between` と同じ。 -/
theorem spectral_uniformBetween {J : Type u} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) :
    UniformBetween P.d := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := uniform_between (K := K) ε hε
  exact ⟨η, hη, fun R t a b p q => h P R t a b p q⟩

end MidpointA

end DIMENTION.TensorGeodesic
