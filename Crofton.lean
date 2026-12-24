import Mathlib

/-!
# ユークリッドの値段が切断ランクの平均と一致する所では、新しい障害は出ない

出典：Euclidean geometry in the asymptotic spectrum of tensors（openai/math、2026-11-24）
intro.tex L101–108：切断ごとの行列ランクの対数を超平面の切断で積分すると、
線（wire）では長さ、共有ラベル Δ_S では平均幅に戻る。L110–119：ただしこの平均自体は
スペクトル点ではない（直和で加法性が壊れる）。

ここで示すのは次の一点（私の組み立て。原典にこの形の主張は無い）。
テンソル T, T' の両方で `log F(T) = Σ_A c_A · r_A(T)`（c_A ≥ 0、r_A は切断 A の対数ランク）
が成り立つなら、`log F(T') < log F(T)` から、ある切断 A で `r_A(T') < r_A(T)` が出る。
つまり F による障害は、切断ランク（既知のスペクトル点）の一つが既に与えている。

原典にない限定：
* 切断の族は有限集合 `s` にした。原典の積分（Crofton 型）は、有限個の切断への重み付けで
  近似したものとして扱う。極限の議論は Lean にしていない。
* 「線と共有ラベルのテンソル積では一致が成り立つ」こと（両辺が ⊗ で乗法的）は私の読みで、
  Lean にしていない。直和では一致しないので、この補題は直和を含むテンソルには使えない。
-/

namespace DIMENTION

/-- 非負の重みの和として値が書ける二つの対象では、値の大小はどれか一つの項の大小から来る。 -/
theorem exists_cut_of_lt {ι : Type*} (s : Finset ι) (c r r' : ι → ℝ)
    (hc : ∀ A ∈ s, 0 ≤ c A)
    (hlt : ∑ A ∈ s, c A * r' A < ∑ A ∈ s, c A * r A) :
    ∃ A ∈ s, r' A < r A := by
  obtain ⟨A, hA, h⟩ := Finset.exists_lt_of_sum_lt hlt
  refine ⟨A, hA, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_left hle (hc A hA)))

end DIMENTION
