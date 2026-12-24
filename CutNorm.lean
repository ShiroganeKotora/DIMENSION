import Mathlib

/-!
# 辺ごとに直交軸を与えたときの切断ベクトルの長さ

出典：Paths, trees and grids separate Valiant's hierarchy（openai/math、2026-11-24）
cuts.tex「Fixed terminals and movable supply sites」、式 (cut)：‖a_C‖² = |∂C|。
原典では辺 e ごとに ℝ^e の座標軸を一本ずつ与え、両端を ±(単位ベクトル) に置く。
頂点集合 C の端点ベクトルを足すと、内部の辺は打ち消し合い、切断を渡る辺だけが
符号つきの単位ベクトルとして残る。

ここでは「残ったベクトル」を、切断辺の集合 `s` の上で値 ±1、それ以外で 0 をとる
ベクトルとして与え、その長さの二乗が `s` の個数になることを示す。

原典にない限定：
* 「内部の辺が打ち消し合い、切断辺だけが残る」段は Lean にしていない（原典の 1 行の議論）。
  ここで扱うのは残ったベクトルの長さだけ。
-/

namespace DIMENTION

/-- 切断辺の集合 `s` の上で ±1、外で 0 のベクトルは、長さの二乗が `s` の個数。 -/
theorem cutVector_norm_sq {e : ℕ} (s : Finset (Fin e)) (σ : Fin e → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ‖(WithLp.toLp 2 (fun i => if i ∈ s then σ i else 0) : EuclideanSpace ℝ (Fin e))‖ ^ 2
      = s.card := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h : ∀ i, ‖(if i ∈ s then σ i else 0 : ℝ)‖ ^ 2 = if i ∈ s then 1 else 0 := by
    intro i
    split_ifs
    · rcases hσ i with h | h <;> simp [h]
    · simp
  simp_rw [h]
  rw [Finset.sum_boole]
  simp

end DIMENTION
