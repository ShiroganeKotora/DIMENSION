import Mathlib

/-!
# 1 次元では、釣り合った切断のどれかで a_C が小さくなる

出典の文脈：Paths, trees and grids separate Valiant's hierarchy（openai/math、2026-11-24）
cuts.tex 式 (cut)・(move)。原典は辺ごとに ℝ^e の直交軸を使い ‖a_C‖² = |∂C| を得る。
ここでは「配置を 1 次元に押し込めたら、この節約はどうなるか」を問う（私の問い）。

各辺の両端を ±u に置くと、頂点ベクトル a_v の総和は 0 で、|a_v| ≤ deg(v)。
次の定理は、総和 0・各項の絶対値 ≤ D の実数を、どの個数 j でも、和の絶対値 ≤ D の
部分集合として選べることを示す（1 次元の Steinitz 型の補題。私の組み立て）。
したがって 1 次元の配置では、大きさ j の C で |a_C| ≤ D となるものが必ずあり、
節約の速さ ‖a_C‖ は切断の太さ √|∂C| に比例できない。

原典にない限定：
* 高次元（ℝ^k）の Steinitz の補題（並べ替えの途中和は k·D 以下）は Lean にしていない。
  ℝ^k では |a_C| ≤ k·D になる、という次元の評価は既知の定理の引用で、ここでは未形式化。
* 「両端を ±u に置く」配置に限る。端点を任意の点に置く一般の配置は扱わない。
-/

namespace DIMENTION

theorem exists_small_subset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) (D : ℝ)
    (hsum : ∑ x ∈ s, f x = 0) (hD : ∀ x ∈ s, |f x| ≤ D) (hD0 : 0 ≤ D) :
    ∀ j ≤ s.card, ∃ C ⊆ s, C.card = j ∧ |∑ x ∈ C, f x| ≤ D := by
  intro j
  induction j with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, rfl, by simpa using hD0⟩
  | succ j ih =>
    intro hj
    obtain ⟨C, hCs, hCc, hCb⟩ := ih (by omega)
    have hout : ∑ x ∈ s \ C, f x = -∑ x ∈ C, f x := by
      have := Finset.sum_sdiff hCs (f := f)
      linarith
    have hne : (s \ C).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hCs]; omega
    -- 和の符号と逆向きの要素を一つ足す
    have key : ∃ y ∈ s \ C, |∑ x ∈ C, f x + f y| ≤ D := by
      rcases le_or_gt (∑ x ∈ C, f x) 0 with h | h
      · -- 外側の和 ≥ 0 なので、値 ≥ 0 の要素がある
        obtain ⟨y, hy, hy0⟩ : ∃ y ∈ s \ C, 0 ≤ f y := by
          by_contra hc
          push Not at hc
          have : ∑ x ∈ s \ C, f x < 0 := Finset.sum_neg (fun x hx => hc x hx) hne
          linarith
        refine ⟨y, hy, ?_⟩
        have hyD := hD y (Finset.mem_sdiff.mp hy).1
        rw [abs_le] at hCb hyD ⊢
        constructor <;> linarith
      · -- 外側の和 < 0 なので、値 < 0 の要素がある
        obtain ⟨y, hy, hy0⟩ : ∃ y ∈ s \ C, f y < 0 := by
          by_contra hc
          push Not at hc
          have : 0 ≤ ∑ x ∈ s \ C, f x := Finset.sum_nonneg (fun x hx => hc x hx)
          linarith
        refine ⟨y, hy, ?_⟩
        have hyD := hD y (Finset.mem_sdiff.mp hy).1
        rw [abs_le] at hCb hyD ⊢
        constructor <;> linarith
    obtain ⟨y, hy, hyb⟩ := key
    have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
    refine ⟨insert y C, Finset.insert_subset (Finset.mem_sdiff.mp hy).1 hCs, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hyC, hCc]
    · rw [Finset.sum_insert hyC, add_comm]; exact hyb

end DIMENTION
