import Mathlib

/-!
# 平面への制限が極小のまま残る条件

問い（DIMENTION\README.md「未解決の問い」）：ℝ^d 上の極小な値段 H_d を平面に制限したものは、
平面上でも極小か。

ここで示すのは次の 2 つ（私の組み立て。原典にこの形の主張は無い）。
1. `le_of_reflection`：位置について同時凸で、ある鏡映 R で不変なら、
   鏡映の平均 (x + Rx)/2（＝平面への直交射影）で値は増えない。
   出典の道具：同時凸性（Transfer、Cor. Invariant Hilbert-space functionals L1297–1302、
   土台論文 Prop. joint convexity）。
2. `restrict_minimal`：射影で値が増えず、平面上の汎関数を射影で引き戻しても
   d 次元側の候補に入るなら、極小な H の制限は平面でも極小。

原典にない限定：
* 「汎関数」は配置（テンソル×位置）の集合の上の実数値関数として抽象化した。
  modular であること・同次性などは集合 `SX`・`SY` に入るかどうかとしてまとめ、中身は扱わない。
* 引き戻し G∘π が modular な候補に入ること（`hpull`）は仮定。点の並びに重複を許せば
  成り立つと私は読む（main.tex L758）が、Lean にはしていない。
* 鏡映不変性（`hR`）は、Lemma Aplane の極小な H については原典に書かれていない。
-/

namespace DIMENTION

/-- 鏡映 `R` で不変な同時凸関数は、鏡映の平均 `(x + R x)/2` で値が増えない。 -/
theorem le_of_reflection {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : (ι → E) → ℝ) (hH : ConvexOn ℝ Set.univ H)
    (R : E →ₗ[ℝ] E) (hR : ∀ x, H (fun i => R (x i)) = H x) (x : ι → E) :
    H (fun i => (1 / 2 : ℝ) • (x i + R (x i))) ≤ H x := by
  have h := hH.2 (Set.mem_univ x) (Set.mem_univ (fun i => R (x i)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (fun i => (1 / 2 : ℝ) • (x i + R (x i))) =
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (fun i => R (x i)) := by
    funext i
    simp [smul_add]
  rw [heq]
  refine h.trans (le_of_eq ?_)
  rw [hR]
  simp only [smul_eq_mul]
  ring

/-- 射影 `ι ∘ π` で値が増えず、平面の候補の引き戻しが d 次元の候補に入るなら、
極小な `H` の平面への制限 `H ∘ ι` も平面で極小。 -/
theorem restrict_minimal {X Y : Type*} (ι : Y → X) (π : X → Y)
    (hπι : ∀ y, π (ι y) = y)
    (SX : Set (X → ℝ)) (SY : Set (Y → ℝ))
    (hpull : ∀ G ∈ SY, G ∘ π ∈ SX)
    (H : X → ℝ) (hmin : ∀ G ∈ SX, G ≤ H → G = H)
    (hmono : ∀ x, H (ι (π x)) ≤ H x) :
    ∀ G ∈ SY, G ≤ H ∘ ι → G = H ∘ ι := by
  intro G hG hle
  have h1 : G ∘ π ≤ H := fun x => (hle (π x)).trans (hmono x)
  have h2 := hmin _ (hpull G hG) h1
  funext y
  have := congrFun h2 (ι y)
  simpa [hπι] using this

end DIMENTION
