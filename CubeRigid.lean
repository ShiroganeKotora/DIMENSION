import Mathlib

/-!
# 箱の対角線の剛性（両側から挟む形）

箱の座標での対応（`a, b, c` は辺の長さ）：
`o=(0,0,0)`、`s=(a,-b,0)`、`t=(-a,b,0)`、`p=(a,b,0)`、`g=(a,b,c)`、`h=(a,b,-c)`。
`o` は `s, t` の中点、`p` は `g, h` の中点。
-/

namespace DIMENTION.CubeRigid

/-- 中点不等式を満たす点（`DIMENTION/CubeDefect.lean` の `IsMid` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- 対角線の上からの評価：`o` が `s, t` の中点なら `|go|² ≤ a² + b² + c²`。 -/
theorem diag_le_of_two_sided {X : Type*} [MetricSpace X] (o s t g : X) (a b c : ℝ)
    (hm : IsMid o s t)
    (hst : dist s t ^ 2 = 4 * a ^ 2 + 4 * b ^ 2)
    (hgs : dist g s ^ 2 = 4 * b ^ 2 + c ^ 2)
    (hgt : dist g t ^ 2 = 4 * a ^ 2 + c ^ 2) :
    dist g o ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have h := hm g
  linarith

/-- 鏡像の対の対角線の和の下からの評価：`p` が `g, h` の中点の場合。 -/
theorem diag_sum_ge_of_mirror {X : Type*} [MetricSpace X] (o p g h : X) (a b c : ℝ)
    (hm : IsMid p g h)
    (hop : dist o p ^ 2 = a ^ 2 + b ^ 2)
    (hgh : dist g h ^ 2 = 4 * c ^ 2) :
    2 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ dist o g ^ 2 + dist o h ^ 2 := by
  have h' := hm o
  linarith

/-- 上下の評価を合わせると、対角線の長さはユークリッドの値に一致する。 -/
theorem diag_eq_of_two_sided {X : Type*} [MetricSpace X] (o s t p g h : X) (a b c : ℝ)
    (hmo : IsMid o s t) (hmp : IsMid p g h)
    (hst : dist s t ^ 2 = 4 * a ^ 2 + 4 * b ^ 2)
    (hgs : dist g s ^ 2 = 4 * b ^ 2 + c ^ 2)
    (hgt : dist g t ^ 2 = 4 * a ^ 2 + c ^ 2)
    (hhs : dist h s ^ 2 = 4 * b ^ 2 + c ^ 2)
    (hht : dist h t ^ 2 = 4 * a ^ 2 + c ^ 2)
    (hop : dist o p ^ 2 = a ^ 2 + b ^ 2)
    (hgh : dist g h ^ 2 = 4 * c ^ 2) :
    dist o g ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 := diag_le_of_two_sided o s t g a b c hmo hst hgs hgt
  have h2 := diag_le_of_two_sided o s t h a b c hmo hst hhs hht
  have h3 := diag_sum_ge_of_mirror o p g h a b c hmp hop hgh
  rw [dist_comm g o] at h1
  rw [dist_comm h o] at h2
  linarith

/-- 端点 `o` が塊の面の中央にある対角線（立方体の、塊の中心を通らない対角線）の版。
`g` と鏡像 `h` とで、`o` をはさむ対 `(s,t)`・`(s',t')` が別になる。
座標での対応：o=(0,0,c)、s=(a,−b,c)、t=(−a,b,c)、s'=(a,b,c)、t'=(−a,−b,c)、
g=(a,b,0)、h=(a,−b,0)、p=(a,0,0)。 -/
theorem diag_eq_of_two_frames {X : Type*} [MetricSpace X] (o s t s' t' p g h : X) (a b c : ℝ)
    (hmo : IsMid o s t) (hmo' : IsMid o s' t') (hmp : IsMid p g h)
    (hst : dist s t ^ 2 = 4 * a ^ 2 + 4 * b ^ 2)
    (hgs : dist g s ^ 2 = 4 * b ^ 2 + c ^ 2)
    (hgt : dist g t ^ 2 = 4 * a ^ 2 + c ^ 2)
    (hst' : dist s' t' ^ 2 = 4 * a ^ 2 + 4 * b ^ 2)
    (hhs : dist h s' ^ 2 = 4 * b ^ 2 + c ^ 2)
    (hht : dist h t' ^ 2 = 4 * a ^ 2 + c ^ 2)
    (hop : dist o p ^ 2 = a ^ 2 + c ^ 2)
    (hgh : dist g h ^ 2 = 4 * b ^ 2) :
    dist o g ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 := diag_le_of_two_sided o s t g a b c hmo hst hgs hgt
  have h2 := diag_le_of_two_sided o s' t' h a b c hmo' hst' hhs hht
  have h3 := diag_sum_ge_of_mirror o p g h a c b hmp hop hgh
  rw [dist_comm g o] at h1
  rw [dist_comm h o] at h2
  linarith

/-- 内積空間では実際の中点が `IsMid` を満たす（中線定理）。 -/
theorem inner_isMid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    IsMid ((1 / 2 : ℝ) • (x + y)) x y := by
  intro z
  have h := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have h1 : (z - x) + (z - y) = (2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by module
  have h2 : (z - x) - (z - y) = y - x := by abel
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [dist_comm x y]
  simp only [dist_eq_norm]
  nlinarith [h]

/-- `diag_eq_of_two_sided` の仮定が同時に成り立つことの証人（3 次元ユークリッド空間の箱）。 -/
theorem euclid_two_sided (a b c : ℝ) :
    let o : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let s : EuclideanSpace ℝ (Fin 3) := !₂[a, -b, 0]
    let t : EuclideanSpace ℝ (Fin 3) := !₂[-a, b, 0]
    let p : EuclideanSpace ℝ (Fin 3) := !₂[a, b, 0]
    let g : EuclideanSpace ℝ (Fin 3) := !₂[a, b, c]
    let h : EuclideanSpace ℝ (Fin 3) := !₂[a, b, -c]
    IsMid o s t ∧ IsMid p g h ∧
    dist s t ^ 2 = 4 * a ^ 2 + 4 * b ^ 2 ∧
    dist g s ^ 2 = 4 * b ^ 2 + c ^ 2 ∧
    dist g t ^ 2 = 4 * a ^ 2 + c ^ 2 ∧
    dist h s ^ 2 = 4 * b ^ 2 + c ^ 2 ∧
    dist h t ^ 2 = 4 * a ^ 2 + c ^ 2 ∧
    dist o p ^ 2 = a ^ 2 + b ^ 2 ∧
    dist g h ^ 2 = 4 * c ^ 2 := by
  intro o s t p g h
  have ho : o = (1 / 2 : ℝ) • (s + t) := by
    ext i; fin_cases i <;> simp [o, s, t]
  have hp : p = (1 / 2 : ℝ) • (g + h) := by
    ext i; fin_cases i <;> simp [p, g, h] <;> ring
  refine ⟨ho ▸ inner_isMid s t, hp ▸ inner_isMid g h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)] <;>
    simp [o, s, t, p, g, h, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> ring

end DIMENTION.CubeRigid
