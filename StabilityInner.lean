import Mathlib

/-!
# 内積空間での桂馬の対の安定性（誤差は ε に比例）

出典：`DIMENTION/STABILITY_NOTES.md` §2（内積空間では `d(A,F)² ≥ 5 − 27ε`）。
6 点は平面の格子の `A=(0,0), B=(1,0), C=(2,0), D=(0,1), E'=(1,1), F=(2,1)` にあたる。

記録の証明は、余り `D5 = ‖v2 + v3‖²`（`v2 = D − 2E' + F`、`v3 = A − B − D + E'`）を
`2‖v2‖² + 2‖v3‖²` で抑え、各余りの誤差を別々に足して 27 を得る。
ここでは同じ不等式を `d(A,F)² = (距離の二乗の一次式) + ‖v2 − v3‖²` という恒等式にまとめ、
同じ辺の誤差を打ち消してから足すので、定数は 23 になる（`knight_lower_inner_23`）。
-/

namespace DIMENTION.StabilityInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 平行四辺形 `A, B, F, E'` の恒等式。余りは `‖A − B − E' + F‖²`。 -/
theorem dist_sq_upper_identity (A B E' F : E) :
    dist A F ^ 2 = dist A B ^ 2 + dist B F ^ 2 + dist E' F ^ 2 + dist A E' ^ 2
      - dist B E' ^ 2 - ‖(A - E') - (B - E') + (F - E')‖ ^ 2 := by
  have h1 : A - F = (A - E') - (F - E') := by abel
  have h2 : A - B = (A - E') - (B - E') := by abel
  have h3 : B - F = (B - E') - (F - E') := by abel
  rw [dist_comm E' F]
  simp only [dist_eq_norm]
  rw [h1, h2, h3]
  generalize A - E' = a
  generalize B - E' = b
  generalize F - E' = f
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_sub_left]
  ring

/-- 下界に使う恒等式。余りは `‖v2 − v3‖²`（`v2 = D − 2E' + F`、`v3 = A − B − D + E'`）。 -/
theorem dist_sq_lower_identity (A B D E' F : E) :
    dist A F ^ 2 = 3 * dist A E' ^ 2 + dist B F ^ 2 + 2 * dist D F ^ 2 + 2 * dist B D ^ 2
      - dist A B ^ 2 - 3 * dist E' F ^ 2 - 3 * dist B E' ^ 2 - 6 * dist D E' ^ 2
      - 2 * dist A D ^ 2
      + ‖((D - E') + (F - E')) - ((A - E') - (B - E') - (D - E'))‖ ^ 2 := by
  have h1 : A - F = (A - E') - (F - E') := by abel
  have h2 : A - B = (A - E') - (B - E') := by abel
  have h3 : B - F = (B - E') - (F - E') := by abel
  have h4 : D - F = (D - E') - (F - E') := by abel
  have h5 : B - D = (B - E') - (D - E') := by abel
  have h6 : A - D = (A - E') - (D - E') := by abel
  rw [dist_comm E' F]
  simp only [dist_eq_norm]
  rw [h1, h2, h3, h4, h5, h6]
  generalize A - E' = a
  generalize B - E' = b
  generalize D - E' = d
  generalize F - E' = f
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_sub_left, inner_sub_right,
    inner_add_left]
  rw [real_inner_comm a d, real_inner_comm b d, real_inner_comm a f, real_inner_comm b f,
    real_inner_comm d f, real_inner_self_eq_norm_sq d]
  ring

/-- 下界の良い定数版：`5 − 23ε ≤ d(A,F)²`。使う仮定だけを置いた形（`C` は現れない）。 -/
theorem knight_lower_inner_23 (A B D E' F : E) (ε : ℝ)
    (hAB : |dist A B ^ 2 - 1| ≤ ε)
    (hDE : |dist D E' ^ 2 - 1| ≤ ε) (hEF : |dist E' F ^ 2 - 1| ≤ ε)
    (hAD : |dist A D ^ 2 - 1| ≤ ε) (hBE : |dist B E' ^ 2 - 1| ≤ ε)
    (hDF : |dist D F ^ 2 - 4| ≤ ε)
    (hAE : |dist A E' ^ 2 - 2| ≤ ε) (hBD : |dist B D ^ 2 - 2| ≤ ε)
    (hBF : |dist B F ^ 2 - 2| ≤ ε) :
    5 - 23 * ε ≤ dist A F ^ 2 := by
  rw [abs_le] at hAB hDE hEF hAD hBE hDF hAE hBD hBF
  have h := dist_sq_lower_identity A B D E' F
  have h0 := sq_nonneg ‖((D - E') + (F - E')) - ((A - E') - (B - E') - (D - E'))‖
  linarith [hAB.2, hDE.2, hEF.2, hAD.2, hBE.2, hDF.1, hAE.1, hBD.1, hBF.1]

/-- 内積空間では、下からの誤差も `ε` に比例する。`_` で始まる仮定は使わない。 -/
theorem knight_lower_inner (A B C D E' F : E) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hAB : |dist A B ^ 2 - 1| ≤ ε) (_hBC : |dist B C ^ 2 - 1| ≤ ε)
    (hDE : |dist D E' ^ 2 - 1| ≤ ε) (hEF : |dist E' F ^ 2 - 1| ≤ ε)
    (hAD : |dist A D ^ 2 - 1| ≤ ε) (hBE : |dist B E' ^ 2 - 1| ≤ ε)
    (_hCF : |dist C F ^ 2 - 1| ≤ ε)
    (_hAC : |dist A C ^ 2 - 4| ≤ ε) (hDF : |dist D F ^ 2 - 4| ≤ ε)
    (hAE : |dist A E' ^ 2 - 2| ≤ ε) (hBD : |dist B D ^ 2 - 2| ≤ ε)
    (hBF : |dist B F ^ 2 - 2| ≤ ε) (_hCE : |dist C E' ^ 2 - 2| ≤ ε) :
    5 - 27 * ε ≤ dist A F ^ 2 := by
  have h := knight_lower_inner_23 A B D E' F ε hAB hDE hEF hAD hBE hDF hAE hBD hBF
  linarith

/-- 上界。使う仮定は `AB, E'F, BE', AE', BF` の 5 個だけ。 -/
theorem knight_upper_inner (A B C D E' F : E) (ε : ℝ) (_hε0 : 0 ≤ ε)
    (hAB : |dist A B ^ 2 - 1| ≤ ε) (_hBC : |dist B C ^ 2 - 1| ≤ ε)
    (_hDE : |dist D E' ^ 2 - 1| ≤ ε) (hEF : |dist E' F ^ 2 - 1| ≤ ε)
    (_hAD : |dist A D ^ 2 - 1| ≤ ε) (hBE : |dist B E' ^ 2 - 1| ≤ ε)
    (_hCF : |dist C F ^ 2 - 1| ≤ ε)
    (_hAC : |dist A C ^ 2 - 4| ≤ ε) (_hDF : |dist D F ^ 2 - 4| ≤ ε)
    (hAE : |dist A E' ^ 2 - 2| ≤ ε) (_hBD : |dist B D ^ 2 - 2| ≤ ε)
    (hBF : |dist B F ^ 2 - 2| ≤ ε) (_hCE : |dist C E' ^ 2 - 2| ≤ ε) :
    dist A F ^ 2 ≤ 5 + 5 * ε := by
  rw [abs_le] at hAB hEF hBE hAE hBF
  have h := dist_sq_upper_identity A B E' F
  have h0 := sq_nonneg ‖(A - E') - (B - E') + (F - E')‖
  linarith [hAB.2, hEF.2, hBE.1, hAE.2, hBF.2]

/-- 内積空間での安定性：誤差は両側とも `ε` に比例する。 -/
theorem knight_stable_inner (A B C D E' F : E) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hAB : |dist A B ^ 2 - 1| ≤ ε) (hBC : |dist B C ^ 2 - 1| ≤ ε)
    (hDE : |dist D E' ^ 2 - 1| ≤ ε) (hEF : |dist E' F ^ 2 - 1| ≤ ε)
    (hAD : |dist A D ^ 2 - 1| ≤ ε) (hBE : |dist B E' ^ 2 - 1| ≤ ε)
    (hCF : |dist C F ^ 2 - 1| ≤ ε)
    (hAC : |dist A C ^ 2 - 4| ≤ ε) (hDF : |dist D F ^ 2 - 4| ≤ ε)
    (hAE : |dist A E' ^ 2 - 2| ≤ ε) (hBD : |dist B D ^ 2 - 2| ≤ ε)
    (hBF : |dist B F ^ 2 - 2| ≤ ε) (hCE : |dist C E' ^ 2 - 2| ≤ ε) :
    |dist A F ^ 2 - 5| ≤ 27 * ε := by
  have h1 := knight_lower_inner A B C D E' F ε hε0 hAB hBC hDE hEF hAD hBE hCF hAC hDF
    hAE hBD hBF hCE
  have h2 := knight_upper_inner A B C D E' F ε hε0 hAB hBC hDE hEF hAD hBE hCF hAC hDF
    hAE hBD hBF hCE
  rw [abs_le]
  constructor <;> linarith

end DIMENTION.StabilityInner
