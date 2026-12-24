import Mathlib

/-!
# 中点の誤差つき剛性

両端からの距離の二乗が中点の値から `ε` 以内の点は、中点不等式を満たす点から
距離の二乗で `5ε/4` 以内にある（`approx_mid_close`）。
これを使い、平面格子の桂馬の位置の距離の二乗が `5` から `12√ε` 以内であることを示す
（`knight_stable`）。
-/

namespace DIMENTION.ApproxMid

/-- 中点不等式を満たす点（`DIMENTION/LatticeRigid.lean` の `IsMid` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある（`DIMENTION/LatticeRigid.lean` の `HasMid` の写し）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

variable {X : Type*} [MetricSpace X]

/-- 四点不等式（`DIMENTION/LatticeRigid.lean` の `quad_of_mid` の写し）。 -/
theorem quad_of_mid (hX : HasMid X) (A B C D : X) :
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 := by
  obtain ⟨m, hm⟩ := hX A C
  have hB := hm B
  have hD := hm D
  have ht : dist B D ≤ dist B m + dist D m := dist_triangle_right B D m
  have hs : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ht 2
  rw [dist_comm A B, dist_comm C D]
  nlinarith [sq_nonneg (dist B m - dist D m)]

/-- 両端からの距離の二乗が `ε` までずれた点は、中点不等式を満たす点に
距離の二乗で `5ε/4` 以内まで近い。 -/
theorem approx_mid_close (m m' x y : X) (L ε : ℝ) (hm' : IsMid m' x y)
    (hx : dist m x ^ 2 ≤ L ^ 2 / 4 + ε) (hy : dist m y ^ 2 ≤ L ^ 2 / 4 + ε)
    (hxy : L ^ 2 - ε ≤ dist x y ^ 2) : dist m m' ^ 2 ≤ (5 / 4) * ε := by
  have h := hm' m
  linarith

/-- 中点不等式を満たす点から `η` 以内の点は、`η` だけ甘い中点不等式を満たす。 -/
theorem approx_mid_ineq (m m' x y z : X) (η : ℝ) (hm' : IsMid m' x y)
    (hη : dist m m' ≤ η) :
    2 * (dist z m - η) ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2
      ∨ dist z m < η := by
  rcases lt_or_ge (dist z m) η with h | h
  · exact Or.inr h
  · left
    have ht : dist z m ≤ dist z m' + dist m m' := dist_triangle_right z m m'
    have hs : (dist z m - η) ^ 2 ≤ dist z m' ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h' := hm' z
    linarith

/-- `a ≤ b + e` から `b²` を下から押さえる実数の補題。 -/
private theorem sq_lower {a b e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h : a ≤ b + e) :
    a ^ 2 - 2 * (a * e) ≤ b ^ 2 := by
  rcases le_total a e with h1 | h1
  · have h2 := mul_nonneg ha (sub_nonneg.2 h1)
    have h3 := mul_nonneg ha he
    linarith [sq_nonneg b]
  · have h2 := pow_le_pow_left₀ (sub_nonneg.2 h1) (show a - e ≤ b by linarith) 2
    linarith [sq_nonneg e]

/-- 桂馬の位置の距離の安定性。6 点は平面格子の
`A=(0,0), B=(1,0), C=(2,0), D=(0,1), E=(1,1), F=(2,1)` にあたる。

上界側の誤差は `5ε` で、`√ε` の桁になるのは下界側だけである。
下界側の誤差が `√ε` の桁になるのは、格子点と真の中点のずれが `√ε` の桁だから。
これが最良かどうかは示していない。

名前が `_` で始まる仮定（`C` を含む距離と `BD`）は証明では使わない。 -/
theorem knight_stable (hX : HasMid X) (A B C D E F : X) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hAB : |dist A B ^ 2 - 1| ≤ ε) (_hBC : |dist B C ^ 2 - 1| ≤ ε)
    (hDE : |dist D E ^ 2 - 1| ≤ ε) (hEF : |dist E F ^ 2 - 1| ≤ ε)
    (hAD : |dist A D ^ 2 - 1| ≤ ε) (hBE : |dist B E ^ 2 - 1| ≤ ε)
    (_hCF : |dist C F ^ 2 - 1| ≤ ε)
    (_hAC : |dist A C ^ 2 - 4| ≤ ε) (hDF : |dist D F ^ 2 - 4| ≤ ε)
    (hAE : |dist A E ^ 2 - 2| ≤ ε) (_hBD : |dist B D ^ 2 - 2| ≤ ε)
    (hBF : |dist B F ^ 2 - 2| ≤ ε) (_hCE : |dist C E ^ 2 - 2| ≤ ε) :
    |dist A F ^ 2 - 5| ≤ 12 * Real.sqrt ε := by
  rw [abs_le] at hAB hDE hEF hAD hBE hDF hAE hBF
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hεs : ε ≤ Real.sqrt ε := by nlinarith
  rw [abs_le]
  constructor
  · obtain ⟨m, hm⟩ := hX D F
    have hc : dist E m ^ 2 ≤ (5 / 4) * ε :=
      approx_mid_close E m D F 2 ε hm (by rw [dist_comm E D]; linarith)
        (by linarith) (by linarith)
    have hA := hm A
    have he : dist E m ≤ 9 / 8 * Real.sqrt ε :=
      abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
    have ha : dist A E ≤ 7 / 4 :=
      abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
    have ht : dist A E ≤ dist A m + dist E m := dist_triangle_right A E m
    have hp : dist A E * dist E m ≤ 7 / 4 * (9 / 8 * Real.sqrt ε) :=
      mul_le_mul ha he dist_nonneg (by norm_num)
    have hq : dist A E ^ 2 - 2 * (dist A E * dist E m) ≤ dist A m ^ 2 :=
      sq_lower dist_nonneg dist_nonneg ht
    linarith
  · have h := quad_of_mid hX A B F E
    rw [dist_comm F E, dist_comm E A] at h
    linarith

/-! ## 3×3×3 の格子の塊での安定性

格子点の写像 `f` について、`Local` な組（単位正方形の頂点どうし、または同じ格子直線の上の
点どうし）の距離の二乗だけが Euclid の値から `ε` 以内にあると仮定する。

既知との照合：`DIMENTION/LatticeRigid.lean` の `rep01`・`rep02`（桂馬）、`rep07`・`rep08`
（2×2 の対角線）、`rep03`〜`rep05`（空間対角線）は `ε = 0` の場合にあたる。 -/

/-- 格子点（座標 0, 1, 2。中心は (1,1,1)。`DIMENTION/LatticeRigid.lean` の `P` の写し）。 -/
abbrev P := Fin 3 × Fin 3 × Fin 3

/-- 座標の差の二乗和（整数値。`DIMENTION/LatticeRigid.lean` の `e2Z` の写し）。 -/
def e2Z (p q : P) : ℤ :=
  ((p.1 : ℕ) - (q.1 : ℕ) : ℤ) ^ 2 + ((p.2.1 : ℕ) - (q.2.1 : ℕ) : ℤ) ^ 2
    + ((p.2.2 : ℕ) - (q.2.2 : ℕ) : ℤ) ^ 2

/-- 座標の差の二乗和（実数値。`DIMENTION/LatticeRigid.lean` の `e2` の写し）。 -/
def e2 (p q : P) : ℝ := (e2Z p q : ℝ)

/-- 同じ単位正方形の面の頂点どうし、または同じ格子直線の上の点どうし
（`DIMENTION/LatticeRigid.lean` の `Local` の写し）。 -/
def Local (p q : P) : Prop :=
  (p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) ∧
  ((|((p.1 : ℕ) - (q.1 : ℕ) : ℤ)| ≤ 1 ∧ |((p.2.1 : ℕ) - (q.2.1 : ℕ) : ℤ)| ≤ 1 ∧
      |((p.2.2 : ℕ) - (q.2.2 : ℕ) : ℤ)| ≤ 1) ∨
    (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨
    (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2))

instance (p q : P) : Decidable (Local p q) := by unfold Local; infer_instance

/-- `Local` で座標の差の二乗和が `n` の組。 -/
private def LocN (n : ℕ) (p q : P) : Prop := Local p q ∧ e2Z p q = n

private instance (n : ℕ) (p q : P) : Decidable (LocN n p q) := by
  unfold LocN; infer_instance

private theorem LocN.val {n : ℕ} {p q : P} (h : LocN n p q) {f : P → X} {ε : ℝ}
    (hloc : ∀ p q : P, Local p q → |dist (f p) (f q) ^ 2 - e2 p q| ≤ ε) :
    |dist (f p) (f q) ^ 2 - n| ≤ ε := by
  have h' := hloc p q h.1
  rw [e2, h.2] at h'
  exact_mod_cast h'

/-- 長さ 2 の線分のほぼ中点 `M` での中点不等式の誤差つき版。`K` は `dist z M` の上界。 -/
theorem near_mid_ineq (hX : HasMid X) (M x y z : X) (ε K : ℝ) (hε0 : 0 ≤ ε)
    (hx : |dist M x ^ 2 - 1| ≤ ε) (hy : |dist M y ^ 2 - 1| ≤ ε)
    (hxy : |dist x y ^ 2 - 4| ≤ ε) (hK : dist z M ≤ K) :
    2 * dist z M ^ 2 + 2 - ε / 2 - 9 / 2 * (K * Real.sqrt ε) ≤
      dist z x ^ 2 + dist z y ^ 2 := by
  rw [abs_le] at hx hy hxy
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
  obtain ⟨m, hm⟩ := hX x y
  have hc : dist M m ^ 2 ≤ (5 / 4) * ε :=
    approx_mid_close M m x y 2 ε hm (by linarith) (by linarith) (by linarith)
  have he : dist M m ≤ 9 / 8 * Real.sqrt ε :=
    abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
  have hp : dist z M * dist M m ≤ K * (9 / 8 * Real.sqrt ε) :=
    mul_le_mul hK he dist_nonneg (dist_nonneg.trans hK)
  have hq : dist z M ^ 2 - 2 * (dist z M * dist M m) ≤ dist z m ^ 2 :=
    sq_lower dist_nonneg dist_nonneg (dist_triangle_right z M m)
  have h := hm z
  linarith

/-- 座標ごとの選択：差が 2 の座標（桂馬の長い向き）では `u`、ほかの座標では `v` を取る。 -/
private def pick (p q u v : P) : P :=
  let g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 := fun a b c d =>
    if a.val + 2 = b.val ∨ b.val + 2 = a.val then c else d
  (g p.1 q.1 u.1 v.1, g p.2.1 q.2.1 u.2.1 v.2.1, g p.2.2 q.2.2 u.2.2 v.2.2)

private theorem knight_frame : ∀ p q : P, e2Z p q = 5 →
    let B := pick p q (1, 1, 1) p
    let C := pick p q q p
    let D := pick p q p q
    let E := pick p q (1, 1, 1) q
    (LocN 1 p B ∧ LocN 1 B C ∧ LocN 1 D E ∧ LocN 1 E q ∧ LocN 1 p D ∧ LocN 1 B E ∧ LocN 1 C q) ∧
    (LocN 4 p C ∧ LocN 4 D q) ∧
    (LocN 2 p E ∧ LocN 2 B D ∧ LocN 2 B q ∧ LocN 2 C E) := by
  decide +kernel

/-- 差の二乗和が 5 の組は、1 つの座標が等しく、残りの差の絶対値が 2 と 1 の組
（同じ格子平面の桂馬の位置）にほかならない。 -/
theorem e2Z_eq_five_iff : ∀ p q : P, e2Z p q = 5 ↔
    ({|((p.1 : ℕ) - (q.1 : ℕ) : ℤ)|, |((p.2.1 : ℕ) - (q.2.1 : ℕ) : ℤ)|,
      |((p.2.2 : ℕ) - (q.2.2 : ℕ) : ℤ)|} : Multiset ℤ) = {2, 1, 0} := by
  decide +kernel

/-- 差の二乗和が 8 の組は、1 つの座標が等しく、残りの差の絶対値がともに 2 の組
（同じ格子平面の 2×2 の正方形の対角線）にほかならない。 -/
theorem e2Z_eq_eight_iff : ∀ p q : P, e2Z p q = 8 ↔
    ({|((p.1 : ℕ) - (q.1 : ℕ) : ℤ)|, |((p.2.1 : ℕ) - (q.2.1 : ℕ) : ℤ)|,
      |((p.2.2 : ℕ) - (q.2.2 : ℕ) : ℤ)|} : Multiset ℤ) = {2, 2, 0} := by
  decide +kernel

/-- 塊の中の桂馬の位置のすべての組で、距離の二乗は `5` から `12√ε` 以内。 -/
theorem plane_knight_stable (hX : HasMid X) (f : P → X) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hloc : ∀ p q : P, Local p q → |dist (f p) (f q) ^ 2 - e2 p q| ≤ ε)
    (p q : P) (hpq : e2Z p q = 5) :
    |dist (f p) (f q) ^ 2 - 5| ≤ 12 * Real.sqrt ε := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9⟩, h10, h11, h12, h13⟩ := knight_frame p q hpq
  exact knight_stable hX _ _ _ _ _ _ ε hε0 hε1
    (by exact_mod_cast h1.val hloc) (by exact_mod_cast h2.val hloc)
    (by exact_mod_cast h3.val hloc) (by exact_mod_cast h4.val hloc)
    (by exact_mod_cast h5.val hloc) (by exact_mod_cast h6.val hloc)
    (by exact_mod_cast h7.val hloc) (by exact_mod_cast h8.val hloc)
    (by exact_mod_cast h9.val hloc) (by exact_mod_cast h10.val hloc)
    (by exact_mod_cast h11.val hloc) (by exact_mod_cast h12.val hloc)
    (by exact_mod_cast h13.val hloc)

/-- 桂馬の位置の上界側の誤差は `5ε`。 -/
theorem plane_knight_upper (hX : HasMid X) (f : P → X) (ε : ℝ)
    (hloc : ∀ p q : P, Local p q → |dist (f p) (f q) ^ 2 - e2 p q| ≤ ε)
    (p q : P) (hpq : e2Z p q = 5) : dist (f p) (f q) ^ 2 ≤ 5 + 5 * ε := by
  obtain ⟨⟨h1, -, -, h4, -, h6, -⟩, -, h10, -, h12, -⟩ := knight_frame p q hpq
  have d1 := abs_le.1 (h1.val hloc)
  have d4 := abs_le.1 (h4.val hloc)
  have d6 := abs_le.1 (h6.val hloc)
  have d10 := abs_le.1 (h10.val hloc)
  have d12 := abs_le.1 (h12.val hloc)
  have h := quad_of_mid hX (f p) (f (pick p q (1, 1, 1) p)) (f q) (f (pick p q (1, 1, 1) q))
  rw [dist_comm (f q), dist_comm _ (f p)] at h
  push_cast at d1 d4 d6 d10 d12
  linarith

private theorem long_frame : ∀ p q : P, e2Z p q = 8 →
    let M : P := if p.1 ≠ q.1 then (1, p.2.1, p.2.2) else (p.1, 1, p.2.2)
    let Y : P := if p.1 ≠ q.1 then (q.1, p.2.1, p.2.2) else (p.1, q.2.1, p.2.2)
    let R : P := if p.1 ≠ q.1 then (1, q.2.1, q.2.2) else (q.1, 1, q.2.2)
    (LocN 1 M p ∧ LocN 1 M Y ∧ LocN 4 p Y ∧ LocN 4 q Y ∧ LocN 1 p M ∧ LocN 1 q R ∧ LocN 4 M R) ∧
    e2Z q M = 5 ∧ e2Z M q = 5 ∧ e2Z R p = 5 := by
  decide +kernel

/-- 同じ格子平面の 2×2 の正方形の対角線のすべての組で、距離の二乗は `8` から `40√ε` 以内。
上界側の誤差は `13ε`。 -/
theorem plane_long_diag_stable (hX : HasMid X) (f : P → X) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hloc : ∀ p q : P, Local p q → |dist (f p) (f q) ^ 2 - e2 p q| ≤ ε)
    (p q : P) (hpq : e2Z p q = 8) :
    |dist (f p) (f q) ^ 2 - 8| ≤ 40 * Real.sqrt ε := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, k1, k2, k3⟩ := long_frame p q hpq
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hεs : ε ≤ Real.sqrt ε := by nlinarith
  have u1 := plane_knight_upper hX f ε hloc _ _ k1
  have u2 := plane_knight_upper hX f ε hloc _ _ k2
  have u3 := plane_knight_upper hX f ε hloc _ _ k3
  have l1 := abs_le.1 (plane_knight_stable hX f ε hε0 hε1 hloc _ _ k1)
  have hl := near_mid_ineq hX _ _ _ (f q) ε (16 / 5) hε0
    (by exact_mod_cast h1.val hloc) (by exact_mod_cast h2.val hloc)
    (by exact_mod_cast h3.val hloc)
    (abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2)
  have d4 := abs_le.1 (h4.val hloc)
  have d5 := abs_le.1 (h5.val hloc)
  have d6 := abs_le.1 (h6.val hloc)
  have d7 := abs_le.1 (h7.val hloc)
  have hu := quad_of_mid hX (f p)
    (f (if p.1 ≠ q.1 then (1, p.2.1, p.2.2) else (p.1, 1, p.2.2))) (f q)
    (f (if p.1 ≠ q.1 then (1, q.2.1, q.2.2) else (q.1, 1, q.2.2)))
  rw [dist_comm (f q) (f p)] at hl
  push_cast at d4 d5 d6 d7
  rw [abs_le]
  constructor <;> linarith

/-- 差が (1,1,2) の型の上界：`B, D` は `A, C` の両方から `√2`、互いに `√2` の点。 -/
private theorem six_upper (hX : HasMid X) (f : P → X) (ε : ℝ)
    (hloc : ∀ p q : P, Local p q → |dist (f p) (f q) ^ 2 - e2 p q| ≤ ε) (A B C D : P)
    (h : LocN 2 A B ∧ LocN 2 B C ∧ LocN 2 C D ∧ LocN 2 D A ∧ LocN 2 B D) :
    dist (f A) (f C) ^ 2 ≤ 6 + 5 * ε := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have d1 := abs_le.1 (h1.val hloc)
  have d2 := abs_le.1 (h2.val hloc)
  have d3 := abs_le.1 (h3.val hloc)
  have d4 := abs_le.1 (h4.val hloc)
  have d5 := abs_le.1 (h5.val hloc)
  have h := quad_of_mid hX (f A) (f B) (f C) (f D)
  push_cast at d1 d2 d3 d4 d5
  linarith

/-- 単位立方体の空間対角線の上界。`M` は `x, y` の中点の位置、`z` は `x` から `√2`、
`y` から差 (1,1,2) の型の位置、`S` は `z` から `1`、`M` から `√2` の位置の点。 -/
private theorem space_upper (hX : HasMid X) (f : P → X) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hloc : ∀ p q : P, Local p q → |dist (f p) (f q) ^ 2 - e2 p q| ≤ ε) (M x y z S : P)
    (h : LocN 1 M x ∧ LocN 1 M y ∧ LocN 4 x y ∧ LocN 2 z x ∧ LocN 1 x M ∧ LocN 2 M S ∧ LocN 1 S z)
    (h6 : dist (f z) (f y) ^ 2 ≤ 6 + 5 * ε) :
    dist (f z) (f M) ^ 2 ≤ 3 + 13 / 4 * ε + 36 / 5 * Real.sqrt ε := by
  obtain ⟨h1, h2, h3, h4, h5, h7, h8⟩ := h
  have d4 := abs_le.1 (h4.val hloc)
  have d5 := abs_le.1 (h5.val hloc)
  have d7 := abs_le.1 (h7.val hloc)
  have d8 := abs_le.1 (h8.val hloc)
  push_cast at d4 d5 d7 d8
  have hq := quad_of_mid hX (f z) (f x) (f M) (f S)
  have hl := near_mid_ineq hX (f M) (f x) (f y) (f z) ε (16 / 5) hε0
    (by exact_mod_cast h1.val hloc) (by exact_mod_cast h2.val hloc)
    (by exact_mod_cast h3.val hloc)
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist (f x) (f S))]) (by norm_num) |>.2)
  linarith

/-- 単位立方体の空間対角線 (1,1,1)–(2,2,2) の距離の二乗は `3` から `58√ε` 以内。

誤差の指数が `1/2` で済むのは、`√ε` の桁のずれを持つ中点を重ねて使わないから：
差 (1,1,2) の型の上界は四点不等式だけで `5ε`、空間対角線の上界は長さ 2 の格子の線分の中点から、
下界は四点不等式で (1,1,0)–(2,2,2)（二乗 6）と (1,1,0)–(2,2,1)（二乗 3）に帰着する。
指数 `1/2` や定数 `58` が最良かどうかは示していない。 -/
theorem space_diag_stable (hX : HasMid X) (f : P → X) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hloc : ∀ p q : P, Local p q → |dist (f p) (f q) ^ 2 - e2 p q| ≤ ε) :
    |dist (f (1, 1, 1)) (f (2, 2, 2)) ^ 2 - 3| ≤ 58 * Real.sqrt ε := by
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
  have hs0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hεs : ε ≤ Real.sqrt ε := by nlinarith
  -- 差 (1,1,2) の型の上界
  have a1 := six_upper hX f ε hloc (2, 2, 2) (2, 1, 1) (1, 1, 0) (1, 2, 1) (by decide +kernel)
  have a2 := six_upper hX f ε hloc (2, 2, 1) (1, 1, 1) (1, 0, 0) (2, 1, 0) (by decide +kernel)
  have a3 := six_upper hX f ε hloc (1, 1, 0) (2, 1, 1) (2, 0, 2) (1, 0, 1) (by decide +kernel)
  -- 空間対角線の上界
  have b1 := space_upper hX f ε hε0 hε1 hloc (1, 1, 1) (1, 1, 2) (1, 1, 0) (2, 2, 2) (2, 2, 1)
    (by decide +kernel) a1
  have b2 := space_upper hX f ε hε0 hε1 hloc (1, 1, 0) (1, 2, 0) (1, 0, 0) (2, 2, 1) (2, 1, 1)
    (by decide +kernel) a2
  -- (1,1,0)–(2,2,2) の下界
  have k : e2Z (1, 1, 0) (2, 1, 2) = 5 := by decide
  have ku := plane_knight_upper hX f ε hloc _ _ k
  have kl := abs_le.1 (plane_knight_stable hX f ε hε0 hε1 hloc _ _ k)
  have c := near_mid_ineq hX (f (2, 1, 2)) (f (2, 2, 2)) (f (2, 0, 2)) (f (1, 1, 0)) ε (16 / 5) hε0
    (by exact_mod_cast (show LocN 1 (2, 1, 2) (2, 2, 2) by decide +kernel).val hloc)
    (by exact_mod_cast (show LocN 1 (2, 1, 2) (2, 0, 2) by decide +kernel).val hloc)
    (by exact_mod_cast (show LocN 4 (2, 2, 2) (2, 0, 2) by decide +kernel).val hloc)
    (abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2)
  -- 四点不等式で下界を移す
  have q := quad_of_mid hX (f (1, 1, 1)) (f (2, 2, 2)) (f (2, 2, 1)) (f (1, 1, 0))
  have e1 := abs_le.1 ((show LocN 2 (1, 1, 1) (2, 2, 1) by decide +kernel).val hloc)
  have e3 := abs_le.1 ((show LocN 1 (2, 2, 2) (2, 2, 1) by decide +kernel).val hloc)
  have e4 := abs_le.1 ((show LocN 1 (1, 1, 0) (1, 1, 1) by decide +kernel).val hloc)
  push_cast at e1 e3 e4
  rw [dist_comm (f (2, 2, 2)) (f (1, 1, 0))] at q
  rw [dist_comm (f (2, 2, 2)) (f (1, 1, 1))] at b1
  rw [abs_le]
  constructor <;> linarith

end DIMENTION.ApproxMid
