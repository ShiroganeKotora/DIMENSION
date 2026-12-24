import Mathlib

/-!
# 三角格子と面心立方格子の剛性（辺だけで決まる）

どの 2 点にも中点不等式を満たす点がある距離空間に格子を写し、辺の長さが 1 で、
辺を同じ向きに 2 歩進むと距離 2 になる（辺がまっすぐ続く）と仮定する。

* 三角格子（`tri_rigid`）と面心立方格子（`fcc_rigid`）では、すべての距離が Euclid の値になる。
* 正方格子では、同じ仮定から距離は決まらない（`square_edges_not_rigid`）。

証明の道具は中点不等式と四点不等式だけ。差 `a` の型ごとに「どの基点でも距離が Euclid の値」
（`K f Q a`）を示し、`K.step`（1 歩ずらす）と `K.pinch`（両側から挟む）で広げる。
-/

namespace DIMENTION.RootLatticeRigid

/-! ## `DIMENTION/LatticeRigid.lean` からの写し -/

/-- 中点不等式を満たす点（`DIMENTION/LatticeRigid.lean` の `IsMid` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある（`LatticeRigid.HasMid` の写し）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 距離がちょうど半分ずつの点は、中点不等式を満たす点そのもの
（`LatticeRigid.isMid_unique` の写し）。 -/
theorem isMid_unique {X : Type*} [MetricSpace X] (m m' x y : X) (hm : IsMid m x y)
    (h1 : dist m' x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m' y ^ 2 = dist x y ^ 2 / 4) :
    m = m' := by
  have h := hm m'
  have h0 : dist m' m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm

/-- 四点不等式（`LatticeRigid.quad_of_mid` の写し）。 -/
theorem quad_of_mid {X : Type*} [MetricSpace X] (hX : HasMid X) (A B C D : X) :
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

/-- 内積空間では実際の中点が中点不等式を満たす（`LatticeRigid.inner_hasMid` の写し）。 -/
theorem inner_hasMid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : HasMid E := by
  intro x y
  refine ⟨(1 / 2 : ℝ) • (x + y), fun z => ?_⟩
  have h := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have h1 : (z - x) + (z - y) = (2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by module
  have h2 : (z - x) - (z - y) = y - x := by abel
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  rw [dist_comm x y]
  simp only [dist_eq_norm]
  nlinarith [h]

/-! ## 一般の加法群での 1 段の決定 -/

section
variable {X : Type*} [MetricSpace X] {G : Type*} [AddCommGroup G]

/-- `r` が辺の方向：1 歩の距離の二乗が 1、2 歩の距離の二乗が 4。 -/
def Ed (f : G → X) (r : G) : Prop :=
  (∀ p, dist (f p) (f (p + r)) ^ 2 = 1) ∧ ∀ p, dist (f p) (f (p + r + r)) ^ 2 = 4

/-- 差が `a` の組の距離の二乗が、どの基点でも `Q a`。 -/
def K (f : G → X) (Q : G → ℝ) (a : G) : Prop :=
  ∀ p, dist (f p) (f (p + a)) ^ 2 = Q a

variable {f : G → X} {Q : G → ℝ} {a b c d r s : G}

theorem Ed.neg (h : Ed f r) : Ed f (-r) := by
  constructor
  · intro p
    have := h.1 (p + -r)
    rwa [neg_add_cancel_right, dist_comm] at this
  · intro p
    have := h.2 (p + -r + -r)
    rwa [neg_add_cancel_right, neg_add_cancel_right, dist_comm] at this

theorem K.neg (h : K f Q a) (hb : b = -a) (hQ : Q b = Q a) : K f Q b := by
  subst hb
  intro p
  have := h (p + -a)
  rwa [neg_add_cancel_right, dist_comm, ← hQ] at this

theorem K.of_edge (h : Ed f r) (hQ : Q r = 1) : K f Q r := fun p => (h.1 p).trans hQ.symm

theorem K.of_zero (hQ : Q 0 = 0) : K f Q 0 := fun p => by simp [hQ]

/-- 辺の 2 歩の真ん中の点は中点不等式を満たす。 -/
theorem Ed.mid (hX : HasMid X) (h : Ed f r) (p : G) :
    IsMid (f (p + r)) (f p) (f (p + r + r)) := by
  obtain ⟨m, hm⟩ := hX (f p) (f (p + r + r))
  have e := isMid_unique m (f (p + r)) _ _ hm
    (by rw [dist_comm, h.1, h.2]; norm_num) (by rw [h.1, h.2]; norm_num)
  rwa [e] at hm

/-- (下) と (上)：`c, c + r` の型が決まれば `c + r + r` の型も決まる。 -/
theorem K.step (hX : HasMid X) (hr : Ed f r) (hb : K f Q b) (hc : K f Q c)
    (hbc : b = c + r) (hab : a = b + r) (hQ : Q a = 2 * Q b + 2 - Q c) : K f Q a := by
  subst hab
  intro p
  have l := hr.mid hX p (f (p + (b + r)))
  have u := quad_of_mid hX (f p) (f (p + r)) (f (p + (b + r))) (f (p + b))
  have e1 := hb (p + r)
  have e2 := hc (p + r + r)
  have e3 := hc (p + r)
  have e4 := hr.1 (p + b)
  have e5 := hb p
  rw [show p + r + b = p + (b + r) by abel] at e1
  rw [show p + r + r + c = p + (b + r) by rw [hbc]; abel] at e2
  rw [show p + r + c = p + b by rw [hbc]; abel] at e3
  rw [show p + b + r = p + (b + r) by abel] at e4
  have e6 := hr.1 p
  have e7 := hr.2 p
  rw [dist_comm (f (p + (b + r))) (f (p + r)), dist_comm (f (p + (b + r))) (f p),
    dist_comm (f (p + (b + r))) (f (p + r + r))] at l
  rw [dist_comm (f (p + (b + r))) (f (p + b)), dist_comm (f (p + b)) (f p)] at u
  linarith

/-- (凸)：`c` と `c + r + r` の型が決まれば `c + r` の型は上から抑えられる。 -/
theorem K.conv (hX : HasMid X) (hr : Ed f r) (hc : K f Q c) (hd : K f Q d)
    (hac : a = c + r) (hda : d = a + r) (hQ : 2 * Q a + 2 = Q c + Q d) (p : G) :
    dist (f p) (f (p + a)) ^ 2 ≤ Q a := by
  subst hda hac
  have l := hr.mid hX (p + c) (f p)
  have e1 := hc p
  have e2 := hd p
  have e3 := hr.2 (p + c)
  simp only [← add_assoc] at *
  linarith

/-- (下) と (凸)：`a` と `b` がどちらも上から抑えられ、間の `c` が決まれば `a` も決まる。 -/
theorem K.pinch (hX : HasMid X) (hs : Ed f s) (hc : K f Q c)
    (ha : ∀ p, dist (f p) (f (p + a)) ^ 2 ≤ Q a) (hb : ∀ p, dist (f p) (f (p + b)) ^ 2 ≤ Q b)
    (hcb : c = b + s) (hac : a = c + s) (hQ : Q a = 2 * Q c + 2 - Q b) : K f Q a := by
  intro p
  have l := hs.mid hX p (f (p + a))
  have e1 := hc (p + s)
  have e2 := hb (p + s + s)
  have e3 := hs.2 p
  have e4 := ha p
  rw [show p + s + c = p + a by rw [hac]; abel] at e1
  rw [show p + s + s + b = p + a by rw [hac, hcb]; abel] at e2
  rw [dist_comm (f (p + a)) (f (p + s)), dist_comm (f (p + a)) (f p),
    dist_comm (f (p + a)) (f (p + s + s))] at l
  linarith

end

/-! ## 三角格子 -/

/-- 三角格子の二次形式。 -/
def QT (a : ℤ × ℤ) : ℝ := (a.1 : ℝ) ^ 2 + (a.1 : ℝ) * (a.2 : ℝ) + (a.2 : ℝ) ^ 2

/-- 三角格子は、辺の長さと「辺がまっすぐ続く」だけで全部の距離が決まる。 -/
theorem tri_rigid {X : Type*} [MetricSpace X] (hX : HasMid X) (f : ℤ × ℤ → X)
    (h1 : ∀ p, ∀ r ∈ ({(1, 0), (0, 1), (1, -1)} : Set (ℤ × ℤ)),
      dist (f p) (f (p + r)) ^ 2 = 1)
    (h2 : ∀ p, ∀ r ∈ ({(1, 0), (0, 1), (1, -1)} : Set (ℤ × ℤ)),
      dist (f p) (f (p + r + r)) ^ 2 = 4) :
    ∀ p q, dist (f p) (f q) ^ 2 = QT (q - p) := by
  have E : ∀ r ∈ ({(1, 0), (0, 1), (1, -1)} : Set (ℤ × ℤ)), Ed f r :=
    fun r hr => ⟨fun p => h1 p r hr, fun p => h2 p r hr⟩
  have E1 : Ed f (1, 0) := E _ (by simp)
  have E2 : Ed f (0, 1) := E _ (by simp)
  have E3 : Ed f (1, -1) := E _ (by simp)
  have E1' : Ed f (-1, 0) := by simpa using E1.neg
  have E2' : Ed f (0, -1) := by simpa using E2.neg
  have k0 : K f QT (0, 0) := K.of_zero (by simp [QT])
  have k1 : K f QT (1, 0) := K.of_edge E1 (by norm_num [QT])
  have k2 : K f QT (0, 1) := K.of_edge E2 (by norm_num [QT])
  have k3 : K f QT (1, -1) := K.of_edge E3 (by norm_num [QT])
  have k1' : K f QT (-1, 0) := k1.neg (by simp) (by norm_num [QT])
  have k2' : K f QT (0, -1) := k2.neg (by simp) (by norm_num [QT])
  have k3' : K f QT (-1, 1) := k3.neg (by simp) (by norm_num [QT])
  have k4 : K f QT (1, 1) := K.step hX E1 k2 k3' (by simp) (by simp) (by norm_num [QT])
  have k4' : K f QT (-1, -1) := k4.neg (by simp) (by norm_num [QT])
  have H : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs + y.natAbs = n → K f QT (x, y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hn
      by_cases c1 : 2 ≤ x
      · exact K.step hX E1 (ih _ (by omega) (x - 1) y rfl) (ih _ (by omega) (x - 1 - 1) y rfl)
          (by simp) (by simp) (by simp only [QT]; push_cast; ring)
      by_cases c2 : x ≤ -2
      · exact K.step hX E1' (ih _ (by omega) (x + 1) y rfl) (ih _ (by omega) (x + 1 + 1) y rfl)
          (by simp) (by simp) (by simp only [QT]; push_cast; ring)
      by_cases c3 : 2 ≤ y
      · exact K.step hX E2 (ih _ (by omega) x (y - 1) rfl) (ih _ (by omega) x (y - 1 - 1) rfl)
          (by simp) (by simp) (by simp only [QT]; push_cast; ring)
      by_cases c4 : y ≤ -2
      · exact K.step hX E2' (ih _ (by omega) x (y + 1) rfl) (ih _ (by omega) x (y + 1 + 1) rfl)
          (by simp) (by simp) (by simp only [QT]; push_cast; ring)
      have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
      have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
      clear ih hn c1 c2 c3 c4
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> assumption
  intro p q
  have := H _ (q - p).1 (q - p).2 rfl p
  rwa [Prod.mk.eta, add_sub_cancel] at this

/-! ## 面心立方格子 -/

/-- 面心立方格子の二次形式。 -/
def QF (a : ℤ × ℤ × ℤ) : ℝ :=
  (a.1 : ℝ) ^ 2 + (a.2.1 : ℝ) ^ 2 + (a.2.2 : ℝ) ^ 2 + (a.1 : ℝ) * (a.2.1 : ℝ)
    + (a.1 : ℝ) * (a.2.2 : ℝ) + (a.2.1 : ℝ) * (a.2.2 : ℝ)

/-- 面心立方格子（四面体と八面体の格子）も、辺だけで全部の距離が決まる。 -/
theorem fcc_rigid {X : Type*} [MetricSpace X] (hX : HasMid X) (f : ℤ × ℤ × ℤ → X)
    (h1 : ∀ p, ∀ r ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)} :
      Set (ℤ × ℤ × ℤ)), dist (f p) (f (p + r)) ^ 2 = 1)
    (h2 : ∀ p, ∀ r ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)} :
      Set (ℤ × ℤ × ℤ)), dist (f p) (f (p + r + r)) ^ 2 = 4) :
    ∀ p q, dist (f p) (f q) ^ 2 = QF (q - p) := by
  have E : ∀ r ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)} :
      Set (ℤ × ℤ × ℤ)), Ed f r := fun r hr => ⟨fun p => h1 p r hr, fun p => h2 p r hr⟩
  have E1 : Ed f (1, 0, 0) := E _ (by simp)
  have E2 : Ed f (0, 1, 0) := E _ (by simp)
  have E3 : Ed f (0, 0, 1) := E _ (by simp)
  have E12 : Ed f (1, -1, 0) := E _ (by simp)
  have E13 : Ed f (1, 0, -1) := E _ (by simp)
  have E23 : Ed f (0, 1, -1) := E _ (by simp)
  have E1' : Ed f (-1, 0, 0) := by simpa using E1.neg
  have E2' : Ed f (0, -1, 0) := by simpa using E2.neg
  have E3' : Ed f (0, 0, -1) := by simpa using E3.neg
  -- 0 と辺
  have k0 : K f QF (0, 0, 0) := K.of_zero (by simp [QF])
  have a1 : K f QF (1, 0, 0) := K.of_edge E1 (by norm_num [QF])
  have a2 : K f QF (0, 1, 0) := K.of_edge E2 (by norm_num [QF])
  have a3 : K f QF (0, 0, 1) := K.of_edge E3 (by norm_num [QF])
  have a4 : K f QF (1, -1, 0) := K.of_edge E12 (by norm_num [QF])
  have a5 : K f QF (1, 0, -1) := K.of_edge E13 (by norm_num [QF])
  have a6 : K f QF (0, 1, -1) := K.of_edge E23 (by norm_num [QF])
  have a1' : K f QF (-1, 0, 0) := a1.neg (by simp) (by norm_num [QF])
  have a2' : K f QF (0, -1, 0) := a2.neg (by simp) (by norm_num [QF])
  have a3' : K f QF (0, 0, -1) := a3.neg (by simp) (by norm_num [QF])
  have a4' : K f QF (-1, 1, 0) := a4.neg (by simp) (by norm_num [QF])
  have a5' : K f QF (-1, 0, 1) := a5.neg (by simp) (by norm_num [QF])
  have a6' : K f QF (0, -1, 1) := a6.neg (by simp) (by norm_num [QF])
  -- (1,1,0) 型
  have b1 : K f QF (1, 1, 0) := K.step hX E1 a2 a4' (by simp) (by simp) (by norm_num [QF])
  have b2 : K f QF (1, 0, 1) := K.step hX E1 a3 a5' (by simp) (by simp) (by norm_num [QF])
  have b3 : K f QF (0, 1, 1) := K.step hX E2 a3 a6' (by simp) (by simp) (by norm_num [QF])
  have b1' : K f QF (-1, -1, 0) := b1.neg (by simp) (by norm_num [QF])
  have b2' : K f QF (-1, 0, -1) := b2.neg (by simp) (by norm_num [QF])
  have b3' : K f QF (0, -1, -1) := b3.neg (by simp) (by norm_num [QF])
  -- 座標 2 を含む補助の型
  have c1 : K f QF (2, 0, 1) := K.step hX E1 b2 a3 (by simp) (by simp) (by norm_num [QF])
  have c2 : K f QF (0, 2, 1) := K.step hX E2 b3 a3 (by simp) (by simp) (by norm_num [QF])
  have c3 : K f QF (2, 0, -1) := K.step hX E1 a5 a3' (by simp) (by simp) (by norm_num [QF])
  have c4 : K f QF (0, 2, -1) := K.step hX E2 a6 a3' (by simp) (by simp) (by norm_num [QF])
  have c5 : K f QF (2, 1, 0) := K.step hX E1 b1 a2 (by simp) (by simp) (by norm_num [QF])
  have c6 : K f QF (0, 1, 2) := K.step hX E3 b3 a2 (by simp) (by simp) (by norm_num [QF])
  have c7 : K f QF (2, -1, 0) := K.step hX E1 a4 a2' (by simp) (by simp) (by norm_num [QF])
  have c8 : K f QF (0, -1, 2) := K.step hX E3 a6' a2' (by simp) (by simp) (by norm_num [QF])
  have c9 : K f QF (1, 2, 0) := K.step hX E2 b1 a1 (by simp) (by simp) (by norm_num [QF])
  have c10 : K f QF (1, 0, 2) := K.step hX E3 b2 a1 (by simp) (by simp) (by norm_num [QF])
  have c11 : K f QF (-1, 2, 0) := K.step hX E2 a4' a1' (by simp) (by simp) (by norm_num [QF])
  have c12 : K f QF (-1, 0, 2) := K.step hX E3 a5' a1' (by simp) (by simp) (by norm_num [QF])
  -- (1,1,±1) 型：(凸) で上から、(下) で下から
  have u0 := K.conv (a := (1, 1, 1)) hX E12 c2 c1 (by simp) (by simp) (by norm_num [QF])
  have u3 := K.conv (a := (1, 1, -1)) hX E12 c4 c3 (by simp) (by simp) (by norm_num [QF])
  have u2 := K.conv (a := (1, -1, 1)) hX E13 c8 c7 (by simp) (by simp) (by norm_num [QF])
  have u1 := K.conv (a := (-1, 1, 1)) hX E23 c12 c11 (by simp) (by simp) (by norm_num [QF])
  have d0 : K f QF (1, 1, 1) := K.pinch hX E3 b1 u0 u3 (by simp) (by simp) (by norm_num [QF])
  have d3 : K f QF (1, 1, -1) := K.pinch hX E3' b1 u3 u0 (by simp) (by simp) (by norm_num [QF])
  have d2 : K f QF (1, -1, 1) := K.pinch hX E2' b2 u2 u0 (by simp) (by simp) (by norm_num [QF])
  have d1 : K f QF (-1, 1, 1) := K.pinch hX E1' b3 u1 u0 (by simp) (by simp) (by norm_num [QF])
  have d0' : K f QF (-1, -1, -1) := d0.neg (by simp) (by norm_num [QF])
  have d3' : K f QF (-1, -1, 1) := d3.neg (by simp) (by norm_num [QF])
  have d2' : K f QF (-1, 1, -1) := d2.neg (by simp) (by norm_num [QF])
  have d1' : K f QF (1, -1, -1) := d1.neg (by simp) (by norm_num [QF])
  have H : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = n → K f QF (x, y, z) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y z hn
      by_cases g1 : 2 ≤ x
      · exact K.step hX E1 (ih _ (by omega) (x - 1) y z rfl)
          (ih _ (by omega) (x - 1 - 1) y z rfl)
          (by simp) (by simp) (by simp only [QF]; push_cast; ring)
      by_cases g2 : x ≤ -2
      · exact K.step hX E1' (ih _ (by omega) (x + 1) y z rfl)
          (ih _ (by omega) (x + 1 + 1) y z rfl)
          (by simp) (by simp) (by simp only [QF]; push_cast; ring)
      by_cases g3 : 2 ≤ y
      · exact K.step hX E2 (ih _ (by omega) x (y - 1) z rfl)
          (ih _ (by omega) x (y - 1 - 1) z rfl)
          (by simp) (by simp) (by simp only [QF]; push_cast; ring)
      by_cases g4 : y ≤ -2
      · exact K.step hX E2' (ih _ (by omega) x (y + 1) z rfl)
          (ih _ (by omega) x (y + 1 + 1) z rfl)
          (by simp) (by simp) (by simp only [QF]; push_cast; ring)
      by_cases g5 : 2 ≤ z
      · exact K.step hX E3 (ih _ (by omega) x y (z - 1) rfl)
          (ih _ (by omega) x y (z - 1 - 1) rfl)
          (by simp) (by simp) (by simp only [QF]; push_cast; ring)
      by_cases g6 : z ≤ -2
      · exact K.step hX E3' (ih _ (by omega) x y (z + 1) rfl)
          (ih _ (by omega) x y (z + 1 + 1) rfl)
          (by simp) (by simp) (by simp only [QF]; push_cast; ring)
      have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
      have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
      have hz : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      clear ih hn g1 g2 g3 g4 g5 g6
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> assumption
  intro p q
  have := H _ (q - p).1 (q - p).2.1 (q - p).2.2 rfl p
  rwa [Prod.mk.eta, add_sub_cancel] at this

/-! ## 証人 -/

/-- 平面の三角格子（傾いた格子）。 -/
noncomputable def triEmb (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (√3 / 2) * (p.2 : ℝ)]

theorem triEmb_dist (p q : ℤ × ℤ) : dist (triEmb p) (triEmb q) ^ 2 = QT (q - p) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [triEmb, QT, Fin.sum_univ_two, Real.dist_eq, sq_abs, Prod.fst_sub, Prod.snd_sub]
  simp
  linear_combination (((p.2 : ℝ) - q.2) ^ 2 / 4) * h3

/-- `tri_rigid` の仮定は、Euclid 平面と `triEmb` で同時に成り立つ。 -/
theorem tri_witness : HasMid (EuclideanSpace ℝ (Fin 2)) ∧
    (∀ p, ∀ r ∈ ({(1, 0), (0, 1), (1, -1)} : Set (ℤ × ℤ)),
      dist (triEmb p) (triEmb (p + r)) ^ 2 = 1) ∧
    (∀ p, ∀ r ∈ ({(1, 0), (0, 1), (1, -1)} : Set (ℤ × ℤ)),
      dist (triEmb p) (triEmb (p + r + r)) ^ 2 = 4) := by
  refine ⟨inner_hasMid _, fun p r hr => ?_, fun p r hr => ?_⟩ <;>
  · rw [triEmb_dist]
    simp only [add_assoc, add_sub_cancel_left]
    rcases hr with rfl | rfl | rfl <;> norm_num [QT]

/-- 3 次元の面心立方格子。 -/
noncomputable def fccEmb (p : ℤ × ℤ × ℤ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / √2 : ℝ) • ((p.1 : ℝ) • !₂[(1 : ℝ), 1, 0] + (p.2.1 : ℝ) • !₂[(1 : ℝ), 0, 1]
    + (p.2.2 : ℝ) • !₂[(0 : ℝ), 1, 1])

theorem fccEmb_dist (p q : ℤ × ℤ × ℤ) : dist (fccEmb p) (fccEmb q) ^ 2 = QF (q - p) := by
  have h2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [fccEmb, QF, Fin.sum_univ_three, Real.dist_eq, sq_abs, Prod.fst_sub, Prod.snd_sub]
  simp
  linear_combination (((p.1 : ℝ) + p.2.1 - q.1 - q.2.1) ^ 2
    + ((p.1 : ℝ) + p.2.2 - q.1 - q.2.2) ^ 2
    + ((p.2.1 : ℝ) + p.2.2 - q.2.1 - q.2.2) ^ 2) * h2

/-- `fcc_rigid` の仮定は、3 次元 Euclid 空間と `fccEmb` で同時に成り立つ。 -/
theorem fcc_witness : HasMid (EuclideanSpace ℝ (Fin 3)) ∧
    (∀ p, ∀ r ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)} :
      Set (ℤ × ℤ × ℤ)), dist (fccEmb p) (fccEmb (p + r)) ^ 2 = 1) ∧
    (∀ p, ∀ r ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (1, 0, -1), (0, 1, -1)} :
      Set (ℤ × ℤ × ℤ)), dist (fccEmb p) (fccEmb (p + r + r)) ^ 2 = 4) := by
  refine ⟨inner_hasMid _, fun p r hr => ?_, fun p r hr => ?_⟩ <;>
  · rw [fccEmb_dist]
    simp only [add_assoc, add_sub_cancel_left]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [QF]

/-! ## 正方格子は辺だけでは決まらない -/

/-- 正方格子では、辺の長さと「辺がまっすぐ続く」だけでは距離は決まらない。
証人は `triEmb`：(0,0)–(1,1) の距離の二乗が 3 になる（正方格子なら 2）。 -/
theorem square_edges_not_rigid : ¬ ∀ (X : Type) [MetricSpace X], HasMid X → ∀ f : ℤ × ℤ → X,
    (∀ p, ∀ r ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), dist (f p) (f (p + r)) ^ 2 = 1) →
    (∀ p, ∀ r ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), dist (f p) (f (p + r + r)) ^ 2 = 4) →
    ∀ p q, dist (f p) (f q) ^ 2 =
      ((q.1 - p.1 : ℤ) : ℝ) ^ 2 + ((q.2 - p.2 : ℤ) : ℝ) ^ 2 := by
  intro H
  obtain ⟨hX, h1, h2⟩ := tri_witness
  have hs : ∀ r ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)),
      r ∈ ({(1, 0), (0, 1), (1, -1)} : Set (ℤ × ℤ)) := by
    rintro r (rfl | rfl) <;> simp
  have h := H _ hX triEmb (fun p r hr => h1 p r (hs r hr)) (fun p r hr => h2 p r (hs r hr))
    (0, 0) (1, 1)
  rw [triEmb_dist] at h
  norm_num [QT] at h

end DIMENTION.RootLatticeRigid
