import Mathlib

/-!
# BookFive

「本」（足 3 本の星型の木 × 直線）の中の 5 点（三脚の先端 `a1 a2 a3` と背の点 `p q`）の上に、
仮定の束 `Shared` を満たす具体的な `δ5` を与える。

* 距離 `d5 h s`：先端どうし `2h`、先端と背 `R = √(h² + s²)`、`p q` は `2s`、同じ点は 0。
* `δ5 h s`：先端の個数 `n` と `p, q` の有無で決まる（`R = √(h² + s²)`）。
  - `n = 3`：`3R − s`（`p, q` の有無によらない）。
  - `n = 2`：`2h`／`p` か `q` の一方を含む `h + R`／両方 `2R`。
  - `n = 1`：`0`／一方 `R`／両方 `R + s`。
  - `n = 0`：`0`／一方 `0`／両方 `2s`。
  `s = h·√2/4` では `3R − s = 2√2·h` で、SHARED_NOTES.md の δ\* の 5 点への制限に一致する
  （n = 2 の値は平面 P_ij の凸包の半周長、n = 3 は J = [−s, s] の三角形 3 枚の V₁）。
* 条件 `0 ≤ s ≤ 3h/4` のもとで `Shared`（`shared_book5`）。`s > 3h/4` では 3 点の条項が破れる。

値の計算は、値を `(h, R, s)` の整数係数の 3 つ組で持ち、有限個の場合分けを `decide +kernel` で
「差の 3 つ組が一覧 `L` に入る」へ落とし、`L` の各要素の非負性を `linarith` で示す。

`Shared` は `DIMENTION/OmegaBound.lean` の同名の定義の写し（import できないため書き写した）。
-/

namespace DIMENTION.BookFive

/-! ## 仮定の束（写し） -/

section Shared

variable {X : Type*} [DecidableEq X]

/-- 仮定の束（写し（元：OmegaBound.lean）`DIMENTION.OmegaBound.Shared`）。 -/
structure Shared (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

end Shared

/-! ## 5 点と係数 -/

/-- 5 点：三脚の先端 3 点と背の点 2 つ。 -/
inductive Pt
  | a1 | a2 | a3 | p | q
  deriving DecidableEq, Fintype

open Pt

/-- 係数 `(h の係数, R の係数, s の係数)`。 -/
abbrev Co := ℤ × ℤ × ℤ

/-- 距離の係数。 -/
def D : Pt → Pt → Co
  | a1, a1 => (0, 0, 0) | a2, a2 => (0, 0, 0) | a3, a3 => (0, 0, 0)
  | p, p => (0, 0, 0) | q, q => (0, 0, 0)
  | p, q => (0, 0, 2) | q, p => (0, 0, 2)
  | a1, p => (0, 1, 0) | a1, q => (0, 1, 0) | a2, p => (0, 1, 0) | a2, q => (0, 1, 0)
  | a3, p => (0, 1, 0) | a3, q => (0, 1, 0)
  | p, a1 => (0, 1, 0) | q, a1 => (0, 1, 0) | p, a2 => (0, 1, 0) | q, a2 => (0, 1, 0)
  | p, a3 => (0, 1, 0) | q, a3 => (0, 1, 0)
  | _, _ => (2, 0, 0)

/-- 先端の有無 3 つと `p, q` の有無から決まる `δ` の係数。 -/
def Cb (b1 b2 b3 bp bq : Bool) : Co :=
  let n := b1.toNat + b2.toNat + b3.toNat
  if n = 3 then (0, 3, -1)
  else if n = 2 then (if bp && bq then (0, 2, 0) else if bp || bq then (1, 1, 0) else (2, 0, 0))
  else if n = 1 then (if bp && bq then (0, 1, 1) else if bp || bq then (0, 1, 0) else (0, 0, 0))
  else (if bp && bq then (0, 0, 2) else (0, 0, 0))

/-- 部分集合の係数。 -/
def cS (S : Finset Pt) : Co :=
  Cb (decide (a1 ∈ S)) (decide (a2 ∈ S)) (decide (a3 ∈ S)) (decide (p ∈ S)) (decide (q ∈ S))

/-- 非負であるべき差の一覧（python で全場合から集めたもの）。 -/
def L : List Co :=
  [(-2, 2, 0), (-2, 3, -1), (-1, 1, 0), (-1, 2, -1), (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 4),
   (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 2, -2), (0, 2, -1), (0, 2, 0), (0, 3, -3), (0, 3, -1),
   (1, -1, 1), (1, -1, 2), (1, 0, 0), (1, 1, 0), (2, -2, 1), (2, -1, 1), (2, 0, 0), (3, -2, 1),
   (4, -3, 1), (4, 0, 0), (6, -6, 2)]

/-! ## 有限の場合分け（`decide +kernel`） -/

theorem key_mono : ∀ a1' a2' a3' ap aq b1 b2 b3 bp bq : Bool,
    ((!a1' || b1) && (!a2' || b2) && (!a3' || b3) && (!ap || bp) && (!aq || bq)) = true →
    Cb b1 b2 b3 bp bq - Cb a1' a2' a3' ap aq ∈ L := by
  decide +kernel

theorem key_submod : ∀ a1' a2' a3' ap aq b1 b2 b3 bp bq : Bool,
    (a1' && b1 || a2' && b2 || a3' && b3 || ap && bp || aq && bq) = true →
    Cb a1' a2' a3' ap aq + Cb b1 b2 b3 bp bq
      - (Cb (a1' || b1) (a2' || b2) (a3' || b3) (ap || bp) (aq || bq)
        + Cb (a1' && b1) (a2' && b2) (a3' && b3) (ap && bp) (aq && bq)) ∈ L := by
  decide +kernel

theorem key_two : ∀ a b : Pt, a ≠ b → cS {a, b} = D a b := by
  decide +kernel

theorem key_three : ∀ a b z : Pt, a ≠ b → b ≠ z → a ≠ z →
    D a b + D b z + D z a - (cS {a, b, z} + cS {a, b, z}) ∈ L := by
  decide +kernel

theorem key_symm : ∀ a b : Pt, D a b = D b a := by
  decide +kernel

theorem key_tri : ∀ a b z : Pt, D a b + D b z - D a z ∈ L := by
  decide +kernel

/-! ## 実数への評価 -/

/-- `R = √(h² + s²)`（先端と背の点の距離）。 -/
noncomputable def R (h s : ℝ) : ℝ := Real.sqrt (h ^ 2 + s ^ 2)

/-- 係数の評価。 -/
noncomputable def ev (h s : ℝ) (c : Co) : ℝ := (c.1 : ℝ) * h + (c.2.1 : ℝ) * R h s + (c.2.2 : ℝ) * s

theorem ev_add (h s : ℝ) (u v : Co) : ev h s (u + v) = ev h s u + ev h s v := by
  simp only [ev, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem ev_sub (h s : ℝ) (u v : Co) : ev h s (u - v) = ev h s u - ev h s v := by
  simp only [ev, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

/-- 5 点の距離。 -/
noncomputable def d5 (h s : ℝ) (x y : Pt) : ℝ := ev h s (D x y)

/-- 5 点の上の `δ`。 -/
noncomputable def δ5 (h s : ℝ) (S : Finset Pt) : ℝ := ev h s (cS S)

/-- `R` についての 4 つの事実（`0 ≤ s ≤ 3h/4` のもと）。 -/
theorem R_facts {h s : ℝ} (hs : 0 ≤ s) (hsh : s ≤ 3 * h / 4) :
    h ≤ R h s ∧ s ≤ R h s ∧ R h s ≤ h + s ∧ 3 * R h s ≤ 3 * h + s := by
  have hh : 0 ≤ h := by linarith
  have hR0 : 0 ≤ R h s := Real.sqrt_nonneg _
  have hR2 : R h s ^ 2 = h ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem ev_nonneg {h s : ℝ} (hs : 0 ≤ s) (hsh : s ≤ 3 * h / 4) : ∀ t ∈ L, 0 ≤ ev h s t := by
  obtain ⟨f1, f2, f3, f4⟩ := R_facts hs hsh
  have hh : 0 ≤ h := by linarith
  simp only [L, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  and_intros <;> (simp only [ev]; push_cast; linarith)

/-! ## 実体 -/

/-- 実体：`0 ≤ s ≤ 3h/4` なら `(d5 h s, δ5 h s)` は `Shared`。 -/
theorem shared_book5 {h s : ℝ} (hs : 0 ≤ s) (hsh : s ≤ 3 * h / 4) :
    Shared (d5 h s) (δ5 h s) where
  mono := by
    intro S T hST
    have hi : ∀ x : Pt, (!decide (x ∈ S) || decide (x ∈ T)) = true := by
      intro x
      by_cases hx : x ∈ S
      · simp [hx, hST hx]
      · simp [hx]
    have := ev_nonneg hs hsh _ (key_mono (decide (a1 ∈ S)) (decide (a2 ∈ S)) (decide (a3 ∈ S))
      (decide (p ∈ S)) (decide (q ∈ S)) (decide (a1 ∈ T)) (decide (a2 ∈ T)) (decide (a3 ∈ T))
      (decide (p ∈ T)) (decide (q ∈ T)) (by rw [hi a1, hi a2, hi a3, hi p, hi q]; rfl))
    rw [ev_sub] at this
    simp only [δ5, cS]
    linarith
  submod := by
    intro A B hI
    have hc : (decide (a1 ∈ A) && decide (a1 ∈ B) || decide (a2 ∈ A) && decide (a2 ∈ B) ||
        decide (a3 ∈ A) && decide (a3 ∈ B) || decide (p ∈ A) && decide (p ∈ B) ||
        decide (q ∈ A) && decide (q ∈ B)) = true := by
      obtain ⟨x, hx⟩ := hI
      rw [Finset.mem_inter] at hx
      cases x <;> simp [hx.1, hx.2]
    have := ev_nonneg hs hsh _ (key_submod _ _ _ _ _ _ _ _ _ _ hc)
    rw [ev_sub, ev_add, ev_add] at this
    have hU : cS (A ∪ B) = Cb (decide (a1 ∈ A) || decide (a1 ∈ B)) (decide (a2 ∈ A) || decide (a2 ∈ B))
        (decide (a3 ∈ A) || decide (a3 ∈ B)) (decide (p ∈ A) || decide (p ∈ B))
        (decide (q ∈ A) || decide (q ∈ B)) := by
      simp only [cS, Finset.mem_union, Bool.decide_or]
    have hN : cS (A ∩ B) = Cb (decide (a1 ∈ A) && decide (a1 ∈ B))
        (decide (a2 ∈ A) && decide (a2 ∈ B))
        (decide (a3 ∈ A) && decide (a3 ∈ B)) (decide (p ∈ A) && decide (p ∈ B))
        (decide (q ∈ A) && decide (q ∈ B)) := by
      simp only [cS, Finset.mem_inter, Bool.decide_and]
    simp only [δ5, hU, hN]
    simp only [cS] at this ⊢
    linarith
  two := fun a b hab => by simp only [δ5, d5, key_two a b hab]
  three := by
    intro a b z hab hbz haz
    have := ev_nonneg hs hsh _ (key_three a b z hab hbz haz)
    rw [ev_sub, ev_add, ev_add, ev_add] at this
    simp only [δ5, d5]
    linarith
  symm := fun a b => by simp only [d5, key_symm a b]

/-- 三角不等式（`0 ≤ s ≤ 3h/4`）。 -/
theorem d5_triangle {h s : ℝ} (hs : 0 ≤ s) (hsh : s ≤ 3 * h / 4) (x y z : Pt) :
    d5 h s x z ≤ d5 h s x y + d5 h s y z := by
  have := ev_nonneg hs hsh _ (key_tri x y z)
  rw [ev_sub, ev_add] at this
  simp only [d5]
  linarith

/-- 先端 3 点の値（一般の `s`）：`3R − s`。 -/
theorem δ5_tips (h s : ℝ) : δ5 h s {a1, a2, a3} = 3 * R h s - s := by
  have : cS {a1, a2, a3} = (0, 3, -1) := by decide +kernel
  simp only [δ5, this, ev]
  push_cast
  ring

/-- 5 点の不等式の等号（一般の `h, s`）。 -/
theorem book5_eq (h s : ℝ) :
    2 * δ5 h s {a1, a2, a3} + d5 h s p q =
      (d5 h s a1 p + d5 h s a1 q) + (d5 h s a2 p + d5 h s a2 q) + (d5 h s a3 p + d5 h s a3 q) := by
  rw [δ5_tips]
  simp only [d5, D, ev]
  push_cast
  ring

/-! ## `s = h·√2/4` -/

theorem R_star {h : ℝ} (hh : 0 ≤ h) : R h (h * Real.sqrt 2 / 4) = 3 * h * Real.sqrt 2 / 4 := by
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2 = (3 * h * Real.sqrt 2 / 4) ^ 2 := by
    linear_combination (-(h ^ 2) / 2) * ht2
  rw [R, hsq, Real.sqrt_sq (by positivity)]

theorem sstar_le {h : ℝ} (hh : 0 ≤ h) : h * Real.sqrt 2 / 4 ≤ 3 * h / 4 := by
  have : Real.sqrt 2 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  nlinarith

/-- 先端 3 点の値：`2√2·h`。 -/
theorem book5_tips {h : ℝ} (hh : 0 ≤ h) :
    δ5 h (h * Real.sqrt 2 / 4) {a1, a2, a3} = 2 * Real.sqrt 2 * h := by
  rw [δ5_tips, R_star hh]
  ring

/-- 周長 ÷ 共有の値段 = `3/√2`。 -/
theorem book5_ratio {h : ℝ} (hh : 0 < h) :
    (d5 h (h * Real.sqrt 2 / 4) a1 a2 + d5 h (h * Real.sqrt 2 / 4) a2 a3
      + d5 h (h * Real.sqrt 2 / 4) a3 a1) / δ5 h (h * Real.sqrt 2 / 4) {a1, a2, a3}
      = 3 / Real.sqrt 2 := by
  rw [book5_tips hh.le]
  have ht : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [d5, D, ev]
  push_cast
  field_simp
  ring

/-- `s = h·√2/4` での実体。 -/
theorem shared_book5_star {h : ℝ} (hh : 0 ≤ h) :
    Shared (d5 h (h * Real.sqrt 2 / 4)) (δ5 h (h * Real.sqrt 2 / 4)) :=
  shared_book5 (by positivity) (sstar_le hh)

/-- 5 点の不等式が等号で成り立つ実体がある。 -/
theorem five_point_sharp :
    ∃ (X : Type) (_ : DecidableEq X) (d : X → X → ℝ) (δ : Finset X → ℝ) (a₁ a₂ a₃ p q : X),
      Shared d δ ∧
      (a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ p ∧ a₁ ≠ q ∧ a₂ ≠ a₃ ∧ a₂ ≠ p ∧ a₂ ≠ q ∧
        a₃ ≠ p ∧ a₃ ≠ q ∧ p ≠ q) ∧
      2 * δ {a₁, a₂, a₃} + d p q = (d a₁ p + d a₁ q) + (d a₂ p + d a₂ q) + (d a₃ p + d a₃ q) :=
  ⟨Pt, inferInstance, d5 1 (Real.sqrt 2 / 4), δ5 1 (Real.sqrt 2 / 4), a1, a2, a3, p, q,
    by simpa using shared_book5_star (h := 1) zero_le_one, by decide, book5_eq _ _⟩

/-! ## 新しい 5 点の下界（SHARED_NOTES.md §4.1） -/

section Lower

variable {X : Type*} [DecidableEq X]

/-- どの `Shared` でも、互いに異なる 5 点 `a b c x y` について
`d x y + (d a c + d b c − d a y − d c y − d b x − d c x)/2 ≤ δ {a, b, c}`。三角不等式は使わない。 -/
theorem five_point_lower {d : X → X → ℝ} {δ : Finset X → ℝ} (hS : Shared d δ) {a b c x y : X}
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hay : a ≠ y) (hbc : b ≠ c) (hbx : b ≠ x)
    (hby : b ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) :
    d x y + (d a c + d b c - d a y - d c y - d b x - d c x) / 2 ≤ δ {a, b, c} := by
  -- (S2) を {a,c,x} と {a,c,y} に
  have i1 : ({a, c, x} : Finset X) ∩ {a, c, y} = {a, c} := by
    ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> subst_vars <;> simp_all
    · rintro (h1 | h1) <;> simp [h1]
  have s1 := hS.submod {a, c, x} {a, c, y} (by rw [i1]; simp)
  rw [i1, hS.two a c hac] at s1
  have m1 := hS.mono {x, y} ({a, c, x} ∪ {a, c, y}) (by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
  rw [hS.two x y hxy] at m1
  have t1 := hS.three a c y hac hcy hay
  -- (S2) を {a,b,c} と {b,c,x} に
  have i2 : ({a, b, c} : Finset X) ∩ {b, c, x} = {b, c} := by
    ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> subst_vars <;> simp_all
    · rintro (h1 | h1) <;> simp [h1]
  have s2 := hS.submod {a, b, c} {b, c, x} (by rw [i2]; simp)
  rw [i2, hS.two b c hbc] at s2
  have m2 := hS.mono {a, c, x} ({a, b, c} ∪ {b, c, x}) (by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
  have t2 := hS.three b c x hbc hcx hbx
  have e1 := hS.symm y a
  have e2 := hS.symm x b
  linarith

end Lower

end DIMENTION.BookFive
