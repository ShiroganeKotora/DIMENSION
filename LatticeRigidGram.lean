import Mathlib

/-!
# 格子の剛性（一般の Gram 行列）

どの 2 点にも中点不等式を満たす点がある距離空間に格子 `ι → ℤ` を写し、
基底の辺の長さ、辺がまっすぐ続くこと、基底 2 本ずつの和の長さだけを仮定する。
このとき格子のすべての距離が二次形式 `QG G` の値になる（`lattice_rigid_gram`）。
`G` の正定値は仮定しない。

`DIMENTION/LatticeRigidGeneral.lean`（直交格子）の一般化。証明は、差 `a` の台の大きさと
絶対値の和についての二重の強い帰納法で、二次形式について使うのは中線定理だけ。
-/

namespace DIMENTION.LatticeRigidGram

open Finset

/-- 中点不等式を満たす点（`DIMENTION/LatticeRigidGeneral.lean` の `IsMid` の写し）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある
（`DIMENTION/LatticeRigidGeneral.lean` の `HasMid` の写し）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 距離がちょうど半分ずつの点は、中点不等式を満たす点そのもの
（`DIMENTION/LatticeRigidGeneral.lean` の `isMid_unique` の写し）。 -/
theorem isMid_unique {X : Type*} [MetricSpace X] (m m' x y : X) (hm : IsMid m x y)
    (h1 : dist m' x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m' y ^ 2 = dist x y ^ 2 / 4) :
    m = m' := by
  have h := hm m'
  have h0 : dist m' m ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)).symm

/-- 四点不等式（`DIMENTION/LatticeRigidGeneral.lean` の `quad_of_mid` の写し）。 -/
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

/-- 距離がちょうど半分ずつの点は中点不等式を満たす
（`DIMENTION/LatticeRigidGeneral.lean` の `isMid_of_half` の写し）。 -/
theorem isMid_of_half {X : Type*} [MetricSpace X] (hX : HasMid X) {m x y : X}
    (h1 : dist m x ^ 2 = dist x y ^ 2 / 4) (h2 : dist m y ^ 2 = dist x y ^ 2 / 4) :
    IsMid m x y := by
  obtain ⟨m₀, h₀⟩ := hX x y
  exact isMid_unique m₀ m x y h₀ h1 h2 ▸ h₀

/-- 内積空間では実際の中点が中点不等式を満たす
（`DIMENTION/LatticeRigidGeneral.lean` の `inner_hasMid` の写し）。 -/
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

/-! ## 中線定理だけを使う段（格子は任意の加法群） -/

section abstract_step
variable {L : Type*} [AddCommGroup L] {X : Type*} [MetricSpace X]

/-- 差が `a` の 2 点の距離の二乗が、どこでも `Q a`。 -/
def Good (f : L → X) (Q : L → ℝ) (a : L) : Prop := ∀ p, dist (f p) (f (p + a)) ^ 2 = Q a

/-- 中線定理。 -/
def Para (Q : L → ℝ) : Prop := ∀ a c, Q (a + c) + Q (a - c) = 2 * Q a + 2 * Q c

variable {f : L → X} {Q : L → ℝ}

theorem Para.zero (hQ : Para Q) : Q 0 = 0 := by
  have := hQ 0 0
  simp only [add_zero, sub_zero] at this
  linarith

theorem Para.neg (hQ : Para Q) (a : L) : Q (-a) = Q a := by
  have := hQ 0 a
  rw [zero_add, zero_sub, hQ.zero] at this
  linarith

theorem Para.double (hQ : Para Q) (a : L) : Q (a + a) = 4 * Q a := by
  have := hQ a a
  rw [sub_self, hQ.zero] at this
  linarith

theorem Good.to {a : L} (h : Good f Q a) {x y : L} (hxy : y - x = a) :
    dist (f x) (f y) ^ 2 = Q a := by
  have := h x
  rwa [← hxy, add_sub_cancel, hxy] at this

theorem Good.neg (hQ : Para Q) {a : L} (h : Good f Q a) : Good f Q (-a) := fun p => by
  rw [hQ.neg, dist_comm]
  exact h.to (by abel)

theorem good_zero (hQ : Para Q) : Good f Q 0 := fun p => by simp [hQ.zero]

/-- 直線 `m - r, m, m + r` の中点を使う不等式。 -/
theorem mid_line (hX : HasMid X) (hQ : Para Q) {r : L} (h1 : Good f Q r) (h2 : Good f Q (r + r))
    (p m : L) : 2 * dist (f p) (f m) ^ 2 + 2 * Q r ≤
      dist (f p) (f (m + r)) ^ 2 + dist (f p) (f (m - r)) ^ 2 := by
  have a1 : dist (f m) (f (m + r)) ^ 2 = Q r := h1 m
  have a2 : dist (f m) (f (m - r)) ^ 2 = Q r := by
    rw [dist_comm]; exact h1.to (by abel)
  have a3 : dist (f (m + r)) (f (m - r)) ^ 2 = 4 * Q r := by
    rw [dist_comm, ← hQ.double]; exact h2.to (by abel)
  have h := isMid_of_half hX (m := f m) (x := f (m + r)) (y := f (m - r))
    (by linarith) (by linarith) (f p)
  linarith

/-- (A) `a - r` と `a - 2r` で正しければ `a` でも正しい。 -/
theorem step_long (hX : HasMid X) (hQ : Para Q) {a r : L} (h1 : Good f Q r)
    (h2 : Good f Q (r + r)) (b1 : Good f Q (a - r)) (b2 : Good f Q (a - r - r)) :
    Good f Q a := fun p => by
  have lo := mid_line hX hQ h1 h2 p (p + (a - r))
  rw [b1 p, show p + (a - r) + r = p + a by abel,
    show p + (a - r) - r = p + (a - r - r) by abel, b2 p] at lo
  have up := quad_of_mid hX (f p) (f (p + r)) (f (p + a)) (f (p + (a - r)))
  rw [b2.to (show p + (a - r) - (p + r) = a - r - r by abel), h1 p,
    b1.to (show p + a - (p + r) = a - r by abel), dist_comm (f (p + a)),
    h1.to (show p + a - (p + (a - r)) = r by abel), dist_comm (f (p + (a - r))), b1 p] at up
  have e := hQ (a - r) r
  rw [sub_add_cancel] at e
  apply le_antisymm <;> linarith

/-- (B) の上界。 -/
theorem step_unit_le (hX : HasMid X) (hQ : Para Q) {a c : L} (h1 : Good f Q c)
    (h2 : Good f Q (c + c)) (b1 : Good f Q (a - c)) (b2 : Good f Q (a + c)) (p : L) :
    dist (f p) (f (p + a)) ^ 2 ≤ Q a := by
  have h := mid_line hX hQ h1 h2 (p + a) p
  rw [dist_comm (f (p + a)), dist_comm (f (p + a)), dist_comm (f (p + a)),
    b1.to (show p + a - (p + c) = a - c by abel),
    b2.to (show p + a - (p - c) = a + c by abel)] at h
  linarith [hQ a c]

/-- (B) の下界。 -/
theorem step_unit_ge (hX : HasMid X) (hQ : Para Q) {a r : L} (h1 : Good f Q r)
    (h2 : Good f Q (r + r)) (b1 : Good f Q (a - r)) (p : L)
    (b2 : dist (f p) (f (p + (a - r - r))) ^ 2 ≤ Q (a - r - r)) :
    Q a ≤ dist (f p) (f (p + a)) ^ 2 := by
  have lo := mid_line hX hQ h1 h2 p (p + (a - r))
  rw [b1 p, show p + (a - r) + r = p + a by abel,
    show p + (a - r) - r = p + (a - r - r) by abel] at lo
  have e := hQ (a - r) r
  rw [sub_add_cancel] at e
  linarith

end abstract_step

/-! ## 格子 `ι → ℤ` -/

section
variable {ι : Type*} [Fintype ι]

/-- Gram 行列 `G` の二次形式。 -/
def QG (G : ι → ι → ℝ) (a : ι → ℤ) : ℝ := ∑ i, ∑ j, G i j * (a i : ℝ) * (a j : ℝ)

/-- `QG` は中線定理を満たす。 -/
theorem para_QG (G : ι → ι → ℝ) : Para (QG G) := fun a c => by
  simp only [QG, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  push_cast
  ring

/-- 0 でない座標の集合。 -/
def supp (a : ι → ℤ) : Finset ι := univ.filter (fun i => a i ≠ 0)

/-- 座標の絶対値の和。 -/
def nrm1 (a : ι → ℤ) : ℕ := ∑ i, (a i).natAbs

theorem mem_supp {a : ι → ℤ} {i : ι} : i ∈ supp a ↔ a i ≠ 0 := by simp [supp]

variable [DecidableEq ι]

/-- 基底ベクトル。 -/
def e (i : ι) : ι → ℤ := Pi.single i 1

theorem QG_e (G : ι → ι → ℝ) (i : ι) : QG G (e i) = G i i := by
  simp [QG, e, Pi.single_apply]

theorem QG_e_add (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i) (i j : ι) :
    QG G (e i + e j) = G i i + G j j + 2 * G i j := by
  simp only [QG, e, Pi.add_apply, Pi.single_apply]
  push_cast
  simp only [mul_add, add_mul, sum_add_distrib]
  simp
  linarith [hG i j]

omit [Fintype ι] in
theorem single_neg_one (i : ι) : (Pi.single i (-1) : ι → ℤ) = -e i := by
  simp [e, Pi.single_neg]

/-- どんな格子でも、基底の辺の長さ、辺がまっすぐ続くこと、基底 2 本ずつの和の長さだけで、
全部の距離が決まる。 -/
theorem lattice_rigid_gram {X : Type*} [MetricSpace X] (hX : HasMid X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i)
    (f : (ι → ℤ) → X)
    (h1 : ∀ p i, dist (f p) (f (p + e i)) ^ 2 = G i i)
    (h2 : ∀ p i, dist (f p) (f (p + e i + e i)) ^ 2 = 4 * G i i)
    (h3 : ∀ p i j, i ≠ j → dist (f p) (f (p + e i + e j)) ^ 2 = G i i + G j j + 2 * G i j) :
    ∀ p q, dist (f p) (f q) ^ 2 = QG G (q - p) := by
  have hQ := para_QG G
  have g1 : ∀ i, Good f (QG G) (e i) := fun i p => by rw [h1, QG_e]
  have g2 : ∀ i, Good f (QG G) (e i + e i) := fun i p => by
    rw [← add_assoc, h2, hQ.double, QG_e]
  have g3 : ∀ i j, i ≠ j → Good f (QG G) (e i + e j) := fun i j hij p => by
    rw [← add_assoc, h3 p i j hij, QG_e_add G hG]
  -- 差が e_i - e_j の型
  have g4 : ∀ i j, i ≠ j → Good f (QG G) (e i + -e j) := fun i j hij => by
    refine step_long hX hQ (r := -e j) ((g1 j).neg hQ) ?_ ?_ ?_
    · rw [← neg_add]; exact (g2 j).neg hQ
    · rw [add_sub_cancel_right]; exact g1 i
    · rw [add_sub_cancel_right, sub_neg_eq_add]; exact g3 i j hij
  have s1 : ∀ i (d : ℤ), d = 1 ∨ d = -1 → Good f (QG G) (Pi.single i d) := by
    rintro i d (rfl | rfl)
    · exact g1 i
    · rw [single_neg_one]; exact (g1 i).neg hQ
  have s2 : ∀ i (d : ℤ), d = 1 ∨ d = -1 →
      Good f (QG G) (Pi.single i d + Pi.single i d) := by
    rintro i d (rfl | rfl)
    · exact g2 i
    · rw [single_neg_one, ← neg_add]; exact (g2 i).neg hQ
  have s3 : ∀ i j (s t : ℤ), i ≠ j → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      Good f (QG G) (Pi.single i s + Pi.single j t) := by
    rintro i j s t hij (rfl | rfl) (rfl | rfl)
    · exact g3 i j hij
    · rw [single_neg_one]; exact g4 i j hij
    · rw [single_neg_one, add_comm]; exact g4 j i hij.symm
    · rw [single_neg_one, single_neg_one, ← neg_add]; exact (g3 i j hij).neg hQ
  suffices H : ∀ k n : ℕ, ∀ a : ι → ℤ, (supp a).card = k → nrm1 a = n → Good f (QG G) a from
    fun p q => (H _ _ (q - p) rfl rfl).to rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro a hk hn
      by_cases hu : ∀ l, |a l| ≤ 1
      · have unit : ∀ l, a l ≠ 0 → a l = 1 ∨ a l = -1 := fun l hl => by
          have := abs_le.1 (hu l); omega
        have out : ∀ l, l ∉ supp a → a l = 0 := fun l hl => by
          by_contra h; exact hl (mem_supp.2 h)
        by_cases hk2 : 3 ≤ k
        · -- (B) 台の大きさが 3 以上
          have ih : ∀ b : ι → ℤ, (supp b).card < k → Good f (QG G) b :=
            fun b hb => ihk _ hb _ b rfl rfl
          have upper : ∀ b : ι → ℤ, supp b = supp a → ∀ p,
              dist (f p) (f (p + b)) ^ 2 ≤ QG G b := by
            intro b hb p
            obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (show 1 < (supp b).card by rw [hb]; omega)
            have small : ∀ c : ι → ℤ, (∀ l, l ≠ i → l ≠ j → c l = 0) →
                Good f (QG G) c := fun c hc => ih c <| by
              have : supp c ⊆ {i, j} := fun l hl => by
                rw [mem_supp] at hl
                by_contra h
                simp only [mem_insert, mem_singleton, not_or] at h
                exact hl (hc l h.1 h.2)
              have := (card_le_card this).trans card_le_two
              omega
            have drop : ∀ c : ι → ℤ, ∀ s ∈ supp b, c s = 0 → (∀ l, b l = 0 → c l = 0) →
                Good f (QG G) c := fun c s hs h0 hc => ih c <| by
              rw [← hk, ← hb]
              refine card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
              · rw [mem_supp] at hl ⊢; exact fun h => hl (hc l h)
              · exact mem_supp.1 (h hs) h0
            have hi' := mem_supp.1 hi
            have hj' := mem_supp.1 hj
            refine step_unit_le hX hQ (c := Pi.single i (b i) - Pi.single j (b j)) ?_ ?_ ?_ ?_ p
            · exact small _ fun l h h' => by simp [h, h']
            · exact small _ fun l h h' => by simp [h, h']
            · refine drop _ i hi (by simp [hij]) fun l hl => ?_
              have h : l ≠ i := by rintro rfl; exact hi' hl
              have h' : l ≠ j := by rintro rfl; exact hj' hl
              simp [h, h', hl]
            · refine drop _ j hj (by simp [hij.symm]) fun l hl => ?_
              have h : l ≠ i := by rintro rfl; exact hi' hl
              have h' : l ≠ j := by rintro rfl; exact hj' hl
              simp [h, h', hl]
          intro p
          refine le_antisymm (upper a rfl p) ?_
          obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (supp a).card by omega)
          have hs' := mem_supp.1 hs
          refine step_unit_ge hX hQ (r := Pi.single s (a s)) (s1 s _ (unit s hs'))
            (s2 s _ (unit s hs')) (ih _ ?_) p (upper _ ?_ p)
          · rw [← hk]
            refine card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
            · rw [mem_supp] at hl ⊢
              intro h
              have h' : l ≠ s := by rintro rfl; exact hs' h
              exact hl (by simp [h', h])
            · exact mem_supp.1 (h hs) (by simp)
          · ext l
            rw [mem_supp, mem_supp]
            by_cases h : l = s
            · subst h; simp
            · simp [h]
        · -- 台の大きさが 2 以下
          have : (supp a).card = 0 ∨ (supp a).card = 1 ∨ (supp a).card = 2 := by omega
          rcases this with h | h | h
          · have : a = 0 := funext fun l => out l (by simp [card_eq_zero.1 h])
            rw [this]; exact good_zero hQ
          · obtain ⟨i, hi⟩ := card_eq_one.1 h
            have hi' : a i ≠ 0 := mem_supp.1 (by simp [hi])
            have : a = Pi.single i (a i) := funext fun l => by
              by_cases hl : l = i
              · subst hl; simp
              · rw [out l (by simp [hi, hl])]; simp [hl]
            rw [this]; exact s1 i _ (unit i hi')
          · obtain ⟨i, j, hij, hs⟩ := card_eq_two.1 h
            have hi' : a i ≠ 0 := mem_supp.1 (by simp [hs])
            have hj' : a j ≠ 0 := mem_supp.1 (by simp [hs])
            have : a = Pi.single i (a i) + Pi.single j (a j) := funext fun l => by
              by_cases hl : l = i
              · subst hl; simp [hij]
              · by_cases hl' : l = j
                · subst hl'; simp [hl]
                · rw [out l (by simp [hs, hl, hl'])]; simp [hl, hl']
            rw [this]; exact s3 i j _ _ hij (unit i hi') (unit j hj')
      · -- (A) 絶対値が 2 以上の座標がある
        push Not at hu
        obtain ⟨s, hs⟩ := hu
        obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 1 ∧ 2 ≤ a s ∨ d = -1 ∧ a s ≤ -2 := by
          rcases lt_abs.1 hs with h | h
          · exact ⟨1, Or.inl ⟨rfl, by omega⟩⟩
          · exact ⟨-1, Or.inr ⟨rfl, by omega⟩⟩
        have hd1 : d = 1 ∨ d = -1 := by omega
        have ih : ∀ b : ι → ℤ, (∀ l, l ≠ s → b l = a l) → (b s).natAbs < (a s).natAbs →
            Good f (QG G) b := by
          intro b hb hbs
          have hc : (supp b).card ≤ (supp a).card := card_le_card fun l hl => by
            rw [mem_supp] at hl ⊢
            by_cases h : l = s
            · subst h; omega
            · rwa [← hb l h]
          have hN : nrm1 b < nrm1 a := sum_lt_sum (fun l _ => by
            by_cases h : l = s
            · subst h; exact hbs.le
            · rw [hb l h]) ⟨s, mem_univ s, hbs⟩
          rcases hc.lt_or_eq with h | h
          · exact ihk _ (hk ▸ h) _ b rfl rfl
          · exact ihn _ (hn ▸ hN) b (h.trans hk) rfl
        refine step_long hX hQ (r := Pi.single s d) (s1 s d hd1) (s2 s d hd1)
          (ih _ (fun l hl => by simp [hl]) ?_) (ih _ (fun l hl => by simp [hl]) ?_)
        · simp only [Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [Pi.sub_apply, Pi.single_eq_same]; omega

/-! ## 仮定が同時に成り立つことの証人 -/

/-- 内積空間の中のベクトルの組 `v` が張る格子は、`G i j = ⟪v i, v j⟫` として
`lattice_rigid_gram` の仮定をすべて満たす。 -/
theorem gram_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) :
    let G : ι → ι → ℝ := fun i j => inner ℝ (v i) (v j)
    let f : (ι → ℤ) → E := fun a => ∑ i, (a i : ℝ) • v i
    HasMid E ∧ (∀ i j, G i j = G j i) ∧
    (∀ p i, dist (f p) (f (p + e i)) ^ 2 = G i i) ∧
    (∀ p i, dist (f p) (f (p + e i + e i)) ^ 2 = 4 * G i i) ∧
    (∀ p i j, i ≠ j →
      dist (f p) (f (p + e i + e j)) ^ 2 = G i i + G j j + 2 * G i j) := by
  intro G f
  have hf : ∀ p i, f (p + e i) = f p + v i := fun p i => by
    simp [f, e, add_smul, sum_add_distrib, Pi.single_apply]
  have key : ∀ x y : E, dist x (x + y) ^ 2 = inner ℝ y y := fun x y => by
    rw [dist_self_add_right, real_inner_self_eq_norm_sq]
  have key2 : ∀ p i j, dist (f p) (f (p + e i + e j)) ^ 2 = G i i + G j j + 2 * G i j := by
    intro p i j
    rw [hf, hf, add_assoc, key, real_inner_add_add_self]
    simp only [G]
    ring
  refine ⟨inner_hasMid E, fun i j => real_inner_comm _ _, fun p i => ?_, fun p i => ?_,
    fun p i j _ => key2 p i j⟩
  · rw [hf, key]
  · rw [key2]; ring

end

end DIMENTION.LatticeRigidGram
