import Mathlib

/-!
# OmegaBook

「本」`Book := WithLp 2 (Star (Fin 3) × ℝ)`：足 3 本の星型の木と直線の ℓ2 積。
三脚の先端 `tip h i` と背の点 `spine s` の距離を計算し、`OmegaBound.lean` の
`omega_of_shared_tripod` に当てて、共有ラベルの値段 `δ` が載るなら `3/√2 ≤ ω` を示す。

`OmegaBound.lean`・`FoldedHypercube.lean` は import できないので、必要な定義・定理を
証明ごと書き写している（各 docstring に「写し（元：ファイル名）」と明記）。
-/

namespace DIMENTION.OmegaBook

/-! ## 中点不等式（写し） -/

/-- 写し（元：FoldedHypercube.lean の `IsMid`）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- 写し（元：FoldedHypercube.lean の `HasMid`）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 写し（元：FoldedHypercube.lean の `IsMid.symm`）。 -/
theorem IsMid.symm {X : Type*} [MetricSpace X] {m x y : X} (h : IsMid m x y) : IsMid m y x := by
  intro z
  have := h z
  rw [dist_comm y x]
  linarith

/-! ## 星型の木（写し） -/

section Star

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- 写し（元：FoldedHypercube.lean の `Star`）。 -/
abbrev Star (ι : Type) [Fintype ι] : Type :=
  {v : PiLp 1 (fun _ : ι => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

/-- 写し（元：FoldedHypercube.lean の `pt`）。 -/
def pt (i : ι) (a : ℝ) (ha : 0 ≤ a) : Star ι :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- 写し（元：FoldedHypercube.lean の `exists_pt`）。 -/
theorem exists_pt (x : Star ι) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 写し（元：FoldedHypercube.lean の `dist_pt`）。 -/
theorem dist_pt (i j : ι) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a ha) (pt j b hb) = if i = j then |a - b| else a + b := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  have key : ∀ k : ι, dist ((pt i a ha).1 k) ((pt j b hb).1 k) =
      if i = j then (if k = i then |a - b| else 0)
      else (if k = i then a else 0) + (if k = j then b else 0) := by
    intro k
    change dist (if k = i then a else 0) (if k = j then b else 0) = _
    rw [Real.dist_eq]
    by_cases hij : i = j
    · subst hij
      by_cases hk : k = i <;> simp [hk]
    · by_cases hk : k = i
      · subst hk; simp [hij, abs_of_nonneg ha]
      · by_cases hk' : k = j
        · subst hk'; simp [hij, hk, abs_of_nonneg hb]
        · simp [hij, hk, hk']
  rw [Finset.sum_congr rfl fun k _ => key k]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Finset.sum_add_distrib]

/-- 写し（元：FoldedHypercube.lean の `isMid_of_ne`）。 -/
theorem isMid_of_ne {i j : ι} (hij : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b ≤ a) :
    IsMid (pt i ((a - b) / 2) (by linarith)) (pt i a ha) (pt j b hb) := by
  intro z
  obtain ⟨k, c, hc, rfl⟩ := exists_pt z
  simp only [dist_pt, if_neg hij]
  by_cases hki : k = i
  · subst hki
    simp only [if_true, if_neg hij, sq_abs]
    nlinarith
  · by_cases hkj : k = j
    · subst hkj
      simp only [if_true, if_neg hki, sq_abs]
      nlinarith
    · simp only [if_neg hki, if_neg hkj]
      nlinarith [mul_nonneg hb hc]

/-- 写し（元：FoldedHypercube.lean の `star_hasMid`）。 -/
theorem star_hasMid : HasMid (Star ι) := by
  intro x y
  obtain ⟨i, a, ha, rfl⟩ := exists_pt x
  obtain ⟨j, b, hb, rfl⟩ := exists_pt y
  by_cases hij : i = j
  · subst hij
    refine ⟨pt i ((a + b) / 2) (by linarith), fun z => ?_⟩
    obtain ⟨k, c, hc, rfl⟩ := exists_pt z
    simp only [dist_pt, if_true]
    by_cases hki : k = i
    · simp only [if_pos hki, sq_abs]
      nlinarith
    · simp only [if_neg hki, sq_abs]
      nlinarith
  · rcases le_total b a with h | h
    · exact ⟨_, isMid_of_ne hij ha hb h⟩
    · exact ⟨_, (isMid_of_ne (Ne.symm hij) hb ha h).symm⟩

end Star

/-! ## ℓ2 の積（写し） -/

/-- 写し（元：FoldedHypercube.lean の `prod_dist_sq`）。 -/
theorem prod_dist_sq {A B : Type*} [MetricSpace A] [MetricSpace B] (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = (dist x.fst y.fst ^ (2 : ENNReal).toReal +
      dist x.snd y.snd ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) :=
    WithLp.prod_dist_eq_add (by norm_num) x y
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sq_sqrt (by positivity)]

/-- 写し（元：FoldedHypercube.lean の `hasMid_prod`）。 -/
theorem hasMid_prod {A B : Type*} [MetricSpace A] [MetricSpace B] (hA : HasMid A)
    (hB : HasMid B) : HasMid (WithLp 2 (A × B)) := by
  intro x y
  obtain ⟨m, hm⟩ := hA x.fst y.fst
  obtain ⟨n, hn⟩ := hB x.snd y.snd
  refine ⟨WithLp.toLp 2 (m, n), fun z => ?_⟩
  have h1 := hm z.fst
  have h2 := hn z.snd
  have h3 : dist z (WithLp.toLp 2 (m, n)) ^ 2 = dist z.fst m ^ 2 + dist z.snd n ^ 2 :=
    prod_dist_sq _ _
  rw [h3, prod_dist_sq x y, prod_dist_sq z x, prod_dist_sq z y]
  linarith

/-- 実数直線は `HasMid`（中点 `(x+y)/2` で等号。内積空間の中線定理を ℝ に限って直接示した）。 -/
theorem real_hasMid : HasMid ℝ := by
  intro x y
  refine ⟨(x + y) / 2, fun z => ?_⟩
  simp only [Real.dist_eq, sq_abs]
  nlinarith [sq_nonneg (x - y)]

/-! ## 共有ラベルの値段（写し） -/

section Shared

variable {X : Type*} [DecidableEq X]

/-- 写し（元：OmegaBound.lean の `Shared`）。 -/
structure Shared (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

/-- 写し（元：OmegaBound.lean の `copy_increment`）。 -/
theorem copy_increment {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {I : Finset X} {a b z : X} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hz : z ∉ I) :
    δ (insert z I) - δ I ≤ (d a z + d z b - d a b) / 2 := by
  have hza : a ≠ z := fun e => hz (e ▸ ha)
  have hzb : b ≠ z := fun e => hz (e ▸ hb)
  have hint : I ∩ {a, b, z} = {a, b} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h1 | h1 | h1⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd (h1 ▸ hx) hz
    · rintro (h1 | h1)
      · exact ⟨h1 ▸ ha, Or.inl h1⟩
      · exact ⟨h1 ▸ hb, Or.inr (Or.inl h1)⟩
  have huni : I ∪ {a, b, z} = insert z I := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hx | h1 | h1 | h1)
      · exact Or.inr hx
      · exact Or.inr (h1 ▸ ha)
      · exact Or.inr (h1 ▸ hb)
      · exact Or.inl h1
    · rintro (h1 | hx)
      · exact Or.inr (Or.inr (Or.inr h1))
      · exact Or.inl hx
  have hne : (I ∩ {a, b, z}).Nonempty := ⟨a, by rw [hint]; simp⟩
  have h2 := h.submod I {a, b, z} hne
  rw [hint, huni, h.two a b hab] at h2
  have h3 := h.three a b z hab hzb hza
  have s1 := h.symm z a
  have s2 := h.symm b z
  linarith

/-- 写し（元：OmegaBound.lean の `five_point`）。 -/
theorem five_point {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {a₁ a₂ a₃ p q : X}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q) :
    2 * δ {a₁, a₂, a₃} + d p q ≤
      (d a₁ p + d a₁ q) + (d a₂ p + d a₂ q) + (d a₃ p + d a₃ q) := by
  have e1 := copy_increment h (I := {a₁, a₂}) (a := a₁) (b := a₂) (z := p)
    (by simp) (by simp) h12 (by simp [h1p.symm, h2p.symm])
  have e2 := copy_increment h (I := insert p {a₁, a₂}) (a := a₂) (b := a₁) (z := q)
    (by simp) (by simp) h12.symm (by simp [hpq.symm, h1q.symm, h2q.symm])
  set A : Finset X := insert q (insert p {a₁, a₂}) with hA
  set B : Finset X := {a₃, p, q} with hB
  have hint : A ∩ B = {p, q} := by
    ext x
    simp only [hA, hB, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2 with rfl | rfl | rfl
      · rcases h1 with e | e | e | e
        · exact absurd e h3q
        · exact absurd e h3p
        · exact absurd e.symm h13
        · exact absurd e.symm h23
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
  have hne : (A ∩ B).Nonempty := ⟨p, by rw [hint]; simp⟩
  have hs := h.submod A B hne
  rw [hint, h.two p q hpq] at hs
  have hsub : ({a₁, a₂, a₃} : Finset X) ⊆ A ∪ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [hA, hB, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inl rfl)
  have hm := h.mono _ _ hsub
  have h3 := h.three a₃ p q h3p hpq h3q
  have hd12 := h.two a₁ a₂ h12
  have s1 := h.symm p a₂
  have s2 := h.symm q a₁
  have s3 := h.symm q a₃
  have s4 := h.symm a₂ a₁
  linarith

/-- 写し（元：OmegaBound.lean の `tripod_bound`）。 -/
theorem tripod_bound {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {a₁ a₂ a₃ p q : X}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q)
    (r s : ℝ) (_hr : 0 < r) (_hs : 0 ≤ s)
    (_d12 : d a₁ a₂ = 2 * r) (_d13 : d a₁ a₃ = 2 * r) (_d23 : d a₂ a₃ = 2 * r)
    (d1p : d a₁ p = Real.sqrt (r ^ 2 + s ^ 2)) (d2p : d a₂ p = Real.sqrt (r ^ 2 + s ^ 2))
    (d3p : d a₃ p = Real.sqrt (r ^ 2 + s ^ 2))
    (d1q : d a₁ q = Real.sqrt (r ^ 2 + s ^ 2)) (d2q : d a₂ q = Real.sqrt (r ^ 2 + s ^ 2))
    (d3q : d a₃ q = Real.sqrt (r ^ 2 + s ^ 2))
    (dpq : d p q = 2 * s) :
    2 * δ {a₁, a₂, a₃} + 2 * s ≤ 6 * Real.sqrt (r ^ 2 + s ^ 2) := by
  have := five_point h h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq
  rw [d1p, d2p, d3p, d1q, d2q, d3q, dpq] at this
  linarith

/-- 写し（元：OmegaBound.lean の `omega_of_tripod_pos`）。 -/
theorem omega_of_tripod_pos (ω δ₃ r : ℝ) (hr : 0 < r) (hδ : 0 ≤ δ₃) (hper : 6 * r ≤ ω * δ₃)
    (hG : ∀ s : ℝ, 0 < s → 2 * δ₃ + 2 * s ≤ 6 * Real.sqrt (r ^ 2 + s ^ 2)) :
    3 / Real.sqrt 2 ≤ ω := by
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key := hG (r * t / 4) (by positivity)
  have hsq : r ^ 2 + (r * t / 4) ^ 2 = (3 * r * t / 4) ^ 2 := by
    linear_combination (-(r ^ 2) / 2) * ht2
  rw [hsq, Real.sqrt_sq (by positivity)] at key
  have hb : δ₃ ≤ 2 * r * t := by linarith
  rw [div_le_iff₀ ht0]
  rcases le_or_gt 0 ω with hω | hω
  · have : ω * δ₃ ≤ ω * (2 * r * t) := mul_le_mul_of_nonneg_left hb hω
    nlinarith
  · have : ω * δ₃ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hω.le hδ
    linarith

/-- 写し（元：OmegaBound.lean の `omega_of_shared_tripod`）。 -/
theorem omega_of_shared_tripod {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {a₁ a₂ a₃ : X} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (r : ℝ) (hr : 0 < r)
    (d12 : d a₁ a₂ = 2 * r) (d13 : d a₁ a₃ = 2 * r) (d23 : d a₂ a₃ = 2 * r)
    (hpq : ∀ s : ℝ, 0 < s → ∃ p q : X,
      (a₁ ≠ p ∧ a₂ ≠ p ∧ a₃ ≠ p) ∧ (a₁ ≠ q ∧ a₂ ≠ q ∧ a₃ ≠ q) ∧ p ≠ q ∧
      (d a₁ p = Real.sqrt (r ^ 2 + s ^ 2) ∧ d a₂ p = Real.sqrt (r ^ 2 + s ^ 2) ∧
        d a₃ p = Real.sqrt (r ^ 2 + s ^ 2)) ∧
      (d a₁ q = Real.sqrt (r ^ 2 + s ^ 2) ∧ d a₂ q = Real.sqrt (r ^ 2 + s ^ 2) ∧
        d a₃ q = Real.sqrt (r ^ 2 + s ^ 2)) ∧
      d p q = 2 * s)
    (ω : ℝ) (hω : d a₁ a₂ + d a₂ a₃ + d a₃ a₁ ≤ ω * δ {a₁, a₂, a₃}) :
    3 / Real.sqrt 2 ≤ ω := by
  have hsub : ({a₁, a₂} : Finset X) ⊆ {a₁, a₂, a₃} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hm := h.mono _ _ hsub
  rw [h.two a₁ a₂ h12, d12] at hm
  rw [h.symm a₃ a₁, d12, d13, d23] at hω
  refine omega_of_tripod_pos ω (δ {a₁, a₂, a₃}) r hr (by linarith) (by linarith) ?_
  intro s hs
  obtain ⟨p, q, ⟨h1p, h2p, h3p⟩, ⟨h1q, h2q, h3q⟩, hne, ⟨d1p, d2p, d3p⟩, ⟨d1q, d2q, d3q⟩, dpq⟩ :=
    hpq s hs
  exact tripod_bound h h12 h13 h1p h1q h23 h2p h2q h3p h3q hne r s hr hs.le
    d12 d13 d23 d1p d2p d3p d1q d2q d3q dpq

end Shared

/-! ## 本 -/

/-- 本：足 3 本の星型の木と直線の ℓ2 積。 -/
abbrev Book : Type := WithLp 2 (Star (Fin 3) × ℝ)

/-- 星の中心。 -/
def ctr : Star (Fin 3) := pt 0 0 le_rfl

/-- 三脚の先端：足 `i` の半径 `h` の点と直線の 0。`h ≥ 0` を引数に取らないため半径は `max h 0`
（`h ≥ 0` では `h` と一致）。 -/
noncomputable def tip (h : ℝ) (i : Fin 3) : Book :=
  WithLp.toLp 2 (pt i (max h 0) (le_max_right _ _), 0)

/-- 背の点：星の中心と直線の `s`。 -/
def spine (s : ℝ) : Book := WithLp.toLp 2 (ctr, s)

theorem book_dist_sq (a c : Star (Fin 3)) (b e : ℝ) :
    dist (WithLp.toLp 2 (a, b) : Book) (WithLp.toLp 2 (c, e)) ^ 2 = dist a c ^ 2 + dist b e ^ 2 :=
  prod_dist_sq _ _

theorem dist_pt_ctr (i : Fin 3) (a : ℝ) (ha : 0 ≤ a) : dist (pt i a ha) ctr = a := by
  rw [ctr, dist_pt]
  split_ifs <;> simp [abs_of_nonneg ha]

theorem dist_tip_tip {h : ℝ} (hh : 0 < h) {i j : Fin 3} (hij : i ≠ j) :
    dist (tip h i) (tip h j) = 2 * h := by
  have e := Real.sqrt_sq (dist_nonneg (x := tip h i) (y := tip h j))
  rw [← e]
  unfold tip
  rw [book_dist_sq, dist_pt, if_neg hij, dist_self, max_eq_left hh.le,
    show (h + h) ^ 2 + (0 : ℝ) ^ 2 = (2 * h) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem dist_tip_spine {h : ℝ} (hh : 0 < h) (i : Fin 3) (s : ℝ) :
    dist (tip h i) (spine s) = Real.sqrt (h ^ 2 + s ^ 2) := by
  have e := Real.sqrt_sq (dist_nonneg (x := tip h i) (y := spine s))
  rw [← e]
  unfold tip spine
  rw [book_dist_sq, dist_pt_ctr, max_eq_left hh.le, Real.dist_eq, sq_abs,
    show ((0 : ℝ) - s) ^ 2 = s ^ 2 by ring]

theorem dist_spine_spine (s t : ℝ) : dist (spine s) (spine t) = |s - t| := by
  have e := Real.sqrt_sq (dist_nonneg (x := spine s) (y := spine t))
  rw [← e]
  unfold spine
  rw [book_dist_sq, dist_self, Real.dist_eq, sq_abs]
  simp [Real.sqrt_sq_eq_abs]

/-- 主張 1：本の上の距離。 -/
theorem book_dist {h : ℝ} (hh : 0 < h) (s t : ℝ) :
    (∀ i j : Fin 3, i ≠ j → dist (tip h i) (tip h j) = 2 * h) ∧
    (∀ i : Fin 3, dist (tip h i) (spine s) = Real.sqrt (h ^ 2 + s ^ 2)) ∧
    dist (spine s) (spine t) = |s - t| :=
  ⟨fun _ _ hij => dist_tip_tip hh hij, fun i => dist_tip_spine hh i s, dist_spine_spine s t⟩

theorem tip_ne_tip {h : ℝ} (hh : 0 < h) {i j : Fin 3} (hij : i ≠ j) : tip h i ≠ tip h j :=
  dist_pos.mp (by rw [dist_tip_tip hh hij]; positivity)

theorem tip_ne_spine {h : ℝ} (hh : 0 < h) (i : Fin 3) (s : ℝ) : tip h i ≠ spine s :=
  dist_pos.mp (by rw [dist_tip_spine hh]; exact Real.sqrt_pos.mpr (by positivity))

theorem spine_ne_neg {s : ℝ} (hs : 0 < s) : spine s ≠ spine (-s) :=
  dist_pos.mp (by rw [dist_spine_spine]; rw [abs_pos]; linarith)

/-- 主張 2：5 点 `tip h 0, tip h 1, tip h 2, spine s, spine (-s)` は互いに異なり、
`omega_of_shared_tripod` の仮定の形の距離を持つ。 -/
theorem book_tripod_config {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : 0 < s) :
    (tip h 0 ≠ tip h 1 ∧ tip h 0 ≠ tip h 2 ∧ tip h 1 ≠ tip h 2) ∧
    (tip h 0 ≠ spine s ∧ tip h 1 ≠ spine s ∧ tip h 2 ≠ spine s) ∧
    (tip h 0 ≠ spine (-s) ∧ tip h 1 ≠ spine (-s) ∧ tip h 2 ≠ spine (-s)) ∧
    spine s ≠ spine (-s) ∧
    (dist (tip h 0) (tip h 1) = 2 * h ∧ dist (tip h 0) (tip h 2) = 2 * h ∧
      dist (tip h 1) (tip h 2) = 2 * h) ∧
    (dist (tip h 0) (spine s) = Real.sqrt (h ^ 2 + s ^ 2) ∧
      dist (tip h 1) (spine s) = Real.sqrt (h ^ 2 + s ^ 2) ∧
      dist (tip h 2) (spine s) = Real.sqrt (h ^ 2 + s ^ 2)) ∧
    (dist (tip h 0) (spine (-s)) = Real.sqrt (h ^ 2 + s ^ 2) ∧
      dist (tip h 1) (spine (-s)) = Real.sqrt (h ^ 2 + s ^ 2) ∧
      dist (tip h 2) (spine (-s)) = Real.sqrt (h ^ 2 + s ^ 2)) ∧
    dist (spine s) (spine (-s)) = 2 * s := by
  have hn : ∀ i : Fin 3, dist (tip h i) (spine (-s)) = Real.sqrt (h ^ 2 + s ^ 2) := by
    intro i; rw [dist_tip_spine hh, neg_sq]
  refine ⟨⟨tip_ne_tip hh (by decide), tip_ne_tip hh (by decide), tip_ne_tip hh (by decide)⟩,
    ⟨tip_ne_spine hh _ _, tip_ne_spine hh _ _, tip_ne_spine hh _ _⟩,
    ⟨tip_ne_spine hh _ _, tip_ne_spine hh _ _, tip_ne_spine hh _ _⟩, spine_ne_neg hs,
    ⟨dist_tip_tip hh (by decide), dist_tip_tip hh (by decide), dist_tip_tip hh (by decide)⟩,
    ⟨dist_tip_spine hh _ _, dist_tip_spine hh _ _, dist_tip_spine hh _ _⟩,
    ⟨hn 0, hn 1, hn 2⟩, ?_⟩
  rw [dist_spine_spine, sub_neg_eq_add, abs_of_pos (by linarith)]
  ring

/-- 主張 3（主定理）：本の上に共有ラベルの値段 `δ` が載り、三脚の周長が `ω·δ` 以下なら
`3/√2 ≤ ω`。 -/
theorem omega_of_book [DecidableEq Book] (δ : Finset Book → ℝ)
    (hS : Shared (fun a b : Book => dist a b) δ) (h : ℝ) (hh : 0 < h) (ω : ℝ)
    (hω : dist (tip h 0) (tip h 1) + dist (tip h 1) (tip h 2) + dist (tip h 2) (tip h 0) ≤
      ω * δ {tip h 0, tip h 1, tip h 2}) :
    3 / Real.sqrt 2 ≤ ω := by
  obtain ⟨⟨h01, h02, h12⟩, -, -, -, ⟨d01, d02, d12⟩, -⟩ := book_tripod_config hh one_pos
  refine omega_of_shared_tripod hS h01 h02 h12 h hh d01 d02 d12 ?_ ω hω
  intro s hs
  obtain ⟨-, ⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩, hpq, -, ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩, dpq⟩ :=
    book_tripod_config hh hs
  exact ⟨spine s, spine (-s), ⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩, hpq, ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩, dpq⟩

/-- 主張 4：主定理の対偶の形。 -/
theorem omega_of_book_contra [DecidableEq Book] (ω : ℝ) (hω : ω < 3 / Real.sqrt 2) :
    ¬ ∃ δ : Finset Book → ℝ, Shared (fun a b : Book => dist a b) δ ∧
      ∃ h : ℝ, 0 < h ∧
        dist (tip h 0) (tip h 1) + dist (tip h 1) (tip h 2) + dist (tip h 2) (tip h 0) ≤
          ω * δ {tip h 0, tip h 1, tip h 2} := by
  rintro ⟨δ, hS, h, hh, hle⟩
  exact absurd (omega_of_book δ hS h hh ω hle) (not_le.mpr hω)

/-- 主張 5：本は `HasMid`。 -/
theorem book_hasMid : HasMid Book := hasMid_prod star_hasMid real_hasMid

/-! ## 三脚の値段の上下の評価（ω を含まない形） -/

/-- 本の上では、三脚の先端 3 点で共有するラベルの値段は `2√2·h` 以下
（`tripod_bound` に `s = h·√2/4` を入れる）。 -/
theorem book_delta_le [DecidableEq Book] (δ : Finset Book → ℝ)
    (hS : Shared (fun a b : Book => dist a b) δ) (h : ℝ) (hh : 0 < h) :
    δ {tip h 0, tip h 1, tip h 2} ≤ 2 * Real.sqrt 2 * h := by
  have ht0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < h * Real.sqrt 2 / 4 := by positivity
  obtain ⟨⟨h01, h02, h12⟩, ⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩, hpq, ⟨d01, d02, d12⟩,
    ⟨e0, e1, e2⟩, ⟨f0, f1, f2⟩, dpq⟩ := book_tripod_config hh hs
  have key := tripod_bound hS h01 h02 p0 q0 h12 p1 q1 p2 q2 hpq h _ hh hs.le
    d01 d02 d12 e0 e1 e2 f0 f1 f2 dpq
  have hsq : h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2 = (3 * h * Real.sqrt 2 / 4) ^ 2 := by
    linear_combination (-(h ^ 2) / 2) * ht2
  rw [hsq, Real.sqrt_sq (by positivity)] at key
  linarith

/-- 三脚の値段は先端 2 点の値段 `2h` 以上（`mono` と `two`）。 -/
theorem book_delta_ge [DecidableEq Book] (δ : Finset Book → ℝ)
    (hS : Shared (fun a b : Book => dist a b) δ) (h : ℝ) (hh : 0 < h) :
    2 * h ≤ δ {tip h 0, tip h 1, tip h 2} := by
  have hsub : ({tip h 0, tip h 1} : Finset Book) ⊆ {tip h 0, tip h 1, tip h 2} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hm := hS.mono _ _ hsub
  have h2 : δ {tip h 0, tip h 1} = dist (tip h 0) (tip h 1) :=
    hS.two _ _ (tip_ne_tip hh (by decide))
  rwa [h2, dist_tip_tip hh (by decide)] at hm

/-- 本の上の三脚の値段は、星型の木の全長 `3h` より真に小さい（`2√2 < 3`）。 -/
theorem book_delta_lt_tree [DecidableEq Book] (δ : Finset Book → ℝ)
    (hS : Shared (fun a b : Book => dist a b) δ) (h : ℝ) (hh : 0 < h) :
    δ {tip h 0, tip h 1, tip h 2} < 3 * h := by
  have ht : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact (book_delta_le δ hS h hh).trans_lt (mul_lt_mul_of_pos_right (by linarith) hh)

/-- 三脚の周長 ÷ 共有の値段 は `3/√2` 以上。 -/
theorem book_ratio_ge [DecidableEq Book] (δ : Finset Book → ℝ)
    (hS : Shared (fun a b : Book => dist a b) δ) (h : ℝ) (hh : 0 < h) :
    3 / Real.sqrt 2 ≤
      (dist (tip h 0) (tip h 1) + dist (tip h 1) (tip h 2) + dist (tip h 2) (tip h 0)) /
        δ {tip h 0, tip h 1, tip h 2} := by
  have ht0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hle := book_delta_le δ hS h hh
  have hge := book_delta_ge δ hS h hh
  rw [dist_tip_tip hh (by decide), dist_tip_tip hh (by decide), dist_tip_tip hh (by decide),
    div_le_div_iff₀ ht0 (by linarith)]
  linarith

end DIMENTION.OmegaBook
