import Mathlib

/-!
# OmegaBound

有限集合上の実数値関数 `δ`（点集合が共有するラベルの値段）と距離 `d` についての初等不等式。
テンソルの理論は Lean の外に置き、その帰結だけを仮定の束 `Shared d δ` として置く。
-/

namespace DIMENTION.OmegaBound

variable {X : Type*} [DecidableEq X]

/-- 仮定の束：(S1) 単調、(S2) 交わる集合での劣モジュラ性、(S3) 2 点、(S4) 3 点、`d` の対称性。 -/
structure Shared (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

/-- 1 点を足したときの増分の上界。(S2) を `I` と `{a, b, z}` に当てる。 -/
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

/-- 互いに異なる 5 点についての不等式。 -/
theorem five_point {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {a₁ a₂ a₃ p q : X}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q) :
    2 * δ {a₁, a₂, a₃} + d p q ≤
      (d a₁ p + d a₁ q) + (d a₂ p + d a₂ q) + (d a₃ p + d a₃ q) := by
  -- p を {a₁, a₂} に足す
  have e1 := copy_increment h (I := {a₁, a₂}) (a := a₁) (b := a₂) (z := p)
    (by simp) (by simp) h12 (by simp [h1p.symm, h2p.symm])
  -- q を {p, a₁, a₂} に足す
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

/-- 実数だけの主張。`hδ : 0 ≤ δ₃` を追加している（報告参照：無いと ω = -1, δ₃ = -6r が反例）。 -/
theorem omega_of_tripod (ω δ₃ r : ℝ) (hr : 0 < r) (hδ : 0 ≤ δ₃) (hper : 6 * r ≤ ω * δ₃)
    (hG : ∀ s : ℝ, 0 ≤ s → 2 * δ₃ + 2 * s ≤ 6 * Real.sqrt (r ^ 2 + s ^ 2)) :
    3 / Real.sqrt 2 ≤ ω := by
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ r * t / 4 := by positivity
  have key := hG (r * t / 4) hs0
  have hsq : r ^ 2 + (r * t / 4) ^ 2 = (3 * r * t / 4) ^ 2 := by
    have : (r * t / 4) ^ 2 = r ^ 2 * t ^ 2 / 16 := by ring
    have : (3 * r * t / 4) ^ 2 = 9 * r ^ 2 * t ^ 2 / 16 := by ring
    nlinarith [ht2]
  rw [hsq, Real.sqrt_sq (by positivity)] at key
  have hb : δ₃ ≤ 2 * r * t := by linarith
  rw [div_le_iff₀ ht0]
  rcases le_or_gt 0 ω with hω | hω
  · have : ω * δ₃ ≤ ω * (2 * r * t) := mul_le_mul_of_nonneg_left hb hω
    nlinarith
  · have : ω * δ₃ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hω.le hδ
    linarith

/-- 三脚の配置での不等式（`five_point` の特殊化）。 -/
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

/-- `Shared` の証人：実数直線。`δ` は点集合の幅（最大 − 最小、空集合では 0）。 -/
theorem shared_line :
    Shared (fun a b : ℝ => |a - b|)
      (fun S : Finset ℝ => if h : S.Nonempty then S.max' h - S.min' h else 0) where
  mono := by
    intro S T hST
    by_cases hS : S.Nonempty
    · have hT : T.Nonempty := hS.mono hST
      simp only [dif_pos hS, dif_pos hT]
      have h1 := T.le_max' _ (hST (S.max'_mem hS))
      have h2 := T.min'_le _ (hST (S.min'_mem hS))
      linarith
    · by_cases hT : T.Nonempty
      · simp only [dif_neg hS, dif_pos hT]
        have h1 := T.min'_le _ (T.max'_mem hT)
        linarith
      · simp only [dif_neg hS, dif_neg hT]
        exact le_refl _
  submod := by
    intro A B hI
    have hA : A.Nonempty := hI.mono Finset.inter_subset_left
    have hB : B.Nonempty := hI.mono Finset.inter_subset_right
    have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
    simp only [dif_pos hI, dif_pos hA, dif_pos hB, dif_pos hU]
    have hM := Finset.mem_inter.mp ((A ∩ B).max'_mem hI)
    have hm := Finset.mem_inter.mp ((A ∩ B).min'_mem hI)
    have a1 := A.le_max' _ hM.1
    have a2 := B.le_max' _ hM.2
    have a3 := A.min'_le _ hm.1
    have a4 := B.min'_le _ hm.2
    have hmax : (A ∪ B).max' hU + (A ∩ B).max' hI ≤ A.max' hA + B.max' hB := by
      rcases Finset.mem_union.mp ((A ∪ B).max'_mem hU) with h | h
      · have := A.le_max' _ h
        linarith
      · have := B.le_max' _ h
        linarith
    have hmin : A.min' hA + B.min' hB ≤ (A ∪ B).min' hU + (A ∩ B).min' hI := by
      rcases Finset.mem_union.mp ((A ∪ B).min'_mem hU) with h | h
      · have := A.min'_le _ h
        linarith
      · have := B.min'_le _ h
        linarith
    linarith
  two := by
    intro a b _
    have hS : ({a, b} : Finset ℝ).Nonempty := ⟨a, by simp⟩
    simp only [dif_pos hS]
    have hM := Finset.max'_mem _ hS
    have hm := Finset.min'_mem _ hS
    have a1 := Finset.le_max' ({a, b} : Finset ℝ) a (by simp)
    have a2 := Finset.le_max' ({a, b} : Finset ℝ) b (by simp)
    have a3 := Finset.min'_le ({a, b} : Finset ℝ) a (by simp)
    have a4 := Finset.min'_le ({a, b} : Finset ℝ) b (by simp)
    generalize Finset.max' ({a, b} : Finset ℝ) hS = M at *
    generalize Finset.min' ({a, b} : Finset ℝ) hS = m at *
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM hm
    apply le_antisymm
    · have := le_abs_self (a - b)
      have := neg_abs_le (a - b)
      rcases hM with e | e <;> rcases hm with e' | e' <;> linarith
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  three := by
    intro a b z _ _ _
    have hS : ({a, b, z} : Finset ℝ).Nonempty := ⟨a, by simp⟩
    simp only [dif_pos hS]
    have hM := Finset.max'_mem _ hS
    have hm := Finset.min'_mem _ hS
    generalize Finset.max' ({a, b, z} : Finset ℝ) hS = M at *
    generalize Finset.min' ({a, b, z} : Finset ℝ) hS = m at *
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM hm
    have := le_abs_self (a - b)
    have := neg_abs_le (a - b)
    have := le_abs_self (b - z)
    have := neg_abs_le (b - z)
    have := le_abs_self (z - a)
    have := neg_abs_le (z - a)
    rcases hM with e | e | e <;> rcases hm with e' | e' | e' <;> linarith
  symm := fun a b => abs_sub_comm a b

/-- `omega_of_tripod` の、`hG` を `s > 0` だけで要求する版（使うのは `s = r·√2/4` だけ）。 -/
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

/-- 結合定理：三脚の配置がすべての `s > 0` で取れるなら、周長 ≤ ω·δ から `3/√2 ≤ ω`。 -/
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

/-- `ω` に依る 5 点の不等式（`ω = 2` のとき pentagonal 不等式の形）。 -/
theorem five_point_omega {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {a₁ a₂ a₃ p q : X}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q)
    (ω : ℝ) (hω : 0 < ω)
    (hper : d a₁ a₂ + d a₂ a₃ + d a₃ a₁ ≤ ω * δ {a₁, a₂, a₃}) :
    (2 / ω) * (d a₁ a₂ + d a₂ a₃ + d a₃ a₁) + d p q ≤
      (d a₁ p + d a₁ q) + (d a₂ p + d a₂ q) + (d a₃ p + d a₃ q) := by
  have h5 := five_point h h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq
  have h1 := mul_le_mul_of_nonneg_left hper (div_pos two_pos hω).le
  have h2 : (2 / ω) * (ω * δ {a₁, a₂, a₃}) = 2 * δ {a₁, a₂, a₃} := by
    field_simp
  linarith

end DIMENTION.OmegaBound
