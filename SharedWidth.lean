import Mathlib

/-!
# SharedWidth

仮定の束 `Shared d δ` を満たす実体を、Euclid 平面の上に平均の幅として作る。

* 引き戻し：`shared_pullback`（1 点の値の条件つき）、条件なしの反例 `not_shared_pullback`、
  直線の幅の引き戻し `shared_width_pullback`（任意の関数）。
* 有限個の方向：`shared_directions`（一般の実内積空間）。
* 平面の平均の幅：`integral_abs_inner`、`meanWidth_pair`、`shared_meanWidth`、
  `meanWidth_triangle`、`meanWidth_square`。

`Shared`・`shared_smul`・`shared_add`・`shared_zero`・`width` は `DIMENTION/SharedCuts.lean` の写し
（import できないため書き写した）。
-/

namespace DIMENTION.SharedWidth

/-! ## 写し（元：SharedCuts.lean） -/

section Basic

variable {X : Type*} [DecidableEq X]

/-- 仮定の束（写し、元：`SharedCuts.lean`）。 -/
structure Shared (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

/-- 非負倍（写し、元：`SharedCuts.lean`）。 -/
theorem shared_smul {d : X → X → ℝ} {δ : Finset X → ℝ} (hS : Shared d δ) (c : ℝ) (hc : 0 ≤ c) :
    Shared (fun a b => c * d a b) (fun S => c * δ S) where
  mono := fun S T h => mul_le_mul_of_nonneg_left (hS.mono S T h) hc
  submod := by
    intro A B h
    have := mul_le_mul_of_nonneg_left (hS.submod A B h) hc
    simp only [mul_add] at this
    exact this
  two := fun a b h => by simp only [hS.two a b h]
  three := by
    intro a b z h1 h2 h3
    have := mul_le_mul_of_nonneg_left (hS.three a b z h1 h2 h3) hc
    show 2 * (c * δ {a, b, z}) ≤ c * d a b + c * d b z + c * d z a
    linarith
  symm := fun a b => by simp only [hS.symm a b]

/-- 和（写し、元：`SharedCuts.lean`）。 -/
theorem shared_add {d₁ d₂ : X → X → ℝ} {δ₁ δ₂ : Finset X → ℝ}
    (h₁ : Shared d₁ δ₁) (h₂ : Shared d₂ δ₂) :
    Shared (fun a b => d₁ a b + d₂ a b) (fun S => δ₁ S + δ₂ S) where
  mono := fun S T h => add_le_add (h₁.mono S T h) (h₂.mono S T h)
  submod := by
    intro A B h
    have := h₁.submod A B h
    have := h₂.submod A B h
    show δ₁ (A ∪ B) + δ₂ (A ∪ B) + (δ₁ (A ∩ B) + δ₂ (A ∩ B)) ≤ δ₁ A + δ₂ A + (δ₁ B + δ₂ B)
    linarith
  two := fun a b h => by simp only [h₁.two a b h, h₂.two a b h]
  three := by
    intro a b z h1 h2 h3
    have := h₁.three a b z h1 h2 h3
    have := h₂.three a b z h1 h2 h3
    show 2 * (δ₁ {a, b, z} + δ₂ {a, b, z}) ≤
      d₁ a b + d₂ a b + (d₁ b z + d₂ b z) + (d₁ z a + d₂ z a)
    linarith
  symm := fun a b => by simp only [h₁.symm a b, h₂.symm a b]

/-- 零（写し、元：`SharedCuts.lean`）。 -/
theorem shared_zero : Shared (fun _ _ : X => (0 : ℝ)) (fun _ => 0) := by
  constructor <;> intros <;> simp

/-- `Shared` の族の有限和（`SharedCuts.shared_sum_finset` を一般の族にしたもの）。 -/
theorem shared_finset_sum {κ : Type*} (s : Finset κ) {d : κ → X → X → ℝ} {δ : κ → Finset X → ℝ}
    (h : ∀ k, Shared (d k) (δ k)) :
    Shared (fun a b => ∑ k ∈ s, d k a b) (fun S => ∑ k ∈ s, δ k S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (shared_zero (X := X))
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact shared_add (h k) ih

end Basic

/-- 直線の上の点集合の幅（最大 − 最小、空なら 0）（写し、元：`SharedCuts.lean`）。 -/
noncomputable def width (S : Finset ℝ) : ℝ :=
  if h : S.Nonempty then S.max' h - S.min' h else 0

/-! ## 段 1：引き戻し -/

section Pullback

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- 任意の写像による引き戻し。1 点の値が `δ {y} = d y y ≥ 0` であることを使う
（この条件が無いと成り立たない：`not_shared_pullback`）。 -/
theorem shared_pullback {d : Y → Y → ℝ} {δ : Finset Y → ℝ} (f : X → Y) (hS : Shared d δ)
    (h1 : ∀ y, δ {y} = d y y) (h0 : ∀ y, 0 ≤ d y y) :
    Shared (fun a b => d (f a) (f b)) (fun S => δ (S.image f)) := by
  have two' : ∀ a b : Y, δ {a, b} = d a b := by
    intro a b
    by_cases h : a = b
    · subst h; simpa using h1 a
    · exact hS.two a b h
  refine ⟨fun S T h => hS.mono _ _ (Finset.image_subset_image h), ?_, ?_, ?_,
    fun a b => hS.symm _ _⟩
  · intro A B h
    have h2 := hS.mono _ _ (Finset.image_inter_subset f A B)
    have h3 := hS.submod (A.image f) (B.image f)
      ((h.image f).mono (Finset.image_inter_subset f A B))
    simp only [Finset.image_union]
    linarith
  · intro a b _
    simpa using two' (f a) (f b)
  · intro a b z _ _ _
    simp only [Finset.image_insert, Finset.image_singleton]
    generalize f a = p, f b = q, f z = r
    have s1 := hS.symm p r
    have s2 := hS.symm q r
    have s3 := hS.symm p q
    by_cases e1 : p = q
    · subst e1
      have := two' p r
      have := h0 p
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, Finset.insert_eq_of_mem]
      linarith
    by_cases e2 : q = r
    · subst e2
      have := two' p q
      have := h0 q
      simp only [Finset.mem_singleton, Finset.insert_eq_of_mem]
      linarith
    by_cases e3 : p = r
    · subst e3
      have := two' q p
      have := h0 p
      have e : ({p, q, p} : Finset Y) = {q, p} := by ext x; simp
      rw [e]
      linarith
    exact hS.three p q r e1 e2 e3

end Pullback

/-- 1 点の値の条件を外した引き戻しは成り立たない（1 点の空間、`d = 0`、`δ = 1`）。 -/
theorem not_shared_pullback :
    ∃ (d : Unit → Unit → ℝ) (δ : Finset Unit → ℝ) (f : Bool → Unit), Shared d δ ∧
      ¬ Shared (fun a b => d (f a) (f b)) (fun S => δ (S.image f)) := by
  refine ⟨fun _ _ => 0, fun _ => 1, fun _ => (), ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  · intros; exact le_refl _
  · intros; exact le_refl _
  · intro a b h; exact absurd rfl h
  · intro a b z h; exact absurd rfl h
  · intros; rfl
  · exact one_ne_zero (h.two true false (by decide))

section Width

variable {X : Type*}

theorem width_image (f : X → ℝ) (S : Finset X) (hS : S.Nonempty) :
    width (S.image f) = S.sup' hS f - S.inf' hS f := by
  rw [width, dif_pos (hS.image f), Finset.max'_eq_sup', Finset.min'_eq_inf',
    Finset.sup'_image, Finset.inf'_image]
  rfl

theorem width_image_empty (f : X → ℝ) : width ((∅ : Finset X).image f) = 0 := by
  simp [width]

variable [DecidableEq X]

theorem width_image_pair (f : X → ℝ) (a b : X) :
    width (({a, b} : Finset X).image f) = |f a - f b| := by
  rw [width_image f _ ⟨a, by simp⟩]
  simp [Finset.sup'_insert, Finset.inf'_insert, max_sub_min_eq_abs, abs_sub_comm]

/-- 3 点の幅の 2 倍は、3 つの差の絶対値の和（1 次元の恒等式、重なりも許す）。 -/
theorem width_image_triple (f : X → ℝ) (a b z : X) :
    2 * width (({a, b, z} : Finset X).image f) = |f a - f b| + |f b - f z| + |f z - f a| := by
  rw [width_image f _ (Finset.insert_nonempty _ _)]
  simp only [Finset.insert_nonempty, Finset.singleton_nonempty, Finset.sup'_insert,
    Finset.inf'_insert, Finset.sup'_singleton, Finset.inf'_singleton]
  generalize f a = p, f b = q, f z = r
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h1, h2, h3,
      sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right] <;> linarith

/-- 直線の幅は、任意の関数（単射でなくてよい）で引き戻しても `Shared`。 -/
theorem shared_width_pullback (f : X → ℝ) :
    Shared (fun a b => |f a - f b|) (fun S => width (S.image f)) where
  mono := by
    intro S T h
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [width_image_empty]
      rcases T.eq_empty_or_nonempty with rfl | hT
      · rw [width_image_empty]
      · rw [width_image f T hT]
        obtain ⟨x, hx⟩ := hT
        have := T.le_sup' f hx
        have := T.inf'_le f hx
        linarith
    · rw [width_image f S hS, width_image f T (hS.mono h)]
      have := Finset.sup'_mono f h hS
      have := Finset.inf'_mono f h hS
      linarith
  submod := by
    intro A B h
    have hA := h.mono Finset.inter_subset_left
    have hB := h.mono Finset.inter_subset_right
    rw [width_image f _ h, width_image f _ hA, width_image f _ hB,
      width_image f _ (hA.mono Finset.subset_union_left), Finset.sup'_union hA hB,
      Finset.inf'_union hA hB]
    have := Finset.sup'_mono f Finset.inter_subset_left h
    have := Finset.sup'_mono f Finset.inter_subset_right h
    have := Finset.inf'_mono f Finset.inter_subset_left h
    have := Finset.inf'_mono f Finset.inter_subset_right h
    have := max_add_min (A.sup' hA f) (B.sup' hB f)
    have := max_add_min (A.inf' hA f) (B.inf' hB f)
    have := le_min ‹(A ∩ B).sup' h f ≤ A.sup' hA f› ‹(A ∩ B).sup' h f ≤ B.sup' hB f›
    have := max_le ‹A.inf' hA f ≤ (A ∩ B).inf' h f› ‹B.inf' hB f ≤ (A ∩ B).inf' h f›
    linarith
  two := fun a b _ => width_image_pair f a b
  three := fun a b z _ _ _ => (width_image_triple f a b z).le
  symm := fun a b => abs_sub_comm _ _

end Width

/-! ## 段 2：有限個の方向 -/

/-- 実内積空間の有限個の方向への射影の幅の非負結合は `Shared`。 -/
theorem shared_directions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {κ : Type*} [Fintype κ] (u : κ → E) (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    Shared (fun a b : E => ∑ k, w k * |inner ℝ (u k) (a - b)|)
      (fun S => ∑ k, w k * width (S.image fun x => inner ℝ (u k) x)) := by
  simp only [inner_sub_right]
  exact shared_finset_sum Finset.univ fun k =>
    shared_smul (shared_width_pullback fun x : E => inner ℝ (u k) x) (w k) (hw k)

/-! ## 段 3：平面の平均の幅 -/

/-- Euclid 平面。 -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- 角度 `θ` の単位ベクトル。 -/
noncomputable def e (θ : ℝ) : P := !₂[Real.cos θ, Real.sin θ]

theorem inner_e (θ : ℝ) (v : P) : inner ℝ (e θ) v = Real.cos θ * v 0 + Real.sin θ * v 1 := by
  simp [e, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- 平均の幅。 -/
noncomputable def meanWidth (S : Finset P) : ℝ :=
  (1 / 4) * ∫ θ in (0 : ℝ)..(2 * Real.pi), width (S.image fun x => inner ℝ (e θ) x)

theorem continuous_inner_e (v : P) : Continuous fun θ => (inner ℝ (e θ) v : ℝ) := by
  simp only [inner_e]
  fun_prop

/-- 有限集合を固定すれば、方向ごとの幅は角度の連続関数。 -/
theorem continuous_width (S : Finset P) :
    Continuous fun θ => width (S.image fun x => inner ℝ (e θ) x) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [width_image_empty]
    exact continuous_const
  · simp only [width_image _ S hS]
    exact (Continuous.finset_sup'_apply hS fun x _ => continuous_inner_e x).sub
      (Continuous.finset_inf'_apply hS fun x _ => continuous_inner_e x)

theorem periodic_abs_cos : Function.Periodic (fun θ => |Real.cos θ|) (2 * Real.pi) := by
  intro θ
  simp only [Real.cos_add_two_pi]

/-- `|cos|` の 1 周期の積分は 4（始点は任意）。 -/
theorem integral_abs_cos (t : ℝ) : ∫ θ in t..(t + 2 * Real.pi), |Real.cos θ| = 4 := by
  have hpi := Real.pi_pos
  have hc : Continuous fun θ => |Real.cos θ| := Real.continuous_cos.abs
  rw [periodic_abs_cos.intervalIntegral_add_eq t (-(Real.pi / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.cos)]
    · rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)
  have h2 : ∫ θ in (Real.pi / 2)..(-(Real.pi / 2) + 2 * Real.pi), |Real.cos θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := fun θ => -Real.cos θ)]
    · have h3 : Real.sin (-(Real.pi / 2) + 2 * Real.pi) = -1 := by
        rw [Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
      rw [intervalIntegral.integral_neg, integral_cos, h3, Real.sin_pi_div_two]; norm_num
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
  rw [h1, h2]; norm_num

/-- 射影の長さの全方向の積分は、長さの 4 倍。 -/
theorem integral_abs_inner (v : P) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |inner ℝ (e θ) v| = 4 * ‖v‖ := by
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hn : ‖z‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [hz, Fin.sum_univ_two]
  have h0 : ‖v‖ * Real.cos z.arg = v 0 := by rw [← hn, Complex.norm_mul_cos_arg]
  have h1 : ‖v‖ * Real.sin z.arg = v 1 := by rw [← hn, Complex.norm_mul_sin_arg]
  have h : ∀ θ, |inner ℝ (e θ) v| = ‖v‖ * |Real.cos (θ - z.arg)| := by
    intro θ
    rw [inner_e, ← abs_of_nonneg (norm_nonneg v), ← abs_mul,
      Real.cos_sub]
    congr 1
    linear_combination (-Real.cos θ) * h0 - Real.sin θ * h1
  simp only [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun θ => |Real.cos θ|),
    show 2 * Real.pi - z.arg = (0 - z.arg) + 2 * Real.pi by ring, integral_abs_cos]
  ring

theorem integral_abs_sub (a b : P) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |inner ℝ (e θ) a - inner ℝ (e θ) b| = 4 * dist a b := by
  simp only [← inner_sub_right]
  rw [integral_abs_inner, dist_eq_norm]

theorem intervalIntegrable_abs_sub (a b : P) :
    IntervalIntegrable (fun θ => |(inner ℝ (e θ) a : ℝ) - inner ℝ (e θ) b|)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  ((continuous_inner_e a).sub (continuous_inner_e b)).abs.intervalIntegrable _ _

variable [DecidableEq P]

/-- 2 点の平均の幅は距離。 -/
theorem meanWidth_pair (a b : P) : meanWidth {a, b} = dist a b := by
  unfold meanWidth
  simp only [width_image_pair]
  rw [integral_abs_sub]
  ring

/-- 3 点の平均の幅の 2 倍は、三角形の周長（退化していてもよい）。 -/
theorem meanWidth_triangle (a b c : P) :
    2 * meanWidth {a, b, c} = dist a b + dist b c + dist c a := by
  have h : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      2 * width (({a, b, c} : Finset P).image fun x => inner ℝ (e θ) x)
        = 4 * dist a b + 4 * dist b c + 4 * dist c a := by
    simp only [width_image_triple]
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_abs_sub a b).add (intervalIntegrable_abs_sub b c))
        (intervalIntegrable_abs_sub c a),
      intervalIntegral.integral_add (intervalIntegrable_abs_sub a b)
        (intervalIntegrable_abs_sub b c),
      integral_abs_sub, integral_abs_sub, integral_abs_sub]
  rw [intervalIntegral.integral_const_mul] at h
  unfold meanWidth
  linarith

/-- Euclid 平面の距離と平均の幅は `Shared`。 -/
theorem shared_meanWidth : Shared (fun a b : P => dist a b) meanWidth where
  mono := by
    intro S T h
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact intervalIntegral.integral_mono_on (by positivity)
      ((continuous_width S).intervalIntegrable _ _) ((continuous_width T).intervalIntegrable _ _)
      fun θ _ => (shared_width_pullback fun x : P => inner ℝ (e θ) x).mono S T h
  submod := by
    intro A B h
    have hi := fun S => (continuous_width S).intervalIntegrable (μ := MeasureTheory.volume)
      0 (2 * Real.pi)
    have := intervalIntegral.integral_mono_on (by positivity)
      ((hi (A ∪ B)).add (hi (A ∩ B))) ((hi A).add (hi B))
      fun θ _ => (shared_width_pullback fun x : P => inner ℝ (e θ) x).submod A B h
    rw [intervalIntegral.integral_add (hi _) (hi _),
      intervalIntegral.integral_add (hi _) (hi _)] at this
    unfold meanWidth
    linarith
  two := fun a b _ => meanWidth_pair a b
  three := fun a b z _ _ _ => (meanWidth_triangle a b z).le
  symm := fun a b => dist_comm a b

/-- 単位正方形の 4 頂点の平均の幅は 2（周長の半分）。 -/
theorem meanWidth_square :
    meanWidth {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(1 : ℝ), 1], !₂[(0 : ℝ), 1]} = 2 := by
  have h : ∀ θ, width (({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(1 : ℝ), 1], !₂[(0 : ℝ), 1]} :
      Finset P).image fun x => inner ℝ (e θ) x)
        = |inner ℝ (e θ) (!₂[(1 : ℝ), 0] : P)| + |inner ℝ (e θ) (!₂[(0 : ℝ), 1] : P)| := by
    intro θ
    rw [width_image _ _ (Finset.insert_nonempty _ _)]
    simp only [Finset.insert_nonempty, Finset.singleton_nonempty, Finset.sup'_insert,
      Finset.inf'_insert, Finset.sup'_singleton,
      Finset.inf'_singleton, inner_e]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one,
      add_zero, zero_add]
    generalize Real.cos θ = c, Real.sin θ = s
    rcases le_total 0 c with h1 | h1 <;> rcases le_total 0 s with h2 | h2 <;>
      simp [abs_of_nonneg, abs_of_nonpos, h1, h2] <;> grind
  have n1 : ‖(!₂[(1 : ℝ), 0] : P)‖ = 1 := by simp [EuclideanSpace.norm_eq]
  have n2 : ‖(!₂[(0 : ℝ), 1] : P)‖ = 1 := by simp [EuclideanSpace.norm_eq]
  unfold meanWidth
  simp only [h]
  rw [intervalIntegral.integral_add ((continuous_inner_e _).abs.intervalIntegrable _ _)
    ((continuous_inner_e _).abs.intervalIntegrable _ _), integral_abs_inner, integral_abs_inner,
    n1, n2]
  norm_num

end DIMENTION.SharedWidth
