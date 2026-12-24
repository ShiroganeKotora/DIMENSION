import Mathlib

/-!
# SharedUnique

出典：`DIMENTION/SHARED_NOTES.md` §2 の 1・2、§4.1、§4.2（定理 C）、§9。

* `between_free`：測地線の上の点は無料（§2 の 1）。
* `path_upper`：点列を順に回る閉路の長さの半分は上界（§2 の 2 を、凸性なしの任意の順に一般化）。
* `corner_step`：§4.2 の帰納法の一段（角を切る点 `x` を足す）を一般の距離で。
* `five_point_lower`：5 点の下界（§4.1）。
* `triangle_delta_eq`：平面の 3 点では `2δ = 周長`（§4.1 の系）。
* `hull_free`・`hull_free_set`：平面で凸包の点は無料（§2 の 4、§4.3 の (S6)）。
* `shared_plane_unique_triangle`：凸包が三角形（または線分）の有限集合で `δ = meanWidth`。
* `quad_delta_eq`・`shared_plane_unique_quad`：辺の延長が交わる四角形で `δ = meanWidth`
  （§4.2 の帰納法の一段）。

一般の有限集合での一意性も証明済み（末尾の `section PlaneUnique`、`shared_plane_unique`：2 点以上のどの有限集合でも
δ = meanWidth）。頂点の巡回順は使わず、超過 δ − meanWidth が点を足しても増えないこと（`excess_insert`）による。

`Shared`・`copy_increment` は `OmegaBound.lean` の写し、`width` 以下の平均の幅の部分は
`SharedWidth.lean` の写し（import できないため証明ごと書き写した）。
-/

namespace DIMENTION.SharedUnique

section Basic

variable {X : Type*} [DecidableEq X]

/-- 仮定の束（写し、元：`OmegaBound.lean`）。 -/
structure Shared (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

/-- 1 点を足したときの増分の上界（写し、元：`OmegaBound.lean`）。 -/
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

/-- 測地線の上の点は無料（記録 §2 の 1）。`z` が `a, b ∈ I` の「間」にあれば値段は変わらない。 -/
theorem between_free {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {I : Finset X} {a b z : X} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hz : z ∉ I)
    (hbet : d a z + d z b = d a b) : δ (insert z I) = δ I := by
  have h1 := copy_increment h ha hb hab hz
  have h2 := h.mono I (insert z I) (Finset.subset_insert z I)
  rw [hbet, sub_self, zero_div] at h1
  linarith

/-- `between_free` の、`z ∉ I` を外した形（`z ∈ I` なら自明）。 -/
theorem between_free' {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {I : Finset X} {a b z : X} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hbet : d a z + d z b = d a b) : δ (insert z I) = δ I := by
  by_cases hz : z ∈ I
  · rw [Finset.insert_eq_of_mem hz]
  · exact between_free h ha hb hab hz hbet

/-- 点列 `a, l₁, l₂, …` を順にたどる折れ線の長さ。 -/
def pathLen (d : X → X → ℝ) : X → List X → ℝ
  | _, [] => 0
  | a, b :: l => d a b + pathLen d b l

/-- 閉路の上界（記録 §2 の 2 を一般化：凸性も平面も使わず、どの順の点列でも成り立つ）。
`p, q, r₁, …, rₖ, p` を回る閉路の長さは `2δ` 以上。 -/
theorem path_upper {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ) :
    ∀ (r : List X) (p q : X), (p :: q :: r).Nodup →
      2 * δ (insert p (insert q r.toFinset)) ≤ pathLen d p (q :: r ++ [p]) := by
  intro r
  induction r with
  | nil =>
    intro p q hnd
    have hpq : p ≠ q := by simpa using hnd
    simp only [List.toFinset_nil, insert_empty_eq, List.nil_append, pathLen, add_zero,
      List.cons_append]
    rw [h.two p q hpq, h.symm q p]
    linarith
  | cons q' r' ih =>
    intro p q hnd
    have hnd' : (p :: q' :: r').Nodup :=
      hnd.sublist (List.Sublist.cons_cons p (List.Sublist.cons q (List.Sublist.refl _)))
    have h1 := ih p q' hnd'
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hpq, hpq', hpr⟩, ⟨hqq', hqr⟩, _⟩ := hnd
    have hz : q ∉ insert p (insert q' r'.toFinset) := by
      simp only [Finset.mem_insert, List.mem_toFinset, not_or]
      exact ⟨fun e => hpq e.symm, hqq', hqr⟩
    have h2 := copy_increment h (I := insert p (insert q' r'.toFinset)) (a := p) (b := q')
      (z := q) (by simp) (by simp) hpq' hz
    rw [Finset.insert_comm q p] at h2
    simp only [List.toFinset_cons, List.cons_append, pathLen] at h1 ⊢
    linarith

/-- 角を切る一段（記録 §4.2 の帰納法の一段を一般の距離で）：`v₂, v₃ ∈ V`、`x ∉ V` なら、
`V ∪ {x}` の任意の部分集合 `V'` について `2δ V' − (d v₂ x + d x v₃ − d v₂ v₃) ≤ 2δ V`。 -/
theorem corner_step {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ)
    {V V' : Finset X} {v₂ v₃ x : X} (h2 : v₂ ∈ V) (h3 : v₃ ∈ V) (h23 : v₂ ≠ v₃) (hx : x ∉ V)
    (hV' : V' ⊆ insert x V) :
    2 * δ V' - (d v₂ x + d x v₃ - d v₂ v₃) ≤ 2 * δ V := by
  have hc := copy_increment h h2 h3 h23 hx
  have hm := h.mono _ _ hV'
  linarith

/-- 5 点の下界（記録 §4.1）。 -/
theorem five_point_lower {d : X → X → ℝ} {δ : Finset X → ℝ} (h : Shared d δ) {a b c x y : X}
    (hab : a ≠ b) (hac : a ≠ c) (hax : a ≠ x) (hay : a ≠ y) (hbc : b ≠ c) (hbx : b ≠ x)
    (hby : b ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) :
    d x y + (d a c + d b c - d a y - d c y - d b x - d c x) / 2 ≤ δ {a, b, c} := by
  -- (S2) を {a,c,x} と {a,c,y} に
  have i1 : ({a, c, x} : Finset X) ∩ {a, c, y} = {a, c} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> subst h1 <;> simp_all
    · rintro (h1 | h1) <;> simp [h1]
  have hs1 := h.submod {a, c, x} {a, c, y} ⟨a, by rw [i1]; simp⟩
  rw [i1, h.two a c hac] at hs1
  have hm1 : δ {x, y} ≤ δ (({a, c, x} : Finset X) ∪ {a, c, y}) :=
    h.mono _ _ (by intro w; simp only [Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union]; tauto)
  rw [h.two x y hxy] at hm1
  have t1 := h.three a c y hac hcy hay
  -- (S2) を {a,b,c} と {b,c,x} に
  have i2 : ({a, b, c} : Finset X) ∩ {b, c, x} = {b, c} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> subst h1 <;> simp_all
    · rintro (h1 | h1) <;> simp [h1]
  have hs2 := h.submod {a, b, c} {b, c, x} ⟨b, by rw [i2]; simp⟩
  rw [i2, h.two b c hbc] at hs2
  have hm2 : δ {a, c, x} ≤ δ (({a, b, c} : Finset X) ∪ {b, c, x}) :=
    h.mono _ _ (by intro w; simp only [Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union]; tauto)
  have t2 := h.three b c x hbc hcx hbx
  have s1 := h.symm y a
  have s2 := h.symm x b
  linarith

end Basic

/-! ## 写し（元：SharedWidth.lean）：直線の幅と平面の平均の幅 -/

/-- 直線の上の点集合の幅（写し、元：`SharedWidth.lean`）。 -/
noncomputable def width (S : Finset ℝ) : ℝ :=
  if h : S.Nonempty then S.max' h - S.min' h else 0

section Width

variable {X : Type*}

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem width_image (f : X → ℝ) (S : Finset X) (hS : S.Nonempty) :
    width (S.image f) = S.sup' hS f - S.inf' hS f := by
  rw [width, dif_pos (hS.image f), Finset.max'_eq_sup', Finset.min'_eq_inf',
    Finset.sup'_image, Finset.inf'_image]
  rfl

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem width_image_empty (f : X → ℝ) : width ((∅ : Finset X).image f) = 0 := by
  simp [width]

variable [DecidableEq X]

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem width_image_pair (f : X → ℝ) (a b : X) :
    width (({a, b} : Finset X).image f) = |f a - f b| := by
  rw [width_image f _ ⟨a, by simp⟩]
  simp [Finset.sup'_insert, Finset.inf'_insert, max_sub_min_eq_abs, abs_sub_comm]

/-- 写し（元：`SharedWidth.lean`）。 -/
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

/-- 直線の幅の引き戻しは `Shared`（写し、元：`SharedWidth.lean`）。 -/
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

/-- Euclid 平面（写し、元：`SharedWidth.lean`）。 -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- 角度 `θ` の単位ベクトル（写し、元：`SharedWidth.lean`）。 -/
noncomputable def e (θ : ℝ) : P := !₂[Real.cos θ, Real.sin θ]

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem inner_e (θ : ℝ) (v : P) : inner ℝ (e θ) v = Real.cos θ * v 0 + Real.sin θ * v 1 := by
  simp [e, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- 平均の幅（写し、元：`SharedWidth.lean`）。 -/
noncomputable def meanWidth (S : Finset P) : ℝ :=
  (1 / 4) * ∫ θ in (0 : ℝ)..(2 * Real.pi), width (S.image fun x => inner ℝ (e θ) x)

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem continuous_inner_e (v : P) : Continuous fun θ => (inner ℝ (e θ) v : ℝ) := by
  simp only [inner_e]
  fun_prop

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem continuous_width (S : Finset P) :
    Continuous fun θ => width (S.image fun x => inner ℝ (e θ) x) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [width_image_empty]
    exact continuous_const
  · simp only [width_image _ S hS]
    exact (Continuous.finset_sup'_apply hS fun x _ => continuous_inner_e x).sub
      (Continuous.finset_inf'_apply hS fun x _ => continuous_inner_e x)

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem periodic_abs_cos : Function.Periodic (fun θ => |Real.cos θ|) (2 * Real.pi) := by
  intro θ
  simp only [Real.cos_add_two_pi]

/-- 写し（元：`SharedWidth.lean`）。 -/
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

/-- 写し（元：`SharedWidth.lean`）。 -/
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

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem integral_abs_sub (a b : P) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |inner ℝ (e θ) a - inner ℝ (e θ) b| = 4 * dist a b := by
  simp only [← inner_sub_right]
  rw [integral_abs_inner, dist_eq_norm]

/-- 写し（元：`SharedWidth.lean`）。 -/
theorem intervalIntegrable_abs_sub (a b : P) :
    IntervalIntegrable (fun θ => |(inner ℝ (e θ) a : ℝ) - inner ℝ (e θ) b|)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  ((continuous_inner_e a).sub (continuous_inner_e b)).abs.intervalIntegrable _ _

section Plane

variable [DecidableEq P]

/-- 2 点の平均の幅は距離（写し、元：`SharedWidth.lean`）。 -/
theorem meanWidth_pair (a b : P) : meanWidth {a, b} = dist a b := by
  unfold meanWidth
  simp only [width_image_pair]
  rw [integral_abs_sub]
  ring

/-- 3 点の平均の幅の 2 倍は周長（写し、元：`SharedWidth.lean`）。 -/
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

/-- 平面の距離と平均の幅は `Shared`（写し、元：`SharedWidth.lean`）。 -/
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

/-! ## 平面の上の `Shared` -/

omit [DecidableEq P] in
/-- 直線から遠い点への距離の評価（`triangle_lower` の補題）。`t` が十分大きければ
`‖v‖·‖w − t•v‖ ≤ t‖v‖² − ⟪w, v⟫ + η‖v‖`。 -/
theorem norm_sub_smul_le (w v : P) {η t : ℝ} (hη : 0 < η)
    (ht : 2 * η * ‖w‖ * ‖v‖ + ‖v‖ * ‖w‖ ^ 2 ≤ 2 * η * (t * ‖v‖ ^ 2)) :
    ‖v‖ * ‖w - t • v‖ ≤ t * ‖v‖ ^ 2 - inner ℝ w v + η * ‖v‖ := by
  have hL := norm_nonneg v
  have hW := norm_nonneg w
  have hsq : ‖w - t • v‖ ^ 2 = ‖w‖ ^ 2 - 2 * t * inner ℝ w v + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hq := abs_le.mp (abs_real_inner_le_norm w v)
  set q := inner ℝ w v
  have hA : ‖v‖ * ‖w‖ ^ 2 ≤ 2 * η * (t * ‖v‖ ^ 2 - q) := by nlinarith
  have hA0 : 0 ≤ t * ‖v‖ ^ 2 - q := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_nonneg hL (sq_nonneg ‖w‖)]
  have hR : 0 ≤ t * ‖v‖ ^ 2 - q + η * ‖v‖ := by nlinarith
  apply le_of_pow_le_pow_left₀ two_ne_zero hR
  rw [mul_pow, hsq]
  nlinarith [mul_le_mul_of_nonneg_left hA hL, sq_nonneg q, sq_nonneg (η * ‖v‖)]

/-- 平面の相異なる 3 点で、周長 ≤ `2δ`（記録 §4.1 の系：`x, y` を直線 `ab` の上で遠ざける）。 -/
theorem triangle_lower {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {a b c : P} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    dist a b + dist b c + dist c a ≤ 2 * δ {a, b, c} := by
  set v := b - a with hvdef
  have hv : v ≠ 0 := sub_ne_zero.mpr hab.symm
  have hL : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  set K := ‖c - a‖ + ‖c - b‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  set t := (K + K ^ 2 / (2 * η)) / ‖v‖ with htdef
  have htL : t * ‖v‖ = K + K ^ 2 / (2 * η) := by
    rw [htdef]; field_simp
  have hKt : K ≤ t * ‖v‖ := by rw [htL]; have : 0 ≤ K ^ 2 / (2 * η) := by positivity
                               linarith
  have ht0 : 0 < t := by rw [htdef]; positivity
  have key : 2 * η * (t * ‖v‖ ^ 2) = ‖v‖ * (2 * η * K + K ^ 2) := by
    rw [show t * ‖v‖ ^ 2 = (t * ‖v‖) * ‖v‖ by ring, htL]
    field_simp
  set x := b + t • v with hx
  set y := a - t • v with hy
  -- 距離
  have dab : dist a b = ‖v‖ := by rw [dist_eq_norm, norm_sub_rev]
  have exy : x - y = (1 + 2 * t) • v := by rw [hx, hy, hvdef]; module
  have dxy : dist x y = (1 + 2 * t) * ‖v‖ := by
    rw [dist_eq_norm, exy, norm_smul, Real.norm_of_nonneg (by linarith)]
  have eay : a - y = t • v := by rw [hy]; abel
  have day : dist a y = t * ‖v‖ := by
    rw [dist_eq_norm, eay, norm_smul, Real.norm_of_nonneg ht0.le]
  have ebx : b - x = -(t • v) := by rw [hx]; abel
  have dbx : dist b x = t * ‖v‖ := by
    rw [dist_eq_norm, ebx, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
  have eax : a - x = -((1 + t) • v) := by rw [hx, hvdef]; module
  have dax : dist a x = (1 + t) * ‖v‖ := by
    rw [dist_eq_norm, eax, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
  have eby : b - y = (1 + t) • v := by rw [hy, hvdef]; module
  have dby : dist b y = (1 + t) * ‖v‖ := by
    rw [dist_eq_norm, eby, norm_smul, Real.norm_of_nonneg (by linarith)]
  have ecx : c - x = (c - b) - t • v := by rw [hx]; abel
  have ecy : c - y = (c - a) - t • (-v) := by rw [hy, smul_neg]; abel
  -- 遠い点の評価
  have hcb := norm_nonneg (c - b)
  have hca := norm_nonneg (c - a)
  have hcbK : ‖c - b‖ ≤ K := by linarith
  have hcaK : ‖c - a‖ ≤ K := by linarith
  have hKsq : ∀ s : ℝ, 0 ≤ s → s ≤ K →
      2 * η * s * ‖v‖ + ‖v‖ * s ^ 2 ≤ ‖v‖ * (2 * η * K + K ^ 2) := by
    intro s hs0 hsK
    have h1 := mul_le_mul_of_nonneg_left hsK (by positivity : 0 ≤ 2 * η)
    have h2 := pow_le_pow_left₀ hs0 hsK 2
    have h3 : 2 * η * s + s ^ 2 ≤ 2 * η * K + K ^ 2 := add_le_add h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 hL.le
    linarith
  have bx := norm_sub_smul_le (c - b) v (t := t) hη0 (by rw [key]; exact hKsq _ hcb hcbK)
  have by' := norm_sub_smul_le (c - a) (-v) (t := t) hη0
    (by rw [norm_neg, key]; exact hKsq _ hca hcaK)
  rw [norm_neg, inner_neg_right, ← ecy] at by'
  rw [← ecx] at bx
  have hin : inner ℝ (c - a) v - inner ℝ (c - b) v = ‖v‖ ^ 2 := by
    rw [← inner_sub_left, show c - a - (c - b) = v by rw [hvdef]; abel,
      real_inner_self_eq_norm_sq]
  have hsum : ‖c - x‖ + ‖c - y‖ ≤ (1 + 2 * t) * ‖v‖ + 2 * η := by
    have : ‖v‖ * (‖c - x‖ + ‖c - y‖) ≤ ‖v‖ * ((1 + 2 * t) * ‖v‖ + 2 * η) := by
      have e1 : ‖v‖ * (‖c - x‖ + ‖c - y‖) = ‖v‖ * ‖c - x‖ + ‖v‖ * ‖c - y‖ := by ring
      have e2 : ‖v‖ * ((1 + 2 * t) * ‖v‖ + 2 * η)
          = (t * ‖v‖ ^ 2 - inner ℝ (c - b) v + η * ‖v‖)
            + (t * ‖v‖ ^ 2 - -inner ℝ (c - a) v + η * ‖v‖) := by
        linear_combination (-1 : ℝ) * hin
      rw [e1, e2]
      exact add_le_add bx by'
    exact le_of_mul_le_mul_left this hL
  -- 相異なること
  have hcx : c ≠ x := by
    intro hc
    have h1 := norm_sub_norm_le (t • v) (c - b)
    rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev (t • v) (c - b), ← ecx,
      sub_eq_zero.mpr hc, norm_zero] at h1
    linarith
  have hcy : c ≠ y := by
    intro hc
    have h1 := norm_sub_norm_le (t • -v) (c - a)
    rw [norm_sub_rev (t • -v) (c - a), ← ecy, sub_eq_zero.mpr hc, norm_zero, norm_smul,
      Real.norm_of_nonneg ht0.le, norm_neg] at h1
    linarith
  have p1 : 0 < (1 + t) * ‖v‖ := mul_pos (by linarith) hL
  have p2 : 0 < t * ‖v‖ := mul_pos ht0 hL
  have p3 : 0 < (1 + 2 * t) * ‖v‖ := mul_pos (by linarith) hL
  have hax : a ≠ x := fun e' => by rw [e', dist_self] at dax; linarith
  have hay : a ≠ y := fun e' => by rw [e', dist_self] at day; linarith
  have hbx : b ≠ x := fun e' => by rw [e', dist_self] at dbx; linarith
  have hby : b ≠ y := fun e' => by rw [e', dist_self] at dby; linarith
  have hxy : x ≠ y := fun e' => by rw [e', dist_self] at dxy; linarith
  have h5 := five_point_lower h hab hac hax hay hbc hbx hby hcx hcy hxy
  try simp only at h5
  rw [dxy, day, dbx, dist_eq_norm c y, dist_eq_norm c x] at h5
  rw [dab, dist_comm c a]
  linarith

/-- 平面の 3 点（全部が一致する場合を除く）で `2δ = 周長`（記録 §4.1 の系＋(S4)）。
3 点が一直線でも、2 点が重なってもよい。3 点とも一致する場合は `δ` の 1 点の値が
`Shared` から決まらないので除く。 -/
theorem triangle_delta_eq {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    (a b c : P) (hne : ¬ (a = b ∧ b = c)) :
    2 * δ {a, b, c} = dist a b + dist b c + dist c a := by
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := fun e' => hne ⟨rfl, e'⟩
    have e' : ({a, a, c} : Finset P) = {a, c} := by ext; simp
    have := h.two a c hac
    try simp only at this
    rw [e', this, dist_self, dist_comm c a]
    ring
  by_cases hbc : b = c
  · subst hbc
    have e' : ({a, b, b} : Finset P) = {a, b} := by ext; simp
    have := h.two a b hab
    try simp only at this
    rw [e', this, dist_self, dist_comm b a]
    ring
  by_cases hac : a = c
  · subst hac
    have e' : ({a, b, a} : Finset P) = {a, b} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := h.two a b hab
    try simp only at this
    rw [e', this, dist_self, dist_comm b a]
    ring
  exact le_antisymm (h.three a b c hab hbc hac) (triangle_lower h hab hbc hac)

/-- 凸包の点は無料（記録 §2 の 4・§4.3 の (S6)）。`T ⊆ I` が空でなく、`q` が `T` の凸包の点なら
`δ (insert q I) = δ I`。 -/
theorem hull_free {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ) (I : Finset P) :
    ∀ T : Finset P, T.Nonempty → T ⊆ I → ∀ q ∈ convexHull ℝ (T : Set P),
      δ (insert q I) = δ I := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro hT; exact absurd hT (by simp)
  | insert p T' hpT ih =>
    intro _ hsub q hq
    have hpI : p ∈ I := hsub (Finset.mem_insert_self p T')
    rcases T'.eq_empty_or_nonempty with hT' | hT'
    · subst hT'
      simp only [insert_empty_eq, Finset.coe_singleton, convexHull_singleton,
        Set.mem_singleton_iff] at hq
      rw [hq, Finset.insert_eq_of_mem hpI]
    · rw [Finset.coe_insert, convexHull_insert (by simpa using hT')] at hq
      obtain ⟨p', hp', q', hq', hseg⟩ := (mem_convexJoin).mp hq
      rw [Set.mem_singleton_iff] at hp'
      subst hp'
      have hih := ih hT' ((Finset.subset_insert p' T').trans hsub) q' hq'
      have hle1 := h.mono I (insert q I) (Finset.subset_insert q I)
      by_cases hqm : q ∈ insert q' I
      · have := h.mono (insert q I) (insert q' I)
          (Finset.insert_subset hqm (Finset.subset_insert q' I))
        linarith
      · have hpq' : p' ≠ q' := by
          intro e'
          subst e'
          rw [segment_same, Set.mem_singleton_iff] at hseg
          exact hqm (by rw [hseg]; exact Finset.mem_insert_of_mem hpI)
        have hbf := between_free h (I := insert q' I) (a := p') (b := q') (z := q)
          (Finset.mem_insert_of_mem hpI) (Finset.mem_insert_self q' I) hpq' hqm
          (dist_add_dist_of_mem_segment hseg)
        have := h.mono (insert q I) (insert q (insert q' I))
          (Finset.insert_subset_insert q (Finset.subset_insert q' I))
        linarith

/-- 凸包の点を何個足しても値段は変わらない：`T ⊆ S ⊆ conv T`（`T` 空でない）なら `δ S = δ T`。 -/
theorem hull_free_set {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {S T : Finset P} (hT : T.Nonempty) (hTS : T ⊆ S)
    (hS : (S : Set P) ⊆ convexHull ℝ (T : Set P)) : δ S = δ T := by
  have key : ∀ U : Finset P, (U : Set P) ⊆ convexHull ℝ (T : Set P) → δ (U ∪ T) = δ T := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert q U _ ih =>
      intro hU
      rw [Finset.coe_insert, Set.insert_subset_iff] at hU
      rw [Finset.insert_union, hull_free h (U ∪ T) T hT Finset.subset_union_right q hU.1,
        ih hU.2]
  have := key S hS
  rwa [Finset.union_eq_left.mpr hTS] at this

/-- 定理 C の、凸包が三角形（退化して線分でもよい）の場合：`a, b, c ∈ S ⊆ conv {a, b, c}`
（3 点とも一致はしない）なら `δ S = meanWidth S`。三角形とその内部の点、線分とその上の点を含む。 -/
theorem shared_plane_unique_triangle {δ : Finset P → ℝ}
    (h : Shared (fun a b : P => dist a b) δ) {S : Finset P} {a b c : P}
    (hne : ¬ (a = b ∧ b = c)) (hsub : ({a, b, c} : Finset P) ⊆ S)
    (hS : (S : Set P) ⊆ convexHull ℝ (({a, b, c} : Finset P) : Set P)) :
    δ S = meanWidth S := by
  rw [hull_free_set h ⟨a, by simp⟩ hsub hS,
    hull_free_set shared_meanWidth ⟨a, by simp⟩ hsub hS]
  have h1 := triangle_delta_eq h a b c hne
  have h2 := triangle_delta_eq shared_meanWidth a b c hne
  linarith

/-- 辺の延長が交わる四角形（記録 §4.2 の帰納法の一段）：相異なる `v₁, v₂, v₃, v₄` と、
`v₂ ∈ [v₁, x]`、`v₃ ∈ [v₄, x]` となる点 `x`（`x ≠ v₂, v₃`）があれば
`2δ {v₁, v₂, v₃, v₄} = |v₁v₂| + |v₂v₃| + |v₃v₄| + |v₄v₁|`。
上界は `path_upper`（順序だけ）、下界は `copy_increment` を辺 `v₂v₃` と `x` に当て、
`{v₁, v₄, x}` の三角形の値（`triangle_delta_eq`）と単調性。 -/
theorem quad_delta_eq {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {v₁ v₂ v₃ v₄ x : P} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃)
    (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) (hx2 : x ≠ v₂) (hx3 : x ≠ v₃)
    (hs2 : v₂ ∈ segment ℝ v₁ x) (hs3 : v₃ ∈ segment ℝ v₄ x) :
    2 * δ {v₁, v₂, v₃, v₄} = dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₄ + dist v₄ v₁ := by
  have hx1 : x ≠ v₁ := by
    rintro rfl; rw [segment_same, Set.mem_singleton_iff] at hs2; exact h12 hs2.symm
  have hx4 : x ≠ v₄ := by
    rintro rfl; rw [segment_same, Set.mem_singleton_iff] at hs3; exact h34 hs3
  -- 上界
  have hup := path_upper h [v₃, v₄] v₁ v₂ (by simp [*, Ne.symm])
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, List.cons_append,
    List.nil_append, pathLen, add_zero] at hup
  -- 下界
  have hz : x ∉ ({v₁, v₂, v₃, v₄} : Finset P) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx1, hx2, hx3, hx4⟩
  have hc := copy_increment h (I := {v₁, v₂, v₃, v₄}) (a := v₂) (b := v₃) (z := x)
    (by simp) (by simp) h23 hz
  have hm := h.mono {v₁, v₄, x} (insert x {v₁, v₂, v₃, v₄}) (by
    intro w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have ht := triangle_delta_eq h v₁ v₄ x (fun e' => h14 e'.1)
  have c2 := dist_add_dist_of_mem_segment hs2
  have c3 := dist_add_dist_of_mem_segment hs3
  try simp only at hc
  have s1 := dist_comm x v₁
  have s2 := dist_comm v₄ v₃
  have s3 := dist_comm x v₃
  have s4 := dist_comm v₄ v₁
  linarith

/-- 定理 C の四角形の場合：`quad_delta_eq` の配置で `δ {v₁, v₂, v₃, v₄} = meanWidth {v₁, v₂, v₃, v₄}`。 -/
theorem shared_plane_unique_quad {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {v₁ v₂ v₃ v₄ x : P} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃)
    (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) (hx2 : x ≠ v₂) (hx3 : x ≠ v₃)
    (hs2 : v₂ ∈ segment ℝ v₁ x) (hs3 : v₃ ∈ segment ℝ v₄ x) :
    δ {v₁, v₂, v₃, v₄} = meanWidth {v₁, v₂, v₃, v₄} := by
  have h1 := quad_delta_eq h h12 h13 h14 h23 h24 h34 hx2 hx3 hs2 hs3
  have h2 := quad_delta_eq shared_meanWidth h12 h13 h14 h23 h24 h34 hx2 hx3 hs2 hs3
  linarith

end Plane

section PlaneUnique

variable [DecidableEq P]

/-! ## 一般の有限集合（定理 C）

凸多角形の巡回順は使わない。超過 `δ S - meanWidth S` を考え、
* `excess_cut`：`A ∩ B` の凸包で `A` と `B` が仕切られていれば、超過は劣加法的。
* `excess_insert`：2 点以上の集合に点を足しても超過は増えない（どんな点でもよい）。

2 点から始めて点を足せば超過 ≤ 0、大きな三角形（超過 0）まで点を足せば超過 ≥ 0。 -/

omit [DecidableEq P] in
/-- 線分 `[u, v]` の上の点での一次関数の値は、両端の値の小さい方以上。 -/
theorem min_le_of_mem_segment {f : P → ℝ} (hf : IsLinearMap ℝ f) {u v c : P}
    (hc : c ∈ segment ℝ u v) : min (f u) (f v) ≤ f c :=
  (convex_halfSpace_ge hf (min (f u) (f v))).segment_subset
    (Set.mem_setOf_eq ▸ min_le_left (f u) (f v)) (Set.mem_setOf_eq ▸ min_le_right (f u) (f v)) hc

/-- 仕切りの条件のもとで、最大値は `A, B` について優加法的（等号の側）。 -/
theorem sup_cut {f : P → ℝ} (hf : IsLinearMap ℝ f) {A B : Finset P} (hC : (A ∩ B).Nonempty)
    (hA : A.Nonempty) (hB : B.Nonempty) (hU : (A ∪ B).Nonempty)
    (H : ∀ u ∈ A, ∀ v ∈ B, ∃ c ∈ segment ℝ u v, c ∈ convexHull ℝ ((A ∩ B : Finset P) : Set P)) :
    A.sup' hA f + B.sup' hB f ≤ (A ∪ B).sup' hU f + (A ∩ B).sup' hC f := by
  obtain ⟨u, hu, eu⟩ := Finset.exists_mem_eq_sup' hA f
  obtain ⟨v, hv, ev⟩ := Finset.exists_mem_eq_sup' hB f
  obtain ⟨c, hc1, hc2⟩ := H u hu v hv
  have h1 := min_le_of_mem_segment hf hc1
  have h2 : f c ≤ (A ∩ B).sup' hC f :=
    convexHull_min (fun x hx => Finset.le_sup' f (Finset.mem_coe.mp hx))
      (convex_halfSpace_le hf ((A ∩ B).sup' hC f)) hc2
  have h3 : max (f u) (f v) ≤ (A ∪ B).sup' hU f :=
    max_le (Finset.le_sup' f (Finset.mem_union_left _ hu))
      (Finset.le_sup' f (Finset.mem_union_right _ hv))
  rw [eu, ev, ← max_add_min (f u) (f v)]
  exact add_le_add h3 (h1.trans h2)

/-- `sup_cut` の幅の形。 -/
theorem width_cut {f : P → ℝ} (hf : IsLinearMap ℝ f) {A B : Finset P} (hC : (A ∩ B).Nonempty)
    (H : ∀ u ∈ A, ∀ v ∈ B, ∃ c ∈ segment ℝ u v, c ∈ convexHull ℝ ((A ∩ B : Finset P) : Set P)) :
    width (A.image f) + width (B.image f) ≤ width ((A ∪ B).image f) + width ((A ∩ B).image f) := by
  have hA := hC.mono Finset.inter_subset_left
  have hB := hC.mono Finset.inter_subset_right
  have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hg : IsLinearMap ℝ fun x => -f x :=
    ⟨fun x y => by rw [hf.map_add]; ring, fun c x => by rw [hf.map_smul]; simp⟩
  have neg : ∀ (S : Finset P) (hS : S.Nonempty), S.sup' hS (fun x => -f x) = -S.inf' hS f := by
    intro S hS
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun x hx => neg_le_neg (Finset.inf'_le f hx)
    · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_inf' hS f
      rw [ex]
      exact Finset.le_sup' (fun x => -f x) hx
  have h1 := sup_cut hf hC hA hB hU H
  have h2 := sup_cut hg hC hA hB hU H
  rw [neg, neg, neg, neg] at h2
  rw [width_image f _ hA, width_image f _ hB, width_image f _ hU, width_image f _ hC]
  linarith

/-- `A` の点と `B` の点を結ぶ線分がいつも `conv (A ∩ B)` に当たるなら、平均の幅の劣モジュラ性は
等号（ここでは逆向きの不等式だけを述べる）。 -/
theorem meanWidth_cut {A B : Finset P} (hC : (A ∩ B).Nonempty)
    (H : ∀ u ∈ A, ∀ v ∈ B, ∃ c ∈ segment ℝ u v, c ∈ convexHull ℝ ((A ∩ B : Finset P) : Set P)) :
    meanWidth A + meanWidth B ≤ meanWidth (A ∪ B) + meanWidth (A ∩ B) := by
  have hi := fun S => (continuous_width S).intervalIntegrable (μ := MeasureTheory.volume)
    0 (2 * Real.pi)
  have := intervalIntegral.integral_mono_on (by positivity)
    ((hi A).add (hi B)) ((hi (A ∪ B)).add (hi (A ∩ B)))
    fun θ _ => width_cut (f := fun x : P => inner ℝ (e θ) x)
      ⟨fun x y => inner_add_right _ _ _, fun c x => by simp [inner_smul_right]⟩ hC H
  rw [intervalIntegral.integral_add (hi _) (hi _),
    intervalIntegral.integral_add (hi _) (hi _)] at this
  unfold meanWidth
  linarith

/-- 超過 `δ - meanWidth` は、仕切りの条件のもとで劣加法的。 -/
theorem excess_cut {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {A B : Finset P} (hC : (A ∩ B).Nonempty)
    (H : ∀ u ∈ A, ∀ v ∈ B, ∃ c ∈ segment ℝ u v, c ∈ convexHull ℝ ((A ∩ B : Finset P) : Set P)) :
    (δ (A ∪ B) - meanWidth (A ∪ B)) + (δ (A ∩ B) - meanWidth (A ∩ B))
      ≤ (δ A - meanWidth A) + (δ B - meanWidth B) := by
  have h1 := h.submod A B hC
  have h2 := meanWidth_cut hC H
  linarith

/-- 一直線上の 2 点以上の有限集合では `δ = meanWidth`。 -/
theorem shared_plane_unique_line {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {S : Finset P} (hS : (S : Set P).Nontrivial) (z d : P) (s : P → ℝ)
    (hs : ∀ t ∈ S, t = z + s t • d) : δ S = meanWidth S := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hS
  rw [Finset.mem_coe] at hp hq
  obtain ⟨a, ha, hamin⟩ := S.exists_min_image s ⟨p, hp⟩
  obtain ⟨b, hb, hbmax⟩ := S.exists_max_image s ⟨p, hp⟩
  have hlt : s a < s b := by
    rcases (hamin b hb).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      apply hpq
      have e1 : s p = s q := by
        linarith [hamin p hp, hamin q hq, hbmax p hp, hbmax q hq]
      rw [hs p hp, hs q hq, e1]
  have hab : a ≠ b := fun e' => by rw [e'] at hlt; exact lt_irrefl _ hlt
  have seg : ∀ x y r : ℝ, x ≤ r → r ≤ y → x < y →
      z + r • d ∈ segment ℝ (z + x • d) (z + y • d) := by
    intro x y r h1 h2 h3
    have h4 : 0 < y - x := sub_pos.mpr h3
    refine ⟨(y - r) / (y - x), (r - x) / (y - x), div_nonneg (by linarith) h4.le,
      div_nonneg (by linarith) h4.le, by field_simp; ring, ?_⟩
    have c1 : (y - r) / (y - x) + (r - x) / (y - x) = 1 := by field_simp; ring
    have c2 : (y - r) / (y - x) * x + (r - x) / (y - x) * y = r := by field_simp; ring
    calc _ = ((y - r) / (y - x) + (r - x) / (y - x)) • z
          + ((y - r) / (y - x) * x + (r - x) / (y - x) * y) • d := by module
      _ = _ := by rw [c1, c2, one_smul]
  refine shared_plane_unique_triangle h (a := a) (b := b) (c := b) (fun e' => hab e'.1) ?_ ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · intro t ht
    rw [Finset.mem_coe] at ht
    have h1 := seg (s a) (s b) (s t) (hamin t ht) (hbmax t ht) hlt
    rw [← hs a ha, ← hs b hb, ← hs t ht] at h1
    exact segment_subset_convexHull (by simp) (by simp) h1

/-- 角を切る一段：`z` から見て `T` が `a, b` の張る角の中にあり、`z' = z + τ(b - z)` と `a` を通る
直線の向こう側に `T` が全部あれば、`z` を `z'` に取り替えても超過は減らない。 -/
theorem excess_step {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {T : Finset P} {z a b : P} {α β : P → ℝ} (ha : a ∈ T) (hb : b ∈ T) (hz : z ∉ T)
    (hind : ∀ x y : ℝ, x • (a - z) + y • (b - z) = 0 → x = 0 ∧ y = 0)
    (hT : ∀ t ∈ T, t = z + α t • (a - z) + β t • (b - z))
    (hα : ∀ t ∈ T, 0 ≤ α t) (hβ : ∀ t ∈ T, 0 ≤ β t)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτ : ∀ t ∈ T, τ * (1 - α t) ≤ β t) :
    δ (insert z T) - meanWidth (insert z T)
      ≤ δ (insert (z + τ • (b - z)) T) - meanWidth (insert (z + τ • (b - z)) T) := by
  set z' := z + τ • (b - z) with hz'
  have hza : a ≠ z := fun e' => hz (e' ▸ ha)
  have hzz' : z ≠ z' := by
    intro e'
    have h1 := hind 0 τ (by
      have : τ • (b - z) = z' - z := by rw [hz']; abel
      rw [this, ← e']; simp)
    exact hτ0.ne' h1.2
  have haz' : a ≠ z' := by
    intro e'
    have h1 := hind 1 (-τ) (by
      have : (1 : ℝ) • (a - z) + (-τ) • (b - z) = a - z' := by rw [hz']; module
      rw [this, ← e', sub_self])
    exact one_ne_zero h1.1
  have hint : insert z' T ∩ {a, z', z} = {a, z'} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2 | h2 | h2⟩
      · exact Or.inl h2
      · exact Or.inr h2
      · subst h2
        rcases h1 with h1 | h1
        · exact Or.inr h1
        · exact absurd h1 hz
    · rintro (rfl | rfl)
      · exact ⟨Or.inr ha, Or.inl rfl⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  have huni : insert z' T ∪ {a, z', z} = insert z' (insert z T) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((h1 | h1) | h1 | h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inr (h1 ▸ ha))
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · tauto
  have hcut := excess_cut h (A := insert z' T) (B := {a, z', z}) ⟨a, by rw [hint]; simp⟩ (by
    rw [hint]
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨v, right_mem_segment ℝ _ _, subset_convexHull ℝ _ (by simp)⟩
    · exact ⟨z', right_mem_segment ℝ _ _, subset_convexHull ℝ _ (by simp)⟩
    · rcases hu with rfl | hu
      · exact ⟨z', left_mem_segment ℝ _ _, subset_convexHull ℝ _ (by simp)⟩
      · have h1 := hα u hu
        have h2 := hβ u hu
        have h3 := hτ u hu
        have h4 := hT u hu
        generalize α u = A at h1 h3 h4
        generalize β u = B at h2 h3 h4
        have hD : 0 < τ * A + B := by nlinarith
        have c1 : τ * A / (τ * A + B) + B / (τ * A + B) = 1 := by field_simp
        refine ⟨(τ * A / (τ * A + B)) • a + (B / (τ * A + B)) • z', ?_, ?_⟩
        · refine ⟨τ / (τ * A + B), 1 - τ / (τ * A + B), by positivity, ?_, by ring, ?_⟩
          · rw [sub_nonneg, div_le_one hD]; nlinarith
          · have c2 : τ / (τ * A + B) * A = τ * A / (τ * A + B) := by ring
            have c3 : τ / (τ * A + B) * B = B / (τ * A + B) * τ := by ring
            have c4 : B / (τ * A + B) = 1 - τ * A / (τ * A + B) := by linarith
            calc _ = v + (τ / (τ * A + B) * A) • (a - v) + (τ / (τ * A + B) * B) • (b - v) := by
                  rw [h4]; module
              _ = _ := by
                  rw [c2, c3, hz']
                  rw [c4]
                  module
        · exact segment_subset_convexHull (by simp) (by simp)
            ⟨_, _, by positivity, by positivity, c1, rfl⟩)
  rw [hint, huni] at hcut
  have hseg : z' ∈ convexHull ℝ (({z, b} : Finset P) : Set P) := by
    refine segment_subset_convexHull (x := z) (y := b) (by simp) (by simp)
      ⟨1 - τ, τ, by linarith, hτ0.le, by ring, ?_⟩
    rw [hz']; module
  have hsub : ({z, b} : Finset P) ⊆ insert z T := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hb
  rw [hull_free h (insert z T) {z, b} ⟨z, by simp⟩ hsub z' hseg,
    hull_free shared_meanWidth (insert z T) {z, b} ⟨z, by simp⟩ hsub z' hseg] at hcut
  have p1 := h.two a z' haz'
  have p2 := meanWidth_pair a z'
  have t1 := triangle_delta_eq h a z' z (fun e' => haz' e'.1)
  have t2 := triangle_delta_eq shared_meanWidth a z' z (fun e' => haz' e'.1)
  try simp only at p1
  linarith

/-- `z` から見て `T` が `a, b` の張る角の中にあれば、`z` を足しても超過は増えない。
線分 `ab` より手前にある点の個数の帰納法。 -/
theorem excess_insert_cone {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    (T : Finset P) : ∀ (n : ℕ) (z a b : P) (α β : P → ℝ), a ∈ T → b ∈ T → z ∉ T →
      α b = 0 → β b = 1 →
      (∀ x y : ℝ, x • (a - z) + y • (b - z) = 0 → x = 0 ∧ y = 0) →
      (∀ t ∈ T, t = z + α t • (a - z) + β t • (b - z)) →
      (∀ t ∈ T, 0 ≤ α t) → (∀ t ∈ T, 0 ≤ β t) →
      (∀ t ∈ T, β t = 0 → 1 ≤ α t) → (∀ t ∈ T, α t = 0 → 1 ≤ β t) →
      (T.filter fun t => α t + β t < 1).card < n →
      δ (insert z T) - meanWidth (insert z T) ≤ δ T - meanWidth T := by
  intro n
  induction n with
  | zero => intro z a b α β _ _ _ _ _ _ _ _ _ _ _ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro z a b α β ha hb hz hαb hβb hind hT hα hβ hβ0 hα0 hn
    obtain ⟨w₀, hw₀, hmin⟩ := (T.filter fun t => α t < 1).exists_min_image
      (fun t => β t / (1 - α t)) ⟨b, by simp [hb, hαb]⟩
    set τ := β w₀ / (1 - α w₀) with hτdef
    obtain ⟨w, hw, hwmin⟩ := (T.filter fun t => α t < 1 ∧ β t / (1 - α t) = τ).exists_min_image α
      ⟨w₀, by rw [Finset.mem_filter] at hw₀ ⊢; exact ⟨hw₀.1, hw₀.2, rfl⟩⟩
    rw [Finset.mem_filter] at hw
    obtain ⟨hwT, hw1, hwτ⟩ := hw
    have hw1' : 0 < 1 - α w := by linarith
    have hβw : β w = τ * (1 - α w) := by rw [← hwτ]; field_simp
    have hτ0 : 0 < τ := by
      rw [← hwτ]
      refine div_pos (lt_of_le_of_ne (hβ w hwT) fun e' => ?_) hw1'
      linarith [hβ0 w hwT e'.symm]
    have hτ1 : τ ≤ 1 := by
      have := hmin b (by simp [hb, hαb])
      simpa [hαb, hβb] using this
    have hτ : ∀ t ∈ T, τ * (1 - α t) ≤ β t := by
      intro t ht
      by_cases h1 : α t < 1
      · have := hmin t (by simp [ht, h1])
        rwa [le_div_iff₀ (by linarith)] at this
      · have := hβ t ht
        nlinarith
    have hstep := excess_step h ha hb hz hind hT hα hβ hτ0 hτ1 hτ
    rcases hτ1.lt_or_eq with hlt | heq
    swap
    · rw [heq, one_smul, add_sub_cancel, Finset.insert_eq_of_mem hb] at hstep
      exact hstep
    refine hstep.trans ?_
    set z' := z + τ • (b - z) with hz'
    have hαw : 0 < α w := by
      refine lt_of_le_of_ne (hα w hwT) fun e' => ?_
      have h1 := hα0 w hwT e'.symm
      rw [hβw, ← e'] at h1
      linarith
    have h1τ : 0 < 1 - τ := by linarith
    have e1 : w - z' = α w • (a - z) + (β w - τ) • (b - z) := by
      calc w - z' = (z + α w • (a - z) + β w • (b - z)) - z' := by rw [← hT w hwT]
        _ = _ := by rw [hz']; module
    have e2 : b - z' = (1 - τ) • (b - z) := by rw [hz']; module
    have hz'T : z' ∉ T := by
      intro hmem
      have h1 := hind (α z') (β z' - τ) (by
        calc _ = (z + α z' • (a - z) + β z' • (b - z)) - (z + τ • (b - z)) := by module
          _ = 0 := by rw [← hT z' hmem, ← hz', sub_self])
      linarith [hα0 z' hmem h1.1, h1.2]
    refine ih z' w b (fun t => α t / α w) (fun t => (β t - τ + τ * α t) / (1 - τ)) hwT hb hz'T
      (by simp [hαb]) (by simp only [hαb, hβb]; field_simp; ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y hxy
      rw [e1, e2] at hxy
      have h1 := hind (x * α w) (x * (β w - τ) + y * (1 - τ)) (by rw [← hxy]; module)
      have hx : x = 0 := (mul_eq_zero.mp h1.1).resolve_right hαw.ne'
      have h2 := h1.2
      rw [hx, zero_mul, zero_add] at h2
      exact ⟨hx, (mul_eq_zero.mp h2).resolve_right h1τ.ne'⟩
    · intro t ht
      have c1 : α t / α w * α w = α t := by field_simp
      have c2 : τ + α t / α w * (β w - τ) + (β t - τ + τ * α t) / (1 - τ) * (1 - τ) = β t := by
        rw [hβw]; field_simp; ring
      have key : z' + (α t / α w) • (w - z') + ((β t - τ + τ * α t) / (1 - τ)) • (b - z')
          = z + (α t / α w * α w) • (a - z)
            + (τ + α t / α w * (β w - τ) + (β t - τ + τ * α t) / (1 - τ) * (1 - τ)) • (b - z) := by
        rw [e1, e2, hz']; module
      rw [key, c1, c2]
      exact hT t ht
    · intro t ht
      exact div_nonneg (hα t ht) hαw.le
    · intro t ht
      exact div_nonneg (by linarith [hτ t ht]) h1τ.le
    · intro t ht h0
      have h1 : β t - τ + τ * α t = 0 := (div_eq_zero_iff.mp h0).resolve_right h1τ.ne'
      rw [le_div_iff₀ hαw, one_mul]
      by_cases h2 : α t < 1
      · refine hwmin t (Finset.mem_filter.mpr ⟨ht, h2, ?_⟩)
        rw [div_eq_iff (by linarith)]
        linarith
      · linarith
    · intro t ht h0
      have h1 : α t = 0 := (div_eq_zero_iff.mp h0).resolve_right hαw.ne'
      have h2 := hα0 t ht h1
      rw [le_div_iff₀ h1τ, h1]
      linarith
    · refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.mp hn)
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨w, Finset.mem_filter.mpr ⟨hwT, ?_⟩, ?_⟩
        · rw [hβw]; nlinarith
        · rw [Finset.mem_filter, not_and, not_lt]
          intro _
          have h1 : β w - τ + τ * α w = 0 := by rw [hβw]; ring
          rw [h1, zero_div, div_self hαw.ne', add_zero]
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨ht.1, ?_⟩
        have h1 := ht.2
        have h2 : α t ≤ α t / α w := by
          rw [le_div_iff₀ hαw]; nlinarith [hα t ht.1]
        have h3 : (β t - τ + τ * α t) / (1 - τ) < 1 - α t := by linarith
        rw [div_lt_iff₀ h1τ] at h3
        nlinarith

omit [DecidableEq P] in
/-- 凸包の外の点は一次関数で分けられる（座標の形）。 -/
theorem exists_separating {T : Finset P} {z : P} (hz : z ∉ convexHull ℝ (T : Set P)) :
    ∃ m n : ℝ, ∀ t ∈ T, 0 < m * (t 0 - z 0) + n * (t 1 - z 1) := by
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (T : Set P))
    (T.finite_toSet.isClosed_convexHull ℝ) hz
  refine ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1), fun t ht => ?_⟩
  have h1 := hf t (subset_convexHull ℝ _ ht)
  have h2 : t - z = (t 0 - z 0) • (EuclideanSpace.single 0 1 : P)
      + (t 1 - z 1) • (EuclideanSpace.single 1 1 : P) := by
    ext i; fin_cases i <;> simp
  have h3 : f t - f z = (t 0 - z 0) * f (EuclideanSpace.single 0 1)
      + (t 1 - z 1) * f (EuclideanSpace.single 1 1) := by
    rw [← map_sub, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

/-- 2 点以上の有限集合にどんな点を足しても、超過 `δ - meanWidth` は増えない。 -/
theorem excess_insert {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {T : Finset P} (hT2 : (T : Set P).Nontrivial) (z : P) :
    δ (insert z T) - meanWidth (insert z T) ≤ δ T - meanWidth T := by
  have hTne : T.Nonempty := Finset.coe_nonempty.mp hT2.nonempty
  by_cases hz : z ∈ convexHull ℝ (T : Set P)
  · rw [hull_free h T T hTne (Finset.Subset.refl T) z hz,
      hull_free shared_meanWidth T T hTne (Finset.Subset.refl T) z hz]
  have hzT : z ∉ T := fun h1 => hz (subset_convexHull ℝ _ h1)
  obtain ⟨m, n, hX⟩ := exists_separating hz
  set X : P → ℝ := fun t => m * (t 0 - z 0) + n * (t 1 - z 1) with hXdef
  set Y : P → ℝ := fun t => -n * (t 0 - z 0) + m * (t 1 - z 1) with hYdef
  set s : P → ℝ := fun t => Y t / X t with hs
  have hYs : ∀ t ∈ T, Y t = s t * X t := by
    intro t ht
    have := (hX t ht).ne'
    simp only [hs]
    rw [div_mul_cancel₀ _ this]
  have hN : 0 < m ^ 2 + n ^ 2 := by
    obtain ⟨t, ht⟩ := hTne
    have h1 := hX t ht
    by_contra hc
    have h2 : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    have h3 : n = 0 := by nlinarith [sq_nonneg m, sq_nonneg n]
    simp [h2, h3] at h1
  -- `(X, Y)` の座標で等式を確かめればよい
  have coord : ∀ (t a b : P) (x y : ℝ), X t = x * X a + y * X b → Y t = x * Y a + y * Y b →
      t = z + x • (a - z) + y • (b - z) := by
    intro t a b x y h1 h2
    simp only [hXdef, hYdef] at h1 h2
    ext i
    fin_cases i
    · simp
      apply mul_left_cancel₀ hN.ne'
      linear_combination m * h1 - n * h2
    · simp
      apply mul_left_cancel₀ hN.ne'
      linear_combination n * h1 + m * h2
  -- 傾きの最小・最大（同点なら近い方）
  obtain ⟨a₀, ha₀, ha₀m⟩ := T.exists_min_image s hTne
  obtain ⟨b₀, hb₀, hb₀m⟩ := T.exists_max_image s hTne
  obtain ⟨a, ha, ham⟩ := (T.filter fun t => s t = s a₀).exists_min_image X
    ⟨a₀, by simp [ha₀]⟩
  obtain ⟨b, hb, hbm⟩ := (T.filter fun t => s t = s b₀).exists_min_image X
    ⟨b₀, by simp [hb₀]⟩
  rw [Finset.mem_filter] at ha hb
  obtain ⟨haT, has⟩ := ha
  obtain ⟨hbT, hbs⟩ := hb
  rw [← has] at ha₀m ham
  rw [← hbs] at hb₀m hbm
  have hXa := hX a haT
  have hXb := hX b hbT
  change 0 < X a at hXa
  change 0 < X b at hXb
  rcases (ha₀m b hbT).lt_or_eq with hlt | heq
  · have hd : 0 < s b - s a := sub_pos.mpr hlt
    refine excess_insert_cone h T _ z a b
      (fun t => X t * (s b - s t) / (X a * (s b - s a)))
      (fun t => X t * (s t - s a) / (X b * (s b - s a)))
      haT hbT hzT (by simp) (by field_simp) ?_ ?_ ?_ ?_ ?_ ?_ (Nat.lt_succ_self _)
    · intro x y hxy
      have h0 := congrArg (fun v : P => v 0) hxy
      have h1 := congrArg (fun v : P => v 1) hxy
      simp at h0 h1
      have g1 : x * X a + y * X b = 0 := by
        simp only [hXdef]; linear_combination m * h0 + n * h1
      have g2 : x * Y a + y * Y b = 0 := by
        simp only [hYdef]; linear_combination -n * h0 + m * h1
      rw [hYs a haT, hYs b hbT] at g2
      have g3 : y * (X b * (s b - s a)) = 0 := by linear_combination g2 - s a * g1
      have hy := (mul_eq_zero.mp g3).resolve_right (mul_pos hXb hd).ne'
      rw [hy, zero_mul, add_zero] at g1
      exact ⟨(mul_eq_zero.mp g1).resolve_right hXa.ne', hy⟩
    · intro t ht
      apply coord
      · field_simp; ring
      · rw [hYs t ht, hYs a haT, hYs b hbT]
        field_simp; ring
    · intro t ht
      exact div_nonneg (mul_nonneg (hX t ht).le (by linarith [hb₀m t ht])) (mul_pos hXa hd).le
    · intro t ht
      exact div_nonneg (mul_nonneg (hX t ht).le (by linarith [ha₀m t ht])) (mul_pos hXb hd).le
    · intro t ht h0
      have h1 := (div_eq_zero_iff.mp h0).resolve_right (mul_pos hXb hd).ne'
      have h2 : s t = s a := by
        linarith [(mul_eq_zero.mp h1).resolve_left (hX t ht).ne']
      rw [h2, le_div_iff₀ (mul_pos hXa hd), one_mul]
      exact mul_le_mul_of_nonneg_right (ham t (Finset.mem_filter.mpr ⟨ht, h2⟩)) hd.le
    · intro t ht h0
      have h1 := (div_eq_zero_iff.mp h0).resolve_right (mul_pos hXa hd).ne'
      have h2 : s t = s b := by
        linarith [(mul_eq_zero.mp h1).resolve_left (hX t ht).ne']
      rw [h2, le_div_iff₀ (mul_pos hXb hd), one_mul]
      exact mul_le_mul_of_nonneg_right (hbm t (Finset.mem_filter.mpr ⟨ht, h2⟩)) hd.le
  · -- 全部が `z` から出る一本の半直線の上
    have hline : ∀ t ∈ insert z T, t = z + (X t / X a) • (a - z) := by
      intro t ht
      have h1 : Y t = X t / X a * Y a := by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp [hXdef, hYdef]
        · have h2 : s t = s a := le_antisymm (heq ▸ hb₀m t ht) (ha₀m t ht)
          rw [hYs t ht, hYs a haT, h2]; field_simp
      have h2 := coord t a a (X t / X a) 0 (by field_simp; ring) (by rw [h1]; ring)
      rwa [zero_smul, add_zero] at h2
    have h1 := shared_plane_unique_line h hT2 z (a - z) (fun t => X t / X a)
      fun t ht => hline t (Finset.mem_insert_of_mem ht)
    have h2 := shared_plane_unique_line h
      (hT2.mono (by simp : (T : Set P) ⊆ (insert z T : Finset P))) z (a - z)
      (fun t => X t / X a) hline
    rw [h1, h2]; simp

/-- `excess_insert` の繰り返し。 -/
theorem excess_union {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {T : Finset P} (hT2 : (T : Set P).Nontrivial) (U : Finset P) :
    δ (U ∪ T) - meanWidth (U ∪ T) ≤ δ T - meanWidth T := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert z U _ ih =>
    rw [Finset.insert_union]
    refine (excess_insert h (hT2.mono ?_) z).trans ih
    exact_mod_cast Finset.subset_union_right

omit [DecidableEq P] in
/-- どの有限集合も大きな三角形に入る。 -/
theorem exists_big_triangle (S : Finset P) : ∃ a b c : P, a ≠ b ∧
    (S : Set P) ⊆ convexHull ℝ ({a, b, c} : Set P) := by
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ t ∈ S, ‖t‖ ≤ R := by
    obtain ⟨R, hR⟩ := S.finite_toSet.isBounded.exists_norm_le
    exact ⟨max 1 R, le_max_left _ _, fun t ht => (hR t ht).trans (le_max_right _ _)⟩
  have hR0 : (0 : ℝ) < 4 * R := by linarith
  refine ⟨!₂[-R, -R], !₂[3 * R, -R], !₂[-R, 3 * R], ?_, ?_⟩
  · intro e'
    have := congrArg (fun v : P => v 0) e'
    simp at this
    linarith
  · intro t ht
    have h0 := abs_le.mp ((PiLp.norm_apply_le t 0).trans (hR t ht))
    have h1 := abs_le.mp ((PiLp.norm_apply_le t 1).trans (hR t ht))
    rw [convexHull_insert (by simp), mem_convexJoin]
    simp only [Set.mem_singleton_iff, exists_eq_left, convexHull_pair]
    by_cases hc : t 0 + R + (t 1 + R) = 0
    · refine ⟨_, left_mem_segment ℝ _ _, ?_⟩
      have e0 : t 0 = -R := by linarith [h0.1, h1.1]
      have e1 : t 1 = -R := by linarith [h0.1, h1.1]
      have : t = !₂[-R, -R] := by ext i; fin_cases i <;> simp [e0, e1]
      rw [this]
      exact left_mem_segment ℝ _ _
    · have hD : 0 < t 0 + R + (t 1 + R) :=
        lt_of_le_of_ne (by linarith [h0.1, h1.1]) (Ne.symm hc)
      refine ⟨((t 0 + R) / (t 0 + R + (t 1 + R))) • !₂[3 * R, -R]
        + ((t 1 + R) / (t 0 + R + (t 1 + R))) • !₂[-R, 3 * R],
        ⟨_, _, div_nonneg (by linarith [h0.1]) hD.le, div_nonneg (by linarith [h1.1]) hD.le,
          by field_simp, rfl⟩, ?_⟩
      refine ⟨1 - (t 0 + R + (t 1 + R)) / (4 * R), (t 0 + R + (t 1 + R)) / (4 * R), ?_,
        by positivity, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one hR0]; linarith [h0.2, h1.2]
      · ext i
        fin_cases i
        · simp; field_simp; ring
        · simp; field_simp; ring

/-- **定理 C**（記録 §4.2）：平面の上の `Shared` は平均の幅ただ一つ。2 点以上を含むどの有限集合でも
`δ S = meanWidth S`。1 点の値は `Shared` から決まらないので除く。 -/
theorem shared_plane_unique {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {S : Finset P} (hS : (S : Set P).Nontrivial) : δ S = meanWidth S := by
  apply le_antisymm
  · obtain ⟨a, ha, b, hb, hab⟩ := hS
    have h1 := excess_union h (T := {a, b}) ⟨a, by simp, b, by simp, hab⟩ S
    have h2 := h.two a b hab
    have h3 := meanWidth_pair a b
    have h4 : S ∪ {a, b} = S := Finset.union_eq_left.mpr (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    rw [h4] at h1
    try simp only at h2
    linarith
  · obtain ⟨a, b, c, hab, hsub⟩ := exists_big_triangle S
    have h1 := excess_union h hS {a, b, c}
    have h2 := shared_plane_unique_triangle h (S := {a, b, c} ∪ S) (a := a) (b := b) (c := c)
      (fun e' => hab e'.1) Finset.subset_union_left (by
        rw [Finset.coe_union]
        refine Set.union_subset (subset_convexHull ℝ _) ?_
        simpa using hsub)
    linarith

/-- `shared_plane_unique` の、点の個数で書いた形。 -/
theorem shared_plane_unique_card {δ : Finset P → ℝ} (h : Shared (fun a b : P => dist a b) δ)
    {S : Finset P} (hS : 2 ≤ S.card) : δ S = meanWidth S :=
  shared_plane_unique h (Finset.one_lt_card_iff_nontrivial.mp hS)

end PlaneUnique

end DIMENTION.SharedUnique
