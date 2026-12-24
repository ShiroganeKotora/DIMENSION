import Mathlib

/-!
# CrossingTree — 木の距離と、その ℓ2 積での交差の 8 点不等式

`CurvatureMetric.lean` の距離の述語 `Crossing`（交差の 8 点不等式）・`Busemann`・`UniformBetween` を、
内積空間でない具体的な距離空間（星型の木、星 × ℝ、星 × 星）で証明する。

証明の筋：
1. 内積空間は `Crossing`（`crossing_of_inner`、元：CurvatureMetric.lean）。直線はその特別な場合。
2. 4 点 `X±, Y±` ごとに、内積空間への 1-Lipschitz な写像で 2 つの距離 `d(X₊,X₋)`, `d(Y₊,Y₋)` を
   同時に保つもの（折り畳み）が在れば `Crossing`（`crossing_of_lipschitz_pair`）。
3. 星型の木では、足ごとに符号 `±1` を割り当てて直線 `ℝ` に折り畳めば足りる（`star_foldLine`）。
   2 本の測地線は「違う符号にしたい足の組」を高々 2 つしか与えないので、矛盾なく塗り分けられる。
   一般に、直線への折り畳みが在ることは四点条件（0-双曲性）と同値（`foldLine_iff_fourPoint`）。
4. 折り畳みは ℓ2 積で成分ごとに作れる（`FoldPair.prod`）。
5. 四点条件から (B) と、区間点の余弦型の不等式 `CN`、`UniformBetween` が出る。(B)・`CN`・
   区間点の存在も ℓ2 積で保たれる。

原典に無い限定：`FoldPair` の行き先の内積空間は宇宙 `Type` のものに限って定義した
（`crossing_of_lipschitz_pair` 自体は任意の宇宙で述べてある）。
-/

namespace DIMENTION.CrossingTree

open scoped RealInnerProductSpace

/-! ## 0. 述語の写し（元：CurvatureMetric.lean） -/

section Defs

variable {X : Type*}

/-- 写し（元：CurvatureMetric.lean）。
区間点：`p` は `a` から `b` への比 `t` の点（距離の条件だけで定める）。 -/
def IsBetween (d : X → X → ℝ) (t : ℝ) (p a b : X) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ d a p = t * d a b ∧ d p b = (1 - t) * d a b

/-- 写し（元：CurvatureMetric.lean）。
(B) 式 (wire-busemann)：同じ比の区間点どうしの距離は端点の距離の凸結合以下。 -/
def Busemann (d : X → X → ℝ) : Prop :=
  ∀ (a b c e p q : X) (t : ℝ), IsBetween d t p a b → IsBetween d t q c e →
    d p q ≤ (1 - t) * d a c + t * d b e

/-- 写し（元：CurvatureMetric.lean）。
(C) 交差の 8 点不等式（計画書 §2.4）。端子 `X±, Y±`、1 つ目の切断 `X+Y+ | X-Y-` の中心 `p, q`、
2 つ目の切断 `X+Y- | X-Y+` の中心 `p', q'`。 -/
def Crossing (d : X → X → ℝ) : Prop :=
  ∀ (Xp Xm Yp Ym p q p' q' : X) (t u δ : ℝ), 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    t * d Xp Xm + u * d Yp Ym ≤
      max (t * (d Xp p + d Xm q) + u * (d Yp p + d Ym q) + √(t ^ 2 + u ^ 2 + δ) * d p q)
          (t * (d Xp p' + d Xm q') + u * (d Ym p' + d Yp q') + √(t ^ 2 + u ^ 2 - δ) * d p' q')

end Defs

/-- 写し（元：CurvatureMetric.lean）。
区間点のほぼ一意性（一様版）：長さ `R` 以下の線分で、比 `t` の区間点の条件を誤差 `ηR` で満たす点は、
区間点から `εR` 以内。原典に無い条件。 -/
def UniformBetween {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (R t : ℝ) (a b p q : X), d a b ≤ R → IsBetween d t p a b →
    d a q ≤ t * d a b + η * R → d q b ≤ (1 - t) * d a b + η * R → d p q ≤ ε * R

/-! ## 1. 内積空間（証明の写し、元：CurvatureMetric.lean）と実数直線 -/

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma dir_exists (v : F) : ∃ a : F, ‖a‖ ≤ 1 ∧ ⟪a, v⟫ = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp, by simp [hv]⟩
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hn, one_mul]

private lemma cut_bound {a b : F} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (Xp Xm Yp Ym p q : F)
    {t u r : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hr : ‖t • a + u • b‖ ≤ r) :
    t * ⟪a, Xp - Xm⟫ + u * ⟪b, Yp - Ym⟫ ≤
      t * (dist Xp p + dist Xm q) + u * (dist Yp p + dist Ym q) + r * dist p q := by
  have key : ∀ (c : F), ‖c‖ ≤ 1 → ∀ v : F, ⟪c, v⟫ ≤ ‖v‖ := fun c hc v =>
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  have h1 : ⟪a, Xp - p⟫ ≤ dist Xp p := by rw [dist_eq_norm]; exact key a ha _
  have h2 : ⟪a, q - Xm⟫ ≤ dist Xm q := by rw [dist_comm, dist_eq_norm]; exact key a ha _
  have h3 : ⟪b, Yp - p⟫ ≤ dist Yp p := by rw [dist_eq_norm]; exact key b hb _
  have h4 : ⟪b, q - Ym⟫ ≤ dist Ym q := by rw [dist_comm, dist_eq_norm]; exact key b hb _
  have h5 : ⟪t • a + u • b, p - q⟫ ≤ r * dist p q := by
    rw [dist_eq_norm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have hid : t * ⟪a, Xp - Xm⟫ + u * ⟪b, Yp - Ym⟫ =
      t * (⟪a, Xp - p⟫ + ⟪a, q - Xm⟫) + u * (⟪b, Yp - p⟫ + ⟪b, q - Ym⟫) +
        ⟪t • a + u • b, p - q⟫ := by
    simp only [inner_sub_right, inner_add_left, real_inner_smul_left]
    ring
  rw [hid]
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) ht
  have := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hu
  linarith

/-- 写し（元：CurvatureMetric.lean）。実内積空間の距離は `Crossing`。 -/
theorem crossing_of_inner : Crossing (dist : F → F → ℝ) := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu _ _
  obtain ⟨a, ha, ha'⟩ := dir_exists (Xp - Xm)
  obtain ⟨b, hb, hb'⟩ := dir_exists (Yp - Ym)
  have hL : t * dist Xp Xm + u * dist Yp Ym = t * ⟪a, Xp - Xm⟫ + u * ⟪b, Yp - Ym⟫ := by
    rw [ha', hb', dist_eq_norm, dist_eq_norm]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have hta := mul_le_mul_of_nonneg_left ha2 (sq_nonneg t)
  have hub := mul_le_mul_of_nonneg_left hb2 (sq_nonneg u)
  have hplus : ‖t • a + u • b‖ ^ 2 ≤ t ^ 2 + u ^ 2 + 2 * t * u * ⟪a, b⟫ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hu.le]
    nlinarith
  have hminus : ‖t • a + u • (-b)‖ ^ 2 ≤ t ^ 2 + u ^ 2 - 2 * t * u * ⟪a, b⟫ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hu.le, norm_neg, inner_neg_right]
    nlinarith
  rw [hL]
  rcases le_total (2 * t * u * ⟪a, b⟫) δ with hδ | hδ
  · apply le_max_of_le_left
    refine cut_bound ha hb Xp Xm Yp Ym p q ht.le hu.le ?_
    rw [← Real.sqrt_sq (norm_nonneg (t • a + u • b))]
    exact Real.sqrt_le_sqrt (by linarith)
  · apply le_max_of_le_right
    have hnb : ‖-b‖ ≤ 1 := by rwa [norm_neg]
    have := cut_bound ha hnb Xp Xm Ym Yp p' q' ht.le hu.le (r := √(t ^ 2 + u ^ 2 - δ)) (by
      rw [← Real.sqrt_sq (norm_nonneg (t • a + u • (-b)))]
      exact Real.sqrt_le_sqrt (by linarith))
    have e : ⟪-b, Ym - Yp⟫ = ⟪b, Yp - Ym⟫ := by
      rw [inner_neg_left, show Ym - Yp = -(Yp - Ym) by abel, inner_neg_right, neg_neg]
    rw [e] at this
    exact this

end Inner

/-- 実数直線は `Crossing`。 -/
theorem crossing_line : Crossing (fun a b : ℝ => |a - b|) :=
  crossing_of_inner (F := ℝ)

/-! ## 2. 折り畳みの補題 -/

/-- どの 4 点にも、内積空間への 1-Lipschitz な写像で `d(X₊,X₋)` と `d(Y₊,Y₋)` を同時に保つものが
在れば `Crossing`。左辺は保たれ、右辺は写すと小さくなるので、行き先の `Crossing` から出る。 -/
theorem crossing_of_lipschitz_pair {X : Type*} {d : X → X → ℝ}
    (h : ∀ Xp Xm Yp Ym : X, ∃ (E : Type*) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (φ : X → E), (∀ a b, ‖φ a - φ b‖ ≤ d a b) ∧
        ‖φ Xp - φ Xm‖ = d Xp Xm ∧ ‖φ Yp - φ Ym‖ = d Yp Ym) :
    Crossing d := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨E, _, _, φ, hL, hX, hY⟩ := h Xp Xm Yp Ym
  have hC := crossing_of_inner (φ Xp) (φ Xm) (φ Yp) (φ Ym) (φ p) (φ q) (φ p') (φ q')
    t u δ ht hu h1 h2
  simp only [dist_eq_norm] at hC
  rw [hX, hY] at hC
  refine hC.trans (max_le_max ?_ ?_) <;> gcongr <;> exact hL _ _

section Fold

/-- 折り畳み（行き先は内積空間）：どの 4 点にも、1-Lipschitz で 2 つの距離を保つ写像が在る。 -/
def FoldPair (X : Type*) [MetricSpace X] : Prop :=
  ∀ Xp Xm Yp Ym : X, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (φ : X → E), (∀ a b, dist (φ a) (φ b) ≤ dist a b) ∧
      dist (φ Xp) (φ Xm) = dist Xp Xm ∧ dist (φ Yp) (φ Ym) = dist Yp Ym

/-- 直線への折り畳み。 -/
def FoldLine (X : Type*) [MetricSpace X] : Prop :=
  ∀ Xp Xm Yp Ym : X, ∃ f : X → ℝ, (∀ a b, |f a - f b| ≤ dist a b) ∧
    |f Xp - f Xm| = dist Xp Xm ∧ |f Yp - f Ym| = dist Yp Ym

/-- 四点条件（0-双曲性）。星型の木（`star_fourPoint`）と直線（`real_fourPoint`）が満たす。 -/
def FourPoint (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b c e : X, dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c)

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem FoldPair.crossing (h : FoldPair X) : Crossing (dist : X → X → ℝ) := by
  refine crossing_of_lipschitz_pair fun Xp Xm Yp Ym => ?_
  obtain ⟨E, i1, i2, φ, h1, h2, h3⟩ := h Xp Xm Yp Ym
  simp only [dist_eq_norm (E := E)] at h1 h2 h3
  exact ⟨E, i1, i2, φ, h1, h2, h3⟩

theorem FoldLine.foldPair (h : FoldLine X) : FoldPair X := by
  intro Xp Xm Yp Ym
  obtain ⟨f, h1, h2, h3⟩ := h Xp Xm Yp Ym
  exact ⟨ℝ, inferInstance, inferInstance, f, h1, h2, h3⟩

/-- 内積空間は恒等写像で折り畳める。 -/
theorem foldPair_of_inner (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    FoldPair E := fun _ _ _ _ =>
  ⟨E, inferInstance, inferInstance, id, fun _ _ => le_rfl, rfl, rfl⟩

/-- 4 点の上の 1-Lipschitz な値は、全体の 1-Lipschitz な関数 `min (cᵢ + d(·,xᵢ))` に延びる。 -/
private lemma extend_four (x : Fin 4 → X) (c : Fin 4 → ℝ)
    (h : ∀ i j, c i ≤ c j + dist (x i) (x j)) :
    ∃ f : X → ℝ, (∀ a b, |f a - f b| ≤ dist a b) ∧ ∀ i, f (x i) = c i := by
  have hne : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
  let f : X → ℝ := fun z => Finset.univ.inf' hne fun i => c i + dist z (x i)
  have hf : ∀ a b, f a ≤ f b + dist a b := by
    intro a b
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne fun i => c i + dist b (x i)
    have h1 : f a ≤ c i + dist a (x i) :=
      Finset.inf'_le (fun i => c i + dist a (x i)) (Finset.mem_univ i)
    have h2 : f b = c i + dist b (x i) := hi
    linarith [dist_triangle a b (x i)]
  refine ⟨f, fun a b => abs_le.2 ⟨?_, ?_⟩, fun i => le_antisymm ?_ ?_⟩
  · linarith [hf b a, dist_comm a b]
  · linarith [hf a b]
  · have : f (x i) ≤ c i + dist (x i) (x i) :=
      Finset.inf'_le (fun j => c j + dist (x i) (x j)) (Finset.mem_univ i)
    simpa using this
  · exact Finset.le_inf' hne _ fun j _ => h i j

/-- 四点条件の片側から、2 つの距離を同じ向きに保つ直線への折り畳みを作る。 -/
private lemma fold_of_le {a b c e : X}
    (h : dist a b + dist c e ≤ dist a e + dist b c) :
    ∃ f : X → ℝ, (∀ x y, |f x - f y| ≤ dist x y) ∧
      |f a - f b| = dist a b ∧ |f c - f e| = dist c e := by
  have t1 := dist_triangle a c b
  have t2 := dist_triangle a e b
  have t3 := dist_triangle c a e
  have t4 := dist_triangle c b e
  have t5 := dist_triangle4 a c e b
  have t6 := dist_triangle4 c a b e
  have c1 := dist_comm c a
  have c2 := dist_comm c b
  have c3 := dist_comm e a
  have c4 := dist_comm e b
  have c5 := dist_comm b a
  have c6 := dist_comm e c
  have p1 : 0 ≤ dist a b := dist_nonneg
  have p2 : 0 ≤ dist c e := dist_nonneg
  have p3 : 0 ≤ dist a c := dist_nonneg
  have p4 : 0 ≤ dist a e := dist_nonneg
  have p5 : 0 ≤ dist b c := dist_nonneg
  have p6 : 0 ≤ dist b e := dist_nonneg
  -- `f a = 0, f b = d a b, f c = s, f e = s + d c e`
  obtain ⟨s, l1, l2, l3, l4, u1, u2, u3, u4⟩ : ∃ s : ℝ,
      -dist a c ≤ s ∧ -dist a e - dist c e ≤ s ∧ dist a b - dist b c ≤ s ∧
      dist a b - dist b e - dist c e ≤ s ∧
      s ≤ dist a c ∧ s ≤ dist a e - dist c e ∧ s ≤ dist a b + dist b c ∧
      s ≤ dist a b + dist b e - dist c e := by
    refine ⟨max (max (-dist a c) (-dist a e - dist c e))
      (max (dist a b - dist b c) (dist a b - dist b e - dist c e)),
      le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _),
      ?_, ?_, ?_, ?_⟩ <;>
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
  obtain ⟨f, hf, hv⟩ := extend_four ![a, b, c, e] ![0, dist a b, s, s + dist c e] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith)
  have va : f a = 0 := hv 0
  have vb : f b = dist a b := hv 1
  have vc : f c = s := hv 2
  have ve : f e = s + dist c e := hv 3
  refine ⟨f, hf, ?_, ?_⟩
  · rw [va, vb, zero_sub, abs_neg, abs_of_nonneg p1]
  · rw [vc, ve, sub_add_cancel_left, abs_neg, abs_of_nonneg p2]

/-- 直線への折り畳みが在ることは四点条件と同値。 -/
theorem foldLine_iff_fourPoint : FoldLine X ↔ FourPoint X := by
  constructor
  · intro h a b c e
    obtain ⟨f, hf, h1, h2⟩ := h a b c e
    have k1 := abs_le.1 (hf a c)
    have k2 := abs_le.1 (hf a e)
    have k3 := abs_le.1 (hf b c)
    have k4 := abs_le.1 (hf b e)
    rw [← h1, ← h2, le_max_iff]
    rcases abs_cases (f a - f b) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (f c - f e) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2]
    · right; linarith
    · left; linarith
    · left; linarith
    · right; linarith
  · intro h a b c e
    rcases le_max_iff.1 (h a b c e) with h1 | h1
    · obtain ⟨f, hf, e1, e2⟩ := fold_of_le (a := a) (b := b) (c := e) (e := c)
        (by rwa [dist_comm e c])
      exact ⟨f, hf, e1, by rw [abs_sub_comm, e2, dist_comm]⟩
    · exact fold_of_le h1

/-- 四点条件を満たす距離空間は `Crossing`。 -/
theorem FourPoint.crossing (h : FourPoint X) : Crossing (dist : X → X → ℝ) :=
  (foldLine_iff_fourPoint.2 h).foldPair.crossing

theorem prod_dist_eq (x y : WithLp 2 (X × Y)) :
    dist x y = √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
  simp

theorem prod_dist_sq (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [prod_dist_eq, Real.sq_sqrt (by positivity)]

/-- 折り畳みは ℓ2 積で成分ごとに作れる。 -/
theorem FoldPair.prod (hX : FoldPair X) (hY : FoldPair Y) : FoldPair (WithLp 2 (X × Y)) := by
  intro A B C D
  obtain ⟨E, _, _, φ, h1, h2, h3⟩ := hX A.fst B.fst C.fst D.fst
  obtain ⟨E', _, _, ψ, k1, k2, k3⟩ := hY A.snd B.snd C.snd D.snd
  refine ⟨WithLp 2 (E × E'), inferInstance, inferInstance,
    fun x => WithLp.toLp 2 (φ x.fst, ψ x.snd), fun a b => ?_, ?_, ?_⟩
  · rw [prod_dist_eq, prod_dist_eq]
    exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ dist_nonneg (h1 _ _) 2)
      (pow_le_pow_left₀ dist_nonneg (k1 _ _) 2))
  · rw [prod_dist_eq, prod_dist_eq]
    change √(dist (φ A.fst) (φ B.fst) ^ 2 + dist (ψ A.snd) (ψ B.snd) ^ 2) = _
    rw [h2, k2]
  · rw [prod_dist_eq, prod_dist_eq]
    change √(dist (φ C.fst) (φ D.fst) ^ 2 + dist (ψ C.snd) (ψ D.snd) ^ 2) = _
    rw [h3, k3]

end Fold

/-! ## 3. 足 `n` 本の星型の木 -/

section StarSec

/-- 写し（元：FoldedCells.lean）。足が `n` 本の星型の木。ℓ1 距離の `ℝⁿ` の中の、非負の座標軸
`n` 本の和集合。`n = 0` では空集合になる。 -/
abbrev Star (n : ℕ) : Type :=
  {v : PiLp 1 (fun _ : Fin n => ℝ) // ∃ i, 0 ≤ v i ∧ ∀ j, j ≠ i → v j = 0}

variable {n : ℕ}

/-- 写し（元：FoldedCells.lean）。足 `i` の半径 `a` の点。 -/
def pt (i : Fin n) (a : ℝ) (ha : 0 ≤ a) : Star n :=
  ⟨WithLp.toLp 1 (fun k => if k = i then a else 0), i, by simpa using ha, by
    intro j hj; simp [hj]⟩

/-- 写し（元：FoldedCells.lean）。どの点も、ある足のある半径の点。 -/
theorem exists_pt (x : Star n) : ∃ i a, ∃ ha : 0 ≤ a, x = pt i a ha := by
  obtain ⟨v, i, hi, h⟩ := x
  refine ⟨i, v i, hi, Subtype.ext ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp [pt]
  · simp [pt, hk, h k hk]

/-- 写し（元：FoldedCells.lean）。同じ足なら半径の差、違う足なら半径の和。 -/
theorem dist_pt (i j : Fin n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (pt i a ha) (pt j b hb) = if i = j then |a - b| else a + b := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  have key : ∀ k : Fin n, dist ((pt i a ha).1 k) ((pt j b hb).1 k) =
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

/-- 足ごとの符号 `ε` による、星から直線への折り畳み：足 `i` の半径 `a` の点を `ε i * a` に写す。 -/
def signFold (ε : Fin n → ℝ) (x : Star n) : ℝ := ∑ k, ε k * x.1 k

theorem signFold_pt (ε : Fin n → ℝ) (i : Fin n) (a : ℝ) (ha : 0 ≤ a) :
    signFold ε (pt i a ha) = ε i * a := by
  simp [signFold, pt]

/-- 符号による折り畳みは 1-Lipschitz。 -/
theorem signFold_lipschitz {ε : Fin n → ℝ} (hε : ∀ k, |ε k| = 1) (x y : Star n) :
    |signFold ε x - signFold ε y| ≤ dist x y := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1, signFold, signFold, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, abs_mul, hε, one_mul, Real.dist_eq]

/-- 端点が違う足にあるとき符号が逆なら、その 2 点の距離は折り畳みで保たれる。 -/
theorem signFold_dist {ε : Fin n → ℝ} (hε : ∀ k, |ε k| = 1) {i j : Fin n} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : i ≠ j → ε i = -ε j) :
    |signFold ε (pt i a ha) - signFold ε (pt j b hb)| = dist (pt i a ha) (pt j b hb) := by
  rw [signFold_pt, signFold_pt, dist_pt]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, ← mul_sub, abs_mul, hε, one_mul]
  · rw [if_neg hij, h hij, show -ε j * a - ε j * b = -(ε j * (a + b)) by ring, abs_neg, abs_mul,
      hε, one_mul, abs_of_nonneg (add_nonneg ha hb)]

/-- 塗り分け：2 つの足の組 `{i,j}`, `{k,l}` を、それぞれ逆の符号にできる。 -/
theorem exists_sign (i j k l : Fin n) : ∃ ε : Fin n → ℝ, (∀ m, |ε m| = 1) ∧
    (i ≠ j → ε i = -ε j) ∧ (k ≠ l → ε k = -ε l) := by
  have mk : ∀ P : Fin n → Prop, (i ≠ j → (P i ↔ ¬ P j)) → (k ≠ l → (P k ↔ ¬ P l)) →
      ∃ ε : Fin n → ℝ, (∀ m, |ε m| = 1) ∧ (i ≠ j → ε i = -ε j) ∧ (k ≠ l → ε k = -ε l) := by
    classical
    intro P h1 h2
    refine ⟨fun m => if P m then 1 else -1, fun m => ?_, fun h => ?_, fun h => ?_⟩
    · by_cases hm : P m <;> simp [hm]
    · by_cases hm : P j <;> simp [h1 h, hm]
    · by_cases hm : P l <;> simp [h2 h, hm]
  by_cases hij : i = j
  · exact mk (fun m => m = k) (fun h => absurd hij h) (fun h => by simp [Ne.symm h])
  by_cases h1 : i = k ∨ i = l
  · refine mk (fun m => m = i) (fun h => by simp [Ne.symm h]) (fun h => ?_)
    rcases h1 with rfl | rfl
    · simp [Ne.symm h]
    · simp [h]
  by_cases h2 : j = k ∨ j = l
  · refine mk (fun m => m = j) (fun h => by simp [h]) (fun h => ?_)
    rcases h2 with rfl | rfl
    · simp [Ne.symm h]
    · simp [h]
  push Not at h1 h2
  refine mk (fun m => m = i ∨ m = k) (fun h => ?_) (fun h => ?_)
  · simp [Ne.symm h, h2.1]
  · simp [Ne.symm h, Ne.symm h1.2]

/-- 星型の木は、足ごとの符号で直線に折り畳める。 -/
theorem star_foldLine (n : ℕ) : FoldLine (Star n) := by
  intro Xp Xm Yp Ym
  obtain ⟨i, a, ha, rfl⟩ := exists_pt Xp
  obtain ⟨j, b, hb, rfl⟩ := exists_pt Xm
  obtain ⟨k, c, hc, rfl⟩ := exists_pt Yp
  obtain ⟨l, e, he, rfl⟩ := exists_pt Ym
  obtain ⟨ε, hε, h1, h2⟩ := exists_sign i j k l
  exact ⟨signFold ε, signFold_lipschitz hε, signFold_dist hε ha hb h1, signFold_dist hε hc he h2⟩

theorem star_fourPoint (n : ℕ) : FourPoint (Star n) := foldLine_iff_fourPoint.1 (star_foldLine n)

/-- 足 `n` 本の星型の木は `Crossing`。 -/
theorem crossing_star (n : ℕ) : Crossing (dist : Star n → Star n → ℝ) :=
  (star_foldLine n).foldPair.crossing

/-- 三脚は `Crossing`。 -/
theorem crossing_tripod : Crossing (dist : Star 3 → Star 3 → ℝ) := crossing_star 3

/-! ## 4. ℓ2 積 -/

/-- 星 × ℝ（本）は `Crossing`。 -/
theorem crossing_star_prod_real (n : ℕ) :
    Crossing (dist : WithLp 2 (Star n × ℝ) → WithLp 2 (Star n × ℝ) → ℝ) :=
  ((star_foldLine n).foldPair.prod (foldPair_of_inner ℝ)).crossing

/-- 星 × 星は `Crossing`。 -/
theorem crossing_star_prod_star (m n : ℕ) :
    Crossing (dist : WithLp 2 (Star m × Star n) → WithLp 2 (Star m × Star n) → ℝ) :=
  ((star_foldLine m).foldPair.prod (star_foldLine n).foldPair).crossing

end StarSec

/-! ## 5. (B)・`UniformBetween`・区間点の存在 -/

section Between

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- 区間点の存在。 -/
def HasBetween (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b

/-- 区間点からの距離の二乗の不等式（非正曲率の比較不等式）。 -/
def CN (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b p q : X) (t : ℝ), IsBetween dist t p a b →
    dist p q ^ 2 ≤ (1 - t) * dist a q ^ 2 + t * dist q b ^ 2 - t * (1 - t) * dist a b ^ 2

private lemma fourPoint_between (h : FourPoint X) {a b p : X} {t : ℝ}
    (hp : IsBetween dist t p a b) (q : X) :
    dist p q ≤ dist q b - (1 - t) * dist a b ∨ dist p q ≤ dist a q - t * dist a b := by
  have := h a b p q
  rw [hp.2.2.1, dist_comm b p, hp.2.2.2, dist_comm b q] at this
  rcases le_max_iff.1 this with h1 | h1
  · left; linarith
  · right; linarith

/-- 四点条件から (B)。 -/
theorem FourPoint.busemann (h : FourPoint X) : Busemann (dist : X → X → ℝ) := by
  intro a b c e p q t hp hq
  have ht0 := hp.1
  have ht1 : 0 ≤ 1 - t := by linarith [hp.2.1]
  have k1 := fourPoint_between h hp q
  have k2 := fourPoint_between h hq a
  have k3 := fourPoint_between h hq b
  have c1 := dist_comm q a
  have c2 := dist_comm q b
  have c3 := dist_comm c a
  have c4 := dist_comm c b
  have c5 := dist_comm e a
  have c6 := dist_comm e b
  have c7 := dist_comm b a
  have c8 := dist_comm e c
  have n1 := mul_nonneg ht0 (sub_nonneg.2 (dist_triangle4 a b e c))
  have n2 := mul_nonneg ht1 (sub_nonneg.2 (dist_triangle4 b a c e))
  have n3 := mul_nonneg ht1 (sub_nonneg.2 (dist_triangle b a c))
  have n4 := mul_nonneg ht0 (sub_nonneg.2 (dist_triangle b e c))
  have n5 := mul_nonneg ht1 (sub_nonneg.2 (dist_triangle a c e))
  have n6 := mul_nonneg ht0 (sub_nonneg.2 (dist_triangle a b e))
  rcases k1 with k1 | k1
  · rcases k3 with k3 | k3 <;> nlinarith
  · rcases k2 with k2 | k2 <;> nlinarith

/-- 四点条件から `CN`。 -/
theorem FourPoint.cn (h : FourPoint X) : CN X := by
  intro a b p q t hp
  have ht0 := hp.1
  have ht1 : 0 ≤ 1 - t := by linarith [hp.2.1]
  have hpq : 0 ≤ dist p q := dist_nonneg
  have t1 := dist_triangle a q b
  have t2 := dist_triangle q a b
  have t3 := dist_triangle a b q
  rw [dist_comm q a] at t2
  rw [dist_comm b q] at t3
  rcases fourPoint_between h hp q with k | k
  · have s1 : dist p q ^ 2 ≤ (dist q b - (1 - t) * dist a b) ^ 2 := pow_le_pow_left₀ hpq k 2
    have s2 : (dist q b - dist a b) ^ 2 ≤ dist a q ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left s2 ht1]
  · have s1 : dist p q ^ 2 ≤ (dist a q - t * dist a b) ^ 2 := pow_le_pow_left₀ hpq k 2
    have s2 : (dist a q - dist a b) ^ 2 ≤ dist q b ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left s2 ht0]

/-- `CN` から `UniformBetween`（`CurvatureMetric.uniformBetween_of_inner` の後半と同じ計算）。 -/
theorem CN.uniformBetween (h : CN X) : UniformBetween (dist : X → X → ℝ) := by
  intro ε hε
  refine ⟨min 1 (ε ^ 2 / 2), by positivity, ?_⟩
  intro R t a b p q hR hp h1 h2
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (ε ^ 2 / 2) := ⟨_, rfl⟩
  rw [← hη] at h1 h2
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ ε ^ 2 / 2 := by rw [hη]; exact min_le_right _ _
  have hη0 : 0 < η := by rw [hη]; positivity
  have ht0 := hp.1
  have ht1 : 0 ≤ 1 - t := by linarith [hp.2.1]
  have hR0 : 0 ≤ R := dist_nonneg.trans hR
  have id1 := h a b p q t hp
  have L0 : 0 ≤ dist a b := dist_nonneg
  set L := dist a b
  have s1 : dist a q ^ 2 ≤ (t * L + η * R) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  have s2 : dist q b ^ 2 ≤ ((1 - t) * L + η * R) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  have s3 := mul_le_mul_of_nonneg_left s1 ht1
  have s4 := mul_le_mul_of_nonneg_left s2 ht0
  have e : (1 - t) * (t * L + η * R) ^ 2 + t * ((1 - t) * L + η * R) ^ 2 - t * (1 - t) * L ^ 2 =
      4 * (t * (1 - t)) * (η * R * L) + (η * R) ^ 2 := by ring
  have s5 : 4 * (t * (1 - t)) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  have s6 : 4 * (t * (1 - t)) * (η * R * L) ≤ η * R * R :=
    (mul_le_of_le_one_left (by positivity) s5).trans (mul_le_mul_of_nonneg_left hR (by positivity))
  have s7 : (η * R) ^ 2 ≤ η * R * R := by
    have : η * (η * R ^ 2) ≤ 1 * (η * R ^ 2) := mul_le_mul_of_nonneg_right hη1 (by positivity)
    nlinarith
  have s8 : 2 * η * R ^ 2 ≤ ε ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  nlinarith

/-- 実数の計算：ℓ2 積の区間点の条件は成分ごとの条件に分かれる。 -/
private lemma split_real {t x1 x2 y1 y2 D1 D2 : ℝ}
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (h1 : D1 ≤ x1 + y1) (h2 : D2 ≤ x2 + y2)
    (hx : x1 ^ 2 + x2 ^ 2 = t ^ 2 * (D1 ^ 2 + D2 ^ 2))
    (hy : y1 ^ 2 + y2 ^ 2 = (1 - t) ^ 2 * (D1 ^ 2 + D2 ^ 2)) (ht0 : 0 ≤ t) (ht1 : 0 ≤ 1 - t) :
    (x1 = t * D1 ∧ y1 = (1 - t) * D1) ∧ (x2 = t * D2 ∧ y2 = (1 - t) * D2) := by
  have q1 : D1 ^ 2 ≤ (x1 + y1) ^ 2 := pow_le_pow_left₀ hD1 h1 2
  have q2 : D2 ^ 2 ≤ (x2 + y2) ^ 2 := pow_le_pow_left₀ hD2 h2 2
  have hxy : 2 * t * (1 - t) * (D1 ^ 2 + D2 ^ 2) ≤ 2 * (x1 * y1 + x2 * y2) := by nlinarith
  have hz : ((1 - t) * x1 - t * y1) ^ 2 + ((1 - t) * x2 - t * y2) ^ 2 ≤ 0 := by
    have e : ((1 - t) * x1 - t * y1) ^ 2 + ((1 - t) * x2 - t * y2) ^ 2 =
        (1 - t) ^ 2 * (x1 ^ 2 + x2 ^ 2) + t ^ 2 * (y1 ^ 2 + y2 ^ 2)
          - t * (1 - t) * (2 * (x1 * y1 + x2 * y2)) := by ring
    rw [e, hx, hy]
    have := mul_le_mul_of_nonneg_left hxy (mul_nonneg ht0 ht1)
    nlinarith
  have z1 : (1 - t) * x1 - t * y1 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [sq_nonneg ((1 - t) * x2 - t * y2)])
      (sq_nonneg _))
  have z2 : (1 - t) * x2 - t * y2 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [sq_nonneg ((1 - t) * x1 - t * y1)])
      (sq_nonneg _))
  have ex1 : x1 = t * (x1 + y1) := by linarith
  have ex2 : x2 = t * (x2 + y2) := by linarith
  have ey1 : y1 = (1 - t) * (x1 + y1) := by linarith
  have ey2 : y2 = (1 - t) * (x2 + y2) := by linarith
  have hs : (t ^ 2 + (1 - t) ^ 2) * ((x1 + y1) ^ 2 + (x2 + y2) ^ 2 - (D1 ^ 2 + D2 ^ 2)) = 0 := by
    have a1 : x1 ^ 2 + x2 ^ 2 = t ^ 2 * ((x1 + y1) ^ 2 + (x2 + y2) ^ 2) := by
      calc x1 ^ 2 + x2 ^ 2 = (t * (x1 + y1)) ^ 2 + (t * (x2 + y2)) ^ 2 := by rw [← ex1, ← ex2]
        _ = _ := by ring
    have a2 : y1 ^ 2 + y2 ^ 2 = (1 - t) ^ 2 * ((x1 + y1) ^ 2 + (x2 + y2) ^ 2) := by
      calc y1 ^ 2 + y2 ^ 2 = ((1 - t) * (x1 + y1)) ^ 2 + ((1 - t) * (x2 + y2)) ^ 2 := by
            rw [← ey1, ← ey2]
        _ = _ := by ring
    linear_combination hx + hy - a1 - a2
  have hpos : t ^ 2 + (1 - t) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hs' := (mul_eq_zero.1 hs).resolve_left hpos
  have w1 : x1 + y1 = D1 := by
    refine le_antisymm (le_of_sq_le_sq (by linarith) hD1) h1
  have w2 : x2 + y2 = D2 := by
    refine le_antisymm (le_of_sq_le_sq (by linarith) hD2) h2
  rw [w1] at ex1 ey1
  rw [w2] at ex2 ey2
  exact ⟨⟨ex1, ey1⟩, ex2, ey2⟩

/-- ℓ2 積の区間点は、成分ごとの区間点と同じ。 -/
theorem isBetween_prod_iff {t : ℝ} {p a b : WithLp 2 (X × Y)} :
    IsBetween dist t p a b ↔
      IsBetween dist t p.fst a.fst b.fst ∧ IsBetween dist t p.snd a.snd b.snd := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have e2 : dist a p ^ 2 = t ^ 2 * dist a b ^ 2 := by rw [h2]; ring
    have e3 : dist p b ^ 2 = (1 - t) ^ 2 * dist a b ^ 2 := by rw [h3]; ring
    rw [prod_dist_sq, prod_dist_sq a b] at e2 e3
    obtain ⟨⟨r1, r2⟩, r3, r4⟩ := split_real dist_nonneg dist_nonneg (dist_triangle _ _ _)
      (dist_triangle _ _ _) e2 e3 h0 (by linarith)
    exact ⟨⟨h0, h1, r1, r2⟩, h0, h1, r3, r4⟩
  · rintro ⟨⟨h0, h1, r1, r2⟩, _, _, r3, r4⟩
    have ht1 : 0 ≤ 1 - t := by linarith
    refine ⟨h0, h1, ?_, ?_⟩
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, prod_dist_sq, prod_dist_sq a b, r1, r3]
      ring
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, prod_dist_sq, prod_dist_sq a b, r2, r4]
      ring

theorem HasBetween.prod (hX : HasBetween X) (hY : HasBetween Y) :
    HasBetween (WithLp 2 (X × Y)) := by
  intro a b t h0 h1
  obtain ⟨p, hp⟩ := hX a.fst b.fst t h0 h1
  obtain ⟨q, hq⟩ := hY a.snd b.snd t h0 h1
  exact ⟨WithLp.toLp 2 (p, q), isBetween_prod_iff.2 ⟨hp, hq⟩⟩

/-- `CN` は ℓ2 積で保たれる。 -/
theorem CN.prod (hX : CN X) (hY : CN Y) : CN (WithLp 2 (X × Y)) := by
  intro a b p q t hp
  obtain ⟨h1, h2⟩ := isBetween_prod_iff.1 hp
  have k1 := hX _ _ _ q.fst t h1
  have k2 := hY _ _ _ q.snd t h2
  rw [prod_dist_sq p q, prod_dist_sq a q, prod_dist_sq q b, prod_dist_sq a b]
  linarith

/-- (B) は ℓ2 積で保たれる。 -/
theorem busemann_prod (hX : Busemann (dist : X → X → ℝ)) (hY : Busemann (dist : Y → Y → ℝ)) :
    Busemann (dist : WithLp 2 (X × Y) → WithLp 2 (X × Y) → ℝ) := by
  intro a b c e p q t hp hq
  obtain ⟨p1, p2⟩ := isBetween_prod_iff.1 hp
  obtain ⟨q1, q2⟩ := isBetween_prod_iff.1 hq
  have k1 := hX _ _ _ _ _ _ t p1 q1
  have k2 := hY _ _ _ _ _ _ t p2 q2
  have ht0 := hp.1
  have ht1 : 0 ≤ 1 - t := by linarith [hp.2.1]
  have m1 := pow_le_pow_left₀ dist_nonneg k1 2
  have m2 := pow_le_pow_left₀ dist_nonneg k2 2
  have A := prod_dist_sq a c
  have B := prod_dist_sq b e
  have cs : dist a.fst c.fst * dist b.fst e.fst + dist a.snd c.snd * dist b.snd e.snd ≤
      dist a c * dist b e := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, A, B]
    nlinarith [sq_nonneg (dist a.fst c.fst * dist b.snd e.snd - dist a.snd c.snd * dist b.fst e.fst)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [prod_dist_sq p q]
  have cs' := mul_le_mul_of_nonneg_left cs (mul_nonneg ht0 ht1)
  have E : ((1 - t) * dist a c + t * dist b e) ^ 2 = (1 - t) ^ 2 * dist a c ^ 2 +
      t ^ 2 * dist b e ^ 2 + 2 * (t * (1 - t) * (dist a c * dist b e)) := by ring
  rw [E, A, B]
  linarith

theorem real_fourPoint : FourPoint ℝ :=
  foldLine_iff_fourPoint.1 fun _ _ _ _ => ⟨id, fun _ _ => le_rfl, rfl, rfl⟩

theorem real_hasBetween : HasBetween ℝ := by
  intro a b t h0 h1
  refine ⟨AffineMap.lineMap a b t, h0, h1, ?_, ?_⟩
  · rw [dist_left_lineMap, Real.norm_of_nonneg h0]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]

/-- 星型の木の区間点の存在。 -/
theorem star_hasBetween (n : ℕ) : HasBetween (Star n) := by
  intro x y t h0 h1
  obtain ⟨i, a, ha, rfl⟩ := exists_pt x
  obtain ⟨j, b, hb, rfl⟩ := exists_pt y
  have ht1 : 0 ≤ 1 - t := by linarith
  by_cases hij : i = j
  · subst hij
    refine ⟨pt i ((1 - t) * a + t * b) (by positivity), h0, h1, ?_, ?_⟩
    · rw [dist_pt, dist_pt, if_pos rfl, if_pos rfl,
        show a - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg h0]
    · rw [dist_pt, dist_pt, if_pos rfl, if_pos rfl,
        show (1 - t) * a + t * b - b = (1 - t) * (a - b) by ring, abs_mul, abs_of_nonneg ht1]
  · rcases le_total (t * (a + b)) a with h | h
    · refine ⟨pt i (a - t * (a + b)) (by linarith), h0, h1, ?_, ?_⟩
      · rw [dist_pt, dist_pt, if_pos rfl, if_neg hij, sub_sub_cancel, abs_of_nonneg (by positivity)]
      · rw [dist_pt, dist_pt, if_neg hij, if_neg hij]; ring
    · refine ⟨pt j (t * (a + b) - a) (by linarith), h0, h1, ?_, ?_⟩
      · rw [dist_pt, dist_pt, if_neg hij, if_neg hij]; ring
      · rw [dist_pt, dist_pt, if_pos rfl, if_neg hij,
          show t * (a + b) - a - b = -((1 - t) * (a + b)) by ring, abs_neg,
          abs_of_nonneg (by positivity)]

/-- 足 `n` 本の星型の木は、区間点の存在・(B)・(C)・`UniformBetween` をすべて満たす。 -/
theorem star_all (n : ℕ) : HasBetween (Star n) ∧ Busemann (dist : Star n → Star n → ℝ) ∧
    Crossing (dist : Star n → Star n → ℝ) ∧ UniformBetween (dist : Star n → Star n → ℝ) :=
  ⟨star_hasBetween n, (star_fourPoint n).busemann, crossing_star n,
    (star_fourPoint n).cn.uniformBetween⟩

/-- 星 × ℝ（本）は、区間点の存在・(B)・(C)・`UniformBetween` をすべて満たす。 -/
theorem star_prod_real_all (n : ℕ) : HasBetween (WithLp 2 (Star n × ℝ)) ∧
    Busemann (dist : WithLp 2 (Star n × ℝ) → WithLp 2 (Star n × ℝ) → ℝ) ∧
    Crossing (dist : WithLp 2 (Star n × ℝ) → WithLp 2 (Star n × ℝ) → ℝ) ∧
    UniformBetween (dist : WithLp 2 (Star n × ℝ) → WithLp 2 (Star n × ℝ) → ℝ) :=
  ⟨(star_hasBetween n).prod real_hasBetween,
    busemann_prod (star_fourPoint n).busemann real_fourPoint.busemann,
    crossing_star_prod_real n, ((star_fourPoint n).cn.prod real_fourPoint.cn).uniformBetween⟩

/-- 星 × 星は、区間点の存在・(B)・(C)・`UniformBetween` をすべて満たす。 -/
theorem star_prod_star_all (m n : ℕ) : HasBetween (WithLp 2 (Star m × Star n)) ∧
    Busemann (dist : WithLp 2 (Star m × Star n) → WithLp 2 (Star m × Star n) → ℝ) ∧
    Crossing (dist : WithLp 2 (Star m × Star n) → WithLp 2 (Star m × Star n) → ℝ) ∧
    UniformBetween (dist : WithLp 2 (Star m × Star n) → WithLp 2 (Star m × Star n) → ℝ) :=
  ⟨(star_hasBetween m).prod (star_hasBetween n),
    busemann_prod (star_fourPoint m).busemann (star_fourPoint n).busemann,
    crossing_star_prod_star m n, ((star_fourPoint m).cn.prod (star_fourPoint n).cn).uniformBetween⟩

end Between

end DIMENTION.CrossingTree
