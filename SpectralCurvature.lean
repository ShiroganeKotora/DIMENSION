import Mathlib

/-!
# CurvatureMetric — 計画書 PLAN_CURVATURE.md §2.4 の距離の述語 (B)(C) と、その距離幾何

テンソルは出てこない。計画書 §2.4 が「テンソルを使う部分を押し込める」とした 2 本の距離の不等式
- (B) `Busemann`：式 (wire-busemann)、
- (C) `Crossing`：交差の分解（Theorem "Shifted crossing"）から出る 8 点の不等式、
を距離関数 `d : X → X → ℝ` の述語として定義し、
1. 実体：狭義凸ノルム空間（とくに実内積空間・`EuclideanSpace ℝ (Fin n)`）の距離が (B) を、
   実内積空間の距離が (C) を満たすこと、
2. (B) の帰結（区間点の一意性・片端の凸性・原点からの比の単調性）、
3. (C) が Euclid でないノルム平面（上限ノルムの `Fin 2 → ℝ`）で破れること（Norm rigidity の具体例）、
4. 閉包：(B)(C) の正の定数倍での保存、(C) の点ごとの極限での保存、
   **(B) は点ごとの極限で保たれない**こと（4 点の反例、計画書 §2.4 の主張の訂正）、
5. Squared midpoint inequality の証明の最後の実数の段（余弦の和が非正、そこから (cur-mid)），
を示す。

原典に無い限定・言い換え：
- (B)(C) を距離だけの述語として取り出すのは計画書 §2.4 の言い換えで、原典には無い。
- 区間点 `IsBetween d t p a b` は「`d a p = t·d a b` かつ `d p b = (1-t)·d a b`、`0 ≤ t ≤ 1`」。
  原典の `[a,b]_t`（P の Lemma "One index" の `d(A,C)=u·d(A,B)`, `d(C,B)=(1-u)d(A,B)`）に合わせた。
- (C) の `t, u > 0`, `-S < δ < S` は原典 Theorem "Shifted crossing" の範囲どおり。
  内積空間では範囲の制限なしで成り立つ（証明はその形で書いたが、述語は原典の範囲に合わせた）。
-/

namespace DIMENTION.SpectralCurvature.Metric

open Filter Topology
open scoped RealInnerProductSpace

section Defs

variable {X : Type*}

/-- 区間点：`p` は `a` から `b` への比 `t` の点（距離の条件だけで定める）。 -/
def IsBetween (d : X → X → ℝ) (t : ℝ) (p a b : X) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ d a p = t * d a b ∧ d p b = (1 - t) * d a b

/-- (B) 式 (wire-busemann)：同じ比の区間点どうしの距離は端点の距離の凸結合以下。 -/
def Busemann (d : X → X → ℝ) : Prop :=
  ∀ (a b c e p q : X) (t : ℝ), IsBetween d t p a b → IsBetween d t q c e →
    d p q ≤ (1 - t) * d a c + t * d b e

/-- (C) 交差の 8 点不等式（計画書 §2.4）。端子 `X±, Y±`、1 つ目の切断 `X+Y+ | X-Y-` の中心 `p, q`、
2 つ目の切断 `X+Y- | X-Y+` の中心 `p', q'`。 -/
def Crossing (d : X → X → ℝ) : Prop :=
  ∀ (Xp Xm Yp Ym p q p' q' : X) (t u δ : ℝ), 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    t * d Xp Xm + u * d Yp Ym ≤
      max (t * (d Xp p + d Xm q) + u * (d Yp p + d Ym q) + √(t ^ 2 + u ^ 2 + δ) * d p q)
          (t * (d Xp p' + d Xm q') + u * (d Ym p' + d Yp q') + √(t ^ 2 + u ^ 2 - δ) * d p' q')

end Defs

/-! ## 1. 実体：ノルム空間・内積空間 -/

section Euclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 狭義凸ノルム空間では区間点は線分の点 `lineMap a b t` に限る。 -/
theorem isBetween_eq_lineMap [StrictConvexSpace ℝ E] {t : ℝ} {p a b : E}
    (h : IsBetween dist t p a b) : p = AffineMap.lineMap a b t :=
  eq_lineMap_of_dist_eq_mul_of_dist_eq_mul h.2.2.1 h.2.2.2

/-- ノルム空間では `lineMap a b t` が区間点（区間点の存在）。 -/
theorem isBetween_lineMap (a b : E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsBetween dist t (AffineMap.lineMap a b t) a b :=
  ⟨h0, h1, by rw [dist_left_lineMap, Real.norm_of_nonneg h0],
    by rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]⟩

theorem dist_lineMap_lineMap_le (a b c e : E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (AffineMap.lineMap a b t) (AffineMap.lineMap c e t) ≤
      (1 - t) * dist a c + t * dist b e := by
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm,
    dist_eq_norm, dist_eq_norm]
  have : (1 - t) • a + t • b - ((1 - t) • c + t • e) = (1 - t) • (a - c) + t • (b - e) := by
    simp only [smul_sub]; abel
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]

/-- 実体 (B)：狭義凸ノルム空間の距離は `Busemann`。 -/
theorem busemann_of_strictConvex [StrictConvexSpace ℝ E] : Busemann (dist : E → E → ℝ) := by
  intro a b c e p q t hp hq
  rw [isBetween_eq_lineMap hp, isBetween_eq_lineMap hq]
  exact dist_lineMap_lineMap_le a b c e hp.1 hp.2.1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma dir_exists (v : F) : ∃ a : F, ‖a‖ ≤ 1 ∧ ⟪a, v⟫ = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp, by simp [hv]⟩
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hn, one_mul]

/-- 1 つの切断の評価：方向 `a, b`（長さ 1 以下）で端子の距離を下から押さえる。 -/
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

/-- 実体 (C)：実内積空間の距離は `Crossing`。 -/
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

/-- `EuclideanSpace ℝ (Fin n)` の距離は (B) と (C) を満たす。 -/
theorem euclid_busemann_crossing (n : ℕ) :
    Busemann (dist : EuclideanSpace ℝ (Fin n) → _ → ℝ) ∧
      Crossing (dist : EuclideanSpace ℝ (Fin n) → _ → ℝ) :=
  ⟨busemann_of_strictConvex, crossing_of_inner⟩

end Euclid

/-! ## 2. (B) の帰結（距離空間） -/

section Metric

variable {M : Type*} [MetricSpace M]

theorem isBetween_self {t : ℝ} (z : M) (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsBetween dist t z z z :=
  ⟨h0, h1, by simp, by simp⟩

/-- 区間点の一意性。 -/
theorem isBetween_unique (hB : Busemann (dist : M → M → ℝ)) {t : ℝ} {p q a b : M}
    (hp : IsBetween dist t p a b) (hq : IsBetween dist t q a b) : p = q := by
  have := hB a b a b p q t hp hq
  simp only [dist_self, mul_zero, add_zero] at this
  exact dist_le_zero.1 this

/-- 片端の凸性：`d(p,z) ≤ (1-t)d(a,z) + t·d(b,z)`。 -/
theorem dist_isBetween_le (hB : Busemann (dist : M → M → ℝ)) {t : ℝ} {p a b : M}
    (hp : IsBetween dist t p a b) (z : M) :
    dist p z ≤ (1 - t) * dist a z + t * dist b z :=
  hB a b z z p z t hp (isBetween_self z hp.1 hp.2.1)

/-- 共通の始点からの区間点：`d([o,x]_s,[o,y]_s) ≤ s·d(x,y)`。 -/
theorem dist_cone_le (hB : Busemann (dist : M → M → ℝ)) {s : ℝ} {o x y p q : M}
    (hp : IsBetween dist s p o x) (hq : IsBetween dist s q o y) :
    dist p q ≤ s * dist x y := by
  have := hB o x o y p q s hp hq
  simpa using this

/-- 区間点の区間点は区間点（比の合成）。 -/
theorem isBetween_trans {s s' : ℝ} {o x p' r : M} (hs : 0 < s) (hss : s ≤ s')
    (hp' : IsBetween dist s' p' o x) (hr : IsBetween dist (s / s') r o p') :
    IsBetween dist s r o x := by
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  have e : s / s' * s' = s := div_mul_cancel₀ s hs'.ne'
  have h1 : dist o r = s * dist o x := by
    rw [hr.2.2.1, hp'.2.2.1, ← mul_assoc, e]
  have h2 : dist r p' = s' * dist o x - s * dist o x := by
    rw [hr.2.2.2, hp'.2.2.1]
    have : (1 - s / s') * (s' * dist o x) = s' * dist o x - s / s' * s' * dist o x := by ring
    rw [this, e]
  have h3 := hp'.2.2.2
  have up := dist_triangle r p' x
  have lo := dist_triangle o r x
  refine ⟨hs.le, by linarith [hp'.2.1], h1, ?_⟩
  apply le_antisymm <;> linarith

/-- 比の単調性：`s ≤ s'` なら `d([o,x]_s,[o,y]_s)/s ≤ d([o,x]_{s'},[o,y]_{s'})/s'`
（区間点の存在を仮定）。原典 Lemma "Squared midpoint inequality" の証明の単調性の段。 -/
theorem ratio_mono (hB : Busemann (dist : M → M → ℝ))
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b)
    {o x y p q p' q' : M} {s s' : ℝ} (hs : 0 < s) (hss : s ≤ s')
    (hp : IsBetween dist s p o x) (hq : IsBetween dist s q o y)
    (hp' : IsBetween dist s' p' o x) (hq' : IsBetween dist s' q' o y) :
    s' * dist p q ≤ s * dist p' q' := by
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  have r0 : 0 ≤ s / s' := div_nonneg hs.le hs'.le
  have r1 : s / s' ≤ 1 := (div_le_one hs').2 hss
  obtain ⟨u, hu⟩ := hex o p' (s / s') r0 r1
  obtain ⟨w, hw⟩ := hex o q' (s / s') r0 r1
  have hup : u = p := isBetween_unique hB (isBetween_trans hs hss hp' hu) hp
  have hwq : w = q := isBetween_unique hB (isBetween_trans hs hss hq' hw) hq
  have := dist_cone_le hB hu hw
  rw [hup, hwq] at this
  calc s' * dist p q ≤ s' * (s / s' * dist p' q') := mul_le_mul_of_nonneg_left this hs'.le
    _ = s * dist p' q' := by field_simp

/-- 実体：狭義凸ノルム空間は `ratio_mono` の仮定（(B) と区間点の存在）を満たす。 -/
theorem ratio_mono_hyps_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] :
    Busemann (dist : E → E → ℝ) ∧
      ∀ (a b : E) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b :=
  ⟨busemann_of_strictConvex, fun a b _ h0 h1 => ⟨_, isBetween_lineMap a b h0 h1⟩⟩

end Metric

/-! ## 3. Norm rigidity の具体例：上限ノルムの平面は (C) を満たさない

端子 `(±2,0), (0,±2)`、`t = u = 1`、`δ = -14/25`（`√(S+δ) = 6/5`, `√(S-δ) = 8/5`）、
中心 `±(1,1)` と `±(1,-1)`。左辺 8、右辺の 2 つは 32/5 と 36/5。原典 Lemma "Norm rigidity" の
証明の配置（`z_± = (1,±1)`、`ε = 1/2` に当たる）が有限の ε でそのまま矛盾を出す。 -/

theorem not_crossing_sup : ¬ Crossing (dist : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) := by
  intro h
  have key := h ![2, 0] ![-2, 0] ![0, 2] ![0, -2] ![1, 1] ![-1, -1] ![1, -1] ![-1, 1]
    1 1 (-14 / 25) one_pos one_pos (by norm_num) (by norm_num)
  have e1 : √((1 : ℝ) ^ 2 + 1 ^ 2 + -14 / 25) = 6 / 5 := by
    rw [show ((1 : ℝ) ^ 2 + 1 ^ 2 + -14 / 25) = (6 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have e2 : √((1 : ℝ) ^ 2 + 1 ^ 2 - -14 / 25) = 8 / 5 := by
    rw [show ((1 : ℝ) ^ 2 + 1 ^ 2 - -14 / 25) = (8 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [e1, e2] at key
  have ub : ∀ (x y : Fin 2 → ℝ) (r : ℝ), 0 ≤ r → |x 0 - y 0| ≤ r → |x 1 - y 1| ≤ r →
      dist x y ≤ r := by
    intro x y r hr h0 h1
    refine (dist_pi_le_iff hr).2 fun i => ?_
    fin_cases i
    · simpa [Real.dist_eq] using h0
    · simpa [Real.dist_eq] using h1
  have lb : ∀ (x y : Fin 2 → ℝ), |x 0 - y 0| ≤ dist x y := by
    intro x y
    have := dist_le_pi_dist x y 0
    rwa [Real.dist_eq] at this
  have d1 := ub ![2, 0] ![1, 1] 1 (by norm_num) (by norm_num) (by norm_num)
  have d2 := ub ![-2, 0] ![-1, -1] 1 (by norm_num) (by norm_num) (by norm_num)
  have d3 := ub ![0, 2] ![1, 1] 1 (by norm_num) (by norm_num) (by norm_num)
  have d4 := ub ![0, -2] ![-1, -1] 1 (by norm_num) (by norm_num) (by norm_num)
  have d5 := ub ![1, 1] ![-1, -1] 2 (by norm_num) (by norm_num) (by norm_num)
  have d6 := ub ![2, 0] ![1, -1] 1 (by norm_num) (by norm_num) (by norm_num)
  have d7 := ub ![-2, 0] ![-1, 1] 1 (by norm_num) (by norm_num) (by norm_num)
  have d8 := ub ![0, -2] ![1, -1] 1 (by norm_num) (by norm_num) (by norm_num)
  have d9 := ub ![0, 2] ![-1, 1] 1 (by norm_num) (by norm_num) (by norm_num)
  have d10 := ub ![1, -1] ![-1, 1] 2 (by norm_num) (by norm_num) (by norm_num)
  have l1 := lb ![2, 0] ![-2, 0]
  have l2 : |(![0, 2] : Fin 2 → ℝ) 1 - ![0, -2] 1| ≤ dist (![0, 2] : Fin 2 → ℝ) ![0, -2] := by
    have := dist_le_pi_dist (![0, 2] : Fin 2 → ℝ) ![0, -2] 1
    rwa [Real.dist_eq] at this
  norm_num at l1 l2
  rcases le_max_iff.1 key with hk | hk <;> linarith

/-! ## 4. 閉包：定数倍と点ごとの極限 -/

section Closure

variable {X : Type*}

theorem isBetween_smul {d : X → X → ℝ} {k : ℝ} (hk : k ≠ 0) {t : ℝ} {p a b : X} :
    IsBetween (fun x y => k * d x y) t p a b ↔ IsBetween d t p a b := by
  simp only [IsBetween]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, h1, mul_left_cancel₀ hk ?_, mul_left_cancel₀ hk ?_⟩
    · rw [h2]; ring
    · rw [h3]; ring
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, by rw [h2]; ring, by rw [h3]; ring⟩

/-- (B) は正の定数倍で保たれる。 -/
theorem busemann_smul {d : X → X → ℝ} {k : ℝ} (hk : 0 < k) (hB : Busemann d) :
    Busemann (fun x y => k * d x y) := by
  intro a b c e p q t hp hq
  have := hB a b c e p q t ((isBetween_smul hk.ne').1 hp) ((isBetween_smul hk.ne').1 hq)
  have := mul_le_mul_of_nonneg_left this hk.le
  simp only
  linarith

/-- (C) は非負の定数倍で保たれる。 -/
theorem crossing_smul {d : X → X → ℝ} {k : ℝ} (hk : 0 ≤ k) (hC : Crossing d) :
    Crossing (fun x y => k * d x y) := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  have h := mul_le_mul_of_nonneg_left (hC Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2) hk
  rw [mul_max_of_nonneg _ _ hk] at h
  beta_reduce
  calc t * (k * d Xp Xm) + u * (k * d Yp Ym) = k * (t * d Xp Xm + u * d Yp Ym) := by ring
    _ ≤ _ := h
    _ = _ := congrArg₂ max (by ring) (by ring)

/-- (C) は距離の点ごとの極限で保たれる。 -/
theorem crossing_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {D : ι → X → X → ℝ}
    {d : X → X → ℝ} (hD : ∀ x y, Tendsto (fun k => D k x y) l (𝓝 (d x y)))
    (hC : ∀ᶠ k in l, Crossing (D k)) : Crossing d := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  refine le_of_tendsto_of_tendsto
    (((hD Xp Xm).const_mul t).add ((hD Yp Ym).const_mul u))
    (Tendsto.max
      (((((hD Xp p).add (hD Xm q)).const_mul t).add
        (((hD Yp p).add (hD Ym q)).const_mul u)).add ((hD p q).const_mul _))
      (((((hD Xp p').add (hD Xm q')).const_mul t).add
        (((hD Ym p').add (hD Yp q')).const_mul u)).add ((hD p' q').const_mul _))) ?_
  exact hC.mono fun k hk => hk Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2

/-- 実体：`crossing_of_tendsto` の仮定は Euclid の距離の定数列で満たされる。 -/
theorem crossing_of_tendsto_entity (n : ℕ) :
    (∀ x y : EuclideanSpace ℝ (Fin n), Tendsto (fun _ : ℕ => dist x y) atTop (𝓝 (dist x y))) ∧
      ∀ᶠ _ : ℕ in atTop, Crossing (dist : EuclideanSpace ℝ (Fin n) → _ → ℝ) :=
  ⟨fun _ _ => tendsto_const_nhds, Eventually.of_forall fun _ => crossing_of_inner⟩

/-- 非自明な区間点が無い距離関数は (B) を満たす（自明な場合だけ確かめればよい）。 -/
theorem busemann_of_no_between (d : X → X → ℝ) (h0 : ∀ x, d x x = 0)
    (hpos : ∀ x y, d x y = 0 → x = y)
    (hnb : ∀ a p b, d a p + d p b = d a b → p = a ∨ p = b) : Busemann d := by
  have triv : ∀ {t : ℝ} {p a b : X}, IsBetween d t p a b →
      (t = 0 ∧ p = a) ∨ (t = 1 ∧ p = b) ∨ (a = b ∧ p = a) := by
    intro t p a b ⟨_, _, h1, h2⟩
    rcases hnb a p b (by rw [h1, h2]; ring) with hpa | hpb
    · rw [hpa, h0] at h1
      by_cases hab : d a b = 0
      · exact Or.inr (Or.inr ⟨hpos a b hab, hpa⟩)
      · refine Or.inl ⟨?_, hpa⟩
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact h
        · exact absurd h hab
    · rw [hpb, h0] at h2
      by_cases hab : d a b = 0
      · exact Or.inr (Or.inr ⟨hpos a b hab, by rw [hpb]; exact (hpos a b hab).symm⟩)
      · refine Or.inr (Or.inl ⟨?_, hpb⟩)
        rcases mul_eq_zero.1 h2.symm with h | h
        · linarith
        · exact absurd h hab
  intro a b c e p q t hp hq
  rcases triv hp with ⟨ht, hp'⟩ | ⟨ht, hp'⟩ | ⟨hab, hp'⟩ <;>
  rcases triv hq with ⟨ht', hq'⟩ | ⟨ht', hq'⟩ | ⟨hce, hq'⟩ <;>
  subst hp' hq' <;> subst_vars <;> norm_num at * <;> linarith

/-- 4 点の距離 `dd r`：点 0, 1 の距離 2、点 2, 3 はどちらも 0 から 1、1 から `1 + r`、互いに 1。 -/
def base : Fin 4 → Fin 4 → ℝ := ![![0, 2, 1, 1], ![2, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]
def bump : Fin 4 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 0]]
def dd (r : ℝ) (i j : Fin 4) : ℝ := base i j + r * bump i j

theorem dd_symm (r : ℝ) (i j : Fin 4) : dd r i j = dd r j i := by
  fin_cases i <;> fin_cases j <;> simp [dd, base, bump]

theorem dd_self (r : ℝ) (i : Fin 4) : dd r i i = 0 := by
  fin_cases i <;> simp [dd, base, bump]

theorem dd_eq_zero {r : ℝ} (hr : 0 ≤ r) (i j : Fin 4) (h : dd r i j = 0) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [dd, base, bump] at h ⊢ <;> linarith

/-- `0 ≤ r ≤ 1` で `dd r` は三角不等式を満たす（距離である）。 -/
theorem dd_triangle {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (i j k : Fin 4) :
    dd r i k ≤ dd r i j + dd r j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [dd, base, bump] <;> linarith

/-- `0 < r ≤ 1` の `dd r` は (B) を満たす（非自明な区間点が無い。`r = 2` では 0 が 1 と 2 の間に入る）。 -/
theorem dd_busemann {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : Busemann (dd r) := by
  refine busemann_of_no_between _ (dd_self r) (dd_eq_zero hr.le) ?_
  intro a p b h
  fin_cases a <;> fin_cases p <;> fin_cases b <;> simp [dd, base, bump] at h ⊢ <;> linarith

/-- 極限の `dd 0` は (B) を満たさない（点 2, 3 がどちらも 0, 1 の中点で、互いの距離 1）。 -/
theorem dd_zero_not_busemann : ¬ Busemann (dd 0) := by
  intro h
  have h2 : IsBetween (dd 0) (1 / 2) 2 0 1 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> simp [dd, base, bump] <;> norm_num
  have h3 : IsBetween (dd 0) (1 / 2) 3 0 1 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> simp [dd, base, bump] <;> norm_num
  have := h 0 1 0 1 2 3 (1 / 2) h2 h3
  simp [dd, base, bump] at this
  norm_num at this

theorem dd_tendsto (i j : Fin 4) :
    Tendsto (fun k : ℕ => dd (1 / ((k : ℝ) + 1)) i j) atTop (𝓝 (dd 0 i j)) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (bump i j)).const_add (base i j)
  simpa [dd] using this

/-- (B) は距離の点ごとの極限で保たれない：`dd (1/(k+1))` はどれも距離で (B) を満たし、
各点で `dd 0` に収束するが、`dd 0` は (B) を満たさない。 -/
theorem busemann_not_closed :
    (∀ k : ℕ, Busemann (dd (1 / ((k : ℝ) + 1)))) ∧
      (∀ i j, Tendsto (fun k : ℕ => dd (1 / ((k : ℝ) + 1)) i j) atTop (𝓝 (dd 0 i j))) ∧
      ¬ Busemann (dd 0) :=
  ⟨fun k => dd_busemann (by positivity) (by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]), dd_tendsto, dd_zero_not_busemann⟩

end Closure

/-! ## 5. Squared midpoint inequality の最後の段（実数）

原典 Lemma "Squared midpoint inequality" の証明では、拡大の極限で 3 本の射線を作り、扇形の議論で
Euclid の角の余弦 `u, v` を得たあと、次の 2 段で (cur-mid) を出す。ここではその 2 段だけを示す
（余弦を得るまでの段は未形式化）。 -/

/-- 助変数 `T` での三角不等式がすべての `T > 0` で成り立てば `u + v ≤ 0`。 -/
theorem cos_sum_nonpos {A B u v : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : u ≤ 1) (hv : v ≤ 1)
    (hT : ∀ T : ℝ, 0 < T → 2 * (T * A) ≤
      √((T * A) ^ 2 + B ^ 2 - 2 * (T * A) * B * u) +
        √((T * A) ^ 2 + B ^ 2 - 2 * (T * A) * B * v)) :
    u + v ≤ 0 := by
  by_contra hneg
  have hneg : 0 < u + v := lt_of_not_ge hneg
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = B * (2 / (u + v) + 1) := ⟨_, rfl⟩
  have hw0 : 0 < B * (2 / (u + v)) := mul_pos hB (div_pos two_pos hneg)
  have hBK : B ≤ K := by rw [hK]; nlinarith
  have hKpos : 0 < K := by linarith
  have key : ∀ w : ℝ, w ≤ 1 → √(K ^ 2 + B ^ 2 - 2 * K * B * w) ≤ K - B * w + B ^ 2 / (2 * K) := by
    intro w hw
    have hY : 0 ≤ K - B * w + B ^ 2 / (2 * K) := by
      have : B * w ≤ B := by nlinarith
      have : 0 ≤ B ^ 2 / (2 * K) := by positivity
      linarith
    rw [Real.sqrt_le_left hY]
    have : (K - B * w + B ^ 2 / (2 * K)) ^ 2 - (K ^ 2 + B ^ 2 - 2 * K * B * w) =
        (B * w - B ^ 2 / (2 * K)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (B * w - B ^ 2 / (2 * K))]
  have h := hT (K / A) (div_pos hKpos hA)
  rw [div_mul_cancel₀ K hA.ne'] at h
  have h1 := key u hu
  have h2 := key v hv
  have h3 : B ^ 2 / K < B * (u + v) := by
    rw [div_lt_iff₀ hKpos, hK]
    have e : (u + v) * (2 / (u + v)) = 2 := mul_div_cancel₀ 2 hneg.ne'
    have : B * (u + v) * (B * (2 / (u + v) + 1)) = B ^ 2 * (2 + (u + v)) := by
      linear_combination B ^ 2 * e
    rw [this]
    nlinarith [sq_pos_of_pos hB]
  have h4 : B ^ 2 / (2 * K) = B ^ 2 / K / 2 := by rw [div_div, mul_comm K 2]
  linarith

/-- 実体：`A = B = 1`, `u = v = 0`（直交）は `cos_sum_nonpos` の仮定を満たす。 -/
theorem cos_sum_nonpos_entity : ∀ T : ℝ, 0 < T → 2 * (T * 1) ≤
    √((T * 1) ^ 2 + 1 ^ 2 - 2 * (T * 1) * 1 * 0) +
      √((T * 1) ^ 2 + 1 ^ 2 - 2 * (T * 1) * 1 * 0) := by
  intro T hT
  have : T ≤ √((T * 1) ^ 2 + 1 ^ 2 - 2 * (T * 1) * 1 * 0) := by
    rw [Real.le_sqrt hT.le (by nlinarith [sq_nonneg T])]
    nlinarith
  linarith

/-- 余弦の評価から (cur-mid)：`d(x,y) = 2A`, `d(z,m) = B`、`u + v ≤ 0` のとき
`2d(z,m)² + d(x,y)²/2 ≤ d(z,x)² + d(z,y)²`。 -/
theorem cur_mid_of_cosines {A B u v dzx dzy dxy dzm : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (huv : u + v ≤ 0) (hx : A ^ 2 + B ^ 2 - 2 * A * B * u ≤ dzx ^ 2)
    (hy : A ^ 2 + B ^ 2 - 2 * A * B * v ≤ dzy ^ 2) (hxy : dxy = 2 * A) (hzm : dzm = B) :
    2 * dzm ^ 2 + dxy ^ 2 / 2 ≤ dzx ^ 2 + dzy ^ 2 := by
  subst hxy hzm
  nlinarith [mul_nonneg (mul_nonneg hA hB) (by linarith : 0 ≤ -(u + v))]

/-- 実体：Euclid 平面の `m = 0, x = (-1,0), y = (1,0), z = (0,1)` の値。 -/
theorem cur_mid_of_cosines_entity :
    (1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 * 0 ≤ (√2) ^ 2 ∧ (0 : ℝ) + 0 ≤ 0 := by
  rw [Real.sq_sqrt (by norm_num)]
  norm_num


/-! ## 6. ノルムの剛性（原典 Lemma "Norm rigidity"、curvature.tex L94–168）

(C) を満たすノルムは内積から来る。原典と違う点：
- 原典は双対ノルムの不等式 (crossing-dual) を示し、微分の閉凸包＝双対単位球（L153–168）を経て元のノルムへ
  戻る。ここでは中心を `±ε(x+y)`, `±ε(x-y)` に置き、`t = ‖x‖`, `u = ‖y‖` と選んで、元のノルムの不等式
  `2(‖x‖²+‖y‖²) ≤ ‖x+y‖²+‖x-y‖²` を直接出す（双対も凸包も使わない）。
- 原典は平面だけを述べる。ここでは次元の仮定が無い（2 本のベクトルが張る部分空間へ制限する）。
- 仮定は線の距離での実現ではなく述語 `Crossing`（計画書 §2.4 の言い換え）。 -/

section Rigidity

/-- (C) は写像での引き戻しで保たれる。 -/
theorem crossing_comp {X Y : Type*} {d : X → X → ℝ} (φ : Y → X) (h : Crossing d) :
    Crossing (fun a b => d (φ a) (φ b)) :=
  fun Xp Xm Yp Ym p q p' q' => h (φ Xp) (φ Xm) (φ Yp) (φ Ym) (φ p) (φ q) (φ p') (φ q')

private lemma eventually_lt_of_deriv_neg {h : ℝ → ℝ} {h' : ℝ} (hd : HasDerivAt h h' 0)
    (hn : h' < 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε < h 0 := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun x (hx : 0 < x) => ne_of_gt hx
  have := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left hle
  filter_upwards [this.eventually (gt_mem_nhds hn), self_mem_nhdsWithin] with ε h1 h2
  have h2 : 0 < ε := h2
  rw [slope_def_field, sub_zero, div_lt_iff₀ h2] at h1
  linarith

/-- `δ` の選び方：`α + β = 2S`, `P² + M² < 2S` なら両方の切断で得をする `δ` がある。 -/
private lemma exists_delta {S T P M α β : ℝ} (hS : 0 < S) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hT : T ^ 2 ≤ 2 * S) (hsum : α + β = 2 * S) (hα : α ≤ T * P) (hβ : β ≤ T * M)
    (hQ : P ^ 2 + M ^ 2 < 2 * S) :
    ∃ δ, -S < δ ∧ δ < S ∧ √(S + δ) * P < α ∧ √(S - δ) * M < β := by
  have pos : ∀ {a b L : ℝ}, 0 ≤ L → L ^ 2 < 2 * S → a + b = 2 * S → b ≤ T * L → 0 < a := by
    intro a b L hL hL2 hab hb
    by_contra ha
    have h1 : 2 * S ≤ T * L := by linarith
    have h2 : (2 * S) ^ 2 ≤ (T * L) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : T ^ 2 * L ^ 2 ≤ 2 * S * L ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg L)
    nlinarith
  have hα0 : 0 < α := pos hM (by nlinarith [sq_nonneg P]) hsum hβ
  have hβ0 : 0 < β := pos hP (by nlinarith [sq_nonneg M]) (by linarith) hα
  have hP0 : 0 < P := by
    rcases hP.eq_or_lt with h | h
    · rw [← h, mul_zero] at hα; linarith
    · exact h
  have hM0 : 0 < M := by
    rcases hM.eq_or_lt with h | h
    · rw [← h, mul_zero] at hβ; linarith
    · exact h
  obtain ⟨a, rfl⟩ : ∃ a, α = a * P := ⟨α / P, (div_mul_cancel₀ _ hP0.ne').symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, β = b * M := ⟨β / M, (div_mul_cancel₀ _ hM0.ne').symm⟩
  have ha : 0 < a := pos_of_mul_pos_left hα0 hP
  have hb : 0 < b := pos_of_mul_pos_left hβ0 hM
  have hab0 : 0 < a ^ 2 + b ^ 2 := by positivity
  have hab : 2 * S < a ^ 2 + b ^ 2 := by
    have cs : (2 * S) ^ 2 ≤ (a ^ 2 + b ^ 2) * (P ^ 2 + M ^ 2) := by
      rw [← hsum]; nlinarith [sq_nonneg (a * M - b * P)]
    have := mul_lt_mul_of_pos_left hQ hab0
    by_contra hle
    nlinarith
  have hk : 2 * S / (a ^ 2 + b ^ 2) < 1 := (div_lt_one hab0).2 hab
  have hk0 : 0 < 2 * S / (a ^ 2 + b ^ 2) := by positivity
  have hkab : 2 * S / (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) = 2 * S := div_mul_cancel₀ _ hab0.ne'
  set k := 2 * S / (a ^ 2 + b ^ 2)
  have ha2 : 0 < a ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  refine ⟨k * a ^ 2 - S, by nlinarith, by nlinarith, ?_, ?_⟩
  · refine mul_lt_mul_of_pos_right ((Real.sqrt_lt' ha).2 ?_) hP0
    nlinarith
  · refine mul_lt_mul_of_pos_right ((Real.sqrt_lt' hb).2 ?_) hM0
    nlinarith

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma hasDerivAt_norm_sub {x : V} (hx : DifferentiableAt ℝ (fun v : V => ‖v‖) x) (z : V) :
    HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-(fderiv ℝ (fun v : V => ‖v‖) x z)) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => x - ε • z) (-z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_sub x
  have h2 : HasFDerivAt (fun v : V => ‖v‖) (fderiv ℝ (fun v : V => ‖v‖) x) (x - (0 : ℝ) • z) := by
    simpa using hx.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  rw [map_neg] at h3
  exact h3

private lemma fderiv_norm_facts {x : V} (hx : DifferentiableAt ℝ (fun v : V => ‖v‖) x) :
    fderiv ℝ (fun v : V => ‖v‖) x x = ‖x‖ ∧ ∀ v, |fderiv ℝ (fun v : V => ‖v‖) x v| ≤ ‖v‖ := by
  refine ⟨hx.fderiv_norm_self, fun v => ?_⟩
  have h := (fderiv ℝ (fun v : V => ‖v‖) x).le_opNorm v
  have h1 : ‖fderiv ℝ (fun v : V => ‖v‖) x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := V)) (x₀ := x)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg v) h1)

/-- (C) とノルムの微分可能な 2 点 `x, y` から、平行四辺形の法則の片側。
原典 L100–151 の配置を `z₊ = x+y`, `z₋ = x-y`, `t = ‖x‖`, `u = ‖y‖` で使う。 -/
theorem quad_ge_of_crossing_smooth (hC : Crossing (dist : V → V → ℝ)) {x y : V}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : DifferentiableAt ℝ (fun v : V => ‖v‖) x)
    (hy : DifferentiableAt ℝ (fun v : V => ‖v‖) y) :
    2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  by_contra hlt
  have hlt := lt_of_not_ge hlt
  obtain ⟨fx, fb⟩ := fderiv_norm_facts hx
  obtain ⟨gy, gb⟩ := fderiv_norm_facts hy
  have dx := hasDerivAt_norm_sub hx
  have dy := hasDerivAt_norm_sub hy
  set f := fderiv ℝ (fun v : V => ‖v‖) x
  set g := fderiv ℝ (fun v : V => ‖v‖) y
  have ht : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hu : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨t, htt⟩ : ∃ t, t = ‖x‖ := ⟨_, rfl⟩
  obtain ⟨u, huu⟩ : ∃ u, u = ‖y‖ := ⟨_, rfl⟩
  rw [← htt] at ht fx hlt
  rw [← huu] at hu gy hlt
  obtain ⟨δ, h1, h2, h3, h4⟩ := exists_delta (S := t ^ 2 + u ^ 2) (T := t + u)
    (P := ‖x + y‖) (M := ‖x - y‖) (α := t * f (x + y) + u * g (x + y))
    (β := t * f (x - y) - u * g (x - y)) (by positivity) (norm_nonneg _) (norm_nonneg _)
    (by nlinarith [sq_nonneg (t - u)])
    (by simp only [map_add, map_sub, fx, gy]; ring)
    (by
      have := mul_le_mul_of_nonneg_left (abs_le.1 (fb (x + y))).2 ht.le
      have := mul_le_mul_of_nonneg_left (abs_le.1 (gb (x + y))).2 hu.le
      linarith)
    (by
      have := mul_le_mul_of_nonneg_left (abs_le.1 (fb (x - y))).2 ht.le
      have := mul_le_mul_of_nonneg_left (abs_le.1 (gb (x - y))).1 hu.le
      linarith) hlt
  have D1 : HasDerivAt (fun ε : ℝ => t * ‖x - ε • (x + y)‖ + u * ‖y - ε • (x + y)‖ +
      ε * (√(t ^ 2 + u ^ 2 + δ) * ‖x + y‖))
      (t * -f (x + y) + u * -g (x + y) + 1 * (√(t ^ 2 + u ^ 2 + δ) * ‖x + y‖)) 0 :=
    (((dx (x + y)).const_mul t).add ((dy (x + y)).const_mul u)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const _)
  have D2 : HasDerivAt (fun ε : ℝ => t * ‖x - ε • (x - y)‖ + u * ‖y - ε • (y - x)‖ +
      ε * (√(t ^ 2 + u ^ 2 - δ) * ‖x - y‖))
      (t * -f (x - y) + u * -g (y - x) + 1 * (√(t ^ 2 + u ^ 2 - δ) * ‖x - y‖)) 0 :=
    (((dx (x - y)).const_mul t).add ((dy (y - x)).const_mul u)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const _)
  have e1 := eventually_lt_of_deriv_neg D1 (by linarith)
  have e2 := eventually_lt_of_deriv_neg D2 (by
    rw [show y - x = -(x - y) by abel, map_neg]; linarith)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  simp only [zero_smul, sub_zero, zero_mul, add_zero] at hε1 hε2
  have two : ∀ v : V, ‖v - -v‖ = 2 * ‖v‖ := fun v => by
    rw [sub_neg_eq_add, ← two_smul ℝ v, norm_smul]; norm_num
  have key := hC x (-x) y (-y) (ε • (x + y)) (-(ε • (x + y))) (ε • (x - y)) (-(ε • (x - y)))
    t u δ ht hu h1 h2
  simp only [dist_eq_norm] at key
  have n1 : ∀ a b : V, ‖-a - -b‖ = ‖a - b‖ := fun a b => by rw [← neg_sub', norm_neg]
  have n2 : ‖-y - ε • (x - y)‖ = ‖y - ε • (y - x)‖ := by
    rw [← norm_neg]; congr 1; rw [← neg_sub x y, smul_neg]; abel
  have n3 : ‖y - -(ε • (x - y))‖ = ‖y - ε • (y - x)‖ := by
    congr 1; rw [← neg_sub x y, smul_neg]
  rw [n2, n3] at key
  simp only [n1, two, norm_smul, Real.norm_of_nonneg hε.le] at key
  rcases le_max_iff.1 key with hk | hk <;> nlinarith

private lemma quad_ge_findim [FiniteDimensional ℝ V] (hC : Crossing (dist : V → V → ℝ)) (x y : V) :
    2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  by_cases hx0 : x = 0
  · subst hx0; simp; linarith
  by_cases hy0 : y = 0
  · subst hy0; simp; linarith
  have hd : Dense {v : V | DifferentiableAt ℝ (fun v : V => ‖v‖) v} := dense_differentiableAt_norm
  have hcl : ∀ v : V, v ≠ 0 →
      v ∈ closure ({v : V | v ≠ 0} ∩ {v : V | DifferentiableAt ℝ (fun v : V => ‖v‖) v}) :=
    fun v hv => hd.open_subset_closure_inter isOpen_ne hv
  have hc1 : IsClosed {w : V × V |
      2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ≤ ‖w.1 + w.2‖ ^ 2 + ‖w.1 - w.2‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hmem : (x, y) ∈ closure (({v : V | v ≠ 0} ∩ {v : V | DifferentiableAt ℝ (fun v : V => ‖v‖) v}) ×ˢ
      ({v : V | v ≠ 0} ∩ {v : V | DifferentiableAt ℝ (fun v : V => ‖v‖) v})) := by
    rw [closure_prod_eq]; exact ⟨hcl x hx0, hcl y hy0⟩
  exact closure_minimal (fun w hw => quad_ge_of_crossing_smooth hC hw.1.1 hw.2.1 hw.1.2 hw.2.2)
    hc1 hmem

/-- (C) を満たすノルム（次元は任意）では、平行四辺形の法則の片側がすべての `x, y` で成り立つ。 -/
theorem quad_ge_of_crossing (hC : Crossing (dist : V → V → ℝ)) (x y : V) :
    2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := by
  let W : Submodule ℝ V := Submodule.span ℝ {x, y}
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (by simp)
  have hW : Crossing (dist : W → W → ℝ) := crossing_comp (fun w : W => (w : V)) hC
  exact quad_ge_findim hW ⟨x, Submodule.subset_span (by simp)⟩ ⟨y, Submodule.subset_span (by simp)⟩

/-- 片側の不等式がすべての `x, y` で成り立てば平行四辺形の法則（`x+y, x-y` へ入れ替える）。 -/
theorem parallelogram_of_ge (h : ∀ x y : V, 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2)
    (x y : V) : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm ?_ (h x y)
  have := h (x + y) (x - y)
  rw [show x + y + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel,
    show x + y - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel, norm_smul, norm_smul] at this
  norm_num at this
  nlinarith

/-- 逆向きの片側からも平行四辺形の法則。 -/
theorem parallelogram_of_le (h : ∀ x y : V, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))
    (x y : V) : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm (h x y) ?_
  have := h (x + y) (x - y)
  rw [show x + y + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel,
    show x + y - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel, norm_smul, norm_smul] at this
  norm_num at this
  nlinarith

/-- **ノルムの剛性**：(C) を満たすノルムは平行四辺形の法則を満たす。 -/
theorem parallelogram_of_crossing (hC : Crossing (dist : V → V → ℝ)) (x y : V) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  parallelogram_of_ge (quad_ge_of_crossing hC) x y

/-- **ノルムの剛性（同値）**：実ノルム空間（次元は任意）の距離が (C) を満たすことと、
同じノルム・同じスカラー倍の内積があることは同値。 -/
theorem crossing_iff_inner :
    Crossing (dist : V → V → ℝ) ↔
      ∃ I : InnerProductSpace ℝ V, I.toNormedSpace = ‹NormedSpace ℝ V› := by
  constructor
  · intro hC
    exact ⟨InnerProductSpace.ofNorm ℝ fun x y => by
      have := parallelogram_of_crossing hC x y
      simpa only [sq] using this, rfl⟩
  · rintro ⟨I, _⟩
    exact @crossing_of_inner V _ I

/-- (C) を満たすノルム空間は狭義凸。よって (B) も満たす。 -/
theorem busemann_of_crossing (hC : Crossing (dist : V → V → ℝ)) :
    StrictConvexSpace ℝ V ∧ Busemann (dist : V → V → ℝ) := by
  obtain ⟨I, hI⟩ := crossing_iff_inner.1 hC
  have : StrictConvexSpace ℝ V := by
    subst hI
    infer_instance
  exact ⟨this, busemann_of_strictConvex⟩

/-- 狭義凸でないノルムは (C) を満たさない。 -/
theorem not_crossing_of_not_strictConvex (h : ¬ StrictConvexSpace ℝ V) :
    ¬ Crossing (dist : V → V → ℝ) := fun hC => h (busemann_of_crossing hC).1

/-- (C) を満たすノルムの余弦定理：`‖rx - sy‖²` は `‖x‖, ‖y‖, ‖x-y‖` で決まる `r, s` の 2 次式。 -/
theorem norm_cosine_of_crossing (hC : Crossing (dist : V → V → ℝ)) (x y : V) (r s : ℝ) :
    ‖r • x - s • y‖ ^ 2 =
      r ^ 2 * ‖x‖ ^ 2 + s ^ 2 * ‖y‖ ^ 2 - r * s * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) := by
  obtain ⟨I, hI⟩ := crossing_iff_inner.1 hC
  subst hI
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- 開集合の上だけの (C)（原典 L95–97, L101–102 の平行移動と拡大）：空でない開集合 `U` の上の (C) は
全体の (C) を出す。 -/
theorem crossing_of_open {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hC : Crossing (fun a b : U => dist (a : V) (b : V))) : Crossing (dist : V → V → ℝ) := by
  obtain ⟨c, hc⟩ := hne
  have ev : ∀ v : V, ∀ᶠ k : ℝ in 𝓝[>] 0, c + k • v ∈ U := fun v => by
    have : Tendsto (fun k : ℝ => c + k • v) (𝓝 0) (𝓝 (c + (0 : ℝ) • v)) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [zero_smul, add_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds hc)
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨k, ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩, hk⟩ :=
    (((((ev Xp).and (ev Xm)).and ((ev Yp).and (ev Ym))).and
      (((ev p).and (ev q)).and ((ev p').and (ev q')))).and self_mem_nhdsWithin).exists
  have hk : 0 < k := hk
  have h := hC ⟨_, a1⟩ ⟨_, a2⟩ ⟨_, a3⟩ ⟨_, a4⟩ ⟨_, a5⟩ ⟨_, a6⟩ ⟨_, a7⟩ ⟨_, a8⟩ t u δ ht hu h1 h2
  simp only [dist_add_left, dist_smul₀, Real.norm_of_nonneg hk.le] at h
  refine le_of_mul_le_mul_left ?_ hk
  rw [mul_max_of_nonneg _ _ hk.le]
  calc k * (t * dist Xp Xm + u * dist Yp Ym) = t * (k * dist Xp Xm) + u * (k * dist Yp Ym) := by
        ring
    _ ≤ _ := h
    _ = _ := congrArg₂ max (by ring) (by ring)

/-- 原典 Lemma "Norm rigidity" の形：空でない開集合 `U` の各有限部分集合が、(C) を満たす距離関数の中に
ある倍率 `σ > 0` で実現されるなら、ノルムは内積から来る（平面に限らない）。 -/
theorem norm_rigidity_local {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hreal : ∀ s : Finset V, (s : Set V) ⊆ U → ∃ (X : Type*) (d : X → X → ℝ) (φ : V → X) (σ : ℝ),
      Crossing d ∧ 0 < σ ∧ ∀ a ∈ s, ∀ b ∈ s, d (φ a) (φ b) = σ * dist a b) :
    ∃ I : InnerProductSpace ℝ V, I.toNormedSpace = ‹NormedSpace ℝ V› := by
  classical
  refine crossing_iff_inner.1 (crossing_of_open hU hne ?_)
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨X, d, φ, σ, hd, hσ, he⟩ := hreal {↑Xp, ↑Xm, ↑Yp, ↑Ym, ↑p, ↑q, ↑p', ↑q'} (by
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with h | h | h | h | h | h | h | h <;> rw [h] <;> exact Subtype.coe_prop _)
  have h := hd (φ Xp) (φ Xm) (φ Yp) (φ Ym) (φ p) (φ q) (φ p') (φ q') t u δ ht hu h1 h2
  rw [he Xp (by simp) Xm (by simp), he Yp (by simp) Ym (by simp), he Xp (by simp) p (by simp),
    he Xm (by simp) q (by simp), he Yp (by simp) p (by simp), he Ym (by simp) q (by simp),
    he p (by simp) q (by simp), he Xp (by simp) p' (by simp), he Xm (by simp) q' (by simp),
    he Ym (by simp) p' (by simp), he Yp (by simp) q' (by simp), he p' (by simp) q' (by simp)] at h
  refine le_of_mul_le_mul_left ?_ hσ
  rw [mul_max_of_nonneg _ _ hσ.le]
  calc σ * (t * dist (Xp : V) Xm + u * dist (Yp : V) Ym) =
        t * (σ * dist (Xp : V) Xm) + u * (σ * dist (Yp : V) Ym) := by ring
    _ ≤ _ := h
    _ = _ := congrArg₂ max (by ring) (by ring)

/-- 実体：Euclid の空間は `norm_rigidity_local` の仮定を満たす（`U` は全体、`σ = 1`）。 -/
theorem norm_rigidity_local_entity (n : ℕ) (s : Finset (EuclideanSpace ℝ (Fin n))) :
    ∃ (X : Type) (d : X → X → ℝ) (φ : EuclideanSpace ℝ (Fin n) → X) (σ : ℝ),
      Crossing d ∧ 0 < σ ∧ ∀ a ∈ s, ∀ b ∈ s, d (φ a) (φ b) = σ * dist a b :=
  ⟨_, dist, id, 1, crossing_of_inner, one_pos, fun _ _ _ _ => (one_mul _).symm⟩

end Normed

/-- `ℓ_p` の平面（`1 ≤ p ≤ ∞`）が (C) を満たすのは `p = 2` のときだけ。 -/
theorem crossing_lp_iff (p : ENNReal) [Fact (1 ≤ p)] :
    Crossing (dist : PiLp p (fun _ : Fin 2 => ℝ) → _ → ℝ) ↔ p = 2 := by
  constructor
  · intro hC
    have h := parallelogram_of_crossing hC (WithLp.toLp p ![1, 0]) (WithLp.toLp p ![0, 1])
    rcases eq_or_ne p ⊤ with rfl | hp
    · exfalso
      have e1 : ‖(WithLp.toLp ⊤ ![1, 1] : PiLp ⊤ (fun _ : Fin 2 => ℝ))‖ = 1 := by
        rw [PiLp.norm_toLp, Pi.norm_def]; simp [Fin.univ_succ]
      have e2 : ‖(WithLp.toLp ⊤ ![1, -1] : PiLp ⊤ (fun _ : Fin 2 => ℝ))‖ = 1 := by
        rw [PiLp.norm_toLp, Pi.norm_def]; simp [Fin.univ_succ]
      have e3 : ‖(WithLp.toLp ⊤ ![1, 0] : PiLp ⊤ (fun _ : Fin 2 => ℝ))‖ = 1 := by
        rw [PiLp.norm_toLp, Pi.norm_def]; simp [Fin.univ_succ]
      have e4 : ‖(WithLp.toLp ⊤ ![0, 1] : PiLp ⊤ (fun _ : Fin 2 => ℝ))‖ = 1 := by
        rw [PiLp.norm_toLp, Pi.norm_def]; simp [Fin.univ_succ]
      have a1 : (WithLp.toLp ⊤ ![1, 0] + WithLp.toLp ⊤ ![0, 1] : PiLp ⊤ (fun _ : Fin 2 => ℝ)) =
          WithLp.toLp ⊤ ![1, 1] := by ext i; fin_cases i <;> simp
      have a2 : (WithLp.toLp ⊤ ![1, 0] - WithLp.toLp ⊤ ![0, 1] : PiLp ⊤ (fun _ : Fin 2 => ℝ)) =
          WithLp.toLp ⊤ ![1, -1] := by ext i; fin_cases i <;> simp
      rw [a1, a2, e1, e2, e3, e4] at h
      norm_num at h
    · have h1 : (1 : ENNReal) ≤ p := Fact.out
      have hr : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp
      have hr1 : p.toReal ≠ 0 := hr.ne'
      simp only [PiLp.norm_eq_sum hr, Fin.sum_univ_two] at h
      simp [Real.zero_rpow hr1] at h
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
      have h2 : ((2 : ℝ) ^ p.toReal⁻¹) ^ 2 = 2 := by linarith
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
      have h3 : p.toReal⁻¹ * ((2 : ℕ) : ℝ) = 1 := by
        have := congrArg (Real.logb 2) h2
        rwa [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)] at this
      have h4 : p.toReal = 2 := by
        push_cast at h3
        field_simp at h3
        linarith
      rw [← ENNReal.ofReal_toReal hp, h4]; norm_num
  · rintro rfl
    exact crossing_of_inner (F := EuclideanSpace ℝ (Fin 2))

/-- 半ノルムの版：半ノルム `N` の距離 `N (x - y)` が (C) を満たすなら、余弦定理の形の 2 次式になる。
扇形の議論（原典 L193）の退化の場合も含む。 -/
theorem seminorm_cosine_of_crossing {E : Type*} [AddCommGroup E] [Module ℝ E] (N : Seminorm ℝ E)
    (hC : Crossing (fun x y => N (x - y))) (x y : E) (r s : ℝ) :
    N (r • x - s • y) ^ 2 =
      r ^ 2 * N x ^ 2 + s ^ 2 * N y ^ 2 - r * s * (N x ^ 2 + N y ^ 2 - N (x - y) ^ 2) := by
  letI : SeminormedAddCommGroup E := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace ℝ E := ⟨fun a b => (map_smul_eq_mul N a b).le⟩
  have hn : ∀ v : E, N v = ‖(SeparationQuotient.mk v : SeparationQuotient E)‖ := fun v => rfl
  have hQ : Crossing (dist : SeparationQuotient E → SeparationQuotient E → ℝ) := by
    intro Xp Xm Yp Ym p q p' q'
    obtain ⟨Xp, rfl⟩ := SeparationQuotient.surjective_mk Xp
    obtain ⟨Xm, rfl⟩ := SeparationQuotient.surjective_mk Xm
    obtain ⟨Yp, rfl⟩ := SeparationQuotient.surjective_mk Yp
    obtain ⟨Ym, rfl⟩ := SeparationQuotient.surjective_mk Ym
    obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
    obtain ⟨p', rfl⟩ := SeparationQuotient.surjective_mk p'
    obtain ⟨q', rfl⟩ := SeparationQuotient.surjective_mk q'
    simp only [dist_eq_norm]
    exact hC Xp Xm Yp Ym p q p' q'
  exact norm_cosine_of_crossing hQ (SeparationQuotient.mk x) (SeparationQuotient.mk y) r s

end Rigidity

/-! ## 7. 扇形の議論（原典 curvature.tex L186–193）

(B)(C) と区間点の存在を持つ距離空間で、共通の始点から出る 2 本の射線 `a, b` が
`d(a r, b r) = c r` を満たすなら、`a, b` の間の距離は Euclid の余弦定理に従う（退化も許す）。
原典と違う点：
- 射線（助変数は `[0,∞)` 全体）だけを扱う。原典の `[0,R]` 上の線分の版は示していない。
- 速さ `N_p(v)`（微小な助変数での値）を経ず、有限の長さのまま平行移動の不変性
  `d(H p, H(p+v)) = d(H q, H(q+v))` を示す（`shift_le`）。完備性は使わない。 -/

section Sector

variable {M : Type*} [MetricSpace M]

/-- 速さ `A` の射線（助変数 `r ≥ 0` だけを見る）。 -/
def IsRay (a : ℝ → M) (A : ℝ) : Prop :=
  ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (a r) (a s) = A * |r - s|

private lemma ray_between {a : ℝ → M} {A : ℝ} (ha : IsRay a A) {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsBetween dist t (a ((1 - t) * p + t * q)) (a p) (a q) := by
  have hw : 0 ≤ (1 - t) * p + t * q :=
    add_nonneg (mul_nonneg (by linarith) hp) (mul_nonneg h0 hq)
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [ha _ _ hp hw, ha _ _ hp hq, show p - ((1 - t) * p + t * q) = t * (p - q) by ring, abs_mul,
      abs_of_nonneg h0]
    ring
  · rw [ha _ _ hw hq, ha _ _ hp hq, show (1 - t) * p + t * q - q = (1 - t) * (p - q) by ring,
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    ring

/-- アフィン線分を区間点へ写す写像 `H` では、`d(H q, H(q+v)) ≤ d(H p, H(p+v))`
（原典 L193 の `N_q(v) ≤ N_p(v)` の有限版）。`p, q` を入れ替えれば等号。 -/
theorem shift_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} (hQ : IsOpen Q)
    {H : E → M} (hB : Busemann (dist : M → M → ℝ))
    (hseg : ∀ p ∈ Q, ∀ q ∈ Q, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsBetween dist t (H ((1 - t) • p + t • q)) (H p) (H q))
    {p q v : E} (hp : p ∈ Q) (hq : q ∈ Q) (hpv : p + v ∈ Q) (hqv : q + v ∈ Q) :
    dist (H q) (H (q + v)) ≤ dist (H p) (H (p + v)) := by
  have hc : ContinuousAt (fun s : ℝ => p + s⁻¹ • (q - p)) 1 := by
    refine continuousAt_const.add (ContinuousAt.smul ?_ continuousAt_const)
    exact continuousAt_inv₀ one_ne_zero
  have hc : Tendsto (fun s : ℝ => p + s⁻¹ • (q - p)) (𝓝 1) (𝓝 q) := by
    have := hc.tendsto
    simpa using this
  have e1 := (hc.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))).eventually (hQ.mem_nhds hq)
  have e2 : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s :=
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  obtain ⟨s, ⟨hz, hs0⟩, hs1⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  have hs1 : s < 1 := hs1
  obtain ⟨z, hzd⟩ : ∃ z, z = p + s⁻¹ • (q - p) := ⟨_, rfl⟩
  rw [← hzd] at hz
  have hsz : s • z = s • p + (q - p) := by
    rw [hzd, smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have h := hB _ _ _ _ _ _ s (hseg p hp z hz s hs0.le hs1.le) (hseg (p + v) hpv z hz s hs0.le hs1.le)
  have g := (hseg q hq (q + v) hqv (1 - s) (by linarith) (by linarith)).2.2.1
  have a1 : (1 - s) • p + s • z = q := by rw [hsz, sub_smul, one_smul]; abel
  have a2 : (1 - s) • (p + v) + s • z = (1 - (1 - s)) • q + (1 - s) • (q + v) := by
    rw [hsz]; module
  rw [a1, a2, g, dist_self, mul_zero, add_zero] at h
  exact le_of_mul_le_mul_left h (by linarith)

/-- 第 1 象限の内部でアフィン線分を区間点へ写す `H` の引き戻しの距離は、平面の半ノルム。 -/
theorem exists_seminorm (hB : Busemann (dist : M → M → ℝ)) {H : ℝ × ℝ → M}
    (hseg : ∀ p ∈ {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2}, ∀ q ∈ {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2},
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsBetween dist t (H ((1 - t) • p + t • q)) (H p) (H q)) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q : ℝ × ℝ, 0 < p.1 → 0 < p.2 → 0 < q.1 → 0 < q.2 →
      dist (H p) (H q) = N (p - q) := by
  set Q : Set (ℝ × ℝ) := {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2} with hQdef
  have hQ : IsOpen Q := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → ℝ, ∀ v p, p ∈ Q → p + v ∈ Q → dist (H p) (H (p + v)) = D v := by
    refine ⟨fun v => dist (H (1 + |v.1|, 1 + |v.2|)) (H ((1 + |v.1|, 1 + |v.2|) + v)), ?_⟩
    intro v p hp hpv
    have h1 : ((1 + |v.1|, 1 + |v.2|) : ℝ × ℝ) ∈ Q := ⟨by positivity, by positivity⟩
    have h2 : ((1 + |v.1|, 1 + |v.2|) : ℝ × ℝ) + v ∈ Q := by
      constructor
      · simp only [Prod.fst_add]; linarith [neg_abs_le v.1]
      · simp only [Prod.snd_add]; linarith [neg_abs_le v.2]
    exact le_antisymm (shift_le hQ hB hseg h1 hp h2 hpv) (shift_le hQ hB hseg hp h1 hpv h2)
  have big : ∀ v w : ℝ × ℝ, ∃ p ∈ Q, p + v ∈ Q ∧ p + v + w ∈ Q := by
    intro v w
    refine ⟨(1 + |v.1| + |w.1|, 1 + |v.2| + |w.2|), ⟨by positivity, by positivity⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [Prod.fst_add]; linarith [neg_abs_le v.1, abs_nonneg w.1]
    · simp only [Prod.snd_add]; linarith [neg_abs_le v.2, abs_nonneg w.2]
    · simp only [Prod.fst_add]; linarith [neg_abs_le v.1, neg_abs_le w.1]
    · simp only [Prod.snd_add]; linarith [neg_abs_le v.2, neg_abs_le w.2]
  have D0 : D 0 = 0 := by
    obtain ⟨p, hp, hp0, _⟩ := big 0 0
    rw [← hD 0 p hp hp0, add_zero, dist_self]
  have Dadd : ∀ v w, D (v + w) ≤ D v + D w := by
    intro v w
    obtain ⟨p, hp, hpv, hpw⟩ := big v w
    rw [← hD v p hp hpv, ← hD w (p + v) hpv hpw, ← hD (v + w) p hp (by rwa [← add_assoc]),
      ← add_assoc]
    exact dist_triangle _ _ _
  have Dneg : ∀ v, D (-v) = D v := by
    intro v
    obtain ⟨p, hp, hpv, _⟩ := big v 0
    rw [← hD v p hp hpv, ← hD (-v) (p + v) hpv (by simpa using hp), add_neg_cancel_right, dist_comm]
  have Dle1 : ∀ k : ℝ, 0 ≤ k → k ≤ 1 → ∀ v, D (k • v) = k * D v := by
    intro k hk0 hk1 v
    obtain ⟨p, hp, hpv, _⟩ := big v 0
    have h := (hseg p hp (p + v) hpv k hk0 hk1).2.2.1
    have e : (1 - k) • p + k • (p + v) = p + k • v := by module
    rw [e] at h
    have hm : p + k • v ∈ Q := by
      rw [← e]
      refine ⟨?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rcases hk0.eq_or_lt with h | h
        · rw [← h]; simpa using hp.1
        · have := mul_pos h hpv.1
          have := mul_nonneg (by linarith : 0 ≤ 1 - k) hp.1.le
          simp only [Prod.fst_add] at *
          linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rcases hk0.eq_or_lt with h | h
        · rw [← h]; simpa using hp.2
        · have := mul_pos h hpv.2
          have := mul_nonneg (by linarith : 0 ≤ 1 - k) hp.2.le
          simp only [Prod.snd_add] at *
          linarith
    rw [← hD _ p hp hm, h, hD v p hp hpv]
  have Dpos : ∀ k : ℝ, 0 ≤ k → ∀ v, D (k • v) = k * D v := by
    intro k hk0 v
    rcases le_total k 1 with hk | hk
    · exact Dle1 k hk0 hk v
    · have hk' : 0 < k := by linarith
      have h := Dle1 k⁻¹ (inv_nonneg.2 hk0) (inv_le_one_of_one_le₀ hk) (k • v)
      rw [smul_smul, inv_mul_cancel₀ hk'.ne', one_smul] at h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hk'.ne', one_mul]
  refine ⟨Seminorm.of D Dadd fun r v => ?_, fun p q hp1 hp2 hq1 hq2 => ?_⟩
  · rw [Real.norm_eq_abs]
    rcases le_total 0 r with hr | hr
    · rw [Dpos r hr, abs_of_nonneg hr]
    · rw [abs_of_nonpos hr, ← Dpos (-r) (by linarith), neg_smul, Dneg]
  · change _ = D (p - q)
    have hpq : q + (p - q) = p := by abel
    have := hD (p - q) q ⟨hq1, hq2⟩ (by rw [hpq]; exact ⟨hp1, hp2⟩)
    rw [← this, hpq, dist_comm]

/-- **扇形**：`d(a r, b r) = c r` の 2 本の射線の距離は Euclid の余弦定理に従う。 -/
theorem sector_dist (hB : Busemann (dist : M → M → ℝ)) (hC : Crossing (dist : M → M → ℝ))
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b)
    {a b : ℝ → M} {A B c : ℝ} (ha : IsRay a A) (hb : IsRay b B)
    (hc : ∀ r : ℝ, 0 ≤ r → dist (a r) (b r) = c * r) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (a r) (b s) ^ 2 = r ^ 2 * A ^ 2 + s ^ 2 * B ^ 2 - r * s * (A ^ 2 + B ^ 2 - c ^ 2) := by
  have hA0 : 0 ≤ A := by
    have := ha 1 0 zero_le_one le_rfl
    norm_num at this
    rw [← this]; exact dist_nonneg
  have hB0 : 0 ≤ B := by
    have := hb 1 0 zero_le_one le_rfl
    norm_num at this
    rw [← this]; exact dist_nonneg
  have hc0 : 0 ≤ c := by
    have := hc 1 zero_le_one
    rw [mul_one] at this
    rw [← this]; exact dist_nonneg
  -- 写像 H
  have rat1 : ∀ w : ℝ × ℝ, 0 ≤ w.1 → 0 ≤ w.2 →
      w.2 / (w.1 + w.2) * (c * (w.1 + w.2)) = c * w.2 := by
    intro w h1 h2
    by_cases h : w.1 + w.2 = 0
    · have : w.2 = 0 := by linarith
      rw [h, this]; simp
    · field_simp
  have hH : ∀ w : ℝ × ℝ, ∃ h : M, 0 ≤ w.1 → 0 ≤ w.2 →
      IsBetween dist (w.2 / (w.1 + w.2)) h (a (w.1 + w.2)) (b (w.1 + w.2)) := by
    intro w
    by_cases h : 0 ≤ w.1 ∧ 0 ≤ w.2
    · obtain ⟨p, hp⟩ := hex (a (w.1 + w.2)) (b (w.1 + w.2)) (w.2 / (w.1 + w.2))
        (div_nonneg h.2 (add_nonneg h.1 h.2)) (div_le_one_of_le₀ (by linarith) (add_nonneg h.1 h.2))
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨a 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose H hH using hH
  have Ha : ∀ w : ℝ × ℝ, 0 ≤ w.1 → 0 ≤ w.2 → dist (a (w.1 + w.2)) (H w) = c * w.2 := by
    intro w h1 h2
    rw [(hH w h1 h2).2.2.1, hc _ (add_nonneg h1 h2), rat1 w h1 h2]
  have Hb : ∀ w : ℝ × ℝ, 0 ≤ w.1 → 0 ≤ w.2 → dist (H w) (b (w.1 + w.2)) = c * w.1 := by
    intro w h1 h2
    rw [(hH w h1 h2).2.2.2, hc _ (add_nonneg h1 h2), sub_mul, rat1 w h1 h2]; ring
  -- アフィン線分は区間点へ
  have hseg : ∀ p ∈ {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2}, ∀ q ∈ {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2},
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsBetween dist t (H ((1 - t) • p + t • q)) (H p) (H q) := by
    intro p hp q hq t h0 h1
    obtain ⟨m, hm⟩ := hex (H p) (H q) t h0 h1
    obtain ⟨w, hw⟩ : ∃ w, w = (1 - t) • p + t • q := ⟨_, rfl⟩
    have w1 : w.1 = (1 - t) * p.1 + t * q.1 := by rw [hw]; simp
    have w2 : w.2 = (1 - t) * p.2 + t * q.2 := by rw [hw]; simp
    have ht : 0 ≤ 1 - t := by linarith
    have hw1 : 0 ≤ w.1 := by
      rw [w1]; exact add_nonneg (mul_nonneg ht hp.1.le) (mul_nonneg h0 hq.1.le)
    have hw2 : 0 ≤ w.2 := by
      rw [w2]; exact add_nonneg (mul_nonneg ht hp.2.le) (mul_nonneg h0 hq.2.le)
    have hs : (1 - t) * (p.1 + p.2) + t * (q.1 + q.2) = w.1 + w.2 := by rw [w1, w2]; ring
    have ra := ray_between ha (add_nonneg hp.1.le hp.2.le) (add_nonneg hq.1.le hq.2.le) h0 h1
    have rb := ray_between hb (add_nonneg hp.1.le hp.2.le) (add_nonneg hq.1.le hq.2.le) h0 h1
    rw [hs] at ra rb
    have u1 := hB _ _ _ _ _ _ t ra hm
    have u2 := hB _ _ _ _ _ _ t hm rb
    rw [Ha p hp.1.le hp.2.le, Ha q hq.1.le hq.2.le] at u1
    rw [Hb p hp.1.le hp.2.le, Hb q hq.1.le hq.2.le] at u2
    have u1 : dist (a (w.1 + w.2)) m ≤ c * w.2 := u1.trans_eq (by rw [w2]; ring)
    have u2 : dist m (b (w.1 + w.2)) ≤ c * w.1 := u2.trans_eq (by rw [w1]; ring)
    have tri := dist_triangle (a (w.1 + w.2)) m (b (w.1 + w.2))
    rw [hc _ (add_nonneg hw1 hw2)] at tri
    have hmw : m = H w := by
      refine isBetween_unique hB ⟨(hH w hw1 hw2).1, (hH w hw1 hw2).2.1, ?_, ?_⟩ (hH w hw1 hw2)
      · rw [hc _ (add_nonneg hw1 hw2), rat1 w hw1 hw2]; linarith
      · rw [hc _ (add_nonneg hw1 hw2), sub_mul, rat1 w hw1 hw2]; linarith
    rw [← hw, ← hmw]
    exact hm
  obtain ⟨N, hN⟩ := exists_seminorm hB hseg
  -- 半ノルム N も (C) を満たす
  have hNC : Crossing (fun x y => N (x - y)) := by
    have ev : ∀ v : ℝ × ℝ, ∀ᶠ k : ℝ in atTop, 0 < (v + (k, k)).1 ∧ 0 < (v + (k, k)).2 := by
      intro v
      filter_upwards [eventually_gt_atTop (-v.1), eventually_gt_atTop (-v.2)] with k h1 h2
      exact ⟨by simp only [Prod.fst_add]; linarith, by simp only [Prod.snd_add]; linarith⟩
    intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
    obtain ⟨k, ⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ :=
      ((((ev Xp).and (ev Xm)).and ((ev Yp).and (ev Ym))).and
        (((ev p).and (ev q)).and ((ev p').and (ev q')))).exists
    have h := crossing_comp (fun v : ℝ × ℝ => H (v + (k, k))) hC Xp Xm Yp Ym p q p' q' t u δ ht hu
      h1 h2
    beta_reduce at h
    rw [hN _ _ a1.1 a1.2 a2.1 a2.2, hN _ _ a3.1 a3.2 a4.1 a4.2, hN _ _ a1.1 a1.2 a5.1 a5.2,
      hN _ _ a2.1 a2.2 a6.1 a6.2, hN _ _ a3.1 a3.2 a5.1 a5.2, hN _ _ a4.1 a4.2 a6.1 a6.2,
      hN _ _ a5.1 a5.2 a6.1 a6.2, hN _ _ a1.1 a1.2 a7.1 a7.2, hN _ _ a2.1 a2.2 a8.1 a8.2,
      hN _ _ a4.1 a4.2 a7.1 a7.2, hN _ _ a3.1 a3.2 a8.1 a8.2, hN _ _ a7.1 a7.2 a8.1 a8.2] at h
    simpa only [add_sub_add_right_eq_sub] using h
  -- 境界：射線の上の距離
  have hbd : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (a r) (b s) = N (r • (1, 0) - s • (0, 1)) := by
    intro r s hr hs
    have hle : ∀ ε : ℝ, 0 < ε →
        |dist (a r) (b s) - N (r • (1, 0) - s • (0, 1))| ≤ (2 * c + 2 * A + 2 * B) * ε := by
      intro ε hε
      have h1 := hN (r + ε, ε) (ε, s + ε) (by positivity) hε hε (by positivity)
      have e : ((r + ε, ε) - (ε, s + ε) : ℝ × ℝ) = r • (1, 0) - s • (0, 1) := by
        ext <;> simp
      rw [e] at h1
      have n1 : dist (a r) (H (r + ε, ε)) ≤ (c + 2 * A) * ε := by
        have g1 := Ha (r + ε, ε) (by positivity) hε.le
        have g2 := ha r (r + ε + ε) hr (by positivity)
        rw [show r - (r + ε + ε) = -(2 * ε) by ring, abs_neg, abs_of_pos (by positivity)] at g2
        have g3 := dist_triangle (a r) (a (r + ε + ε)) (H (r + ε, ε))
        simp only at g1
        linarith
      have n2 : dist (b s) (H (ε, s + ε)) ≤ (c + 2 * B) * ε := by
        have g1 := Hb (ε, s + ε) hε.le (by positivity)
        have g2 := hb s (ε + (s + ε)) hs (by positivity)
        rw [show s - (ε + (s + ε)) = -(2 * ε) by ring, abs_neg, abs_of_pos (by positivity)] at g2
        have g3 := dist_triangle (b s) (b (ε + (s + ε))) (H (ε, s + ε))
        rw [dist_comm] at g1
        simp only at g1
        linarith
      have h2 := dist_dist_dist_le (a r) (b s) (H (r + ε, ε)) (H (ε, s + ε))
      rw [Real.dist_eq, h1] at h2
      linarith
    have hz : |dist (a r) (b s) - N (r • (1, 0) - s • (0, 1))| ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have hK : 0 < 2 * c + 2 * A + 2 * B + 1 := by positivity
      have h := hle (η / (2 * c + 2 * A + 2 * B + 1)) (by positivity)
      have h3 : (2 * c + 2 * A + 2 * B + 1) * (η / (2 * c + 2 * A + 2 * B + 1)) = η :=
        mul_div_cancel₀ _ hK.ne'
      have h4 : 0 < η / (2 * c + 2 * A + 2 * B + 1) := by positivity
      linarith
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hz)
  have h00 : a 0 = b 0 := by
    have := hc 0 le_rfl
    rw [mul_zero] at this
    exact dist_eq_zero.1 this
  have N1 : N (1, 0) = A := by
    have h := hbd 1 0 zero_le_one le_rfl
    rw [← h00, ha 1 0 zero_le_one le_rfl] at h
    simpa using h.symm
  have N2 : N (0, 1) = B := by
    have h := hbd 0 1 le_rfl zero_le_one
    rw [h00, hb 0 1 le_rfl zero_le_one] at h
    have e : ((0 : ℝ) • (1, 0) - (1 : ℝ) • (0, 1) : ℝ × ℝ) = -(0, 1) := by
      rw [zero_smul, one_smul, zero_sub]
    rw [e, map_neg_eq_map N] at h
    simpa using h.symm
  have N3 : N ((1, 0) - (0, 1)) = c := by
    have h := hbd 1 1 zero_le_one zero_le_one
    rw [hc 1 zero_le_one, one_smul, one_smul, mul_one] at h
    exact h.symm
  rw [hbd r s hr hs, seminorm_cosine_of_crossing N hNC, N1, N2, N3]

/-- 射線 3 本の版の中点不等式：`a, b` が逆向き（`d(a r, b s) = A(r+s)`）で、第三の射線 `e` との
離れ方が `c₁ r`, `c₂ r` なら `2A² + 2B² ≤ c₁² + c₂²`。原典 L207–211 の `T → ∞` の段。 -/
theorem cone_mid (hB : Busemann (dist : M → M → ℝ)) (hC : Crossing (dist : M → M → ℝ))
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b)
    {a b e : ℝ → M} {A B c₁ c₂ : ℝ} (hA0 : 0 < A) (hB0 : 0 < B)
    (ha : IsRay a A) (hb : IsRay b A) (he : IsRay e B)
    (hab : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (a r) (b s) = A * (r + s))
    (h1 : ∀ r : ℝ, 0 ≤ r → dist (a r) (e r) = c₁ * r)
    (h2 : ∀ r : ℝ, 0 ≤ r → dist (b r) (e r) = c₂ * r) :
    2 * A ^ 2 + 2 * B ^ 2 ≤ c₁ ^ 2 + c₂ ^ 2 := by
  have cosle : ∀ {a : ℝ → M} {c : ℝ}, IsRay a A → (∀ r : ℝ, 0 ≤ r → dist (a r) (e r) = c * r) →
      (A ^ 2 + B ^ 2 - c ^ 2) / (2 * A * B) ≤ 1 := by
    intro a c ha h
    have h00 : a 0 = e 0 := by
      have := h 0 le_rfl
      rw [mul_zero] at this
      exact dist_eq_zero.1 this
    have g1 := ha 1 0 zero_le_one le_rfl
    have g2 := he 1 0 zero_le_one le_rfl
    have g3 := h 1 zero_le_one
    rw [← h00] at g2
    norm_num at g1 g2 g3
    have t1 := dist_triangle (a 1) (e 1) (a 0)
    have t2 := dist_triangle (e 1) (a 1) (a 0)
    rw [dist_comm (e 1) (a 1)] at t2
    rw [g1, g2, g3] at t1 t2
    rw [div_le_one (by positivity)]
    nlinarith
  have side : ∀ {a : ℝ → M} {c : ℝ}, IsRay a A → (∀ r : ℝ, 0 ≤ r → dist (a r) (e r) = c * r) →
      ∀ T : ℝ, 0 < T → dist (a T) (e 1) = √((T * A) ^ 2 + B ^ 2 -
        2 * (T * A) * B * ((A ^ 2 + B ^ 2 - c ^ 2) / (2 * A * B))) := by
    intro a c ha h T hT
    rw [← Real.sqrt_sq (dist_nonneg (x := a T) (y := e 1)),
      sector_dist hB hC hex ha he h hT.le zero_le_one]
    congr 1
    field_simp
  have key := cos_sum_nonpos hA0 hB0 (cosle ha h1) (cosle hb h2) (fun T hT => by
    rw [← side ha h1 T hT, ← side hb h2 T hT]
    have := dist_triangle (a T) (e 1) (b T)
    rw [hab T T hT.le hT.le, dist_comm (e 1) (b T)] at this
    linarith)
  rw [← add_div, div_le_iff₀ (by positivity), zero_mul] at key
  linarith

/-- 実体：ノルム空間の射線 `r ↦ r • x` は `sector_dist`・`cone_mid` の射線の仮定を満たす
（(B)(C) と区間点の存在は内積空間で `squared_midpoint_hyps_inner`）。 -/
theorem rays_entity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x y : F) :
    IsRay (fun r : ℝ => r • x) ‖x‖ ∧
      (∀ r : ℝ, 0 ≤ r → dist (r • x) (r • y) = ‖x - y‖ * r) ∧
      ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (r • x) (s • -x) = ‖x‖ * (r + s) := by
  refine ⟨fun r s _ _ => ?_, fun r hr => ?_, fun r s hr hs => ?_⟩
  · rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  · rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr, mul_comm]
  · rw [dist_eq_norm, smul_neg, sub_neg_eq_add, ← add_smul, norm_smul,
      Real.norm_of_nonneg (add_nonneg hr hs), mul_comm]

end Sector

/-! ## 8. 二乗の中点不等式（原典 Lemma "Squared midpoint inequality"、curvature.tex L195–212）

(B)(C) と区間点の存在に、区間点のほぼ一意性 `UniformBetween` を足すと、中点不等式 (cur-mid) が出る。
原典と違う点：
- 拡大の極限が (B) を満たすことを、原典は極限が spectral space の構造を持つこと（L205）から得る。
  距離だけの述語 (B) は極限で保たれない（`busemann_not_closed`）ので、ここでは `UniformBetween` を
  **仮定として足す**。この条件は原典に無い。Euclid の空間では成り立つ（`uniformBetween_of_inner`）。
- 完備性は使わない（原典は complete を仮定）。
- 等号の場合（原典 L201–202 の後半）は示していない。 -/

/-- 区間点のほぼ一意性（一様版）：長さ `R` 以下の線分で、比 `t` の区間点の条件を誤差 `ηR` で満たす点は、
区間点から `εR` 以内。原典に無い条件。 -/
def UniformBetween {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (R t : ℝ) (a b p q : X), d a b ≤ R → IsBetween d t p a b →
    d a q ≤ t * d a b + η * R → d q b ≤ (1 - t) * d a b + η * R → d p q ≤ ε * R

/-- 実体：実内積空間は `UniformBetween`。 -/
theorem uniformBetween_of_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    UniformBetween (dist : F → F → ℝ) := by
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
  have id1 : dist p q ^ 2 =
      (1 - t) * dist a q ^ 2 + t * dist q b ^ 2 - t * (1 - t) * dist a b ^ 2 := by
    have conv : ∀ v w : F, ‖(1 - t) • v + t • w‖ ^ 2 =
        (1 - t) * ‖v‖ ^ 2 + t * ‖w‖ ^ 2 - t * (1 - t) * ‖v - w‖ ^ 2 := by
      intro v w
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have h := conv (a - q) (b - q)
    rw [show (1 - t) • (a - q) + t • (b - q) = (1 - t) • a + t • b - q by module,
      show a - q - (b - q) = a - b by abel] at h
    rw [isBetween_eq_lineMap hp, AffineMap.lineMap_apply_module, dist_comm q b, dist_eq_norm,
      dist_eq_norm, dist_eq_norm, dist_eq_norm, h]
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
  rw [mul_pow, id1]
  nlinarith

section Blowup

variable {M : Type*} [MetricSpace M]

/-- 基点 `m` で拡大したときに有界な点列。 -/
def Blow (m : M) : Type _ := {f : ℕ → M // ∃ K : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist m (f n) ≤ K}

/-- `ℕ` の非主超フィルタに沿う極限。 -/
noncomputable def ulim (u : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) u

private lemma tendsto_ulim {u : ℕ → ℝ} {K : ℝ} (h : ∀ n, 0 ≤ u n ∧ u n ≤ K) :
    Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 (ulim u)) := by
  have hm : Set.Icc (0 : ℝ) K ∈ (hyperfilter ℕ).map u :=
    Filter.Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ)) h
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨x, hx⟩

private lemma blow_bdd {m : M} (f g : Blow m) :
    ∃ K : ℝ, ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) * dist (f.1 n) (g.1 n) ∧
      ((n : ℝ) + 1) * dist (f.1 n) (g.1 n) ≤ K := by
  obtain ⟨K, hK⟩ := f.2
  obtain ⟨L, hL⟩ := g.2
  refine ⟨K + L, fun n => ⟨by positivity, ?_⟩⟩
  have h := mul_le_mul_of_nonneg_left (dist_triangle_left (f.1 n) (g.1 n) m)
    (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith [hK n, hL n]

private lemma blow_tendsto {m : M} (f g : Blow m) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (f.1 n) (g.1 n)) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (ulim fun n : ℕ => ((n : ℝ) + 1) * dist (f.1 n) (g.1 n))) :=
  let ⟨_, hK⟩ := blow_bdd f g
  tendsto_ulim hK

noncomputable instance blowMetric (m : M) : PseudoMetricSpace (Blow m) where
  dist f g := ulim fun n : ℕ => ((n : ℝ) + 1) * dist (f.1 n) (g.1 n)
  dist_self f := by
    refine tendsto_nhds_unique (blow_tendsto f f) ?_
    simp
  dist_comm f g := by simp only [dist_comm]
  dist_triangle f g h := by
    refine le_of_tendsto_of_tendsto' (blow_tendsto f h) ((blow_tendsto f g).add (blow_tendsto g h))
      fun n => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (by positivity)

/-- 拡大の極限（接錐）：距離 `lim (n+1)·d` で距離 0 の点を同一視する。 -/
abbrev Tangent (m : M) : Type _ := SeparationQuotient (Blow m)

private lemma blow_lim {m : M} (f g : Blow m) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (f.1 n) (g.1 n)) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (dist f g)) := blow_tendsto f g

private lemma blow_dist_eq {m : M} {f g : Blow m} {L : ℝ}
    (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * dist (f.1 n) (g.1 n)) atTop (𝓝 L)) :
    dist f g = L :=
  tendsto_nhds_unique (blow_lim f g) (h.mono_left Nat.hyperfilter_le_atTop)

/-- (C) は拡大の極限へ移る。 -/
theorem crossing_tangent (hC : Crossing (dist : M → M → ℝ)) (m : M) :
    Crossing (dist : Tangent m → Tangent m → ℝ) := by
  have h : Crossing (dist : Blow m → Blow m → ℝ) :=
    crossing_of_tendsto (l := (hyperfilter ℕ : Filter ℕ))
      (D := fun (n : ℕ) (f g : Blow m) => ((n : ℝ) + 1) * dist (f.1 n) (g.1 n)) blow_lim
      (Eventually.of_forall fun n =>
        crossing_smul (by positivity) (crossing_comp (fun f : Blow m => f.1 n) hC))
  intro Xp Xm Yp Ym p q p' q'
  obtain ⟨Xp, rfl⟩ := SeparationQuotient.surjective_mk Xp
  obtain ⟨Xm, rfl⟩ := SeparationQuotient.surjective_mk Xm
  obtain ⟨Yp, rfl⟩ := SeparationQuotient.surjective_mk Yp
  obtain ⟨Ym, rfl⟩ := SeparationQuotient.surjective_mk Ym
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨p', rfl⟩ := SeparationQuotient.surjective_mk p'
  obtain ⟨q', rfl⟩ := SeparationQuotient.surjective_mk q'
  exact h Xp Xm Yp Ym p q p' q'

private lemma blow_seg (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b)
    {m : M} (f g : Blow m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ p : Blow m, ∀ n, IsBetween dist t (p.1 n) (f.1 n) (g.1 n) := by
  choose p hp using fun n => hex (f.1 n) (g.1 n) t h0 h1
  obtain ⟨K, hK⟩ := f.2
  obtain ⟨L, hL⟩ := blow_bdd f g
  refine ⟨⟨p, K + L, fun n => ?_⟩, hp⟩
  have h2 : dist m (p n) ≤ dist m (f.1 n) + dist (f.1 n) (g.1 n) := by
    refine (dist_triangle m (f.1 n) (p n)).trans (add_le_add_right ?_ _)
    rw [(hp n).2.2.1]
    exact mul_le_of_le_one_left dist_nonneg h1
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith [hK n, (hL n).2]

private lemma blow_between {m : M} {f g p : Blow m} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hp : ∀ n, IsBetween dist t (p.1 n) (f.1 n) (g.1 n)) : IsBetween dist t p f g := by
  refine ⟨h0, h1, tendsto_nhds_unique (blow_lim f p) ?_, tendsto_nhds_unique (blow_lim p g) ?_⟩
  · refine ((blow_lim f g).const_mul t).congr fun n => ?_
    rw [(hp n).2.2.1]; ring
  · refine ((blow_lim f g).const_mul (1 - t)).congr fun n => ?_
    rw [(hp n).2.2.2]; ring

private lemma blow_unique (hU : UniformBetween (dist : M → M → ℝ)) {m : M} {f g p q : Blow m}
    {t : ℝ} (hp : ∀ n, IsBetween dist t (p.1 n) (f.1 n) (g.1 n)) (hq : IsBetween dist t q f g) :
    dist p q = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
  rw [zero_add]
  have hR : 0 < dist f g + 1 := by positivity
  obtain ⟨R, hRd⟩ : ∃ R, R = dist f g + 1 := ⟨_, rfl⟩
  rw [← hRd] at hR
  obtain ⟨η, hη, H⟩ := hU (ε / R) (by positivity)
  have hηR : 0 < η * R := by positivity
  have e1 := (blow_lim f g).eventually (gt_mem_nhds (by linarith : dist f g < R))
  have e2 := (blow_lim f q).eventually_lt (((blow_lim f g).const_mul t).add_const (η * R))
    (by rw [hq.2.2.1]; linarith)
  have e3 := (blow_lim q g).eventually_lt (((blow_lim f g).const_mul (1 - t)).add_const (η * R))
    (by rw [hq.2.2.2]; linarith)
  refine le_of_tendsto (blow_lim p q) ?_
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set k : ℝ := (n : ℝ) + 1
  have hkR : k * (R / k) = R := mul_div_cancel₀ R hk.ne'
  have h := H (R / k) t (f.1 n) (g.1 n) (p.1 n) (q.1 n)
    (le_of_mul_le_mul_left (by rw [hkR]; exact h1.le) hk) (hp n)
    (le_of_mul_le_mul_left (by
      calc k * dist (f.1 n) (q.1 n) ≤ t * (k * dist (f.1 n) (g.1 n)) + η * (k * (R / k)) := by
            rw [hkR]; exact h2.le
        _ = _ := by ring) hk)
    (le_of_mul_le_mul_left (by
      calc k * dist (q.1 n) (g.1 n) ≤ (1 - t) * (k * dist (f.1 n) (g.1 n)) + η * (k * (R / k)) := by
            rw [hkR]; exact h3.le
        _ = _ := by ring) hk)
  calc k * dist (p.1 n) (q.1 n) ≤ k * (ε / R * (R / k)) := mul_le_mul_of_nonneg_left h hk.le
    _ = ε := by field_simp

/-- 拡大の極限にも区間点がある。 -/
theorem exists_between_tangent
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b) (m : M)
    (a b : Tangent m) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ p, IsBetween dist t p a b := by
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  obtain ⟨p, hp⟩ := blow_seg hex a b h0 h1
  exact ⟨SeparationQuotient.mk p, blow_between h0 h1 hp⟩

/-- `UniformBetween` があれば (B) は拡大の極限へ移る。 -/
theorem busemann_tangent (hB : Busemann (dist : M → M → ℝ))
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b)
    (hU : UniformBetween (dist : M → M → ℝ)) (m : M) :
    Busemann (dist : Tangent m → Tangent m → ℝ) := by
  intro a b c e p q t hp hq
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk c
  obtain ⟨e, rfl⟩ := SeparationQuotient.surjective_mk e
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
  have hp : IsBetween dist t p a b := hp
  have hq : IsBetween dist t q c e := hq
  change dist p q ≤ (1 - t) * dist a c + t * dist b e
  obtain ⟨p₀, hp₀⟩ := blow_seg hex a b hp.1 hp.2.1
  obtain ⟨q₀, hq₀⟩ := blow_seg hex c e hp.1 hp.2.1
  have h1 := blow_unique hU hp₀ hp
  have h2 := blow_unique hU hq₀ hq
  have h3 : dist p₀ q₀ ≤ (1 - t) * dist a c + t * dist b e := by
    refine le_of_tendsto_of_tendsto' (blow_lim p₀ q₀)
      (((blow_lim a c).const_mul (1 - t)).add ((blow_lim b e).const_mul t)) fun n => ?_
    have := mul_le_mul_of_nonneg_left (hB _ _ _ _ _ _ t (hp₀ n) (hq₀ n))
      (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    linarith
  have h4 := dist_triangle4 p p₀ q₀ q
  rw [dist_comm p p₀] at h4
  linarith

/-- 等速の線分の助変数表示。 -/
theorem exists_segment (hB : Busemann (dist : M → M → ℝ))
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b) (o x : M) :
    ∃ g : ℝ → M, (∀ t, 0 ≤ t → t ≤ 1 → IsBetween dist t (g t) o x) ∧
      ∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → dist (g s) (g t) = dist o x * |s - t| := by
  have : ∀ t : ℝ, ∃ p, 0 ≤ t → t ≤ 1 → IsBetween dist t p o x := by
    intro t
    by_cases h : 0 ≤ t ∧ t ≤ 1
    · obtain ⟨p, hp⟩ := hex o x t h.1 h.2
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨o, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hg using this
  have key : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → dist (g s) (g t) = dist o x * (t - s) := by
    intro s t h0 hst h1
    have ht := hg t (h0.trans hst) h1
    rcases h0.eq_or_lt with h | h
    · have h2 := (hg s h0 (hst.trans h1)).2.2.1
      rw [← h, zero_mul] at h2
      rw [← h, ← dist_eq_zero.1 h2, ht.2.2.1]; ring
    · have ht0 : 0 < t := h.trans_le hst
      obtain ⟨r, hr⟩ := hex o (g t) (s / t) (by positivity) ((div_le_one ht0).2 hst)
      have h2 := isBetween_unique hB (isBetween_trans h hst ht hr) (hg s h0 (hst.trans h1))
      rw [← h2, hr.2.2.2, ht.2.2.1]
      field_simp
  refine ⟨g, hg, fun s t h1 h2 h3 h4 => ?_⟩
  rcases le_total s t with h | h
  · rw [key s t h1 h h4, abs_of_nonpos (by linarith), neg_sub]
  · rw [dist_comm, key t s h3 h h2, abs_of_nonneg (by linarith)]

/-- 共通の始点の 2 本の線分の離れ方の比 `d(g s, h s)/s` は `s → 0+` で極限を持ち、`d(x,z)` 以下
（原典 L205 後半の単調性）。 -/
theorem exists_ratio_limit (hB : Busemann (dist : M → M → ℝ))
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b) {o x z : M}
    {g h : ℝ → M} (hg : ∀ t, 0 ≤ t → t ≤ 1 → IsBetween dist t (g t) o x)
    (hh : ∀ t, 0 ≤ t → t ≤ 1 → IsBetween dist t (h t) o z) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ dist x z ∧
      Tendsto (fun s : ℝ => dist (g s) (h s) / s) (𝓝[>] 0) (𝓝 c) := by
  have mono : MonotoneOn (fun s : ℝ => dist (g s) (h s) / s) (Set.Ioo 0 1) := by
    intro s hs s' hs' hss
    have h1 := ratio_mono hB hex hs.1 hss (hg s hs.1.le hs.2.le) (hh s hs.1.le hs.2.le)
      (hg s' hs'.1.le hs'.2.le) (hh s' hs'.1.le hs'.2.le)
    change _ / _ ≤ _ / _
    rw [div_le_div_iff₀ hs.1 hs'.1]
    linarith
  have lim := mono.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩
    ⟨0, by
      rintro _ ⟨s, hs, rfl⟩
      exact div_nonneg dist_nonneg hs.1.le⟩
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  refine ⟨_, ge_of_tendsto lim ?_, le_of_tendsto lim ?_, lim⟩
  · filter_upwards [ev] with s hs
    exact div_nonneg dist_nonneg hs.1.le
  · filter_upwards [ev] with s hs
    rw [div_le_iff₀ hs.1, mul_comm]
    exact dist_cone_le hB (hg s hs.1.le hs.2.le) (hh s hs.1.le hs.2.le)

private lemma ev_param (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, max 0 (min 1 (r / ((n : ℝ) + 1))) = r / ((n : ℝ) + 1) ∧
      0 ≤ r / ((n : ℝ) + 1) ∧ r / ((n : ℝ) + 1) ≤ 1 := by
  filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
  have h1 : r ≤ (n : ℝ) + 1 := by linarith [Nat.ceil_le.1 hn]
  have h2 : 0 ≤ r / ((n : ℝ) + 1) := by positivity
  have h3 : r / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  exact ⟨by rw [min_eq_right h3, max_eq_right h2], h2, h3⟩

/-- **二乗の中点不等式**（原典 (cur-mid)）：(B)(C)・区間点の存在・`UniformBetween` を満たす距離空間で、
`m` が `x, y` の中点ならすべての `z` で `2d(z,m)² + d(x,y)²/2 ≤ d(z,x)² + d(z,y)²`。 -/
theorem squared_midpoint (hB : Busemann (dist : M → M → ℝ)) (hC : Crossing (dist : M → M → ℝ))
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b)
    (hU : UniformBetween (dist : M → M → ℝ)) {m x y : M} (hm : IsBetween dist (1 / 2) m x y)
    (z : M) :
    2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = dist x y / 2 := ⟨_, rfl⟩
  have hmx : dist m x = A := by rw [dist_comm, hm.2.2.1, hA]; ring
  have hmy : dist m y = A := by rw [hm.2.2.2, hA]; ring
  have hxy : dist x y = 2 * A := by rw [hA]; ring
  rcases (dist_nonneg (x := m) (y := x)).eq_or_lt with h | hA0
  · have hA' : A = 0 := by rw [← hmx, ← h]
    rw [hA'] at hmx hmy hxy
    rw [← dist_eq_zero.1 hmx, ← dist_eq_zero.1 hmy, dist_self]
    linarith
  rcases (dist_nonneg (x := m) (y := z)).eq_or_lt with h | hB0
  · rw [← dist_eq_zero.1 h.symm, hmx, hmy, hxy, dist_self]
    linarith
  rw [hmx] at hA0
  obtain ⟨gx, gx1, gx2⟩ := exists_segment hB hex m x
  obtain ⟨gy, gy1, gy2⟩ := exists_segment hB hex m y
  obtain ⟨gz, gz1, gz2⟩ := exists_segment hB hex m z
  obtain ⟨c₁, c10, c1le, c1lim⟩ := exists_ratio_limit hB hex gx1 gz1
  obtain ⟨c₂, c20, c2le, c2lim⟩ := exists_ratio_limit hB hex gy1 gz1
  -- 拡大した射線
  have mk : ∀ {w : M} {g : ℝ → M}, (∀ t, 0 ≤ t → t ≤ 1 → IsBetween dist t (g t) m w) →
      ∃ a : ℝ → Blow m, ∀ r n, (a r).1 n = g (max 0 (min 1 (r / ((n : ℝ) + 1)))) := by
    intro w g hg
    refine ⟨fun r => ⟨fun n => g (max 0 (min 1 (r / ((n : ℝ) + 1)))), |r| * dist m w, fun n => ?_⟩,
      fun r n => rfl⟩
    have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : max 0 (min 1 (r / ((n : ℝ) + 1))) ≤ |r| / ((n : ℝ) + 1) :=
      max_le (by positivity)
        ((min_le_right _ _).trans (div_le_div_of_nonneg_right (le_abs_self r) hk.le))
    rw [(hg _ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))).2.2.1]
    calc ((n : ℝ) + 1) * (max 0 (min 1 (r / ((n : ℝ) + 1))) * dist m w) ≤
          ((n : ℝ) + 1) * (|r| / ((n : ℝ) + 1) * dist m w) := by gcongr
      _ = |r| * dist m w := by field_simp
  obtain ⟨a, ha⟩ := mk gx1
  obtain ⟨b, hb⟩ := mk gy1
  obtain ⟨e, he⟩ := mk gz1
  have ray : ∀ {w : M} {g : ℝ → M} {a : ℝ → Blow m},
      (∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → dist (g s) (g t) = dist m w * |s - t|) →
      (∀ r n, (a r).1 n = g (max 0 (min 1 (r / ((n : ℝ) + 1))))) →
      IsRay (fun r => (SeparationQuotient.mk (a r) : Tangent m)) (dist m w) := by
    intro w g a hg ha r s hr hs
    change dist (a r) (a s) = _
    refine blow_dist_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [ev_param r hr, ev_param s hs] with n h1 h2
    have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [ha, ha, h1.1, h2.1, hg _ _ h1.2.1 h1.2.2 h2.2.1 h2.2.2, ← sub_div, abs_div, abs_of_pos hk]
    field_simp
  have opp : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      dist (SeparationQuotient.mk (a r) : Tangent m) (SeparationQuotient.mk (b s)) = A * (r + s) := by
    intro r s hr hs
    change dist (a r) (b s) = _
    refine blow_dist_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [ev_param r hr, ev_param s hs] with n h1 h2
    have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [ha, hb, h1.1, h2.1]
    have p1 := gx1 _ h1.2.1 h1.2.2
    have p2 := gy1 _ h2.2.1 h2.2.2
    have q1 := p1.2.2.1
    have q2 := p1.2.2.2
    have q3 := p2.2.2.1
    have q4 := p2.2.2.2
    rw [hmx] at q1 q2
    rw [hmy] at q3 q4
    have t1 := dist_triangle_left (gx (r / ((n : ℝ) + 1))) (gy (s / ((n : ℝ) + 1))) m
    have t2 := dist_triangle4 x (gx (r / ((n : ℝ) + 1))) (gy (s / ((n : ℝ) + 1))) y
    rw [dist_comm x (gx _), hxy] at t2
    have : dist (gx (r / ((n : ℝ) + 1))) (gy (s / ((n : ℝ) + 1))) =
        A * (r / ((n : ℝ) + 1) + s / ((n : ℝ) + 1)) := by
      apply le_antisymm <;> linarith
    rw [this]
    field_simp
  have lin : ∀ {w : M} {g : ℝ → M} {a : ℝ → Blow m} {c : ℝ},
      (∀ t, 0 ≤ t → t ≤ 1 → IsBetween dist t (g t) m w) →
      (∀ r n, (a r).1 n = g (max 0 (min 1 (r / ((n : ℝ) + 1))))) →
      Tendsto (fun s : ℝ => dist (g s) (gz s) / s) (𝓝[>] 0) (𝓝 c) →
      ∀ r : ℝ, 0 ≤ r →
        dist (SeparationQuotient.mk (a r) : Tangent m) (SeparationQuotient.mk (e r)) = c * r := by
    intro w g a c hg ha hc r hr
    change dist (a r) (e r) = _
    rcases hr.eq_or_lt with h | hr0
    · subst h
      have z1 : g 0 = m := by
        have := (hg 0 le_rfl zero_le_one).2.2.1
        rw [zero_mul] at this
        exact (dist_eq_zero.1 this).symm
      have z2 : gz 0 = m := by
        have := (gz1 0 le_rfl zero_le_one).2.2.1
        rw [zero_mul] at this
        exact (dist_eq_zero.1 this).symm
      refine blow_dist_eq (tendsto_const_nhds.congr fun n => ?_)
      rw [ha, he]
      simp [z1, z2]
    · have l1 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
          simpa [div_eq_mul_inv] using this
        · exact div_pos hr0 (by positivity)
      refine blow_dist_eq (((hc.comp l1).mul_const r).congr' ?_)
      filter_upwards [ev_param r hr] with n h1
      have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [ha, he, h1.1]
      simp only [Function.comp_apply]
      field_simp
  have hAx : IsRay (fun r => (SeparationQuotient.mk (a r) : Tangent m)) A := by
    rw [← hmx]; exact ray gx2 ha
  have hAy : IsRay (fun r => (SeparationQuotient.mk (b r) : Tangent m)) A := by
    rw [← hmy]; exact ray gy2 hb
  have main := cone_mid (busemann_tangent hB hex hU m) (crossing_tangent hC m)
    (exists_between_tangent hex m) hA0 hB0 hAx hAy (ray gz2 he) opp (lin gx1 ha c1lim)
    (lin gy1 hb c2lim)
  have k1 := pow_le_pow_left₀ c10 c1le 2
  have k2 := pow_le_pow_left₀ c20 c2le 2
  rw [hxy, dist_comm z m, dist_comm z x, dist_comm z y]
  linarith

/-- 実体：実内積空間は `squared_midpoint` の 4 つの仮定をすべて満たす。 -/
theorem squared_midpoint_hyps_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Busemann (dist : F → F → ℝ) ∧ Crossing (dist : F → F → ℝ) ∧
      (∀ (a b : F) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b) ∧
      UniformBetween (dist : F → F → ℝ) :=
  ⟨busemann_of_strictConvex, crossing_of_inner,
    fun a b _ h0 h1 => ⟨_, isBetween_lineMap a b h0 h1⟩, uniformBetween_of_inner⟩

/-- 四点不等式（原典 (cur-quad)、L223–229）：対角線の二乗和は 4 辺の二乗和以下。 -/
theorem quad_ineq (hB : Busemann (dist : M → M → ℝ)) (hC : Crossing (dist : M → M → ℝ))
    (hex : ∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b)
    (hU : UniformBetween (dist : M → M → ℝ)) (a b c d : M) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  obtain ⟨m, hm⟩ := hex a c (1 / 2) (by norm_num) (by norm_num)
  have h1 := squared_midpoint hB hC hex hU hm b
  have h2 := squared_midpoint hB hC hex hU hm d
  have h3 := dist_triangle_right b d m
  have h4 : dist b d ^ 2 ≤ (dist b m + dist d m) ^ 2 := pow_le_pow_left₀ dist_nonneg h3 2
  rw [dist_comm b a] at h1
  rw [dist_comm d c] at h2
  nlinarith [sq_nonneg (dist b m - dist d m)]

end Blowup

/-! ## 交差の不等式の自明な領域（計画書 PLAN_CROSSING.md §1.2 の注意） -/

section Trivial

variable {M : Type*} [MetricSpace M]

/-- 自明な領域（計画書 §1.2 の注意）：`2tu ≤ |δ|` なら、どの距離空間でも交差の 8 点不等式が
三角不等式だけで成り立つ（`δ ≥ 0` は第 1 項、`δ < 0` は第 2 項）。 -/
theorem crossing_trivial_region (Xp Xm Yp Ym p q p' q' : M) {t u δ : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) (h : 2 * t * u ≤ |δ|) :
    t * dist Xp Xm + u * dist Yp Ym ≤
      max (t * (dist Xp p + dist Xm q) + u * (dist Yp p + dist Ym q) +
            √(t ^ 2 + u ^ 2 + δ) * dist p q)
          (t * (dist Xp p' + dist Xm q') + u * (dist Ym p' + dist Yp q') +
            √(t ^ 2 + u ^ 2 - δ) * dist p' q') := by
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ] at h
    have hs : t + u ≤ √(t ^ 2 + u ^ 2 + δ) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    refine le_max_of_le_left ?_
    have h1 : dist Xp Xm ≤ dist Xp p + dist p q + dist Xm q := by
      have := dist_triangle4 Xp p q Xm; rw [dist_comm q Xm] at this; exact this
    have h2 : dist Yp Ym ≤ dist Yp p + dist p q + dist Ym q := by
      have := dist_triangle4 Yp p q Ym; rw [dist_comm q Ym] at this; exact this
    have h3 := mul_le_mul_of_nonneg_right hs (dist_nonneg (x := p) (y := q))
    nlinarith [mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left h2 hu]
  · rw [abs_of_neg hδ] at h
    have hs : t + u ≤ √(t ^ 2 + u ^ 2 - δ) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    refine le_max_of_le_right ?_
    have h1 : dist Xp Xm ≤ dist Xp p' + dist p' q' + dist Xm q' := by
      have := dist_triangle4 Xp p' q' Xm; rw [dist_comm q' Xm] at this; exact this
    have h2 : dist Yp Ym ≤ dist Yp q' + dist p' q' + dist Ym p' := by
      have := dist_triangle4 Yp q' p' Ym; rw [dist_comm q' p', dist_comm p' Ym] at this
      exact this
    have h3 := mul_le_mul_of_nonneg_right hs (dist_nonneg (x := p') (y := q'))
    nlinarith [mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left h2 hu]

/-- `Crossing` に中身があるのは `|δ| < 2tu` だけ：距離空間の距離について、`Crossing` は
`-2tu < δ < 2tu` の範囲だけでの 8 点不等式と同値。 -/
theorem crossing_iff_core :
    Crossing (dist : M → M → ℝ) ↔
      ∀ (Xp Xm Yp Ym p q p' q' : M) (t u δ : ℝ), 0 < t → 0 < u →
        -(2 * t * u) < δ → δ < 2 * t * u →
        t * dist Xp Xm + u * dist Yp Ym ≤
          max (t * (dist Xp p + dist Xm q) + u * (dist Yp p + dist Ym q) +
                √(t ^ 2 + u ^ 2 + δ) * dist p q)
              (t * (dist Xp p' + dist Xm q') + u * (dist Ym p' + dist Yp q') +
                √(t ^ 2 + u ^ 2 - δ) * dist p' q') := by
  constructor
  · intro hC Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
    have hS : 2 * t * u ≤ t ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (t - u)]
    exact hC Xp Xm Yp Ym p q p' q' t u δ ht hu (by linarith) (by linarith)
  · intro hK Xp Xm Yp Ym p q p' q' t u δ ht hu _ _
    by_cases h : 2 * t * u ≤ |δ|
    · exact crossing_trivial_region Xp Xm Yp Ym p q p' q' ht.le hu.le h
    · rw [not_le, abs_lt] at h
      exact hK Xp Xm Yp Ym p q p' q' t u δ ht hu h.1 h.2

end Trivial

/-! ## 9. 稠密な部分から完備化へ（計画書 PLAN_MIDPOINT.md §3.5、段 B1–B4・D2 の距離の側）

`Y` は擬距離空間（距離 0 の異なる点があってよい、完備でなくてよい）、`j : Y → M` は像が稠密で距離を保つ写像。
`Y` が (B)(C)・`UniformBetween` と、稠密な比の集合 `T` についての区間点の存在を満たせば、
`M` は (B)(C)・`UniformBetween` を満たし、`M` が完備ならすべての実数の比の区間点を持つ。

原典との違い：
- 原典 prices.tex L599–604 は中点を足して合併・完備化する。ここは距離の述語だけの版で、
  `UniformBetween` を仮定に置く（原典に無い条件）。(B) 単独では極限へ移らない（`busemann_not_closed`）。
- 計画書 §3.5 の補題 R（比の間隔）は使わない。Cauchy 列であることは `UniformBetween` だけから出る。
既知との照合：`IsMid`・`HasMid`・`Quad` は同フォルダの他ファイルの写し。 -/

section Completion

/-- 中点不等式を満たす点。写し（元：`DIMENTION/LatticeRigid.lean`）。 -/
def IsMid {X : Type*} [MetricSpace X] (m x y : X) : Prop :=
  ∀ z : X, 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2

/-- どの 2 点にも中点不等式を満たす点がある。写し（元：`DIMENTION/LatticeRigid.lean`）。 -/
def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, IsMid m x y

/-- 四点不等式。写し（元：`DIMENTION/CubeDiagonal.lean`）。 -/
def Quad (X : Type*) [MetricSpace X] : Prop :=
  ∀ A B C D : X, dist A C ^ 2 + dist B D ^ 2 ≤
    dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2

/-! ### 9.1 写像による引き戻し（距離 0 の同一視を含む） -/

section Comp

variable {X Y : Type*} {d : X → X → ℝ}

theorem busemann_comp (φ : Y → X) (h : Busemann d) : Busemann fun a b => d (φ a) (φ b) :=
  fun a b c e p q t hp hq => h (φ a) (φ b) (φ c) (φ e) (φ p) (φ q) t hp hq

theorem uniformBetween_comp (φ : Y → X) (h : UniformBetween d) :
    UniformBetween fun a b => d (φ a) (φ b) := by
  intro ε hε
  obtain ⟨η, hη, H⟩ := h ε hε
  exact ⟨η, hη, fun R t a b p q => H R t (φ a) (φ b) (φ p) (φ q)⟩

theorem busemann_comp_iff {φ : Y → X} (hφ : Function.Surjective φ) :
    Busemann (fun a b => d (φ a) (φ b)) ↔ Busemann d := by
  refine ⟨fun h => ?_, busemann_comp φ⟩
  simp only [Busemann, hφ.forall]
  exact h

theorem crossing_comp_iff {φ : Y → X} (hφ : Function.Surjective φ) :
    Crossing (fun a b => d (φ a) (φ b)) ↔ Crossing d := by
  refine ⟨fun h => ?_, crossing_comp φ⟩
  simp only [Crossing, hφ.forall]
  exact h

theorem uniformBetween_comp_iff {φ : Y → X} (hφ : Function.Surjective φ) :
    UniformBetween (fun a b => d (φ a) (φ b)) ↔ UniformBetween d := by
  refine ⟨fun h => ?_, uniformBetween_comp φ⟩
  simp only [UniformBetween, hφ.forall]
  exact h

theorem exists_between_comp_iff {φ : Y → X} (hφ : Function.Surjective φ) (t : ℝ) :
    (∀ a b, ∃ p, IsBetween (fun a b => d (φ a) (φ b)) t p a b) ↔
      ∀ a b, ∃ p, IsBetween d t p a b := by
  simp only [hφ.forall, hφ.exists]
  exact Iff.rfl

/-- 距離 0 の同一視 `SeparationQuotient` は 4 つの条件を変えない。 -/
theorem separationQuotient_hyps_iff (Y : Type*) [PseudoMetricSpace Y] :
    (Busemann (dist : SeparationQuotient Y → _ → ℝ) ↔ Busemann (dist : Y → Y → ℝ)) ∧
    (Crossing (dist : SeparationQuotient Y → _ → ℝ) ↔ Crossing (dist : Y → Y → ℝ)) ∧
    (UniformBetween (dist : SeparationQuotient Y → _ → ℝ) ↔
      UniformBetween (dist : Y → Y → ℝ)) ∧
    ∀ t : ℝ, (∀ a b : SeparationQuotient Y, ∃ p, IsBetween dist t p a b) ↔
      ∀ a b : Y, ∃ p, IsBetween dist t p a b :=
  have hs : Function.Surjective (SeparationQuotient.mk : Y → SeparationQuotient Y) :=
    SeparationQuotient.surjective_mk
  ⟨(busemann_comp_iff hs).symm, (crossing_comp_iff hs).symm, (uniformBetween_comp_iff hs).symm,
    fun t => (exists_between_comp_iff hs t).symm⟩

end Comp

/-! ### 9.2 稠密な像から全体へ -/

section Dense

variable {Y : Type*} [PseudoMetricSpace Y]

/-- 補題 M0 の核（`UniformBetween` を使う所）：`p i` が `a i, b i` の比 `t i` の区間点で、`q i` が
極限で同じ比の条件を満たすなら、`d(p i, q i) → 0`。 -/
theorem tendsto_dist_between_zero (hU : UniformBetween (dist : Y → Y → ℝ)) {ι : Type*}
    {l : Filter ι} {a b p q : ι → Y} {t : ι → ℝ} {τ L x y : ℝ}
    (hp : ∀ i, IsBetween dist (t i) (p i) (a i) (b i)) (ht : Tendsto t l (𝓝 τ))
    (hL : Tendsto (fun i => dist (a i) (b i)) l (𝓝 L))
    (hx : Tendsto (fun i => dist (a i) (q i)) l (𝓝 x))
    (hy : Tendsto (fun i => dist (q i) (b i)) l (𝓝 y))
    (hxL : x ≤ τ * L) (hyL : y ≤ (1 - τ) * L) :
    Tendsto (fun i => dist (p i) (q i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hR : 0 < |L| + 1 := by positivity
  obtain ⟨η, hη, H⟩ := hU (ε / (2 * (|L| + 1))) (by positivity)
  have hηR : 0 < η * (|L| + 1) := by positivity
  have e1 := hL.eventually_lt_const (show L < |L| + 1 by linarith [le_abs_self L])
  have e2 := hx.eventually_lt ((ht.mul hL).add_const (η * (|L| + 1))) (by linarith)
  have e3 := hy.eventually_lt (((ht.const_sub 1).mul hL).add_const (η * (|L| + 1))) (by linarith)
  filter_upwards [e1, e2, e3] with i h1 h2 h3
  have := H (|L| + 1) (t i) (a i) (b i) (p i) (q i) h1.le (hp i) h2.le h3.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have e : ε / (2 * (|L| + 1)) * (|L| + 1) = ε / 2 := by field_simp
  linarith

variable {M : Type*} [MetricSpace M] {j : Y → M}

omit [PseudoMetricSpace Y] in
private lemma dense_seq (hd : DenseRange j) :
    ∃ s : M → ℕ → Y, ∀ x, Tendsto (fun n => j (s x n)) atTop (𝓝 x) := by
  have : ∀ x, ∃ s : ℕ → Y, Tendsto (fun n => j (s n)) atTop (𝓝 x) := by
    intro x
    obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 (hd x)
    choose s hs using hu
    exact ⟨s, by simpa only [hs] using hl⟩
  exact ⟨fun x => (this x).choose, fun x => (this x).choose_spec⟩

private lemma dense_seq_dist (hj : Isometry j) {u v : ℕ → Y} {x y : M}
    (hu : Tendsto (fun n => j (u n)) atTop (𝓝 x)) (hv : Tendsto (fun n => j (v n)) atTop (𝓝 y)) :
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist x y)) := by
  simpa only [hj.dist_eq] using hu.dist hv

/-- 補題 M1：(C) は稠密な像から全体へ移る（連続性だけ）。 -/
theorem crossing_of_denseRange (hj : Isometry j) (hd : DenseRange j)
    (hC : Crossing (dist : Y → Y → ℝ)) : Crossing (dist : M → M → ℝ) := by
  obtain ⟨s, hs⟩ := dense_seq hd
  exact crossing_of_tendsto (l := atTop) (D := fun (n : ℕ) x y => dist (s x n) (s y n))
    (fun x y => dense_seq_dist hj (hs x) (hs y))
    (Eventually.of_forall fun n => crossing_comp (fun x => s x n) hC)

/-- 補題 M0：`M` の区間点 `q` は、`Y` の近似の区間点の列の極限。 -/
theorem tendsto_between_of_denseRange (hj : Isometry j) (hd : DenseRange j)
    (hU : UniformBetween (dist : Y → Y → ℝ)) {a b p : ℕ → Y} {t : ℕ → ℝ} {τ : ℝ} {x y q : M}
    (ha : Tendsto (fun n => j (a n)) atTop (𝓝 x)) (hb : Tendsto (fun n => j (b n)) atTop (𝓝 y))
    (ht : Tendsto t atTop (𝓝 τ)) (hp : ∀ n, IsBetween dist (t n) (p n) (a n) (b n))
    (hq : IsBetween dist τ q x y) : Tendsto (fun n => j (p n)) atTop (𝓝 q) := by
  obtain ⟨s, hs⟩ := dense_seq hd
  have h := tendsto_dist_between_zero hU hp ht (dense_seq_dist hj ha hb)
    (dense_seq_dist hj ha (hs q)) (dense_seq_dist hj (hs q) hb) hq.2.2.1.le hq.2.2.2.le
  rw [tendsto_iff_dist_tendsto_zero]
  have h2 := h.add (tendsto_iff_dist_tendsto_zero.1 (hs q))
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h2
  rw [← hj.dist_eq]
  exact dist_triangle _ _ _

private lemma ratio_seq {T : Set ℝ} (hT : Set.Icc 0 1 ⊆ closure T) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : ∃ r : ℕ → ℝ, (∀ n, r n ∈ T) ∧ Tendsto r atTop (𝓝 t) :=
  mem_closure_iff_seq_limit.1 (hT ⟨h0, h1⟩)

/-- 補題 M3：(B) は、`UniformBetween` と稠密な比の区間点の存在があれば稠密な像から全体へ移る。 -/
theorem busemann_of_denseRange (hj : Isometry j) (hd : DenseRange j) {T : Set ℝ}
    (hT : Set.Icc 0 1 ⊆ closure T)
    (hex : ∀ (a b : Y), ∀ t ∈ T, ∃ p, IsBetween dist t p a b)
    (hB : Busemann (dist : Y → Y → ℝ)) (hU : UniformBetween (dist : Y → Y → ℝ)) :
    Busemann (dist : M → M → ℝ) := by
  intro a b c e p q t hp hq
  obtain ⟨s, hs⟩ := dense_seq hd
  obtain ⟨r, hrT, hr⟩ := ratio_seq hT hp.1 hp.2.1
  choose u hu using fun n => hex (s a n) (s b n) (r n) (hrT n)
  choose v hv using fun n => hex (s c n) (s e n) (r n) (hrT n)
  have l1 := tendsto_between_of_denseRange hj hd hU (hs a) (hs b) hr hu hp
  have l2 := tendsto_between_of_denseRange hj hd hU (hs c) (hs e) hr hv hq
  exact le_of_tendsto_of_tendsto' (dense_seq_dist hj l1 l2)
    (((hr.const_sub 1).mul (dense_seq_dist hj (hs a) (hs c))).add
      (hr.mul (dense_seq_dist hj (hs b) (hs e))))
    fun n => hB _ _ _ _ _ _ _ (hu n) (hv n)

/-- 補題 M4：`UniformBetween` は（稠密な比の区間点の存在の下で）稠密な像から全体へ移る。 -/
theorem uniformBetween_of_denseRange (hj : Isometry j) (hd : DenseRange j) {T : Set ℝ}
    (hT : Set.Icc 0 1 ⊆ closure T)
    (hex : ∀ (a b : Y), ∀ t ∈ T, ∃ p, IsBetween dist t p a b)
    (hU : UniformBetween (dist : Y → Y → ℝ)) : UniformBetween (dist : M → M → ℝ) := by
  intro ε hε
  obtain ⟨η, hη, H⟩ := hU (ε / 2) (by positivity)
  refine ⟨η, hη, fun R t a b p q hR hp h1 h2 => ?_⟩
  rcases (dist_nonneg.trans hR).eq_or_lt with h | hR0
  · subst h
    have hab : dist a b = 0 := le_antisymm hR dist_nonneg
    have e1 : dist a p = 0 := by rw [hp.2.2.1, hab, mul_zero]
    have e2 : dist a q ≤ 0 := by simpa [hab] using h1
    have := dist_triangle_left p q a
    linarith
  obtain ⟨s, hs⟩ := dense_seq hd
  obtain ⟨r, hrT, hr⟩ := ratio_seq hT hp.1 hp.2.1
  choose u hu using fun n => hex (s a n) (s b n) (r n) (hrT n)
  have l1 := tendsto_between_of_denseRange hj hd hU (hs a) (hs b) hr hu hp
  have hL := dense_seq_dist hj (hs a) (hs b)
  have hηR : 0 < η * R := by positivity
  have e1 := hL.eventually_lt_const (show dist a b < 2 * R by linarith)
  have e2 := (dense_seq_dist hj (hs a) (hs q)).eventually_lt
    ((hr.mul hL).add_const (η * (2 * R))) (by linarith)
  have e3 := (dense_seq_dist hj (hs q) (hs b)).eventually_lt
    (((hr.const_sub 1).mul hL).add_const (η * (2 * R))) (by linarith)
  refine le_of_tendsto (dense_seq_dist hj l1 (hs q)) ?_
  filter_upwards [e1, e2, e3] with n k1 k2 k3
  have := H (2 * R) (r n) _ _ _ _ k1.le (hu n) k2.le k3.le
  linarith

/-- 補題 M2：`M` が完備なら、すべての実数の比の区間点が在る。近似の区間点の列が Cauchy であることは
`UniformBetween` だけから出る（(B) は使わない）。 -/
theorem exists_between_of_denseRange [CompleteSpace M] (hj : Isometry j) (hd : DenseRange j)
    {T : Set ℝ} (hT : Set.Icc 0 1 ⊆ closure T)
    (hex : ∀ (a b : Y), ∀ t ∈ T, ∃ p, IsBetween dist t p a b)
    (hU : UniformBetween (dist : Y → Y → ℝ)) (a b : M) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ p, IsBetween dist t p a b := by
  obtain ⟨s, hs⟩ := dense_seq hd
  obtain ⟨r, hrT, hr⟩ := ratio_seq hT h0 h1
  choose u hu using fun n => hex (s a n) (s b n) (r n) (hrT n)
  have hL := dense_seq_dist hj (hs a) (hs b)
  have A1 : Tendsto (fun n => dist (s a n) (u n)) atTop (𝓝 (t * dist a b)) :=
    (hr.mul hL).congr fun n => (hu n).2.2.1.symm
  have A2 : Tendsto (fun n => dist (u n) (s b n)) atTop (𝓝 ((1 - t) * dist a b)) :=
    ((hr.const_sub 1).mul hL).congr fun n => (hu n).2.2.2.symm
  have f1 : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have f2 : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have cs : ∀ x : M, Tendsto (fun n : ℕ × ℕ => dist (s x n.1) (s x n.2)) atTop (𝓝 0) := by
    intro x
    have := ((hs x).comp f1).dist ((hs x).comp f2)
    simpa only [Function.comp_apply, hj.dist_eq, dist_self] using this
  have hx : Tendsto (fun n : ℕ × ℕ => dist (s a n.1) (u n.2)) atTop (𝓝 (t * dist a b)) := by
    have d0 : Tendsto (fun n : ℕ × ℕ => dist (s a n.1) (u n.2) - dist (s a n.2) (u n.2)) atTop
        (𝓝 0) := squeeze_zero_norm (fun n => abs_dist_sub_le _ _ _) (cs a)
    simpa using d0.add (A1.comp f2)
  have hy : Tendsto (fun n : ℕ × ℕ => dist (u n.2) (s b n.1)) atTop
      (𝓝 ((1 - t) * dist a b)) := by
    have d0 : Tendsto (fun n : ℕ × ℕ => dist (u n.2) (s b n.1) - dist (u n.2) (s b n.2)) atTop
        (𝓝 0) := squeeze_zero_norm (fun n => by
          rw [dist_comm (u n.2), dist_comm (u n.2)]; exact abs_dist_sub_le _ _ _) (cs b)
    simpa using d0.add (A2.comp f2)
  have hc : CauchySeq fun n => j (u n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [hj.dist_eq]
    exact tendsto_dist_between_zero hU (fun n : ℕ × ℕ => hu n.1) (hr.comp f1) (hL.comp f1) hx hy
      le_rfl le_rfl
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨p, h0, h1, tendsto_nhds_unique (dense_seq_dist hj (hs a) hp) A1,
    tendsto_nhds_unique (dense_seq_dist hj hp (hs b)) A2⟩

/-- 有理数の比は `[0,1]` で稠密。 -/
theorem ratRatio_dense :
    Set.Icc (0 : ℝ) 1 ⊆ closure {t : ℝ | ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ (q : ℝ) = t} := by
  intro t ht
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine mem_closure_of_tendsto ((tendsto_nat_floor_mul_div_atTop ht.1).comp hn)
    (Eventually.of_forall fun n => ⟨(⌊t * ((n : ℝ) + 1)⌋₊ : ℚ) / ((n : ℚ) + 1), by positivity, ?_,
      by simp⟩)
  rw [div_le_one (by positivity)]
  have h1 : (⌊t * ((n : ℝ) + 1)⌋₊ : ℝ) ≤ t * ((n : ℝ) + 1) :=
    Nat.floor_le (mul_nonneg ht.1 (by positivity))
  have h2 : t * ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := mul_le_of_le_one_left (by positivity) ht.2
  exact_mod_cast h1.trans h2

end Dense

/-! ### 9.3 完備化、有理数の比 -/

section Rat

variable {Y : Type*} [PseudoMetricSpace Y]

private lemma hexT_of_hexQ
    (hexQ : ∀ (a b : Y) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b) (a b : Y) :
    ∀ t ∈ {t : ℝ | ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ (q : ℝ) = t}, ∃ p, IsBetween dist t p a b := by
  rintro _ ⟨q, h0, h1, rfl⟩
  exact hexQ a b q h0 h1

/-- **完備化へ運ぶ**（計画書の段 B4）：擬距離空間 `Y` が (B)(C)・`UniformBetween` と有理数の比の区間点の
存在を満たせば、完備化は `squared_midpoint` の 4 つの仮定（すべての実数の比を含む）を満たす。 -/
theorem completion_hyps (hB : Busemann (dist : Y → Y → ℝ)) (hC : Crossing (dist : Y → Y → ℝ))
    (hexQ : ∀ (a b : Y) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b)
    (hU : UniformBetween (dist : Y → Y → ℝ)) :
    Busemann (dist : UniformSpace.Completion Y → _ → ℝ) ∧
      Crossing (dist : UniformSpace.Completion Y → _ → ℝ) ∧
      (∀ (a b : UniformSpace.Completion Y) (t : ℝ), 0 ≤ t → t ≤ 1 →
        ∃ p, IsBetween dist t p a b) ∧
      UniformBetween (dist : UniformSpace.Completion Y → _ → ℝ) :=
  have hj : Isometry ((↑) : Y → UniformSpace.Completion Y) := UniformSpace.Completion.coe_isometry
  have hd : DenseRange ((↑) : Y → UniformSpace.Completion Y) :=
    UniformSpace.Completion.denseRange_coe
  have hT := hexT_of_hexQ hexQ
  ⟨busemann_of_denseRange hj hd ratRatio_dense hT hB hU, crossing_of_denseRange hj hd hC,
    exists_between_of_denseRange hj hd ratRatio_dense hT hU,
    uniformBetween_of_denseRange hj hd ratRatio_dense hT hU⟩

/-- 完備化はどの 2 点にも中点不等式を満たす点を持つ。 -/
theorem hasMid_completion (hB : Busemann (dist : Y → Y → ℝ)) (hC : Crossing (dist : Y → Y → ℝ))
    (hexQ : ∀ (a b : Y) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b)
    (hU : UniformBetween (dist : Y → Y → ℝ)) : HasMid (UniformSpace.Completion Y) := by
  obtain ⟨h1, h2, h3, h4⟩ := completion_hyps hB hC hexQ hU
  intro x y
  obtain ⟨m, hm⟩ := h3 x y (1 / 2) (by norm_num) (by norm_num)
  exact ⟨m, squared_midpoint h1 h2 h3 h4 hm⟩

/-- 完備化は四点不等式を満たす。 -/
theorem quad_completion (hB : Busemann (dist : Y → Y → ℝ)) (hC : Crossing (dist : Y → Y → ℝ))
    (hexQ : ∀ (a b : Y) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b)
    (hU : UniformBetween (dist : Y → Y → ℝ)) : Quad (UniformSpace.Completion Y) := by
  obtain ⟨h1, h2, h3, h4⟩ := completion_hyps hB hC hexQ hU
  exact quad_ineq h1 h2 h3 h4

/-- もとの擬距離空間での二乗の中点不等式：`m` が比 `1/2` の区間点ならすべての `z` で成り立つ
（完備化での不等式を引き戻す）。`squared_midpoint` と違い、有理数の比の区間点しか要らない。 -/
theorem squared_midpoint_of_rat (hB : Busemann (dist : Y → Y → ℝ))
    (hC : Crossing (dist : Y → Y → ℝ))
    (hexQ : ∀ (a b : Y) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b)
    (hU : UniformBetween (dist : Y → Y → ℝ)) {m x y : Y} (hm : IsBetween dist (1 / 2) m x y)
    (z : Y) : 2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := completion_hyps hB hC hexQ hU
  have hm' : IsBetween dist (1 / 2) (m : UniformSpace.Completion Y) x y := by
    simpa only [IsBetween, UniformSpace.Completion.dist_eq] using hm
  simpa only [UniformSpace.Completion.dist_eq] using
    squared_midpoint h1 h2 h3 h4 hm' (z : UniformSpace.Completion Y)

/-- もとの擬距離空間での四点不等式。 -/
theorem quad_ineq_of_rat (hB : Busemann (dist : Y → Y → ℝ)) (hC : Crossing (dist : Y → Y → ℝ))
    (hexQ : ∀ (a b : Y) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b)
    (hU : UniformBetween (dist : Y → Y → ℝ)) (a b c d : Y) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  simpa only [UniformSpace.Completion.dist_eq] using quad_completion hB hC hexQ hU
    (a : UniformSpace.Completion Y) b c d

/-- 距離空間 `M₀` が (B)(C)・`UniformBetween` と有理数の比の区間点の存在を満たせば、`M₀` 自身が
`HasMid`（完備性は要らない）。 -/
theorem hasMid_of_dense_between {M₀ : Type*} [MetricSpace M₀]
    (hB : Busemann (dist : M₀ → M₀ → ℝ)) (hC : Crossing (dist : M₀ → M₀ → ℝ))
    (hexQ : ∀ (a b : M₀) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b)
    (hU : UniformBetween (dist : M₀ → M₀ → ℝ)) : HasMid M₀ := by
  intro x y
  obtain ⟨m, hm⟩ := hexQ x y (1 / 2) (by norm_num) (by norm_num)
  refine ⟨m, fun z => squared_midpoint_of_rat hB hC hexQ hU (m := m) (x := x) (y := y) ?_ z⟩
  simpa using hm

end Rat

/-- 距離の関数 `d`（距離 0 の異なる点があってよい）だけから出発する版：4 つの条件があれば、距離を保つ写像
`j` で、4 つの条件（すべての実数の比）と `HasMid`・`Quad` を満たす完備な距離空間へ入る。
計画書の段 D1 の距離の側。 -/
theorem exists_complete_hasMid.{u} {X : Type u} (d : X → X → ℝ) (d0 : ∀ x, d x x = 0)
    (dc : ∀ x y, d x y = d y x) (dt : ∀ x y z, d x z ≤ d x y + d y z)
    (hB : Busemann d) (hC : Crossing d)
    (hexQ : ∀ (a b : X) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween d (t : ℝ) p a b)
    (hU : UniformBetween d) :
    ∃ (M : Type u) (_ : MetricSpace M) (_ : CompleteSpace M) (j : X → M),
      (∀ a b, dist (j a) (j b) = d a b) ∧ DenseRange j ∧
      Busemann (dist : M → M → ℝ) ∧ Crossing (dist : M → M → ℝ) ∧
      (∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b) ∧
      UniformBetween (dist : M → M → ℝ) ∧ HasMid M ∧ Quad M := by
  letI : PseudoMetricSpace X :=
    { dist := d, dist_self := d0, dist_comm := dc, dist_triangle := dt }
  obtain ⟨h1, h2, h3, h4⟩ := completion_hyps (Y := X) hB hC hexQ hU
  exact ⟨UniformSpace.Completion X, inferInstance, inferInstance, (↑),
    fun a b => UniformSpace.Completion.dist_eq a b, UniformSpace.Completion.denseRange_coe,
    h1, h2, h3, h4, hasMid_completion (Y := X) hB hC hexQ hU,
    quad_completion (Y := X) hB hC hexQ hU⟩

/-! ### 9.4 実体：`ℝ^n` の有理点 -/

section RatPts

/-- `ℝ^n` の有理点（座標がすべて有理数）の集合。 -/
def ratPts (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, ∃ q : ℚ, (q : ℝ) = x i}

/-- 実体：有理点の空間は (B)(C)・有理数の比の区間点の存在・`UniformBetween` を満たす。 -/
theorem ratPts_hyps (n : ℕ) :
    Busemann (dist : ratPts n → ratPts n → ℝ) ∧ Crossing (dist : ratPts n → ratPts n → ℝ) ∧
      (∀ (a b : ratPts n) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b) ∧
      UniformBetween (dist : ratPts n → ratPts n → ℝ) := by
  refine ⟨busemann_comp Subtype.val busemann_of_strictConvex,
    crossing_comp Subtype.val crossing_of_inner, ?_,
    uniformBetween_comp Subtype.val uniformBetween_of_inner⟩
  intro a b t h0 h1
  refine ⟨⟨AffineMap.lineMap a.1 b.1 (t : ℝ), fun i => ?_⟩,
    isBetween_lineMap a.1 b.1 (by exact_mod_cast h0) (by exact_mod_cast h1)⟩
  obtain ⟨x, hx⟩ := a.2 i
  obtain ⟨y, hy⟩ := b.2 i
  refine ⟨(1 - t) * x + t * y, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  simp [hx, hy]

/-- 有理点の空間は完備でない（`n ≥ 1`）。 -/
theorem ratPts_not_complete (n : ℕ) : ¬ CompleteSpace (ratPts (n + 1)) := by
  intro h
  have hcl : IsClosed (ratPts (n + 1)) := (completeSpace_coe_iff_isComplete.1 h).isClosed
  have hc : Continuous fun r : ℝ => r • (WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℝ (Fin (n + 1))) :=
    by fun_prop
  have hq : ∀ q : ℚ, (q : ℝ) • (WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
      ratPts (n + 1) := fun q i => ⟨q, by simp⟩
  have := Rat.denseRange_cast.induction_on (p := fun r : ℝ =>
    r • (WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈ ratPts (n + 1)) (√2)
    (hcl.preimage hc) hq
  obtain ⟨q, hq'⟩ := this 0
  exact irrational_sqrt_two ⟨q, by simpa using hq'⟩

/-- 有理点の空間には、無理数の比の区間点を持たない 2 点がある（`n ≥ 1`）。
`squared_midpoint` の「すべての実数の比」の仮定は満たされず、有理数の比の版が要る。 -/
theorem ratPts_no_irrational (n : ℕ) {t : ℝ} (ht : Irrational t) :
    ∃ a b : ratPts (n + 1), ¬ ∃ p, IsBetween dist t p a b := by
  refine ⟨⟨0, fun i => ⟨0, by simp⟩⟩, ⟨WithLp.toLp 2 fun _ => 1, fun i => ⟨1, by simp⟩⟩, ?_⟩
  rintro ⟨p, hp⟩
  have h : p.1 = _ := isBetween_eq_lineMap (E := EuclideanSpace ℝ (Fin (n + 1))) hp
  obtain ⟨q, hq⟩ := p.2 0
  rw [h, AffineMap.lineMap_apply_module] at hq
  exact ht ⟨q, by simpa using hq⟩

/-- 有理点の空間は完備でないまま `HasMid`。 -/
theorem ratPts_hasMid (n : ℕ) : HasMid (ratPts n) :=
  have h := ratPts_hyps n
  hasMid_of_dense_between h.1 h.2.1 h.2.2.1 h.2.2.2

/-- 実体（擬距離）：有理点を 2 つずつに複製した `ratPts n × Bool`（複製どうしの距離は 0）も、
4 つの条件を満たす。 -/
theorem ratPts_double_hyps (n : ℕ) :
    let d : ratPts n × Bool → ratPts n × Bool → ℝ := fun a b => dist a.1 b.1
    (∀ x, d (x, true) (x, false) = 0) ∧ Busemann d ∧ Crossing d ∧
      (∀ (a b : ratPts n × Bool) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween d (t : ℝ) p a b) ∧
      UniformBetween d := by
  have h := ratPts_hyps n
  refine ⟨fun x => dist_self x, busemann_comp Prod.fst h.1, crossing_comp Prod.fst h.2.1, ?_,
    uniformBetween_comp Prod.fst h.2.2.2⟩
  intro a b t h0 h1
  obtain ⟨p, hp⟩ := h.2.2.1 a.1 b.1 t h0 h1
  exact ⟨(p, true), hp⟩

end RatPts

end Completion


/-! # 写し（元：TowerMetric.lean の本体全部）。部分名前空間 `Tw` に入れた。 -/

namespace Tw


open Filter Topology
open scoped RealInnerProductSpace

/-! ## 0. 距離の述語（CurvatureMetric.lean の写し） -/

section Defs

variable {X : Type*}

/-- 写し（CurvatureMetric.IsBetween）：`p` は `a` から `b` への比 `t` の区間点。 -/
def IsBetween (d : X → X → ℝ) (t : ℝ) (p a b : X) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ d a p = t * d a b ∧ d p b = (1 - t) * d a b

/-- 写し（CurvatureMetric.Busemann）：(B) 式。 -/
def Busemann (d : X → X → ℝ) : Prop :=
  ∀ (a b c e p q : X) (t : ℝ), IsBetween d t p a b → IsBetween d t q c e →
    d p q ≤ (1 - t) * d a c + t * d b e

/-- 写し（CurvatureMetric.Crossing）：(C) 交差の 8 点不等式。 -/
def Crossing (d : X → X → ℝ) : Prop :=
  ∀ (Xp Xm Yp Ym p q p' q' : X) (t u δ : ℝ), 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    t * d Xp Xm + u * d Yp Ym ≤
      max (t * (d Xp p + d Xm q) + u * (d Yp p + d Ym q) + √(t ^ 2 + u ^ 2 + δ) * d p q)
          (t * (d Xp p' + d Xm q') + u * (d Ym p' + d Yp q') + √(t ^ 2 + u ^ 2 - δ) * d p' q')

/-- 写し（CurvatureMetric.UniformBetween）：区間点のほぼ一意性（一様版）。原典に無い条件。 -/
def UniformBetween (d : X → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (R t : ℝ) (a b p q : X), d a b ≤ R → IsBetween d t p a b →
    d a q ≤ t * d a b + η * R → d q b ≤ (1 - t) * d a b + η * R → d p q ≤ ε * R

end Defs

/-! ## 1. 系 -/

/-- 系：有限の者の型 `J` の上の値段 `Obj J` と、その擬距離・延長・区間点の延長の存在。
三角不等式は者が相異なる場合だけを要求する（テンソルの側の `d_triangle` の形）。一般の場合は
`dist_self`・`dist_nonneg` から出る（`Sys.triangle`）。`x = y` の場合の区間点は要求しない
（塔の側で `x` 自身を区間点にする）。 -/
structure Sys : Type 1 where
  /-- 者の型 `J` の上の値段。 -/
  Obj : (J : Type) → [Fintype J] → [DecidableEq J] → Type
  /-- 値段の擬距離。 -/
  dist : ∀ {J : Type} [Fintype J] [DecidableEq J], Obj J → J → J → ℝ
  dist_self : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) (a : J), dist P a a = 0
  dist_comm : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) (a b : J),
    dist P a b = dist P b a
  dist_nonneg : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) (a b : J), 0 ≤ dist P a b
  dist_triangle : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) {a b c : J},
    a ≠ b → b ≠ c → a ≠ c → dist P a c ≤ dist P a b + dist P b c
  /-- 延長：`P'` は `P` に者 `none` を 1 人足したもの。 -/
  Ext : ∀ {J : Type} [Fintype J] [DecidableEq J], Obj (Option J) → Obj J → Prop
  ext_dist : ∀ {J : Type} [Fintype J] [DecidableEq J] {P' : Obj (Option J)} {P : Obj J},
    Ext P' P → ∀ a b : J, dist P' (some a) (some b) = dist P a b
  exists_ext : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J), ∃ P' : Obj (Option J), Ext P' P
  between : ∀ {J : Type} [Fintype J] [DecidableEq J] (P : Obj J) {x y : J}, x ≠ y →
    ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∃ P' : Obj (Option J), Ext P' P ∧
      dist P' (some x) none = t * dist P x y ∧ dist P' none (some y) = (1 - t) * dist P x y

namespace Sys

variable (S : Sys)

/-- 一般の三角不等式（者の重なりを許す）。 -/
theorem triangle {J : Type} [Fintype J] [DecidableEq J] (P : S.Obj J) (a b c : J) :
    S.dist P a c ≤ S.dist P a b + S.dist P b c := by
  by_cases hab : a = b
  · subst hab; rw [S.dist_self]; linarith
  by_cases hbc : b = c
  · subst hbc; rw [S.dist_self]; linarith
  by_cases hac : a = c
  · subst hac; rw [S.dist_self]
    exact add_nonneg (S.dist_nonneg P _ _) (S.dist_nonneg P _ _)
  exact S.dist_triangle P hab hbc hac

/-- 系の全ての値段の距離が `Busemann`。 -/
def AllBusemann : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (P : S.Obj J), Busemann (S.dist P)

/-- 系の全ての値段の距離が `Crossing`。 -/
def AllCrossing : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (P : S.Obj J), Crossing (S.dist P)

/-- `UniformBetween` の一様版：`η` は `ε` だけで決まり、者の型 `J` にも値段 `P` にも依らない。 -/
def AllUniformBetween : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (P : S.Obj J)
    (R t : ℝ) (a b p q : J), S.dist P a b ≤ R → IsBetween (S.dist P) t p a b →
    S.dist P a q ≤ t * S.dist P a b + η * R → S.dist P q b ≤ (1 - t) * S.dist P a b + η * R →
    S.dist P p q ≤ ε * R

end Sys

/-! ## 2. 塔の者の型 -/

section Iter

variable (J₀ : Type) [Fintype J₀] [DecidableEq J₀]

/-- 段 `n` の者の型 `Option^n J₀`。 -/
def Iter : ℕ → Type
  | 0 => J₀
  | n + 1 => Option (Iter n)

instance iterFintype : (n : ℕ) → Fintype (Iter J₀ n)
  | 0 => inferInstanceAs (Fintype J₀)
  | n + 1 => letI := iterFintype n; inferInstanceAs (Fintype (Option (Iter J₀ n)))

instance iterDecEq : (n : ℕ) → DecidableEq (Iter J₀ n)
  | 0 => inferInstanceAs (DecidableEq J₀)
  | n + 1 => letI := iterDecEq n; inferInstanceAs (DecidableEq (Option (Iter J₀ n)))

variable {J₀}

/-- 古い者を 1 つ上の段へ（`some`）。 -/
def up {n : ℕ} (a : Iter J₀ n) : Iter J₀ (n + 1) := some a

/-- 段 `n+1` で足した者（`none`）。 -/
def newPt (n : ℕ) : Iter J₀ (n + 1) := none

omit [Fintype J₀] [DecidableEq J₀] in
theorem up_injective {n : ℕ} : Function.Injective (up : Iter J₀ n → Iter J₀ (n + 1)) :=
  Option.some_injective _

/-- 点の生まれる段：`inl j` は 0、`inr n` は `n+1`。 -/
def birth : J₀ ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr n => n + 1

/-- 点 `x` の段 `N` での代表（生まれる前は `none`）。 -/
def rep (x : J₀ ⊕ ℕ) : (N : ℕ) → Option (Iter J₀ N)
  | 0 => Sum.elim (fun j => some j) (fun _ => none) x
  | N + 1 => (rep x N).elim (if x = .inr N then some (newPt N) else none) (fun a => some (up a))

omit [Fintype J₀] in
theorem rep_succ_of_some {x : J₀ ⊕ ℕ} {N : ℕ} {a : Iter J₀ N} (h : rep x N = some a) :
    rep x (N + 1) = some (up a) := by
  show (rep x N).elim _ _ = _
  rw [h]; rfl

omit [Fintype J₀] in
theorem rep_none_of_lt {x : J₀ ⊕ ℕ} : ∀ {N : ℕ}, N < birth x → rep x N = none
  | 0, h => by
    cases x with
    | inl j => simp [birth] at h
    | inr n => rfl
  | N + 1, h => by
    have h' : rep x N = none := rep_none_of_lt (by omega)
    show (rep x N).elim _ _ = _
    rw [h']
    have hx : x ≠ .inr N := by
      rintro rfl; simp [birth] at h
    simp [Option.elim, hx]

omit [Fintype J₀] in
theorem rep_new (n : ℕ) : rep (J₀ := J₀) (.inr n) (n + 1) = some (newPt n) := by
  show (rep (.inr n) n).elim _ _ = _
  rw [rep_none_of_lt (by simp [birth])]
  simp [Option.elim]

omit [Fintype J₀] in
theorem rep_isSome {x : J₀ ⊕ ℕ} : ∀ {N : ℕ}, birth x ≤ N → ∃ a, rep x N = some a
  | 0, h => by
    cases x with
    | inl j => exact ⟨j, rfl⟩
    | inr n => simp [birth] at h
  | N + 1, h => by
    rcases Nat.lt_or_ge N (birth x) with hl | hl
    · have hb : birth x = N + 1 := by omega
      cases x with
      | inl j => simp [birth] at hb
      | inr n =>
        simp only [birth, Nat.add_right_cancel_iff] at hb
        subst hb
        exact ⟨_, rep_new n⟩
    · obtain ⟨a, ha⟩ := rep_isSome hl
      exact ⟨_, rep_succ_of_some ha⟩

/-- 課題の型：`(x, y, t)`。 -/
abbrev TaskT (J₀ : Type) := (J₀ ⊕ ℕ) × (J₀ ⊕ ℕ) × ℚ

omit [DecidableEq J₀] in
theorem exists_enum : ∃ f : ℕ → TaskT J₀, Function.Surjective f :=
  haveI : Nonempty (TaskT J₀) := ⟨(.inr 0, .inr 0, 0)⟩
  exists_surjective_nat _

/-- 課題の枚挙（全射、選択公理で選ぶ）。 -/
noncomputable def enum : ℕ → TaskT J₀ := Classical.choose (exists_enum (J₀ := J₀))

omit [DecidableEq J₀] in
theorem enum_surjective : Function.Surjective (enum (J₀ := J₀)) :=
  Classical.choose_spec (exists_enum (J₀ := J₀))

/-- 段 `n` でこなす課題：番号 `(Nat.unpair n).2` の課題。 -/
noncomputable def task (n : ℕ) : TaskT J₀ := enum (Nat.unpair n).2

end Iter

/-! ## 3. 塔 -/

section Tower

variable (S : Sys) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]

/-- 段 `n` から段 `n+1` への良い延長：延長であり、課題 `task n = (x, y, t)` の `x, y` が段 `n` に
相異なる代表 `a, b` を持ち `0 ≤ t ≤ 1` なら、新しい者は `a, b` を比 `t` で分ける。 -/
def Good (n : ℕ) (Q : S.Obj (Iter J₀ n)) (Q' : S.Obj (Iter J₀ (n + 1))) : Prop :=
  S.Ext (J := Iter J₀ n) Q' Q ∧ ∀ a b : Iter J₀ n, rep (task n).1 n = some a →
    rep (task n).2.1 n = some b → a ≠ b → (0 : ℝ) ≤ (task (J₀ := J₀) n).2.2 →
    ((task (J₀ := J₀) n).2.2 : ℝ) ≤ 1 →
    S.dist Q' (up a) (newPt n) = (task (J₀ := J₀) n).2.2 * S.dist Q a b ∧
    S.dist Q' (newPt n) (up b) = (1 - (task (J₀ := J₀) n).2.2) * S.dist Q a b

theorem exists_good (n : ℕ) (Q : S.Obj (Iter J₀ n)) : ∃ Q', Good S n Q Q' := by
  by_cases h : ∃ a b : Iter J₀ n, rep (task n).1 n = some a ∧ rep (task n).2.1 n = some b ∧ a ≠ b ∧
      (0 : ℝ) ≤ (task (J₀ := J₀) n).2.2 ∧ ((task (J₀ := J₀) n).2.2 : ℝ) ≤ 1
  · obtain ⟨a, b, ha, hb, hab, h0, h1⟩ := h
    obtain ⟨P', hP', e1, e2⟩ := S.between (J := Iter J₀ n) Q hab h0 h1
    refine ⟨P', hP', fun a' b' ha' hb' _ _ _ => ?_⟩
    have : a' = a := Option.some_injective _ (ha'.symm.trans ha)
    subst this
    have : b' = b := Option.some_injective _ (hb'.symm.trans hb)
    subst this
    exact ⟨e1, e2⟩
  · obtain ⟨P', hP'⟩ := S.exists_ext (J := Iter J₀ n) Q
    exact ⟨P', hP', fun a b ha hb hab h0 h1 => absurd ⟨a, b, ha, hb, hab, h0, h1⟩ h⟩

/-- 塔：段 0 は与えられた `P₀`、段 `n+1` は段 `n` の良い延長（選択公理で選ぶ）。 -/
noncomputable def tower (P₀ : S.Obj J₀) : (n : ℕ) → S.Obj (Iter J₀ n)
  | 0 => P₀
  | n + 1 => Classical.choose (exists_good S n (tower P₀ n))

variable (P₀ : S.Obj J₀)

theorem tower_good (n : ℕ) : Good S n (tower S P₀ n) (tower S P₀ (n + 1)) :=
  Classical.choose_spec (exists_good S n (tower S P₀ n))

theorem tower_ext (n : ℕ) : S.Ext (J := Iter J₀ n) (tower S P₀ (n + 1)) (tower S P₀ n) :=
  (tower_good S P₀ n).1

theorem tower_dist_up (n : ℕ) (a b : Iter J₀ n) :
    S.dist (tower S P₀ (n + 1)) (up a) (up b) = S.dist (tower S P₀ n) a b :=
  S.ext_dist (tower_ext S P₀ n) a b

/-- 段 `N` での距離（どちらかが生まれていなければ 0）。 -/
noncomputable def distAt (N : ℕ) (x y : J₀ ⊕ ℕ) : ℝ :=
  match rep x N, rep y N with
  | some a, some b => S.dist (tower S P₀ N) a b
  | _, _ => 0

theorem distAt_of {N : ℕ} {x y : J₀ ⊕ ℕ} {a b : Iter J₀ N} (ha : rep x N = some a)
    (hb : rep y N = some b) : distAt S P₀ N x y = S.dist (tower S P₀ N) a b := by
  unfold distAt; rw [ha, hb]

theorem distAt_succ {N : ℕ} {x y : J₀ ⊕ ℕ} (hx : birth x ≤ N) (hy : birth y ≤ N) :
    distAt S P₀ (N + 1) x y = distAt S P₀ N x y := by
  obtain ⟨a, ha⟩ := rep_isSome hx
  obtain ⟨b, hb⟩ := rep_isSome hy
  rw [distAt_of S P₀ (rep_succ_of_some ha) (rep_succ_of_some hb), distAt_of S P₀ ha hb,
    tower_dist_up]

/-- 段に依らない：両点が生まれた段 `M` より上の段 `N` での距離は段 `M` での距離。 -/
theorem distAt_stable {M N : ℕ} {x y : J₀ ⊕ ℕ} (hx : birth x ≤ M) (hy : birth y ≤ M) (h : M ≤ N) :
    distAt S P₀ N x y = distAt S P₀ M x y := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hMN ih => rw [distAt_succ S P₀ (hx.trans hMN) (hy.trans hMN), ih]

/-- 合併の点の型（`J₀ ⊕ ℕ` の別名。距離の入れ物）。 -/
def Tower (S : Sys) {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (_P₀ : S.Obj J₀) : Type := J₀ ⊕ ℕ

instance : DecidableEq (Tower S P₀) := inferInstanceAs (DecidableEq (J₀ ⊕ ℕ))

instance : Countable (Tower S P₀) := inferInstanceAs (Countable (J₀ ⊕ ℕ))

/-- 合併の擬距離：両点が生まれた最初の段での距離。 -/
noncomputable def tdist (x y : J₀ ⊕ ℕ) : ℝ := distAt S P₀ (max (birth x) (birth y)) x y

theorem tdist_eq {N : ℕ} {x y : J₀ ⊕ ℕ} {a b : Iter J₀ N} (hx : birth x ≤ N) (hy : birth y ≤ N)
    (ha : rep x N = some a) (hb : rep y N = some b) :
    tdist S P₀ x y = S.dist (tower S P₀ N) a b := by
  unfold tdist
  rw [← distAt_stable S P₀ (le_max_left _ _) (le_max_right _ _) (max_le hx hy), distAt_of S P₀ ha hb]

noncomputable instance : PseudoMetricSpace (Tower S P₀) where
  dist := tdist S P₀
  dist_self x := by
    obtain ⟨a, ha⟩ := rep_isSome (le_refl (birth x))
    rw [tdist_eq S P₀ le_rfl le_rfl ha ha, S.dist_self]
  dist_comm x y := by
    obtain ⟨a, ha⟩ := rep_isSome (le_max_left (birth x) (birth y))
    obtain ⟨b, hb⟩ := rep_isSome (le_max_right (birth x) (birth y))
    rw [tdist_eq S P₀ (le_max_left _ _) (le_max_right _ _) ha hb,
      tdist_eq S P₀ (le_max_right _ _) (le_max_left _ _) hb ha, S.dist_comm]
  dist_triangle x y z := by
    have h1 : birth x ≤ birth x + birth y + birth z := by omega
    have h2 : birth y ≤ birth x + birth y + birth z := by omega
    have h3 : birth z ≤ birth x + birth y + birth z := by omega
    obtain ⟨a, ha⟩ := rep_isSome h1
    obtain ⟨b, hb⟩ := rep_isSome h2
    obtain ⟨c, hc⟩ := rep_isSome h3
    rw [tdist_eq S P₀ h1 h3 ha hc, tdist_eq S P₀ h1 h2 ha hb, tdist_eq S P₀ h2 h3 hb hc]
    exact S.triangle _ a b c

theorem dist_tower_eq {N : ℕ} {x y : Tower S P₀} {a b : Iter J₀ N} (hx : birth x ≤ N)
    (hy : birth y ≤ N) (ha : rep x N = some a) (hb : rep y N = some b) :
    dist x y = S.dist (tower S P₀ N) a b :=
  tdist_eq S P₀ hx hy ha hb

/-- 段 0 の者の埋め込み `inl` は距離を保つ。 -/
theorem dist_inl (a b : J₀) :
    dist (show Tower S P₀ from .inl a) (show Tower S P₀ from .inl b) = S.dist P₀ a b :=
  dist_tower_eq S P₀ (N := 0) le_rfl le_rfl rfl rfl

/-- **有限部分集合は 1 つの段に入る**：合併の任意の有限部分集合 `s` に段 `N` と写像
`f : Tower → Iter J₀ N` が在り、`s` の上で距離が一致する。 -/
theorem exists_level (s : Finset (Tower S P₀)) :
    ∃ (N : ℕ) (f : Tower S P₀ → Iter J₀ N),
      ∀ x ∈ s, ∀ y ∈ s, dist x y = S.dist (tower S P₀ N) (f x) (f y) := by
  set M := s.sup birth
  refine ⟨M + 1, fun x => (rep x (M + 1)).getD (newPt M), ?_⟩
  have key : ∀ x ∈ s, birth x ≤ M + 1 ∧ rep x (M + 1) = some ((rep x (M + 1)).getD (newPt M)) := by
    intro x hx
    have hb : birth x ≤ M + 1 := (Finset.le_sup (f := birth) hx).trans (Nat.le_succ _)
    obtain ⟨a, ha⟩ := rep_isSome hb
    exact ⟨hb, by rw [ha]; rfl⟩
  intro x hx y hy
  exact dist_tower_eq S P₀ (key x hx).1 (key y hy).1 (key x hx).2 (key y hy).2

/-! ### 飽和性 -/

/-- **飽和性**：合併の任意の 2 点 `x, y` と有理数の比 `t ∈ [0,1]` に、区間点が合併の中に在る
（`x, y` が同じ代表を持つ場合・距離 0 の場合も含む）。 -/
theorem saturated (x y : Tower S P₀) (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ p : Tower S P₀, IsBetween dist (t : ℝ) p x y := by
  obtain ⟨m, hm⟩ := enum_surjective (J₀ := J₀) (x, y, t)
  set k := max (birth x) (birth y)
  set n := Nat.pair k m
  have hkn : k ≤ n := Nat.left_le_pair k m
  have hx : birth x ≤ n := (le_max_left _ _).trans hkn
  have hy : birth y ≤ n := (le_max_right _ _).trans hkn
  have htask : task (J₀ := J₀) n = (x, y, t) := by
    show enum (Nat.unpair n).2 = _
    rw [Nat.unpair_pair]; exact hm
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have h1' : (t : ℝ) ≤ 1 := by exact_mod_cast h1
  obtain ⟨a, ha⟩ := rep_isSome hx
  obtain ⟨b, hb⟩ := rep_isSome hy
  have hxy : dist x y = S.dist (tower S P₀ n) a b := dist_tower_eq S P₀ hx hy ha hb
  by_cases hab : a = b
  · subst hab
    refine ⟨x, h0', h1', ?_, ?_⟩
    · rw [dist_self, hxy, S.dist_self, mul_zero]
    · rw [hxy, S.dist_self, mul_zero]
  · have hg := (tower_good S P₀ n).2 a b (by rw [htask]; exact ha) (by rw [htask]; exact hb) hab
      (by rw [htask]; exact h0') (by rw [htask]; exact h1')
    rw [htask] at hg
    refine ⟨show Tower S P₀ from .inr n, h0', h1', ?_, ?_⟩
    · rw [dist_tower_eq S P₀ (N := n + 1) (hx.trans (Nat.le_succ _)) le_rfl
        (rep_succ_of_some ha) (rep_new n), hg.1, hxy]
    · rw [dist_tower_eq S P₀ (N := n + 1) le_rfl (hy.trans (Nat.le_succ _))
        (rep_new n) (rep_succ_of_some hb), hg.2, hxy]

/-! ### 有限の性質の持ち上げ -/

/-- 系の全ての値段が `Busemann` なら、合併も `Busemann`。 -/
theorem busemann_tower (hB : S.AllBusemann) : Busemann (dist : Tower S P₀ → Tower S P₀ → ℝ) := by
  intro a b c e p q t hp hq
  obtain ⟨N, f, hf⟩ := exists_level S P₀ {a, b, c, e, p, q}
  simp (disch := simp) only [IsBetween, hf] at hp hq ⊢
  exact hB _ (tower S P₀ N) (f a) (f b) (f c) (f e) (f p) (f q) t hp hq

/-- 系の全ての値段が `Crossing` なら、合併も `Crossing`。 -/
theorem crossing_tower (hC : S.AllCrossing) : Crossing (dist : Tower S P₀ → Tower S P₀ → ℝ) := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨N, f, hf⟩ := exists_level S P₀ {Xp, Xm, Yp, Ym, p, q, p', q'}
  simp (disch := simp) only [hf]
  exact hC _ (tower S P₀ N) (f Xp) (f Xm) (f Yp) (f Ym) (f p) (f q) (f p') (f q') t u δ ht hu h1 h2

/-- 系が一様な `UniformBetween`（`η` が値段に依らない）を満たすなら、合併も `UniformBetween`。 -/
theorem uniformBetween_tower (hU : S.AllUniformBetween) :
    UniformBetween (dist : Tower S P₀ → Tower S P₀ → ℝ) := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := hU ε hε
  refine ⟨η, hη, ?_⟩
  intro R t a b p q h1 h2 h3 h4
  obtain ⟨N, f, hf⟩ := exists_level S P₀ {a, b, p, q}
  simp (disch := simp) only [IsBetween, hf] at h1 h2 h3 h4 ⊢
  exact h _ (tower S P₀ N) R t (f a) (f b) (f p) (f q) h1 h2 h3 h4

/-! ### 距離空間（距離 0 の点を同一視した商） -/

/-- 商 `SeparationQuotient (Tower S P₀)` は距離空間（Mathlib の既存の instance）。 -/
noncomputable example : MetricSpace (SeparationQuotient (Tower S P₀)) := inferInstance

/-- 商でも飽和性。 -/
theorem saturated_quot (x y : SeparationQuotient (Tower S P₀)) (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ p : SeparationQuotient (Tower S P₀), IsBetween dist (t : ℝ) p x y := by
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  obtain ⟨p, hp⟩ := saturated S P₀ x y t h0 h1
  refine ⟨SeparationQuotient.mk p, ?_⟩
  simpa only [IsBetween, SeparationQuotient.dist_mk] using hp

theorem busemann_quot (hB : S.AllBusemann) :
    Busemann (dist : SeparationQuotient (Tower S P₀) → SeparationQuotient (Tower S P₀) → ℝ) := by
  intro a b c e p q t hp hq
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk c
  obtain ⟨e, rfl⟩ := SeparationQuotient.surjective_mk e
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
  simp only [IsBetween, SeparationQuotient.dist_mk] at hp hq ⊢
  exact busemann_tower S P₀ hB a b c e p q t hp hq

theorem crossing_quot (hC : S.AllCrossing) :
    Crossing (dist : SeparationQuotient (Tower S P₀) → SeparationQuotient (Tower S P₀) → ℝ) := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨Xp, rfl⟩ := SeparationQuotient.surjective_mk Xp
  obtain ⟨Xm, rfl⟩ := SeparationQuotient.surjective_mk Xm
  obtain ⟨Yp, rfl⟩ := SeparationQuotient.surjective_mk Yp
  obtain ⟨Ym, rfl⟩ := SeparationQuotient.surjective_mk Ym
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨p', rfl⟩ := SeparationQuotient.surjective_mk p'
  obtain ⟨q', rfl⟩ := SeparationQuotient.surjective_mk q'
  simp only [SeparationQuotient.dist_mk]
  exact crossing_tower S P₀ hC Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2

theorem uniformBetween_quot (hU : S.AllUniformBetween) :
    UniformBetween (dist : SeparationQuotient (Tower S P₀) → SeparationQuotient (Tower S P₀) → ℝ) := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := uniformBetween_tower S P₀ hU ε hε
  refine ⟨η, hη, ?_⟩
  intro R t a b p q h1 h2 h3 h4
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
  simp only [IsBetween, SeparationQuotient.dist_mk] at h1 h2 h3 h4 ⊢
  exact h R t a b p q h1 h2 h3 h4

end Tower

/-! ## 4. 実体：Euclid の空間の有限の点の配置の系 -/

section Euclid

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem isBetween_eq_lineMap {t : ℝ} {p a b : F} (h : IsBetween dist t p a b) :
    p = AffineMap.lineMap a b t :=
  eq_lineMap_of_dist_eq_mul_of_dist_eq_mul h.2.2.1 h.2.2.2

theorem busemann_inner : Busemann (dist : F → F → ℝ) := by
  intro a b c e p q t hp hq
  rw [isBetween_eq_lineMap hp, isBetween_eq_lineMap hq, AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have : (1 - t) • a + t • b - ((1 - t) • c + t • e) = (1 - t) • (a - c) + t • (b - e) := by
    simp only [smul_sub]; abel
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hp.2.1]), Real.norm_of_nonneg hp.1]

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

theorem crossing_inner : Crossing (dist : F → F → ℝ) := by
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

theorem uniformBetween_inner : UniformBetween (dist : F → F → ℝ) := by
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
  have id1 : dist p q ^ 2 =
      (1 - t) * dist a q ^ 2 + t * dist q b ^ 2 - t * (1 - t) * dist a b ^ 2 := by
    have conv : ∀ v w : F, ‖(1 - t) • v + t • w‖ ^ 2 =
        (1 - t) * ‖v‖ ^ 2 + t * ‖w‖ ^ 2 - t * (1 - t) * ‖v - w‖ ^ 2 := by
      intro v w
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have h := conv (a - q) (b - q)
    rw [show (1 - t) • (a - q) + t • (b - q) = (1 - t) • a + t • b - q by module,
      show a - q - (b - q) = a - b by abel] at h
    rw [isBetween_eq_lineMap hp, AffineMap.lineMap_apply_module, dist_comm q b, dist_eq_norm,
      dist_eq_norm, dist_eq_norm, dist_eq_norm, h]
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
  rw [mul_pow, id1]
  nlinarith

/-- 実体：`EuclideanSpace ℝ (Fin k)` の中の有限個の点の配置の系。値段は配置 `J → ℝ^k`、
延長は 1 点を足すこと（古い点はそのまま）、区間点の延長は線分の上の点 `lineMap`。 -/
noncomputable def euclidSys (k : ℕ) : Sys where
  Obj J _ _ := J → EuclideanSpace ℝ (Fin k)
  dist P a b := dist (P a) (P b)
  dist_self P a := dist_self _
  dist_comm P a b := dist_comm _ _
  dist_nonneg P a b := dist_nonneg
  dist_triangle P a b c _ _ _ := dist_triangle _ _ _
  Ext P' P := ∀ a, P' (some a) = P a
  ext_dist h a b := by simp only [h]
  exists_ext P := ⟨fun o => o.elim 0 P, fun _ => rfl⟩
  between P x y _ t h0 h1 := ⟨fun o => o.elim (AffineMap.lineMap (P x) (P y) t) P, fun _ => rfl,
    by simp only [Option.elim]; rw [dist_left_lineMap, Real.norm_of_nonneg h0],
    by simp only [Option.elim]; rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]⟩

theorem euclidSys_busemann (k : ℕ) : (euclidSys k).AllBusemann :=
  fun _ _ _ P a b c e p q t hp hq => busemann_inner (P a) (P b) (P c) (P e) (P p) (P q) t hp hq

theorem euclidSys_crossing (k : ℕ) : (euclidSys k).AllCrossing :=
  fun _ _ _ P Xp Xm Yp Ym p q p' q' => crossing_inner (P Xp) (P Xm) (P Yp) (P Ym) (P p) (P q)
    (P p') (P q')

theorem euclidSys_uniformBetween (k : ℕ) : (euclidSys k).AllUniformBetween := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := uniformBetween_inner (F := EuclideanSpace ℝ (Fin k)) ε hε
  exact ⟨η, hη, fun _ _ _ P R t a b p q => h R t (P a) (P b) (P p) (P q)⟩

variable {k : ℕ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (P₀ : J₀ → EuclideanSpace ℝ (Fin k))

/-- Euclid の系の塔の合併の点の、ℝ^k の中の位置（生まれた段での位置）。 -/
noncomputable def place (x : Tower (euclidSys k) P₀) : EuclideanSpace ℝ (Fin k) :=
  ((rep x (birth x)).map (tower (euclidSys k) P₀ (birth x))).getD 0

theorem place_eq (x : Tower (euclidSys k) P₀) {N : ℕ} (hN : birth x ≤ N) :
    ∀ {a : Iter J₀ N}, rep x N = some a → tower (euclidSys k) P₀ N a = place P₀ x := by
  induction N, hN using Nat.le_induction with
  | base => intro a ha; simp only [place, ha, Option.map_some, Option.getD_some]
  | succ N hN ih =>
    intro a ha
    obtain ⟨a0, ha0⟩ := rep_isSome hN
    rw [rep_succ_of_some ha0] at ha
    cases Option.some_injective _ ha
    rw [← ih ha0]
    exact tower_ext (euclidSys k) P₀ N a0

/-- **合併は ℝ^k の可算部分集合に等長**：位置の写像 `place` は距離を保ち、像は可算。 -/
theorem euclid_tower_isometric :
    (∀ x y : Tower (euclidSys k) P₀, dist x y = dist (place P₀ x) (place P₀ y)) ∧
      (Set.range (place P₀)).Countable := by
  refine ⟨fun x y => ?_, Set.countable_range _⟩
  obtain ⟨a, ha⟩ := rep_isSome (le_max_left (birth x) (birth y))
  obtain ⟨b, hb⟩ := rep_isSome (le_max_right (birth x) (birth y))
  rw [dist_tower_eq (euclidSys k) P₀ (le_max_left _ _) (le_max_right _ _) ha hb,
    ← place_eq P₀ x (le_max_left _ _) ha, ← place_eq P₀ y (le_max_right _ _) hb]
  rfl

/-- まとめ（空でないこと）：Euclid の系の塔の合併は、段 0 の配置を等長に含み、有理数の比で飽和し、
`Busemann`・`Crossing`・`UniformBetween` を満たし、ℝ^k の可算部分集合に等長。 -/
theorem euclid_tower_summary :
    (∀ a b : J₀, dist (show Tower (euclidSys k) P₀ from .inl a) (show Tower (euclidSys k) P₀ from .inl b) =
        dist (P₀ a) (P₀ b)) ∧
    (∀ (x y : Tower (euclidSys k) P₀) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p x y) ∧
    Busemann (dist : Tower (euclidSys k) P₀ → _ → ℝ) ∧
    Crossing (dist : Tower (euclidSys k) P₀ → _ → ℝ) ∧
    UniformBetween (dist : Tower (euclidSys k) P₀ → _ → ℝ) ∧
    (∀ x y : Tower (euclidSys k) P₀, dist x y = dist (place P₀ x) (place P₀ y)) ∧
    (Set.range (place P₀)).Countable :=
  ⟨dist_inl (euclidSys k) P₀, saturated (euclidSys k) P₀,
    busemann_tower (euclidSys k) P₀ (euclidSys_busemann k),
    crossing_tower (euclidSys k) P₀ (euclidSys_crossing k),
    uniformBetween_tower (euclidSys k) P₀ (euclidSys_uniformBetween k),
    (euclid_tower_isometric P₀).1, (euclid_tower_isometric P₀).2⟩

end Euclid


end Tw

/-! # 結び：系の塔の合併と、完備化の中点の条件をつなぐ -/

open Tw in
/-- **系の定理**：系 `S` のすべての値段で (B)・(C)・一様な `UniformBetween` が成り立つなら、
出発点 `P₀` の者を等長に含む完備な距離空間 `M` で、`HasMid`（どの 2 点にも CN の中点不等式を
満たす点が在る）と四点不等式 `Quad` を満たすものが在る。`M` は延長の塔の合併の完備化。 -/
theorem exists_complete_hasMid_of_sys (S : Tw.Sys) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (P₀ : S.Obj J₀) (hB : S.AllBusemann) (hC : S.AllCrossing) (hU : S.AllUniformBetween) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompleteSpace M) (j : J₀ → M),
      (∀ a b, dist (j a) (j b) = S.dist P₀ a b) ∧ HasMid M ∧ Quad M ∧
      (∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist t p a b) := by
  have h1 : Busemann (dist : Tw.Tower S P₀ → Tw.Tower S P₀ → ℝ) := Tw.busemann_tower S P₀ hB
  have h2 : Crossing (dist : Tw.Tower S P₀ → Tw.Tower S P₀ → ℝ) := Tw.crossing_tower S P₀ hC
  have h3 : UniformBetween (dist : Tw.Tower S P₀ → Tw.Tower S P₀ → ℝ) :=
    Tw.uniformBetween_tower S P₀ hU
  have h4 : ∀ (a b : Tw.Tower S P₀) (t : ℚ), 0 ≤ t → t ≤ 1 → ∃ p, IsBetween dist (t : ℝ) p a b :=
    fun a b t h0 h1' => Tw.saturated S P₀ a b t h0 h1'
  obtain ⟨M, iM, iC, j, hj, -, -, -, hex, -, hmid, hquad⟩ :=
    exists_complete_hasMid (X := Tw.Tower S P₀) dist dist_self dist_comm dist_triangle h1 h2 h4 h3
  exact ⟨M, iM, iC, fun a => j (Sum.inl a), fun a b => by rw [hj]; exact Tw.dist_inl S P₀ a b,
    hmid, hquad, hex⟩

end DIMENTION.SpectralCurvature.Metric


/-!
# TensorAll — TensorGeodesic.lean と CrossingFinal.lean の結合

この検査環境ではファイル間の import ができないので、二つのファイルを 1 つに合わせた。

* 第 1 部：TensorGeodesic.lean（甲）を丸ごと（名前空間だけ `DIMENTION.SpectralCurvature` に変えた）。
* 第 2 部：CrossingFinal.lean（乙）のうち固有の部分（網への制限 `Network`・`Network2`、
  `F_wire_le`・`F_net_le`、`Finite`・`Limit`・`Crossing` の節、部分名前空間 `Fermi` 全部、
  `shiftedCrossingCore_final`・`spectral_crossing`・`crossing_all_of_distinct`・`spectral_crossing_all`）。
  乙の土台の写し（`Tensor`〜`wire_apply`、`d_nonneg`）、`mergePoint` 一式の写し、`d_comm'`・
  `SpectralPoint.d_self`・`mshape_diag_some`・`merge_diag_some_apply`・`mergePoint_d_some`
  （甲の `mergePoint_d_some'`）・`mergePoint_d_none_some`・`exists_separated` は捨て、甲の本物を使う。
* 第 3 部（新規、`section Summary`）：距離の公理のまとめ `spectral_metric_axioms`、延長のまとめ
  `spectral_between`、者の型を `Type` に固定した一様な形 `all_uniformBetween`・`all_busemann`・
  `all_crossing`。

原典に無い限定（備考）は甲・乙の各節の備考のとおり。第 3 部の `all_*` は者の型の宇宙を `Type` に
固定した（`uniform_between` の宇宙 `u` を `0` にした形）。
-/

/-!
# 測地的な延長（TensorExtend.lean と TensorStrassen.lean の結合）

この検査環境ではファイル間の import ができないので、二つのファイルを 1 つに合わせた。

* 第 1 部：TensorExtend.lean（甲）を丸ごと（名前空間だけ `DIMENTION.SpectralCurvature` に変えた）。
  土台の定義（`Tensor`・`Restricts`・`tprod`・`dsum`・`diag`・`wire`・`SpectralPoint`・`d`・`δ`）、
  延長 `embed`・`Extends`、片端の凸性 `oneIndex_wire`、`busemann_wire`、`interval_point_unique`。
* 第 2 部：TensorStrassen.lean（乙）の `Duality`、`TensorSemiring`、`MergeExtend`、
  Strassen 前順序の補題、`ExactExtension`（`exact_extension` まで）。乙の土台の写し `Base` は捨て、
  甲の定義を使う。乙の `Base` にあって甲に無い補題だけを `section BaseExtra` に写した。
  乙の中の写し（元：TensorExtend.lean の `extShape`・`embed`・`Extends`・`tprod_eq_sum`〜`wire_join`・
  `optEquiv`〜`embed_wire_restricts`）は捨て、甲の本物を使う。
* 第 3 部（新規、`section Geodesic`）：`geodesic_extension`・`midpoint_extension`・
  `geodesic_extension_unique`・`geodesic_extension_busemann`・`exists_spectralPoint_half`。

原典にない限定（備考）：新しい者の型を `Option J`（新しい者は `none`）、2 回重ねた延長を
`Option (Option J)` に固定した。そのほかの限定は各定理の docstring と、甲・乙の各節の備考のとおり。
-/


/-!
# テンソルの制限とスペクトル点（prices.tex 1–62 行の形式化）

原典: Euclidean geometry in the asymptotic spectrum of tensors, `prices.tex` 1–62 行。
定義は自分の言葉で書き直したもので、原典の文面は写していない。

* 当事者の集合 `J` は有限、各当事者 `j` の局所次元は `n j`。テンソルは添字の組から係数体 `K` への関数。
* 制限 `Restricts T' T` は、当事者ごとの線形写像（行列）`A j` を局所的に掛けて `T'` が得られること。
* `tprod` はクロネッカー積（各当事者で添字を `finProdFinEquiv` で対にする）、`dsum` はブロック直和。
* `diag K S q` は当事者集合 `S` 上の階数 `q` の GHZ（対角）テンソル。`S` の外の当事者は次元 1。
  `wire K a b q = diag K {a, b} q` は当事者 `a, b` の間の EPR 対。
* `SpectralPoint` は単調・乗法的・加法的で、単位テンソルで 1、零テンソルで 0 をとる実数値関数。
* `d a b = log₂ F(wire a b 2)`、`δ S = log₂ F(diag S 2)`。
* 切断 `C` に沿った平坦化の階数 `cutRank C` はスペクトル点になる（`cutRankPoint`）。

原典にない限定（備考）:
* `dsum` が原典の直和と同じ意味になるのは `J` が空でないとき（原典は当事者 2 人以上）。
  `J` が空だと添字が 1 つしかなく、`dsum T S = T` になる。加法性の証明（`cutRank_dsum`）は
  `C` と補集合がともに空でない切断で行っており、ここから `J` が空でないことが従う。
* `cutRankPoint` は自明でない切断（`C` も補集合も空でない）に限る。自明な切断では
  平坦化が 1 行または 1 列になり、直和で加法的にならない。
* `diag_restricts_*`・`unit_restricts_diag`・`F_diag_ge_one` は `S` が空でないことを仮定する。
* `d_triangle`・`diag_tree`・`wire_join`・`delta_triple_le_tree` は `a, b, c` が相異なることを仮定する。
-/

namespace DIMENTION.SpectralCurvature

set_option linter.unusedSectionVars false

open Finset

/-- 当事者 `j` の局所次元が `n j` のテンソル（添字の組から `K` への関数）。 -/
abbrev Tensor (K : Type*) {J : Type*} (n : J → ℕ) := (∀ j, Fin (n j)) → K

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- 制限 `T' ≤ T`: 当事者ごとの行列 `A j : n' j × n j` を局所的に掛けて `T'` が得られる。 -/
def Restricts {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n) : Prop :=
  ∃ A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K,
    ∀ i', T' i' = ∑ i, (∏ j, A j (i' j) (i j)) * T i

/-- クロネッカー積。当事者ごとに添字 `Fin (n j * m j)` を対 `(Fin (n j), Fin (m j))` に分ける。 -/
def tprod {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) : Tensor K (fun j => n j * m j) :=
  fun i => T (fun j => (finProdFinEquiv.symm (i j)).1) * S (fun j => (finProdFinEquiv.symm (i j)).2)

/-- `S` 上では次元 `q`、`S` の外では次元 1 の形。 -/
def diagShape (S : Finset J) (q : ℕ) : J → ℕ := fun j => if j ∈ S then q else 1

variable (K) in
/-- `S` 上の GHZ テンソル: `S` の当事者の添字の値がすべて等しいとき 1、それ以外は 0。 -/
def diag (S : Finset J) (q : ℕ) : Tensor K (diagShape S q) :=
  fun i => if ∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) = (i k : ℕ) then 1 else 0

variable (K) in
/-- 当事者 `a, b` の間の EPR 対（`diag K {a, b} q`）。 -/
def wire (a b : J) (q : ℕ) : Tensor K (diagShape {a, b} q) := diag K {a, b} q

variable (K) in
/-- 単位テンソル（全当事者の次元 1、値 1）。 -/
def unitT : Tensor K (fun _ : J => 1) := fun _ => 1

theorem restricts_refl {n : J → ℕ} (T : Tensor K n) : Restricts T T := by
  refine ⟨fun j => (1 : Matrix (Fin (n j)) (Fin (n j)) K), fun i' => ?_⟩
  have h : ∀ i : ∀ j, Fin (n j),
      (∏ j, (1 : Matrix (Fin (n j)) (Fin (n j)) K) (i' j) (i j)) = if i' = i then 1 else 0 := by
    intro i
    by_cases hi : i' = i
    · subst hi; simp
    · rw [if_neg hi]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply_ne hj])
  simp [h]

theorem restricts_trans {n'' n' n : J → ℕ} {T'' : Tensor K n''} {T' : Tensor K n'}
    {T : Tensor K n} (h₁ : Restricts T'' T') (h₂ : Restricts T' T) : Restricts T'' T := by
  obtain ⟨B, hB⟩ := h₁
  obtain ⟨A, hA⟩ := h₂
  refine ⟨fun j => B j * A j, fun i'' => ?_⟩
  simp only [Matrix.mul_apply, Fintype.prod_sum, hB, hA, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem contract_of_sum {n' n : J → ℕ} {σ : Type*} (T : Tensor K n) (t : Finset σ)
    (v : σ → ∀ j, Fin (n j) → K) (hT : ∀ i, T i = ∑ s ∈ t, ∏ j, v s j (i j))
    (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K) (i' : ∀ j, Fin (n' j)) :
    ∑ i, (∏ j, A j (i' j) (i j)) * T i = ∑ s ∈ t, ∏ j, ∑ k, A j (i' j) k * v s j k := by
  simp only [hT, Finset.mul_sum, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib]

theorem sum_finProd {N₁ N₂ : ℕ} (f : Fin (N₁ * N₂) → K) :
    ∑ k, f k = ∑ y, ∑ z, f (finProdFinEquiv (y, z)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

theorem sum_fin_one {N : ℕ} (hN : N = 1) (g : Fin N → K) : ∑ k, g k = g ⟨0, by omega⟩ := by
  subst hN; simp

def dker (S : Finset J) (s : ℕ) (j : J) (y : ℕ) : K := if j ∈ S then (if y = s then 1 else 0) else 1

theorem diag_eq_sum {S : Finset J} (hS : S.Nonempty) {q M : ℕ} (hM : q ≤ M)
    (i : ∀ j, Fin (diagShape S q j)) :
    diag K S q i = ∑ s ∈ range M, ∏ j, dker (K := K) S s j (i j) := by
  obtain ⟨j₀, hj₀⟩ := hS
  have hlt : ((i j₀ : ℕ)) < M := by
    have := (i j₀).2; simp only [diagShape, hj₀, if_true] at this; omega
  rw [Finset.sum_eq_single (i j₀ : ℕ)]
  · unfold diag
    split_ifs with h
    · symm; refine Finset.prod_eq_one fun j _ => ?_
      unfold dker
      split_ifs with hj hj'
      · rfl
      · exact absurd (h j hj j₀ hj₀) hj'
      · rfl
    · symm
      push Not at h
      obtain ⟨j, hj, k, hk, hjk⟩ := h
      by_cases hv : (i j : ℕ) = i j₀
      · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        unfold dker; rw [if_pos hk, if_neg]; intro h'; exact hjk (hv.trans h'.symm)
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        unfold dker; rw [if_pos hj, if_neg hv]
  · intro s _ hs
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    unfold dker; rw [if_pos hj₀, if_neg (Ne.symm hs)]
  · intro h; exact absurd (Finset.mem_range.mpr hlt) h

def unitMat (n : J → ℕ) (j : J) : Matrix (Fin 1) (Fin (n j)) K :=
  fun _ k => if (k : ℕ) = 0 then 1 else 0

theorem unit_restricts_diag {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    Restricts (unitT K) (diag K S q) := by
  have hpos : ∀ j, 0 < diagShape S q j := fun j => by unfold diagShape; split_ifs <;> omega
  let i₀ : ∀ j, Fin (diagShape S q j) := fun j => ⟨0, hpos j⟩
  refine ⟨unitMat (diagShape S q), fun i' => ?_⟩
  rw [contract_of_sum (diag K S q) (range q) (fun s j k => dker S s j k) (diag_eq_sum hS le_rfl)]
  have h1 : diag K S q i₀ = 1 := by unfold diag; rw [if_pos]; intro j _ k _; rfl
  rw [diag_eq_sum hS (le_refl q) i₀] at h1
  rw [show unitT K i' = 1 from rfl, ← h1]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single (⟨0, hpos j⟩ : Fin (diagShape S q j))]
  · simp [unitMat, i₀]
  · intro k hk
    have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [unitMat, this]


def subMat (S' : Finset J) (n' n : J → ℕ) (j : J) : Matrix (Fin (n' j)) (Fin (n j)) K :=
  fun x k => if j ∈ S' then (if (x : ℕ) = k then 1 else 0) else 1

theorem diag_restricts_diag {S' S : Finset J} (hsub : S' ⊆ S) (hS' : S'.Nonempty) {q' q : ℕ}
    (hq : q' ≤ q) : Restricts (diag K S' q') (diag K S q) := by
  have hS : S.Nonempty := hS'.mono hsub
  refine ⟨subMat S' (diagShape S' q') (diagShape S q), fun i' => ?_⟩
  rw [contract_of_sum (diag K S q) (range q) (fun s j k => dker S s j k) (diag_eq_sum hS le_rfl),
    diag_eq_sum hS' hq]
  refine Finset.sum_congr rfl fun s hs => Finset.prod_congr rfl fun j _ => ?_
  have hs' : s < q := Finset.mem_range.mp hs
  have hi := (i' j).2
  by_cases hj' : j ∈ S'
  · have hj : j ∈ S := hsub hj'
    have hx : (i' j : ℕ) < diagShape S q j := by
      simp only [diagShape, hj, hj', if_true] at hi ⊢; omega
    rw [Fintype.sum_eq_single (⟨i' j, hx⟩ : Fin (diagShape S q j))]
    · simp [subMat, dker, hj, hj']
    · intro k hk
      have : (i' j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [subMat, hj', this]
  · by_cases hj : j ∈ S
    · have hx : s < diagShape S q j := by simp only [diagShape, hj, if_true]; omega
      rw [Fintype.sum_eq_single (⟨s, hx⟩ : Fin (diagShape S q j))]
      · simp [subMat, dker, hj, hj']
      · intro k hk
        have : (k : ℕ) ≠ s := fun h => hk (Fin.ext h)
        simp [subMat, dker, hj, hj', this]
    · rw [sum_fin_one (by simp [diagShape, hj])]
      simp [subMat, dker, hj, hj']

theorem diag_restricts_sub {S' S : Finset J} (hsub : S' ⊆ S) (hS' : S'.Nonempty) (q : ℕ) :
    Restricts (diag K S' q) (diag K S q) := diag_restricts_diag hsub hS' le_rfl

theorem diag_restricts_le {S : Finset J} (hS : S.Nonempty) {q' q : ℕ} (hq : q' ≤ q) :
    Restricts (diag K S q') (diag K S q) := diag_restricts_diag subset_rfl hS hq

theorem tprod_eq_sum {n m : J → ℕ} {σ τ : Type*} (T : Tensor K n) (S : Tensor K m)
    (t : Finset σ) (t' : Finset τ) (v : σ → ∀ j, Fin (n j) → K) (w : τ → ∀ j, Fin (m j) → K)
    (hT : ∀ i, T i = ∑ s ∈ t, ∏ j, v s j (i j)) (hS : ∀ i, S i = ∑ u ∈ t', ∏ j, w u j (i j))
    (i : ∀ j, Fin (n j * m j)) :
    tprod T S i = ∑ p ∈ t ×ˢ t', ∏ j, (v p.1 j (finProdFinEquiv.symm (i j)).1 *
      w p.2 j (finProdFinEquiv.symm (i j)).2) := by
  unfold tprod
  rw [hT, hS, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tprod_wire_eq_sum (a b c : J) (q : ℕ) (i : ∀ j, Fin (diagShape {a, b} q j * diagShape {b, c} q j)) :
    tprod (wire K a b q) (wire K b c q) i = ∑ p ∈ range q ×ˢ range q,
      ∏ j, (dker (K := K) {a, b} p.1 j (finProdFinEquiv.symm (i j)).1 *
        dker (K := K) {b, c} p.2 j (finProdFinEquiv.symm (i j)).2) :=
  tprod_eq_sum _ _ _ _ (fun s j k => dker {a, b} s j k) (fun s j k => dker {b, c} s j k)
    (diag_eq_sum ⟨a, by simp⟩ le_rfl) (diag_eq_sum ⟨b, by simp⟩ le_rfl) i

def joinKer (a b c : J) (keep : Bool) (j : J) (x y z : ℕ) : K :=
  if j = a then (if x = y then 1 else 0)
  else if j = b then (if keep then (if x = y then 1 else 0) else 1) * (if y = z then 1 else 0)
  else if j = c then (if x = z then 1 else 0) else 1

def joinMat (a b c : J) (keep : Bool) (n' n m : J → ℕ) (j : J) :
    Matrix (Fin (n' j)) (Fin (n j * m j)) K :=
  fun x k => joinKer a b c keep j x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem join_local {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (keep : Bool) {q : ℕ}
    (n' : J → ℕ) (j : J) (x : Fin (n' j)) (_hx : (x : ℕ) < q) {s t : ℕ} (hs : s < q) (ht : t < q) :
    ∑ k, joinMat a b c keep n' (diagShape {a, b} q) (diagShape {b, c} q) j x k *
      (dker (K := K) {a, b} s j (finProdFinEquiv.symm k).1 *
        dker (K := K) {b, c} t j (finProdFinEquiv.symm k).2)
      = if j = a then (if (x : ℕ) = s then 1 else 0)
        else if j = b then (if keep then (if (x : ℕ) = s then 1 else 0) else 1) *
          (if s = t then 1 else 0)
        else if j = c then (if (x : ℕ) = t then 1 else 0) else 1 := by
  rw [sum_finProd]
  simp only [joinMat, Equiv.symm_apply_apply]
  by_cases hja : j = a
  · subst hja
    have h1 : s < diagShape {j, b} q j := by simp [diagShape]; omega
    rw [Fintype.sum_eq_single (⟨s, h1⟩ : Fin _)]
    · rw [sum_fin_one (by simp [diagShape, hab, hac])]
      simp [joinKer, dker, hab, hac]
    · intro y hy
      have : (y : ℕ) ≠ s := fun h => hy (Fin.ext h)
      simp [joinKer, dker, this]
  · by_cases hjb : j = b
    · subst hjb
      have h1 : s < diagShape {a, j} q j := by simp [diagShape]; omega
      have h2 : t < diagShape {j, c} q j := by simp [diagShape]; omega
      rw [Fintype.sum_eq_single (⟨s, h1⟩ : Fin _)]
      · rw [Fintype.sum_eq_single (⟨t, h2⟩ : Fin _)]
        · simp [joinKer, dker, hja]
        · intro z hz
          have : (z : ℕ) ≠ t := fun h => hz (Fin.ext h)
          simp [joinKer, dker, this]
      · intro y hy
        have : (y : ℕ) ≠ s := fun h => hy (Fin.ext h)
        simp [joinKer, dker, this]
    · by_cases hjc : j = c
      · subst hjc
        have h2 : t < diagShape {b, j} q j := by simp [diagShape]; omega
        rw [sum_fin_one (by simp [diagShape, hja, hjb])]
        rw [Fintype.sum_eq_single (⟨t, h2⟩ : Fin _)]
        · simp [joinKer, dker, hja, hjb]
        · intro z hz
          have : (z : ℕ) ≠ t := fun h => hz (Fin.ext h)
          simp [joinKer, dker, this]
      · rw [sum_fin_one (by simp [diagShape, hja, hjb])]
        rw [sum_fin_one (by simp [diagShape, hjc, hjb])]
        simp [joinKer, dker, hja, hjb, hjc]

theorem val_lt_of_shape {S : Finset J} {q : ℕ} (hq : 1 ≤ q) (j : J) (x : Fin (diagShape S q j)) :
    (x : ℕ) < q := by
  have := x.2; unfold diagShape at this; split_ifs at this <;> omega

theorem wire_join {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (q : ℕ) :
    Restricts (wire K a c q) (tprod (wire K a b q) (wire K b c q)) := by
  refine ⟨joinMat a b c false (diagShape {a, c} q) (diagShape {a, b} q) (diagShape {b, c} q),
    fun i' => ?_⟩
  rw [contract_of_sum (tprod (wire K a b q) (wire K b c q)) (range q ×ˢ range q)
      (fun p j (k : Fin (diagShape {a, b} q j * diagShape {b, c} q j)) =>
        dker (K := K) {a, b} p.1 j (finProdFinEquiv.symm k).1 *
      dker (K := K) {b, c} p.2 j (finProdFinEquiv.symm k).2) (tprod_wire_eq_sum a b c q),
    wire, diag_eq_sum ⟨a, by simp⟩ le_rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.mp hs
  have hq : 1 ≤ q := by omega
  rw [Finset.sum_eq_single s]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [join_local hab hbc hac false _ j (i' j) (val_lt_of_shape hq j _) hs' hs']
    by_cases hja : j = a
    · subst hja; simp [dker]
    · by_cases hjb : j = b
      · subst hjb; simp [dker, hja, hbc]
      · by_cases hjc : j = c
        · subst hjc; simp [dker, hja, hjb]
        · simp [dker, hja, hjb, hjc]
  · intro t ht hts
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    rw [join_local hab hbc hac false _ b (i' b) (val_lt_of_shape hq b _) hs'
      (Finset.mem_range.mp ht)]
    simp [Ne.symm hab, Ne.symm hts]
  · intro h; exact absurd hs h

theorem diag_tree {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (q : ℕ) :
    Restricts (diag K {a, b, c} q) (tprod (wire K a b q) (wire K b c q)) := by
  refine ⟨joinMat a b c true (diagShape {a, b, c} q) (diagShape {a, b} q) (diagShape {b, c} q),
    fun i' => ?_⟩
  rw [contract_of_sum (tprod (wire K a b q) (wire K b c q)) (range q ×ˢ range q)
      (fun p j (k : Fin (diagShape {a, b} q j * diagShape {b, c} q j)) =>
        dker (K := K) {a, b} p.1 j (finProdFinEquiv.symm k).1 *
      dker (K := K) {b, c} p.2 j (finProdFinEquiv.symm k).2) (tprod_wire_eq_sum a b c q),
    diag_eq_sum ⟨a, by simp⟩ le_rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.mp hs
  have hq : 1 ≤ q := by omega
  rw [Finset.sum_eq_single s]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [join_local hab hbc hac true _ j (i' j) (val_lt_of_shape hq j _) hs' hs']
    by_cases hja : j = a
    · subst hja; simp [dker]
    · by_cases hjb : j = b
      · subst hjb; simp [dker, hja]
      · by_cases hjc : j = c
        · subst hjc; simp [dker, hja, hjb]
        · simp [dker, hja, hjb, hjc]
  · intro t ht hts
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    rw [join_local hab hbc hac true _ b (i' b) (val_lt_of_shape hq b _) hs'
      (Finset.mem_range.mp ht)]
    simp [Ne.symm hab, Ne.symm hts]
  · intro h; exact absurd hs h


/-- ブロック直和。全座標が `n j` 未満なら `T`、全座標が `n j` 以上なら `S`（`n j` を引いた値）、それ以外は 0。
備考: 原典の直和と一致するのは `J` が空でないとき（`dsum_eq_pad` 参照）。 -/
def dsum {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) : Tensor K (fun j => n j + m j) :=
  fun i =>
    if h : ∀ j, (i j : ℕ) < n j then T (fun j => ⟨i j, h j⟩)
    else if h' : ∀ j, n j ≤ (i j : ℕ) then
      S (fun j => ⟨(i j : ℕ) - n j, by have h1 : (i j : ℕ) < n j + m j := (i j).2; have := h' j; omega⟩)
    else 0

variable (K J) in
/-- スペクトル点: 非負・制限で単調・積で乗法的・直和で加法的、単位で 1、零で 0。 -/
structure SpectralPoint where
  F : ∀ {n : J → ℕ}, Tensor K n → ℝ
  nonneg : ∀ {n : J → ℕ} (T : Tensor K n), 0 ≤ F T
  mono : ∀ {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n), Restricts T' T → F T' ≤ F T
  mul : ∀ {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m), F (tprod T S) = F T * F S
  add : ∀ {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m), F (dsum T S) = F T + F S
  unit : F (unitT K) = 1
  zero : ∀ n : J → ℕ, F (0 : Tensor K n) = 0

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 当事者間の距離 `d(a, b) = log₂ F(EPR_{ab})`。 -/
noncomputable def d (a b : J) : ℝ := Real.logb 2 (P.F (wire K a b 2))

/-- 当事者集合の大きさ `δ(S) = log₂ F(GHZ_S)`。 -/
noncomputable def δ (S : Finset J) : ℝ := Real.logb 2 (P.F (diag K S 2))

theorem F_diag_ge_one {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ P.F (diag K S q) := by
  have := P.mono _ _ (unit_restricts_diag (K := K) hS hq)
  rwa [P.unit] at this

theorem F_wire_ge_one (a b : J) {q : ℕ} (hq : 1 ≤ q) : 1 ≤ P.F (wire K a b q) :=
  P.F_diag_ge_one ⟨a, by simp⟩ hq

theorem delta_mono {S' S : Finset J} (hsub : S' ⊆ S) (hS' : S'.Nonempty) : P.δ S' ≤ P.δ S :=
  Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one hS' one_le_two))
    (P.mono _ _ (diag_restricts_sub hsub hS' 2))

theorem delta_pair (a b : J) : P.δ {a, b} = P.d a b := rfl

theorem d_triangle {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    P.d a c ≤ P.d a b + P.d b c := by
  have h1 := P.F_wire_ge_one (K := K) a b one_le_two
  have h2 := P.F_wire_ge_one (K := K) b c one_le_two
  have h3 := P.F_wire_ge_one (K := K) a c one_le_two
  unfold d
  rw [← Real.logb_mul (by positivity) (by positivity), ← P.mul]
  exact Real.logb_le_logb_of_le one_lt_two (by positivity)
    (P.mono _ _ (wire_join hab hbc hac 2))

theorem diam_le_delta {S : Finset J} {a b : J} (ha : a ∈ S) (hb : b ∈ S) :
    P.d a b ≤ P.δ S := by
  rw [← delta_pair]
  exact P.delta_mono (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    ⟨a, by simp⟩

theorem delta_triple_le_tree {a b c : J} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    P.δ {a, b, c} ≤ P.d a b + P.d b c := by
  have h1 := P.F_wire_ge_one (K := K) a b one_le_two
  have h2 := P.F_wire_ge_one (K := K) b c one_le_two
  have h3 := P.F_diag_ge_one (K := K) (S := {a, b, c}) ⟨a, by simp⟩ one_le_two
  unfold d δ
  rw [← Real.logb_mul (by positivity) (by positivity), ← P.mul]
  exact Real.logb_le_logb_of_le one_lt_two (by positivity)
    (P.mono _ _ (diag_tree hab hbc hac 2))

end SpectralPoint


section RankLemmas

variable {m n ι : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem rank_ge_of_mul_eq_one [Fintype ι] [DecidableEq ι] (A : Matrix m n K)
    (L : Matrix ι m K) (R : Matrix n ι K) (h : L * A * R = 1) : Fintype.card ι ≤ A.rank := by
  have h1 := Matrix.rank_mul_le_left (L * A) R
  have h2 := Matrix.rank_mul_le_right L A
  rw [h, Matrix.rank_one] at h1
  omega

theorem rank_le_of_eq_mul [Fintype ι] (A : Matrix m n K) (U : Matrix m ι K) (V : Matrix ι n K)
    (h : A = U * V) : A.rank ≤ Fintype.card ι := by
  rw [h]; exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

theorem exists_rank_normal (A : Matrix m n K) :
    ∃ (r : ℕ) (U : Matrix m (Fin r) K) (V : Matrix (Fin r) n K) (L : Matrix (Fin r) m K)
      (R : Matrix n (Fin r) K), r = A.rank ∧ A = U * V ∧ L * A * R = 1 := by
  set W := LinearMap.range A.mulVecLin
  have hW : Module.finrank K W = A.rank := rfl
  let b := Module.finBasisOfFinrankEq K W hW
  let u : (Fin A.rank → K) →ₗ[K] (m → K) := W.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let v : (n → K) →ₗ[K] (Fin A.rank → K) := b.equivFun.toLinearMap ∘ₗ A.mulVecLin.rangeRestrict
  have huv : A.mulVecLin = u ∘ₗ v := by
    refine LinearMap.ext fun x => ?_
    simp [u, v]
  have hu : LinearMap.ker u = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun x y hxy => b.equivFun.symm.injective (Subtype.ext hxy)
  have hv : LinearMap.range v = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun y => ?_
    obtain ⟨x, hx⟩ := A.mulVecLin.surjective_rangeRestrict (b.equivFun.symm y)
    refine ⟨x, ?_⟩
    change b.equivFun (A.mulVecLin.rangeRestrict x) = y
    rw [hx]; exact b.equivFun.apply_symm_apply y
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective u hu
  obtain ⟨h, hh⟩ := LinearMap.exists_rightInverse_of_surjective v hv
  have hA : A = LinearMap.toMatrix' u * LinearMap.toMatrix' v := by
    rw [← LinearMap.toMatrix'_comp, ← huv, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  refine ⟨A.rank, LinearMap.toMatrix' u, LinearMap.toMatrix' v, LinearMap.toMatrix' g,
    LinearMap.toMatrix' h, rfl, hA, ?_⟩
  have e : LinearMap.toMatrix' g * A * LinearMap.toMatrix' h = LinearMap.toMatrix' g *
      (LinearMap.toMatrix' u * LinearMap.toMatrix' v) * LinearMap.toMatrix' h := by rw [← hA]
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (LinearMap.toMatrix' g),
    ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hg, hh, LinearMap.toMatrix'_id,
    Matrix.one_mul]

theorem rank_kronecker {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
    (A : Matrix m n K) (B : Matrix m' n' K) :
    (Matrix.kroneckerMap (· * ·) A B).rank = A.rank * B.rank := by
  obtain ⟨r, U, V, L, R, hr, hA, hA'⟩ := exists_rank_normal A
  obtain ⟨s, U', V', L', R', hs, hB, hB'⟩ := exists_rank_normal B
  rw [← hr, ← hs]
  apply le_antisymm
  · have := rank_le_of_eq_mul (Matrix.kroneckerMap (· * ·) A B) (Matrix.kroneckerMap (· * ·) U U')
      (Matrix.kroneckerMap (· * ·) V V') (by rw [← Matrix.mul_kronecker_mul, ← hA, ← hB])
    simpa using this
  · have := rank_ge_of_mul_eq_one (Matrix.kroneckerMap (· * ·) A B)
      (Matrix.kroneckerMap (· * ·) L L') (Matrix.kroneckerMap (· * ·) R R')
      (by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA', hB',
        Matrix.one_kronecker_one])
    simpa using this

theorem rank_add_le' (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  obtain ⟨r, U, V, L, R, hr, hA, -⟩ := exists_rank_normal A
  obtain ⟨s, U', V', L', R', hs, hB, -⟩ := exists_rank_normal B
  have := rank_le_of_eq_mul (A + B) (Matrix.fromCols U U') (Matrix.fromRows V V')
    (by rw [Matrix.fromCols_mul_fromRows, ← hA, ← hB])
  simpa [hr, hs] using this

theorem rank_fromBlocks_ge {m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂] [DecidableEq m₂]
    [DecidableEq n₂] (A : Matrix m n K) (D : Matrix m₂ n₂ K) :
    A.rank + D.rank ≤ (Matrix.fromBlocks A 0 0 D).rank := by
  obtain ⟨r, U, V, L, R, hr, -, hA'⟩ := exists_rank_normal A
  obtain ⟨s, U', V', L', R', hs, -, hD'⟩ := exists_rank_normal D
  have := rank_ge_of_mul_eq_one (Matrix.fromBlocks A 0 0 D) (Matrix.fromBlocks L 0 0 L')
    (Matrix.fromBlocks R 0 0 R') (by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hA', hD', Matrix.fromBlocks_one])
  simpa [hr, hs] using this

end RankLemmas

section CutRank

/-- 切断 `C` に沿った平坦化: 行は `C` の当事者の添字、列は補集合の当事者の添字。 -/
def flatten (C : Finset J) {n : J → ℕ} (T : Tensor K n) :
    Matrix (∀ j : {j // j ∈ C}, Fin (n j)) (∀ j : {j // j ∉ C}, Fin (n j)) K :=
  fun r c => T ((Equiv.piEquivPiSubtypeProd (· ∈ C) (fun j => Fin (n j))).symm (r, c))

/-- 切断 `C` に沿った平坦化の階数。 -/
noncomputable def cutRank (C : Finset J) {n : J → ℕ} (T : Tensor K n) : ℕ := (flatten C T).rank

omit [Fintype J] in
@[simp] theorem split_symm_pos {C : Finset J} {β : J → Type*} (r : ∀ j : {j // j ∈ C}, β j)
    (c : ∀ j : {j // j ∉ C}, β j) (j : {j // j ∈ C}) :
    (Equiv.piEquivPiSubtypeProd (· ∈ C) β).symm (r, c) j = r j := by
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, j.2]

omit [Fintype J] in
@[simp] theorem split_symm_neg {C : Finset J} {β : J → Type*} (r : ∀ j : {j // j ∈ C}, β j)
    (c : ∀ j : {j // j ∉ C}, β j) (j : {j // j ∉ C}) :
    (Equiv.piEquivPiSubtypeProd (· ∈ C) β).symm (r, c) j = c j := by
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, j.2]

def leftMat (C : Finset J) {n' n : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K) :
    Matrix (∀ j : {j // j ∈ C}, Fin (n' j)) (∀ j : {j // j ∈ C}, Fin (n j)) K :=
  Matrix.of fun r' r => ∏ j, A j.1 (r' j) (r j)

def rightMat (C : Finset J) {n' n : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K) :
    Matrix (∀ j : {j // j ∉ C}, Fin (n j)) (∀ j : {j // j ∉ C}, Fin (n' j)) K :=
  Matrix.of fun c c' => ∏ j, A j.1 (c' j) (c j)

theorem prod_split (C : Finset J) (f : J → K) :
    ∏ j, f j = (∏ j : {j // j ∈ C}, f j) * ∏ j : {j // j ∉ C}, f j :=
  by convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ C) f).symm

theorem flatten_of_restricts (C : Finset J) {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K)
    (hA : ∀ i', T' i' = ∑ i, (∏ j, A j (i' j) (i j)) * T i) :
    flatten C T' = leftMat C A * flatten C T * rightMat C A := by
  ext r' c'
  simp only [flatten, hA, Matrix.mul_apply, leftMat, rightMat, Matrix.of_apply]
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ C) (fun j => Fin (n j))).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  rw [prod_split C]
  simp only [split_symm_pos, split_symm_neg]
  ring

theorem cutRank_mono (C : Finset J) {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) : cutRank C T' ≤ cutRank C T := by
  obtain ⟨A, hA⟩ := h
  unfold cutRank
  rw [flatten_of_restricts C A hA]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem cutRank_zero (C : Finset J) (n : J → ℕ) : cutRank C (0 : Tensor K n) = 0 := by
  unfold cutRank
  have : flatten C (0 : Tensor K n) = 0 := by ext r c; rfl
  rw [this, Matrix.rank_zero]

theorem cutRank_unit (C : Finset J) : cutRank C (unitT K (J := J)) = 1 := by
  unfold cutRank
  apply le_antisymm
  · refine (Matrix.rank_le_card_width _).trans ?_
    simp
  · have := rank_ge_of_mul_eq_one (flatten C (unitT K (J := J)))
      (Matrix.of fun (_ : Fin 1) _ => (1 : K)) (Matrix.of fun _ (_ : Fin 1) => (1 : K)) (by
        ext x y
        simp [Matrix.mul_apply, flatten, unitT, Matrix.one_apply, Subsingleton.elim x y])
    simpa using this

def prodSplit {ι : Type*} (n m : ι → ℕ) :
    (∀ j, Fin (n j * m j)) ≃ (∀ j, Fin (n j)) × (∀ j, Fin (m j)) where
  toFun r := (fun j => (finProdFinEquiv.symm (r j)).1, fun j => (finProdFinEquiv.symm (r j)).2)
  invFun p := fun j => finProdFinEquiv (p.1 j, p.2 j)
  left_inv r := by funext j; exact finProdFinEquiv.apply_symm_apply (r j)
  right_inv p := by ext j <;> simp

theorem flatten_tprod (C : Finset J) {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    flatten C (tprod T S) = (Matrix.kroneckerMap (· * ·) (flatten C T) (flatten C S)).submatrix
      (prodSplit (fun j : {j // j ∈ C} => n j) (fun j => m j))
      (prodSplit (fun j : {j // j ∉ C} => n j) (fun j => m j)) := by
  ext r c
  simp only [flatten, tprod, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, prodSplit,
    Equiv.coe_fn_mk]
  congr 1 <;> congr 1 <;> funext j <;> by_cases hj : j ∈ C <;>
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]

theorem cutRank_tprod (C : Finset J) {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    cutRank C (tprod T S) = cutRank C T * cutRank C S := by
  unfold cutRank
  rw [flatten_tprod, Matrix.rank_submatrix, rank_kronecker]

end CutRank

section DirectSumRank

def padL {n : J → ℕ} (T : Tensor K n) (m : J → ℕ) : Tensor K (fun j => n j + m j) :=
  fun i => if h : ∀ j, (i j : ℕ) < n j then T (fun j => ⟨i j, h j⟩) else 0

def padR (n : J → ℕ) {m : J → ℕ} (S : Tensor K m) : Tensor K (fun j => n j + m j) :=
  fun i => if h' : ∀ j, n j ≤ (i j : ℕ) then
      S (fun j => ⟨(i j : ℕ) - n j, by
        have h1 : (i j : ℕ) < n j + m j := (i j).2; have := h' j; omega⟩)
    else 0

theorem dsum_eq_pad [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    dsum T S = padL T m + padR n S := by
  funext i
  simp only [dsum, padL, padR, Pi.add_apply]
  by_cases h : ∀ j, (i j : ℕ) < n j
  · have h' : ¬ ∀ j, n j ≤ (i j : ℕ) := by
      intro h'; obtain ⟨j⟩ := ‹Nonempty J›; have := h j; have := h' j; omega
    rw [dif_pos h, dif_pos h, dif_neg h', add_zero]
  · rw [dif_neg h, dif_neg h, zero_add]

def inclMatL (n m : J → ℕ) (j : J) : Matrix (Fin (n j + m j)) (Fin (n j)) K :=
  fun x k => if (x : ℕ) = k then 1 else 0

def inclMatR (n m : J → ℕ) (j : J) : Matrix (Fin (n j + m j)) (Fin (m j)) K :=
  fun x k => if (x : ℕ) = n j + k then 1 else 0

theorem padL_restricts {n : J → ℕ} (T : Tensor K n) (m : J → ℕ) : Restricts (padL T m) T := by
  refine ⟨inclMatL n m, fun i' => ?_⟩
  unfold padL
  split_ifs with h
  · rw [Fintype.sum_eq_single (fun j => ⟨i' j, h j⟩)]
    · simp [inclMatL]
    · intro i hi
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      have : (i' j : ℕ) ≠ i j := fun e => hj (Fin.ext e.symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclMatL, this]), zero_mul]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    have : (i' j : ℕ) ≠ i j := by have := (i j).2; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclMatL, this]), zero_mul]

theorem padR_restricts (n : J → ℕ) {m : J → ℕ} (S : Tensor K m) : Restricts (padR n S) S := by
  refine ⟨inclMatR n m, fun i' => ?_⟩
  unfold padR
  split_ifs with h
  · rw [Fintype.sum_eq_single (fun j => (⟨(i' j : ℕ) - n j, by
        have h1 : (i' j : ℕ) < n j + m j := (i' j).2; have := h j; omega⟩ : Fin (m j)))]
    · have : ∀ j, (i' j : ℕ) = n j + ((i' j : ℕ) - n j) := fun j => by have := h j; omega
      rw [Finset.prod_eq_one (fun j _ => by simp only [inclMatR]; exact if_pos (this j)), one_mul]
    · intro i hi
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      have : (i' j : ℕ) ≠ n j + i j := fun e => hj (Fin.ext (by simp; omega))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclMatR, this]), zero_mul]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    have : (i' j : ℕ) ≠ n j + i j := by omega
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [inclMatR, this]), zero_mul]

theorem cutRank_dsum_le (C : Finset J) [Nonempty J] {n m : J → ℕ} (T : Tensor K n)
    (S : Tensor K m) : cutRank C (dsum T S) ≤ cutRank C T + cutRank C S := by
  have e : flatten C (dsum T S) = flatten C (padL T m) + flatten C (padR n S) := by
    rw [dsum_eq_pad]; rfl
  unfold cutRank
  rw [e]
  exact (rank_add_le' _ _).trans (add_le_add (cutRank_mono C (padL_restricts T m))
    (cutRank_mono C (padR_restricts n S)))

theorem cutRank_dsum_ge (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) {n m : J → ℕ}
    (T : Tensor K n) (S : Tensor K m) : cutRank C T + cutRank C S ≤ cutRank C (dsum T S) := by
  obtain ⟨j₀, hj₀⟩ := hC
  obtain ⟨j₁, hj₁⟩ := hC'
  let f : (∀ j : {j // j ∈ C}, Fin (n j)) ⊕ (∀ j : {j // j ∈ C}, Fin (m j)) →
      ∀ j : {j // j ∈ C}, Fin (n j + m j) :=
    Sum.elim (fun r j => Fin.castAdd (m j) (r j)) (fun r j => Fin.natAdd (n j) (r j))
  let g : (∀ j : {j // j ∉ C}, Fin (n j)) ⊕ (∀ j : {j // j ∉ C}, Fin (m j)) →
      ∀ j : {j // j ∉ C}, Fin (n j + m j) :=
    Sum.elim (fun r j => Fin.castAdd (m j) (r j)) (fun r j => Fin.natAdd (n j) (r j))
  have hsub : (flatten C (dsum T S)).submatrix f g =
      Matrix.fromBlocks (flatten C T) 0 0 (flatten C S) := by
    ext (r | r) (c | c)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, flatten, dsum, f, g,
        Sum.elim_inl]
      rw [dif_pos (by
        intro j; by_cases hj : j ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj])]
      congr 1; funext j; apply Fin.ext
      by_cases hj : j ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, flatten, dsum, f, g,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
      rw [dif_neg (by
        intro h; have := h j₁; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₁] at this; try exact absurd this (not_le.mpr (Fin.is_lt _))),
        dif_neg (by
        intro h; have := h j₀; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₀] at this; try exact absurd this (not_le.mpr (Fin.is_lt _)))]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, flatten, dsum, f, g,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply]
      rw [dif_neg (by
        intro h; have := h j₀; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₀] at this; try exact absurd this (not_le.mpr (Fin.is_lt _))),
        dif_neg (by
        intro h; have := h j₁; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₁] at this; try exact absurd this (not_le.mpr (Fin.is_lt _)))]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, flatten, dsum, f, g,
        Sum.elim_inr]
      rw [dif_neg (by
        intro h; have := h j₀; simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj₀] at this; try exact absurd this (not_le.mpr (Fin.is_lt _))),
        dif_pos (by
        intro j; by_cases hj : j ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj])]
      congr 1; funext j; apply Fin.ext
      by_cases hj : j ∈ C <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  unfold cutRank
  calc cutRank C T + cutRank C S ≤ (Matrix.fromBlocks (flatten C T) 0 0 (flatten C S)).rank :=
        rank_fromBlocks_ge _ _
    _ = ((flatten C (dsum T S)).submatrix f g).rank := by rw [hsub]
    _ ≤ (flatten C (dsum T S)).rank := Matrix.rank_submatrix_le _ _ _

/-- 自明でない切断では、切断階数は直和で加法的。 -/
theorem cutRank_dsum (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) {n m : J → ℕ}
    (T : Tensor K n) (S : Tensor K m) : cutRank C (dsum T S) = cutRank C T + cutRank C S := by
  haveI : Nonempty J := ⟨hC.choose⟩
  exact le_antisymm (cutRank_dsum_le C T S) (cutRank_dsum_ge C hC hC' T S)

end DirectSumRank

variable (K) in
/-- 切断階数のスペクトル点。備考: 原典にない限定として、切断 `C` は自明でない（`C` も補集合も空でない）。 -/
noncomputable def cutRankPoint (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) :
    SpectralPoint K J where
  F := fun {_} T => (cutRank C T : ℝ)
  nonneg := fun _ => Nat.cast_nonneg _
  mono := fun _ _ h => by exact_mod_cast cutRank_mono C h
  mul := fun T S => by rw [cutRank_tprod]; push_cast; ring
  add := fun T S => by rw [cutRank_dsum C hC hC']; push_cast; ring
  unit := by rw [cutRank_unit]; simp
  zero := fun n => by rw [cutRank_zero]; simp


section CutRankWire

theorem pair_cond (a b : J) (v : J → ℕ) :
    (∀ j ∈ ({a, b} : Finset J), ∀ k ∈ ({a, b} : Finset J), v j = v k) ↔ v a = v b := by
  constructor
  · intro h; exact h a (by simp) b (by simp)
  · intro h j hj k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [h]

theorem flatten_wire_apply (C : Finset J) (a b : J) (q : ℕ)
    (r : ∀ j : {j // j ∈ C}, Fin (diagShape ({a, b} : Finset J) q j))
    (c : ∀ j : {j // j ∉ C}, Fin (diagShape ({a, b} : Finset J) q j)) :
    flatten C (wire K a b q) r c =
      if ((Equiv.piEquivPiSubtypeProd (· ∈ C)
            (fun j => Fin (diagShape ({a, b} : Finset J) q j))).symm (r, c) a : ℕ) =
          ((Equiv.piEquivPiSubtypeProd (· ∈ C)
            (fun j => Fin (diagShape ({a, b} : Finset J) q j))).symm (r, c) b : ℕ)
      then 1 else 0 := by
  unfold flatten wire diag
  exact if_congr (pair_cond a b _) rfl rfl

def wIdx (a b : J) (s : Fin 2) : ∀ j, Fin (diagShape ({a, b} : Finset J) 2 j) :=
  fun j => ⟨if j ∈ ({a, b} : Finset J) then (s : ℕ) else 0, by
    have := s.2; unfold diagShape; split_ifs <;> omega⟩

def wRow (C : Finset J) (a b : J) (s : Fin 2) :
    ∀ j : {j // j ∈ C}, Fin (diagShape ({a, b} : Finset J) 2 j) := fun j => wIdx a b s j

def wCol (C : Finset J) (a b : J) (s : Fin 2) :
    ∀ j : {j // j ∉ C}, Fin (diagShape ({a, b} : Finset J) 2 j) := fun j => wIdx a b s j

theorem cutRank_wire_sep {C : Finset J} {a b : J} (ha : a ∈ C) (hb : b ∉ C) :
    cutRank C (wire K a b 2) = 2 := by
  unfold cutRank
  apply le_antisymm
  · have h := rank_le_of_eq_mul (flatten C (wire K a b 2))
      (fun r (s : Fin 2) => if ((r ⟨a, ha⟩ : ℕ) = s) then (1 : K) else 0)
      (fun (s : Fin 2) c => if ((c ⟨b, hb⟩ : ℕ) = s) then (1 : K) else 0) ?_
    · simpa using h
    · ext r c
      have hx := val_lt_of_shape (by norm_num) a (r ⟨a, ha⟩)
      have hy := val_lt_of_shape (by norm_num) b (c ⟨b, hb⟩)
      simp only [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, ha, hb,
        dite_true, dite_false, Matrix.mul_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      generalize ((r ⟨a, ha⟩ : ℕ)) = x at hx ⊢
      generalize ((c ⟨b, hb⟩ : ℕ)) = y at hy ⊢
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
        rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> simp
  · have e : (flatten C (wire K a b 2)).submatrix (wRow C a b) (wCol C a b) =
        (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext s t
      simp [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, ha, hb, wRow, wCol,
        wIdx, Matrix.one_apply]
      exact if_congr Fin.val_inj rfl rfl
    have h := Matrix.rank_submatrix_le (flatten C (wire K a b 2)) (wRow C a b) (wCol C a b)
    rw [e, Matrix.rank_one] at h
    simpa using h

theorem cutRank_wire_one_lower (C : Finset J) (a b : J) :
    1 ≤ cutRank C (wire K a b 2) := by
  unfold cutRank
  have e : (flatten C (wire K a b 2)).submatrix (fun _ : Fin 1 => wRow C a b 0)
      (fun _ : Fin 1 => wCol C a b 0) = (1 : Matrix (Fin 1) (Fin 1) K) := by
    ext s t
    fin_cases s; fin_cases t
    simp [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, wRow, wCol, wIdx]
    split_ifs <;> split <;> rfl
  have h := Matrix.rank_submatrix_le (flatten C (wire K a b 2))
    (fun _ : Fin 1 => wRow C a b 0) (fun _ : Fin 1 => wCol C a b 0)
  rw [e, Matrix.rank_one] at h
  simpa using h

theorem cutRank_wire_in {C : Finset J} {a b : J} (ha : a ∈ C) (hb : b ∈ C) :
    cutRank C (wire K a b 2) = 1 := by
  refine le_antisymm ?_ (cutRank_wire_one_lower C a b)
  unfold cutRank
  have h := rank_le_of_eq_mul (flatten C (wire K a b 2))
    (fun r (_ : Fin 1) => if ((r ⟨a, ha⟩ : ℕ) = r ⟨b, hb⟩) then (1 : K) else 0)
    (fun (_ : Fin 1) _ => (1 : K)) ?_
  · simpa using h
  · ext r c
    simp [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, ha, hb, Matrix.mul_apply]

theorem cutRank_wire_out {C : Finset J} {a b : J} (ha : a ∉ C) (hb : b ∉ C) :
    cutRank C (wire K a b 2) = 1 := by
  refine le_antisymm ?_ (cutRank_wire_one_lower C a b)
  unfold cutRank
  have h := rank_le_of_eq_mul (flatten C (wire K a b 2))
    (fun _ (_ : Fin 1) => (1 : K))
    (fun (_ : Fin 1) c => if ((c ⟨a, ha⟩ : ℕ) = c ⟨b, hb⟩) then (1 : K) else 0) ?_
  · simpa using h
  · ext r c
    simp [flatten_wire_apply, Equiv.piEquivPiSubtypeProd_symm_apply, ha, hb, Matrix.mul_apply]

/-- EPR 対の切断階数: 切断が `a` と `b` を分けるなら 2、分けないなら 1。 -/
theorem cutRank_wire (C : Finset J) (a b : J) :
    cutRank C (wire K a b 2) = if (a ∈ C ↔ b ∈ C) then 1 else 2 := by
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
  · simp [ha, hb, cutRank_wire_in (K := K) ha hb]
  · simp [ha, hb, cutRank_wire_sep (K := K) ha hb]
  · have h := cutRank_wire_sep (K := K) hb ha
    unfold wire at h ⊢
    rw [Finset.pair_comm a b]
    simp [ha, hb, h]
  · simp [ha, hb, cutRank_wire_out (K := K) ha hb]

end CutRankWire


/-! ## 追記：対角テンソルの値の尺度と、三角形から対角への制限

原典: `prices.tex` L36–62（`H(Δ_S(q)) = δ(S) log₂ q`）、`ew.tex` L119–138（三角形の 3 本の線から
大きさ `n^{2−o(1)}` の対角テンソルへの制限、3 項等差数列を含まない集合を使う）。自分の言葉で書き直した。

原典にない限定（備考）:
* 尺度 `logF_diag`・`F_diag_eq_rpow` は `S` が空でなく `1 ≤ q` のとき。
* 三角形の制限 `triangle_restricts_diag` は、線の次元を `3 * m`、等差数列を含まない集合を
  `B ⊆ range m` とし、対角の大きさを `m * B.card` とした形（原典は `B ⊆ [⌊n/3⌋]`、大きさ `⌊n/3⌋·|B|`）。
* `two_delta_le_perimeter` は `a, b, z` が相異なることを仮定しない（証明に使わない）。
-/

section DiagScale

/-- 選択による制限：当事者ごとに添字を 1 つ選ぶ写像 `κ j` で `T'` の値が `T` の値に等しければ、
`T'` は `T` の制限（各行がちょうど 1 つの 1 を持つ行列）。 -/
theorem restricts_of_select {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (κ : ∀ j, Fin (n' j) → Fin (n j)) (h : ∀ i', T' i' = T (fun j => κ j (i' j))) :
    Restricts T' T := by
  refine ⟨fun j x k => if k = κ j x then 1 else 0, fun i' => ?_⟩
  rw [h, Fintype.sum_eq_single (fun j => κ j (i' j))]
  · simp
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    have hj' : i j ≠ κ j (i' j) := hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj']), zero_mul]

theorem diagShape_mul (S : Finset J) (q q' : ℕ) (j : J) :
    diagShape S (q * q') j = diagShape S q j * diagShape S q' j := by
  unfold diagShape; split_ifs <;> simp

theorem diagShape_one (S : Finset J) (j : J) : diagShape S 1 j = 1 := by
  unfold diagShape; split_ifs <;> rfl

theorem tprod_diag_val {S : Finset J} {q q' : ℕ} {j : J} (hj : j ∈ S)
    (x : Fin (diagShape S q j * diagShape S q' j)) :
    ((finProdFinEquiv.symm x).1 : ℕ) = x / q' ∧ ((finProdFinEquiv.symm x).2 : ℕ) = x % q' := by
  have e : diagShape S q' j = q' := by simp [diagShape, hj]
  show (x : ℕ) / diagShape S q' j = x / q' ∧ (x : ℕ) % diagShape S q' j = x % q'
  exact ⟨congrArg (fun t => (x : ℕ) / t) e, congrArg (fun t => (x : ℕ) % t) e⟩

theorem diag_mul_apply (S : Finset J) (q q' : ℕ) (i : ∀ j, Fin (diagShape S (q * q') j)) :
    diag K S (q * q') i =
      tprod (diag K S q) (diag K S q') (fun j => Fin.cast (diagShape_mul S q q' j) (i j)) := by
  have hv : ∀ j ∈ S,
      ((finProdFinEquiv.symm (Fin.cast (diagShape_mul S q q' j) (i j))).1 : ℕ) = (i j : ℕ) / q' ∧
      ((finProdFinEquiv.symm (Fin.cast (diagShape_mul S q q' j) (i j))).2 : ℕ) = (i j : ℕ) % q' :=
    fun j hj => by
      have := tprod_diag_val (q := q) (q' := q') hj (Fin.cast (diagShape_mul S q q' j) (i j))
      simpa using this
  simp only [tprod, diag]
  by_cases h : ∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) = i k
  · rw [if_pos h, if_pos, if_pos, mul_one] <;> intro j hj k hk <;>
      first
      | rw [(hv j hj).1, (hv k hk).1, h j hj k hk]
      | rw [(hv j hj).2, (hv k hk).2, h j hj k hk]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hj, k, hk, hjk⟩ := h
    split_ifs with h1 h2 <;> try simp
    exfalso
    have e1 := h1 j hj k hk
    have e2 := h2 j hj k hk
    rw [(hv j hj).1, (hv k hk).1] at e1
    rw [(hv j hj).2, (hv k hk).2] at e2
    exact hjk (by rw [← Nat.div_add_mod (i j : ℕ) q', ← Nat.div_add_mod (i k : ℕ) q', e1, e2])

/-- 対角テンソルの積：`diag S (q q')` と `diag S q ⊗ diag S q'` は互いに制限。 -/
theorem diag_mul_restricts (S : Finset J) (q q' : ℕ) :
    Restricts (diag K S (q * q')) (tprod (diag K S q) (diag K S q')) ∧
      Restricts (tprod (diag K S q) (diag K S q')) (diag K S (q * q')) := by
  refine ⟨restricts_of_select _ _ (fun j x => Fin.cast (diagShape_mul S q q' j) x)
    (diag_mul_apply S q q'), restricts_of_select _ _
      (fun j x => Fin.cast (diagShape_mul S q q' j).symm x) fun i' => ?_⟩
  rw [diag_mul_apply S q q']
  rfl

end DiagScale

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem F_eq_one {n : J → ℕ} (T : Tensor K n) (hn : ∀ j, n j = 1) (hT : ∀ i, T i = 1) :
    P.F T = 1 := by
  rw [← P.unit]
  apply le_antisymm
  · exact P.mono _ _ (restricts_of_select _ _ (fun _ _ => ⟨0, Nat.one_pos⟩) fun i => by
      rw [hT]; rfl)
  · exact P.mono _ _ (restricts_of_select _ _ (fun j _ => ⟨0, by rw [hn j]; exact Nat.one_pos⟩)
      fun i => by rw [hT]; rfl)

theorem F_diag_one (S : Finset J) : P.F (diag K S 1) = 1 :=
  P.F_eq_one _ (diagShape_one S) fun i => by
    unfold diag; rw [if_pos]; intro j _ k _
    have h1 : (i j : ℕ) < 1 := lt_of_lt_of_eq (i j).2 (diagShape_one S j)
    have h2 : (i k : ℕ) < 1 := lt_of_lt_of_eq (i k).2 (diagShape_one S k)
    omega

theorem F_diag_empty (q : ℕ) : P.F (diag K (∅ : Finset J) q) = 1 :=
  P.F_eq_one _ (fun j => by simp [diagShape]) fun i => by unfold diag; rw [if_pos]; simp

theorem F_diag_mul (S : Finset J) (q q' : ℕ) :
    P.F (diag K S (q * q')) = P.F (diag K S q) * P.F (diag K S q') := by
  obtain ⟨h1, h2⟩ := diag_mul_restricts (K := K) S q q'
  rw [← P.mul]
  exact le_antisymm (P.mono _ _ h1) (P.mono _ _ h2)

theorem F_diag_pow (S : Finset J) (q k : ℕ) :
    P.F (diag K S (q ^ k)) = P.F (diag K S q) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact P.F_diag_one S
  | succ k ih => rw [pow_succ q k, P.F_diag_mul, ih, pow_succ]

theorem F_diag_mono {S : Finset J} (hS : S.Nonempty) {q q' : ℕ} (h : q ≤ q') :
    P.F (diag K S q) ≤ P.F (diag K S q') :=
  P.mono _ _ (diag_restricts_le hS h)

theorem logF_diag_pow (S : Finset J) (q k : ℕ) :
    Real.logb 2 (P.F (diag K S (q ^ k))) = k * Real.logb 2 (P.F (diag K S q)) := by
  rw [P.F_diag_pow, Real.logb_pow]

theorem logF_diag_mono {S : Finset J} (hS : S.Nonempty) {q q' : ℕ} (hq : 1 ≤ q) (h : q ≤ q') :
    Real.logb 2 (P.F (diag K S q)) ≤ Real.logb 2 (P.F (diag K S q')) :=
  Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one hS hq))
    (P.F_diag_mono hS h)

/-- 対角テンソルの値の尺度 `log₂ F(Δ_S(q)) = δ(S) log₂ q`（prices.tex L59–62）。 -/
theorem logF_diag {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    Real.logb 2 (P.F (diag K S q)) = P.δ S * Real.logb 2 q := by
  have hδ : 0 ≤ P.δ S := Real.logb_nonneg one_lt_two (P.F_diag_ge_one hS one_le_two)
  have h2pow : ∀ a : ℕ, Real.logb 2 (P.F (diag K S (2 ^ a))) = a * P.δ S := fun a => by
    rw [P.logF_diag_pow]; rfl
  have hlog2 : ∀ a : ℕ, Real.logb 2 ((2 : ℝ) ^ a) = a := fun a => by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hqk : ∀ k : ℕ, Real.logb 2 ((q : ℝ) ^ k) = k * Real.logb 2 q := fun k =>
    Real.logb_pow _ _ _
  have key : ∀ k : ℕ, |(k : ℝ) * Real.logb 2 (P.F (diag K S q)) -
      k * (P.δ S * Real.logb 2 q)| ≤ P.δ S := by
    intro k
    have hqk0 : q ^ k ≠ 0 := pow_ne_zero _ (by omega)
    have h1 : 2 ^ Nat.log 2 (q ^ k) ≤ q ^ k := Nat.pow_log_le_self 2 hqk0
    have h2 : q ^ k ≤ 2 ^ (Nat.log 2 (q ^ k) + 1) :=
      (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have u1 : ((Nat.log 2 (q ^ k) : ℕ) : ℝ) * P.δ S ≤
        k * Real.logb 2 (P.F (diag K S q)) := by
      rw [← h2pow (Nat.log 2 (q ^ k)), ← P.logF_diag_pow S q k]
      exact P.logF_diag_mono hS Nat.one_le_two_pow h1
    have u2 : (k : ℝ) * Real.logb 2 (P.F (diag K S q)) ≤
        ((Nat.log 2 (q ^ k) + 1 : ℕ) : ℝ) * P.δ S := by
      rw [← h2pow (Nat.log 2 (q ^ k) + 1), ← P.logF_diag_pow S q k]
      exact P.logF_diag_mono hS (Nat.one_le_pow _ _ (by omega)) h2
    have r1 : ((Nat.log 2 (q ^ k) : ℕ) : ℝ) ≤ k * Real.logb 2 q := by
      rw [← hlog2 (Nat.log 2 (q ^ k)), ← hqk k]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast h1)
    have r2 : (k : ℝ) * Real.logb 2 q ≤ ((Nat.log 2 (q ^ k) + 1 : ℕ) : ℝ) := by
      rw [← hlog2 (Nat.log 2 (q ^ k) + 1), ← hqk k]
      have hq0 : (0 : ℝ) < (q : ℝ) ^ k := by
        have : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        positivity
      exact Real.logb_le_logb_of_le one_lt_two hq0 (by exact_mod_cast h2)
    push_cast at u2 r2
    rw [abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_right r1 hδ, mul_le_mul_of_nonneg_right r2 hδ]
  have hdiff : Real.logb 2 (P.F (diag K S q)) - P.δ S * Real.logb 2 q = 0 := by
    by_contra hne
    have he : 0 < |Real.logb 2 (P.F (diag K S q)) - P.δ S * Real.logb 2 q| := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt
      (P.δ S / |Real.logb 2 (P.F (diag K S q)) - P.δ S * Real.logb 2 q|)
    have h := key k
    rw [← mul_sub, abs_mul, Nat.abs_cast] at h
    rw [div_lt_iff₀ he] at hk
    linarith
  linarith

/-- 尺度の指数の形：`F(Δ_S(q)) = q^{δ(S)}`。 -/
theorem F_diag_eq_rpow {S : Finset J} (hS : S.Nonempty) {q : ℕ} (hq : 1 ≤ q) :
    P.F (diag K S q) = (q : ℝ) ^ P.δ S := by
  have hF : 0 < P.F (diag K S q) := lt_of_lt_of_le one_pos (P.F_diag_ge_one hS hq)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have e1 : (q : ℝ) ^ P.δ S = (2 : ℝ) ^ (P.δ S * Real.logb 2 q) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hq']
  rw [e1, ← P.logF_diag hS hq, Real.rpow_logb (by norm_num) (by norm_num) hF]

/-- 線の値：`F(E_{ab}(q)) = q^{d(a,b)}`。 -/
theorem F_wire_eq_rpow (a b : J) {q : ℕ} (hq : 1 ≤ q) :
    P.F (wire K a b q) = (q : ℝ) ^ P.d a b :=
  P.F_diag_eq_rpow ⟨a, by simp⟩ hq

end SpectralPoint

section Triangle

theorem wire_apply (a b : J) (q : ℕ) (f : ∀ j, Fin (diagShape ({a, b} : Finset J) q j)) :
    wire K a b q f = if (f a : ℕ) = f b then 1 else 0 := by
  unfold wire diag; exact if_congr (pair_cond a b _) rfl rfl

theorem triple_cond (a b c : J) (v : J → ℕ) :
    (∀ j ∈ ({a, b, c} : Finset J), ∀ k ∈ ({a, b, c} : Finset J), v j = v k) ↔
      v a = v b ∧ v b = v c := by
  constructor
  · intro h; exact ⟨h a (by simp) b (by simp), h b (by simp) c (by simp)⟩
  · rintro ⟨h1, h2⟩ j hj k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> omega

theorem diag3_apply (a b c : J) (q : ℕ) (f : ∀ j, Fin (diagShape ({a, b, c} : Finset J) q j)) :
    diag K {a, b, c} q f = if (f a : ℕ) = f b ∧ (f b : ℕ) = f c then 1 else 0 := by
  unfold diag; exact if_congr (triple_cond a b c _) rfl rfl

theorem ite_one_mul_ite_one (p p' : Prop) [Decidable p] [Decidable p'] :
    (if p then (1 : K) else 0) * (if p' then 1 else 0) = if p ∧ p' then 1 else 0 := by
  by_cases hp : p <;> by_cases hp' : p' <;> simp [hp, hp']

/-- `S` の当事者にだけ値 `v` を置き、外では 0 にした局所添字。 -/
def lab (S : Finset J) (q : ℕ) (j : J) (v : ℕ) (hv : j ∈ S → v < q) : Fin (diagShape S q j) :=
  ⟨if j ∈ S then v else 0, by unfold diagShape; split_ifs with h; exacts [hv h, Nat.one_pos]⟩

theorem lab_val_of_mem {S : Finset J} {q : ℕ} {j : J} {v : ℕ} {hv : j ∈ S → v < q} (hj : j ∈ S) :
    (lab S q j v hv : ℕ) = v := by
  simp [lab, hj]

/-- 三角形から対角へ（符号化つきの形）。`e x = (i, β)` は `x < N` で単射、`β ∈ B`、`i + 2β < n`。
辺 `ab`・`bz`・`za` のラベルを `i`・`i + β`・`i + 2β` とする。`B` が 3 項等差数列を含まないので、
3 つの当事者のラベルが整合するのは同じ `x` のときに限る。 -/
theorem triangle_restricts_diag_of_code (a b z : J) {N n : ℕ} {B : Finset ℕ}
    (hB : ThreeAPFree (B : Set ℕ)) (e : ℕ → ℕ × ℕ)
    (he : ∀ x y, x < N → y < N → e x = e y → x = y)
    (heB : ∀ x, x < N → (e x).2 ∈ B) (hen : ∀ x, x < N → (e x).1 + 2 * (e x).2 < n) :
    Restricts (diag K {a, b, z} N)
      (tprod (tprod (wire K a b n) (wire K b z n)) (wire K z a n)) := by
  have hlt : ∀ j, j ∈ ({a, b, z} : Finset J) →
      ∀ x : Fin (diagShape ({a, b, z} : Finset J) N j), (x : ℕ) < N := by
    intro j hj x
    have := x.2; simp only [diagShape, hj, ↓reduceIte] at this; exact this
  refine restricts_of_select _ _ (fun j x => finProdFinEquiv (finProdFinEquiv
      (lab {a, b} n j (e x).1 (fun hj => by
        have := hen _ (hlt j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto) x)
        omega),
       lab {b, z} n j ((e x).1 + (e x).2) (fun hj => by
        have := hen _ (hlt j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto) x)
        omega)),
      lab {z, a} n j ((e x).1 + 2 * (e x).2) (fun hj => by
        have := hen _ (hlt j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto) x)
        omega)))
    fun i' => ?_
  have hxa := hlt a (by simp) (i' a)
  have hxb := hlt b (by simp) (i' b)
  have hxz := hlt z (by simp) (i' z)
  rw [diag3_apply]
  simp only [tprod, Equiv.symm_apply_apply, wire_apply]
  rw [lab_val_of_mem (by simp), lab_val_of_mem (by simp), lab_val_of_mem (by simp),
    lab_val_of_mem (by simp), lab_val_of_mem (by simp), lab_val_of_mem (by simp),
    ite_one_mul_ite_one, ite_one_mul_ite_one]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hap : (e (i' b)).2 + (e (i' z)).2 = (e (i' a)).2 + (e (i' a)).2 := by omega
    have hb : (e (i' b)).2 = (e (i' a)).2 :=
      hB (Finset.mem_coe.mpr (heB _ hxb)) (Finset.mem_coe.mpr (heB _ hxa))
        (Finset.mem_coe.mpr (heB _ hxz)) hap
    have eab : e (i' a) = e (i' b) := Prod.ext h1 hb.symm
    have eza : e (i' z) = e (i' a) := Prod.ext (by omega) (by omega)
    exact ⟨he _ _ hxa hxb eab, he _ _ hxb hxz (eab.symm.trans eza.symm)⟩

/-- 三角形から対角へ（ew.tex L119–138）。線の次元 `3 m`、`B ⊆ range m` は 3 項等差数列を含まない。
残る 3 つ組 `(i, i + β, i + 2β)`（`i < m`、`β ∈ B`）の個数 `m * B.card` の対角テンソルが、
3 本の線の積の制限になる。 -/
theorem triangle_restricts_diag (a b z : J) {m : ℕ} {B : Finset ℕ} (hBm : B ⊆ range m)
    (hB : ThreeAPFree (B : Set ℕ)) :
    Restricts (diag K {a, b, z} (m * B.card))
      (tprod (tprod (wire K a b (3 * m)) (wire K b z (3 * m))) (wire K z a (3 * m))) := by
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · refine triangle_restricts_diag_of_code a b z hB (fun _ => (0, 0)) ?_ ?_ ?_ <;>
      intro x <;> simp [h0]
  · refine triangle_restricts_diag_of_code a b z hB
      (fun x => (x / B.card, if h : x % B.card < B.card then
        B.orderEmbOfFin rfl ⟨x % B.card, h⟩ else 0)) ?_ ?_ ?_
    · intro x y _ _ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      rw [dif_pos (Nat.mod_lt _ hpos), dif_pos (Nat.mod_lt _ hpos)] at h2
      have h3 := (B.orderEmbOfFin rfl).injective h2
      have h4 : x % B.card = y % B.card := congrArg Fin.val h3
      rw [← Nat.div_add_mod x B.card, ← Nat.div_add_mod y B.card, h1, h4]
    · intro x _
      simp only [dif_pos (Nat.mod_lt _ hpos)]
      exact Finset.orderEmbOfFin_mem B rfl _
    · intro x hx
      have h1 : x / B.card < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hx)
      have h2 : (if h : x % B.card < B.card then B.orderEmbOfFin rfl ⟨x % B.card, h⟩ else 0) < m := by
        rw [dif_pos (Nat.mod_lt _ hpos)]
        exact Finset.mem_range.mp (hBm (Finset.orderEmbOfFin_mem B rfl _))
      dsimp only
      omega

/-- 実数の補題：任意に大きい `s` で `D (2 s² − 4 s) ≤ p (log 3 + s²)` なら `2 D ≤ p`。 -/
theorem two_le_of_growth {D p : ℝ} (hp : 0 ≤ p)
    (h : ∀ t : ℝ, ∃ s : ℝ, t ≤ s ∧ D * (2 * s ^ 2 - 4 * s) ≤ p * (Real.log 3 + s ^ 2)) :
    2 * D ≤ p := by
  by_contra hlt
  push Not at hlt
  have hc : 0 < 2 * D - p := by linarith
  have hA : 0 ≤ p * Real.log 3 := mul_nonneg hp (Real.log_nonneg (by norm_num))
  obtain ⟨s, hs, hineq⟩ := h (max 1 ((p * Real.log 3 + 4 * D) / (2 * D - p) + 1))
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hs2 : (p * Real.log 3 + 4 * D) / (2 * D - p) ≤ s - 1 := by
    have := le_trans (le_max_right _ _) hs; linarith
  rw [div_le_iff₀ hc] at hs2
  nlinarith [mul_le_mul_of_nonneg_left hs1 hA, mul_pos hc (by linarith : (0 : ℝ) < s),
    mul_le_mul_of_nonneg_left hs2 (by linarith : (0 : ℝ) ≤ s)]

end Triangle

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem triangle_log_bound (a b z : J) {m : ℕ} (hm : 1 ≤ m) {B : Finset ℕ} (hBm : B ⊆ range m)
    (hB : ThreeAPFree (B : Set ℕ)) (hc : 1 ≤ B.card) :
    P.δ {a, b, z} * Real.log ((m * B.card : ℕ) : ℝ) ≤
      (P.d a b + P.d b z + P.d z a) * Real.log ((3 * m : ℕ) : ℝ) := by
  have hN : 1 ≤ m * B.card := by simpa using Nat.mul_le_mul hm hc
  have hn : 1 ≤ 3 * m := by omega
  have hNpos : (0 : ℝ) < ((m * B.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr := P.mono _ _ (triangle_restricts_diag (K := K) a b z hBm hB)
  rw [P.mul, P.mul, P.F_diag_eq_rpow ⟨a, by simp⟩ hN, P.F_wire_eq_rpow a b hn,
    P.F_wire_eq_rpow b z hn, P.F_wire_eq_rpow z a hn, ← Real.rpow_add hnpos,
    ← Real.rpow_add hnpos] at hr
  have := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hr
  rwa [Real.log_rpow hNpos, Real.log_rpow hnpos] at this

/-- 3 点の条項（ew.tex L119–138）：`2 δ({a, b, z}) ≤ d(a,b) + d(b,z) + d(z,a)`。 -/
theorem two_delta_le_perimeter (a b z : J) :
    2 * P.δ {a, b, z} ≤ P.d a b + P.d b z + P.d z a := by
  have hD : 0 ≤ P.δ {a, b, z} :=
    Real.logb_nonneg one_lt_two (P.F_diag_ge_one ⟨a, by simp⟩ one_le_two)
  have hd : ∀ x y : J, 0 ≤ P.d x y := fun x y =>
    Real.logb_nonneg one_lt_two (P.F_wire_ge_one x y one_le_two)
  refine two_le_of_growth (by linarith [hd a b, hd b z, hd z a]) fun t => ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Real.exp (max t 0 ^ 2) ≤ m := ⟨_, Nat.le_ceil _⟩
  obtain ⟨B, hBm, hBc, hB⟩ := rothNumberNat_spec m
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm
  have hm1 : 1 ≤ m := Nat.cast_pos.mp hmpos
  have hroth : (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log m)) ≤ B.card := by
    rw [hBc]; exact Behrend.roth_lower_bound
  have hcpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hroth
  have hc1 : 1 ≤ B.card := Nat.cast_pos.mp hcpos
  have hbound := P.triangle_log_bound a b z hm1 hBm hB hc1
  push_cast at hbound
  rw [Real.log_mul hmpos.ne' hcpos.ne', Real.log_mul (by norm_num) hmpos.ne'] at hbound
  have hL : max t 0 ^ 2 ≤ Real.log m := by
    rw [← Real.log_exp (max t 0 ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hm
  have hL0 : 0 ≤ Real.log m := le_trans (sq_nonneg _) hL
  have hlogc : Real.log m - 4 * Real.sqrt (Real.log m) ≤ Real.log B.card := by
    have h2 := Real.log_le_log (by positivity) hroth
    rw [Real.log_mul hmpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  refine ⟨Real.sqrt (Real.log m), ?_, ?_⟩
  · refine le_trans (le_max_left t 0) ?_
    rw [← Real.sqrt_sq (le_max_right t 0)]
    exact Real.sqrt_le_sqrt hL
  · rw [Real.sq_sqrt hL0]
    nlinarith [mul_le_mul_of_nonneg_left hlogc hD]

theorem delta_empty : P.δ ∅ = 0 := by
  unfold δ; rw [P.F_diag_empty]; simp

theorem delta_nonneg (S : Finset J) : 0 ≤ P.δ S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [P.delta_empty]
  · exact Real.logb_nonneg one_lt_two (P.F_diag_ge_one hS one_le_two)

/-- δ の単調性（空集合も含む。`δ ∅ = 0`）。 -/
theorem delta_mono' {S' S : Finset J} (h : S' ⊆ S) : P.δ S' ≤ P.δ S := by
  rcases S'.eq_empty_or_nonempty with rfl | hS'
  · rw [P.delta_empty]; exact P.delta_nonneg S
  · exact P.delta_mono h hS'

theorem d_comm (a b : J) : P.d a b = P.d b a := by
  unfold d wire; rw [Finset.pair_comm]

/-- 仮定の束 `Shared` の 5 条項のうち、定義から出たもの（単調性・2 点・3 点・対称性）。
劣モジュラ性は含まない（未証明）。 -/
theorem shared_parts :
    (∀ S T : Finset J, S ⊆ T → P.δ S ≤ P.δ T) ∧
    (∀ a b : J, a ≠ b → P.δ {a, b} = P.d a b) ∧
    (∀ a b z : J, a ≠ b → b ≠ z → a ≠ z → 2 * P.δ {a, b, z} ≤ P.d a b + P.d b z + P.d z a) ∧
    (∀ a b : J, P.d a b = P.d b a) :=
  ⟨fun _ _ h => P.delta_mono' h, fun a b _ => P.delta_pair a b,
    fun a b z _ _ _ => P.two_delta_le_perimeter a b z, P.d_comm⟩

end SpectralPoint


/-! # 劣モジュラ性（元：TensorSubmod.lean の写しでない部分。重複する 7 つの名前は `_s` を付けた） -/


/-! ## 土台に足す補題 -/

/-- 添字の付け替え（局所写像 `e j`、単射でなくてよい）による制限。 -/
theorem restricts_of_comp {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (e : ∀ j, Fin (n' j) → Fin (n j)) (h : ∀ i', T' i' = T (fun j => e j (i' j))) :
    Restricts T' T := by
  refine ⟨fun j x k => if e j x = k then 1 else 0, fun i' => ?_⟩
  rw [Fintype.sum_eq_single (fun j => e j (i' j))]
  · simp [h]
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj]), zero_mul]

/-- 各当事者の述語で切り出した部分（対角 0/1 行列を掛ける）は制限。 -/
theorem mask_restricts {n : J → ℕ} (T : Tensor K n) (p : ∀ j, Fin (n j) → Prop)
    [∀ j x, Decidable (p j x)] :
    Restricts (fun i => if ∀ j, p j (i j) then T i else 0) T := by
  refine ⟨fun j x k => if x = k then (if p j x then 1 else 0) else 0, fun i' => ?_⟩
  rw [Fintype.sum_eq_single i']
  · simp only [if_true]
    rw [Finset.prod_boole]
    simp
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj]), zero_mul]

/-- スカラー倍は制限で保たれる（`J` が空でないとき）。 -/
theorem Restricts.smul [Nonempty J] {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) (c : K) : Restricts (c • T') T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨fun j => if j = j₀ then c • A j else A j, fun i' => ?_⟩
  have hp : ∀ i : ∀ j, Fin (n j), (∏ j, (if j = j₀ then c • A j else A j) (i' j) (i j))
      = c * ∏ j, A j (i' j) (i j) := by
    intro i
    have : ∀ j, (if j = j₀ then c • A j else A j) (i' j) (i j)
        = (if j = j₀ then c else 1) * A j (i' j) (i j) := by
      intro j; split_ifs <;> simp
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp only [Pi.smul_apply, smul_eq_mul, hA, hp, Finset.mul_sum, mul_assoc]

theorem smul_restricts [Nonempty J] {n : J → ℕ} (T : Tensor K n) (c : K) :
    Restricts (c • T) T := (restricts_refl T).smul c

/-- 写し（元：TensorPrice.lean、切断ランクの節の `prodSplit_s`）。 -/
def prodSplit_s {ι : Type*} (n m : ι → ℕ) :
    (∀ j, Fin (n j * m j)) ≃ (∀ j, Fin (n j)) × (∀ j, Fin (m j)) where
  toFun r := (fun j => (finProdFinEquiv.symm (r j)).1, fun j => (finProdFinEquiv.symm (r j)).2)
  invFun p := fun j => finProdFinEquiv (p.1 j, p.2 j)
  left_inv r := by funext j; exact finProdFinEquiv.apply_symm_apply (r j)
  right_inv p := by ext j <;> simp

/-- T1：制限は積で保たれる（局所行列のクロネッカー積）。 -/
theorem Restricts.tprod {n' n m' m : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    {S' : Tensor K m'} {S : Tensor K m} (hT : Restricts T' T) (hS : Restricts S' S) :
    Restricts (tprod T' S') (tprod T S) := by
  obtain ⟨A, hA⟩ := hT
  obtain ⟨B, hB⟩ := hS
  refine ⟨fun j x k => A j (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm k).1 *
    B j (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm k).2, fun i' => ?_⟩
  rw [← (prodSplit_s n m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [DIMENTION.SpectralCurvature.tprod, hA, hB, Finset.sum_mul_sum, prodSplit_s,
    Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]; ring



/-- T3（前半）：同じ形の普通の和 `X + Y` は直和 `dsum X Y` の制限（`J` が空でないとき）。
各当事者で行列 `[1 1]`（`x` と `n j + x` の両方を拾う）。 -/
theorem add_restricts_dsum [Nonempty J] {n : J → ℕ} (X Y : Tensor K n) :
    Restricts (X + Y) (dsum X Y) := by
  refine ⟨fun j x k => (if (k : ℕ) = x then 1 else 0) + (if (k : ℕ) = n j + x then 1 else 0),
    fun i' => ?_⟩
  have hpos : ∀ j, 0 < n j := fun j => Nat.pos_of_ne_zero (fun h => by have := (i' j).2; omega)
  rw [dsum_eq_pad]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_eq_single (fun j => Fin.castAdd (n j) (i' j))]
    · have : ∀ j, ((if ((Fin.castAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) = i' j then (1 : K) else 0)
          + (if ((Fin.castAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) = n j + i' j then 1 else 0))
          = 1 := by
        intro j; have := hpos j
        rw [Fin.val_castAdd, if_pos rfl, if_neg (by omega), add_zero]
      rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_const_one, one_mul]
      simp [padL]
    · intro i hi
      unfold padL
      split_ifs with h
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have h1 : (i j : ℕ) ≠ i' j := fun e => hj (Fin.ext (by simpa using e))
        have h2 : (i j : ℕ) ≠ n j + i' j := by have := h j; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h1, h2]), zero_mul]
      · rw [mul_zero]
  · rw [Fintype.sum_eq_single (fun j => Fin.natAdd (n j) (i' j))]
    · have : ∀ j, ((if ((Fin.natAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) = i' j then (1 : K) else 0)
          + (if ((Fin.natAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) = n j + i' j then 1 else 0))
          = 1 := by
        intro j; have := hpos j
        rw [Fin.val_natAdd, if_neg (by omega), if_pos rfl, zero_add]
      rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_const_one, one_mul]
      simp [padR]
    · intro i hi
      unfold padR
      split_ifs with h
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have h1 : (i j : ℕ) ≠ n j + i' j := fun e => hj (Fin.ext (by rw [Fin.val_natAdd]; exact e))
        have h2 : (i j : ℕ) ≠ i' j := by have := h j; have := (i' j).2; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h1, h2]), zero_mul]
      · rw [mul_zero]

/-- 局所写像を「値で同じ添字」へ送る形の付け替え（形が数として等しいとき）。 -/
theorem restricts_of_cast {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (hn : ∀ j, n' j = n j) (h : ∀ i', T' i' = T (fun j => Fin.cast (hn j) (i' j))) :
    Restricts T' T := restricts_of_comp T' T _ h

theorem diagShape_mul_s (S : Finset J) (a b : ℕ) (j : J) :
    diagShape S (a * b) j = diagShape S a j * diagShape S b j := by
  unfold diagShape; split_ifs <;> simp

/-- T16 の核：`diag S (a*b)` の値は、添字を `(商, 余り)` に分けた `diag S a ⊗ diag S b` の値。 -/
theorem diag_mul_apply_s (S : Finset J) (a b : ℕ) (i : ∀ j, Fin (diagShape S (a * b) j)) :
    diag K S (a * b) i =
      tprod (diag K S a) (diag K S b) (fun j => Fin.cast (diagShape_mul_s S a b j) (i j)) := by
  simp only [tprod, diag, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
    Fin.val_cast]
  have key : (∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) = i k) ↔
      ((∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) / diagShape S b j = i k / diagShape S b k) ∧
       (∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) % diagShape S b j = i k % diagShape S b k)) := by
    constructor
    · intro h
      refine ⟨fun j hj k hk => ?_, fun j hj k hk => ?_⟩ <;>
        simp only [diagShape, hj, hk, if_true, h j hj k hk]
    · rintro ⟨h1, h2⟩ j hj k hk
      have e1 := h1 j hj k hk
      have e2 := h2 j hj k hk
      simp only [diagShape, hj, hk, if_true] at e1 e2
      rw [← Nat.div_add_mod (i j : ℕ) b, ← Nat.div_add_mod (i k : ℕ) b, e1, e2]
  by_cases h : ∀ j ∈ S, ∀ k ∈ S, (i j : ℕ) = i k
  · rw [if_pos h, if_pos (key.mp h).1, if_pos (key.mp h).2, mul_one]
  · rw [if_neg h]
    rw [key, not_and_or] at h
    rcases h with h | h
    · rw [if_neg h, zero_mul]
    · rw [if_neg h, mul_zero]

/-- T16：`diag S (a*b)` は `diag S a ⊗ diag S b` の制限。 -/
theorem diag_mul_restricts_s (S : Finset J) (a b : ℕ) :
    Restricts (diag K S (a * b)) (tprod (diag K S a) (diag K S b)) :=
  restricts_of_cast _ _ (diagShape_mul_s S a b) (diag_mul_apply_s S a b)

/-- T16：`diag S a ⊗ diag S b` は `diag S (a*b)` の制限。 -/
theorem tprod_diag_restricts (S : Finset J) (a b : ℕ) :
    Restricts (tprod (diag K S a) (diag K S b)) (diag K S (a * b)) := by
  refine restricts_of_cast _ _ (fun j => (diagShape_mul_s S a b j).symm) (fun i' => ?_)
  rw [diag_mul_apply_s]
  congr 1

/-- `diag S 1` と単位テンソルは互いに制限（値はどこでも 1）。 -/
theorem diag_one_apply (S : Finset J) (i : ∀ j, Fin (diagShape S 1 j)) : diag K S 1 i = 1 := by
  have h0 : ∀ j, (i j : ℕ) = 0 := fun j => by
    have := (i j).2; simp only [diagShape] at this; split_ifs at this <;> omega
  unfold diag; rw [if_pos]; intro j _ k _; rw [h0, h0]

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- spectral point があれば `J` は空でない（`J` が空だと `dsum unitT unitT` が `unitT` の制限になり、
`2 ≤ 1` が出る）。 -/
theorem nonempty (P : SpectralPoint K J) : Nonempty J := by
  by_contra hJ
  rw [not_nonempty_iff] at hJ
  have hr : Restricts (dsum (unitT K) (unitT K)) (unitT (K := K) (J := J)) := by
    refine ⟨fun j => isEmptyElim j, fun i' => ?_⟩
    simp [dsum, unitT, Finset.univ_eq_empty]
  have := P.mono _ _ hr
  rw [P.add, P.unit] at this
  norm_num at this

/-- T3：普通の和の劣加法性 `F(X + Y) ≤ F X + F Y`（仮定なし。`J` が空でないことは `P` から出る）。 -/
theorem F_add_le {n : J → ℕ} (X Y : Tensor K n) : P.F (X + Y) ≤ P.F X + P.F Y := by
  haveI := P.nonempty
  exact (P.mono _ _ (add_restricts_dsum X Y)).trans_eq (P.add X Y)

/-- T3（有限和版）。 -/
theorem F_sum_le {n : J → ℕ} {σ : Type*} (s : Finset σ) (f : σ → Tensor K n) :
    P.F (∑ x ∈ s, f x) ≤ ∑ x ∈ s, P.F (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (P.F_add_le _ _).trans (by gcongr)

/-- T4：スカラー倍 `F(c • X) ≤ F X`。 -/
theorem F_smul_le {n : J → ℕ} (c : K) (X : Tensor K n) : P.F (c • X) ≤ P.F X := by
  haveI := P.nonempty
  exact P.mono _ _ (smul_restricts X c)

/-- T16：`F(diag S (a*b)) = F(diag S a) * F(diag S b)`。 -/
theorem F_diag_mul_s (S : Finset J) (a b : ℕ) :
    P.F (diag K S (a * b)) = P.F (diag K S a) * P.F (diag K S b) := by
  rw [← P.mul]
  exact le_antisymm (P.mono _ _ (diag_mul_restricts_s S a b)) (P.mono _ _ (tprod_diag_restricts S a b))

theorem F_diag_one_s (S : Finset J) : P.F (diag K S 1) = 1 := by
  rw [← P.unit]
  refine le_antisymm (P.mono _ _ (restricts_of_comp _ _ (fun _ _ => 0) (fun i' => ?_)))
    (P.mono _ _ (restricts_of_comp _ _
      (fun j _ => ⟨0, by unfold diagShape; split_ifs <;> omega⟩) (fun i' => ?_)))
  · rw [diag_one_apply]; rfl
  · rw [diag_one_apply]; rfl

/-- T16：`F(diag S (q^m)) = F(diag S q)^m`。 -/
theorem F_diag_pow_s (S : Finset J) (q m : ℕ) : P.F (diag K S (q ^ m)) = P.F (diag K S q) ^ m := by
  induction m with
  | zero => simpa using P.F_diag_one_s S
  | succ m ih => rw [pow_succ, P.F_diag_mul_s, ih, pow_succ]

/-- `δ` の形：`log₂ F(diag S (2^m)) = m · δ(S)`。 -/
theorem logb_F_diag_two_pow (S : Finset J) (m : ℕ) :
    Real.logb 2 (P.F (diag K S (2 ^ m))) = m * P.δ S := by
  rw [P.F_diag_pow_s, Real.logb_pow]; rfl

end SpectralPoint


/-! ## 水準切り出し（計画 §5.1 の補題 LE、T5〜T8） -/

/-- T5：全 `m ≥ 1` で `a^m ≤ D · m^k · b^m` なら `a ≤ b`。 -/
theorem le_of_pow_le_poly {a b D : ℝ} (hb : 0 ≤ b) (k : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → a ^ m ≤ D * (m : ℝ) ^ k * b ^ m) : a ≤ b := by
  by_contra hab
  push Not at hab
  rcases hb.eq_or_lt with hb0 | hb0
  · have := h 1 le_rfl
    rw [← hb0] at this; simp at this; linarith
  · have h1 := h 1 le_rfl
    simp only [pow_one, Nat.cast_one, one_pow, mul_one] at h1
    have hD : 0 < D := by
      by_contra hD; push Not at hD
      nlinarith
    have hr : 1 < a / b := (one_lt_div hb0).mpr hab
    have ht := tendsto_pow_const_div_const_pow_of_one_lt k hr
    obtain ⟨m, hm1, hm2⟩ :=
      ((ht.eventually (gt_mem_nhds (inv_pos.mpr hD))).and (Filter.eventually_ge_atTop 1)).exists
    have h3 := h m hm2
    have hpos : 0 < (a / b) ^ m := by positivity
    rw [div_lt_iff₀ hpos] at hm1
    have h4 : D * (m : ℝ) ^ k < (a / b) ^ m := by
      have := mul_lt_mul_of_pos_left hm1 hD
      rwa [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at this
    rw [div_pow, lt_div_iff₀ (by positivity)] at h4
    linarith

/-- 水準切り出し：局所的な整数の重み `w` の和が `c` の所だけ残す。 -/
def levelCut {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (c : ℤ) : Tensor K n :=
  fun i => if ∑ j, w j (i j) = c then S i else 0

/-- 側面図 `ω`（各当事者の重みの値）での切り出し。 -/
def profileCut {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (ω : J → ℤ) : Tensor K n :=
  fun i => if ∀ j, w j (i j) = ω j then S i else 0

/-- 台の上で重みの和が 0 以上。 -/
def NonnegOn {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) : Prop :=
  ∀ i, S i ≠ 0 → 0 ≤ ∑ j, w j (i j)

theorem profileCut_restricts {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (ω : J → ℤ) :
    Restricts (profileCut S w ω) S := mask_restricts S (fun j x => w j x = ω j)

theorem levelCut_eq_sum {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (R : ℕ)
    (hw : ∀ j x, |w j x| ≤ R) (c : ℤ) :
    levelCut S w c = ∑ ω ∈ (Fintype.piFinset (fun _ : J => Finset.Icc (-(R : ℤ)) R)).filter
      (fun ω => ∑ j, ω j = c), profileCut S w ω := by
  funext i
  rw [Finset.sum_apply]
  simp only [profileCut]
  have e : ∀ ω : J → ℤ, (∀ j, w j (i j) = ω j) ↔ (fun j => w j (i j)) = ω :=
    fun ω => funext_iff.symm
  simp only [e]
  rw [Finset.sum_ite_eq]
  have hb : ∀ j, -(R : ℤ) ≤ w j (i j) ∧ w j (i j) ≤ R := fun j => abs_le.mp (hw j (i j))
  simp [levelCut, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, hb]

/-- T6：重みが `[-R, R]` に入れば `F(levelCut S w c) ≤ (2R+1)^|J| · F(S)`（計画は当事者ごとの幅
`R_j` で書くが、一様な幅にした）。 -/
theorem SpectralPoint.F_levelCut_le_card (P : SpectralPoint K J) {n : J → ℕ} (S : Tensor K n)
    (w : ∀ j, Fin (n j) → ℤ) (R : ℕ) (hw : ∀ j x, |w j x| ≤ R) (c : ℤ) :
    P.F (levelCut S w c) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ Fintype.card J * P.F S := by
  rw [levelCut_eq_sum S w R hw c]
  refine (P.F_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun ω _ => P.mono _ _ (profileCut_restricts S w ω)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (P.nonneg S)
  have h := Finset.card_filter_le (Fintype.piFinset (fun _ : J => Finset.Icc (-(R : ℤ)) R))
    (fun ω => ∑ j, ω j = c)
  rw [Fintype.card_piFinset] at h
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ] at h
  have e : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [e] at h
  exact_mod_cast h

/-- 形の冪：`pshape n m j = n j ^ m`（再帰で定義して型の付け替えを避ける）。 -/
def pshape (n : J → ℕ) : ℕ → J → ℕ
  | 0 => fun _ => 1
  | m + 1 => fun j => pshape n m j * n j

/-- テンソル冪 `T^{⊗m}`。 -/
def tpow {n : J → ℕ} (T : Tensor K n) : (m : ℕ) → Tensor K (pshape n m)
  | 0 => unitT K
  | m + 1 => tprod (tpow T m) T

/-- 積の重み（因子ごとの重みの和）。 -/
def wprod {n m : J → ℕ} (w : ∀ j, Fin (n j) → ℤ) (w' : ∀ j, Fin (m j) → ℤ) :
    ∀ j, Fin (n j * m j) → ℤ :=
  fun j x => w j (finProdFinEquiv.symm x).1 + w' j (finProdFinEquiv.symm x).2

/-- 冪の重み。 -/
def wpow {n : J → ℕ} (w : ∀ j, Fin (n j) → ℤ) : (m : ℕ) → ∀ j, Fin (pshape n m j) → ℤ
  | 0 => fun _ _ => 0
  | m + 1 => wprod (wpow w m) w

/-- T2：`F(T^{⊗m}) = F(T)^m`。 -/
theorem SpectralPoint.F_tpow (P : SpectralPoint K J) {n : J → ℕ} (T : Tensor K n) (m : ℕ) :
    P.F (tpow T m) = P.F T ^ m := by
  induction m with
  | zero => rw [pow_zero]; exact P.unit
  | succ m ih =>
    show P.F (tprod (tpow T m) T) = _
    rw [P.mul, ih, pow_succ]

theorem cut_mul (x y : K) (s t : ℤ) (hx : x ≠ 0 → 0 ≤ s) (hy : y ≠ 0 → 0 ≤ t) :
    (if s = 0 then x else 0) * (if t = 0 then y else 0) = if s + t = 0 then x * y else 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have h1 := hx hx0
  have h2 := hy hy0
  split_ifs <;> first | (exfalso; omega) | simp

theorem tprod_levelCut {n m : J → ℕ} (S : Tensor K n) (S' : Tensor K m) (w : ∀ j, Fin (n j) → ℤ)
    (w' : ∀ j, Fin (m j) → ℤ) (hS : NonnegOn S w) (hS' : NonnegOn S' w') :
    tprod (levelCut S w 0) (levelCut S' w' 0) = levelCut (tprod S S') (wprod w w') 0 := by
  funext i
  simp only [tprod, levelCut, wprod, Finset.sum_add_distrib]
  exact cut_mul _ _ _ _ (hS _) (hS' _)

theorem nonnegOn_tprod {n m : J → ℕ} {S : Tensor K n} {S' : Tensor K m} {w : ∀ j, Fin (n j) → ℤ}
    {w' : ∀ j, Fin (m j) → ℤ} (hS : NonnegOn S w) (hS' : NonnegOn S' w') :
    NonnegOn (tprod S S') (wprod w w') := by
  intro i hi
  simp only [tprod] at hi
  have h1 := hS _ (left_ne_zero_of_mul hi)
  have h2 := hS' _ (right_ne_zero_of_mul hi)
  simp only [wprod, Finset.sum_add_distrib]
  exact add_nonneg h1 h2

/-- T7：`(levelCut S w 0)^{⊗m} = levelCut (S^{⊗m}) (wpow w m) 0`（台で重みが 0 以上のとき）。 -/
theorem tpow_levelCut {n : J → ℕ} (S : Tensor K n) (w : ∀ j, Fin (n j) → ℤ) (hS : NonnegOn S w)
    (m : ℕ) : NonnegOn (tpow S m) (wpow w m) ∧
      tpow (levelCut S w 0) m = levelCut (tpow S m) (wpow w m) 0 := by
  induction m with
  | zero =>
    refine ⟨fun i _ => by simp [wpow], ?_⟩
    funext i; simp [tpow, levelCut, wpow]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨nonnegOn_tprod h1 hS, ?_⟩
    show tprod (tpow (levelCut S w 0) m) (levelCut S w 0) =
      levelCut (tprod (tpow S m) S) (wprod (wpow w m) w) 0
    rw [h2, tprod_levelCut _ _ _ _ h1 hS]

theorem wpow_bound {n : J → ℕ} (w : ∀ j, Fin (n j) → ℤ) (R : ℕ) (hw : ∀ j x, |w j x| ≤ R)
    (m : ℕ) : ∀ j x, |wpow w m j x| ≤ ((m * R : ℕ) : ℤ) := by
  induction m with
  | zero => intro j x; simp [wpow]
  | succ m ih =>
    intro j x
    show |wprod (wpow w m) w j x| ≤ _
    simp only [wprod]
    refine (abs_add_le _ _).trans ?_
    have := ih j (finProdFinEquiv.symm x).1
    have := hw j (finProdFinEquiv.symm x).2
    push_cast at *
    linarith

/-- T8（補題 LE、水準切り出し）：台で重みの和が 0 以上なら、重み 0 の部分 `S₀` について
`F(S₀) ≤ F(S)`。体に条件なし。 -/
theorem SpectralPoint.F_levelCut_le (P : SpectralPoint K J) {n : J → ℕ} (S : Tensor K n)
    (w : ∀ j, Fin (n j) → ℤ) (hS : NonnegOn S w) : P.F (levelCut S w 0) ≤ P.F S := by
  let R : ℕ := ∑ j, ∑ x, (w j x).natAbs
  have hw : ∀ j x, |w j x| ≤ (R : ℤ) := by
    intro j x
    have h1 : (w j x).natAbs ≤ ∑ x, (w j x).natAbs :=
      Finset.single_le_sum (f := fun x => (w j x).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    have h2 : ∑ x, (w j x).natAbs ≤ R :=
      Finset.single_le_sum (f := fun j => ∑ x, (w j x).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1.trans h2
  refine le_of_pow_le_poly (P.nonneg _) (D := ((2 * R + 1 : ℕ) : ℝ) ^ Fintype.card J)
    (Fintype.card J) fun m hm => ?_
  obtain ⟨_, hE⟩ := tpow_levelCut S w hS m
  rw [← P.F_tpow, hE, ← P.F_tpow]
  refine (P.F_levelCut_le_card (tpow S m) (wpow w m) (m * R) (wpow_bound w R hw m) 0).trans ?_
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : ((2 * (m * R) + 1 : ℕ) : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) * m := by push_cast; nlinarith
  have hF := P.nonneg (tpow S m)
  calc ((2 * (m * R) + 1 : ℕ) : ℝ) ^ Fintype.card J * P.F (tpow S m)
      ≤ (((2 * R + 1 : ℕ) : ℝ) * m) ^ Fintype.card J * P.F (tpow S m) := by gcongr
    _ = _ := by rw [mul_pow]


/-! ## 段 3：係数抽出による制限（計画 T9・T10） -/

/-- T9：相異なる `L` 点 `α` に対し、係数 `c` があって次数 `< L` の単項式 `t^e` で
`∑ s, c s * α s ^ e = [e = d]`（Vandermonde 行列の逆の第 `d` 行）。 -/
theorem vandermonde_coeff {L : ℕ} (α : Fin L → K) (hα : Function.Injective α) (d : Fin L) :
    ∃ c : Fin L → K, ∀ e : Fin L, ∑ s, c s * α s ^ (e : ℕ) = if e = d then 1 else 0 := by
  have hV : IsUnit (Matrix.vandermonde α).det := by
    rw [isUnit_iff_ne_zero]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hα
  refine ⟨fun s => (Matrix.vandermonde α)⁻¹ d s, fun e => ?_⟩
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ hV) d) e
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] at this
  rw [this]
  by_cases h : e = d
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

/-- 目標の添字 `(x, y)`・源の添字 `(a, b)`（値）で書いた局所核から作る行列。 -/
def kerMat {n₁ n₂ m₁ m₂ : J → ℕ} (κ : J → ℕ → ℕ → ℕ → ℕ → K) (j : J) :
    Matrix (Fin (n₁ j * n₂ j)) (Fin (m₁ j * m₂ j)) K :=
  fun x k => κ j (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem sum_dker {S : Finset J} {q h : ℕ} (hh : h < q) (j : J) (f : ℕ → K) :
    ∑ y : Fin (diagShape S q j), f y * dker (K := K) S h j y = f (if j ∈ S then h else 0) := by
  by_cases hj : j ∈ S
  · have hx : h < diagShape S q j := by simp [diagShape, hj, hh]
    rw [Fintype.sum_eq_single ⟨h, hx⟩]
    · simp [dker, hj]
    · intro y hy
      have : (y : ℕ) ≠ h := fun e => hy (Fin.ext e)
      simp [dker, hj, this]
  · rw [sum_fin_one (by simp [diagShape, hj])]; simp [dker, hj]

/-- 対角の積 `diag A q ⊗ diag U L` を局所核で縮約すると、共通ラベル `(h, s)` の和になる。 -/
theorem contract_tprod_diag {n₁ n₂ : J → ℕ} {A U : Finset J} (hA : A.Nonempty) (hU : U.Nonempty)
    (q L : ℕ) (κ : J → ℕ → ℕ → ℕ → ℕ → K) (i' : ∀ j, Fin (n₁ j * n₂ j)) :
    ∑ i, (∏ j, kerMat (n₁ := n₁) (n₂ := n₂) (m₁ := diagShape A q) (m₂ := diagShape U L) κ j
        (i' j) (i j)) * tprod (diag K A q) (diag K U L) i
      = ∑ h ∈ range q, ∑ s ∈ range L, ∏ j, κ j (finProdFinEquiv.symm (i' j)).1
          (finProdFinEquiv.symm (i' j)).2 (if j ∈ A then h else 0) (if j ∈ U then s else 0) := by
  rw [contract_of_sum _ (range q ×ˢ range L)
    (fun p j (k : Fin (diagShape A q j * diagShape U L j)) =>
      dker (K := K) A p.1 j (finProdFinEquiv.symm k).1 * dker (K := K) U p.2 j (finProdFinEquiv.symm k).2)
    (tprod_eq_sum _ _ _ _ (fun s j k => dker A s j k) (fun s j k => dker U s j k)
      (diag_eq_sum hA le_rfl) (diag_eq_sum hU le_rfl)), Finset.sum_product]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun s hs =>
    Finset.prod_congr rfl fun j _ => ?_
  rw [sum_finProd]
  simp only [kerMat, Equiv.symm_apply_apply]
  have e1 : ∀ y : Fin (diagShape A q j),
      (∑ z : Fin (diagShape U L j), κ j (finProdFinEquiv.symm (i' j)).1
          (finProdFinEquiv.symm (i' j)).2 y z * (dker (K := K) A h j y * dker (K := K) U s j z))
        = κ j (finProdFinEquiv.symm (i' j)).1 (finProdFinEquiv.symm (i' j)).2 y
            (if j ∈ U then s else 0) * dker (K := K) A h j y := by
    intro y
    rw [← sum_dker (S := U) (Finset.mem_range.mp hs) j (fun z => κ j (finProdFinEquiv.symm (i' j)).1
      (finProdFinEquiv.symm (i' j)).2 y z * dker (K := K) A h j y)]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [Finset.sum_congr rfl fun y _ => e1 y]
  exact sum_dker (K := K) (S := A) (Finset.mem_range.mp hh) j (fun y => κ j
    (finProdFinEquiv.symm (i' j)).1 (finProdFinEquiv.symm (i' j)).2 y (if j ∈ U then s else 0))

/-- 段 3 の指数。当事者 `j`、目標の添字の値 `(x, y)`（`x` は第 1 成分、`z` では `g`）、
共通ラベル `h` の値 `a`。`r = |I|`。 -/
def copyEx (I : Finset J) (i₀ z : J) (q : ℕ) (j : J) (x y a : ℕ) : ℕ :=
  (if j = i₀ then (q - 1 - a) + (I.card - 1) * y else 0) +
  (if j ∈ I.erase i₀ then q - 1 - y else 0) + (if j = z then x else 0)

variable (K) in
/-- 段 3 の出力 `T_1`（計画の `copyT`）。形は `diag (A ∪ {z}) q ⊗ diag I q` と同じ。
成分は「`A` 上で第 1 成分が一致」かつ「指数の和 `= r(q-1)`」の指示関数。
計画は整数の等式 `g = h + Σ_{j∈I∖i₀} v_j − (r−1) v_{i₀}` で書くが、ここでは同値な自然数の
指数の等式で定義した（同値性は `copyT_levelCut` の証明の中で使う）。 -/
def copyT (A I : Finset J) (i₀ z : J) (q : ℕ) :
    Tensor K (fun j => diagShape (A ∪ {z}) q j * diagShape I q j) :=
  fun i => if (∀ j ∈ A, ∀ k ∈ A, ((finProdFinEquiv.symm (i j)).1 : ℕ) = (finProdFinEquiv.symm (i k)).1)
      ∧ ∑ j, copyEx I i₀ z q j (finProdFinEquiv.symm (i j)).1 (finProdFinEquiv.symm (i j)).2
          (finProdFinEquiv.symm (i i₀)).1 = I.card * (q - 1)
    then 1 else 0

/-- 段 3 の局所核（`c` は補間の重み、`α` は評価点）。 -/
def copyKer (A I : Finset J) (i₀ z : J) (q : ℕ) (c α : ℕ → K) (j : J) (x y a b : ℕ) : K :=
  (if j ∈ A then (if x = a then 1 else 0) else 1) * (if j = i₀ then c b else 1) *
    α b ^ copyEx I i₀ z q j x y a

theorem sum_copyEx (I : Finset J) (i₀ z : J) (q : ℕ) (X Y : J → ℕ) (a : ℕ) :
    ∑ j, copyEx I i₀ z q j (X j) (Y j) a =
      ((q - 1 - a) + (I.card - 1) * Y i₀) + ∑ j ∈ I.erase i₀, (q - 1 - Y j) + X z := by
  simp only [copyEx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_mem, Finset.univ_inter]

theorem sum_copyEx_le (I : Finset J) (i₀ z : J) (hi₀ : i₀ ∈ I) (q : ℕ) (X Y : J → ℕ) (a : ℕ)
    (hY : Y i₀ ≤ q - 1) (hX : X z ≤ q - 1) :
    ∑ j, copyEx I i₀ z q j (X j) (Y j) a ≤ 2 * I.card * (q - 1) := by
  rw [sum_copyEx I i₀ z]
  have hs : ∑ j ∈ I.erase i₀, (q - 1 - Y j) ≤ (I.card - 1) * (q - 1) := by
    rw [← Finset.card_erase_of_mem hi₀]
    exact Finset.sum_le_card_nsmul _ _ _ (fun j _ => Nat.sub_le _ _)
  obtain ⟨r', hr'⟩ : ∃ r', I.card = r' + 1 := ⟨I.card - 1, by
    have := Finset.card_pos.mpr ⟨i₀, hi₀⟩; omega⟩
  rw [hr', Nat.add_sub_cancel] at hs ⊢
  have h1 := Nat.mul_le_mul_left r' hY
  have h2 : q - 1 - a ≤ q - 1 := Nat.sub_le _ _
  nlinarith

/-- 段 3 の縮約の値（共通ラベル `h, s` の和を実行したもの）。 -/
theorem copy_sum_eval {A I : Finset J} {i₀ z : J} (hIA : I ⊆ A) (hi₀ : i₀ ∈ I)
    {q L : ℕ} (c α : ℕ → K)
    (hvan : ∀ e < L, ∑ s ∈ range L, c s * α s ^ e = if e = I.card * (q - 1) then 1 else 0)
    (X Y : J → ℕ) (hX0 : X i₀ < q) (hbound : ∀ h < q, ∑ j, copyEx I i₀ z q j (X j) (Y j) h < L) :
    ∑ h ∈ range q, ∑ s ∈ range L, ∏ j, copyKer A I i₀ z q c α j (X j) (Y j)
        (if j ∈ A then h else 0) (if j ∈ I ∪ {z} then s else 0)
      = if (∀ j ∈ A, ∀ k ∈ A, X j = X k) ∧ ∑ j, copyEx I i₀ z q j (X j) (Y j) (X i₀) =
          I.card * (q - 1) then 1 else 0 := by
  have hi₀A : i₀ ∈ A := hIA hi₀
  have hi₀U : i₀ ∈ I ∪ {z} := Finset.mem_union_left _ hi₀
  have hprod : ∀ h s, ∏ j, copyKer A I i₀ z q c α j (X j) (Y j)
      (if j ∈ A then h else 0) (if j ∈ I ∪ {z} then s else 0)
      = (if ∀ j ∈ A, X j = h then 1 else 0) *
          (c s * α s ^ ∑ j, copyEx I i₀ z q j (X j) (Y j) h) := by
    intro h s
    simp only [copyKer, Finset.prod_mul_distrib]
    rw [mul_assoc]
    congr 1
    · have : ∀ j, (if j ∈ A then (if X j = (if j ∈ A then h else 0) then (1 : K) else 0) else 1)
          = if (j ∈ A → X j = h) then 1 else 0 := by
        intro j; by_cases hj : j ∈ A <;> simp [hj]
      rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_boole]
      simp
    · congr 1
      · rw [Finset.prod_ite_eq']; simp [hi₀]
      · rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hjU : j ∈ I ∪ {z}
        · rw [if_pos hjU]
          congr 1
          by_cases hj0 : j = i₀
          · subst hj0; simp [copyEx, hi₀A]
          · simp [copyEx, hj0]
        · have h1 : j ≠ i₀ := fun e => hjU (e ▸ hi₀U)
          have h2 : j ∉ I.erase i₀ := fun e => hjU (Finset.mem_union_left _ (Finset.mem_of_mem_erase e))
          have h3 : j ≠ z := fun e => hjU (by simp [e])
          simp [copyEx, h1, h2, h3]
  simp only [hprod]
  rw [Finset.sum_congr rfl fun h hh => by
    rw [show (∑ s ∈ range L, (if ∀ j ∈ A, X j = h then (1 : K) else 0) *
        (c s * α s ^ ∑ j, copyEx I i₀ z q j (X j) (Y j) h)) =
        (if ∀ j ∈ A, X j = h then (1 : K) else 0) *
        ∑ s ∈ range L, c s * α s ^ ∑ j, copyEx I i₀ z q j (X j) (Y j) h from
      (Finset.mul_sum _ _ _).symm, hvan _ (hbound h (Finset.mem_range.mp hh))]]
  by_cases hall : ∀ j ∈ A, ∀ k ∈ A, X j = X k
  · rw [Finset.sum_eq_single (X i₀)]
    · have : ∀ j ∈ A, X j = X i₀ := fun j hj => hall j hj i₀ hi₀A
      rw [if_pos this, one_mul]
      by_cases hE : ∑ j, copyEx I i₀ z q j (X j) (Y j) (X i₀) = I.card * (q - 1)
      · rw [if_pos hE, if_pos ⟨hall, hE⟩]
      · rw [if_neg hE, if_neg (fun e => hE e.2)]
    · intro h _ hne
      have : ¬ ∀ j ∈ A, X j = h := fun e => hne (e i₀ hi₀A).symm
      simp [this]
    · intro hn; exact absurd (Finset.mem_range.mpr hX0) hn
  · rw [if_neg (fun e => hall e.1)]
    refine Finset.sum_eq_zero fun h _ => ?_
    have : ¬ ∀ j ∈ A, X j = h := fun e => hall fun j hj k hk => by rw [e j hj, e k hk]
    simp [this]

/-- T10（段 3）：`I ⊆ A`、`i₀ ∈ I`、`K` に相異なる `L > 2r(q-1)` 個の元があれば
`copyT A I i₀ z q ≤ diag A q ⊗ diag (I ∪ {z}) L`。 -/
theorem copyT_restricts {A I : Finset J} {i₀ z : J} (hIA : I ⊆ A) (hi₀ : i₀ ∈ I)
    {q : ℕ} (hq : 1 ≤ q) {L : ℕ} (hL : 2 * I.card * (q - 1) < L) (α : Fin L → K)
    (hα : Function.Injective α) :
    Restricts (copyT K A I i₀ z q) (tprod (diag K A q) (diag K (I ∪ {z}) L)) := by
  have hdL : I.card * (q - 1) < L := by
    refine lt_of_le_of_lt ?_ hL
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ two_pos
  obtain ⟨c, hc⟩ := vandermonde_coeff α hα ⟨I.card * (q - 1), hdL⟩
  let α' : ℕ → K := fun b => if hb : b < L then α ⟨b, hb⟩ else 0
  let c' : ℕ → K := fun b => if hb : b < L then c ⟨b, hb⟩ else 0
  have hvan : ∀ e < L, ∑ s ∈ range L, c' s * α' s ^ e =
      if e = I.card * (q - 1) then 1 else 0 := by
    intro e he
    rw [Finset.sum_range (fun s => c' s * α' s ^ e)]
    have := hc ⟨e, he⟩
    simp only [c', α', Fin.is_lt, dif_pos, Fin.eta]
    rw [this]
    by_cases h : e = I.card * (q - 1)
    · simp [h]
    · rw [if_neg h, if_neg (fun e' => h (by simpa using congrArg Fin.val e'))]
  refine ⟨kerMat (copyKer A I i₀ z q c' α'), fun i' => ?_⟩
  rw [contract_tprod_diag ⟨i₀, hIA hi₀⟩ ⟨z, by simp⟩ q L _ i']
  have hdim1 : ∀ j, ((finProdFinEquiv.symm (i' j)).1 : ℕ) < diagShape (A ∪ {z}) q j :=
    fun j => (finProdFinEquiv.symm (i' j)).1.2
  have hdim2 : ∀ j, ((finProdFinEquiv.symm (i' j)).2 : ℕ) < diagShape I q j :=
    fun j => (finProdFinEquiv.symm (i' j)).2.2
  have hX0 : ((finProdFinEquiv.symm (i' i₀)).1 : ℕ) < q := by
    have := hdim1 i₀; simpa [diagShape, hIA hi₀] using this
  have hXz : ((finProdFinEquiv.symm (i' z)).1 : ℕ) ≤ q - 1 := by
    have := hdim1 z
    have h1 : diagShape (A ∪ {z}) q z = q := by simp [diagShape]
    omega
  have hY0 : ((finProdFinEquiv.symm (i' i₀)).2 : ℕ) ≤ q - 1 := by
    have := hdim2 i₀
    have h2 : diagShape I q i₀ = q := by simp [diagShape, hi₀]
    omega
  exact (copy_sum_eval hIA hi₀ c' α' hvan (fun j => ((finProdFinEquiv.symm (i' j)).1 : ℕ))
    (fun j => ((finProdFinEquiv.symm (i' j)).2 : ℕ)) hX0
    (fun h _ => lt_of_le_of_lt (sum_copyEx_le I i₀ z hi₀ q _ _ h hY0 hXz) hL)).symm


/-! ## 段 4・5：重み 0 の部分の同定（計画 T11） -/

/-- 計画 §5.1 の定数 `N = (r-1)(q-1)^2 + 1`（`r - 1 = |I ∖ {i₀}|`）。 -/
def copyN (I : Finset J) (i₀ : J) (q : ℕ) : ℤ := ((I.erase i₀).card : ℤ) * ((q : ℤ) - 1) ^ 2 + 1

/-- 段 4・5 をまとめた重み（計画 §5.1）。`x` は第 1 成分（`z` では `g`、`I` では `h`）、
`y` は第 2 成分（`v_j`）。 -/
def copyWt (I : Finset J) (i₀ z : J) (q : ℕ) (j : J) (x y : ℤ) : ℤ :=
  (if j = z then copyN I i₀ q * x ^ 2 else 0) +
  (if j = i₀ then copyN I i₀ q * (-x ^ 2 + 2 * ((I.erase i₀).card : ℤ) * x * y) -
    ((I.erase i₀).card : ℤ) * y ^ 2 else 0) +
  (if j ∈ I.erase i₀ then -2 * copyN I i₀ q * x * y + y ^ 2 else 0)

/-- `copyT` の形の上の重み。 -/
def copyW (A I : Finset J) (i₀ z : J) (q : ℕ) :
    ∀ j, Fin (diagShape (A ∪ {z}) q j * diagShape I q j) → ℤ :=
  fun j x => copyWt I i₀ z q j ((finProdFinEquiv.symm x).1 : ℕ) ((finProdFinEquiv.symm x).2 : ℕ)

/-- 段 4・5 の整数の恒等式と評価（計画 §5.1 の場合分け）。`W` は重みの和。 -/
theorem copy_int {N r g h y0 P1 P2 c Q : ℤ} (hN : N = r * c ^ 2 + 1) (hr : 0 ≤ r) (hy0 : 0 ≤ y0)
    (hyc : y0 ≤ c) (hKE : P1 = r * y0 + (g - h)) (hQ : Q = P2 - 2 * y0 * P1 + r * y0 ^ 2)
    (hP2 : 0 ≤ P2) :
    (g = h → N * g ^ 2 + (N * (-h ^ 2 + 2 * r * h * y0) - r * y0 ^ 2) + (-2 * N * h * P1 + P2) = Q) ∧
    (g ≠ h → 1 ≤ N * g ^ 2 + (N * (-h ^ 2 + 2 * r * h * y0) - r * y0 ^ 2) + (-2 * N * h * P1 + P2)) := by
  have hW : N * g ^ 2 + (N * (-h ^ 2 + 2 * r * h * y0) - r * y0 ^ 2) + (-2 * N * h * P1 + P2) =
      N * (g - h) ^ 2 + P2 - r * y0 ^ 2 := by rw [hKE]; ring
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [hW, hQ, hKE, e]; ring
  · have h0 : 0 < (g - h) ^ 2 := by positivity [sub_ne_zero.mpr e]
    have h1 : 1 ≤ (g - h) ^ 2 := h0
    have h3 : y0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hy0 hyc 2
    have h4 : r * y0 ^ 2 ≤ r * c ^ 2 := mul_le_mul_of_nonneg_left h3 hr
    have hN0 : 0 ≤ N := by rw [hN]; nlinarith [mul_nonneg hr (sq_nonneg c)]
    have h5 : N * 1 ≤ N * (g - h) ^ 2 := mul_le_mul_of_nonneg_left h1 hN0
    rw [hW]; linarith

/-- 段 4・5 の整数の計算：`copyT` の台の上で重みの和は 0 以上、0 になるのは
`g = h` かつ `I` 上の `v_j` がすべて等しいときだけ。 -/
theorem copy_arith {A I : Finset J} {i₀ z : J} (hIA : I ⊆ A) (hi₀ : i₀ ∈ I) {q : ℕ} (hq : 1 ≤ q)
    (X Y : J → ℕ) (hA : ∀ j ∈ A, X j = X i₀) (hX0 : X i₀ ≤ q - 1) (hY : ∀ j ∈ I, Y j ≤ q - 1)
    (hE : ∑ j, copyEx I i₀ z q j (X j) (Y j) (X i₀) = I.card * (q - 1)) :
    0 ≤ ∑ j, copyWt I i₀ z q j (X j) (Y j) ∧
      (∑ j, copyWt I i₀ z q j (X j) (Y j) = 0 ↔ X z = X i₀ ∧ ∀ j ∈ I, Y j = Y i₀) := by
  have hcard : I.card = (I.erase i₀).card + 1 := (Finset.card_erase_add_one hi₀).symm
  have e1 : ∑ j ∈ I.erase i₀, (q - 1 - Y j) + ∑ j ∈ I.erase i₀, Y j =
      (I.erase i₀).card * (q - 1) := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun j hj => show q - 1 - Y j + Y j = q - 1 by
      have := hY j (Finset.mem_of_mem_erase hj); omega]
    rw [Finset.sum_const, smul_eq_mul]
  rw [sum_copyEx, hcard, Nat.add_sub_cancel, add_mul, one_mul] at hE
  have hKEn : ∑ j ∈ I.erase i₀, Y j + X i₀ = (I.erase i₀).card * Y i₀ + X z := by omega
  have hKE : ∑ j ∈ I.erase i₀, (Y j : ℤ) =
      ((I.erase i₀).card : ℤ) * (Y i₀ : ℤ) + ((X z : ℤ) - (X i₀ : ℤ)) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hKEn
    push_cast at this
    linarith
  have hs : ∑ j ∈ I.erase i₀, -2 * copyN I i₀ q * (X j : ℤ) * (Y j : ℤ) =
      -2 * copyN I i₀ q * (X i₀ : ℤ) * ∑ j ∈ I.erase i₀, (Y j : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hA j (hIA (Finset.mem_of_mem_erase hj))]
  have hW : ∑ j, copyWt I i₀ z q j (X j) (Y j) =
      copyN I i₀ q * (X z : ℤ) ^ 2 + (copyN I i₀ q * (-(X i₀ : ℤ) ^ 2 +
        2 * ((I.erase i₀).card : ℤ) * (X i₀ : ℤ) * (Y i₀ : ℤ)) - ((I.erase i₀).card : ℤ) *
        (Y i₀ : ℤ) ^ 2) + (-2 * copyN I i₀ q * (X i₀ : ℤ) * ∑ j ∈ I.erase i₀, (Y j : ℤ) +
        ∑ j ∈ I.erase i₀, (Y j : ℤ) ^ 2) := by
    simp only [copyWt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter]
    rw [hs]
  have hQ : ∑ j ∈ I.erase i₀, ((Y j : ℤ) - (Y i₀ : ℤ)) ^ 2 =
      ∑ j ∈ I.erase i₀, (Y j : ℤ) ^ 2 - 2 * (Y i₀ : ℤ) * ∑ j ∈ I.erase i₀, (Y j : ℤ) +
        ((I.erase i₀).card : ℤ) * (Y i₀ : ℤ) ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => show ((Y j : ℤ) - (Y i₀ : ℤ)) ^ 2 =
        (Y j : ℤ) ^ 2 - 2 * (Y i₀ : ℤ) * (Y j : ℤ) + (Y i₀ : ℤ) ^ 2 by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  have hQ0 : 0 ≤ ∑ j ∈ I.erase i₀, ((Y j : ℤ) - (Y i₀ : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hP20 : 0 ≤ ∑ j ∈ I.erase i₀, (Y j : ℤ) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hyc : (Y i₀ : ℤ) ≤ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast hY i₀ hi₀
  have hN : copyN I i₀ q = ((I.erase i₀).card : ℤ) * (((q - 1 : ℕ) : ℤ)) ^ 2 + 1 := by
    rw [copyN]; push_cast [Nat.cast_sub hq]; ring
  obtain ⟨hEq, hNe⟩ := copy_int hN (Nat.cast_nonneg _) (Nat.cast_nonneg _) hyc hKE hQ hP20
  rw [hW]
  refine ⟨?_, ?_, ?_⟩
  · by_cases e : (X z : ℤ) = X i₀
    · rw [hEq e]; exact hQ0
    · linarith [hNe e]
  · intro hW0
    have e : (X z : ℤ) = X i₀ := by
      by_contra e; linarith [hNe e]
    refine ⟨by exact_mod_cast e, fun j hj => ?_⟩
    by_cases hj0 : j = i₀
    · rw [hj0]
    · rw [hEq e] at hW0
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg ((Y j : ℤ) - (Y i₀ : ℤ)))).mp hW0 j
        (Finset.mem_erase.mpr ⟨hj0, hj⟩)
      have : (Y j : ℤ) = Y i₀ := by nlinarith
      exact_mod_cast this
  · rintro ⟨e1, e2⟩
    have e : (X z : ℤ) = X i₀ := by rw [e1]
    rw [hEq e]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [e2 j (Finset.mem_of_mem_erase hj)]; ring

/-- T11（段 4・5）：`copyT` の台で重み `copyW` の和は 0 以上、重み 0 の部分は
`diag (A ∪ {z}) q ⊗ diag I q`。 -/
theorem copyT_levelCut {A I : Finset J} {i₀ z : J} (hIA : I ⊆ A) (hi₀ : i₀ ∈ I) {q : ℕ}
    (hq : 1 ≤ q) :
    NonnegOn (copyT K A I i₀ z q) (copyW A I i₀ z q) ∧
      levelCut (copyT K A I i₀ z q) (copyW A I i₀ z q) 0 =
        tprod (diag K (A ∪ {z}) q) (diag K I q) := by
  have hi₀A : i₀ ∈ A := hIA hi₀
  -- 添字の値の範囲
  have hX : ∀ i : ∀ j, Fin (diagShape (A ∪ {z}) q j * diagShape I q j), ∀ j ∈ A ∪ {z},
      ((finProdFinEquiv.symm (i j)).1 : ℕ) ≤ q - 1 := by
    intro i j hj
    have := (finProdFinEquiv.symm (i j)).1.2
    have e : diagShape (A ∪ {z}) q j = q := by simp only [diagShape, if_pos hj]
    omega
  have hYb : ∀ i : ∀ j, Fin (diagShape (A ∪ {z}) q j * diagShape I q j), ∀ j ∈ I,
      ((finProdFinEquiv.symm (i j)).2 : ℕ) ≤ q - 1 := by
    intro i j hj
    have := (finProdFinEquiv.symm (i j)).2.2
    have e : diagShape I q j = q := by simp only [diagShape, if_pos hj]
    omega
  have harith := fun (i : ∀ j, Fin (diagShape (A ∪ {z}) q j * diagShape I q j))
      (hA : ∀ j ∈ A, ∀ k ∈ A, ((finProdFinEquiv.symm (i j)).1 : ℕ) = (finProdFinEquiv.symm (i k)).1)
      (hE : ∑ j, copyEx I i₀ z q j (finProdFinEquiv.symm (i j)).1 (finProdFinEquiv.symm (i j)).2
          (finProdFinEquiv.symm (i i₀)).1 = I.card * (q - 1)) =>
    copy_arith (z := z) hIA hi₀ hq (fun j => ((finProdFinEquiv.symm (i j)).1 : ℕ))
      (fun j => ((finProdFinEquiv.symm (i j)).2 : ℕ)) (fun j hj => hA j hj i₀ hi₀A)
      (hX i i₀ (Finset.mem_union_left _ hi₀A)) (hYb i) hE
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold copyT at hi
    split_ifs at hi with hc
    · exact_mod_cast (harith i hc.1 hc.2).1
    · exact absurd rfl hi
  · funext i
    simp only [levelCut, tprod, diag]
    unfold copyT
    by_cases hc : (∀ j ∈ A, ∀ k ∈ A, ((finProdFinEquiv.symm (i j)).1 : ℕ) =
        (finProdFinEquiv.symm (i k)).1) ∧ ∑ j, copyEx I i₀ z q j (finProdFinEquiv.symm (i j)).1
          (finProdFinEquiv.symm (i j)).2 (finProdFinEquiv.symm (i i₀)).1 = I.card * (q - 1)
    · rw [if_pos hc]
      have hiff := (harith i hc.1 hc.2).2
      have hW : ∑ j, copyW A I i₀ z q j (i j) = ∑ j, copyWt I i₀ z q j
          ((finProdFinEquiv.symm (i j)).1 : ℕ) ((finProdFinEquiv.symm (i j)).2 : ℕ) := rfl
      rw [hW]
      have t1 : (∀ j ∈ A ∪ {z}, ∀ k ∈ A ∪ {z}, ((finProdFinEquiv.symm (i j)).1 : ℕ) =
          (finProdFinEquiv.symm (i k)).1) ↔
          ((finProdFinEquiv.symm (i z)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1 := by
        constructor
        · intro h; exact h z (by simp) i₀ (Finset.mem_union_left _ hi₀A)
        · intro h j hj k hk
          have hj' : ((finProdFinEquiv.symm (i j)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1 := by
            rcases Finset.mem_union.mp hj with hj | hj
            · exact hc.1 j hj i₀ hi₀A
            · rw [Finset.mem_singleton.mp hj]; exact h
          have hk' : ((finProdFinEquiv.symm (i k)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1 := by
            rcases Finset.mem_union.mp hk with hk | hk
            · exact hc.1 k hk i₀ hi₀A
            · rw [Finset.mem_singleton.mp hk]; exact h
          rw [hj', hk']
      have t2 : (∀ j ∈ I, ∀ k ∈ I, ((finProdFinEquiv.symm (i j)).2 : ℕ) =
          (finProdFinEquiv.symm (i k)).2) ↔
          ∀ j ∈ I, ((finProdFinEquiv.symm (i j)).2 : ℕ) = (finProdFinEquiv.symm (i i₀)).2 := by
        constructor
        · intro h j hj; exact h j hj i₀ hi₀
        · intro h j hj k hk; rw [h j hj, h k hk]
      by_cases hz0 : ∑ j, copyWt I i₀ z q j ((finProdFinEquiv.symm (i j)).1 : ℕ)
          ((finProdFinEquiv.symm (i j)).2 : ℕ) = 0
      · obtain ⟨a1, a2⟩ := hiff.mp hz0
        rw [if_pos hz0, if_pos (t1.mpr a1), if_pos (t2.mpr a2), mul_one]
      · rw [if_neg hz0]
        by_cases a1 : ((finProdFinEquiv.symm (i z)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1
        · have a2 : ¬ ∀ j ∈ I, ((finProdFinEquiv.symm (i j)).2 : ℕ) =
              (finProdFinEquiv.symm (i i₀)).2 := fun a2 => hz0 (hiff.mpr ⟨a1, a2⟩)
          rw [if_neg (fun h => a2 (t2.mp h)), mul_zero]
        · rw [if_neg (fun h => a1 (t1.mp h)), zero_mul]
    · rw [if_neg hc, ite_self]
      symm
      by_contra hne
      have hne' : (∀ j ∈ A ∪ {z}, ∀ k ∈ A ∪ {z}, ((finProdFinEquiv.symm (i j)).1 : ℕ) =
          (finProdFinEquiv.symm (i k)).1) ∧ (∀ j ∈ I, ∀ k ∈ I, ((finProdFinEquiv.symm (i j)).2 : ℕ) =
          (finProdFinEquiv.symm (i k)).2) := by
        by_contra h'
        rw [not_and_or] at h'
        rcases h' with h' | h'
        · exact hne (by rw [if_neg h', zero_mul])
        · exact hne (by rw [if_neg h', mul_zero])
      apply hc
      refine ⟨fun j hj k hk => hne'.1 j (Finset.mem_union_left _ hj) k
        (Finset.mem_union_left _ hk), ?_⟩
      rw [sum_copyEx]
      have hg : ((finProdFinEquiv.symm (i z)).1 : ℕ) = (finProdFinEquiv.symm (i i₀)).1 :=
        hne'.1 z (by simp) i₀ (Finset.mem_union_left _ hi₀A)
      have hv : ∀ j ∈ I.erase i₀, ((finProdFinEquiv.symm (i j)).2 : ℕ) =
          (finProdFinEquiv.symm (i i₀)).2 :=
        fun j hj => hne'.2 j (Finset.mem_of_mem_erase hj) i₀ hi₀
      rw [Finset.sum_congr rfl fun j hj => by rw [hv j hj], Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem hi₀, hg]
      have b1 := hX i i₀ (Finset.mem_union_left _ hi₀A)
      have b2 := hYb i i₀ hi₀
      have hc1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      obtain ⟨r', hr'⟩ : ∃ r', I.card = r' + 1 := ⟨I.card - 1, by omega⟩
      rw [hr', Nat.add_sub_cancel, add_mul, one_mul]
      have : r' * ((finProdFinEquiv.symm (i i₀)).2 : ℕ) +
          r' * (q - 1 - ((finProdFinEquiv.symm (i i₀)).2 : ℕ)) = r' * (q - 1) := by
        rw [← mul_add]; congr 1; omega
      omega

/-! ## 1 点の拡大と劣モジュラ性（計画 T12・T17〜T19） -/

/-- T12：`I ⊆ A`、`i₀ ∈ I` のとき
`F(diag (A ∪ {z}) q) · F(diag I q) ≤ F(diag A q) · F(diag (I ∪ {z}) (2r(q-1)+1))`。
**原典に無い限定**：`[Infinite K]`（段 3 の補間に相異なる `2r(q-1)+1` 個の元を使うため。
有限体への降下（計画 T13〜T15）は未証明）。 -/
theorem SpectralPoint.F_copy_le [Infinite K] (P : SpectralPoint K J) {A I : Finset J} {i₀ z : J}
    (hIA : I ⊆ A) (hi₀ : i₀ ∈ I) {q : ℕ} (hq : 1 ≤ q) :
    P.F (diag K (A ∪ {z}) q) * P.F (diag K I q) ≤
      P.F (diag K A q) * P.F (diag K (I ∪ {z}) (2 * I.card * (q - 1) + 1)) := by
  obtain ⟨hnn, hlc⟩ := copyT_levelCut (K := K) (z := z) hIA hi₀ hq
  rw [← P.mul, ← P.mul, ← hlc]
  refine (P.F_levelCut_le _ _ hnn).trans (P.mono _ _ ?_)
  exact copyT_restricts hIA hi₀ hq (Nat.lt_succ_self _) (fun s => Infinite.natEmbedding K s)
    (fun a b h => Fin.ext ((Infinite.natEmbedding K).injective h))

/-- T17（1 点の拡大）：`I ⊆ A`、`I ≠ ∅` のとき `δ(A ∪ {z}) + δ(I) ≤ δ(A) + δ(I ∪ {z})`。
**原典に無い限定**：`[Infinite K]`。 -/
theorem SpectralPoint.delta_step [Infinite K] (P : SpectralPoint K J) {A I : Finset J} (z : J)
    (hIA : I ⊆ A) (hI : I.Nonempty) :
    P.δ (A ∪ {z}) + P.δ I ≤ P.δ A + P.δ (I ∪ {z}) := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hA : A.Nonempty := ⟨i₀, hIA hi₀⟩
  have hAz : (A ∪ {z}).Nonempty := ⟨z, by simp⟩
  have hIz : (I ∪ {z}).Nonempty := ⟨z, by simp⟩
  set C : ℕ := 2 * I.card + 1 with hC
  have pos : ∀ {S : Finset J}, S.Nonempty → 0 < P.F (diag K S 2) := fun hS =>
    lt_of_lt_of_le one_pos (P.F_diag_ge_one hS one_le_two)
  have key : P.F (diag K (A ∪ {z}) 2) * P.F (diag K I 2) ≤
      P.F (diag K A 2) * P.F (diag K (I ∪ {z}) 2) := by
    refine le_of_pow_le_poly (D := P.F (diag K (I ∪ {z}) C))
      (mul_nonneg (P.nonneg _) (P.nonneg _)) 0 fun m _ => ?_
    have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1 := P.F_copy_le (z := z) hIA hi₀ hq
    have hL : 2 * I.card * (2 ^ m - 1) + 1 ≤ C * 2 ^ m := by
      rw [hC, Nat.mul_sub, mul_one, add_mul, one_mul]
      have : 2 * I.card ≤ 2 * I.card * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have h2 := P.mono _ _ (diag_restricts_le (K := K) hIz hL)
    rw [P.F_diag_mul_s] at h2
    rw [mul_pow, mul_pow, pow_zero, mul_one, ← P.F_diag_pow_s, ← P.F_diag_pow_s, ← P.F_diag_pow_s,
      ← P.F_diag_pow_s]
    calc P.F (diag K (A ∪ {z}) (2 ^ m)) * P.F (diag K I (2 ^ m))
        ≤ P.F (diag K A (2 ^ m)) * P.F (diag K (I ∪ {z}) (2 * I.card * (2 ^ m - 1) + 1)) := h1
      _ ≤ P.F (diag K A (2 ^ m)) * (P.F (diag K (I ∪ {z}) C) * P.F (diag K (I ∪ {z}) (2 ^ m))) :=
          mul_le_mul_of_nonneg_left h2 (P.nonneg _)
      _ = _ := by ring
  have hl := Real.logb_le_logb_of_le one_lt_two (mul_pos (pos hAz) (pos ⟨i₀, hi₀⟩)) key
  rw [Real.logb_mul (pos hAz).ne' (pos ⟨i₀, hi₀⟩).ne',
    Real.logb_mul (pos hA).ne' (pos hIz).ne'] at hl
  exact hl

/-- T18（望遠鏡和）：`I ⊆ A`、`I ≠ ∅` のとき、任意の有限集合 `C` に対し
`δ(A ∪ C) + δ(I) ≤ δ(A) + δ(I ∪ C)`。**原典に無い限定**：`[Infinite K]`。 -/
theorem SpectralPoint.delta_telescope [Infinite K] (P : SpectralPoint K J) {A I : Finset J}
    (hIA : I ⊆ A) (hI : I.Nonempty) (C : Finset J) :
    P.δ (A ∪ C) + P.δ I ≤ P.δ A + P.δ (I ∪ C) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert z C _ ih =>
    have hs := P.delta_step z (Finset.union_subset_union hIA (subset_refl C))
      (hI.mono Finset.subset_union_left)
    have e1 : A ∪ insert z C = A ∪ C ∪ {z} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have e2 : I ∪ insert z C = I ∪ C ∪ {z} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e1, e2]
    linarith

/-- T19（劣モジュラ性）：`A ∩ B ≠ ∅` のとき `δ(A ∪ B) + δ(A ∩ B) ≤ δ(A) + δ(B)`。
**原典に無い限定**：`[Infinite K]`（有限体への降下は未証明）。 -/
theorem SpectralPoint.delta_submodular [Infinite K] (P : SpectralPoint K J) {A B : Finset J}
    (hAB : (A ∩ B).Nonempty) :
    P.δ (A ∪ B) + P.δ (A ∩ B) ≤ P.δ A + P.δ B := by
  have h := P.delta_telescope Finset.inter_subset_left hAB B
  rwa [Finset.union_eq_right.mpr Finset.inter_subset_right] at h



/-! # `Shared`（写し。元：OmegaBound.lean） -/

section SharedCopy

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


end SharedCopy

/-! ## まとめ：どの spectral point も 5 条項を満たす -/

/-- どの spectral point の線の距離 `d` と共有の値段 `δ` も、`Shared` の 5 条項を全部満たす。
原典に無い限定：体 `K` が無限（劣モジュラ性 `delta_submodular` の証明で、相異なる評価点を取るため）。 -/
theorem spectral_shared [Infinite K] (P : SpectralPoint K J) : Shared P.d P.δ where
  mono := fun _ _ h => P.delta_mono' h
  submod := fun _ _ h => P.delta_submodular h
  two := fun a b _ => P.delta_pair a b
  three := fun a b z _ _ _ => P.two_delta_le_perimeter a b z
  symm := P.d_comm

/-- 5 点の不等式：どの spectral point についても成り立つ（原典に無い限定：`K` が無限）。 -/
theorem spectral_five_point [Infinite K] (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q) :
    2 * P.δ {a₁, a₂, a₃} + P.d p q ≤
      (P.d a₁ p + P.d a₁ q) + (P.d a₂ p + P.d a₂ q) + (P.d a₃ p + P.d a₃ q) :=
  five_point (spectral_shared P) h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq

/-- 実体：有理数体の上、5 者の切断ランクの点は spectral point で、5 条項を満たす。 -/
theorem spectral_shared_witness : ∃ P : SpectralPoint ℚ (Fin 5), Shared P.d P.δ :=
  ⟨cutRankPoint ℚ {0} ⟨0, by simp⟩ ⟨1, by decide⟩, spectral_shared _⟩


/-! # 有限次拡大からの降下と、体を限定しない劣モジュラ性（計画 T13〜T15）

原典 prices.tex L255–270 の後半（拡大体の基底で展開し、`1 ↦ 1` となる線形汎関数で
`K` に戻す議論）を、自分の言葉で書き直したもの。
* `Tensor.map E T`：係数を `algebraMap K E` で `E` に広げたテンソル。
* `SpectralPoint.F_le_of_restricts_map_card`（補題 D の一段目）：`E/K` が有限次（次元 `D`）で、
  `E` 上で `X_E ≤ Y_E` なら `F X ≤ D^|J| · F Y`。
* `SpectralPoint.F_le_of_restricts_map`（補題 D）：同じ仮定で `F X ≤ F Y`（冪を取って定数を消す）。
* `SpectralPoint.F_copy_le'` 以下：段 3 の補間を `K` の代数閉包の中の有限次部分体で行い、
  補題 D で `K` に戻す。`K` に条件を付けない。
-/

section Descent

variable (E : Type*) [Field E] [Algebra K E]

/-- 係数の拡大：成分を `algebraMap K E` で写す。 -/
def Tensor.map {n : J → ℕ} (T : Tensor K n) : Tensor E n := fun i => algebraMap K E (T i)

theorem Tensor.map_tprod {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Tensor.map E (tprod T S) = tprod (Tensor.map E T) (Tensor.map E S) := by
  funext i; simp [Tensor.map, tprod]

theorem Tensor.map_unitT : Tensor.map E (unitT K (J := J)) = unitT E := by
  funext i; simp [Tensor.map, unitT]

theorem Tensor.map_tpow {n : J → ℕ} (T : Tensor K n) (m : ℕ) :
    Tensor.map E (tpow T m) = tpow (Tensor.map E T) m := by
  induction m with
  | zero => exact Tensor.map_unitT E
  | succ m ih =>
    show Tensor.map E (tprod (tpow T m) T) = tprod (tpow (Tensor.map E T) m) (Tensor.map E T)
    rw [Tensor.map_tprod, ih]

theorem Tensor.map_diag (S : Finset J) (q : ℕ) :
    Tensor.map E (diag K S q) = diag E S q := by
  funext i; simp only [Tensor.map, diag]; split_ifs <;> simp

theorem Tensor.map_copyT (A I : Finset J) (i₀ z : J) (q : ℕ) :
    Tensor.map E (copyT K A I i₀ z q) = copyT E A I i₀ z q := by
  funext i; simp only [Tensor.map, copyT]; split_ifs <;> simp

variable {E}

/-- 制限は冪で保たれる。 -/
theorem Restricts.tpow {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) (m : ℕ) : Restricts (DIMENTION.SpectralCurvature.tpow T' m)
      (DIMENTION.SpectralCurvature.tpow T m) := by
  induction m with
  | zero => exact restricts_refl _
  | succ m ih => exact Restricts.tprod ih h

variable (K E) in
/-- `1 ↦ 1` となる `K` 線形汎関数 `E → K`（基底の座標を正規化したもの）。 -/
theorem exists_functional_one : ∃ l : E →ₗ[K] K, l 1 = 1 := by
  let b := Module.Free.chooseBasis K E
  have h1 : b.repr 1 ≠ 0 := by
    intro h; exact one_ne_zero (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ⟩ := Finsupp.ne_iff.mp h1
  refine ⟨(b.repr 1 β)⁻¹ • b.coord β, ?_⟩
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (by simpa using hβ)

/-- 補題 D の一段目：`E/K` が有限次（次元 `D`）で `E` 上 `X_E ≤ Y_E` なら `F X ≤ D^|J| · F Y`。
`E` の基底で局所行列を展開し、`1 ↦ 1` の汎関数で `K` に戻すと、`X` は `Y` の `K` 上の制限の
スカラー倍 `D^|J|` 個の和になる。 -/
theorem SpectralPoint.F_le_of_restricts_map_card [FiniteDimensional K E] (P : SpectralPoint K J)
    {n' n : J → ℕ} {X : Tensor K n'} {Y : Tensor K n}
    (h : Restricts (Tensor.map E X) (Tensor.map E Y)) :
    P.F X ≤ (Module.finrank K E : ℝ) ^ Fintype.card J * P.F Y := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨l, hl⟩ := exists_functional_one K E
  set D := Module.finrank K E
  let b := Module.finBasis K E
  -- `β : J → Fin D` ごとの `K` 上の制限
  let Z : (J → Fin D) → Tensor K n' :=
    fun β i' => ∑ i, (∏ j, b.repr (B j (i' j) (i j)) (β j)) * Y i
  have hZ : ∀ β, Restricts (Z β) Y := fun β =>
    ⟨fun j x y => b.repr (B j x y) (β j), fun i' => rfl⟩
  have hl' : ∀ (a : K) (e : E), l (algebraMap K E a * e) = a * l e := by
    intro a e; rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hprod : ∀ (i' : ∀ j, Fin (n' j)) (i : ∀ j, Fin (n j)),
      ∏ j, B j (i' j) (i j) = ∑ β : J → Fin D,
        algebraMap K E (∏ j, b.repr (B j (i' j) (i j)) (β j)) * ∏ j, b (β j) := by
    intro i' i
    conv_lhs => enter [2, j]; rw [← b.sum_repr (B j (i' j) (i j))]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
  have hX : X = ∑ β : J → Fin D, l (∏ j, b (β j)) • Z β := by
    funext i'
    have e1 : X i' = l (algebraMap K E (X i')) := by
      rw [← mul_one (algebraMap K E (X i')), hl', hl, mul_one]
    have e2 := hB i'
    simp only [Tensor.map] at e2
    rw [e1, e2]
    simp only [hprod, Finset.sum_mul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Z,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← map_mul, hl']; ring
  calc P.F X ≤ ∑ β : J → Fin D, P.F (l (∏ j, b (β j)) • Z β) := by
        rw [hX]; exact P.F_sum_le _ _
    _ ≤ ∑ _β : J → Fin D, P.F Y :=
        Finset.sum_le_sum fun β _ => (P.F_smul_le _ _).trans (P.mono _ _ (hZ β))
    _ = (D : ℝ) ^ Fintype.card J * P.F Y := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        push_cast; ring

/-- 補題 D（計画 T14）：`E/K` が有限次で `E` 上 `X_E ≤ Y_E` なら `F X ≤ F Y`。
冪 `X^{⊗m}` に一段目を当て、`F(X)^m ≤ D^|J| F(Y)^m` から定数を消す。 -/
theorem SpectralPoint.F_le_of_restricts_map [FiniteDimensional K E] (P : SpectralPoint K J)
    {n' n : J → ℕ} {X : Tensor K n'} {Y : Tensor K n}
    (h : Restricts (Tensor.map E X) (Tensor.map E Y)) : P.F X ≤ P.F Y := by
  refine le_of_pow_le_poly (D := (Module.finrank K E : ℝ) ^ Fintype.card J) (P.nonneg Y) 0
    fun m _ => ?_
  have hm := h.tpow m
  rw [← Tensor.map_tpow, ← Tensor.map_tpow] at hm
  have := P.F_le_of_restricts_map_card hm
  rw [P.F_tpow, P.F_tpow] at this
  simpa using this

/-- 任意の `L` について、`K` 上有限次の拡大体で相異なる `L` 個の元をもつものがある
（`K` の代数閉包は無限なので、その中の `L` 個の元を `K` に添加する）。 -/
theorem exists_finite_ext_injective (L : ℕ) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
      (α : Fin L → E), Function.Injective α := by
  let α₀ : Fin L → AlgebraicClosure K := fun s => Infinite.natEmbedding (AlgebraicClosure K) s
  have hα₀ : Function.Injective α₀ :=
    fun a b h => Fin.ext ((Infinite.natEmbedding (AlgebraicClosure K)).injective h)
  let E := IntermediateField.adjoin K (Set.range α₀)
  have hfin : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E, hfin, fun s => ⟨α₀ s, IntermediateField.subset_adjoin K _ ⟨s, rfl⟩⟩, ?_⟩
  intro a b h
  exact hα₀ (congrArg Subtype.val h)

/-- T15：`F_copy_le` を体の限定なしで。段 3 の制限を有限次拡大 `E` の上で作り、補題 D で戻す。 -/
theorem SpectralPoint.F_copy_le' (P : SpectralPoint K J) {A I : Finset J} {i₀ z : J}
    (hIA : I ⊆ A) (hi₀ : i₀ ∈ I) {q : ℕ} (hq : 1 ≤ q) :
    P.F (diag K (A ∪ {z}) q) * P.F (diag K I q) ≤
      P.F (diag K A q) * P.F (diag K (I ∪ {z}) (2 * I.card * (q - 1) + 1)) := by
  obtain ⟨hnn, hlc⟩ := copyT_levelCut (K := K) (z := z) hIA hi₀ hq
  rw [← P.mul, ← P.mul, ← hlc]
  refine (P.F_levelCut_le _ _ hnn).trans ?_
  obtain ⟨E, hE, α, hα⟩ := exists_finite_ext_injective (K := K) (2 * I.card * (q - 1) + 1)
  refine P.F_le_of_restricts_map (E := E) ?_
  rw [Tensor.map_copyT, Tensor.map_tprod, Tensor.map_diag, Tensor.map_diag]
  exact copyT_restricts hIA hi₀ hq (Nat.lt_succ_self _) α hα

/-- T17（体の限定なし）：`I ⊆ A`、`I ≠ ∅` のとき `δ(A ∪ {z}) + δ(I) ≤ δ(A) + δ(I ∪ {z})`。 -/
theorem SpectralPoint.delta_step' (P : SpectralPoint K J) {A I : Finset J} (z : J)
    (hIA : I ⊆ A) (hI : I.Nonempty) :
    P.δ (A ∪ {z}) + P.δ I ≤ P.δ A + P.δ (I ∪ {z}) := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hA : A.Nonempty := ⟨i₀, hIA hi₀⟩
  have hAz : (A ∪ {z}).Nonempty := ⟨z, by simp⟩
  have hIz : (I ∪ {z}).Nonempty := ⟨z, by simp⟩
  set C : ℕ := 2 * I.card + 1 with hC
  have pos : ∀ {S : Finset J}, S.Nonempty → 0 < P.F (diag K S 2) := fun hS =>
    lt_of_lt_of_le one_pos (P.F_diag_ge_one hS one_le_two)
  have key : P.F (diag K (A ∪ {z}) 2) * P.F (diag K I 2) ≤
      P.F (diag K A 2) * P.F (diag K (I ∪ {z}) 2) := by
    refine le_of_pow_le_poly (D := P.F (diag K (I ∪ {z}) C))
      (mul_nonneg (P.nonneg _) (P.nonneg _)) 0 fun m _ => ?_
    have hq : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1 := P.F_copy_le' (z := z) hIA hi₀ hq
    have hL : 2 * I.card * (2 ^ m - 1) + 1 ≤ C * 2 ^ m := by
      rw [hC, Nat.mul_sub, mul_one, add_mul, one_mul]
      have : 2 * I.card ≤ 2 * I.card * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have h2 := P.mono _ _ (diag_restricts_le (K := K) hIz hL)
    rw [P.F_diag_mul_s] at h2
    rw [mul_pow, mul_pow, pow_zero, mul_one, ← P.F_diag_pow_s, ← P.F_diag_pow_s, ← P.F_diag_pow_s,
      ← P.F_diag_pow_s]
    calc P.F (diag K (A ∪ {z}) (2 ^ m)) * P.F (diag K I (2 ^ m))
        ≤ P.F (diag K A (2 ^ m)) * P.F (diag K (I ∪ {z}) (2 * I.card * (2 ^ m - 1) + 1)) := h1
      _ ≤ P.F (diag K A (2 ^ m)) * (P.F (diag K (I ∪ {z}) C) * P.F (diag K (I ∪ {z}) (2 ^ m))) :=
          mul_le_mul_of_nonneg_left h2 (P.nonneg _)
      _ = _ := by ring
  have hl := Real.logb_le_logb_of_le one_lt_two (mul_pos (pos hAz) (pos ⟨i₀, hi₀⟩)) key
  rw [Real.logb_mul (pos hAz).ne' (pos ⟨i₀, hi₀⟩).ne',
    Real.logb_mul (pos hA).ne' (pos hIz).ne'] at hl
  exact hl

/-- T18（体の限定なし）。 -/
theorem SpectralPoint.delta_telescope' (P : SpectralPoint K J) {A I : Finset J}
    (hIA : I ⊆ A) (hI : I.Nonempty) (C : Finset J) :
    P.δ (A ∪ C) + P.δ I ≤ P.δ A + P.δ (I ∪ C) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert z C _ ih =>
    have hs := P.delta_step' z (Finset.union_subset_union hIA (subset_refl C))
      (hI.mono Finset.subset_union_left)
    have e1 : A ∪ insert z C = A ∪ C ∪ {z} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have e2 : I ∪ insert z C = I ∪ C ∪ {z} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e1, e2]
    linarith

/-- T19（劣モジュラ性、体の限定なし）：`A ∩ B ≠ ∅` のとき `δ(A ∪ B) + δ(A ∩ B) ≤ δ(A) + δ(B)`。 -/
theorem SpectralPoint.delta_submodular' (P : SpectralPoint K J) {A B : Finset J}
    (hAB : (A ∩ B).Nonempty) :
    P.δ (A ∪ B) + P.δ (A ∩ B) ≤ P.δ A + P.δ B := by
  have h := P.delta_telescope' Finset.inter_subset_left hAB B
  rwa [Finset.union_eq_right.mpr Finset.inter_subset_right] at h

/-- どの spectral point も `Shared` の 5 条項を満たす（体の限定なし）。 -/
theorem spectral_shared' (P : SpectralPoint K J) : Shared P.d P.δ where
  mono := fun _ _ h => P.delta_mono' h
  submod := fun _ _ h => P.delta_submodular' h
  two := fun a b _ => P.delta_pair a b
  three := fun a b z _ _ _ => P.two_delta_le_perimeter a b z
  symm := P.d_comm

/-- 5 点の不等式（体の限定なし）。 -/
theorem spectral_five_point' (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q) :
    2 * P.δ {a₁, a₂, a₃} + P.d p q ≤
      (P.d a₁ p + P.d a₁ q) + (P.d a₂ p + P.d a₂ q) + (P.d a₃ p + P.d a₃ q) :=
  five_point (spectral_shared' P) h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq

end Descent

/-- 実体：2 元体 `ZMod 2` の上、5 者の切断ランクの点は spectral point で、5 条項を満たす。 -/
theorem spectral_shared_witness_zmod2 : ∃ P : SpectralPoint (ZMod 2) (Fin 5), Shared P.d P.δ :=
  ⟨cutRankPoint (ZMod 2) {0} ⟨0, by simp⟩ ⟨1, by decide⟩, spectral_shared' _⟩

/-- 実体：`ZMod 2` の上の 5 点の不等式（切断ランクの点）。 -/
theorem spectral_five_point_zmod2 :
    2 * (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).δ {0, 1, 2} +
        (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 3 4 ≤
      ((cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 0 3 +
        (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 0 4) +
      ((cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 1 3 +
        (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 1 4) +
      ((cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 2 3 +
        (cutRankPoint (ZMod 2) ({0} : Finset (Fin 5)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 2 4) :=
  spectral_five_point' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! # 追記：ω（行列の掛け算の指数）の述語と「周長 ≤ ω × 共有の値段」の証明

出典：intro.tex L151–153（3 本の独立な線の三角形が行列の掛け算を表し、その漸近階数の上界が
3 本の線の値段を縛る）。原典には ω の定義式そのものは無いので、`OmegaLE` は Strassen の標準的な
定義（`⟨q,q,q⟩` の階数が `q^{τ+ε}` 以下）を、3 者 `{a, b, z}` 上の対角テンソルへの制限で述べ直したもの。

原典に無い限定（備考）:
* `HasRankLE.restricts_diag` は `J` が空でないことを仮定する（`J` が空だと対角テンソルの唯一の値が 1 で、
  階数 `r` の和の値 `r` と合わない）。
* `OmegaLE` は係数体 `K` と 3 者 `a, b, z` に依存する。`J` の他の当事者は `MM` でも
  `diag K {a, b, z} r` でも次元 1 で、制限の行列は 1×1 になる。`a, b, z` が相異なることは定義には入れていない。
* `omega_of_book_spectral` は体に限定を置かない（`spectral_five_point'` 経由）。
-/

section Omega

/-- 一般形：`S` 上の対角テンソルへの制限。`T` が `σ`（大きさ `r`）で添字づけた単純テンソルの和で、
`S` の外の当事者の因子が `s` によらなければ、`T` は `diag K S r` の制限。 -/
theorem restricts_diag_of_decomp {S : Finset J} (hS : S.Nonempty) {n : J → ℕ} {r : ℕ}
    {σ : Type*} [Fintype σ] (e : σ ≃ Fin r) (T : Tensor K n) (v : σ → ∀ j, Fin (n j) → K)
    (w : ∀ j, Fin (n j) → K) (hw : ∀ j, j ∉ S → ∀ s, v s j = w j)
    (hT : ∀ i, T i = ∑ s, ∏ j, v s j (i j)) :
    Restricts T (diag K S r) := by
  have hlt : ∀ j, j ∈ S → ∀ k : Fin (diagShape S r j), (k : ℕ) < r := by
    intro j hj k; have := k.2; simp only [diagShape, hj, if_true] at this; exact this
  let A : ∀ j, Matrix (Fin (n j)) (Fin (diagShape S r j)) K :=
    fun j x k => if h : j ∈ S then v (e.symm ⟨k, hlt j h k⟩) j x else w j x
  refine ⟨A, fun i' => ?_⟩
  rw [contract_of_sum (diag K S r) (range r) (fun s j k => dker S s j k) (diag_eq_sum hS le_rfl)
    A i', Finset.sum_range, hT, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · have hx : (s : ℕ) < diagShape S r j := by simp only [diagShape, hj, if_true]; exact s.2
    rw [Fintype.sum_eq_single (⟨s, hx⟩ : Fin (diagShape S r j))]
    · simp [A, dker, hj]
    · intro k hk
      have : (k : ℕ) ≠ s := fun h => hk (Fin.ext h)
      simp [A, dker, hj, this]
  · rw [sum_fin_one (by simp [diagShape, hj])]
    simp [A, dker, hj, hw j hj]

/-- テンソルの階数 `≤ r`：`r` 個の単純テンソル（当事者ごとのベクトルの積）の和で書ける。 -/
def HasRankLE {n : J → ℕ} (T : Tensor K n) (r : ℕ) : Prop :=
  ∃ v : Fin r → ∀ j, Fin (n j) → K, ∀ i, T i = ∑ s, ∏ j, v s j (i j)

/-- 階数 `r` 以下なら、全員が共有する大きさ `r` の対角テンソルの制限（原典に無い限定：`J` が空でない）。 -/
theorem HasRankLE.restricts_diag [Nonempty J] {n : J → ℕ} {T : Tensor K n} {r : ℕ}
    (h : HasRankLE T r) : Restricts T (diag K Finset.univ r) := by
  obtain ⟨v, hv⟩ := h
  exact restricts_diag_of_decomp Finset.univ_nonempty (Equiv.refl _) T v (fun _ _ => 0)
    (fun j hj => absurd (Finset.mem_univ j) hj) hv

variable (K) in
/-- 3 者 `a, b, z` の行列の掛け算のテンソル：三角形の 3 本の線（intro.tex L151）。
当事者 `j` の局所添字は `((ab の線, bz の線), za の線)` の対。 -/
def MM (a b z : J) (q : ℕ) :
    Tensor K (fun j => diagShape ({a, b} : Finset J) q j * diagShape ({b, z} : Finset J) q j *
      diagShape ({z, a} : Finset J) q j) :=
  tprod (tprod (wire K a b q) (wire K b z q)) (wire K z a q)

/-- 標準の行列の掛け算テンソル `⟨q,q,q⟩` の成分：当事者 a の添字 `(i, j)`、b の `(k, l)`、z の `(m, p)` に
対して `[j = k][l = m][p = i]`。 -/
def mmStd (x y w : ℕ × ℕ) : K := if x.2 = y.1 ∧ y.2 = w.1 ∧ w.2 = x.1 then 1 else 0

/-- 三角形の線は標準の `⟨q,q,q⟩` と添字の付け替えで一致する：当事者 a の添字を `(za の線, ab の線)`、
b を `(ab の線, bz の線)`、z を `(bz の線, za の線)` と読む（局所空間の対への分解は `finProdFinEquiv`）。 -/
theorem MM_eq_std (a b z : J) (q : ℕ) (i : ∀ j, Fin (diagShape ({a, b} : Finset J) q j *
      diagShape ({b, z} : Finset J) q j * diagShape ({z, a} : Finset J) q j)) :
    MM K a b z q i =
      mmStd ((finProdFinEquiv.symm (i a)).2.val,
          (finProdFinEquiv.symm (finProdFinEquiv.symm (i a)).1).1.val)
        ((finProdFinEquiv.symm (finProdFinEquiv.symm (i b)).1).1.val,
          (finProdFinEquiv.symm (finProdFinEquiv.symm (i b)).1).2.val)
        ((finProdFinEquiv.symm (finProdFinEquiv.symm (i z)).1).2.val,
          (finProdFinEquiv.symm (i z)).2.val) := by
  simp only [MM, tprod, wire_apply, mmStd, ite_one_mul_ite_one]
  exact if_congr (by tauto) rfl rfl

theorem wire_eq_sum_fin (a b : J) (q : ℕ) (i : ∀ j, Fin (diagShape ({a, b} : Finset J) q j)) :
    wire K a b q i = ∑ s : Fin q, ∏ j, dker (K := K) {a, b} s j (i j) := by
  rw [← Finset.sum_range (fun s => ∏ j, dker (K := K) {a, b} s j (i j))]
  exact diag_eq_sum ⟨a, by simp⟩ le_rfl i

theorem MM_eq_sum (a b z : J) (q : ℕ) (i : ∀ j, Fin (diagShape ({a, b} : Finset J) q j *
      diagShape ({b, z} : Finset J) q j * diagShape ({z, a} : Finset J) q j)) :
    MM K a b z q i = ∑ s : (Fin q × Fin q) × Fin q, ∏ j,
      (dker (K := K) {a, b} s.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm (i j)).1).1 *
        dker (K := K) {b, z} s.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm (i j)).1).2) *
      dker (K := K) {z, a} s.2 j (finProdFinEquiv.symm (i j)).2 := by
  unfold MM
  rw [tprod_eq_sum _ _ (univ : Finset (Fin q × Fin q)) (univ : Finset (Fin q))
    (fun s j k => dker (K := K) {a, b} s.1 j (finProdFinEquiv.symm k).1 *
      dker (K := K) {b, z} s.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) {z, a} s j k) ?_ (wire_eq_sum_fin z a q)]
  · simp only [Finset.univ_product_univ]
  · intro i'
    rw [tprod_eq_sum _ _ univ univ (fun (s : Fin q) j k => dker (K := K) {a, b} s j k)
      (fun (s : Fin q) j k => dker (K := K) {b, z} s j k) (wire_eq_sum_fin a b q)
      (wire_eq_sum_fin b z q)]
    simp only [Finset.univ_product_univ]

/-- 自明な上界：三角形の線は大きさ `q^3` の 3 者対角テンソルの制限。 -/
theorem MM_restricts_diag_cube (a b z : J) (q : ℕ) :
    Restricts (MM K a b z q) (diag K {a, b, z} (q ^ 3)) := by
  refine restricts_diag_of_decomp ⟨a, by simp⟩
    (((finProdFinEquiv.prodCongr (Equiv.refl (Fin q))).trans finProdFinEquiv).trans
      (finCongr (show q * q * q = q ^ 3 by ring))) (MM K a b z q)
    (fun (s : (Fin q × Fin q) × Fin q) j x =>
      (dker (K := K) {a, b} s.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1 *
        dker (K := K) {b, z} s.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2) *
      dker (K := K) {z, a} s.2 j (finProdFinEquiv.symm x).2)
    (fun _ _ => 1) ?_ (MM_eq_sum a b z q)
  intro j hj s
  have h1 : j ∉ ({a, b} : Finset J) := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto
  have h2 : j ∉ ({b, z} : Finset J) := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto
  have h3 : j ∉ ({z, a} : Finset J) := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto
  funext x
  simp only [dker, h1, h2, h3, if_false, mul_one]

variable (K) in
/-- 「行列の掛け算の指数 ≤ τ」：どの `ε > 0` にも `q₀` があり、`q ≥ q₀` なら、三角形の線 `MM q` が
大きさ `r ≤ q^{τ+ε}` の 3 者 `{a, b, z}` の対角テンソルの制限になる（`⟨q,q,q⟩` の階数 `≤ q^{τ+ε}`）。 -/
def OmegaLE (a b z : J) (τ : ℝ) : Prop :=
  ∀ ε > 0, ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ r : ℕ, (r : ℝ) ≤ (q : ℝ) ^ (τ + ε) ∧
    Restricts (MM K a b z q) (diag K {a, b, z} r)

/-- 実体：`OmegaLE 3`（`r = q^3`）。 -/
theorem omegaLE_three (a b z : J) : OmegaLE K a b z 3 := by
  intro ε hε
  refine ⟨1, fun q hq => ⟨q ^ 3, ?_, MM_restricts_diag_cube a b z q⟩⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hq1 (by push_cast; linarith)

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- `F(MM q) = q^{d(a,b) + d(b,z) + d(z,a)}`。 -/
theorem F_MM (a b z : J) {q : ℕ} (hq : 1 ≤ q) :
    P.F (MM K a b z q) = (q : ℝ) ^ (P.d a b + P.d b z + P.d z a) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold MM
  rw [P.mul, P.mul, P.F_wire_eq_rpow a b hq, P.F_wire_eq_rpow b z hq, P.F_wire_eq_rpow z a hq,
    ← Real.rpow_add hq', ← Real.rpow_add hq']

theorem F_diag_zero {S : Finset J} (hS : S.Nonempty) : P.F (diag K S 0) = 0 := by
  obtain ⟨j₀, hj₀⟩ := hS
  have : diag K S 0 = 0 := by
    funext i
    exact absurd (i j₀).2 (by simp [diagShape, hj₀])
  rw [this, P.zero]

/-- 主定理：`OmegaLE τ` のもとで、どの spectral point でも周長 `≤ τ · δ({a, b, z})`。 -/
theorem perimeter_le_omega_delta {a b z : J} {τ : ℝ} (hω : OmegaLE K a b z τ) :
    P.d a b + P.d b z + P.d z a ≤ τ * P.δ {a, b, z} := by
  have hD : 0 ≤ P.δ {a, b, z} := P.delta_nonneg _
  have key : ∀ ε > 0, P.d a b + P.d b z + P.d z a ≤ (τ + ε) * P.δ {a, b, z} := by
    intro ε hε
    obtain ⟨q₀, hq₀⟩ := hω ε hε
    obtain ⟨r, hr, hres⟩ := hq₀ (max q₀ 2) (le_max_left _ _)
    have hq2 : 2 ≤ max q₀ 2 := le_max_right _ _
    have hq1 : (1 : ℝ) < (max q₀ 2 : ℕ) := by exact_mod_cast (by omega : 1 < max q₀ 2)
    have hq0 : (0 : ℝ) < (max q₀ 2 : ℕ) := by linarith
    have hm := P.mono _ _ hres
    rw [P.F_MM a b z (by omega)] at hm
    rcases Nat.eq_zero_or_pos r with h0 | hrpos
    · subst h0
      rw [P.F_diag_zero ⟨a, by simp⟩] at hm
      exact absurd hm (not_le.mpr (Real.rpow_pos_of_pos hq0 _))
    · rw [P.F_diag_eq_rpow ⟨a, by simp⟩ hrpos] at hm
      have h2 : (r : ℝ) ^ P.δ {a, b, z} ≤ (((max q₀ 2 : ℕ) : ℝ) ^ (τ + ε)) ^ P.δ {a, b, z} :=
        Real.rpow_le_rpow (by positivity) hr hD
      rw [← Real.rpow_mul hq0.le] at h2
      exact (Real.rpow_le_rpow_left_iff hq1).mp (hm.trans h2)
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  have h := key (ε' / (P.δ {a, b, z} + 1)) (by positivity)
  have : ε' / (P.δ {a, b, z} + 1) * P.δ {a, b, z} ≤ ε' := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

end SpectralPoint

/-- `OmegaLE τ` なら `2 ≤ τ`。切断 `{a}` の切断ランクの点で `δ({a, b, z}) ≥ d(a, b) = 1 > 0` を使う。 -/
theorem two_le_of_omegaLE {a b z : J} (hab : a ≠ b) {τ : ℝ} (hω : OmegaLE K a b z τ) : 2 ≤ τ := by
  let P := cutRankPoint K {a} ⟨a, by simp⟩ ⟨b, by simp [Ne.symm hab]⟩
  have hd : P.d a b = 1 := by
    show Real.logb 2 ((cutRank {a} (wire K a b 2) : ℕ) : ℝ) = 1
    rw [cutRank_wire_sep (by simp) (by simp [Ne.symm hab])]
    simp
  have hD : 1 ≤ P.δ {a, b, z} := by
    have := P.delta_mono' (S' := {a, b}) (S := {a, b, z})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    rwa [P.delta_pair, hd] at this
  have h1 := P.perimeter_le_omega_delta hω
  have h2 := P.two_delta_le_perimeter a b z
  by_contra hlt
  have hlt' : τ < 2 := not_le.mp hlt
  nlinarith

/-- つなぎ（`omega_of_book` の spectral point 版）：`OmegaLE τ` で、spectral point `P` の距離が「本」の
5 点の配置（先端どうし `2h`、先端と背 `√(h² + s²)`、背どうし `2s`、`s = h√2/4`）に一致するなら `3/√2 ≤ τ`。

注意：この配置を実現する spectral point が存在するかは未解決。存在しなければこの定理は空。
体についての限定は無い。 -/
theorem omega_of_book_spectral (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h1p : a₁ ≠ p) (h1q : a₁ ≠ q)
    (h23 : a₂ ≠ a₃) (h2p : a₂ ≠ p) (h2q : a₂ ≠ q)
    (h3p : a₃ ≠ p) (h3q : a₃ ≠ q) (hpq : p ≠ q)
    {τ : ℝ} (hω : OmegaLE K a₁ a₂ a₃ τ) {h : ℝ} (hh : 0 < h)
    (d12 : P.d a₁ a₂ = 2 * h) (d13 : P.d a₁ a₃ = 2 * h) (d23 : P.d a₂ a₃ = 2 * h)
    (d1p : P.d a₁ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d2p : P.d a₂ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d3p : P.d a₃ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d1q : P.d a₁ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d2q : P.d a₂ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d3q : P.d a₃ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (dpq : P.d p q = 2 * (h * Real.sqrt 2 / 4)) :
    3 / Real.sqrt 2 ≤ τ := by
  have hper := P.perimeter_le_omega_delta hω
  rw [P.d_comm a₃ a₁, d12, d23, d13] at hper
  have h5 := spectral_five_point' P h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq
  rw [d1p, d2p, d3p, d1q, d2q, d3q, dpq] at h5
  have hD := P.delta_nonneg {a₁, a₂, a₃}
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : h ^ 2 + (h * t / 4) ^ 2 = (3 * h * t / 4) ^ 2 := by
    linear_combination (-(h ^ 2) / 2) * ht2
  rw [hsq, Real.sqrt_sq (by positivity)] at h5
  have hb : P.δ {a₁, a₂, a₃} ≤ 2 * h * t := by nlinarith
  rw [div_le_iff₀ ht0]
  rcases le_or_gt 0 τ with hτ | hτ
  · have := mul_le_mul_of_nonneg_left hb hτ
    nlinarith
  · have := mul_nonpos_of_nonpos_of_nonneg hτ.le hD
    linarith

end Omega


/-! # 追記：1 者を足す延長（prices.tex 281–288 行）

ここから下は追記部分。上の複製部分は `TensorFinite.lean` と同じで、名前空間だけを
`DIMENTION.SpectralCurvature` に変えた。

* 新しい者は `none : Option J`（原典の `p`）。`extShape n` は `none` で次元 1、`some j` で `n j`。
* `embed T`（原典の `ι T`）は新しい者に自明な脚を付けたテンソル。
* `SpectralPoint.restrictF P'`：`Option J` 上の spectral point `P'` を古いテンソルに当てた値 `T ↦ P'(ι T)`。
* `Extends P' P`（原典 284–285 行）：すべての古いテンソルで `P'(ι T) = P(T)`。
* 実体：`cutRank_embed`・`cutRank_extends`（切断 `C` の切断ランクの点は、切断 `C.map some` の
  切断ランクの点に延長される）。

原典にない限定・計画書との違い（備考）:
* 新しい者の型を `Option J` に固定した（原典は「追加の者 p」）。
* 計画書（PLAN_CURVATURE.md §6.1 D6）と依頼の「`Option J` 上の spectral point を J に制限すると
  spectral point になる」は、正規化なしでは成り立たない。`restrictF` は非負・単調・乗法的・単位 1・
  零 0・劣加法的（`restrictF_*`）だが、加法性は一般に崩れる（反例 `restrict_not_additive`：
  切断 `{none}` の切断ランクでは `ι` の像がすべて階数 1 以下）。原典は部分集合への制限を
  `G^{1/e}`（`e = δ(S)`）で正規化し、加法性を n 乗の極限で示す（prices.tex 87–107 行）。
  その正規化と極限はここでは形式化していない。加法性を仮定すれば spectral point になる
  （`restrictOfAdd`）。延長 `Extends P' P` があれば加法性は自動的に成り立つ（`Extends.restrict_add`）。
* `restrictF_add_le`・`restrict_not_additive` は `J` が空でないことを仮定する（`J` が空だと
  spectral point が無い：`SpectralPoint.nonempty`）。
-/
section Extend

/-- 新しい者 `none` では次元 1、古い者 `some j` では `n j`。 -/
def extShape (n : J → ℕ) : Option J → ℕ := fun o => Option.elim o 1 n

/-- 原典の `ι`：新しい者に自明な脚を付ける。 -/
def embed {n : J → ℕ} (T : Tensor K n) : Tensor K (extShape n) := fun i => T (fun j => i (some j))

/-- `Option J` 上の添字の組と `J` 上の添字の組の対応（`none` の成分は `Fin 1`）。 -/
def optEquiv (n : J → ℕ) : (∀ o : Option J, Fin (extShape n o)) ≃ (∀ j, Fin (n j)) where
  toFun i j := i (some j)
  invFun x o := match o with
    | none => ⟨0, by simp [extShape]⟩
    | some j => x j
  left_inv i := by
    funext o
    cases o with
    | none => exact Subsingleton.elim (α := Fin 1) _ _
    | some j => rfl
  right_inv x := rfl

/-- 制限は `ι` で保たれる（新しい者では `1 × 1` の単位行列）。 -/
theorem Restricts.embed {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) : Restricts (embed T') (embed T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun o => match o with
    | none => fun _ _ => 1
    | some j => A j, fun i' => ?_⟩
  rw [← (optEquiv n).symm.sum_comp]
  simp only [DIMENTION.SpectralCurvature.embed, Fintype.prod_option, one_mul]
  rw [hA]
  rfl

theorem embed_add {n : J → ℕ} (X Y : Tensor K n) : embed (X + Y) = embed X + embed Y := rfl

theorem embed_zero (n : J → ℕ) : embed (0 : Tensor K n) = 0 := rfl

theorem embed_tprod_restricts {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (embed (tprod T S)) (tprod (embed T) (embed S)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem tprod_embed_restricts {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (tprod (embed T) (embed S)) (embed (tprod T S)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem embed_unit_restricts : Restricts (embed (unitT K (J := J))) (unitT K (J := Option J)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem unit_embed_restricts : Restricts (unitT K (J := Option J)) (embed (unitT K (J := J))) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

namespace SpectralPoint

/-- `Option J` 上の spectral point を古いテンソルに当てた値 `T ↦ P'(ι T)`。 -/
noncomputable def restrictF (P' : SpectralPoint K (Option J)) {n : J → ℕ} (T : Tensor K n) : ℝ :=
  P'.F (embed T)

variable (P' : SpectralPoint K (Option J))

theorem restrictF_nonneg {n : J → ℕ} (T : Tensor K n) : 0 ≤ P'.restrictF T := P'.nonneg _

theorem restrictF_mono {n' n : J → ℕ} {T' : Tensor K n'} {T : Tensor K n} (h : Restricts T' T) :
    P'.restrictF T' ≤ P'.restrictF T := P'.mono _ _ h.embed

theorem restrictF_mul {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    P'.restrictF (tprod T S) = P'.restrictF T * P'.restrictF S := by
  unfold restrictF
  rw [← P'.mul]
  exact le_antisymm (P'.mono _ _ (embed_tprod_restricts T S))
    (P'.mono _ _ (tprod_embed_restricts T S))

theorem restrictF_unit : P'.restrictF (unitT K (J := J)) = 1 := by
  unfold restrictF
  rw [← P'.unit]
  exact le_antisymm (P'.mono _ _ embed_unit_restricts) (P'.mono _ _ unit_embed_restricts)

theorem restrictF_zero (n : J → ℕ) : P'.restrictF (0 : Tensor K n) = 0 := by
  unfold restrictF; rw [embed_zero]; exact P'.zero _

/-- 劣加法性 `P'(ι(T ⊕ S)) ≤ P'(ι T) + P'(ι S)`（`J` が空でないとき）。 -/
theorem restrictF_add_le [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    P'.restrictF (dsum T S) ≤ P'.restrictF T + P'.restrictF S := by
  unfold restrictF
  rw [dsum_eq_pad, embed_add]
  exact (P'.F_add_le _ _).trans (add_le_add (P'.mono _ _ (padL_restricts T m).embed)
    (P'.mono _ _ (padR_restricts n S).embed))

/-- 加法性があれば `restrictF` は `J` 上の spectral point。 -/
noncomputable def restrictOfAdd
    (hadd : ∀ {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m),
      P'.restrictF (dsum T S) = P'.restrictF T + P'.restrictF S) : SpectralPoint K J where
  F := fun T => P'.restrictF T
  nonneg := fun T => P'.restrictF_nonneg T
  mono := fun _ _ h => P'.restrictF_mono h
  mul := fun T S => P'.restrictF_mul T S
  add := fun T S => hadd T S
  unit := P'.restrictF_unit
  zero := fun n => P'.restrictF_zero n

end SpectralPoint

/-- 延長（原典 284–285 行）：すべての古いテンソルで `P'(ι T) = P(T)`。 -/
def Extends (P' : SpectralPoint K (Option J)) (P : SpectralPoint K J) : Prop :=
  ∀ {n : J → ℕ} (T : Tensor K n), P'.F (embed T) = P.F T

theorem Extends.restrict_add {P' : SpectralPoint K (Option J)} {P : SpectralPoint K J}
    (h : Extends P' P) {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    P'.restrictF (dsum T S) = P'.restrictF T + P'.restrictF S := by
  simp only [SpectralPoint.restrictF]; rw [h, h, h, P.add]

/-! ## 実体：切断ランクの点の延長 -/

/-- 一般の行と列の選び方による部分行列の階数は、元の行列の階数以下。 -/
theorem rank_submatrix_le' {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq m] [DecidableEq n] (A : Matrix m n K) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).rank ≤ A.rank := by
  have h : A.submatrix f g = (Matrix.of fun i k => if f i = k then (1 : K) else 0) * A *
      (Matrix.of fun k j => if g j = k then (1 : K) else 0) := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_mul, ite_mul]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- `ι T` の平坦化（切断 `C.map some`）は `T` の平坦化（切断 `C`）の行と列の付け替え。 -/
theorem flatten_embed (C : Finset J) {n : J → ℕ} (T : Tensor K n) :
    flatten (C.map Function.Embedding.some) (embed T) =
      (flatten C T).submatrix
        (fun r j => r ⟨some j.1, Finset.mem_map_of_mem _ j.2⟩)
        (fun c j => c ⟨some j.1, by simpa using j.2⟩) := by
  ext r c
  simp only [flatten, embed, Matrix.submatrix_apply]
  congr 1
  funext j
  by_cases hj : j ∈ C
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj]

/-- 行の持ち上げ（`none` は切断 `C.map some` の行に現れない）。 -/
def liftRow (C : Finset J) (n : J → ℕ) (r : ∀ j : {j // j ∈ C}, Fin (n j)) :
    ∀ o : {o // o ∈ C.map Function.Embedding.some}, Fin (extShape n o.1) := fun o =>
  match o with
  | ⟨none, h⟩ => absurd h (by simp)
  | ⟨some j, h⟩ => r ⟨j, by simpa using h⟩

/-- 列の持ち上げ（`none` の成分は `Fin 1` の 0）。 -/
def liftCol (C : Finset J) (n : J → ℕ) (c : ∀ j : {j // j ∉ C}, Fin (n j)) :
    ∀ o : {o // o ∉ C.map Function.Embedding.some}, Fin (extShape n o.1) := fun o =>
  match o with
  | ⟨none, _⟩ => ⟨0, by simp [extShape]⟩
  | ⟨some j, h⟩ => c ⟨j, by simpa using h⟩

theorem flatten_of_embed (C : Finset J) {n : J → ℕ} (T : Tensor K n) :
    flatten C T = (flatten (C.map Function.Embedding.some) (embed T)).submatrix
      (liftRow C n) (liftCol C n) := by
  ext r c
  simp only [flatten, embed, Matrix.submatrix_apply]
  congr 1
  funext j
  by_cases hj : j ∈ C
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj, liftRow]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hj, liftCol]

/-- 切断ランクは `ι` で変わらない（切断 `C` を `C.map some` に移す）。 -/
theorem cutRank_embed (C : Finset J) {n : J → ℕ} (T : Tensor K n) :
    cutRank (C.map Function.Embedding.some) (embed T) = cutRank C T := by
  unfold cutRank
  apply le_antisymm
  · rw [flatten_embed]; exact rank_submatrix_le' _ _ _
  · conv_lhs => rw [flatten_of_embed]
    exact rank_submatrix_le' _ _ _

/-- 実体：切断 `C` の切断ランクの点は、切断 `C.map some` の切断ランクの点に延長される。 -/
theorem cutRank_extends (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C) :
    Extends (cutRankPoint K (C.map Function.Embedding.some) (hC.map) ⟨none, by simp⟩)
      (cutRankPoint K C hC hC') := by
  intro n T
  show (cutRank _ (embed T) : ℝ) = (cutRank C T : ℝ)
  rw [cutRank_embed]

/-- 反例：切断 `{none}` の切断ランクの点を古いテンソルに当てると、`ι` の像の行は 1 本なので
値は 1 以下になり、`unit ⊕ unit` で加法性が崩れる。 -/
theorem restrict_not_additive [Nonempty J] :
    let P' := cutRankPoint K ({none} : Finset (Option J)) ⟨none, by simp⟩
      ⟨some (Classical.arbitrary J), by simp⟩
    P'.restrictF (dsum (unitT K (J := J)) (unitT K)) ≠
      P'.restrictF (unitT K (J := J)) + P'.restrictF (unitT K (J := J)) := by
  intro P'
  have hle : P'.restrictF (dsum (unitT K (J := J)) (unitT K)) ≤ 1 := by
    show (cutRank ({none} : Finset (Option J)) (embed (dsum (unitT K (J := J)) (unitT K))) : ℝ) ≤ 1
    have : cutRank ({none} : Finset (Option J)) (embed (dsum (unitT K (J := J)) (unitT K))) ≤ 1 := by
      unfold cutRank
      refine (Matrix.rank_le_card_height _).trans (le_of_eq ?_)
      rw [Fintype.card_pi]
      refine Finset.prod_eq_one fun o _ => ?_
      obtain ⟨o, ho⟩ := o
      simp only [Finset.mem_singleton] at ho
      subst ho
      rfl
    exact_mod_cast this
  rw [P'.restrictF_unit]
  intro h
  rw [h] at hle
  norm_num at hle

end Extend



/-! # 片端の凸性（原典 prices.tex L450–491 の補題「One index」、線の場合）

原典の証明（L459–486）を自分の言葉で書き直したもの。`oneSided_convex` が仮定に取っていた
分解不等式 `DecompIneq` を、spectral point の公理（`mono`・`mul`・`add`）と線のテンソルから実際に出す。

* `OneIndex.wire_split`（L459–468）：`E_zC(Q) ⊗ E_AB(R)` は 2 つの配列 `arrOne`・`arrTwo` の和。
  成分はそれぞれ `(D_k L_i)_{βα}`・`(L_i D_k)_{βα}` で、外積の恒等式
  `D_k L_i + L_i D_k = δ_{ik} I`（L427–448、`anticomm_apply`）から和が元の線になる。
* `OneIndex.arrOne_restricts`・`arrTwo_restricts`（L469–479）：各配列は 3 本の線の積
  `(E_zB(Q) ⊗ E_AC(R)) ⊗ E_CB(R₊)`・`(E_zA(Q) ⊗ E_AC(R₋)) ⊗ E_CB(R)` からの制限。
* `SpectralPoint.F_wire_split`（L482–486）：上の 2 つと `F_add_le`・`mono`・`mul` から
  `Q^{d(z,C)} R^{d(A,B)} ≤ Q^{d(z,B)} R^{d(A,C)} R₊^{d(C,B)} + Q^{d(z,A)} R₋^{d(A,C)} R^{d(C,B)}`。
* `SpectralPoint.decompIneq_of_between`：これを `R^{t}` で割って `DecompIneq` の形にする。
* `SpectralPoint.oneIndex_wire`（L450–453 と L487–491）：仮定なしの片端の凸性。
* `Extends.oneIndex_wire`：延長 `P'` で足した点 `C = none` に当てた形。
* `oneIndex_wire_witness`：切断ランクの点での実例。

原典にない限定（すべて docstring に再掲）：
* 印の付いた一般のテンソル `T` ではなく、線 `T_X = E_{zX}` の場合だけを扱う。
* `z, A, B, C` は相異なる（原典は区別しない）。
* 原典の添字集合 `\binom{[Q]}{b}` を、`lvl Q b`（`powersetCard` の `equivFin` による番号付け）で
  `ℕ` の番号に置き換えている。
* 外積の部分（`sgn`・`Lm`・`Dm`・`anticomm_apply`・`DecompIneq`・`oneIndex_core`・`oneSided_convex` など）は
  写し（元：ExteriorIdentity.lean）。証明ごと写した。
-/

namespace OneIndex
open Filter Topology

/-! ## 写し（元：ExteriorIdentity.lean） -/
section ExtCopy
variable {R : Type*} [CommRing R] {N : ℕ}

/-- 基底の符号 `(-1)^{#{k ∈ S | k < i}}`。 -/
def sgn (i : Fin N) (S : Finset (Fin N)) : R := (-1) ^ (S.filter (· < i)).card

/-- 左外積 `e_i ∧ ·` の行列：`e_S ↦ sgn i S · e_{S ∪ {i}}`（`i ∉ S`）、`i ∈ S` なら 0。 -/
def Lm (i : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  fun T S => if i ∉ S ∧ T = insert i S then sgn i S else 0

/-- 縮約（第 `j` 双対基底）の行列：`e_S ↦ sgn j S · e_{S \ {j}}`（`j ∈ S`）、`j ∉ S` なら 0。 -/
def Dm (j : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  fun T S => if j ∈ S ∧ T = S.erase j then sgn j S else 0

theorem mul_Lm (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (i : Fin N) (T S : Finset (Fin N)) :
    (M * Lm i : Matrix _ _ R) T S = if i ∉ S then M T (insert i S) * sgn i S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ S
  · simp [Lm, h]
  · rw [if_pos h, Finset.sum_eq_single (insert i S)]
    · simp [Lm, h]
    · intro U _ hU; simp [Lm, hU]
    · simp

theorem mul_Dm (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (j : Fin N) (T S : Finset (Fin N)) :
    (M * Dm j : Matrix _ _ R) T S = if j ∈ S then M T (S.erase j) * sgn j S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j ∈ S
  · rw [if_pos h, Finset.sum_eq_single (S.erase j)]
    · simp [Dm, h]
    · intro U _ hU; simp [Dm, hU]
    · simp
  · simp [Dm, h]

theorem sgn_mul_self (i : Fin N) (S : Finset (Fin N)) : (sgn i S : R) * sgn i S = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem sgn_insert_self (i : Fin N) (S : Finset (Fin N)) : (sgn i (insert i S) : R) = sgn i S := by
  unfold sgn; rw [Finset.filter_insert, if_neg (lt_irrefl i)]

theorem sgn_erase_self (i : Fin N) (S : Finset (Fin N)) : (sgn i (S.erase i) : R) = sgn i S := by
  unfold sgn
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

theorem sgn_insert_ne {i : Fin N} (j : Fin N) {S : Finset (Fin N)} (hi : i ∉ S) :
    (sgn j (insert i S) : R) = (if i < j then -1 else 1) * sgn j S := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hi]), pow_succ]; ring
  · ring

theorem sgn_erase_ne {j : Fin N} (i : Fin N) {S : Finset (Fin N)} (hj : j ∈ S) :
    (sgn i (S.erase j) : R) = (if j < i then -1 else 1) * sgn i S := by
  have h := sgn_insert_ne (R := R) i (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at h
  rw [h, ← mul_assoc]
  split_ifs <;> ring

/-- 反交換関係 `D_j L_i + L_i D_j = δ_ij I` の成分の形（原典 (wire-exterior)）。 -/
theorem anticomm_apply (i j : Fin N) (T S : Finset (Fin N)) :
    (Dm j * Lm i + Lm i * Dm j : Matrix _ _ R) T S = if i = j ∧ T = S then 1 else 0 := by
  rw [Matrix.add_apply, mul_Lm, mul_Dm]
  by_cases hij : i = j
  · subst hij
    by_cases hS : i ∈ S
    · simp only [hS, not_true_eq_false, if_false, if_true, zero_add, true_and]
      unfold Lm
      rw [Finset.insert_erase hS, sgn_erase_self]
      by_cases hT : T = S <;> simp [hT, sgn_mul_self]
    · simp only [hS, not_false_eq_true, if_true, if_false, add_zero, true_and]
      unfold Dm
      rw [Finset.erase_insert hS, sgn_insert_self]
      by_cases hT : T = S <;> simp [hT, sgn_mul_self]
  · simp only [hij, false_and, if_false]
    by_cases hi : i ∈ S
    · simp only [hi, not_true_eq_false, if_false, zero_add]
      split_ifs with hj
      · unfold Lm
        rw [if_neg (by simp [Finset.mem_erase, hi, hij]), zero_mul]
      · rfl
    · by_cases hj : j ∈ S
      · simp only [hi, hj, not_false_eq_true, if_true]
        unfold Lm Dm
        rw [Finset.erase_insert_of_ne hij]
        by_cases hT : T = insert i (S.erase j)
        · rw [if_pos ⟨Finset.mem_insert_of_mem hj, hT⟩,
            if_pos ⟨by simp [Finset.mem_erase, hi], hT⟩, sgn_insert_ne j hi,
            sgn_erase_ne i hj]
          rcases lt_or_gt_of_ne hij with h | h
          · simp [h, not_lt_of_gt h]; ring
          · simp [h, not_lt_of_gt h]; ring
        · rw [if_neg (by tauto), if_neg (by tauto)]; ring
      · simp only [hi, hj, not_false_eq_true, if_true, if_false, add_zero]
        unfold Dm
        rw [if_neg (by simp [Finset.mem_insert, Ne.symm hij, hj]), zero_mul]

/-- 反交換関係 `D_j L_i + L_i D_j = δ_ij I`（行列の等式、原典 (wire-exterior)）。 -/
theorem anticomm (i j : Fin N) :
    (Dm j * Lm i + Lm i * Dm j : Matrix _ _ R) = if i = j then 1 else 0 := by
  ext T S
  rw [anticomm_apply]
  by_cases hij : i = j
  · simp [hij, Matrix.one_apply]
  · simp [hij]

/-- `Lm i` は次数を 1 上げる。 -/
theorem Lm_grade {i : Fin N} {T S : Finset (Fin N)} (h : (Lm i T S : R) ≠ 0) :
    T.card = S.card + 1 := by
  unfold Lm at h
  split_ifs at h with hc
  · rw [hc.2, Finset.card_insert_of_notMem hc.1]
  · exact absurd rfl h

/-- `Dm j` は次数を 1 下げる。 -/
theorem Dm_grade {j : Fin N} {T S : Finset (Fin N)} (h : (Dm j T S : R) ≠ 0) :
    T.card + 1 = S.card := by
  unfold Dm at h
  split_ifs at h with hc
  · rw [hc.2, Finset.card_erase_add_one hc.1]
  · exact absurd rfl h

/-- 次数 `b` の基底の数は `C(N, b)`（原典の `R = C(Q,b)`）。 -/
theorem card_degree (b : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = b)).card = N.choose b := by
  have : ((Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = b)) =
      Finset.powersetCard b (Finset.univ : Finset (Fin N)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## 二項係数の比 -/

/-- `R_+/R = (Q-b)/(b+1)`（原典 448 行）。 -/
theorem choose_succ_div {Q b : ℕ} (hb : b ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q : ℝ) - b) / (b + 1) := by
  have h := Nat.choose_succ_right_eq Q b
  have hpos : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hb
  have h' : (Q.choose (b + 1) : ℝ) * (b + 1) = Q.choose b * ((Q : ℝ) - b) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast [Nat.cast_sub hb] at this
    exact this
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  linarith

/-- `R_− / R = b/(Q-b+1)`（原典 448 行）。 -/
theorem choose_pred_div {Q b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ Q) :
    (Q.choose (b - 1) : ℝ) / Q.choose b = (b : ℝ) / ((Q : ℝ) - b + 1) := by
  have h := choose_succ_div (Q := Q) (b := b - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at h
  have hpos : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hb
  have hpos' : (0 : ℝ) < Q.choose (b - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc : ((b - 1 : ℕ) : ℝ) = b - 1 := by rw [Nat.cast_sub h1]; simp
  rw [hc] at h
  have hQb : (0 : ℝ) < (Q : ℝ) - b + 1 := by
    have : (b : ℝ) ≤ Q := by exact_mod_cast hb
    linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast h1
  rw [div_eq_div_iff hpos.ne' hQb.ne']
  rw [div_eq_div_iff hpos'.ne' (by linarith)] at h
  linarith

/-- 上下から `Q^s` の定数倍で挟まれれば `log_Q r → s`。 -/
theorem tendsto_logb_of_bounds {r : ℕ → ℝ} {s C : ℝ} (hC : 1 ≤ C)
    (h : ∀ᶠ Q : ℕ in atTop, (Q : ℝ) ^ s / C ≤ r Q ∧ r Q ≤ C * (Q : ℝ) ^ s) :
    Tendsto (fun Q : ℕ => Real.logb Q (r Q)) atTop (𝓝 s) := by
  have hlog : Tendsto (fun Q : ℕ => Real.log (Q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun Q : ℕ => Real.log C / Real.log Q) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hlog
  have hlo : Tendsto (fun Q : ℕ => s - Real.log C / Real.log Q) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub h0
  have hhi : Tendsto (fun Q : ℕ => s + Real.log C / Real.log Q) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add h0
  have hC0 : 0 < C := by linarith
  have hev : ∀ᶠ Q : ℕ in atTop, 2 ≤ Q := eventually_ge_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [h, hev] with Q hQ hQ2
    have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    have hL : 0 < Real.log Q := Real.log_pos (by linarith)
    have hp : 0 < (Q : ℝ) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have hr : 0 < r Q := lt_of_lt_of_le (div_pos hp hC0) hQ.1
    have hl := Real.log_le_log (div_pos hp hC0) hQ.1
    rw [Real.log_div hp.ne' hC0.ne', Real.log_rpow (by linarith)] at hl
    rw [Real.logb, le_div_iff₀ hL]
    have : (s - Real.log C / Real.log Q) * Real.log Q = s * Real.log Q - Real.log C := by
      field_simp
    linarith
  · filter_upwards [h, hev] with Q hQ hQ2
    have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    have hL : 0 < Real.log Q := Real.log_pos (by linarith)
    have hp : 0 < (Q : ℝ) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have hr : 0 < r Q := lt_of_lt_of_le (div_pos hp hC0) hQ.1
    have hl := Real.log_le_log hr hQ.2
    rw [Real.log_mul hC0.ne' hp.ne', Real.log_rpow (by linarith)] at hl
    rw [Real.logb, div_le_iff₀ hL]
    have : (s + Real.log C / Real.log Q) * Real.log Q = s * Real.log Q + Real.log C := by
      field_simp
    linarith

/-- 次数の選び方 `⌈Q^{1-σ}/2⌉`（`0 ≤ σ ≤ 1`）。 -/
noncomputable def lev (σ : ℝ) (Q : ℕ) : ℕ := ⌈(Q : ℝ) ^ (1 - σ) / 2⌉₊

/-- `lev σ Q` の評価：`1 ≤ b`, `b + 1 ≤ Q`, 比 `(Q-b)/(b+1)` は `Q^σ` の 10 倍以内、
比 `b/(Q-b+1)` は `Q^{-σ}` の 10 倍以内（`Q ≥ 4`）。 -/
theorem lev_bounds {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) {Q : ℕ} (hQ : 4 ≤ Q) :
    1 ≤ lev σ Q ∧ lev σ Q + 1 ≤ Q ∧
    ((Q : ℝ) ^ σ / 10 ≤ ((Q : ℝ) - lev σ Q) / (lev σ Q + 1) ∧
      ((Q : ℝ) - lev σ Q) / (lev σ Q + 1) ≤ 10 * (Q : ℝ) ^ σ) ∧
    ((Q : ℝ) ^ (-σ) / 10 ≤ (lev σ Q : ℝ) / ((Q : ℝ) - lev σ Q + 1) ∧
      (lev σ Q : ℝ) / ((Q : ℝ) - lev σ Q + 1) ≤ 10 * (Q : ℝ) ^ (-σ)) := by
  have hQ' : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  set x := (Q : ℝ) ^ (1 - σ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) (by linarith)
  have hxQ : x ≤ Q := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (Q : ℝ)) (by linarith) (show 1 - σ ≤ 1 by linarith)
    simpa using this
  set y := (Q : ℝ) ^ σ with hy
  set z := (Q : ℝ) ^ (-σ) with hz
  have hy0 : 0 < y := Real.rpow_pos_of_pos hQ0 σ
  have hz0 : 0 < z := Real.rpow_pos_of_pos hQ0 (-σ)
  have hyx : y * x = Q := by
    rw [hy, hx, ← Real.rpow_add hQ0]; simp
  have hzQ : z * Q = x := by
    rw [hz, hx]
    calc (Q : ℝ) ^ (-σ) * Q = (Q : ℝ) ^ (-σ) * (Q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (Q : ℝ) ^ (1 - σ) := by rw [← Real.rpow_add hQ0]; ring_nf
  set b := lev σ Q with hb
  have hblo : x / 2 ≤ b := Nat.le_ceil _
  have hbhi : (b : ℝ) < x / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [h] at hblo; simp at hblo; linarith)
  have hbQ : b + 1 ≤ Q := by
    have : (b : ℝ) + 1 < Q := by linarith
    exact_mod_cast this.le
  have hbQr : (b : ℝ) + 1 ≤ Q := by exact_mod_cast hbQ
  refine ⟨hb1, hbQ, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- 次数の列の存在（原典 (wire-binomial)、443–448 行）：各 `s ∈ [-1,1]` に `b(Q)` があり、
十分大きな `Q` で `1 ≤ b(Q) ≤ Q-1`、`log_Q(R_+/R) → s`、`log_Q(R_− / R) → -s`。 -/
theorem exists_level (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ b : ℕ → ℕ, (∀ᶠ Q : ℕ in atTop, 1 ≤ b Q ∧ b Q + 1 ≤ Q) ∧
      Tendsto (fun Q : ℕ => Real.logb Q ((Q.choose (b Q + 1) : ℝ) / Q.choose (b Q))) atTop (𝓝 s) ∧
      Tendsto (fun Q : ℕ => Real.logb Q ((Q.choose (b Q - 1) : ℝ) / Q.choose (b Q))) atTop
        (𝓝 (-s)) := by
  obtain ⟨hs1, hs2⟩ := hs
  rcases le_or_gt 0 s with h0 | h0
  · refine ⟨lev s, ?_, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 4] with Q hQ
      exact ⟨(lev_bounds h0 hs2 hQ).1, (lev_bounds h0 hs2 hQ).2.1⟩
    · refine tendsto_logb_of_bounds (C := 10) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds h0 hs2 hQ
      rw [choose_succ_div (by omega)]
      exact ⟨hb.2.2.1.1, hb.2.2.1.2⟩
    · refine tendsto_logb_of_bounds (C := 10) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds h0 hs2 hQ
      rw [choose_pred_div hb.1 (by omega)]
      exact ⟨hb.2.2.2.1, hb.2.2.2.2⟩
  · have hσ0 : 0 ≤ -s := by linarith
    have hσ1 : -s ≤ 1 := by linarith
    refine ⟨fun Q => Q - lev (-s) Q, ?_, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds hσ0 hσ1 hQ
      omega
    · refine tendsto_logb_of_bounds (C := 10) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds hσ0 hσ1 hQ
      rw [choose_succ_div (by omega)]
      have e1 : ((Q : ℝ) - ((Q - lev (-s) Q : ℕ) : ℝ)) = lev (-s) Q := by
        rw [Nat.cast_sub (by omega)]; ring
      have e2 : (((Q - lev (-s) Q : ℕ) : ℝ) + 1) = (Q : ℝ) - lev (-s) Q + 1 := by
        rw [Nat.cast_sub (by omega)]
      rw [e1, e2]
      have := hb.2.2.2
      simpa using this
    · refine tendsto_logb_of_bounds (C := 10) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 4] with Q hQ
      have hb := lev_bounds hσ0 hσ1 hQ
      rw [choose_pred_div (by omega) (by omega)]
      have e1 : ((Q - lev (-s) Q : ℕ) : ℝ) = (Q : ℝ) - lev (-s) Q := by
        rw [Nat.cast_sub (by omega)]
      have e2 : (Q : ℝ) - ((Q - lev (-s) Q : ℕ) : ℝ) + 1 = lev (-s) Q + 1 := by
        rw [e1]; ring
      rw [e2, e1]
      exact hb.2.2.1

/-! ## Lemma "One index" の解析部分（原典 484–491 行） -/

/-- 分解の不等式（原典 484–486 行）：`Q = q^n`, `R = C(Q,b)`, `R_± = C(Q,b±1)` に対し
`F_C^n ≤ F_B^n (R_+/R)^{(1-u)t} + F_A^n (R_− / R)^{ut}`。ここでは命題として名前を付ける。 -/
def DecompIneq (q : ℕ) (FA FB FC t u : ℝ) : Prop :=
  ∀ n b : ℕ, 1 ≤ n → 1 ≤ b → b + 1 ≤ q ^ n →
    FC ^ n ≤ FB ^ n * (((q ^ n).choose (b + 1) : ℝ) / (q ^ n).choose b) ^ ((1 - u) * t)
      + FA ^ n * (((q ^ n).choose (b - 1) : ℝ) / (q ^ n).choose b) ^ (u * t)

/-- Lemma "One index" の結論部（原典 487–491 行）：添字の移動の評価
`F_A ≤ q^t F_B`, `F_B ≤ q^t F_A`（原典 420 行）と、すべての `n, b` での分解の不等式から
`F_C ≤ F_A^{1-u} F_B^u`。 -/
theorem oneIndex_core {q : ℕ} (hq : 2 ≤ q) {FA FB FC t u : ℝ} (hA : 0 < FA) (hB : 0 < FB)
    (hC : 0 < FC) (ht : 0 ≤ t)
    (hAB : FA ≤ (q : ℝ) ^ t * FB) (hBA : FB ≤ (q : ℝ) ^ t * FA)
    (hdec : DecompIneq q FA FB FC t u) :
    FC ≤ FA ^ (1 - u) * FB ^ u := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  set lq := Real.log q with hlq_def
  have hlq : 0 < lq := Real.log_pos hq1
  have hqt : 0 < (q : ℝ) ^ t := Real.rpow_pos_of_pos (by linarith) t
  have hm1 : Real.log FA ≤ t * lq + Real.log FB := by
    have := Real.log_le_log hA hAB
    rwa [Real.log_mul hqt.ne' hB.ne', Real.log_rpow (by linarith)] at this
  have hm2 : Real.log FB ≤ t * lq + Real.log FA := by
    have := Real.log_le_log hB hBA
    rwa [Real.log_mul hqt.ne' hA.ne', Real.log_rpow (by linarith)] at this
  -- 原典の s = t⁻¹ log_q (F_A / F_B)
  obtain ⟨s, hs, hts⟩ : ∃ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 ∧
      t * s * lq = Real.log FA - Real.log FB := by
    by_cases ht0 : t = 0
    · refine ⟨0, by norm_num, ?_⟩
      subst ht0; simp at hm1 hm2; simp; linarith
    · have htl : 0 < t * lq := mul_pos (lt_of_le_of_ne ht (Ne.symm ht0)) hlq
      refine ⟨(Real.log FA - Real.log FB) / (t * lq), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ htl]; linarith
      · rw [div_le_iff₀ htl]; linarith
      · field_simp
  obtain ⟨b, hbev, h1, h2⟩ := exists_level s hs
  have hQ : Tendsto (fun n : ℕ => q ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega)
  set r1 : ℕ → ℝ := fun n => ((q ^ n).choose (b (q ^ n) + 1) : ℝ) / (q ^ n).choose (b (q ^ n))
  set r2 : ℕ → ℝ := fun n => ((q ^ n).choose (b (q ^ n) - 1) : ℝ) / (q ^ n).choose (b (q ^ n))
  have key : ∀ (r : ℝ) (n : ℕ), Real.log r / n = lq * Real.logb ((q ^ n : ℕ) : ℝ) r := by
    intro r n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.logb]
    · rw [Real.logb, Nat.cast_pow, Real.log_pow]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      rw [hlq_def, mul_div_assoc, div_self (Real.log_pos hq1).ne', mul_one]
  have h1' : Tendsto (fun n : ℕ => Real.log (r1 n) / n) atTop (𝓝 (lq * s)) := by
    have := (h1.comp hQ).const_mul lq
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, key]; rfl
  have h2' : Tendsto (fun n : ℕ => Real.log (r2 n) / n) atTop (𝓝 (lq * -s)) := by
    have := (h2.comp hQ).const_mul lq
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, key]; rfl
  set G := (1 - u) * Real.log FA + u * Real.log FB with hG
  set a : ℕ → ℝ := fun n => Real.log FB + (1 - u) * t * (Real.log (r1 n) / n)
  set c : ℕ → ℝ := fun n => Real.log FA + u * t * (Real.log (r2 n) / n)
  have ha : Tendsto a atTop (𝓝 G) := by
    have := (h1'.const_mul ((1 - u) * t)).const_add (Real.log FB)
    convert this using 2
    linear_combination (-(1 - u)) * hts
  have hc : Tendsto c atTop (𝓝 G) := by
    have := (h2'.const_mul (u * t)).const_add (Real.log FA)
    convert this using 2
    linear_combination u * hts
  have hlim : Tendsto (fun n : ℕ => Real.log 2 / n + max (a n) (c n)) atTop (𝓝 G) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add (ha.max hc)
    simpa using this
  have hbound : ∀ᶠ n : ℕ in atTop, Real.log FC ≤ Real.log 2 / n + max (a n) (c n) := by
    filter_upwards [hQ.eventually hbev, eventually_ge_atTop 1] with n hbn hn
    obtain ⟨hb1, hb2⟩ := hbn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hr1 : 0 < r1 n := div_pos (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos (by omega))
    have hr2 : 0 < r2 n := div_pos (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos (by omega))
    set X := FB ^ n * r1 n ^ ((1 - u) * t) with hX
    set Y := FA ^ n * r2 n ^ (u * t) with hY
    have hX0 : 0 < X := mul_pos (pow_pos hB n) (Real.rpow_pos_of_pos hr1 _)
    have hY0 : 0 < Y := mul_pos (pow_pos hA n) (Real.rpow_pos_of_pos hr2 _)
    have hd : FC ^ n ≤ X + Y := hdec n (b (q ^ n)) hn hb1 hb2
    have hlX : Real.log X = n * a n := by
      rw [hX, Real.log_mul (pow_pos hB n).ne' (Real.rpow_pos_of_pos hr1 _).ne', Real.log_pow,
        Real.log_rpow hr1]
      simp only [a]; field_simp
    have hlY : Real.log Y = n * c n := by
      rw [hY, Real.log_mul (pow_pos hA n).ne' (Real.rpow_pos_of_pos hr2 _).ne', Real.log_pow,
        Real.log_rpow hr2]
      simp only [c]; field_simp
    have hmax : Real.log (X + Y) ≤ Real.log 2 + n * max (a n) (c n) := by
      rw [mul_max_of_nonneg _ _ hnr.le, ← hlX, ← hlY]
      rcases le_total X Y with h | h
      · rw [max_eq_right (Real.log_le_log hX0 h)]
        calc Real.log (X + Y) ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + Real.log Y := Real.log_mul (by norm_num) hY0.ne'
      · rw [max_eq_left (Real.log_le_log hY0 h)]
        calc Real.log (X + Y) ≤ Real.log (2 * X) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
    have hl := Real.log_le_log (pow_pos hC n) hd
    rw [Real.log_pow] at hl
    rw [div_add' _ _ _ hnr.ne', le_div_iff₀ hnr]
    linarith
  have hfin : Real.log FC ≤ G := ge_of_tendsto hlim hbound
  have hpos : 0 < FA ^ (1 - u) * FB ^ u :=
    mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  rw [← Real.log_le_log_iff hC hpos, Real.log_mul (Real.rpow_pos_of_pos hA _).ne'
    (Real.rpow_pos_of_pos hB _).ne', Real.log_rpow hA, Real.log_rpow hB]
  linarith

/-- `oneIndex_core` の仮定（分解の不等式）を満たす実体：`t = 0` で `F_A = F_B = F_C = F`。 -/
theorem oneIndex_core_witness {q : ℕ} {F : ℝ} (hF : 0 < F) (u : ℝ) :
    DecompIneq q F F F 0 u := by
  intro n b _ _ _
  simp only [mul_zero, Real.rpow_zero, mul_one]
  have := pow_pos hF n
  linarith

/-- 片端の凸性（計画 (ii-a)、原典 Lemma "One index" を、`z` と印の添字を結ぶ次元 2 の線に当てた形）。
`F(T_X) = 2^{d(z,X)}` と置き、添字の移動の評価は三角不等式 `|d(z,A) - d(z,B)| ≤ d(A,B) = t`。
分解の不等式があれば `d(z,C) ≤ (1-u) d(z,A) + u d(z,B)`。 -/
theorem oneSided_convex {dA dB dC t u : ℝ} (ht : 0 ≤ t)
    (hAB : dA ≤ t + dB) (hBA : dB ≤ t + dA)
    (hdec : DecompIneq 2 ((2 : ℝ) ^ dA) ((2 : ℝ) ^ dB) ((2 : ℝ) ^ dC) t u) :
    dC ≤ (1 - u) * dA + u * dB := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hc := oneIndex_core (q := 2) le_rfl (Real.rpow_pos_of_pos h2 dA)
    (Real.rpow_pos_of_pos h2 dB) (Real.rpow_pos_of_pos h2 dC) ht
    (by rw [Nat.cast_ofNat, ← Real.rpow_add h2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hAB)
    (by rw [Nat.cast_ofNat, ← Real.rpow_add h2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hBA) hdec
  rw [← Real.rpow_mul h2.le, ← Real.rpow_mul h2.le, ← Real.rpow_add h2] at hc
  have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hc
  linarith
end ExtCopy

/-! ## 次数 `b` の部分集合の番号付けと、値で添字づけた `L_i`・`D_j` -/

/-- 値 `x < C(Q,b)` に、`x` 番目の `b` 元部分集合（範囲外は `∅`）。 -/
noncomputable def lvl (Q b x : ℕ) : Finset (Fin Q) :=
  if h : x < (powersetCard b (univ : Finset (Fin Q))).card then
    ((powersetCard b (univ : Finset (Fin Q))).equivFin.symm ⟨x, h⟩).1 else ∅

theorem card_lvlSet (Q b : ℕ) : (powersetCard b (univ : Finset (Fin Q))).card = Q.choose b := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]

theorem lvl_card {Q b x : ℕ} (hx : x < Q.choose b) : (lvl Q b x).card = b := by
  rw [← card_lvlSet] at hx
  unfold lvl; rw [dif_pos hx]
  exact (mem_powersetCard.mp ((powersetCard b (univ : Finset (Fin Q))).equivFin.symm ⟨x, hx⟩).2).2

theorem lvl_inj {Q b x y : ℕ} (hx : x < Q.choose b) (hy : y < Q.choose b)
    (h : lvl Q b x = lvl Q b y) : x = y := by
  rw [← card_lvlSet] at hx hy
  unfold lvl at h; rw [dif_pos hx, dif_pos hy] at h
  have := (powersetCard b (univ : Finset (Fin Q))).equivFin.symm.injective (Subtype.ext h)
  exact congrArg Fin.val this

theorem lvl_surj {Q b : ℕ} {S : Finset (Fin Q)} (hS : S.card = b) :
    ∃ x < Q.choose b, lvl Q b x = S := by
  have hm : S ∈ powersetCard b (univ : Finset (Fin Q)) := mem_powersetCard.mpr ⟨subset_univ _, hS⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (powersetCard b (univ : Finset (Fin Q))).equivFin ⟨S, hm⟩ := ⟨_, rfl⟩
  refine ⟨y.1, by rw [← card_lvlSet]; exact y.2, ?_⟩
  unfold lvl; rw [dif_pos y.2]
  have : (⟨y.1, y.2⟩ : Fin _) = y := rfl
  rw [this, hy, Equiv.symm_apply_apply]

/-- 次数 `b` の外で 0 になる関数の和は、番号 `x < C(Q,b)` の和に付け替えられる。 -/
theorem sum_level {M : Type*} [AddCommMonoid M] {Q b : ℕ} (f : Finset (Fin Q) → M)
    (hf : ∀ S : Finset (Fin Q), S.card ≠ b → f S = 0) :
    ∑ S, f S = ∑ x ∈ range (Q.choose b), f (lvl Q b x) := by
  have himg := Finset.sum_image (f := f) (s := range (Q.choose b)) (g := lvl Q b) (by
    intro x hx y hy h
    exact lvl_inj (mem_range.mp hx) (mem_range.mp hy) h)
  rw [← himg]
  refine (Finset.sum_subset (subset_univ _) fun S _ hS => hf S ?_).symm
  intro hc
  obtain ⟨x, hx, rfl⟩ := lvl_surj hc
  exact hS (mem_image.mpr ⟨x, mem_range.mpr hx, rfl⟩)

/-- 値 `x` で添字づけた `L_x`（`x ≥ Q` なら 0）。 -/
def Lv (Q x : ℕ) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K :=
  if h : x < Q then Lm ⟨x, h⟩ else 0

/-- 値 `x` で添字づけた `D_x`（`x ≥ Q` なら 0）。 -/
def Dv (Q x : ℕ) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K :=
  if h : x < Q then Dm ⟨x, h⟩ else 0

theorem Lv_grade {Q x : ℕ} {T S : Finset (Fin Q)} (h : (Lv Q x T S : K) ≠ 0) :
    T.card = S.card + 1 := by
  unfold Lv at h
  split_ifs at h with hx
  · exact Lm_grade h
  · exact absurd rfl h

theorem Dv_grade {Q x : ℕ} {T S : Finset (Fin Q)} (h : (Dv Q x T S : K) ≠ 0) :
    T.card + 1 = S.card := by
  unfold Dv at h
  split_ifs at h with hx
  · exact Dm_grade h
  · exact absurd rfl h

/-! ## 三重積の局所縮約 -/

/-- 目標の添字 `(x, y)`・源の添字 `((a, c), e)`（値）で書いた局所核から作る行列。 -/
def kerMat3 {n₁ n₂ m₁ m₂ m₃ : J → ℕ} (κ : J → ℕ → ℕ → ℕ → ℕ → ℕ → K) (j : J) :
    Matrix (Fin (n₁ j * n₂ j)) (Fin (m₁ j * m₂ j * m₃ j)) K :=
  fun x k => κ j (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
    (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 (finProdFinEquiv.symm k).2

/-- 対角の三重積 `(diag S₁ q₁ ⊗ diag S₂ q₂) ⊗ diag S₃ q₃` を局所核で縮約すると、
共通ラベル `(h, s, g)` の和になる。 -/
theorem contract_tprod3_diag {n₁ n₂ : J → ℕ} {S₁ S₂ S₃ : Finset J} (h₁ : S₁.Nonempty)
    (h₂ : S₂.Nonempty) (h₃ : S₃.Nonempty) (q₁ q₂ q₃ : ℕ) (κ : J → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (i' : ∀ j, Fin (n₁ j * n₂ j)) :
    ∑ i, (∏ j, kerMat3 (n₁ := n₁) (n₂ := n₂) (m₁ := diagShape S₁ q₁) (m₂ := diagShape S₂ q₂)
        (m₃ := diagShape S₃ q₃) κ j (i' j) (i j)) *
        tprod (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃) i
      = ∑ h ∈ range q₁, ∑ s ∈ range q₂, ∑ g ∈ range q₃, ∏ j, κ j
          (finProdFinEquiv.symm (i' j)).1 (finProdFinEquiv.symm (i' j)).2
          (if j ∈ S₁ then h else 0) (if j ∈ S₂ then s else 0) (if j ∈ S₃ then g else 0) := by
  have h12 := tprod_eq_sum (diag K S₁ q₁) (diag K S₂ q₂) (range q₁) (range q₂)
    (fun s j k => dker (K := K) S₁ s j k) (fun s j k => dker (K := K) S₂ s j k)
    (diag_eq_sum h₁ le_rfl) (diag_eq_sum h₂ le_rfl)
  have h123 := tprod_eq_sum (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃)
    (range q₁ ×ˢ range q₂) (range q₃)
    (fun (p : ℕ × ℕ) j (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j)) =>
      dker (K := K) S₁ p.1 j (finProdFinEquiv.symm k).1 *
        dker (K := K) S₂ p.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₃ s j k) h12 (diag_eq_sum h₃ le_rfl)
  rw [contract_of_sum _ ((range q₁ ×ˢ range q₂) ×ˢ range q₃)
    (fun (p : (ℕ × ℕ) × ℕ) j (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j * diagShape S₃ q₃ j)) =>
      dker (K := K) S₁ p.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 *
        dker (K := K) S₂ p.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₃ p.2 j (finProdFinEquiv.symm k).2) h123,
    Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun s hs =>
    Finset.sum_congr rfl fun g hg => Finset.prod_congr rfl fun j _ => ?_
  rw [sum_finProd]
  simp only [kerMat3, Equiv.symm_apply_apply]
  rw [sum_finProd]
  simp only [Equiv.symm_apply_apply]
  set x := ((finProdFinEquiv.symm (i' j)).1 : ℕ)
  set y := ((finProdFinEquiv.symm (i' j)).2 : ℕ)
  have e3 : ∀ (a : Fin (diagShape S₁ q₁ j)) (c : Fin (diagShape S₂ q₂ j)),
      ∑ e : Fin (diagShape S₃ q₃ j), κ j x y a c e *
        (dker (K := K) S₁ h j a * dker (K := K) S₂ s j c * dker (K := K) S₃ g j e)
      = κ j x y a c (if j ∈ S₃ then g else 0) * (dker (K := K) S₁ h j a * dker (K := K) S₂ s j c) := by
    intro a c
    rw [← sum_dker (S := S₃) (Finset.mem_range.mp hg) j
      (fun e => κ j x y a c e * (dker (K := K) S₁ h j a * dker (K := K) S₂ s j c))]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [e3]
  have e2 : ∀ (a : Fin (diagShape S₁ q₁ j)),
      ∑ c : Fin (diagShape S₂ q₂ j), κ j x y a c (if j ∈ S₃ then g else 0) *
        (dker (K := K) S₁ h j a * dker (K := K) S₂ s j c)
      = κ j x y a (if j ∈ S₂ then s else 0) (if j ∈ S₃ then g else 0) * dker (K := K) S₁ h j a := by
    intro a
    rw [← sum_dker (S := S₂) (Finset.mem_range.mp hs) j
      (fun c => κ j x y a c (if j ∈ S₃ then g else 0) * dker (K := K) S₁ h j a)]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [e2]
  exact sum_dker (S := S₁) (Finset.mem_range.mp hh) j
    (fun a => κ j x y a (if j ∈ S₂ then s else 0) (if j ∈ S₃ then g else 0))

/-- 4 者 `z, A, B, C` の外で 1 になる関数の積。 -/
theorem prod_four {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (f : J → K)
    (hf : ∀ j, j ≠ z → j ≠ A → j ≠ B → j ≠ C → f j = 1) :
    ∏ j, f j = f z * f A * f B * f C := by
  rw [← Finset.prod_subset (Finset.subset_univ ({z, A, B, C} : Finset J)) (fun j _ hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hf j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)]
  rw [prod_insert (by simp [hzA, hzB, hzC]), prod_insert (by simp [hAB, hAC]),
    prod_insert (by simp [hBC]), prod_singleton]
  ring

theorem sum_delta {N k : ℕ} (hk : k < N) (F : ℕ → K) :
    ∑ h ∈ range N, (if k = h then 1 else 0) * F h = F k := by
  rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp
  · intro h _ hh; simp [Ne.symm hh]

/-! ## 2 つの配列（原典 L459–476） -/

/-- 1 つ目の配列の局所核（原典 L470–476 の表の上の行）。源は `(E_zB(Q) ⊗ E_AC(R)) ⊗ E_CB(R₊)`。
`z` では古い印の添字をそのまま、`A` では `α` をそのまま、`C` では `L_i`、`B` では `D_j`。 -/
noncomputable def kerOne (z A B C : J) (Q b : ℕ) (j : J) (x y a c e : ℕ) : K :=
  if j = z then (if x = a then 1 else 0)
  else if j = A then (if y = c then 1 else 0)
  else if j = C then Lv Q x (lvl Q (b + 1) e) (lvl Q b c)
  else if j = B then Dv Q a (lvl Q b y) (lvl Q (b + 1) e)
  else 1

/-- 2 つ目の配列の局所核（原典 L470–476 の表の下の行）。源は `(E_zA(Q) ⊗ E_AC(R₋)) ⊗ E_CB(R)`。
`A` では `D_j`、`C` では `L_i`、`B` では `β` をそのまま。 -/
noncomputable def kerTwo (z A B C : J) (Q b : ℕ) (j : J) (x y a c e : ℕ) : K :=
  if j = z then (if x = a then 1 else 0)
  else if j = A then Dv Q a (lvl Q (b - 1) c) (lvl Q b y)
  else if j = C then Lv Q x (lvl Q b e) (lvl Q (b - 1) c)
  else if j = B then (if y = e then 1 else 0)
  else 1

variable (K) in
/-- 1 つ目の配列の源：`(E_zB(Q) ⊗ E_AC(R)) ⊗ E_CB(R₊)`。 -/
def bigOne (z A B C : J) (Q b : ℕ) :=
  tprod (tprod (wire K z B Q) (wire K A C (Q.choose b))) (wire K C B (Q.choose (b + 1)))

variable (K) in
/-- 2 つ目の配列の源：`(E_zA(Q) ⊗ E_AC(R₋)) ⊗ E_CB(R)`。 -/
def bigTwo (z A B C : J) (Q b : ℕ) :=
  tprod (tprod (wire K z A Q) (wire K A C (Q.choose (b - 1)))) (wire K C B (Q.choose b))

variable (K) in
/-- 1 つ目の配列（成分は `∑_j (D_j L_i)_{βα} [印の添字 = j]`）。`bigOne` の局所縮約として定義。 -/
noncomputable def arrOne (z A B C : J) (Q b : ℕ) :
    Tensor K (fun j => diagShape {z, C} Q j * diagShape {A, B} (Q.choose b) j) :=
  fun i' => ∑ i, (∏ j, kerMat3 (n₁ := diagShape {z, C} Q) (n₂ := diagShape {A, B} (Q.choose b))
    (m₁ := diagShape {z, B} Q) (m₂ := diagShape {A, C} (Q.choose b))
    (m₃ := diagShape {C, B} (Q.choose (b + 1))) (kerOne z A B C Q b) j (i' j) (i j)) *
      bigOne K z A B C Q b i

variable (K) in
/-- 2 つ目の配列（成分は `∑_j (L_i D_j)_{βα} [印の添字 = j]`）。`bigTwo` の局所縮約として定義。 -/
noncomputable def arrTwo (z A B C : J) (Q b : ℕ) :
    Tensor K (fun j => diagShape {z, C} Q j * diagShape {A, B} (Q.choose b) j) :=
  fun i' => ∑ i, (∏ j, kerMat3 (n₁ := diagShape {z, C} Q) (n₂ := diagShape {A, B} (Q.choose b))
    (m₁ := diagShape {z, A} Q) (m₂ := diagShape {A, C} (Q.choose (b - 1)))
    (m₃ := diagShape {C, B} (Q.choose b)) (kerTwo z A B C Q b) j (i' j) (i j)) *
      bigTwo K z A B C Q b i

/-- 局所的な実現（原典 L469–479）：1 つ目の配列は `bigOne` の制限。 -/
theorem arrOne_restricts (z A B C : J) (Q b : ℕ) :
    Restricts (arrOne K z A B C Q b) (bigOne K z A B C Q b) := ⟨_, fun _ => rfl⟩

/-- 局所的な実現（原典 L469–479）：2 つ目の配列は `bigTwo` の制限。 -/
theorem arrTwo_restricts (z A B C : J) (Q b : ℕ) :
    Restricts (arrTwo K z A B C Q b) (bigTwo K z A B C Q b) := ⟨_, fun _ => rfl⟩

section Arrays

variable {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C) (hAB : A ≠ B) (hAC : A ≠ C)
  (hCB : C ≠ B)
include hzA hzB hzC hAB hAC hCB

/-- 1 つ目の配列の成分：`(D_k L_i)_{βα}`（`k` は `z` の値、`i` は `C` の値、`α, β` は `A, B` の値）。 -/
theorem arrOne_apply {Q b : ℕ} (hQ : 1 ≤ Q) (hR : 1 ≤ Q.choose b)
    (i' : ∀ j, Fin (diagShape {z, C} Q j * diagShape {A, B} (Q.choose b) j)) :
    arrOne K z A B C Q b i' =
      (Dv Q ((finProdFinEquiv.symm (i' z)).1 : ℕ) * Lv Q ((finProdFinEquiv.symm (i' C)).1 : ℕ) :
        Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
        (lvl Q b ((finProdFinEquiv.symm (i' B)).2 : ℕ))
        (lvl Q b ((finProdFinEquiv.symm (i' A)).2 : ℕ)) := by
  have hk := val_lt_of_shape hQ z (finProdFinEquiv.symm (i' z)).1
  have hα := val_lt_of_shape hR A (finProdFinEquiv.symm (i' A)).2
  set k := ((finProdFinEquiv.symm (i' z)).1 : ℕ)
  set i := ((finProdFinEquiv.symm (i' C)).1 : ℕ)
  set α := ((finProdFinEquiv.symm (i' A)).2 : ℕ)
  set β := ((finProdFinEquiv.symm (i' B)).2 : ℕ)
  rw [Matrix.mul_apply, sum_level (b := b + 1) _ (fun S hS => by
    by_cases h0 : (Lv Q i S (lvl Q b α) : K) = 0
    · rw [h0, mul_zero]
    · exact absurd ((Lv_grade h0).trans (by rw [lvl_card hα])) hS)]
  unfold arrOne bigOne wire
  rw [contract_tprod3_diag ⟨z, by simp⟩ ⟨A, by simp⟩ ⟨C, by simp⟩]
  rw [show (∑ g ∈ range (Q.choose (b + 1)), Dv Q k (lvl Q b β) (lvl Q (b + 1) g) *
      Lv Q i (lvl Q (b + 1) g) (lvl Q b α) : K) =
      ∑ h ∈ range Q, (if k = h then 1 else 0) * ∑ s ∈ range (Q.choose b),
        (if α = s then 1 else 0) * ∑ g ∈ range (Q.choose (b + 1)),
          Dv Q h (lvl Q b β) (lvl Q (b + 1) g) * Lv Q i (lvl Q (b + 1) g) (lvl Q b s) from by
    rw [sum_delta hk]; rw [sum_delta hα]]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun g _ => ?_
  rw [prod_four hzA hzB hzC hAB hAC hCB.symm _ (fun j h1 h2 h3 h4 => by
    simp [kerOne, h1, h2, h3, h4])]
  simp [kerOne, hzB, hAC, hCB, hzA.symm, hzB.symm, hzC.symm, hAB.symm, hAC.symm,
    hCB.symm, k, i, α, β]

/-- 2 つ目の配列の成分：`(L_i D_k)_{βα}`。 -/
theorem arrTwo_apply {Q b : ℕ} (hQ : 1 ≤ Q) (hb : 1 ≤ b) (hR : 1 ≤ Q.choose b)
    (i' : ∀ j, Fin (diagShape {z, C} Q j * diagShape {A, B} (Q.choose b) j)) :
    arrTwo K z A B C Q b i' =
      (Lv Q ((finProdFinEquiv.symm (i' C)).1 : ℕ) * Dv Q ((finProdFinEquiv.symm (i' z)).1 : ℕ) :
        Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
        (lvl Q b ((finProdFinEquiv.symm (i' B)).2 : ℕ))
        (lvl Q b ((finProdFinEquiv.symm (i' A)).2 : ℕ)) := by
  have hk := val_lt_of_shape hQ z (finProdFinEquiv.symm (i' z)).1
  have hα := val_lt_of_shape hR A (finProdFinEquiv.symm (i' A)).2
  have hβ := val_lt_of_shape hR B (finProdFinEquiv.symm (i' B)).2
  set k := ((finProdFinEquiv.symm (i' z)).1 : ℕ)
  set i := ((finProdFinEquiv.symm (i' C)).1 : ℕ)
  set α := ((finProdFinEquiv.symm (i' A)).2 : ℕ)
  set β := ((finProdFinEquiv.symm (i' B)).2 : ℕ)
  rw [Matrix.mul_apply, sum_level (b := b - 1) _ (fun S hS => by
    by_cases h0 : (Dv Q k S (lvl Q b α) : K) = 0
    · rw [h0, mul_zero]
    · have := Dv_grade h0
      rw [lvl_card hα] at this
      exact absurd (by omega) hS)]
  unfold arrTwo bigTwo wire
  rw [contract_tprod3_diag ⟨z, by simp⟩ ⟨A, by simp⟩ ⟨C, by simp⟩]
  rw [show (∑ s ∈ range (Q.choose (b - 1)), Lv Q i (lvl Q b β) (lvl Q (b - 1) s) *
      Dv Q k (lvl Q (b - 1) s) (lvl Q b α) : K) =
      ∑ h ∈ range Q, (if k = h then 1 else 0) * ∑ s ∈ range (Q.choose (b - 1)),
        ∑ g ∈ range (Q.choose b), (if β = g then 1 else 0) *
          (Lv Q i (lvl Q b g) (lvl Q (b - 1) s) * Dv Q h (lvl Q (b - 1) s) (lvl Q b α)) from by
    rw [sum_delta hk]
    exact Finset.sum_congr rfl fun s _ => (sum_delta hβ (fun g => Lv Q i (lvl Q b g) (lvl Q (b - 1) s) *
      Dv Q k (lvl Q (b - 1) s) (lvl Q b α))).symm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun g _ => ?_
  rw [prod_four hzA hzB hzC hAB hAC hCB.symm _ (fun j h1 h2 h3 h4 => by
    simp [kerTwo, h1, h2, h3, h4])]
  simp [kerTwo, hzA, hAC, hCB, hzA.symm, hzB.symm, hzC.symm, hAB.symm, hAC.symm,
    hCB.symm, k, i, α, β]
  split_ifs <;> ring

/-- 原典 L459–468：`E_zC(Q) ⊗ E_AB(R)`（印の添字を `C` に置いた線の `n` 乗と、`A–B` の大きさ `R` の線）
は 2 つの配列の和。外積の恒等式 `D_j L_i + L_i D_j = δ_ij I`（`anticomm_apply`）による。 -/
theorem wire_split {Q b : ℕ} (hb : 1 ≤ b) (hbQ : b + 1 ≤ Q) :
    tprod (wire K z C Q) (wire K A B (Q.choose b)) =
      arrOne K z A B C Q b + arrTwo K z A B C Q b := by
  have hQ : 1 ≤ Q := by omega
  have hR : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
  funext i'
  rw [Pi.add_apply, arrOne_apply hzA hzB hzC hAB hAC hCB hQ hR,
    arrTwo_apply hzA hzB hzC hAB hAC hCB hQ hb hR, ← Matrix.add_apply]
  have hk := val_lt_of_shape hQ z (finProdFinEquiv.symm (i' z)).1
  have hi := val_lt_of_shape hQ C (finProdFinEquiv.symm (i' C)).1
  have hα := val_lt_of_shape hR A (finProdFinEquiv.symm (i' A)).2
  have hβ := val_lt_of_shape hR B (finProdFinEquiv.symm (i' B)).2
  rw [show Dv Q ((finProdFinEquiv.symm (i' z)).1 : ℕ) = (Dm ⟨_, hk⟩ : Matrix _ _ K) from dif_pos hk,
    show Lv Q ((finProdFinEquiv.symm (i' C)).1 : ℕ) = (Lm ⟨_, hi⟩ : Matrix _ _ K) from dif_pos hi,
    anticomm_apply]
  unfold tprod
  rw [wire_apply, wire_apply]
  by_cases h1 : ((finProdFinEquiv.symm (i' z)).1 : ℕ) = (finProdFinEquiv.symm (i' C)).1
  · by_cases h2 : ((finProdFinEquiv.symm (i' A)).2 : ℕ) = (finProdFinEquiv.symm (i' B)).2
    · rw [if_pos h1, if_pos h2, if_pos ⟨Fin.ext h1.symm, by rw [h2]⟩, mul_one]
    · rw [if_neg h2, mul_zero, if_neg]
      rintro ⟨_, h⟩
      exact h2 (lvl_inj hα hβ h.symm)
  · rw [if_neg h1, zero_mul, if_neg]
    rintro ⟨h, _⟩
    exact h1 (congrArg Fin.val h).symm

end Arrays

end OneIndex

/-! ## spectral point の値の不等式（原典 L477–486） -/

section OneIndexValues

open OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 劣加法性と局所実現から（原典 L477–483）：
`Q^{d(z,C)} R^{d(A,B)} ≤ Q^{d(z,B)} R^{d(A,C)} R₊^{d(C,B)} + Q^{d(z,A)} R₋^{d(A,C)} R^{d(C,B)}`。 -/
theorem F_wire_split {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C) (hAB : A ≠ B)
    (hAC : A ≠ C) (hCB : C ≠ B) {Q b : ℕ} (hb : 1 ≤ b) (hbQ : b + 1 ≤ Q) :
    (Q : ℝ) ^ P.d z C * ((Q.choose b : ℕ) : ℝ) ^ P.d A B ≤
      (Q : ℝ) ^ P.d z B * ((Q.choose b : ℕ) : ℝ) ^ P.d A C *
          ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d C B +
        (Q : ℝ) ^ P.d z A * ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A C *
          ((Q.choose b : ℕ) : ℝ) ^ P.d C B := by
  have hQ : 1 ≤ Q := by omega
  have hR : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
  have hRp : 1 ≤ Q.choose (b + 1) := Nat.choose_pos hbQ
  have hRm : 1 ≤ Q.choose (b - 1) := Nat.choose_pos (by omega)
  have e0 : P.F (tprod (wire K z C Q) (wire K A B (Q.choose b))) =
      (Q : ℝ) ^ P.d z C * ((Q.choose b : ℕ) : ℝ) ^ P.d A B := by
    rw [P.mul, P.F_wire_eq_rpow _ _ hQ, P.F_wire_eq_rpow _ _ hR]
  have e1 : P.F (bigOne K z A B C Q b) = (Q : ℝ) ^ P.d z B * ((Q.choose b : ℕ) : ℝ) ^ P.d A C *
      ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d C B := by
    unfold bigOne
    rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hQ, P.F_wire_eq_rpow _ _ hR, P.F_wire_eq_rpow _ _ hRp]
  have e2 : P.F (bigTwo K z A B C Q b) = (Q : ℝ) ^ P.d z A *
      ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A C * ((Q.choose b : ℕ) : ℝ) ^ P.d C B := by
    unfold bigTwo
    rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hQ, P.F_wire_eq_rpow _ _ hRm, P.F_wire_eq_rpow _ _ hR]
  rw [← e0, ← e1, ← e2, wire_split hzA hzB hzC hAB hAC hCB hb hbQ]
  exact (P.F_add_le _ _).trans (add_le_add (P.mono _ _ (arrOne_restricts z A B C Q b))
    (P.mono _ _ (arrTwo_restricts z A B C Q b)))

theorem two_pow_rpow (n : ℕ) (x : ℝ) : ((2 : ℝ) ^ n) ^ x = ((2 : ℝ) ^ x) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ x), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- 分解の不等式（原典 L484–486）を spectral point の値として出す。`T` は `z` と印の添字を結ぶ
次元 2 の線（`F(T_X) = 2^{d(z,X)}`）、`t = d(A,B)`、原典 Lemma "One index" の仮定
`d(A,C) = u·t`, `d(C,B) = (1-u)·t`（L450–452）。 -/
theorem decompIneq_of_between {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    DecompIneq 2 ((2 : ℝ) ^ P.d z A) ((2 : ℝ) ^ P.d z B) ((2 : ℝ) ^ P.d z C) (P.d A B) u := by
  intro n b _ hb hbQ
  have h := P.F_wire_split hzA hzB hzC hAB hAC hCB hb hbQ
  rw [hdAC, hdCB] at h
  rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_rpow, two_pow_rpow, two_pow_rpow] at h
  set t := P.d A B
  set R : ℝ := (((2 ^ n).choose b : ℕ) : ℝ)
  set Rp : ℝ := (((2 ^ n).choose (b + 1) : ℕ) : ℝ)
  set Rm : ℝ := (((2 ^ n).choose (b - 1) : ℕ) : ℝ)
  have hR : 0 < R := by
    simp only [R]; exact_mod_cast Nat.choose_pos (by omega)
  have hRp : 0 ≤ Rp := Nat.cast_nonneg _
  have hRm : 0 ≤ Rm := Nat.cast_nonneg _
  have hsplit : R ^ t = R ^ (u * t) * R ^ ((1 - u) * t) := by
    rw [← Real.rpow_add hR]; congr 1; ring
  rw [Real.div_rpow hRp hR.le, Real.div_rpow hRm hR.le]
  set r1 := R ^ (u * t)
  set r2 := R ^ ((1 - u) * t)
  have hr1 : 0 < r1 := Real.rpow_pos_of_pos hR _
  have hr2 : 0 < r2 := Real.rpow_pos_of_pos hR _
  rw [hsplit] at h
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hr2.ne' hr1.ne', le_div_iff₀ (by positivity)]
  calc ((2 : ℝ) ^ P.d z C) ^ n * (r2 * r1) = ((2 : ℝ) ^ P.d z C) ^ n * (r1 * r2) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- 片端の凸性（原典 Lemma "One index"、L450–492、`T` を `z` と印の添字を結ぶ次元 2 の線にした形）：
`d(A,C) = u·d(A,B)`, `d(C,B) = (1-u)·d(A,B)` なら `d(z,C) ≤ (1-u)·d(z,A) + u·d(z,B)`。
原典にない限定：`z, A, B, C` は相異なる。`T` は線（原典は印のある任意の零でないテンソル）。 -/
theorem oneIndex_wire {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    P.d z C ≤ (1 - u) * P.d z A + u * P.d z B := by
  have ht : 0 ≤ P.d A B :=
    Real.logb_nonneg one_lt_two (P.F_wire_ge_one A B one_le_two)
  have t1 := P.d_triangle hzB hAB.symm hzA
  have t2 := P.d_triangle hzA hAB hzB
  have hc := P.d_comm B A
  exact oneSided_convex ht (by linarith) (by linarith)
    (P.decompIneq_of_between hzA hzB hzC hAB hAC hCB hdAC hdCB)

end SpectralPoint

/-! ## 延長された点 `C = none` での形 -/

theorem extShape_wire (a b : J) (q : ℕ) (o : Option J) :
    extShape (diagShape ({a, b} : Finset J) q) o = diagShape ({some a, some b} : Finset (Option J)) q o := by
  cases o with
  | none => simp [extShape, diagShape]
  | some j => simp [extShape, diagShape]

theorem embed_wire_restricts (a b : J) (q : ℕ) :
    Restricts (embed (wire K a b q)) (wire K (some a) (some b) q) :=
  restricts_of_cast _ _ (extShape_wire a b q) (fun i' => by
    simp only [embed, wire_apply, Fin.val_cast]
    exact if_congr Iff.rfl rfl rfl)

theorem wire_embed_restricts (a b : J) (q : ℕ) :
    Restricts (wire K (some a) (some b) q) (embed (wire K a b q)) :=
  restricts_of_cast _ _ (fun o => (extShape_wire a b q o).symm) (fun i' => by
    simp only [embed, wire_apply, Fin.val_cast]
    exact if_congr Iff.rfl rfl rfl)

/-- 延長の下で古い者どうしの距離は変わらない。 -/
theorem Extends.d_some {P' : SpectralPoint K (Option J)} {P : SpectralPoint K J}
    (h : Extends P' P) (a b : J) : P'.d (some a) (some b) = P.d a b := by
  unfold SpectralPoint.d
  rw [← h (wire K a b 2)]
  congr 1
  exact le_antisymm (P'.mono _ _ (wire_embed_restricts a b 2)) (P'.mono _ _ (embed_wire_restricts a b 2))

/-- 片端の凸性を、延長 `P'`（`Option J` 上）で足した点 `C = none` に当てた形：
`d'(A,C) = u·d(A,B)`, `d'(C,B) = (1-u)·d(A,B)` なら `d'(z,C) ≤ (1-u)·d(z,A) + u·d(z,B)`。
原典にない限定：`z, A, B` は相異なる。新しい者を `none : Option J` に固定。 -/
theorem Extends.oneIndex_wire {P' : SpectralPoint K (Option J)} {P : SpectralPoint K J}
    (h : Extends P' P) {z A B : J} (hzA : z ≠ A) (hzB : z ≠ B) (hAB : A ≠ B) {u : ℝ}
    (hdAC : P'.d (some A) none = u * P.d A B) (hdCB : P'.d none (some B) = (1 - u) * P.d A B) :
    P'.d (some z) none ≤ (1 - u) * P.d z A + u * P.d z B := by
  have := P'.oneIndex_wire (z := some z) (A := some A) (B := some B) (C := none)
    (by simpa using hzA) (by simpa using hzB) (by simp) (by simpa using hAB) (by simp) (by simp)
    (u := u) (by rw [h.d_some]; exact hdAC) (by rw [h.d_some]; exact hdCB)
  rwa [h.d_some, h.d_some] at this

/-- 実体：有理数体の上、4 者 `Fin 4` の切断 `{1, 3}` の切断ランクの点で、
`z = 0, A = 1, B = 2, C = 3, u = 0` とすると `oneIndex_wire` の仮定がすべて成り立つ。
切断ランクの点は線の距離が `0` か `1` しか取らないので、仮定を満たす実例は
`u ∈ {0, 1}` か `d(A,B) = 0` の退化した場合に限られる（この実例は `u = 0`）。 -/
theorem oneIndex_wire_witness :
    let P := cutRankPoint ℚ ({1, 3} : Finset (Fin 4)) ⟨1, by simp⟩ ⟨0, by decide⟩
    P.d 1 3 = 0 * P.d 1 2 ∧ P.d 3 2 = (1 - 0) * P.d 1 2 ∧
      P.d 0 3 ≤ (1 - 0) * P.d 0 1 + 0 * P.d 0 2 := by
  intro P
  have hd : ∀ a b : Fin 4, P.d a b =
      Real.logb 2 ((if (a ∈ ({1, 3} : Finset (Fin 4)) ↔ b ∈ ({1, 3} : Finset (Fin 4))) then 1 else 2 : ℕ) : ℝ) :=
    fun a b => by
      show Real.logb 2 ((cutRank _ (wire ℚ a b 2) : ℕ) : ℝ) = _
      rw [cutRank_wire]
  have h13 : P.d 1 3 = 0 := by rw [hd]; simp
  refine ⟨by rw [h13]; ring, ?_, P.oneIndex_wire (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rw [h13]; ring) ?_⟩ <;>
  · rw [hd, hd]; simp

end OneIndexValues

/-! # 二つの印（原典 prices.tex L494–607：Proposition "Joint convexity of placement"・
Corollary "Geodesic extension" の式 (wire-busemann)）

原典の式 (wire-busemann)（L588–591）は、`C = [A,B]_u`・`C' = [A',B']_u`（L582–583 の記法）に対し
`d(C,C') ≤ (1-u) d(A,A') + u d(B,B')`。原典の証明（L594–597）は Proposition "Joint convexity"
（L502–579）を線の両端に「同じ端点の選び方」で当てる。その Proposition の証明は
外積の恒等式による分解を印ごとに繰り返し（L531–564）、葉のテンソル（補助の添字を含む一般のテンソル）に
「独立な移動」＝ Lemma "One index" を一般のテンソルで当てる（L572）。

ここにあるのは、One index（`oneIndex_wire`、線の場合）を 3 回使うだけで出る弱い形と、
`u ∈ {0, 1}` での (wire-busemann)、およびその実体。(wire-busemann) そのもの（`0 < u < 1`）は未証明。

原典にない限定（すべて docstring に再掲）：
* `A, B, C, A', B', C'` は相異なる（原典は区別しない）。
* `0 ≤ u ≤ 1` を仮定に置く（原典 L590 の `0 ≤ t ≤ 1`）。
-/

section TwoIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 二つの印の弱い形（One index を 3 回）：`C` が `A, B` の間、`C'` が `A', B'` の間（同じ比 `u`）なら
`d(C,C') ≤ (1-u)² d(A,A') + (1-u)u (d(A,B') + d(B,A')) + u² d(B,B')`。
原典 L496–498 の「一端ずつ動かすと、二つの端点を独立に選んだ平均になる」に当たる（原典は式にしていない）。
(wire-busemann)（L588–590）より弱い：交差項 `d(A,B')`, `d(B,A')` が残る。
原典にない限定：`A, B, C, A', B', C'` は相異なる。 -/
theorem busemann_wire_weak {A B C A' B' C' : J}
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) (hA'B' : A' ≠ B') (hA'C' : A' ≠ C')
    (hC'B' : C' ≠ B') (hAA' : A ≠ A') (hAB' : A ≠ B') (hAC' : A ≠ C') (hBA' : B ≠ A')
    (hBB' : B ≠ B') (hBC' : B ≠ C') (hCC' : C ≠ C')
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') :
    P.d C C' ≤ (1 - u) ^ 2 * P.d A A' + (1 - u) * u * (P.d A B' + P.d B A') +
      u ^ 2 * P.d B B' := by
  have h1 := P.oneIndex_wire (z := C') hAC'.symm hBC'.symm hCC'.symm hAB hAC hCB hdAC hdCB
  have h2 := P.oneIndex_wire (z := A) hAA' hAB' hAC' hA'B' hA'C' hC'B' hdAC' hdCB'
  have h3 := P.oneIndex_wire (z := B) hBA' hBB' hBC' hA'B' hA'C' hC'B' hdAC' hdCB'
  rw [P.d_comm C' A, P.d_comm C' B] at h1
  rw [P.d_comm C C']
  have e2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu1)
  have e3 := mul_le_mul_of_nonneg_left h3 hu0
  nlinarith [h1, e2, e3]

/-- (wire-busemann)（原典 L588–590）の端の場合 `u ∈ {0, 1}`：弱い形の交差項が消える。
原典にない限定：`A, B, C, A', B', C'` は相異なる。`0 < u < 1` の場合は含まない（未証明）。 -/
theorem busemann_wire_of_endpoint {A B C A' B' C' : J}
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) (hA'B' : A' ≠ B') (hA'C' : A' ≠ C')
    (hC'B' : C' ≠ B') (hAA' : A ≠ A') (hAB' : A ≠ B') (hAC' : A ≠ C') (hBA' : B ≠ A')
    (hBB' : B ≠ B') (hBC' : B ≠ C') (hCC' : C ≠ C')
    {u : ℝ} (hu : u = 0 ∨ u = 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') :
    P.d C C' ≤ (1 - u) * P.d A A' + u * P.d B B' := by
  have hu0 : 0 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have hu1 : u ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
  have h := P.busemann_wire_weak hAB hAC hCB hA'B' hA'C' hC'B' hAA' hAB' hAC' hBA' hBB' hBC' hCC'
    hu0 hu1 hdAC hdCB hdAC' hdCB'
  rcases hu with rfl | rfl
  · ring_nf at h ⊢; linarith
  · ring_nf at h ⊢; linarith

end SpectralPoint

/-- 実体：有理数体の上、6 者 `Fin 6` の切断 `{0, 2, 3, 5}` の切断ランクの点で、
`A = 0, B = 1, C = 2, A' = 3, B' = 4, C' = 5, u = 0` とすると `busemann_wire_weak` の仮定が
すべて成り立つ。切断ランクの点は線の距離が `0` か `1` しか取らないので、
`0 < u < 1` で `d(A,B) > 0` の実例はこの種の点では作れない（この実例は退化した `u = 0`）。 -/
theorem busemann_wire_weak_witness :
    let P := cutRankPoint ℚ ({0, 2, 3, 5} : Finset (Fin 6)) ⟨0, by simp⟩ ⟨1, by decide⟩
    P.d 0 2 = 0 * P.d 0 1 ∧ P.d 2 1 = (1 - 0) * P.d 0 1 ∧
      P.d 3 5 = 0 * P.d 3 4 ∧ P.d 5 4 = (1 - 0) * P.d 3 4 ∧
      P.d 2 5 ≤ (1 - 0) ^ 2 * P.d 0 3 + (1 - 0) * 0 * (P.d 0 4 + P.d 1 3) + 0 ^ 2 * P.d 1 4 := by
  intro P
  have hd : ∀ a b : Fin 6, P.d a b =
      Real.logb 2 ((if (a ∈ ({0, 2, 3, 5} : Finset (Fin 6)) ↔ b ∈ ({0, 2, 3, 5} : Finset (Fin 6)))
        then 1 else 2 : ℕ) : ℝ) :=
    fun a b => by
      show Real.logb 2 ((cutRank _ (wire ℚ a b 2) : ℕ) : ℝ) = _
      rw [cutRank_wire]
  have h02 : P.d 0 2 = 0 * P.d 0 1 := by rw [hd, hd]; simp
  have h21 : P.d 2 1 = (1 - 0) * P.d 0 1 := by rw [hd, hd]; simp
  have h35 : P.d 3 5 = 0 * P.d 3 4 := by rw [hd, hd]; simp
  have h54 : P.d 5 4 = (1 - 0) * P.d 3 4 := by rw [hd, hd]; simp
  exact ⟨h02, h21, h35, h54, P.busemann_wire_weak (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) le_rfl zero_le_one h02 h21 h35 h54⟩

end TwoIndex

end DIMENTION.SpectralCurvature

namespace DIMENTION.SpectralCurvature

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section MarkedIndex

namespace OneIndex

variable (K) in
/-- 印の付いたテンソル：元の添字 `o`（者 `j` ごとに `Fin (n j)`）と、大きさ `Q` の印の添字 `k` の係数
（原典 L405–413 の「局所因子 `k^q` を指定したテンソル」）。
原典にない限定：印の添字は元の添字と別の引数 `Fin Q` として持ち、置いた者では
（元の添字, 印の添字）の対（`finProdFinEquiv`）で 1 本の添字にまとめる。 -/
abbrev MTensor {J : Type*} (n : J → ℕ) (Q : ℕ) := (∀ j, Fin (n j)) → Fin Q → K

theorem diagShape_self (X : J) (Q : ℕ) : diagShape ({X} : Finset J) Q X = Q := by
  simp [diagShape]

/-- 印を者 `X` に置いたテンソル `T_X`（原典 L410–413）：者 `j` の添字は対
（元の添字, 印の添字）で、印の添字は `X` だけで大きさ `Q`、他では大きさ 1。 -/
def place {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J) :
    Tensor K (fun j => n j * diagShape ({X} : Finset J) Q j) :=
  fun i => M (fun j => (finProdFinEquiv.symm (i j)).1)
    (Fin.cast (diagShape_self X Q) (finProdFinEquiv.symm (i X)).2)

/-- 印の付いたテンソルの積（元の添字は者ごとに対、印の添字も対）。 -/
def mprod {n n' : J → ℕ} {Q Q' : ℕ} (M : MTensor K n Q) (M' : MTensor K n' Q') :
    MTensor K (fun j => n j * n' j) (Q * Q') :=
  fun o k => M (fun j => (finProdFinEquiv.symm (o j)).1) (finProdFinEquiv.symm k).1 *
    M' (fun j => (finProdFinEquiv.symm (o j)).2) (finProdFinEquiv.symm k).2

/-- 印の付いたテンソルの冪（原典 L458 の `T^n`、印の大きさは `Q^m`）。 -/
def mpow {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) : (m : ℕ) → MTensor K (pshape n m) (Q ^ m)
  | 0 => fun _ _ => 1
  | m + 1 => mprod (mpow M m) M

theorem split_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (h : a * b = a' * b')
    (z : Fin (a * b)) :
    finProdFinEquiv.symm (Fin.cast h z) =
      (Fin.cast ha (finProdFinEquiv.symm z).1, Fin.cast hb (finProdFinEquiv.symm z).2) := by
  subst ha hb; rfl

theorem cast_join {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (h : a * b = a' * b')
    (x : Fin a) (y : Fin b) :
    Fin.cast h (finProdFinEquiv (x, y)) = finProdFinEquiv (Fin.cast ha x, Fin.cast hb y) := by
  subst ha hb; rfl

theorem split_mark (X : J) (Q Q' : ℕ) (z : Fin (diagShape ({X} : Finset J) (Q * Q') X)) :
    finProdFinEquiv.symm (Fin.cast (diagShape_self X (Q * Q')) z) =
      (Fin.cast (diagShape_self X Q) (finProdFinEquiv.symm (Fin.cast (diagShape_mul {X} Q Q' X) z)).1,
       Fin.cast (diagShape_self X Q')
        (finProdFinEquiv.symm (Fin.cast (diagShape_mul {X} Q Q' X) z)).2) := by
  rw [← split_cast (diagShape_self X Q) (diagShape_self X Q') (by rw [diagShape_self, diagShape_self])]
  rfl

theorem split_mark' (X : J) (Q Q' : ℕ) (a : Fin (diagShape ({X} : Finset J) Q X))
    (b : Fin (diagShape ({X} : Finset J) Q' X)) :
    finProdFinEquiv.symm (Fin.cast (diagShape_self X (Q * Q'))
        (Fin.cast (diagShape_mul {X} Q Q' X).symm (finProdFinEquiv (a, b)))) =
      (Fin.cast (diagShape_self X Q) a, Fin.cast (diagShape_self X Q') b) := by
  have : Fin.cast (diagShape_self X (Q * Q'))
      (Fin.cast (diagShape_mul {X} Q Q' X).symm (finProdFinEquiv (a, b))) =
      finProdFinEquiv (Fin.cast (diagShape_self X Q) a, Fin.cast (diagShape_self X Q') b) := by
    rw [← cast_join (diagShape_self X Q) (diagShape_self X Q')
      (by rw [diagShape_self, diagShape_self])]
    rfl
  rw [this, Equiv.symm_apply_apply]

theorem place_mprod_restricts {n n' : J → ℕ} {Q Q' : ℕ} (M : MTensor K n Q)
    (M' : MTensor K n' Q') (X : J) :
    Restricts (place (mprod M M') X) (tprod (place M X) (place M' X)) := by
  refine restricts_of_comp _ _ (fun j x =>
    finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
        (finProdFinEquiv.symm (Fin.cast (diagShape_mul {X} Q Q' j) (finProdFinEquiv.symm x).2)).1),
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
        (finProdFinEquiv.symm (Fin.cast (diagShape_mul {X} Q Q' j) (finProdFinEquiv.symm x).2)).2)))
    (fun i' => ?_)
  simp only [place, mprod, tprod, Equiv.symm_apply_apply, split_mark]

theorem mprod_place_restricts {n n' : J → ℕ} {Q Q' : ℕ} (M : MTensor K n Q)
    (M' : MTensor K n' Q') (X : J) :
    Restricts (tprod (place M X) (place M' X)) (place (mprod M M') X) := by
  refine restricts_of_comp _ _ (fun j x =>
    finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1),
      Fin.cast (diagShape_mul {X} Q Q' j).symm
        (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
          (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2))))
    (fun i' => ?_)
  simp only [place, mprod, tprod, Equiv.symm_apply_apply, split_mark']

theorem place_ne_zero {n : J → ℕ} {Q : ℕ} {M : MTensor K n Q} (hM : M ≠ 0) (X : J) :
    ∃ i, place M X i ≠ 0 := by
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hM
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ho
  refine ⟨fun j => finProdFinEquiv (o j, ⟨if j = X then k else 0, by
    by_cases hj : j = X
    · subst hj; simp [diagShape]
    · simp [diagShape, hj]⟩), ?_⟩
  have e : place M X (fun j => finProdFinEquiv (o j, ⟨if j = X then k else 0, by
      by_cases hj : j = X
      · subst hj; simp [diagShape]
      · simp [diagShape, hj]⟩)) = M o k := by
    simp only [place, Equiv.symm_apply_apply]
    congr 1
  rw [e]; exact hk

end OneIndex

namespace SpectralPoint

open OneIndex

variable (P : SpectralPoint K J)

/-- 印の付いたテンソルの積の値段は積（印を同じ者に置くとき）。 -/
theorem F_place_mprod {n n' : J → ℕ} {Q Q' : ℕ} (M : MTensor K n Q) (M' : MTensor K n' Q')
    (X : J) : P.F (place (mprod M M') X) = P.F (place M X) * P.F (place M' X) := by
  rw [← P.mul]
  exact le_antisymm (P.mono _ _ (place_mprod_restricts M M' X))
    (P.mono _ _ (mprod_place_restricts M M' X))

/-- `F((T^n)_X) = F(T_X)^n`。 -/
theorem F_place_mpow {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J) (m : ℕ) :
    P.F (place (mpow M m) X) = P.F (place M X) ^ m := by
  induction m with
  | zero =>
    rw [show P.F (place M X) ^ 0 = 1 from pow_zero _]
    exact P.F_eq_one _ (fun j => by simp only [pshape, pow_zero, diagShape_one, one_mul])
      (fun _ => rfl)
  | succ m ih =>
    show P.F (place (mprod (mpow M m) M) X) = _
    rw [P.F_place_mprod, ih, pow_succ]

/-- 零でないテンソルの値は 1 以上（零でない成分を単位へ縮める）。 -/
theorem one_le_F_of_ne {n : J → ℕ} (T : Tensor K n) {i₀ : ∀ j, Fin (n j)} (h : T i₀ ≠ 0)
    (j₀ : J) : 1 ≤ P.F T := by
  have hr : Restricts (unitT K (J := J)) T := by
    refine ⟨fun j _ k => if k = i₀ j then (if j = j₀ then (T i₀)⁻¹ else 1) else 0,
      fun i' => ?_⟩
    rw [Fintype.sum_eq_single i₀]
    · simp only [if_true, Finset.prod_ite_eq', Finset.mem_univ, unitT]
      rw [inv_mul_cancel₀ h]
    · intro i hi
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  have := P.mono _ _ hr
  rwa [P.unit] at this

theorem one_le_F_place {n : J → ℕ} {Q : ℕ} {M : MTensor K n Q} (hM : M ≠ 0) (X : J) :
    1 ≤ P.F (place M X) := by
  obtain ⟨i, hi⟩ := place_ne_zero hM X
  exact P.one_le_F_of_ne _ hi X

end SpectralPoint

end MarkedIndex

end DIMENTION.SpectralCurvature

namespace DIMENTION.SpectralCurvature

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section MarkedContract

namespace OneIndex

/-- `place M X` を積の和に分ける局所因子（`p = (o, k)`、係数 `M o k` は者 `X` に載せる）。 -/
def pv {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J) (p : (∀ j, Fin (n j)) × Fin Q) (j : J)
    (x : Fin (n j * diagShape ({X} : Finset J) Q j)) : K :=
  (if (finProdFinEquiv.symm x).1 = p.1 j then 1 else 0) *
    (if j = X then (if ((finProdFinEquiv.symm x).2 : ℕ) = p.2 then M p.1 p.2 else 0) else 1)

theorem place_eq_sum {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J)
    (i : ∀ j, Fin (n j * diagShape ({X} : Finset J) Q j)) :
    place M X i = ∑ p ∈ (univ : Finset ((∀ j, Fin (n j)) × Fin Q)), ∏ j, pv M X p j (i j) := by
  set o : ∀ j, Fin (n j) := fun j => (finProdFinEquiv.symm (i j)).1 with ho
  set k : Fin Q := Fin.cast (diagShape_self X Q) (finProdFinEquiv.symm (i X)).2 with hk
  rw [Finset.sum_eq_single (o, k)]
  · simp only [pv, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.prod_eq_one (fun j _ => if_pos rfl), one_mul, if_pos (by simp [k])]
    rfl
  · intro p _ hp
    by_cases h1 : p.1 = o
    · have h2 : p.2 ≠ k := fun h => hp (Prod.ext h1 h)
      refine Finset.prod_eq_zero (Finset.mem_univ X) ?_
      simp only [pv, if_true]
      rw [if_pos (show (finProdFinEquiv.symm (i X)).1 = p.1 X by rw [h1]),
        if_neg (fun h => h2 (Fin.ext (by rw [hk, Fin.val_cast]; exact h.symm))), mul_zero]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h1
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [pv]
      rw [if_neg (fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem place_local_sum {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (X : J)
    (p : (∀ j, Fin (n j)) × Fin Q) (j : J) (f : Fin (n j) → ℕ → K) :
    ∑ y : Fin (n j * diagShape ({X} : Finset J) Q j),
        f (finProdFinEquiv.symm y).1 ((finProdFinEquiv.symm y).2 : ℕ) * pv M X p j y =
      (if j = X then M p.1 p.2 else 1) * f (p.1 j) (if j = X then (p.2 : ℕ) else 0) := by
  rw [sum_finProd]
  simp only [pv, Equiv.symm_apply_apply]
  rw [Fintype.sum_eq_single (p.1 j) (fun a ha => Finset.sum_eq_zero fun z _ => by simp [ha])]
  simp only [if_true, one_mul]
  by_cases hj : j = X
  · subst hj
    rw [Fintype.sum_eq_single ⟨p.2, by simp [diagShape]⟩]
    · simp [mul_comm]
    · intro z hz
      have : (z : ℕ) ≠ p.2 := fun e => hz (Fin.ext e)
      simp [this]
  · rw [sum_fin_one (by simp [diagShape, hj])]
    simp [hj]

theorem sum_dker_mul {S : Finset J} {q h : ℕ} (hh : h < q) (j : J) (f : ℕ → K) (c : K) :
    ∑ z : Fin (diagShape S q j), f z * (c * dker (K := K) S h j z) =
      f (if j ∈ S then h else 0) * c := by
  rw [← sum_dker hh j (fun z => f z * c)]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `place M X ⊗ diag S₂ q₂ ⊗ diag S₃ q₃` の局所縮約の行列（核 `κ` は目標の添字と
源の値 `(元の添字, 印の値, ラベル, ラベル)` で書く）。 -/
def kerP (n₁ : J → ℕ) (X : J) (Q : ℕ) (S₂ : Finset J) (q₂ : ℕ) (S₃ : Finset J) (q₃ : ℕ)
    {n' : J → ℕ} (κ : ∀ j, Fin (n' j) → Fin (n₁ j) → ℕ → ℕ → ℕ → K) (j : J) :
    Matrix (Fin (n' j))
      (Fin (n₁ j * diagShape ({X} : Finset J) Q j * diagShape S₂ q₂ j * diagShape S₃ q₃ j)) K :=
  fun x k => κ j x (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).1
    ((finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).2 : ℕ)
    ((finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 : ℕ) ((finProdFinEquiv.symm k).2 : ℕ)

theorem kerP_local {n' n₁ : J → ℕ} {Q : ℕ} (M : MTensor K n₁ Q) (X : J) {S₂ S₃ : Finset J}
    {q₂ q₃ : ℕ} (p : (∀ j, Fin (n₁ j)) × Fin Q) (j : J) (x : Fin (n' j))
    (κ : ∀ j, Fin (n' j) → Fin (n₁ j) → ℕ → ℕ → ℕ → K) {s g : ℕ} (hs : s < q₂) (hg : g < q₃) :
    ∑ k, kerP n₁ X Q S₂ q₂ S₃ q₃ κ j x k *
        (pv M X p j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 *
          dker (K := K) S₂ s j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
        dker (K := K) S₃ g j (finProdFinEquiv.symm k).2) =
      (if j = X then M p.1 p.2 else 1) * κ j x (p.1 j) (if j = X then (p.2 : ℕ) else 0)
        (if j ∈ S₂ then s else 0) (if j ∈ S₃ then g else 0) := by
  rw [sum_finProd]
  simp only [kerP, Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun y _ => sum_dker_mul hg j _ _]
  rw [sum_finProd]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun y1 _ => sum_dker_mul hs j
    (fun c => κ j x (finProdFinEquiv.symm y1).1 ((finProdFinEquiv.symm y1).2 : ℕ) c
      (if j ∈ S₃ then g else 0)) (pv M X p j y1)]
  exact place_local_sum M X p j (fun a1 a2 => κ j x a1 a2 (if j ∈ S₂ then s else 0)
    (if j ∈ S₃ then g else 0))

/-- `place M X ⊗ diag S₂ q₂ ⊗ diag S₃ q₃` を局所核で縮約すると、`(o, k)` と共通ラベル `(s, g)` の和。 -/
theorem contract_place2 {n' n₁ : J → ℕ} {Q : ℕ} (M : MTensor K n₁ Q) (X : J)
    {S₂ S₃ : Finset J} (h₂ : S₂.Nonempty) (h₃ : S₃.Nonempty) (q₂ q₃ : ℕ)
    (κ : ∀ j, Fin (n' j) → Fin (n₁ j) → ℕ → ℕ → ℕ → K) (i' : ∀ j, Fin (n' j)) :
    ∑ i, (∏ j, kerP n₁ X Q S₂ q₂ S₃ q₃ κ j (i' j) (i j)) *
        tprod (tprod (place M X) (diag K S₂ q₂)) (diag K S₃ q₃) i
      = ∑ p : (∀ j, Fin (n₁ j)) × Fin Q, M p.1 p.2 * ∑ s ∈ range q₂, ∑ g ∈ range q₃,
          ∏ j, κ j (i' j) (p.1 j) (if j = X then (p.2 : ℕ) else 0) (if j ∈ S₂ then s else 0)
            (if j ∈ S₃ then g else 0) := by
  have h12 := tprod_eq_sum (place M X) (diag K S₂ q₂)
    (univ : Finset ((∀ j, Fin (n₁ j)) × Fin Q)) (range q₂)
    (fun p j k => pv M X p j k) (fun s j k => dker (K := K) S₂ s j k)
    (place_eq_sum M X) (diag_eq_sum h₂ le_rfl)
  have h123 := tprod_eq_sum (tprod (place M X) (diag K S₂ q₂)) (diag K S₃ q₃)
    (univ ×ˢ range q₂) (range q₃)
    (fun pp j (k : Fin (n₁ j * diagShape ({X} : Finset J) Q j * diagShape S₂ q₂ j)) =>
      pv M X pp.1 j (finProdFinEquiv.symm k).1 *
        dker (K := K) S₂ pp.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₃ s j k) h12 (diag_eq_sum h₃ le_rfl)
  rw [contract_of_sum _ ((univ ×ˢ range q₂) ×ˢ range q₃)
    (fun ppp j (k : Fin (n₁ j * diagShape ({X} : Finset J) Q j * diagShape S₂ q₂ j *
        diagShape S₃ q₃ j)) =>
      pv M X ppp.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 *
        dker (K := K) S₂ ppp.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₃ ppp.2 j (finProdFinEquiv.symm k).2) h123,
    Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.prod_congr rfl fun j _ => kerP_local M X p j (i' j) κ (mem_range.mp hs)
    (mem_range.mp hg), Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (mem_univ _)]

end OneIndex

end MarkedContract

end DIMENTION.SpectralCurvature

namespace DIMENTION.SpectralCurvature

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section MarkedSplit

namespace OneIndex

/-- 目標の添字 `((元, 印), 線)` の元の添字。 -/
abbrev tO {a b c : ℕ} (x : Fin (a * b * c)) : Fin a :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1
/-- 目標の添字の印の値。 -/
abbrev tM {a b c : ℕ} (x : Fin (a * b * c)) : ℕ :=
  ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2 : ℕ)
/-- 目標の添字の線の値。 -/
abbrev tY {a b c : ℕ} (x : Fin (a * b * c)) : ℕ := ((finProdFinEquiv.symm x).2 : ℕ)

theorem prod_three {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) (f : J → K)
    (hf : ∀ j, j ≠ A → j ≠ B → j ≠ C → f j = 1) :
    ∏ j, f j = f A * f B * f C := by
  rw [← Finset.prod_subset (Finset.subset_univ ({A, B, C} : Finset J)) (fun j _ hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hf j hj.1 hj.2.1 hj.2.2)]
  rw [prod_insert (by simp [hAB, hAC]), prod_insert (by simp [hCB.symm]), prod_singleton]
  ring

theorem prod_two {A B : J} (hAB : A ≠ B) (f : J → K) (hf : ∀ j, j ≠ A → j ≠ B → f j = 1) :
    ∏ j, f j = f A * f B := by
  rw [← Finset.prod_subset (Finset.subset_univ ({A, B} : Finset J)) (fun j _ hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hf j hj.1 hj.2)]
  rw [prod_insert (by simp [hAB]), prod_singleton]

theorem Dv_fin {Q : ℕ} (k : Fin Q) : (Dv Q k : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) = Dm k := by
  unfold Dv; rw [dif_pos k.2]

theorem Lv_of_lt {Q x : ℕ} (h : x < Q) :
    (Lv Q x : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) = Lm ⟨x, h⟩ := by
  unfold Lv; rw [dif_pos h]

/-- 元の添字の一致の積。 -/
theorem prod_orig_eq {n : J → ℕ} (u : ∀ j, Fin (n j)) (o : ∀ j, Fin (n j)) :
    ∏ j, (if u j = o j then (1 : K) else 0) = if u = o then 1 else 0 := by
  rw [Finset.prod_boole]
  by_cases h : u = o
  · rw [if_pos (fun j _ => congrFun h j), if_pos h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [if_neg (fun h' => hj (h' j (mem_univ j))), if_neg h]

/-- `(o, k)` の和で、元の添字を固定する因子があれば `o` が決まる。 -/
theorem sum_pair_orig {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (u : ∀ j, Fin (n j))
    (G : Fin Q → K) :
    ∑ p : (∀ j, Fin (n j)) × Fin Q, M p.1 p.2 * ((if u = p.1 then 1 else 0) * G p.2) =
      ∑ k, M u k * G k := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single u]
  · simp
  · intro o ho
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg (Ne.symm ho)]; ring

/-! ### 一般の印での 2 つの配列（原典 L459–476） -/

/-- 1 つ目の配列の局所核。源は `(T_B ⊗ E_AC(R)) ⊗ E_CB(R₊)`。元の添字はそのまま、
`A` では `α` をそのまま、`C` では `L_i`（`i` は新しい印）、`B` では `D_k`（`k` は `T_B` の印）。 -/
noncomputable def kOne (A B C : J) (Q b : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({C} : Finset J) Q j * diagShape ({A, B} : Finset J) (Q.choose b) j))
    (a1 : Fin (n j)) (a2 c e : ℕ) : K :=
  (if (tO x) = a1 then 1 else 0) *
    (if j = A then (if (tY x) = c then 1 else 0)
    else if j = C then Lv Q (tM x) (lvl Q (b + 1) e) (lvl Q b c)
    else if j = B then Dv Q a2 (lvl Q b (tY x)) (lvl Q (b + 1) e)
    else 1)

/-- 2 つ目の配列の局所核。源は `(T_A ⊗ E_AC(R₋)) ⊗ E_CB(R)`。
`A` では `D_k`（`k` は `T_A` の印）、`C` では `L_i`、`B` では `β` をそのまま。 -/
noncomputable def kTwo (A B C : J) (Q b : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({C} : Finset J) Q j * diagShape ({A, B} : Finset J) (Q.choose b) j))
    (a1 : Fin (n j)) (a2 c e : ℕ) : K :=
  (if (tO x) = a1 then 1 else 0) *
    (if j = A then Dv Q a2 (lvl Q (b - 1) c) (lvl Q b (tY x))
    else if j = C then Lv Q (tM x) (lvl Q b e) (lvl Q (b - 1) c)
    else if j = B then (if (tY x) = e then 1 else 0)
    else 1)

/-- 1 つ目の配列の源 `(T_B ⊗ E_AC(R)) ⊗ E_CB(R₊)`。 -/
def bigOneG {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :=
  tprod (tprod (place M B) (wire K A C (Q.choose b))) (wire K C B (Q.choose (b + 1)))

/-- 2 つ目の配列の源 `(T_A ⊗ E_AC(R₋)) ⊗ E_CB(R)`。 -/
def bigTwoG {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :=
  tprod (tprod (place M A) (wire K A C (Q.choose (b - 1)))) (wire K C B (Q.choose b))

/-- 1 つ目の配列（`bigOneG` の局所縮約として定義）。 -/
noncomputable def arrOneG {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :
    Tensor K (fun j => n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j) :=
  fun i' => ∑ i, (∏ j, kerP n B Q {A, C} (Q.choose b) {C, B} (Q.choose (b + 1))
    (kOne A B C Q b n) j (i' j) (i j)) * bigOneG M A B C b i

/-- 2 つ目の配列（`bigTwoG` の局所縮約として定義）。 -/
noncomputable def arrTwoG {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :
    Tensor K (fun j => n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j) :=
  fun i' => ∑ i, (∏ j, kerP n A Q {A, C} (Q.choose (b - 1)) {C, B} (Q.choose b)
    (kTwo A B C Q b n) j (i' j) (i j)) * bigTwoG M A B C b i

theorem arrOneG_restricts {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :
    Restricts (arrOneG M A B C b) (bigOneG M A B C b) := ⟨_, fun _ => rfl⟩

theorem arrTwoG_restricts {n : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (A B C : J) (b : ℕ) :
    Restricts (arrTwoG M A B C b) (bigTwoG M A B C b) := ⟨_, fun _ => rfl⟩

section ArraysG

variable {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
include hAB hAC hCB

theorem kOne_prod {n : J → ℕ} {Q b : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j))
    (o : ∀ j, Fin (n j)) (k : ℕ) (c e : ℕ) :
    ∏ j, kOne (K := K) A B C Q b n j (i' j) (o j) (if j = B then k else 0)
        (if j ∈ ({A, C} : Finset J) then c else 0) (if j ∈ ({C, B} : Finset J) then e else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        ((if (tY (i' A)) = c then 1 else 0) * Dv Q k (lvl Q b (tY (i' B))) (lvl Q (b + 1) e) *
          Lv Q (tM (i' C)) (lvl Q (b + 1) e) (lvl Q b c)) := by
  unfold kOne
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_three hAB hAC hCB _ (fun j h1 h2 h3 => by simp [h1, h2, h3])]
  simp [hAC, hCB, hAB.symm, hAC.symm, hCB.symm]

theorem kTwo_prod {n : J → ℕ} {Q b : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j))
    (o : ∀ j, Fin (n j)) (k : ℕ) (c e : ℕ) :
    ∏ j, kTwo (K := K) A B C Q b n j (i' j) (o j) (if j = A then k else 0)
        (if j ∈ ({A, C} : Finset J) then c else 0) (if j ∈ ({C, B} : Finset J) then e else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        (Dv Q k (lvl Q (b - 1) c) (lvl Q b (tY (i' A))) * (if (tY (i' B)) = e then 1 else 0) *
          Lv Q (tM (i' C)) (lvl Q b e) (lvl Q (b - 1) c)) := by
  unfold kTwo
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_three hAB hAC hCB _ (fun j h1 h2 h3 => by simp [h1, h2, h3])]
  simp [hAC, hCB, hAB.symm, hAC.symm, hCB.symm]

/-- 1 つ目の配列の成分：`∑_k T(…k…) (D_k L_i)_{βα}`（原典 L462–465 の左）。 -/
theorem arrOneG_apply {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hR : 1 ≤ Q.choose b)
    (i' : ∀ j, Fin (n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j)) :
    arrOneG M A B C b i' = ∑ k : Fin Q, M (fun j => tO (i' j)) k *
      (Dv Q k * Lv Q (tM (i' C)) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
        (lvl Q b (tY (i' B))) (lvl Q b (tY (i' A))) := by
  have hα : (tY (i' A)) < Q.choose b := val_lt_of_shape hR A _
  unfold arrOneG bigOneG wire
  rw [contract_place2 M B ⟨A, by simp⟩ ⟨C, by simp⟩]
  simp only [kOne_prod hAB hAC hCB]
  rw [← sum_pair_orig M (fun j => tO (i' j))]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Matrix.mul_apply, sum_level (b := b + 1) _ (fun S hS => by
    by_cases h0 : (Lv Q (tM (i' C)) S (lvl Q b (tY (i' A))) : K) = 0
    · rw [h0, mul_zero]
    · exact absurd ((Lv_grade h0).trans (by rw [lvl_card hα])) hS)]
  calc ∑ c ∈ range (Q.choose b), ∑ e ∈ range (Q.choose (b + 1)),
        (if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
          ((if (tY (i' A)) = c then 1 else 0) * Dv Q p.2 (lvl Q b (tY (i' B))) (lvl Q (b + 1) e) *
            Lv Q (tM (i' C)) (lvl Q (b + 1) e) (lvl Q b c))
      = ∑ c ∈ range (Q.choose b), (if (tY (i' A)) = c then 1 else 0) *
          ((if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
            ∑ e ∈ range (Q.choose (b + 1)), Dv Q p.2 (lvl Q b (tY (i' B))) (lvl Q (b + 1) e) *
              Lv Q (tM (i' C)) (lvl Q (b + 1) e) (lvl Q b c)) :=
        Finset.sum_congr rfl fun c _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
    _ = _ := sum_delta hα _

/-- 2 つ目の配列の成分：`∑_k T(…k…) (L_i D_k)_{βα}`（原典 L462–465 の右）。 -/
theorem arrTwoG_apply {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hb : 1 ≤ b)
    (hR : 1 ≤ Q.choose b)
    (i' : ∀ j, Fin (n j * diagShape ({C} : Finset J) Q j *
      diagShape ({A, B} : Finset J) (Q.choose b) j)) :
    arrTwoG M A B C b i' = ∑ k : Fin Q, M (fun j => tO (i' j)) k *
      (Lv Q (tM (i' C)) * Dv Q k : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
        (lvl Q b (tY (i' B))) (lvl Q b (tY (i' A))) := by
  have hα : (tY (i' A)) < Q.choose b := val_lt_of_shape hR A _
  have hβ : (tY (i' B)) < Q.choose b := val_lt_of_shape hR B _
  unfold arrTwoG bigTwoG wire
  rw [contract_place2 M A ⟨A, by simp⟩ ⟨C, by simp⟩]
  simp only [kTwo_prod hAB hAC hCB]
  rw [← sum_pair_orig M (fun j => tO (i' j))]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Matrix.mul_apply, sum_level (b := b - 1) _ (fun S hS => by
    by_cases h0 : (Dv Q p.2 S (lvl Q b (tY (i' A))) : K) = 0
    · rw [h0, mul_zero]
    · have := Dv_grade h0
      rw [lvl_card hα] at this
      exact absurd (by omega) hS)]
  calc ∑ c ∈ range (Q.choose (b - 1)), ∑ e ∈ range (Q.choose b),
        (if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
          (Dv Q p.2 (lvl Q (b - 1) c) (lvl Q b (tY (i' A))) * (if (tY (i' B)) = e then 1 else 0) *
            Lv Q (tM (i' C)) (lvl Q b e) (lvl Q (b - 1) c))
      = ∑ c ∈ range (Q.choose (b - 1)), ∑ e ∈ range (Q.choose b),
          (if (tY (i' B)) = e then 1 else 0) *
          ((if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
            (Lv Q (tM (i' C)) (lvl Q b e) (lvl Q (b - 1) c) *
              Dv Q p.2 (lvl Q (b - 1) c) (lvl Q b (tY (i' A))))) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
    _ = ∑ c ∈ range (Q.choose (b - 1)),
          ((if (fun j => tO (i' j)) = p.1 then (1 : K) else 0) *
            (Lv Q (tM (i' C)) (lvl Q b (tY (i' B))) (lvl Q (b - 1) c) *
              Dv Q p.2 (lvl Q (b - 1) c) (lvl Q b (tY (i' A))))) :=
        Finset.sum_congr rfl fun c _ => sum_delta hβ _
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- 一般の印での分解（原典 L459–468）：`T_C ⊗ E_AB(R)` は 2 つの配列の和。
外積の恒等式 `D_k L_i + L_i D_k = δ_{ik} I`（`anticomm_apply`）だけを使う。 -/
theorem wire_splitG {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hb : 1 ≤ b) (hbQ : b + 1 ≤ Q) :
    tprod (place M C) (wire K A B (Q.choose b)) = arrOneG M A B C b + arrTwoG M A B C b := by
  have hQ : 1 ≤ Q := by omega
  have hR : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
  funext i'
  rw [Pi.add_apply, arrOneG_apply hAB hAC hCB M hR, arrTwoG_apply hAB hAC hCB M hb hR,
    ← Finset.sum_add_distrib]
  have hi : (tM (i' C)) < Q := val_lt_of_shape hQ C _
  have hα : (tY (i' A)) < Q.choose b := val_lt_of_shape hR A _
  have hβ : (tY (i' B)) < Q.choose b := val_lt_of_shape hR B _
  simp only [← mul_add, Dv_fin, Lv_of_lt hi, ← Matrix.add_apply, anticomm_apply]
  rw [Fintype.sum_eq_single ⟨_, hi⟩ (fun k hk => by rw [if_neg (fun h => hk h.1.symm), mul_zero])]
  unfold tprod place
  rw [wire_apply]
  simp only [true_and]
  have hm : Fin.cast (diagShape_self C Q)
      (finProdFinEquiv.symm (finProdFinEquiv.symm (i' C)).1).2 = ⟨_, hi⟩ := rfl
  rw [hm]
  congr 1
  by_cases h : (tY (i' A)) = (tY (i' B))
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h (lvl_inj hβ hα h').symm)]

end ArraysG

end OneIndex

end MarkedSplit

end DIMENTION.SpectralCurvature

namespace DIMENTION.SpectralCurvature

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section MarkedMain

namespace OneIndex

/-- 添字の移動（原典 L418–420）の局所核。源は `(T_B ⊗ E_AB(Q)) ⊗ E_A(1)`。
`A` では新しい印の値を線のラベルへ、`B` では古い印の値を線のラベルへ合わせる。 -/
noncomputable def kMove (A B : J) (Q : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A} : Finset J) Q j)) (a1 : Fin (n j)) (a2 c _g : ℕ) : K :=
  (if (finProdFinEquiv.symm x).1 = a1 then 1 else 0) *
    (if j = A then (if ((finProdFinEquiv.symm x).2 : ℕ) = c then 1 else 0)
    else if j = B then (if a2 = c then 1 else 0)
    else 1)

theorem kMove_prod {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({A} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kMove (K := K) A B Q n j (i' j) (o j) (if j = B then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({A} : Finset J) then g else 0) =
      (if (fun j => (finProdFinEquiv.symm (i' j)).1) = o then 1 else 0) *
        ((if ((finProdFinEquiv.symm (i' A)).2 : ℕ) = s then 1 else 0) *
          (if k = s then 1 else 0)) := by
  unfold kMove
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB.symm]

/-- 添字の移動（原典 L418–420）：`T_A` は `T_B ⊗ E_AB(Q)`（と次元 1 の対角）の局所制限。 -/
theorem place_move_restricts {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q : ℕ} (hQ : 1 ≤ Q)
    (M : MTensor K n Q) :
    Restricts (place M A) (tprod (tprod (place M B) (wire K A B Q)) (diag K {A} 1)) := by
  refine ⟨kerP n B Q {A, B} Q {A} 1 (kMove A B Q n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M B ⟨A, by simp⟩ ⟨A, by simp⟩ Q 1]
  simp only [kMove_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => (finProdFinEquiv.symm (i' j)).1
  set m : ℕ := ((finProdFinEquiv.symm (i' A)).2 : ℕ)
  have hm : m < Q := val_lt_of_shape hQ A _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range Q, (if o = p.1 then (1 : K) else 0) *
        ((if m = s then 1 else 0) * (if (p.2 : ℕ) = s then 1 else 0)) =
      (if o = p.1 then (1 : K) else 0) * (if (p.2 : ℕ) = m then 1 else 0) := by
    intro p
    calc ∑ s ∈ range Q, (if o = p.1 then (1 : K) else 0) *
          ((if m = s then 1 else 0) * (if (p.2 : ℕ) = s then 1 else 0))
        = ∑ s ∈ range Q, (if m = s then 1 else 0) *
          ((if o = p.1 then (1 : K) else 0) * (if (p.2 : ℕ) = s then 1 else 0)) :=
          Finset.sum_congr rfl fun s _ => by ring
      _ = _ := sum_delta hm _
  rw [Finset.sum_congr rfl fun p _ => by rw [e p], sum_pair_orig M o (fun k => if (k : ℕ) = m then 1 else 0),
    Fintype.sum_eq_single ⟨m, hm⟩ (fun k hk => by
      rw [if_neg (fun h => hk (Fin.ext h)), mul_zero]), if_pos rfl, mul_one]
  rfl

theorem val_zero_of_not_mem {S : Finset J} {q : ℕ} {j : J} (hj : j ∉ S)
    (x : Fin (diagShape S q j)) : (x : ℕ) = 0 := by
  have := x.2; simp only [diagShape, if_neg hj] at this; omega

/-- 線を印のあるテンソルとして見たもの：元の添字は者 `z` に 1 本（次元 `q`）、印の値と一致で 1。 -/
def wireM (z : J) (q : ℕ) : MTensor K (diagShape ({z} : Finset J) q) q :=
  fun o k => if (o z : ℕ) = k then 1 else 0

theorem wireM_ne_zero (z : J) {q : ℕ} (hq : 1 ≤ q) : (wireM (K := K) z q) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun j => ⟨0, by unfold diagShape; split_ifs <;> omega⟩))
    ⟨0, by omega⟩
  simp [wireM] at this

/-- 照合：`place (wireM z q) X` は線 `wire X z q` の局所制限。 -/
theorem place_wireM_restricts {X z : J} (hXz : X ≠ z) {q : ℕ} :
    Restricts (place (wireM (K := K) z q) X) (wire K X z q) := by
  refine restricts_of_comp _ _ (fun j x => ⟨((finProdFinEquiv.symm x).1 : ℕ) +
      ((finProdFinEquiv.symm x).2 : ℕ), ?_⟩) (fun i' => ?_)
  · generalize finProdFinEquiv.symm x = y
    have h1 := y.1.2
    have h2 := y.2.2
    by_cases hj : j = z
    · subst hj; simp [diagShape, hXz.symm] at h1 h2 ⊢; omega
    · by_cases hX : j = X
      · subst hX; simp [diagShape, hj] at h1 h2 ⊢; omega
      · simp [diagShape, hj, hX] at h1 h2 ⊢; omega
  · have hz : ((finProdFinEquiv.symm (i' X)).1 : ℕ) = 0 :=
      val_zero_of_not_mem (S := {z}) (q := q) (by simpa using hXz) _
    have hX : ((finProdFinEquiv.symm (i' z)).2 : ℕ) = 0 :=
      val_zero_of_not_mem (S := {X}) (q := q) (by simpa using hXz.symm) _
    simp only [place, wireM, wire_apply, Fin.val_cast, hz, hX, zero_add, add_zero]
    by_cases h : ((finProdFinEquiv.symm (i' z)).1 : ℕ) = ((finProdFinEquiv.symm (i' X)).2 : ℕ)
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- 照合：線 `wire X z q` は `place (wireM z q) X` の局所制限。 -/
theorem wire_place_wireM_restricts {X z : J} (hXz : X ≠ z) {q : ℕ} :
    Restricts (wire K X z q) (place (wireM (K := K) z q) X) := by
  refine restricts_of_comp _ _ (fun j k => finProdFinEquiv
      (⟨if j = z then (k : ℕ) else 0, ?_⟩, ⟨if j = X then (k : ℕ) else 0, ?_⟩)) (fun i' => ?_)
  · have := k.2; unfold diagShape at this ⊢
    by_cases hj : j = z
    · subst hj; simp [hXz.symm] at this ⊢; omega
    · simp [hj]
  · have := k.2; unfold diagShape at this ⊢
    by_cases hj : j = X
    · subst hj; simp [hXz] at this ⊢; omega
    · simp [hj]
  · simp only [place, wireM, wire_apply, Equiv.symm_apply_apply, Fin.val_cast, if_true]
    by_cases h : (i' X : ℕ) = i' z
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

end OneIndex

open OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 照合：`F(place (wireM z q) X) = q^{d(X,z)}`。 -/
theorem F_place_wireM {X z : J} (hXz : X ≠ z) {q : ℕ} (hq : 1 ≤ q) :
    P.F (place (wireM (K := K) z q) X) = (q : ℝ) ^ P.d X z := by
  rw [← P.F_wire_eq_rpow X z hq]
  exact le_antisymm (P.mono _ _ (place_wireM_restricts hXz))
    (P.mono _ _ (wire_place_wireM_restricts hXz))

/-- 添字の移動の評価（原典 L418–420）：`F(T_A) ≤ Q^{d(A,B)} F(T_B)`。 -/
theorem F_place_move {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q : ℕ} (hQ : 1 ≤ Q)
    (M : MTensor K n Q) :
    P.F (place M A) ≤ (Q : ℝ) ^ P.d A B * P.F (place M B) := by
  have h := P.mono _ _ (place_move_restricts hAB hQ M)
  rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hQ, P.F_diag_one, mul_one] at h
  linarith

/-- 劣加法性と局所実現から（原典 L477–483、一般の印）：
`F(T_C) R^{d(A,B)} ≤ F(T_B) R^{d(A,C)} R₊^{d(C,B)} + F(T_A) R₋^{d(A,C)} R^{d(C,B)}`。 -/
theorem F_place_split {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hb : 1 ≤ b) (hbQ : b + 1 ≤ Q) :
    P.F (place M C) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B ≤
      P.F (place M B) * ((Q.choose b : ℕ) : ℝ) ^ P.d A C *
          ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d C B +
        P.F (place M A) * ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A C *
          ((Q.choose b : ℕ) : ℝ) ^ P.d C B := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos (by omega)
  have hRp : 1 ≤ Q.choose (b + 1) := Nat.choose_pos hbQ
  have hRm : 1 ≤ Q.choose (b - 1) := Nat.choose_pos (by omega)
  have e0 : P.F (tprod (place M C) (wire K A B (Q.choose b))) =
      P.F (place M C) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B := by
    rw [P.mul, P.F_wire_eq_rpow _ _ hR]
  have e1 : P.F (bigOneG M A B C b) = P.F (place M B) * ((Q.choose b : ℕ) : ℝ) ^ P.d A C *
      ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d C B := by
    unfold bigOneG
    rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hR, P.F_wire_eq_rpow _ _ hRp]
  have e2 : P.F (bigTwoG M A B C b) = P.F (place M A) *
      ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A C * ((Q.choose b : ℕ) : ℝ) ^ P.d C B := by
    unfold bigTwoG
    rw [P.mul, P.mul, P.F_wire_eq_rpow _ _ hRm, P.F_wire_eq_rpow _ _ hR]
  rw [← e0, ← e1, ← e2, wire_splitG hAB hAC hCB M hb hbQ]
  exact (P.F_add_le _ _).trans (add_le_add (P.mono _ _ (arrOneG_restricts M A B C b))
    (P.mono _ _ (arrTwoG_restricts M A B C b)))

/-- 実数の変形（`decompIneq_of_between` の後半と同じ計算）。 -/
theorem decomp_of_split {FA FB FC R Rp Rm t u : ℝ} (hR : 0 < R) (hRp : 0 ≤ Rp) (hRm : 0 ≤ Rm)
    (h : FC * R ^ t ≤ FB * R ^ (u * t) * Rp ^ ((1 - u) * t) +
      FA * Rm ^ (u * t) * R ^ ((1 - u) * t)) :
    FC ≤ FB * (Rp / R) ^ ((1 - u) * t) + FA * (Rm / R) ^ (u * t) := by
  have hsplit : R ^ t = R ^ (u * t) * R ^ ((1 - u) * t) := by
    rw [← Real.rpow_add hR]; congr 1; ring
  rw [Real.div_rpow hRp hR.le, Real.div_rpow hRm hR.le]
  set r1 := R ^ (u * t)
  set r2 := R ^ ((1 - u) * t)
  have hr1 : 0 < r1 := Real.rpow_pos_of_pos hR _
  have hr2 : 0 < r2 := Real.rpow_pos_of_pos hR _
  rw [hsplit] at h
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ hr2.ne' hr1.ne', le_div_iff₀ (by positivity)]
  calc FC * (r2 * r1) = FC * (r1 * r2) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- 分解の不等式（原典 L484–486）を一般の印のあるテンソルで：`T^n`（印の次元 `q^n`）に
`F_place_split` を当て、`F((T^n)_X) = F(T_X)^n`（`F_place_mpow`）で戻す。 -/
theorem decompIneq_place {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    {n : J → ℕ} {q : ℕ} (M : MTensor K n q) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    DecompIneq q (P.F (place M A)) (P.F (place M B)) (P.F (place M C)) (P.d A B) u := by
  intro m b _ hb hbQ
  have h := P.F_place_split hAB hAC hCB (mpow M m) hb hbQ
  rw [P.F_place_mpow, P.F_place_mpow, P.F_place_mpow, hdAC, hdCB] at h
  have hR : (0 : ℝ) < (((q ^ m).choose b : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  exact decomp_of_split hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h

/-- 一般の Lemma "One index"（原典 L450–491）：`d(A,C) = u·d(A,B)`, `d(C,B) = (1-u)·d(A,B)` なら、
印のある零でないテンソル `M` について `F(T_C) ≤ F(T_A)^{1-u} F(T_B)^u`。
原典にない限定：`A, B, C` は相異なる（原典は同じ者でもよいとする）。印のあるテンソルは
`MTensor`（元の添字 × 印 `Fin q`）の形に限る。`0 ≤ u ≤ 1` は使わない（仮定から外した）。
`F(T_X)` の正値性は `one_le_F_place`（`M ≠ 0` から `1 ≤ F`）で出す。 -/
theorem oneIndex_place {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    {n : J → ℕ} {q : ℕ} (M : MTensor K n q) (hM : M ≠ 0) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    P.F (place M C) ≤ P.F (place M A) ^ (1 - u) * P.F (place M B) ^ u := by
  have hA := lt_of_lt_of_le one_pos (P.one_le_F_place hM A)
  have hB := lt_of_lt_of_le one_pos (P.one_le_F_place hM B)
  have hC := lt_of_lt_of_le one_pos (P.one_le_F_place hM C)
  rcases Nat.lt_or_ge q 2 with hq | hq
  · rcases Nat.lt_or_ge q 1 with hq0 | hq1
    · exact absurd (funext fun o => funext fun k => absurd k.2 (by omega)) hM
    · have h1 : q = 1 := by omega
      subst h1
      have mAB := P.F_place_move hAB le_rfl M
      have mBA := P.F_place_move hAB.symm le_rfl M
      have mCA := P.F_place_move hAC.symm le_rfl M
      have mAC := P.F_place_move hAC le_rfl M
      simp only [Nat.cast_one, Real.one_rpow, one_mul] at mAB mBA mCA mAC
      have eB : P.F (place M B) = P.F (place M A) := le_antisymm mBA mAB
      have eC : P.F (place M C) = P.F (place M A) := le_antisymm mCA mAC
      rw [eB, eC, ← Real.rpow_add hA]
      simp
  · have ht : 0 ≤ P.d A B :=
      Real.logb_nonneg one_lt_two (P.F_wire_ge_one A B one_le_two)
    have hq1 : 1 ≤ q := by omega
    have hc := P.d_comm A B
    have mAB := P.F_place_move hAB hq1 M
    have mBA := P.F_place_move hAB.symm hq1 M
    rw [← hc] at mBA
    exact oneIndex_core hq hA hB hC ht mAB mBA (P.decompIneq_place hAB hAC hCB M hdAC hdCB)

/-- `oneIndex_place` の対数形：`log F(T_C) ≤ (1-u) log F(T_A) + u log F(T_B)`。 -/
theorem oneIndex_place_log {A B C : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    {n : J → ℕ} {q : ℕ} (M : MTensor K n q) (hM : M ≠ 0) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    Real.log (P.F (place M C)) ≤
      (1 - u) * Real.log (P.F (place M A)) + u * Real.log (P.F (place M B)) := by
  have hA := lt_of_lt_of_le one_pos (P.one_le_F_place hM A)
  have hB := lt_of_lt_of_le one_pos (P.one_le_F_place hM B)
  have hC := lt_of_lt_of_le one_pos (P.one_le_F_place hM C)
  have h := Real.log_le_log hC (P.oneIndex_place hAB hAC hCB M hM hdAC hdCB)
  rwa [Real.log_mul (Real.rpow_pos_of_pos hA _).ne' (Real.rpow_pos_of_pos hB _).ne',
    Real.log_rpow hA, Real.log_rpow hB] at h

/-- 系：既存の `oneIndex_wire` を `oneIndex_place`（`M = wireM z 2`）から出し直したもの。 -/
theorem oneIndex_wire_of_place {z A B C : J} (hzA : z ≠ A) (hzB : z ≠ B) (hzC : z ≠ C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B) {u : ℝ}
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B) :
    P.d z C ≤ (1 - u) * P.d z A + u * P.d z B := by
  have h := P.oneIndex_place_log hAB hAC hCB (wireM (K := K) z 2) (wireM_ne_zero z one_le_two)
    hdAC hdCB
  rw [P.F_place_wireM hzA.symm one_le_two, P.F_place_wireM hzB.symm one_le_two,
    P.F_place_wireM hzC.symm one_le_two, Nat.cast_ofNat, Real.log_rpow two_pos,
    Real.log_rpow two_pos, Real.log_rpow two_pos, P.d_comm C z, P.d_comm A z, P.d_comm B z] at h
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

end SpectralPoint

end MarkedMain

end DIMENTION.SpectralCurvature


namespace DIMENTION.SpectralCurvature

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-!
## 2 印の同時凸性と Busemann 型不等式（PLAN_JOINT.md J1–J6、prices.tex 492–612 行の言い換え）

2 つの印 `X`（第 1 次元 `q₁`）・`Y`（第 2 次元 `q₂`）を持つテンソル `MTensor2` を置き、
`Claim(κ)`（`JClaim`）を `κ = 1`（積の評価）から `κ ↦ κ/2`（冪・分割・`exists_level` の極限）で
`κ = (1/2)^k` まで下げ、`k → ∞` で `jointConvex_two`、`wireV` に当てて `busemann_wire`、
`A = A'`, `B = B'` で `interval_point_unique` を得る。

原典に無い限定:
* 印は 2 つ、両方の比は同じ `u`（原典の一般の `μ` の選び方ではなく同じ選び方だけ）。
* 当事者集合 `J` は有限、次数の符号化は `lvl`（既存の `OneIndex` の形）。
* 印付きテンソルは `MTensor`／`MTensor2`（印の次元を最後の添字に置く形）で表す。
* 各三点組の中で `A ≠ B, A ≠ C, C ≠ B`（`A', B', C'` も同様）を仮定する。三点組をまたぐ
  相異は仮定しない（`C = C'` なども許す）。
-/
section JointMarks

namespace OneIndex

variable (K) in
/-- 印 2 個のテンソル：元の添字 `o` と、印 1 の値（`Fin Q₁`）・印 2 の値（`Fin Q₂`）の係数。 -/
abbrev MTensor2 {J : Type*} (n : J → ℕ) (Q₁ Q₂ : ℕ) := (∀ j, Fin (n j)) → Fin Q₁ → Fin Q₂ → K

/-- 印 2 を者 `Y` に置いて土台へ繰り込み、印 1 だけを残したもの。 -/
def at2 {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (Y : J) :
    MTensor K (fun j => n j * diagShape ({Y} : Finset J) Q₂ j) Q₁ :=
  fun o k => V (fun j => (finProdFinEquiv.symm (o j)).1) k
    (Fin.cast (diagShape_self Y Q₂) (finProdFinEquiv.symm (o Y)).2)

/-- 印 1 を者 `X` に置いて土台へ繰り込み、印 2 だけを残したもの。 -/
def at1 {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X : J) :
    MTensor K (fun j => n j * diagShape ({X} : Finset J) Q₁ j) Q₂ :=
  fun o l => V (fun j => (finProdFinEquiv.symm (o j)).1)
    (Fin.cast (diagShape_self X Q₁) (finProdFinEquiv.symm (o X)).2) l

/-- 3 つ組の添字の 2 番目と 3 番目の入れ替え。 -/
def swap23 {a b c : ℕ} (x : Fin (a * b * c)) : Fin (a * c * b) :=
  finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
    (finProdFinEquiv.symm x).2), (finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2)

theorem place_at1_restricts {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X Y : J) :
    Restricts (place (at1 V X) Y) (place (at2 V Y) X) :=
  restricts_of_comp _ _ (fun _ x => swap23 x)
    (fun i' => by simp only [place, at1, at2, swap23, Equiv.symm_apply_apply])

theorem place_at2_restricts {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X Y : J) :
    Restricts (place (at2 V Y) X) (place (at1 V X) Y) :=
  restricts_of_comp _ _ (fun _ x => swap23 x)
    (fun i' => by simp only [place, at1, at2, swap23, Equiv.symm_apply_apply])

/-- 土台の添字の付け替え（局所写像 `e`）は、印を置いた後の制限を与える。 -/
theorem place_reindex {n n' : J → ℕ} {Q : ℕ} (M : MTensor K n Q) (M' : MTensor K n' Q)
    (e : ∀ j, Fin (n' j) → Fin (n j)) (h : ∀ o k, M' o k = M (fun j => e j (o j)) k) (X : J) :
    Restricts (place M' X) (place M X) :=
  restricts_of_comp _ _ (fun j x => finProdFinEquiv (e j (finProdFinEquiv.symm x).1,
      (finProdFinEquiv.symm x).2)) (fun i' => by simp only [place, h, Equiv.symm_apply_apply])

/-- 印 2 個のテンソルの積。 -/
def mprod2 {n n' : J → ℕ} {Q₁ Q₂ Q₁' Q₂' : ℕ} (V : MTensor2 K n Q₁ Q₂)
    (V' : MTensor2 K n' Q₁' Q₂') : MTensor2 K (fun j => n j * n' j) (Q₁ * Q₁') (Q₂ * Q₂') :=
  fun o k l => V (fun j => (finProdFinEquiv.symm (o j)).1) (finProdFinEquiv.symm k).1
      (finProdFinEquiv.symm l).1 *
    V' (fun j => (finProdFinEquiv.symm (o j)).2) (finProdFinEquiv.symm k).2
      (finProdFinEquiv.symm l).2

/-- 印 2 個のテンソルの冪。 -/
def mpow2 {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) :
    (m : ℕ) → MTensor2 K (pshape n m) (Q₁ ^ m) (Q₂ ^ m)
  | 0 => fun _ _ _ => 1
  | m + 1 => mprod2 (mpow2 V m) V

/-- 積の土台の並べ替え（印 2 の対を分ける）。 -/
def eMul (Y : J) (n n' : J → ℕ) (Q₂ Q₂' : ℕ) (j : J)
    (x : Fin (n j * n' j * diagShape ({Y} : Finset J) (Q₂ * Q₂') j)) :
    Fin (n j * diagShape ({Y} : Finset J) Q₂ j * (n' j * diagShape ({Y} : Finset J) Q₂' j)) :=
  finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
      (finProdFinEquiv.symm (Fin.cast (diagShape_mul {Y} Q₂ Q₂' j) (finProdFinEquiv.symm x).2)).1),
    finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
      (finProdFinEquiv.symm (Fin.cast (diagShape_mul {Y} Q₂ Q₂' j) (finProdFinEquiv.symm x).2)).2))

/-- `eMul` の逆向き。 -/
def eMul' (Y : J) (n n' : J → ℕ) (Q₂ Q₂' : ℕ) (j : J)
    (z : Fin (n j * diagShape ({Y} : Finset J) Q₂ j * (n' j * diagShape ({Y} : Finset J) Q₂' j))) :
    Fin (n j * n' j * diagShape ({Y} : Finset J) (Q₂ * Q₂') j) :=
  finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm z).2).1),
    Fin.cast (diagShape_mul {Y} Q₂ Q₂' j).symm
      (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2,
        (finProdFinEquiv.symm (finProdFinEquiv.symm z).2).2)))

theorem at2_mprod_apply {n n' : J → ℕ} {Q₁ Q₂ Q₁' Q₂' : ℕ} (V : MTensor2 K n Q₁ Q₂)
    (V' : MTensor2 K n' Q₁' Q₂') (Y : J) (o) (k) :
    at2 (mprod2 V V') Y o k =
      mprod (at2 V Y) (at2 V' Y) (fun j => eMul Y n n' Q₂ Q₂' j (o j)) k := by
  simp only [at2, mprod, mprod2, eMul, Equiv.symm_apply_apply, split_mark]

theorem mprod_at2_apply {n n' : J → ℕ} {Q₁ Q₂ Q₁' Q₂' : ℕ} (V : MTensor2 K n Q₁ Q₂)
    (V' : MTensor2 K n' Q₁' Q₂') (Y : J) (o) (k) :
    mprod (at2 V Y) (at2 V' Y) o k =
      at2 (mprod2 V V') Y (fun j => eMul' Y n n' Q₂ Q₂' j (o j)) k := by
  simp only [at2, mprod, mprod2, eMul', Equiv.symm_apply_apply, split_mark']

theorem at2_ne_zero {n : J → ℕ} {Q₁ Q₂ : ℕ} {V : MTensor2 K n Q₁ Q₂} (hV : V ≠ 0) (Y : J) :
    at2 V Y ≠ 0 := by
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hV
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ho
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hk
  intro h
  have := congrFun (congrFun h (fun j => finProdFinEquiv (o j, ⟨if j = Y then (l : ℕ) else 0, by
    by_cases hj : j = Y
    · subst hj; simp [diagShape]
    · simp [diagShape, hj]⟩))) k
  simp [at2] at this
  exact hl this

theorem at1_ne_zero {n : J → ℕ} {Q₁ Q₂ : ℕ} {V : MTensor2 K n Q₁ Q₂} (hV : V ≠ 0) (X : J) :
    at1 V X ≠ 0 := by
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hV
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ho
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hk
  intro h
  have := congrFun (congrFun h (fun j => finProdFinEquiv (o j, ⟨if j = X then (k : ℕ) else 0, by
    by_cases hj : j = X
    · subst hj; simp [diagShape]
    · simp [diagShape, hj]⟩))) l
  simp [at1] at this
  exact hl this

end OneIndex

open OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem F_place_at1 {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X Y : J) :
    P.F (place (at1 V X) Y) = P.F (place (at2 V Y) X) :=
  le_antisymm (P.mono _ _ (place_at1_restricts V X Y)) (P.mono _ _ (place_at2_restricts V X Y))

theorem F_place2_mprod {n n' : J → ℕ} {Q₁ Q₂ Q₁' Q₂' : ℕ} (V : MTensor2 K n Q₁ Q₂)
    (V' : MTensor2 K n' Q₁' Q₂') (X Y : J) :
    P.F (place (at2 (mprod2 V V') Y) X) = P.F (place (at2 V Y) X) * P.F (place (at2 V' Y) X) := by
  rw [← P.F_place_mprod]
  exact le_antisymm (P.mono _ _ (place_reindex _ _ _ (at2_mprod_apply V V' Y) X))
    (P.mono _ _ (place_reindex _ _ _ (mprod_at2_apply V V' Y) X))

theorem F_place2_mpow {n : J → ℕ} {Q₁ Q₂ : ℕ} (V : MTensor2 K n Q₁ Q₂) (X Y : J) (m : ℕ) :
    P.F (place (at2 (mpow2 V m) Y) X) = P.F (place (at2 V Y) X) ^ m := by
  induction m with
  | zero =>
    rw [show P.F (place (at2 V Y) X) ^ 0 = 1 from pow_zero _]
    exact P.F_eq_one _ (fun j => by simp only [pshape, pow_zero, diagShape_one, one_mul])
      (fun _ => rfl)
  | succ m ih =>
    show P.F (place (at2 (mprod2 (mpow2 V m) V) Y) X) = _
    rw [P.F_place2_mprod, ih, pow_succ]

end SpectralPoint

namespace OneIndex

/-- 子テンソルの係数行列 1：`D_k L_i`。 -/
noncomputable def gOne (Q : ℕ) (i k : ℕ) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K :=
  Dv Q k * Lv Q i

/-- 子テンソルの係数行列 2：`L_i D_k`。 -/
noncomputable def gTwo (Q : ℕ) (i k : ℕ) : Matrix (Finset (Fin Q)) (Finset (Fin Q)) K :=
  Lv Q i * Dv Q k

/-- 子テンソル：`A, B` に次元 `R = C(Q,b)` のラベル `α, β` を足し、印 `k` を新しい印 `i` に
`G i k` の `(β, α)` 成分で付け替える。 -/
noncomputable def insM {n : J → ℕ} {Q : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    MTensor K (fun j => n j * diagShape ({A, B} : Finset J) (Q.choose b) j) Q :=
  fun o i => ∑ k : Fin Q, M (fun j => (finProdFinEquiv.symm (o j)).1) k *
    G i k (lvl Q b ((finProdFinEquiv.symm (o B)).2 : ℕ))
      (lvl Q b ((finProdFinEquiv.symm (o A)).2 : ℕ))

theorem insM_add {n : J → ℕ} {Q b : ℕ} (A B : J) (M : MTensor K n Q) (o) (i : Fin Q) :
    insM A B b (gOne (K := K) Q) M o i + insM A B b (gTwo (K := K) Q) M o i =
      if lvl Q b ((finProdFinEquiv.symm (o B)).2 : ℕ) = lvl Q b ((finProdFinEquiv.symm (o A)).2 : ℕ)
      then M (fun j => (finProdFinEquiv.symm (o j)).1) i else 0 := by
  unfold insM gOne gTwo
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add, ← Matrix.add_apply, Dv_fin, Lv_of_lt i.2, Fin.eta, anticomm_apply]
  rw [Fintype.sum_eq_single i (fun k hk => by rw [if_neg (fun h => hk h.1.symm), mul_zero])]
  simp

/-- 分割（相異の仮定なし）：`T_C ⊗ E_AB(R)` は 2 つの子テンソルを `C` に置いたものの和の制限。 -/
theorem wire_split_ins {A B C : J} {n : J → ℕ} {Q b : ℕ} (M : MTensor K n Q) (hbQ : b ≤ Q) :
    Restricts (tprod (place M C) (wire K A B (Q.choose b)))
      (place (insM A B b (gOne (K := K) Q) M) C + place (insM A B b (gTwo (K := K) Q) M) C) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine restricts_of_comp _ _ (fun _ x => swap23 x) (fun i' => ?_)
  rw [Pi.add_apply]
  unfold place
  rw [insM_add]
  unfold tprod
  rw [wire_apply]
  simp only [swap23, Equiv.symm_apply_apply]
  have hα : ((finProdFinEquiv.symm (i' A)).2 : ℕ) < Q.choose b := val_lt_of_shape hR A _
  have hβ : ((finProdFinEquiv.symm (i' B)).2 : ℕ) < Q.choose b := val_lt_of_shape hR B _
  by_cases h : ((finProdFinEquiv.symm (i' A)).2 : ℕ) = (finProdFinEquiv.symm (i' B)).2
  · rw [if_pos h, if_pos (by rw [h]), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (lvl_inj hβ hα h').symm), mul_zero]

/-- 標準の実現（印を `A` に置く）の局所核。源は `(T_A ⊗ E_AB(R)) ⊗ E_A(1)`。 -/
noncomputable def kStdA (A B : J) (Q b : ℕ) (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
    (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j * diagShape ({A} : Finset J) Q j))
    (a1 : Fin (n j)) (a2 c _e : ℕ) : K :=
  (if tO x = a1 then 1 else 0) *
    (if j = A then G (tY x) a2 (lvl Q b c) (lvl Q b (tM x))
    else if j = B then (if tM x = c then 1 else 0) else 1)

/-- 標準の実現（印を `B` に置く）の局所核。源は `(T_B ⊗ E_AB(R)) ⊗ E_B(1)`。 -/
noncomputable def kStdB (A B : J) (Q b : ℕ) (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
    (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j * diagShape ({B} : Finset J) Q j))
    (a1 : Fin (n j)) (a2 c _e : ℕ) : K :=
  (if tO x = a1 then 1 else 0) *
    (if j = B then G (tY x) a2 (lvl Q b (tM x)) (lvl Q b c)
    else if j = A then (if tM x = c then 1 else 0) else 1)

/-- 別の実現 1 の局所核。源は `(T_B ⊗ E_AB(R₊)) ⊗ E_A(1)`。 -/
noncomputable def kAltOne (A B : J) (Q b : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j * diagShape ({A} : Finset J) Q j))
    (a1 : Fin (n j)) (a2 c _e : ℕ) : K :=
  (if tO x = a1 then 1 else 0) *
    (if j = A then Lv Q (tY x) (lvl Q (b + 1) c) (lvl Q b (tM x))
    else if j = B then Dv Q a2 (lvl Q b (tM x)) (lvl Q (b + 1) c) else 1)

/-- 別の実現 2 の局所核。源は `(T_A ⊗ E_AB(R₋)) ⊗ E_B(1)`。 -/
noncomputable def kAltTwo (A B : J) (Q b : ℕ) (n : J → ℕ) (j : J)
    (x : Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j * diagShape ({B} : Finset J) Q j))
    (a1 : Fin (n j)) (a2 c _e : ℕ) : K :=
  (if tO x = a1 then 1 else 0) *
    (if j = B then Lv Q (tY x) (lvl Q b (tM x)) (lvl Q (b - 1) c)
    else if j = A then Dv Q a2 (lvl Q (b - 1) c) (lvl Q b (tM x)) else 1)

section Real

variable {A B : J} (hAB : A ≠ B)
include hAB

theorem kStdA_prod {n : J → ℕ} {Q b : ℕ} (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
    (i' : ∀ j, Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j *
      diagShape ({A} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kStdA A B Q b G n j (i' j) (o j) (if j = A then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({A} : Finset J) then g else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        (G (tY (i' A)) k (lvl Q b s) (lvl Q b (tM (i' A))) * (if tM (i' B) = s then 1 else 0)) := by
  unfold kStdA
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB.symm]

theorem kStdB_prod {n : J → ℕ} {Q b : ℕ} (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K)
    (i' : ∀ j, Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j *
      diagShape ({B} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kStdB A B Q b G n j (i' j) (o j) (if j = B then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({B} : Finset J) then g else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        ((if tM (i' A) = s then 1 else 0) * G (tY (i' B)) k (lvl Q b (tM (i' B))) (lvl Q b s)) := by
  unfold kStdB
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB, hAB.symm]

theorem kAltOne_prod {n : J → ℕ} {Q b : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j *
      diagShape ({A} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kAltOne (K := K) A B Q b n j (i' j) (o j) (if j = B then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({A} : Finset J) then g else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        (Lv Q (tY (i' A)) (lvl Q (b + 1) s) (lvl Q b (tM (i' A))) *
          Dv Q k (lvl Q b (tM (i' B))) (lvl Q (b + 1) s)) := by
  unfold kAltOne
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB, hAB.symm]

theorem kAltTwo_prod {n : J → ℕ} {Q b : ℕ}
    (i' : ∀ j, Fin (n j * diagShape ({A, B} : Finset J) (Q.choose b) j *
      diagShape ({B} : Finset J) Q j)) (o : ∀ j, Fin (n j)) (k s g : ℕ) :
    ∏ j, kAltTwo (K := K) A B Q b n j (i' j) (o j) (if j = A then k else 0)
        (if j ∈ ({A, B} : Finset J) then s else 0) (if j ∈ ({B} : Finset J) then g else 0) =
      (if (fun j => tO (i' j)) = o then 1 else 0) *
        (Dv Q k (lvl Q (b - 1) s) (lvl Q b (tM (i' A))) *
          Lv Q (tY (i' B)) (lvl Q b (tM (i' B))) (lvl Q (b - 1) s)) := by
  unfold kAltTwo
  rw [Finset.prod_mul_distrib, prod_orig_eq]
  congr 1
  rw [prod_two hAB _ (fun j h1 h2 => by simp [h1, h2])]
  simp [hAB, hAB.symm]

/-- 標準の実現（`A`）：`(insM G M)_A ≤ (T_A ⊗ E_AB(R)) ⊗ E_A(1)`。 -/
theorem ins_std_A {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    Restricts (place (insM A B b G M) A)
      (tprod (tprod (place M A) (wire K A B (Q.choose b))) (diag K {A} 1)) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine ⟨kerP n A Q {A, B} (Q.choose b) {A} 1 (kStdA A B Q b G n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M A ⟨A, by simp⟩ ⟨A, by simp⟩ (Q.choose b) 1]
  simp only [kStdA_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => tO (i' j)
  have hβ : tM (i' B) < Q.choose b := val_lt_of_shape hR B _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range (Q.choose b), (if o = p.1 then (1 : K) else 0) *
        (G (tY (i' A)) p.2 (lvl Q b s) (lvl Q b (tM (i' A))) * (if tM (i' B) = s then 1 else 0)) =
      (if o = p.1 then (1 : K) else 0) *
        G (tY (i' A)) p.2 (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))) := by
    intro p
    rw [← sum_delta hβ (fun s => (if o = p.1 then (1 : K) else 0) *
      G (tY (i' A)) p.2 (lvl Q b s) (lvl Q b (tM (i' A))))]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun p _ => by rw [e p],
    sum_pair_orig M o (fun k => G (tY (i' A)) k (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))))]
  rfl

/-- 標準の実現（`B`）：`(insM G M)_B ≤ (T_B ⊗ E_AB(R)) ⊗ E_B(1)`。 -/
theorem ins_std_B {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    Restricts (place (insM A B b G M) B)
      (tprod (tprod (place M B) (wire K A B (Q.choose b))) (diag K {B} 1)) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine ⟨kerP n B Q {A, B} (Q.choose b) {B} 1 (kStdB A B Q b G n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M B ⟨A, by simp⟩ ⟨B, by simp⟩ (Q.choose b) 1]
  simp only [kStdB_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => tO (i' j)
  have hα : tM (i' A) < Q.choose b := val_lt_of_shape hR A _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range (Q.choose b), (if o = p.1 then (1 : K) else 0) *
        ((if tM (i' A) = s then 1 else 0) * G (tY (i' B)) p.2 (lvl Q b (tM (i' B))) (lvl Q b s)) =
      (if o = p.1 then (1 : K) else 0) *
        G (tY (i' B)) p.2 (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))) := by
    intro p
    rw [← sum_delta hα (fun s => (if o = p.1 then (1 : K) else 0) *
      G (tY (i' B)) p.2 (lvl Q b (tM (i' B))) (lvl Q b s))]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun p _ => by rw [e p],
    sum_pair_orig M o (fun k => G (tY (i' B)) k (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))))]
  rfl

/-- 別の実現 1：`(insM (D L) M)_A ≤ (T_B ⊗ E_AB(R₊)) ⊗ E_A(1)`（`R₊ = C(Q,b+1)`）。 -/
theorem ins_alt_one {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q) (M : MTensor K n Q) :
    Restricts (place (insM A B b (gOne (K := K) Q) M) A)
      (tprod (tprod (place M B) (wire K A B (Q.choose (b + 1)))) (diag K {A} 1)) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine ⟨kerP n B Q {A, B} (Q.choose (b + 1)) {A} 1 (kAltOne A B Q b n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M B ⟨A, by simp⟩ ⟨A, by simp⟩ (Q.choose (b + 1)) 1]
  simp only [kAltOne_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => tO (i' j)
  have hα : tM (i' A) < Q.choose b := val_lt_of_shape hR A _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range (Q.choose (b + 1)), (if o = p.1 then (1 : K) else 0) *
        (Lv Q (tY (i' A)) (lvl Q (b + 1) s) (lvl Q b (tM (i' A))) *
          Dv Q p.2 (lvl Q b (tM (i' B))) (lvl Q (b + 1) s)) =
      (if o = p.1 then (1 : K) else 0) *
        gOne Q (tY (i' A)) p.2 (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))) := by
    intro p
    unfold gOne
    rw [Matrix.mul_apply, sum_level (b := b + 1) _ (fun S hS => by
      by_cases h0 : (Lv Q (tY (i' A)) S (lvl Q b (tM (i' A))) : K) = 0
      · rw [h0, mul_zero]
      · exact absurd ((Lv_grade h0).trans (by rw [lvl_card hα])) hS), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun p _ => by rw [e p],
    sum_pair_orig M o (fun k => gOne Q (tY (i' A)) k (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))))]
  rfl

/-- 別の実現 2：`(insM (L D) M)_B ≤ (T_A ⊗ E_AB(R₋)) ⊗ E_B(1)`（`R₋ = C(Q,b-1)`）。 -/
theorem ins_alt_two {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q) (M : MTensor K n Q) :
    Restricts (place (insM A B b (gTwo (K := K) Q) M) B)
      (tprod (tprod (place M A) (wire K A B (Q.choose (b - 1)))) (diag K {B} 1)) := by
  have hR : 1 ≤ Q.choose b := Nat.choose_pos hbQ
  refine ⟨kerP n A Q {A, B} (Q.choose (b - 1)) {B} 1 (kAltTwo A B Q b n), fun i' => ?_⟩
  unfold wire
  rw [contract_place2 M A ⟨A, by simp⟩ ⟨B, by simp⟩ (Q.choose (b - 1)) 1]
  simp only [kAltTwo_prod hAB, Finset.sum_range_one]
  set o : ∀ j, Fin (n j) := fun j => tO (i' j)
  have hα : tM (i' A) < Q.choose b := val_lt_of_shape hR A _
  have e : ∀ p : (∀ j, Fin (n j)) × Fin Q,
      ∑ s ∈ range (Q.choose (b - 1)), (if o = p.1 then (1 : K) else 0) *
        (Dv Q p.2 (lvl Q (b - 1) s) (lvl Q b (tM (i' A))) *
          Lv Q (tY (i' B)) (lvl Q b (tM (i' B))) (lvl Q (b - 1) s)) =
      (if o = p.1 then (1 : K) else 0) *
        gTwo Q (tY (i' B)) p.2 (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))) := by
    intro p
    unfold gTwo
    rw [Matrix.mul_apply, sum_level (b := b - 1) _ (fun S hS => by
      by_cases h0 : (Dv Q p.2 S (lvl Q b (tM (i' A))) : K) = 0
      · rw [h0, mul_zero]
      · have := Dv_grade h0
        rw [lvl_card hα] at this
        exact absurd (by omega) hS), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun p _ => by rw [e p],
    sum_pair_orig M o (fun k => gTwo Q (tY (i' B)) k (lvl Q b (tM (i' B))) (lvl Q b (tM (i' A))))]
  rfl

end Real

/-- 印 2 個のテンソルの子：印 1 を `insM` と同じ規則で付け替え、印 2 はそのまま。 -/
noncomputable def ins2 {n : J → ℕ} {Q₁ Q₂ : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q₁)) (Finset (Fin Q₁)) K) (V : MTensor2 K n Q₁ Q₂) :
    MTensor2 K (fun j => n j * diagShape ({A, B} : Finset J) (Q₁.choose b) j) Q₁ Q₂ :=
  fun o i l => ∑ k : Fin Q₁, V (fun j => (finProdFinEquiv.symm (o j)).1) k l *
    G i k (lvl Q₁ b ((finProdFinEquiv.symm (o B)).2 : ℕ))
      (lvl Q₁ b ((finProdFinEquiv.symm (o A)).2 : ℕ))

theorem at2_ins2_apply {n : J → ℕ} {Q₁ Q₂ : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q₁)) (Finset (Fin Q₁)) K) (V : MTensor2 K n Q₁ Q₂) (Y : J)
    (o) (i) :
    at2 (ins2 A B b G V) Y o i = insM A B b G (at2 V Y) (fun j => swap23 (o j)) i := by
  simp only [at2, ins2, insM, swap23, Equiv.symm_apply_apply]

theorem insM_at2_apply {n : J → ℕ} {Q₁ Q₂ : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q₁)) (Finset (Fin Q₁)) K) (V : MTensor2 K n Q₁ Q₂) (Y : J)
    (o) (i) :
    insM A B b G (at2 V Y) o i = at2 (ins2 A B b G V) Y (fun j => swap23 (o j)) i := by
  simp only [at2, ins2, insM, swap23, Equiv.symm_apply_apply]

/-- 線を印 2 個のテンソルとして見たもの：元の添字は無し（次元 1）、2 つの印の値が等しいとき 1。 -/
def wireV : MTensor2 K (fun _ : J => 1) 2 2 := fun _ k l => if k = l then 1 else 0

theorem wireV_ne_zero : (wireV (K := K) (J := J)) ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrFun h (fun _ => ⟨0, Nat.one_pos⟩)) ⟨0, two_pos⟩) ⟨0, two_pos⟩
  simp [wireV] at this

theorem shape_pos {S : Finset J} {q : ℕ} (hq : 1 ≤ q) (j : J) : 0 < diagShape S q j := by
  unfold diagShape; split_ifs <;> omega

end OneIndex

open OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

theorem F_ins_std_A {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    P.F (place (insM A B b G M) A) ≤ P.F (place M A) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B := by
  have h := P.mono _ _ (ins_std_A hAB hbQ G M)
  rwa [P.mul, P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos hbQ), P.F_diag_one, mul_one] at h

theorem F_ins_std_B {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q)) (Finset (Fin Q)) K) (M : MTensor K n Q) :
    P.F (place (insM A B b G M) B) ≤ P.F (place M B) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B := by
  have h := P.mono _ _ (ins_std_B hAB hbQ G M)
  rwa [P.mul, P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos hbQ), P.F_diag_one, mul_one] at h

theorem F_ins_alt_one {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q b : ℕ} (hbQ : b + 1 ≤ Q)
    (M : MTensor K n Q) :
    P.F (place (insM A B b (gOne (K := K) Q) M) A) ≤
      P.F (place M B) * ((Q.choose (b + 1) : ℕ) : ℝ) ^ P.d A B := by
  have h := P.mono _ _ (ins_alt_one hAB (by omega : b ≤ Q) M)
  rwa [P.mul, P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos hbQ), P.F_diag_one, mul_one] at h

theorem F_ins_alt_two {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q)
    (M : MTensor K n Q) :
    P.F (place (insM A B b (gTwo (K := K) Q) M) B) ≤
      P.F (place M A) * ((Q.choose (b - 1) : ℕ) : ℝ) ^ P.d A B := by
  have h := P.mono _ _ (ins_alt_two hAB hbQ M)
  rwa [P.mul, P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos (by omega)), P.F_diag_one,
    mul_one] at h

/-- 分割の評価（相異の仮定なし）：`F(T_C) R^{d(A,B)} ≤ F(子 1 を C に) + F(子 2 を C に)`。 -/
theorem F_split_ins {A B C : J} {n : J → ℕ} {Q b : ℕ} (hbQ : b ≤ Q) (M : MTensor K n Q) :
    P.F (place M C) * ((Q.choose b : ℕ) : ℝ) ^ P.d A B ≤
      P.F (place (insM A B b (gOne (K := K) Q) M) C) +
        P.F (place (insM A B b (gTwo (K := K) Q) M) C) := by
  have h := P.mono _ _ (wire_split_ins (A := A) (B := B) (C := C) M hbQ)
  rw [P.mul, P.F_wire_eq_rpow _ _ (Nat.choose_pos hbQ)] at h
  exact h.trans (P.F_add_le _ _)

theorem F_place_ins2 {n : J → ℕ} {Q₁ Q₂ : ℕ} (A B : J) (b : ℕ)
    (G : ℕ → ℕ → Matrix (Finset (Fin Q₁)) (Finset (Fin Q₁)) K) (V : MTensor2 K n Q₁ Q₂)
    (X Y : J) :
    P.F (place (at2 (ins2 A B b G V) Y) X) = P.F (place (insM A B b G (at2 V Y)) X) :=
  le_antisymm
    (P.mono _ _ (place_reindex _ _ (fun _ x => swap23 x) (fun o i => at2_ins2_apply A B b G V Y o i) X))
    (P.mono _ _ (place_reindex _ _ (fun _ x => swap23 x) (fun o i => insM_at2_apply A B b G V Y o i) X))

theorem F_place2_zero {n : J → ℕ} {q₁ q₂ : ℕ} (X Y : J) :
    P.F (place (at2 (0 : MTensor2 K n q₁ q₂) Y) X) = 0 := by
  have : place (at2 (0 : MTensor2 K n q₁ q₂) Y) X = 0 := by funext i; rfl
  rw [this, P.zero]

theorem F_pos_place2 {n : J → ℕ} {q₁ q₂ : ℕ} {V : MTensor2 K n q₁ q₂} (hV : V ≠ 0) (X Y : J) :
    0 < P.F (place (at2 V Y) X) :=
  lt_of_lt_of_le one_pos (P.one_le_F_place (at2_ne_zero hV Y) X)

/-- 実数の補題：`F ≤ F₀^p R^t`, `F₀ ≤ e^N` なら `F ≤ e^{pN + t log R}`。 -/
theorem le_exp_of_bound {F F0 R N t : ℝ} {p : ℕ} (hR : 0 < R) (hF0 : 0 ≤ F0)
    (h : F ≤ F0 ^ p * R ^ t) (h0 : F0 ≤ Real.exp N) :
    F ≤ Real.exp (p * N + t * Real.log R) := by
  calc F ≤ F0 ^ p * R ^ t := h
    _ ≤ Real.exp N ^ p * R ^ t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF0 h0 p) (Real.rpow_nonneg hR.le _)
    _ = _ := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hR, ← Real.exp_add, mul_comm (Real.log R) t]

/-- 実数の補題：`1/Q ≤ y ≤ Q` なら `|log y| ≤ log Q`。 -/
theorem abs_log_le_of {y Q : ℝ} (hQ : 1 ≤ Q) (h1 : 1 ≤ Q * y) (h2 : y ≤ Q) :
    |Real.log y| ≤ Real.log Q := by
  have hy : 0 < y := by
    by_contra h; have := not_lt.mp h; nlinarith
  rw [abs_le]
  constructor
  · have := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul (by linarith) hy.ne'] at this
    linarith
  · exact Real.log_le_log hy h2

/-- 二項係数の比の対数の評価：`|log R₊ − log R| ≤ log Q`。 -/
theorem abs_log_choose_succ {Q b : ℕ} (hb : b + 1 ≤ Q) :
    |Real.log ((Q.choose (b + 1) : ℕ) : ℝ) - Real.log ((Q.choose b : ℕ) : ℝ)| ≤ Real.log Q := by
  have hR : (0 : ℝ) < (Q.choose b : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hRp : (0 : ℝ) < (Q.choose (b + 1) : ℕ) := by exact_mod_cast Nat.choose_pos hb
  rw [← Real.log_div hRp.ne' hR.ne', choose_succ_div (by omega)]
  have hb' : (b : ℝ) + 1 ≤ Q := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine abs_log_le_of (by linarith) ?_ ?_
  · rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- 二項係数の比の対数の評価：`|log R₋ − log R| ≤ log Q`。 -/
theorem abs_log_choose_pred {Q b : ℕ} (hb1 : 1 ≤ b) (hb : b ≤ Q) :
    |Real.log ((Q.choose (b - 1) : ℕ) : ℝ) - Real.log ((Q.choose b : ℕ) : ℝ)| ≤ Real.log Q := by
  have hR : (0 : ℝ) < (Q.choose b : ℕ) := by exact_mod_cast Nat.choose_pos hb
  have hRm : (0 : ℝ) < (Q.choose (b - 1) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [← Real.log_div hRm.ne' hR.ne', choose_pred_div hb1 hb]
  have hb' : (b : ℝ) ≤ Q := by exact_mod_cast hb
  have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  refine abs_log_le_of (by linarith) ?_ ?_
  · rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- J2（積の評価）：印 1 で One index、続いて印 2 で One index（`A, B` それぞれ）を当てると
`log F(V[C,C']) ≤ (1-u)N₀₀ + uN₁₁ + u(1-u)(N₀₁ + N₁₀ − N₀₀ − N₁₁)`。
`V = 0` でも成り立つ（左辺が 0）。 -/
theorem jprod_bound {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B')
    {n : J → ℕ} {q₁ q₂ : ℕ} (V : MTensor2 K n q₁ q₂) {N₀₀ N₀₁ N₁₀ N₁₁ : ℝ}
    (h00 : P.F (place (at2 V A') A) ≤ Real.exp N₀₀) (h01 : P.F (place (at2 V B') A) ≤ Real.exp N₀₁)
    (h10 : P.F (place (at2 V A') B) ≤ Real.exp N₁₀) (h11 : P.F (place (at2 V B') B) ≤ Real.exp N₁₁) :
    P.F (place (at2 V C') C) ≤ Real.exp ((1 - u) * N₀₀ + u * N₁₁ +
      u * (1 - u) * (N₀₁ + N₁₀ - N₀₀ - N₁₁)) := by
  by_cases hV : V = 0
  · subst hV; rw [P.F_place2_zero]; exact (Real.exp_pos _).le
  have hlog : ∀ {X Y : J} {N : ℝ}, P.F (place (at2 V Y) X) ≤ Real.exp N →
      Real.log (P.F (place (at2 V Y) X)) ≤ N := fun h =>
    (Real.log_le_iff_le_exp (P.F_pos_place2 hV _ _)).mpr h
  rw [← Real.log_le_iff_le_exp (P.F_pos_place2 hV _ _)]
  have e1 := P.oneIndex_place_log hAB hAC hCB (at2 V C') (at2_ne_zero hV C') hdAC hdCB
  have eA := P.oneIndex_place_log hA'B' hA'C' hC'B' (at1 V A) (at1_ne_zero hV A) hdAC' hdCB'
  have eB := P.oneIndex_place_log hA'B' hA'C' hC'B' (at1 V B) (at1_ne_zero hV B) hdAC' hdCB'
  simp only [P.F_place_at1] at eA eB
  have l00 := hlog h00
  have l01 := hlog h01
  have l10 := hlog h10
  have l11 := hlog h11
  have hv : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have a1 := mul_le_mul_of_nonneg_left eA hv
  have a2 := mul_le_mul_of_nonneg_left eB hu0
  have b1 := mul_le_mul_of_nonneg_left l00 (mul_nonneg hv hv)
  have b2 := mul_le_mul_of_nonneg_left l01 (mul_nonneg hv hu0)
  have b3 := mul_le_mul_of_nonneg_left l10 (mul_nonneg hu0 hv)
  have b4 := mul_le_mul_of_nonneg_left l11 (mul_nonneg hu0 hu0)
  nlinarith

variable (K) in
/-- 主張 `Claim(κ)`（計画 §4.4）：任意の印 2 個のテンソル `V` と、角の評価
`F(V[X,Y]) ≤ e^{N_XY}`（`X ∈ {A,B}`, `Y ∈ {A',B'}`）、差の条件
`|N₀₀ − N₁₀|, |N₀₁ − N₁₁| ≤ d(A,B) log q₁` から
`F(V[C,C']) ≤ exp((1-u)N₀₀ + uN₁₁ + κ u(1-u) max(N₀₁ + N₁₀ − N₀₀ − N₁₁, 0))`。 -/
def JClaim (P : SpectralPoint K J) (A B C A' B' C' : J) (u κ : ℝ) : Prop :=
  ∀ (n : J → ℕ) (q₁ q₂ : ℕ) (V : MTensor2 K n q₁ q₂) (N₀₀ N₀₁ N₁₀ N₁₁ : ℝ),
    P.F (place (at2 V A') A) ≤ Real.exp N₀₀ → P.F (place (at2 V B') A) ≤ Real.exp N₀₁ →
    P.F (place (at2 V A') B) ≤ Real.exp N₁₀ → P.F (place (at2 V B') B) ≤ Real.exp N₁₁ →
    |N₀₀ - N₁₀| ≤ P.d A B * Real.log q₁ → |N₀₁ - N₁₁| ≤ P.d A B * Real.log q₁ →
    P.F (place (at2 V C') C) ≤ Real.exp ((1 - u) * N₀₀ + u * N₁₁ +
      κ * (u * (1 - u)) * max (N₀₁ + N₁₀ - N₀₀ - N₁₁) 0)

/-- J2：`Claim(1)`（積の評価から）。 -/
theorem jclaim_one {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') :
    JClaim K P A B C A' B' C' u 1 := by
  intro n q₁ q₂ V N₀₀ N₀₁ N₁₀ N₁₁ h00 h01 h10 h11 _ _
  refine (P.jprod_bound hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB' V
    h00 h01 h10 h11).trans (Real.exp_le_exp.mpr ?_)
  have hw : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
  have := mul_le_mul_of_nonneg_left (le_max_left (N₀₁ + N₁₀ - N₀₀ - N₁₁) 0) hw
  linarith

/-- J3 の 1 段（冪 `p`・次数 `b` を固定）：`V^p` に分割を当て、2 つの子に `Claim(κ)` を当てる。
子 1 の角 `[A,B']` は別の実現（`T_B ⊗ E_AB(R₊)`）、子 2 の角 `[B,A']` は別の実現
（`T_A ⊗ E_AB(R₋)`）、他の角は標準の実現で評価する。 -/
theorem jstep_level {A B C A' B' C' : J} (hAB : A ≠ B) {u κ : ℝ}
    (hκ : JClaim K P A B C A' B' C' u κ)
    {n : J → ℕ} {q₁ q₂ : ℕ} (V : MTensor2 K n q₁ q₂) (hV : V ≠ 0) {N₀₀ N₀₁ N₁₀ N₁₁ : ℝ}
    (h00 : P.F (place (at2 V A') A) ≤ Real.exp N₀₀) (h01 : P.F (place (at2 V B') A) ≤ Real.exp N₀₁)
    (h10 : P.F (place (at2 V A') B) ≤ Real.exp N₁₀) (h11 : P.F (place (at2 V B') B) ≤ Real.exp N₁₁)
    (hd0 : |N₀₀ - N₁₀| ≤ P.d A B * Real.log q₁) (hd1 : |N₀₁ - N₁₁| ≤ P.d A B * Real.log q₁)
    {p b : ℕ} (hb1 : 1 ≤ b) (hb2 : b + 1 ≤ q₁ ^ p) :
    p * Real.log (P.F (place (at2 V C') C)) ≤ Real.log 2 + p * ((1 - u) * N₀₀ + u * N₁₁) +
      max (κ * (u * (1 - u)) * max (p * (N₁₀ - N₀₀) + P.d A B *
            (Real.log (((q₁ ^ p).choose (b + 1) : ℕ) : ℝ) -
              Real.log (((q₁ ^ p).choose b : ℕ) : ℝ))) 0)
        (κ * (u * (1 - u)) * max (p * (N₀₁ - N₁₁) + P.d A B *
            (Real.log (((q₁ ^ p).choose (b - 1) : ℕ) : ℝ) -
              Real.log (((q₁ ^ p).choose b : ℕ) : ℝ))) 0) := by
  have hbQ : b ≤ q₁ ^ p := by omega
  have hR : (0 : ℝ) < ((q₁ ^ p).choose b : ℕ) := by exact_mod_cast Nat.choose_pos hbQ
  have hRp : (0 : ℝ) < ((q₁ ^ p).choose (b + 1) : ℕ) := by exact_mod_cast Nat.choose_pos hb2
  have hRm : (0 : ℝ) < ((q₁ ^ p).choose (b - 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have ht : 0 ≤ P.d A B := Real.logb_nonneg one_lt_two (P.F_wire_ge_one A B one_le_two)
  have hlogQ : Real.log (((q₁ ^ p : ℕ) : ℝ)) = p * Real.log q₁ := by
    rw [Nat.cast_pow, Real.log_pow]
  have hFV : ∀ X Y : J, P.F (place (at2 (mpow2 V p) Y) X) = P.F (place (at2 V Y) X) ^ p :=
    fun X Y => P.F_place2_mpow V X Y p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hF := P.F_pos_place2 hV C C'
  have hsuc := abs_log_choose_succ hb2
  have hpre := abs_log_choose_pred hb1 hbQ
  rw [hlogQ] at hsuc hpre
  set t := P.d A B with ht_def
  set lR := Real.log (((q₁ ^ p).choose b : ℕ) : ℝ) with hlR
  set lRp := Real.log (((q₁ ^ p).choose (b + 1) : ℕ) : ℝ) with hlRp
  set lRm := Real.log (((q₁ ^ p).choose (b - 1) : ℕ) : ℝ) with hlRm
  have c1 := hκ _ (q₁ ^ p) (q₂ ^ p) (ins2 A B b (gOne (K := K) (q₁ ^ p)) (mpow2 V p))
    (p * N₀₀ + t * lR) (p * N₁₁ + t * lRp) (p * N₁₀ + t * lR) (p * N₁₁ + t * lR)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_A hAB hbQ _ _) h00)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hRp (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_alt_one hAB hb2 _) h11)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_B hAB hbQ _ _) h10)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_B hAB hbQ _ _) h11)
    (by
      rw [hlogQ, show p * N₀₀ + t * lR - (p * N₁₀ + t * lR) = p * (N₀₀ - N₁₀) by ring, abs_mul,
        abs_of_nonneg hp0]
      exact (mul_le_mul_of_nonneg_left hd0 hp0).trans_eq (by ring))
    (by
      rw [hlogQ, show p * N₁₁ + t * lRp - (p * N₁₁ + t * lR) = t * (lRp - lR) by ring, abs_mul,
        abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hsuc ht)
  have c2 := hκ _ (q₁ ^ p) (q₂ ^ p) (ins2 A B b (gTwo (K := K) (q₁ ^ p)) (mpow2 V p))
    (p * N₀₀ + t * lR) (p * N₀₁ + t * lR) (p * N₀₀ + t * lRm) (p * N₁₁ + t * lR)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_A hAB hbQ _ _) h00)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_A hAB hbQ _ _) h01)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hRm (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_alt_two hAB hbQ _) h00)
    (by rw [P.F_place_ins2]; exact le_exp_of_bound hR (P.nonneg _)
          (by rw [← hFV]; exact P.F_ins_std_B hAB hbQ _ _) h11)
    (by
      rw [hlogQ, show p * N₀₀ + t * lR - (p * N₀₀ + t * lRm) = t * (lR - lRm) by ring, abs_mul,
        abs_of_nonneg ht, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hpre ht)
    (by
      rw [hlogQ, show p * N₀₁ + t * lR - (p * N₁₁ + t * lR) = p * (N₀₁ - N₁₁) by ring, abs_mul,
        abs_of_nonneg hp0]
      exact (mul_le_mul_of_nonneg_left hd1 hp0).trans_eq (by ring))
  rw [show p * N₁₁ + t * lRp + (p * N₁₀ + t * lR) - (p * N₀₀ + t * lR) - (p * N₁₁ + t * lR) =
    p * (N₁₀ - N₀₀) + t * (lRp - lR) by ring] at c1
  rw [show p * N₀₁ + t * lR + (p * N₀₀ + t * lRm) - (p * N₀₀ + t * lR) - (p * N₁₁ + t * lR) =
    p * (N₀₁ - N₁₁) + t * (lRm - lR) by ring] at c2
  have hs := P.F_split_ins (A := A) (B := B) (C := C) hbQ (at2 (mpow2 V p) C')
  rw [← P.F_place_ins2, ← P.F_place_ins2, hFV] at hs
  set Y := (1 - u) * (p * N₀₀ + t * lR) + u * (p * N₁₁ + t * lR) with hY
  set M1 := κ * (u * (1 - u)) * max (p * (N₁₀ - N₀₀) + t * (lRp - lR)) 0
  set M2 := κ * (u * (1 - u)) * max (p * (N₀₁ - N₁₁) + t * (lRm - lR)) 0
  have key : P.F (place (at2 V C') C) ^ p * (((q₁ ^ p).choose b : ℕ) : ℝ) ^ t ≤
      2 * Real.exp (Y + max M1 M2) := by
    calc _ ≤ _ := hs
      _ ≤ Real.exp (Y + M1) + Real.exp (Y + M2) := add_le_add c1 c2
      _ ≤ Real.exp (Y + max M1 M2) + Real.exp (Y + max M1 M2) :=
          add_le_add (Real.exp_le_exp.mpr (by linarith [le_max_left M1 M2]))
            (Real.exp_le_exp.mpr (by linarith [le_max_right M1 M2]))
      _ = _ := by ring
  have hl := Real.log_le_log (mul_pos (pow_pos hF p) (Real.rpow_pos_of_pos hR t)) key
  rw [Real.log_mul (pow_pos hF p).ne' (Real.rpow_pos_of_pos hR t).ne', Real.log_pow,
    Real.log_rpow hR, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hl
  have eY : Y = p * ((1 - u) * N₀₀ + u * N₁₁) + t * lR := by rw [hY]; ring
  linarith

open Filter Topology in
/-- J3（半減の段）：`Claim(κ) ⇒ Claim(κ/2)`。`m ≤ 0` は積の評価、`m > 0` では
`s = (D₀ + D₁)/(2 t log q₁)` の次数の列（`exists_level`）で `jstep_level` を `p → ∞` に送る。 -/
theorem jclaim_half {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') {κ : ℝ}
    (hκ : JClaim K P A B C A' B' C' u κ) : JClaim K P A B C A' B' C' u (κ / 2) := by
  intro n q₁ q₂ V N₀₀ N₀₁ N₁₀ N₁₁ h00 h01 h10 h11 hd0 hd1
  have hw : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
  rcases le_or_gt (N₀₁ + N₁₀ - N₀₀ - N₁₁) 0 with hm | hm
  · refine (P.jprod_bound hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB' V
      h00 h01 h10 h11).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_right hm]
    have := mul_nonpos_of_nonneg_of_nonpos hw hm
    linarith
  by_cases hV : V = 0
  · subst hV; rw [P.F_place2_zero]; exact (Real.exp_pos _).le
  have hF := P.F_pos_place2 hV C C'
  have ht0 : 0 ≤ P.d A B := Real.logb_nonneg one_lt_two (P.F_wire_ge_one A B one_le_two)
  obtain ⟨hd0l, hd0r⟩ := abs_le.mp hd0
  obtain ⟨hd1l, hd1r⟩ := abs_le.mp hd1
  have htL : 0 < P.d A B * Real.log q₁ := by linarith
  have hL : 0 < Real.log q₁ := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (not_lt.mp h) ht0
    linarith
  have hq : 1 < q₁ := by
    by_contra h
    have h1 : (q₁ : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp h
    have := Real.log_nonpos (Nat.cast_nonneg _) h1
    linarith
  set s := ((N₀₀ - N₁₀) + (N₀₁ - N₁₁)) / 2 / (P.d A B * Real.log q₁) with hs_def
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · rw [hs_def, le_div_iff₀ htL]; linarith
    · rw [hs_def, div_le_iff₀ htL]; linarith
  have hts : P.d A B * (Real.log q₁ * s) = ((N₀₀ - N₁₀) + (N₀₁ - N₁₁)) / 2 := by
    have htne : P.d A B ≠ 0 := by intro h; rw [h, zero_mul] at htL; exact lt_irrefl _ htL
    rw [← mul_assoc, hs_def]; field_simp
  obtain ⟨bf, hbev, hlimp, hlimm⟩ := exists_level s hs
  have hφ : Tendsto (fun p : ℕ => q₁ ^ p) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hev := hφ.eventually hbev
  have hlog1 : Tendsto (fun p : ℕ => (Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) + 1) : ℕ) : ℝ) -
      Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p) atTop
      (𝓝 (Real.log q₁ * s)) := by
    refine ((hlimp.comp hφ).const_mul (Real.log q₁)).congr' ?_
    filter_upwards [hev] with p hp
    have hR : (0 : ℝ) < (((q₁ ^ p).choose (bf (q₁ ^ p))) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hRp : (0 : ℝ) < (((q₁ ^ p).choose (bf (q₁ ^ p) + 1)) : ℕ) := by
      exact_mod_cast Nat.choose_pos hp.2
    simp only [Function.comp_apply, Real.logb, Nat.cast_pow, Real.log_pow]
    rw [Real.log_div hRp.ne' hR.ne', mul_comm (p : ℝ), ← mul_div_assoc,
      mul_div_mul_left _ _ hL.ne']
  have hlog2 : Tendsto (fun p : ℕ => (Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) - 1) : ℕ) : ℝ) -
      Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p) atTop
      (𝓝 (Real.log q₁ * -s)) := by
    refine ((hlimm.comp hφ).const_mul (Real.log q₁)).congr' ?_
    filter_upwards [hev] with p hp
    have hR : (0 : ℝ) < (((q₁ ^ p).choose (bf (q₁ ^ p))) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hRm : (0 : ℝ) < (((q₁ ^ p).choose (bf (q₁ ^ p) - 1)) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    simp only [Function.comp_apply, Real.logb, Nat.cast_pow, Real.log_pow]
    rw [Real.log_div hRm.ne' hR.ne', mul_comm (p : ℝ), ← mul_div_assoc,
      mul_div_mul_left _ _ hL.ne']
  have ha : Tendsto (fun p : ℕ => (N₁₀ - N₀₀) + P.d A B *
      ((Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) + 1) : ℕ) : ℝ) -
        Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p)) atTop
      (𝓝 ((N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2)) := by
    have := (tendsto_const_nhds (x := N₁₀ - N₀₀)).add (hlog1.const_mul (P.d A B))
    rwa [hts, show N₁₀ - N₀₀ + (N₀₀ - N₁₀ + (N₀₁ - N₁₁)) / 2 = (N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2 by
      ring] at this
  have hc : Tendsto (fun p : ℕ => (N₀₁ - N₁₁) + P.d A B *
      ((Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) - 1) : ℕ) : ℝ) -
        Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p)) atTop
      (𝓝 ((N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2)) := by
    have := (tendsto_const_nhds (x := N₀₁ - N₁₁)).add (hlog2.const_mul (P.d A B))
    have e : N₀₁ - N₁₁ + P.d A B * (Real.log q₁ * -s) = (N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2 := by
      rw [mul_neg, mul_neg, hts]; ring
    rwa [e] at this
  set w := u * (1 - u) with hw_def
  have hg := ((tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (Real.log 2)).add
    (tendsto_const_nhds (x := (1 - u) * N₀₀ + u * N₁₁))).add
    (((ha.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul (κ * w)).max
      ((hc.max (tendsto_const_nhds (x := (0:ℝ)))).const_mul (κ * w)))
  have hbound : ∀ᶠ p : ℕ in atTop, Real.log (P.F (place (at2 V C') C)) ≤
      Real.log 2 / p + ((1 - u) * N₀₀ + u * N₁₁) +
        max (κ * w * max ((N₁₀ - N₀₀) + P.d A B *
            ((Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) + 1) : ℕ) : ℝ) -
              Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p)) 0)
          (κ * w * max ((N₀₁ - N₁₁) + P.d A B *
            ((Real.log (((q₁ ^ p).choose (bf (q₁ ^ p) - 1) : ℕ) : ℝ) -
              Real.log (((q₁ ^ p).choose (bf (q₁ ^ p)) : ℕ) : ℝ)) / p)) 0) := by
    filter_upwards [hev, eventually_ge_atTop 1] with p hp hp1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
    have h := P.jstep_level hAB hκ V hV h00 h01 h10 h11 hd0 hd1 (p := p) hp.1 hp.2
    have k : ∀ x y : ℝ, (p : ℝ) * x + P.d A B * y = p * (x + P.d A B * (y / p)) := by
      intro x y; field_simp
    have e1 : ∀ X : ℝ, κ * w * max (p * X) 0 = p * (κ * w * max X 0) := by
      intro X; rw [show (p : ℝ) * X = p * X + p * 0 - p * 0 by ring, mul_zero, sub_zero,
        add_zero]
      rw [show (0 : ℝ) = p * 0 by ring, ← mul_max_of_nonneg _ _ hp0.le]; ring
    rw [k, k, e1, e1, ← mul_max_of_nonneg _ _ hp0.le] at h
    refine le_of_mul_le_mul_left ?_ hp0
    have e2 : (p : ℝ) * (Real.log 2 / p) = Real.log 2 := by field_simp
    rw [mul_add, mul_add, e2]
    exact h
  have hlim := ge_of_tendsto hg hbound
  rw [max_self, max_eq_left (by linarith : (0 : ℝ) ≤ (N₀₁ + N₁₀ - N₀₀ - N₁₁) / 2),
    zero_add] at hlim
  rw [← Real.log_le_iff_le_exp hF, max_eq_left hm.le]
  exact hlim.trans_eq (by ring)

/-- J4（反復）：`Claim((1/2)^k)`。 -/
theorem jclaim_pow {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') (k : ℕ) :
    JClaim K P A B C A' B' C' u ((1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact P.jclaim_one hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB'
  | succ k ih =>
    rw [show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 by ring]
    exact P.jclaim_half hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB' ih

/-- 印の移動の対数形：`|log F(M[A]) − log F(M[B])| ≤ d(A,B) log Q`。 -/
theorem abs_log_place_le {A B : J} (hAB : A ≠ B) {n : J → ℕ} {Q : ℕ} (hQ : 1 ≤ Q)
    (M : MTensor K n Q) (hA : 0 < P.F (place M A)) (hB : 0 < P.F (place M B)) :
    |Real.log (P.F (place M A)) - Real.log (P.F (place M B))| ≤ P.d A B * Real.log Q := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 := P.F_place_move hAB hQ M
  have h2 := P.F_place_move hAB.symm hQ M
  rw [P.d_comm B A] at h2
  have l1 := Real.log_le_log hA h1
  have l2 := Real.log_le_log hB h2
  rw [Real.log_mul (Real.rpow_pos_of_pos hQ0 _).ne' hB.ne', Real.log_rpow hQ0] at l1
  rw [Real.log_mul (Real.rpow_pos_of_pos hQ0 _).ne' hA.ne', Real.log_rpow hQ0] at l2
  rw [abs_le]; constructor <;> linarith

/-- J4（2 印の同時凸性、同じ比 `u`）：
`F(V[C,C']) ≤ F(V[A,A'])^(1−u) · F(V[B,B'])^u`。 -/
theorem jointConvex_two {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B')
    {n : J → ℕ} {q₁ q₂ : ℕ} (V : MTensor2 K n q₁ q₂) (hV : V ≠ 0) :
    P.F (place (at2 V C') C) ≤
      P.F (place (at2 V A') A) ^ (1 - u) * P.F (place (at2 V B') B) ^ u := by
  have hq1 : 1 ≤ q₁ := by
    rcases Nat.eq_zero_or_pos q₁ with h | h
    · exfalso; apply hV; subst h; funext o k; exact k.elim0
    · exact h
  have p00 := P.F_pos_place2 hV A A'
  have p01 := P.F_pos_place2 hV A B'
  have p10 := P.F_pos_place2 hV B A'
  have p11 := P.F_pos_place2 hV B B'
  have pC := P.F_pos_place2 hV C C'
  obtain ⟨N₀₀, e00⟩ : ∃ N, N = Real.log (P.F (place (at2 V A') A)) := ⟨_, rfl⟩
  obtain ⟨N₀₁, e01⟩ : ∃ N, N = Real.log (P.F (place (at2 V B') A)) := ⟨_, rfl⟩
  obtain ⟨N₁₀, e10⟩ : ∃ N, N = Real.log (P.F (place (at2 V A') B)) := ⟨_, rfl⟩
  obtain ⟨N₁₁, e11⟩ : ∃ N, N = Real.log (P.F (place (at2 V B') B)) := ⟨_, rfl⟩
  obtain ⟨cc, ecc⟩ : ∃ c : ℝ, c = u * (1 - u) * max (N₀₁ + N₁₀ - N₀₀ - N₁₁) 0 := ⟨_, rfl⟩
  have hk : ∀ k : ℕ, Real.log (P.F (place (at2 V C') C)) ≤
      (1 - u) * N₀₀ + u * N₁₁ + (1 / 2 : ℝ) ^ k * cc := by
    intro k
    have h := P.jclaim_pow hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB' k
      n q₁ q₂ V N₀₀ N₀₁ N₁₀ N₁₁
      (by rw [e00, Real.exp_log p00]) (by rw [e01, Real.exp_log p01])
      (by rw [e10, Real.exp_log p10]) (by rw [e11, Real.exp_log p11])
      (by rw [e00, e10]; exact P.abs_log_place_le hAB hq1 _ p00 p10)
      (by rw [e01, e11]; exact P.abs_log_place_le hAB hq1 _ p01 p11)
    rw [← Real.log_le_iff_le_exp pC] at h
    rw [ecc]; exact h.trans_eq (by ring)
  have hlim : Filter.Tendsto (fun k : ℕ => (1 - u) * N₀₀ + u * N₁₁ + (1 / 2 : ℝ) ^ k * cc)
      Filter.atTop (nhds ((1 - u) * N₀₀ + u * N₁₁ + 0 * cc)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).mul_const _)
  have hle := ge_of_tendsto' hlim hk
  rw [zero_mul, add_zero] at hle
  rw [Real.rpow_def_of_pos p00, Real.rpow_def_of_pos p11, ← Real.exp_add, ← e00, ← e11]
  calc _ = Real.exp (Real.log (P.F (place (at2 V C') C))) := (Real.exp_log pC).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end SpectralPoint

namespace OneIndex

theorem fpe_symm_snd_val {m q : ℕ} (x : Fin (m * q)) :
    ((finProdFinEquiv.symm x).2 : ℕ) = x % q := rfl

theorem fpe_symm_fst_val {m q : ℕ} (x : Fin (m * q)) :
    ((finProdFinEquiv.symm x).1 : ℕ) = x / q := rfl

theorem place_at2_wireV_restricts (X Y : J) :
    Restricts (place (at2 (wireV (K := K) (J := J)) Y) X) (place (wireM (K := K) Y 2) X) := by
  refine place_reindex _ _ (fun j x => Fin.cast (one_mul _) x) (fun o k => ?_) X
  have hlt : ((o Y : ℕ)) < diagShape ({Y} : Finset J) 2 Y := by
    have := (o Y).2; simp only [one_mul] at this; exact this
  have hm : ((o Y : ℕ)) % diagShape ({Y} : Finset J) 2 Y = o Y := Nat.mod_eq_of_lt hlt
  simp only [at2, wireV, wireM, Fin.ext_iff, Fin.val_cast, fpe_symm_snd_val, hm]
  by_cases h : (k : ℕ) = o Y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem place_wireM_at2_restricts (X Y : J) :
    Restricts (place (wireM (K := K) Y 2) X) (place (at2 (wireV (K := K) (J := J)) Y) X) := by
  refine place_reindex _ _ (fun j x => Fin.cast (one_mul _).symm x) (fun o k => ?_) X
  have hlt : ((o Y : ℕ)) < diagShape ({Y} : Finset J) 2 Y := (o Y).2
  have hm : ((o Y : ℕ)) % diagShape ({Y} : Finset J) 2 Y = o Y := Nat.mod_eq_of_lt hlt
  simp only [at2, wireV, wireM, Fin.ext_iff, Fin.val_cast, fpe_symm_snd_val, hm]
  by_cases h : (k : ℕ) = o Y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

end OneIndex

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 1 つの当事者 `X` 以外の次元が 1 で、値 1 を取る添字があれば `F = 1`。 -/
theorem F_single {n : J → ℕ} (T : Tensor K n) (X : J) (hn : ∀ j, j ≠ X → n j = 1)
    (i₀ : ∀ j, Fin (n j)) (h1 : T i₀ = 1) : P.F T = 1 := by
  rw [← P.unit]
  apply le_antisymm
  · refine P.mono _ _ ⟨fun j x _ => if j = X then T (Function.update i₀ j x) else 1,
      fun i' => ?_⟩
    rw [Fintype.sum_unique, show unitT K default = (1 : K) from rfl, mul_one,
      Finset.prod_ite_eq' Finset.univ X, if_pos (Finset.mem_univ _)]
    · congr 1
      funext j
      by_cases hj : j = X
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        have := hn j hj
        exact Fin.ext (by have a := (i' j).2; have b := (i₀ j).2; omega)
  · exact P.mono _ _ (restricts_of_comp _ _ (fun j _ => i₀ j) (fun _ => h1.symm))

theorem d_self (X : J) : P.d X X = 0 := by
  have h : P.F (wire K X X 2) = 1 := by
    refine P.F_single _ X (fun j hj => by simp [diagShape, hj])
      (fun j => ⟨0, shape_pos one_le_two j⟩) ?_
    unfold wire diag; rw [if_pos]; intro _ _ _ _; rfl
  unfold d; rw [h, Real.logb_one]

theorem F_place_wireV_self (X : J) :
    P.F (place (at2 (wireV (K := K) (J := J)) X) X) = 1 := by
  refine P.F_single _ X (fun j hj => by simp [diagShape, hj])
    (fun j => ⟨0, Nat.mul_pos (Nat.mul_pos one_pos (shape_pos one_le_two j))
      (shape_pos one_le_two j)⟩) ?_
  simp [place, at2, wireV, Fin.ext_iff]

theorem F_place_wireV (X Y : J) :
    P.F (place (at2 (wireV (K := K) (J := J)) Y) X) = (2 : ℝ) ^ P.d X Y := by
  by_cases hXY : X = Y
  · subst hXY; rw [P.F_place_wireV_self, P.d_self, Real.rpow_zero]
  · have h := P.F_place_wireM (K := K) hXY (q := 2) one_le_two
    push_cast at h
    rw [← h]
    exact le_antisymm (P.mono _ _ (place_at2_wireV_restricts X Y))
      (P.mono _ _ (place_wireM_at2_restricts X Y))

/-- J5（Busemann 型の不等式、同じ比 `u`）：
`d(C,C') ≤ (1−u) d(A,A') + u d(B,B')`。 -/
theorem busemann_wire {A B C A' B' C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hA'B' : A' ≠ B') (hA'C' : A' ≠ C') (hC'B' : C' ≠ B') {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A' C' = u * P.d A' B') (hdCB' : P.d C' B' = (1 - u) * P.d A' B') :
    P.d C C' ≤ (1 - u) * P.d A A' + u * P.d B B' := by
  have h := P.jointConvex_two hAB hAC hCB hA'B' hA'C' hC'B' hu0 hu1 hdAC hdCB hdAC' hdCB'
    (wireV (K := K) (J := J)) wireV_ne_zero
  rw [P.F_place_wireV, P.F_place_wireV, P.F_place_wireV, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
    Real.rpow_le_rpow_left_iff one_lt_two] at h
  linarith

/-- J6（区間上の点の一意性）：`C, C'` がともに `A, B` を `u : 1−u` に分けるなら `d(C,C') = 0`。 -/
theorem interval_point_unique {A B C C' : J} (hAB : A ≠ B) (hAC : A ≠ C) (hCB : C ≠ B)
    (hAC' : A ≠ C') (hC'B : C' ≠ B) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hdAC : P.d A C = u * P.d A B) (hdCB : P.d C B = (1 - u) * P.d A B)
    (hdAC' : P.d A C' = u * P.d A B) (hdCB' : P.d C' B = (1 - u) * P.d A B) :
    P.d C C' = 0 := by
  have h := P.busemann_wire hAB hAC hCB hAB hAC' hC'B hu0 hu1 hdAC hdCB hdAC' hdCB'
  rw [P.d_self, P.d_self] at h
  have h0 : 0 ≤ P.d C C' := Real.logb_nonneg one_lt_two (P.F_wire_ge_one C C' one_le_two)
  linarith

end SpectralPoint

end JointMarks

end DIMENTION.SpectralCurvature

/-! # 第 2 部（元：TensorStrassen.lean）。乙の写し `Base` は捨て、上の甲の定義を使う。 -/

namespace DIMENTION.SpectralCurvature

/-! ## 写し（元：StrassenDuality.lean、25〜1057 行。定義・証明とも変更なし） -/

namespace Duality

open Finset

/-! ## 実数の補題 -/

/-- `0 ≤ u < s` なら `s^N ≤ C u^N` がすべての `N` で成り立つことはない。 -/
theorem not_pow_le_const_mul_pow {s u C : ℝ} (hu : 0 ≤ u) (hus : u < s)
    (h : ∀ N : ℕ, s ^ N ≤ C * u ^ N) : False := by
  rcases hu.lt_or_eq with hu0 | hu0
  · have h1 : 1 < s / u := (one_lt_div hu0).2 hus
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C h1
    rw [div_pow, lt_div_iff₀ (pow_pos hu0 N)] at hN
    linarith [h N]
  · subst hu0
    have := h 1
    simp at this
    linarith

/-- どの `ε > 0` にも `C` があって `s^N ≤ C (1+ε)^N t^N` なら `s ≤ t`。 -/
theorem le_of_pow_le_subexp {s t : ℝ} (ht : 0 ≤ t)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, s ^ N ≤ C * (1 + ε) ^ N * t ^ N) : s ≤ t := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc0, hc⟩ := exists_pos_mul_lt (sub_pos.2 hlt) t
  obtain ⟨C, hC⟩ := h c hc0
  refine not_pow_le_const_mul_pow (s := s) (u := (1 + c) * t) (C := C) (by positivity) (by nlinarith)
    (fun N => ?_)
  rw [mul_pow, ← mul_assoc]
  exact hC N

/-- `0 ≤ y, z` で、どの `δ > 0` でも `x ≤ (y+δ)(z+δ)` なら `x ≤ y z`。 -/
theorem le_mul_of_forall_add {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ (y + δ) * (z + δ)) : x ≤ y * z := by
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < x - y * z := by linarith
  have hpos : 0 < y + z + 2 := by linarith
  set δ := min 1 ((x - y * z) / (y + z + 2)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos he0 hpos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (y + z + 2) ≤ x - y * z := by
    calc δ * (y + z + 2) ≤ (x - y * z) / (y + z + 2) * (y + z + 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = x - y * z := div_mul_cancel₀ _ hpos.ne'
  have h1 := h δ hδ0
  have h2 : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0.le
  nlinarith

/-- `0 ≤ x, y, z` で、`0 ≤ t < y`, `0 ≤ t' < z` のどれでも `t t' ≤ x` なら `y z ≤ x`。 -/
theorem mul_le_of_forall_lt {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : ∀ t t' : ℝ, 0 ≤ t → t < y → 0 ≤ t' → t' < z → t * t' ≤ x) : y * z ≤ x := by
  by_contra hlt
  push_neg at hlt
  have hy0 : 0 < y := lt_of_le_of_ne hy (by rintro rfl; rw [zero_mul] at hlt; linarith)
  have hz0 : 0 < z := lt_of_le_of_ne hz (by rintro rfl; rw [mul_zero] at hlt; linarith)
  have h1 : x / z < y := by rw [div_lt_iff₀ hz0]; exact hlt
  obtain ⟨t, ht1, ht2⟩ := exists_between h1
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg hx hz) ht1
  have h2 : x / t < z := by
    rw [div_lt_iff₀ ht0]
    rw [div_lt_iff₀ hz0] at ht1
    linarith
  obtain ⟨t', ht3, ht4⟩ := exists_between h2
  have ht'0 : 0 ≤ t' := le_trans (div_nonneg hx ht0.le) ht3.le
  have h3 := h t t' ht0.le ht2 ht'0 ht4
  rw [div_lt_iff₀ ht0] at ht3
  linarith

/-- `0 ≤ x < y` なら、ある自然数 `r, s`（`0 < s`）で `x < r/s < y`。 -/
theorem exists_nat_div_btwn {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ r s : ℕ, 0 < s ∧ x < (r : ℝ) / s ∧ (r : ℝ) / s < y := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxy)
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hs] at hn
  refine ⟨⌊x * ((n : ℝ) + 1)⌋₊ + 1, n + 1, Nat.succ_pos n, ?_, ?_⟩
  · push_cast
    rw [lt_div_iff₀ hs]
    exact Nat.lt_floor_add_one _
  · push_cast
    rw [div_lt_iff₀ hs]
    have := Nat.floor_le (mul_nonneg hx hs.le)
    nlinarith

/-! ## 1. Strassen 前順序 -/

/-- Strassen 前順序：可換半環上の前順序で、
(i) `ℕ → R` が順序を保ち反映する、(ii) 和と積で単調、
(iii) `b ≠ 0` なら `a ≤ r·b` となる自然数 `r` がある。 -/
structure StrassenPreorder (R : Type*) [CommSemiring R] where
  /-- 順序関係 -/
  le : R → R → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  natCast_le_iff : ∀ m n : ℕ, le (m : R) (n : R) ↔ m ≤ n
  add_right : ∀ {a b : R} (c : R), le a b → le (a + c) (b + c)
  mul_right : ∀ {a b : R} (c : R), le a b → le (a * c) (b * c)
  archimedean : ∀ a b : R, b ≠ 0 → ∃ r : ℕ, le a ((r : R) * b)

namespace StrassenPreorder

variable {R : Type*} [CommSemiring R]

/-- 依頼の (iii) 型「`a ≠ 0` なら `1 ≤ a ≤ r`」から Strassen 前順序を作る。 -/
def ofUnitBounds (le : R → R → Prop) (le_refl : ∀ a, le a a)
    (le_trans : ∀ {a b c}, le a b → le b c → le a c)
    (natCast_le_iff : ∀ m n : ℕ, le (m : R) (n : R) ↔ m ≤ n)
    (add_right : ∀ {a b : R} (c : R), le a b → le (a + c) (b + c))
    (mul_right : ∀ {a b : R} (c : R), le a b → le (a * c) (b * c))
    (unit : ∀ a : R, a ≠ 0 → ∃ r : ℕ, le 1 a ∧ le a (r : R)) : StrassenPreorder R where
  le := le
  le_refl := le_refl
  le_trans := le_trans
  natCast_le_iff := natCast_le_iff
  add_right := add_right
  mul_right := mul_right
  archimedean := by
    intro a b hb
    by_cases ha : a = 0
    · exact ⟨0, by simpa [ha] using le_refl 0⟩
    · obtain ⟨r, -, hr⟩ := unit a ha
      obtain ⟨_, h1b, -⟩ := unit b hb
      refine ⟨r, le_trans hr ?_⟩
      have := mul_right (r : R) h1b
      simpa [mul_comm] using this

/-- 実体：`ℕ` の通常の順序（依頼の (iii) 型で作る）。 -/
def natPreorder : StrassenPreorder ℕ :=
  ofUnitBounds (· ≤ ·) _root_.le_refl (fun h1 h2 => _root_.le_trans h1 h2) (fun m n => by simp)
    (fun c h => Nat.add_le_add_right h c) (fun c h => Nat.mul_le_mul_right c h)
    (fun a ha => ⟨a, Nat.one_le_iff_ne_zero.2 ha, by simp⟩)

/-- 実体：`ℝ≥0` の通常の順序。 -/
def nnrealPreorder : StrassenPreorder NNReal where
  le := (· ≤ ·)
  le_refl := _root_.le_refl
  le_trans := fun h1 h2 => _root_.le_trans h1 h2
  natCast_le_iff := fun m n => Nat.cast_le
  add_right := fun c h => _root_.add_le_add h (_root_.le_refl c)
  mul_right := fun c h => mul_le_mul_of_nonneg_right h (by positivity)
  archimedean := by
    intro a b hb
    obtain ⟨r, hr⟩ := exists_nat_ge (a / b)
    refine ⟨r, ?_⟩
    calc a = a / b * b := (div_mul_cancel₀ a hb).symm
      _ ≤ r * b := mul_le_mul_of_nonneg_right hr (by positivity)

variable (P : StrassenPreorder R)

theorem add_left {a b : R} (c : R) (h : P.le a b) : P.le (c + a) (c + b) := by
  simpa [add_comm] using P.add_right c h

theorem mul_left {a b : R} (c : R) (h : P.le a b) : P.le (c * a) (c * b) := by
  simpa [mul_comm] using P.mul_right c h

theorem add_le_add {a b c d : R} (h1 : P.le a b) (h2 : P.le c d) : P.le (a + c) (b + d) :=
  P.le_trans (P.add_right c h1) (P.add_left b h2)

theorem mul_le_mul {a b c d : R} (h1 : P.le a b) (h2 : P.le c d) : P.le (a * c) (b * d) :=
  P.le_trans (P.mul_right c h1) (P.mul_left b h2)

theorem pow_le_pow {a b : R} (h : P.le a b) (n : ℕ) : P.le (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using P.le_refl 1
  | succ n ih => simpa [pow_succ] using P.mul_le_mul ih h

theorem natCast_mul_le {m n : ℕ} (h : m ≤ n) (c : R) : P.le ((m : R) * c) ((n : R) * c) :=
  P.mul_right c ((P.natCast_le_iff m n).2 h)

theorem le_of_eq {a b : R} (h : a = b) : P.le a b := h ▸ P.le_refl a

theorem sum_le_sum {ι : Type*} (s : Finset ι) {f g : ι → R}
    (h : ∀ i ∈ s, P.le (f i) (g i)) : P.le (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.le_refl 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact P.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem one_ne_zero' (P : StrassenPreorder R) : (1 : R) ≠ 0 := by
  intro h
  have h1 : P.le ((1 : ℕ) : R) ((0 : ℕ) : R) := by
    simp only [Nat.cast_one, Nat.cast_zero, h]
    exact P.le_refl 0
  have := (P.natCast_le_iff 1 0).1 h1
  omega

/-! ## 2. 漸近前順序 -/

/-- 準指数的な列：どの `ε > 0` にも `C` があって `x_N ≤ C (1+ε)^N`（`x_N = 2^{o(N)}` の言い換え）。 -/
def Subexp (x : ℕ → ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N, (x N : ℝ) ≤ C * (1 + ε) ^ N

theorem Subexp.const_nonneg {x : ℕ → ℕ} {ε C : ℝ} (h : ∀ N, (x N : ℝ) ≤ C * (1 + ε) ^ N) :
    0 ≤ C := by
  have := h 0
  simp only [pow_zero, mul_one] at this
  exact (Nat.cast_nonneg _).trans this

theorem subexp_one : Subexp (fun _ => 1) := fun ε hε =>
  ⟨1, fun N => by
    have : (1 : ℝ) ≤ (1 + ε) ^ N := one_le_pow₀ (by linarith)
    simpa using this⟩

theorem Subexp.mul {x y : ℕ → ℕ} (hx : Subexp x) (hy : Subexp y) :
    Subexp (fun N => x N * y N) := by
  intro ε hε
  have hη0 : 0 < min (ε / 3) 1 := lt_min (by linarith) one_pos
  have hη1 : min (ε / 3) 1 ≤ 1 := min_le_right _ _
  have hη3 : min (ε / 3) 1 ≤ ε / 3 := min_le_left _ _
  obtain ⟨C, hC⟩ := hx _ hη0
  obtain ⟨D, hD⟩ := hy _ hη0
  have hC0 := Subexp.const_nonneg hC
  have hD0 := Subexp.const_nonneg hD
  have hsq : (1 + min (ε / 3) 1) * (1 + min (ε / 3) 1) ≤ 1 + ε := by nlinarith
  refine ⟨C * D, fun N => ?_⟩
  push_cast
  calc (x N : ℝ) * y N ≤ (C * (1 + min (ε / 3) 1) ^ N) * (D * (1 + min (ε / 3) 1) ^ N) :=
        _root_.mul_le_mul (hC N) (hD N) (Nat.cast_nonneg _) (mul_nonneg hC0 (by positivity))
    _ = C * D * ((1 + min (ε / 3) 1) * (1 + min (ε / 3) 1)) ^ N := by rw [mul_pow]; ring
    _ ≤ C * D * (1 + ε) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq N) (mul_nonneg hC0 hD0)

/-- 畳み込み型の最大値 `max_{k ≤ N} x_k y_{N-k}` も準指数的。 -/
theorem Subexp.conv {x y : ℕ → ℕ} (hx : Subexp x) (hy : Subexp y) :
    Subexp (fun N => (Finset.range (N + 1)).sup (fun k => x k * y (N - k))) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hx ε hε
  obtain ⟨D, hD⟩ := hy ε hε
  have hC0 := Subexp.const_nonneg hC
  refine ⟨C * D, fun N => ?_⟩
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.range (N + 1)) ⟨0, by simp⟩
    (fun k => x k * y (N - k))
  have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  show (((Finset.range (N + 1)).sup (fun k => x k * y (N - k)) : ℕ) : ℝ) ≤ _
  rw [hkeq]
  push_cast
  calc (x k : ℝ) * y (N - k) ≤ (C * (1 + ε) ^ k) * (D * (1 + ε) ^ (N - k)) :=
        _root_.mul_le_mul (hC k) (hD (N - k)) (Nat.cast_nonneg _) (mul_nonneg hC0 (by positivity))
    _ = C * D * ((1 + ε) ^ k * (1 + ε) ^ (N - k)) := by ring
    _ = C * D * (1 + ε) ^ N := by rw [pow_mul_pow_sub _ hkN]

/-- 漸近前順序 `a ≲ b`：準指数的な `x` があって、すべての `N` で `a^N ≤ x_N · b^N`。 -/
def AsympLe (a b : R) : Prop := ∃ x : ℕ → ℕ, Subexp x ∧ ∀ N, P.le (a ^ N) ((x N : R) * b ^ N)

theorem asympLe_of_le {a b : R} (h : P.le a b) : P.AsympLe a b :=
  ⟨fun _ => 1, subexp_one, fun N => by simpa using P.pow_le_pow h N⟩

theorem asympLe_refl (a : R) : P.AsympLe a a := P.asympLe_of_le (P.le_refl a)

theorem asympLe_trans {a b c : R} (h1 : P.AsympLe a b) (h2 : P.AsympLe b c) :
    P.AsympLe a c := by
  obtain ⟨x, hx, h1⟩ := h1
  obtain ⟨y, hy, h2⟩ := h2
  refine ⟨fun N => x N * y N, hx.mul hy, fun N => ?_⟩
  refine P.le_trans (h1 N) (P.le_trans (P.mul_left (x N : R) (h2 N)) (P.le_of_eq ?_))
  push_cast
  ring

theorem asympLe_add {a b c d : R} (h1 : P.AsympLe a b) (h2 : P.AsympLe c d) :
    P.AsympLe (a + c) (b + d) := by
  obtain ⟨x, hx, hxa⟩ := h1
  obtain ⟨y, hy, hyc⟩ := h2
  refine ⟨fun N => (Finset.range (N + 1)).sup (fun k => x k * y (N - k)), hx.conv hy,
    fun N => ?_⟩
  show P.le _ (((Finset.range (N + 1)).sup (fun k => x k * y (N - k)) : ℕ) * _)
  rw [add_pow, add_pow, Finset.mul_sum]
  refine P.sum_le_sum _ (fun k hk => ?_)
  have hk' : x k * y (N - k) ≤ (Finset.range (N + 1)).sup (fun k => x k * y (N - k)) :=
    Finset.le_sup (f := fun k => x k * y (N - k)) hk
  have step1 : P.le (a ^ k * c ^ (N - k) * (N.choose k : R))
      (((x k * y (N - k) : ℕ) : R) * (b ^ k * d ^ (N - k) * (N.choose k : R))) := by
    refine P.le_trans (P.mul_right (N.choose k : R) (P.mul_le_mul (hxa k) (hyc (N - k))))
      (P.le_of_eq ?_)
    push_cast
    ring
  exact P.le_trans step1 (P.natCast_mul_le hk' _)

theorem asympLe_mul {a b c d : R} (h1 : P.AsympLe a b) (h2 : P.AsympLe c d) :
    P.AsympLe (a * c) (b * d) := by
  obtain ⟨x, hx, h1⟩ := h1
  obtain ⟨y, hy, h2⟩ := h2
  refine ⟨fun N => x N * y N, hx.mul hy, fun N => ?_⟩
  rw [mul_pow]
  refine P.le_trans (P.mul_le_mul (h1 N) (h2 N)) (P.le_of_eq ?_)
  push_cast
  ring

theorem asympLe_natCast {m n : ℕ} (h : P.AsympLe (m : R) (n : R)) : m ≤ n := by
  obtain ⟨x, hx, hle⟩ := h
  have key : ∀ N, (m : ℝ) ^ N ≤ x N * (n : ℝ) ^ N := by
    intro N
    have h1 := hle N
    have e1 : ((m : R)) ^ N = ((m ^ N : ℕ) : R) := (Nat.cast_pow m N).symm
    have e2 : ((x N : R)) * (n : R) ^ N = ((x N * n ^ N : ℕ) : R) := by push_cast; rfl
    rw [e1, e2, P.natCast_le_iff] at h1
    exact_mod_cast h1
  have : (m : ℝ) ≤ n := by
    refine le_of_pow_le_subexp (Nat.cast_nonneg _) (fun ε hε => ?_)
    obtain ⟨C, hC⟩ := hx ε hε
    exact ⟨C, fun N => (key N).trans (mul_le_mul_of_nonneg_right (hC N) (by positivity))⟩
  exact_mod_cast this

/-- 漸近前順序はそれ自身 Strassen 前順序である。 -/
def asymp : StrassenPreorder R where
  le := P.AsympLe
  le_refl := P.asympLe_refl
  le_trans := P.asympLe_trans
  natCast_le_iff := fun m n =>
    ⟨P.asympLe_natCast, fun h => P.asympLe_of_le ((P.natCast_le_iff m n).2 h)⟩
  add_right := fun c h => P.asympLe_add h (P.asympLe_refl c)
  mul_right := fun c h => P.asympLe_mul h (P.asympLe_refl c)
  archimedean := fun a b hb => by
    obtain ⟨r, hr⟩ := P.archimedean a b hb
    exact ⟨r, P.asympLe_of_le hr⟩

/-! ## 3. スペクトルと易しい向き -/

/-- 漸近スペクトル `X`：`P` に関して単調な半環準同型 `R →+* ℝ`。 -/
def spectralPoints : Set (R →+* ℝ) := {φ | ∀ a b, P.le a b → φ a ≤ φ b}

theorem spectralPoints_nonneg {φ : R →+* ℝ} (hφ : φ ∈ P.spectralPoints) (a : R) : 0 ≤ φ a := by
  by_cases ha : a = 0
  · simp [ha]
  · obtain ⟨r, hr⟩ := P.archimedean 1 a ha
    have h1 := hφ _ _ hr
    rw [map_one, map_mul, map_natCast] at h1
    by_contra hneg
    push_neg at hneg
    have : (r : ℝ) * φ a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hneg.le
    linarith

/-- 易しい向き：`a ≲ b` ならすべての `φ ∈ X` で `φ a ≤ φ b`。 -/
theorem le_of_asympLe {a b : R} (h : P.AsympLe a b) {φ : R →+* ℝ}
    (hφ : φ ∈ P.spectralPoints) : φ a ≤ φ b := by
  obtain ⟨x, hx, hle⟩ := h
  refine le_of_pow_le_subexp (P.spectralPoints_nonneg hφ b) (fun ε hε => ?_)
  obtain ⟨C, hC⟩ := hx ε hε
  refine ⟨C, fun N => ?_⟩
  have h1 := hφ _ _ (hle N)
  rw [map_pow, map_mul, map_pow, map_natCast] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (hC N)
    (pow_nonneg (P.spectralPoints_nonneg hφ b) N))

/-- 延長すると点の集合は小さくなる。 -/
theorem spectralPoints_anti {Q : StrassenPreorder R} (hQ : ∀ a b, P.le a b → Q.le a b) :
    Q.spectralPoints ⊆ P.spectralPoints :=
  fun _ hφ a b h => hφ a b (hQ a b h)

/-! ## 4(b)(c). 全順序の Strassen 前順序から準同型を作る -/

/-- 上からの近似 `{r/s : s·a ≤ r}`。 -/
def upper (a : R) : Set ℝ := {q | ∃ r s : ℕ, 0 < s ∧ P.le ((s : R) * a) (r : R) ∧ q = (r : ℝ) / s}

/-- 下からの近似 `{r/s : r ≤ s·a}`。 -/
def lower (a : R) : Set ℝ := {q | ∃ r s : ℕ, 0 < s ∧ P.le (r : R) ((s : R) * a) ∧ q = (r : ℝ) / s}

/-- `φ(a) = inf {r/s : s·a ≤ r}`。 -/
noncomputable def rate (a : R) : ℝ := sInf (P.upper a)

theorem upper_nonempty (a : R) : (P.upper a).Nonempty := by
  obtain ⟨r, hr⟩ := P.archimedean a 1 P.one_ne_zero'
  exact ⟨(r : ℝ) / ((1 : ℕ) : ℝ), r, 1, one_pos, by simpa using hr, rfl⟩

theorem upper_nonneg {a : R} {q : ℝ} (hq : q ∈ P.upper a) : 0 ≤ q := by
  obtain ⟨r, s, -, -, rfl⟩ := hq
  positivity

theorem bddBelow_upper (a : R) : BddBelow (P.upper a) := ⟨0, fun _ hq => P.upper_nonneg hq⟩

theorem rate_le {a : R} {q : ℝ} (hq : q ∈ P.upper a) : P.rate a ≤ q :=
  csInf_le (P.bddBelow_upper a) hq

theorem rate_nonneg (a : R) : 0 ≤ P.rate a :=
  le_csInf (P.upper_nonempty a) fun _ hq => P.upper_nonneg hq

theorem lower_le_upper {a : R} {l u : ℝ} (hl : l ∈ P.lower a) (hu : u ∈ P.upper a) : l ≤ u := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hl
  obtain ⟨r', s', hs', h2, rfl⟩ := hu
  have h3 : P.le ((s' * r : ℕ) : R) ((s * r' : ℕ) : R) := by
    have e : (s' : R) * ((s : R) * a) = (s : R) * ((s' : R) * a) := by ring
    have := P.le_trans (P.mul_left (s' : R) h1) (e ▸ P.mul_left (s : R) h2)
    push_cast
    exact this
  rw [P.natCast_le_iff] at h3
  have h4 : ((s' * r : ℕ) : ℝ) ≤ ((s * r' : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at h4
  rw [div_le_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast hs')]
  calc (r : ℝ) * s' = s' * r := by ring
    _ ≤ s * r' := h4
    _ = r' * s := by ring

theorem le_rate {a : R} {l : ℝ} (hl : l ∈ P.lower a) : l ≤ P.rate a :=
  le_csInf (P.upper_nonempty a) fun _ hu => P.lower_le_upper hl hu

theorem upper_add {a b : R} {u u' : ℝ} (hu : u ∈ P.upper a) (hu' : u' ∈ P.upper b) :
    u + u' ∈ P.upper (a + b) := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hu
  obtain ⟨r', s', hs', h2, rfl⟩ := hu'
  refine ⟨s' * r + s * r', s * s', Nat.mul_pos hs hs', ?_, ?_⟩
  · refine P.le_trans (P.le_of_eq ?_)
      (P.le_trans (P.add_le_add (P.mul_left (s' : R) h1) (P.mul_left (s : R) h2)) (P.le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  · have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < s' := by exact_mod_cast hs'
    push_cast
    field_simp

theorem lower_add {a b : R} {l l' : ℝ} (hl : l ∈ P.lower a) (hl' : l' ∈ P.lower b) :
    l + l' ∈ P.lower (a + b) := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hl
  obtain ⟨r', s', hs', h2, rfl⟩ := hl'
  refine ⟨s' * r + s * r', s * s', Nat.mul_pos hs hs', ?_, ?_⟩
  · refine P.le_trans (P.le_of_eq ?_)
      (P.le_trans (P.add_le_add (P.mul_left (s' : R) h1) (P.mul_left (s : R) h2)) (P.le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  · have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < s' := by exact_mod_cast hs'
    push_cast
    field_simp

theorem upper_mul {a b : R} {u u' : ℝ} (hu : u ∈ P.upper a) (hu' : u' ∈ P.upper b) :
    u * u' ∈ P.upper (a * b) := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hu
  obtain ⟨r', s', hs', h2, rfl⟩ := hu'
  refine ⟨r * r', s * s', Nat.mul_pos hs hs', ?_, ?_⟩
  · refine P.le_trans (P.le_of_eq ?_) (P.le_trans (P.mul_le_mul h1 h2) (P.le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  · push_cast
    rw [div_mul_div_comm]

theorem lower_mul {a b : R} {l l' : ℝ} (hl : l ∈ P.lower a) (hl' : l' ∈ P.lower b) :
    l * l' ∈ P.lower (a * b) := by
  obtain ⟨r, s, hs, h1, rfl⟩ := hl
  obtain ⟨r', s', hs', h2, rfl⟩ := hl'
  refine ⟨r * r', s * s', Nat.mul_pos hs hs', ?_, ?_⟩
  · refine P.le_trans (P.le_of_eq ?_) (P.le_trans (P.mul_le_mul h1 h2) (P.le_of_eq ?_))
    · push_cast; ring
    · push_cast; ring
  · push_cast
    rw [div_mul_div_comm]

theorem lower_nonneg {a : R} {q : ℝ} (hq : q ∈ P.lower a) : 0 ≤ q := by
  obtain ⟨r, s, -, -, rfl⟩ := hq
  positivity

theorem rate_zero : P.rate 0 = 0 := by
  refine le_antisymm (P.rate_le ⟨0, 1, one_pos, ?_, by simp⟩) (P.rate_nonneg 0)
  simpa using P.le_refl 0

theorem rate_one : P.rate 1 = 1 := by
  have hu : (1 : ℝ) ∈ P.upper 1 := ⟨1, 1, one_pos, by simpa using P.le_refl 1, by simp⟩
  have hl : (1 : ℝ) ∈ P.lower 1 := ⟨1, 1, one_pos, by simpa using P.le_refl 1, by simp⟩
  exact le_antisymm (P.rate_le hu) (P.le_rate hl)

theorem rate_mono {a b : R} (h : P.le a b) : P.rate a ≤ P.rate b := by
  refine csInf_le_csInf (P.bddBelow_upper a) (P.upper_nonempty b) ?_
  rintro q ⟨r, s, hs, h1, rfl⟩
  exact ⟨r, s, hs, P.le_trans (P.mul_left (s : R) h) h1, rfl⟩

theorem exists_upper_lt (a : R) {δ : ℝ} (hδ : 0 < δ) : ∃ u ∈ P.upper a, u < P.rate a + δ :=
  exists_lt_of_csInf_lt (P.upper_nonempty a) (lt_add_of_pos_right _ hδ)

theorem rate_add_le (a b : R) : P.rate (a + b) ≤ P.rate a + P.rate b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨u, hu, hu1⟩ := P.exists_upper_lt a (half_pos hε)
  obtain ⟨u', hu', hu'1⟩ := P.exists_upper_lt b (half_pos hε)
  have := P.rate_le (P.upper_add hu hu')
  linarith

theorem rate_mul_le (a b : R) : P.rate (a * b) ≤ P.rate a * P.rate b := by
  refine le_mul_of_forall_add (P.rate_nonneg a) (P.rate_nonneg b) fun δ hδ => ?_
  obtain ⟨u, hu, hu1⟩ := P.exists_upper_lt a hδ
  obtain ⟨u', hu', hu'1⟩ := P.exists_upper_lt b hδ
  calc P.rate (a * b) ≤ u * u' := P.rate_le (P.upper_mul hu hu')
    _ ≤ (P.rate a + δ) * (P.rate b + δ) :=
        _root_.mul_le_mul hu1.le hu'1.le (P.upper_nonneg hu') (by linarith [P.rate_nonneg a])

section Total

variable (htot : ∀ a b : R, P.le a b ∨ P.le b a)
include htot

theorem zero_le_of_total (a : R) : P.le 0 a := by
  by_cases ha : a = 0
  · rw [ha]; exact P.le_refl 0
  · rcases htot 0 a with h | h
    · exact h
    · exfalso
      obtain ⟨r, hr⟩ := P.archimedean 1 a ha
      have h1 : P.le ((1 : ℕ) : R) ((0 : ℕ) : R) := by
        have := P.le_trans hr (P.mul_left (r : R) h)
        simpa using this
      have := (P.natCast_le_iff 1 0).1 h1
      omega

theorem zero_mem_lower (a : R) : (0 : ℝ) ∈ P.lower a :=
  ⟨0, 1, one_pos, by simpa using P.zero_le_of_total htot a, by simp⟩

theorem mem_lower_of_lt {a : R} {r s : ℕ} (hs : 0 < s) (h : (r : ℝ) / s < P.rate a) :
    (r : ℝ) / s ∈ P.lower a := by
  rcases htot ((s : R) * a) (r : R) with h1 | h1
  · exact absurd (P.rate_le ⟨r, s, hs, h1, rfl⟩) (not_le.2 h)
  · exact ⟨r, s, hs, h1, rfl⟩

theorem exists_lower_gt (a : R) {t : ℝ} (ht : 0 ≤ t) (htr : t < P.rate a) :
    ∃ l ∈ P.lower a, t < l := by
  obtain ⟨r, s, hs, h1, h2⟩ := exists_nat_div_btwn ht htr
  exact ⟨_, P.mem_lower_of_lt htot hs h2, h1⟩

theorem exists_lower_gt_sub (a : R) {δ : ℝ} (hδ : 0 < δ) : ∃ l ∈ P.lower a, P.rate a - δ < l := by
  by_cases h : P.rate a - δ < 0
  · exact ⟨0, P.zero_mem_lower htot a, h⟩
  · exact P.exists_lower_gt htot a (not_lt.1 h) (by linarith)

theorem le_rate_add (a b : R) : P.rate a + P.rate b ≤ P.rate (a + b) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨l, hl, hl1⟩ := P.exists_lower_gt_sub htot a (half_pos hε)
  obtain ⟨l', hl', hl'1⟩ := P.exists_lower_gt_sub htot b (half_pos hε)
  have := P.le_rate (P.lower_add hl hl')
  linarith

theorem le_rate_mul (a b : R) : P.rate a * P.rate b ≤ P.rate (a * b) := by
  refine mul_le_of_forall_lt (P.rate_nonneg _) (P.rate_nonneg a) (P.rate_nonneg b)
    fun t t' ht htr ht' ht'r => ?_
  obtain ⟨l, hl, hl1⟩ := P.exists_lower_gt htot a ht htr
  obtain ⟨l', hl', hl'1⟩ := P.exists_lower_gt htot b ht' ht'r
  calc t * t' ≤ l * l' := _root_.mul_le_mul hl1.le hl'1.le ht' (P.lower_nonneg hl)
    _ ≤ P.rate (a * b) := P.le_rate (P.lower_mul hl hl')

/-- 全順序の Strassen 前順序 `P` から作る半環準同型 `φ(a) = inf {r/s : s·a ≤ r}`。 -/
noncomputable def rateHom : R →+* ℝ where
  toFun := P.rate
  map_one' := P.rate_one
  map_mul' a b := le_antisymm (P.rate_mul_le a b) (P.le_rate_mul htot a b)
  map_zero' := P.rate_zero
  map_add' a b := le_antisymm (P.rate_add_le a b) (P.le_rate_add htot a b)

theorem rateHom_apply (a : R) : P.rateHom htot a = P.rate a := rfl

/-- `rateHom` は `P` に関して単調、すなわちスペクトルの点。 -/
theorem rateHom_mem : P.rateHom htot ∈ P.spectralPoints :=
  fun _ _ h => P.rate_mono h

end Total

/-! ## 4(a). Zorn の補題：極大な延長の存在 -/

/-- `Q` は `P` の延長（`P` で成り立つ不等式は `Q` でも成り立つ）。 -/
def Extends (Q : StrassenPreorder R) : Prop := ∀ a b, P.le a b → Q.le a b

/-- 延長全体の関係の集合（Zorn の補題用）。 -/
def extSets : Set (Set (R × R)) :=
  {T | ∃ Q : StrassenPreorder R, P.Extends Q ∧ T = {p | Q.le p.1 p.2}}

theorem exists_maximal_extension :
    ∃ M : StrassenPreorder R, P.Extends M ∧
      ∀ Q : StrassenPreorder R, M.Extends Q → Q.Extends M := by
  classical
  have H : ∀ c ⊆ P.extSets, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P.extSets, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain hne
    obtain ⟨T0, hT0⟩ := hne
    obtain ⟨Q0, hQ0, rfl⟩ := hc hT0
    -- 和集合で関係を作る
    let U : StrassenPreorder R :=
      { le := fun a b => ∃ T ∈ c, (a, b) ∈ T
        le_refl := fun a => ⟨_, hT0, Q0.le_refl a⟩
        le_trans := by
          rintro a b d ⟨T1, hT1, h1⟩ ⟨T2, hT2, h2⟩
          rcases hchain.total hT1 hT2 with h12 | h21
          · obtain ⟨Q2, -, rfl⟩ := hc hT2
            exact ⟨_, hT2, show Q2.le a d from Q2.le_trans (show Q2.le a b from h12 h1) h2⟩
          · obtain ⟨Q1, -, rfl⟩ := hc hT1
            exact ⟨_, hT1, show Q1.le a d from Q1.le_trans h1 (show Q1.le b d from h21 h2)⟩
        natCast_le_iff := by
          intro m n
          constructor
          · rintro ⟨T, hT, h⟩
            obtain ⟨Q, -, rfl⟩ := hc hT
            exact (Q.natCast_le_iff m n).1 h
          · intro h
            exact ⟨_, hT0, (Q0.natCast_le_iff m n).2 h⟩
        add_right := by
          rintro a b d ⟨T, hT, h⟩
          obtain ⟨Q, -, rfl⟩ := hc hT
          exact ⟨_, hT, show Q.le (a + d) (b + d) from Q.add_right d h⟩
        mul_right := by
          rintro a b d ⟨T, hT, h⟩
          obtain ⟨Q, -, rfl⟩ := hc hT
          exact ⟨_, hT, show Q.le (a * d) (b * d) from Q.mul_right d h⟩
        archimedean := by
          intro a b hb
          obtain ⟨r, hr⟩ := Q0.archimedean a b hb
          exact ⟨r, _, hT0, hr⟩ }
    refine ⟨{p | U.le p.1 p.2}, ⟨U, fun a b h => ⟨_, hT0, hQ0 a b h⟩, rfl⟩, ?_⟩
    intro s hs p hp
    exact ⟨s, hs, hp⟩
  obtain ⟨m, hPm, hmax⟩ := zorn_subset_nonempty P.extSets H {p | P.le p.1 p.2}
    ⟨P, fun _ _ h => h, rfl⟩
  obtain ⟨M, hM, rfl⟩ := hmax.prop
  refine ⟨M, hM, fun Q hQ a b hab => ?_⟩
  have hQS : {p : R × R | Q.le p.1 p.2} ∈ P.extSets := ⟨Q, fun a b h => hQ a b (hM a b h), rfl⟩
  have := hmax.eq_of_subset hQS (fun p hp => hQ p.1 p.2 hp)
  have hmem : (a, b) ∈ {p : R × R | Q.le p.1 p.2} := hab
  rw [← this] at hmem
  exact hmem

/-! ## 5. コンパクト性 -/

/-- `X` を関数 `R → ℝ` の集合として見たもの。 -/
def specSet : Set (R → ℝ) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ a b, f (a + b) = f a + f b) ∧ (∀ a b, f (a * b) = f a * f b) ∧
    ∀ a b, P.le a b → f a ≤ f b}

theorem mem_specSet_iff (f : R → ℝ) : f ∈ P.specSet ↔ ∃ φ ∈ P.spectralPoints, ⇑φ = f := by
  constructor
  · rintro ⟨h0, h1, hadd, hmul, hmono⟩
    exact ⟨{ toFun := f, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd },
      hmono, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨map_zero φ, map_one φ, map_add φ, map_mul φ, hφ⟩

theorem isClosed_specSet : IsClosed P.specSet := by
  have e : P.specSet = {f : R → ℝ | f 0 = 0} ∩ {f | f 1 = 1} ∩
      (⋂ a, ⋂ b, {f | f (a + b) = f a + f b}) ∩ (⋂ a, ⋂ b, {f | f (a * b) = f a * f b}) ∩
      (⋂ a, ⋂ b, ⋂ (_ : P.le a b), {f | f a ≤ f b}) := by
    ext f
    simp only [specSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [e]
  refine ((((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).add (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) (continuous_apply b)

/-- `X` は各点収束の位相でコンパクト。 -/
theorem isCompact_specSet : IsCompact P.specSet := by
  classical
  let B : R → ℝ := fun a => ((Classical.choose (P.archimedean a 1 P.one_ne_zero') : ℕ) : ℝ)
  have hK : IsCompact (Set.pi Set.univ fun a => Set.Icc (0 : ℝ) (B a)) :=
    isCompact_univ_pi fun a => isCompact_Icc
  refine hK.of_isClosed_subset P.isClosed_specSet ?_
  intro f hf a _
  obtain ⟨φ, hφ, rfl⟩ := (P.mem_specSet_iff f).1 hf
  refine ⟨P.spectralPoints_nonneg hφ a, ?_⟩
  have h := hφ _ _ (Classical.choose_spec (P.archimedean a 1 P.one_ne_zero'))
  rw [map_mul, map_one, mul_one, map_natCast] at h
  exact h


/-! ## 6. 双対定理の難しい向き

組み立て（Strassen 1988、Zuiddam 第 2 章の再構成）：
* `cancelClosure`：正の Strassen 前順序の「`t x + c ≤ t y + c`（`t ≠ 0`）」による閉包。
  極大な前順序はこれで閉じているので、加法と（零でない元による）乗法で打ち消せる。
* `extBy`：打ち消しの条件のもとで `B ≤ A` を付け足した延長 `u ≤' v :⇔ ∃ t, u + tA ≤ v + tB`。
* `total_of_maximal`：正で極大な Strassen 前順序は全順序。
* 漸近前順序の側：`asympLe_zero_left`（正）、`asympLe_of_pow_asympLe`（`x^N ≲ K y^N` なら `x ≲ y`）、
  `asympLe_cancel_mul`（`t x ≲ t y`, `t ≠ 0` なら `x ≲ y`）、`asymp_slack`（`k + d + tA ≲ k + tB`,
  `d ≥ 1` なら `A ≲ B`）。
* `asympLe_of_forall_spectral`：`a ≲ b` でなければ、ある `N` で `a^N ≲ 2 b^N` でなく、
  `2 b^N ≤ a^N` を足した延長の極大全順序から `rateHom` で `φ a > φ b` の点を作る。
-/

/-- 定数列は準指数的。 -/
theorem subexp_const (c : ℕ) : Subexp (fun _ => c) := fun ε hε =>
  ⟨c, fun N => le_mul_of_one_le_right (Nat.cast_nonneg c) (one_le_pow₀ (by linarith))⟩

/-- 零因子はない。 -/
theorem mul_ne_zero_of (P : StrassenPreorder R) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hxy
  obtain ⟨r, hr⟩ := P.archimedean 1 x hx
  obtain ⟨s, hs⟩ := P.archimedean 1 y hy
  have h1 : P.le ((1 : ℕ) : R) ((0 : ℕ) : R) := by
    refine P.le_trans (P.le_of_eq (by simp)) (P.le_trans (P.mul_le_mul hr hs) (P.le_of_eq ?_))
    calc (r : R) * x * ((s : R) * y) = (r : R) * s * (x * y) := by ring
      _ = ((0 : ℕ) : R) := by rw [hxy]; simp
  exact absurd ((P.natCast_le_iff 1 0).1 h1) (by norm_num)

theorem natCast_ne_zero_of (P : StrassenPreorder R) {d : ℕ} (hd : 0 < d) : (d : R) ≠ 0 := by
  intro h
  have h1 : P.le ((d : ℕ) : R) ((0 : ℕ) : R) := by rw [h, Nat.cast_zero]; exact P.le_refl 0
  have := (P.natCast_le_iff d 0).1 h1
  omega

/-- 正の Strassen 前順序では `u ≠ 0` なら `u + c ≤ c` にならない。 -/
theorem no_slack (hpos : ∀ x, P.le 0 x) {u c : R} (hu : u ≠ 0) (h : P.le (u + c) c) : False := by
  have hj : ∀ j : ℕ, P.le ((j : R) * u + c) c := by
    intro j
    induction j with
    | zero => exact P.le_of_eq (by simp)
    | succ j ih =>
      exact P.le_trans (P.le_of_eq (by push_cast; ring)) (P.le_trans (P.add_left u ih) h)
  obtain ⟨R0, hR⟩ := P.archimedean c 1 P.one_ne_zero'
  obtain ⟨r, hr⟩ := P.archimedean 1 u hu
  have h1 : P.le ((r * R0 + 1 : ℕ) : R) ((r * R0 : ℕ) : R) := by
    refine P.le_trans (P.le_of_eq (mul_one _).symm) (P.le_trans (P.mul_left _ hr) ?_)
    refine P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.mul_left (r : R) (P.add_left (((r * R0 + 1 : ℕ) : R) * u) (hpos c))) ?_)
    refine P.le_trans (P.mul_left (r : R) (hj (r * R0 + 1))) ?_
    exact P.le_trans (P.mul_left (r : R) hR) (P.le_of_eq (by push_cast; ring))
  exact absurd ((P.natCast_le_iff _ _).1 h1) (Nat.not_succ_le_self _)

/-- 打ち消しの閉包 `x ≤' y :⇔ ∃ t ≠ 0, ∃ c, t x + c ≤ t y + c`（`P` が正のとき Strassen 前順序）。 -/
def cancelClosure (hpos : ∀ x, P.le 0 x) : StrassenPreorder R where
  le x y := ∃ t : R, t ≠ 0 ∧ ∃ c : R, P.le (t * x + c) (t * y + c)
  le_refl x := ⟨1, P.one_ne_zero', 0, P.le_refl _⟩
  le_trans := by
    rintro x y z ⟨s, hs, c, h1⟩ ⟨t, ht, d, h2⟩
    refine ⟨t * s, P.mul_ne_zero_of ht hs, c * t + d * s, ?_⟩
    have h1' := P.add_right (d * s) (P.mul_right t h1)
    have h2' := P.add_right (c * t) (P.mul_right s h2)
    refine P.le_trans (P.le_of_eq ?_) (P.le_trans h1' (P.le_trans (P.le_of_eq ?_)
      (P.le_trans h2' (P.le_of_eq ?_))))
    · ring
    · ring
    · ring
  natCast_le_iff m n := by
    constructor
    · rintro ⟨t, ht, c, h⟩
      by_contra hmn
      push_neg at hmn
      obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
      exact P.no_slack hpos (u := t * d) (c := t * n + c)
        (P.mul_ne_zero_of ht (P.natCast_ne_zero_of (by omega)))
        (P.le_trans (P.le_of_eq (by push_cast; ring)) h)
    · intro h
      exact ⟨1, P.one_ne_zero', 0, by simpa using (P.natCast_le_iff m n).2 h⟩
  add_right := by
    rintro x y e ⟨t, ht, c, h⟩
    exact ⟨t, ht, c, P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.add_right (t * e) h) (P.le_of_eq (by ring)))⟩
  mul_right := by
    rintro x y e ⟨t, ht, c, h⟩
    exact ⟨t, ht, c * e, P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.mul_right e h) (P.le_of_eq (by ring)))⟩
  archimedean x y hy := by
    obtain ⟨r, hr⟩ := P.archimedean x y hy
    exact ⟨r, 1, P.one_ne_zero', 0, by simpa using hr⟩

/-- 正で極大な Strassen 前順序は打ち消しで閉じている。 -/
theorem le_of_maximal (hpos : ∀ x, P.le 0 x)
    (hmax : ∀ Q : StrassenPreorder R, P.Extends Q → Q.Extends P) {x y t c : R} (ht : t ≠ 0)
    (h : P.le (t * x + c) (t * y + c)) : P.le x y :=
  hmax (P.cancelClosure hpos) (fun a b hab => ⟨1, P.one_ne_zero', 0, by simpa using hab⟩) x y
    ⟨t, ht, c, h⟩

/-- `B ≤ A` を付け足した延長 `u ≤' v :⇔ ∃ t, u + t A ≤ v + t B`。
条件 `hH` は自然数の順序を反映させるためのもの。 -/
def extBy (A B : R)
    (hH : ∀ (t : R) (k d : ℕ), 0 < d → P.le ((k : R) + d + t * A) ((k : R) + t * B) → False) :
    StrassenPreorder R where
  le u v := ∃ t : R, P.le (u + t * A) (v + t * B)
  le_refl u := ⟨0, P.le_of_eq (by ring)⟩
  le_trans := by
    rintro u v w ⟨s, h1⟩ ⟨t, h2⟩
    exact ⟨s + t, P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.add_right (t * A) h1)
      (P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.add_right (s * B) h2)
        (P.le_of_eq (by ring)))))⟩
  natCast_le_iff m n := by
    constructor
    · rintro ⟨t, h⟩
      by_contra hmn
      push_neg at hmn
      obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
      exact hH t n d (by omega) (P.le_trans (P.le_of_eq (by push_cast; ring)) h)
    · intro h
      exact ⟨0, by simpa using (P.natCast_le_iff m n).2 h⟩
  add_right := by
    rintro u v c ⟨t, h⟩
    exact ⟨t, P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.add_right c h) (P.le_of_eq (by ring)))⟩
  mul_right := by
    rintro u v c ⟨t, h⟩
    exact ⟨t * c, P.le_trans (P.le_of_eq (by ring))
      (P.le_trans (P.mul_right c h) (P.le_of_eq (by ring)))⟩
  archimedean u v hv := by
    obtain ⟨r, hr⟩ := P.archimedean u v hv
    exact ⟨r, 0, by simpa using hr⟩

theorem extends_extBy (A B : R)
    (hH : ∀ (t : R) (k d : ℕ), 0 < d → P.le ((k : R) + d + t * A) ((k : R) + t * B) → False) :
    P.Extends (P.extBy A B hH) := fun u v h => ⟨0, by simpa using h⟩

theorem extBy_le (A B : R)
    (hH : ∀ (t : R) (k d : ℕ), 0 < d → P.le ((k : R) + d + t * A) ((k : R) + t * B) → False) :
    (P.extBy A B hH).le B A := ⟨1, P.le_of_eq (by ring)⟩

/-- 正で極大な Strassen 前順序は全順序。 -/
theorem total_of_maximal (hpos : ∀ x, P.le 0 x)
    (hmax : ∀ Q : StrassenPreorder R, P.Extends Q → Q.Extends P) (a b : R) :
    P.le a b ∨ P.le b a := by
  by_cases hab : P.le a b
  · exact Or.inl hab
  · right
    have hH : ∀ (t : R) (k d : ℕ), 0 < d →
        P.le ((k : R) + d + t * a) ((k : R) + t * b) → False := by
      intro t k d hd h
      have h' : P.le ((d : R) + (t * a + k)) (t * b + k) :=
        P.le_trans (P.le_of_eq (by ring)) (P.le_trans h (P.le_of_eq (by ring)))
      have h'' : P.le (t * a + k) (t * b + k) :=
        P.le_trans (P.le_trans (P.le_of_eq (by ring)) (P.add_right (t * a + k) (hpos (d : R)))) h'
      by_cases ht : t = 0
      · subst ht
        exact P.no_slack hpos (u := (d : R)) (c := (k : R)) (P.natCast_ne_zero_of hd)
          (P.le_trans (P.le_of_eq (by ring)) (P.le_trans h' (P.le_of_eq (by ring))))
      · exact hab (P.le_of_maximal hpos hmax ht h'')
    exact hmax (P.extBy a b hH) (P.extends_extBy a b hH) b a (P.extBy_le a b hH)

/-- 漸近前順序は正：`0 ≲ x`。 -/
theorem asympLe_zero_left (x : R) : P.AsympLe 0 x := by
  by_cases hx : x = 0
  · rw [hx]; exact P.asympLe_refl 0
  obtain ⟨r, hr⟩ := P.archimedean 1 x hx
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      rw [h0] at hr
      have h1 : P.le ((1 : ℕ) : R) ((0 : ℕ) : R) := by simpa using hr
      exact absurd ((P.natCast_le_iff 1 0).1 h1) (by norm_num)
    · exact h0
  have h0 : P.le 0 ((r : R) * x) :=
    P.le_trans (by simpa using (P.natCast_le_iff 0 1).2 (by norm_num)) hr
  refine ⟨fun _ => r, subexp_const r, fun N => ?_⟩
  cases N with
  | zero => simpa using (P.natCast_le_iff 1 r).2 hr1
  | succ N =>
    exact P.le_trans (P.le_of_eq (by simp))
      (P.le_trans (P.mul_right (x ^ N) h0) (P.le_of_eq (by ring)))

/-- 漸近前順序の判定：どの `ε > 0` にも `C` があって、各 `M` で `x^M ≤ n y^M`, `n ≤ C(1+ε)^M`
となる `n` があれば `x ≲ y`（最小の `n` の列を取る）。 -/
theorem asympLe_of_bounds {x y : R}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ M : ℕ, ∃ n : ℕ,
      P.le (x ^ M) ((n : R) * y ^ M) ∧ (n : ℝ) ≤ C * (1 + ε) ^ M) : P.AsympLe x y := by
  classical
  have hne : ∀ M, ∃ n : ℕ, P.le (x ^ M) ((n : R) * y ^ M) := fun M => by
    obtain ⟨C, hC⟩ := h 1 one_pos
    obtain ⟨n, hn, -⟩ := hC M
    exact ⟨n, hn⟩
  refine ⟨fun M => Nat.find (hne M), fun ε hε => ?_, fun M => Nat.find_spec (hne M)⟩
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun M => ?_⟩
  obtain ⟨n, hn, hnC⟩ := hC M
  exact _root_.le_trans (by exact_mod_cast Nat.find_min' (hne M) hn) hnC

/-- 一般の Strassen 前順序で `t x ≤ t y`（`t ≠ 0`）なら、定数 `K` で `x^N ≤ K y^N`。 -/
theorem pow_le_of_mul_le {t x y : R} (ht : t ≠ 0) (h : P.le (t * x) (t * y)) :
    ∃ K : ℕ, ∀ N, P.le (x ^ N) ((K : R) * y ^ N) := by
  have hN : ∀ N : ℕ, P.le (t * x ^ N) (t * y ^ N) := by
    intro N
    induction N with
    | zero => exact P.le_of_eq (by simp)
    | succ N ih =>
      exact P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_right x ih)
        (P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_right (y ^ N) h)
          (P.le_of_eq (by ring)))))
  obtain ⟨r, hr⟩ := P.archimedean 1 t ht
  obtain ⟨q, hq⟩ := P.archimedean t 1 P.one_ne_zero'
  refine ⟨r * q, fun N => ?_⟩
  refine P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_right (x ^ N) hr) ?_)
  refine P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_left (r : R) (hN N)) ?_)
  refine P.le_trans (P.le_of_eq (by ring)) (P.le_trans (P.mul_right ((r : R) * y ^ N) hq) ?_)
  exact P.le_of_eq (by push_cast; ring)

/-- すべての `N` で `x^N ≲ K y^N` なら `x ≲ y`。 -/
theorem asympLe_of_pow_asympLe (K : ℕ) {x y : R}
    (h : ∀ N, P.AsympLe (x ^ N) ((K : R) * y ^ N)) : P.AsympLe x y := by
  by_cases hy : y = 0
  · subst hy
    simpa using h 1
  obtain ⟨r, hr⟩ := P.archimedean x y hy
  refine P.asympLe_of_bounds fun ε hε => ?_
  obtain ⟨η, hη0, hsq⟩ : ∃ η : ℝ, 0 < η ∧ (1 + η) * (1 + η) ≤ 1 + ε := by
    refine ⟨min (ε / 3) 1, lt_min (by linarith) one_pos, ?_⟩
    have h1 : min (ε / 3) 1 ≤ 1 := min_le_right _ _
    have h3 : min (ε / 3) 1 ≤ ε / 3 := min_le_left _ _
    have h0 : 0 < min (ε / 3) 1 := lt_min (by linarith) one_pos
    nlinarith
  obtain ⟨N0, hN0⟩ := pow_unbounded_of_one_lt (K : ℝ) (by linarith : (1 : ℝ) < 1 + η)
  obtain ⟨N, hN, hKN⟩ : ∃ N : ℕ, 0 < N ∧ (K : ℝ) ≤ (1 + η) ^ N :=
    ⟨N0 + 1, Nat.succ_pos _, hN0.le.trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ N0))⟩
  obtain ⟨s, hs, hle⟩ := h N
  obtain ⟨D, hD⟩ := hs η hη0
  have hD0 := Subexp.const_nonneg hD
  have key : ∀ L i : ℕ, P.le (x ^ (N * L + i)) (((s L * K ^ L * r ^ i : ℕ) : R) * y ^ (N * L + i)) :=
    fun L i => P.le_trans (P.le_of_eq (by rw [pow_add, pow_mul]))
      (P.le_trans (P.mul_le_mul (hle L) (P.pow_le_pow hr i))
        (P.le_of_eq (by push_cast; rw [pow_add, pow_mul, mul_pow, mul_pow]; ring)))
  refine ⟨D * ((r : ℝ) + 1) ^ N, fun M => ⟨s (M / N) * K ^ (M / N) * r ^ (M % N), ?_, ?_⟩⟩
  · have hM : N * (M / N) + M % N = M := Nat.div_add_mod M N
    have := key (M / N) (M % N)
    rwa [hM] at this
  · have hLM : M / N ≤ M := Nat.div_le_self M N
    have hNL : N * (M / N) ≤ M := Nat.mul_div_le M N
    have hi : M % N < N := Nat.mod_lt M hN
    have e1 : (s (M / N) : ℝ) ≤ D * (1 + η) ^ M :=
      (hD _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hLM) hD0)
    have e2 : (K : ℝ) ^ (M / N) ≤ (1 + η) ^ M :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hKN _).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hNL)
    have e3 : (r : ℝ) ^ (M % N) ≤ ((r : ℝ) + 1) ^ N :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) hi.le)
    push_cast
    calc (s (M / N) : ℝ) * (K : ℝ) ^ (M / N) * (r : ℝ) ^ (M % N)
        ≤ (D * (1 + η) ^ M) * (1 + η) ^ M * ((r : ℝ) + 1) ^ N :=
          _root_.mul_le_mul (_root_.mul_le_mul e1 e2 (by positivity) (mul_nonneg hD0 (by positivity))) e3
            (by positivity) (mul_nonneg (mul_nonneg hD0 (by positivity)) (by positivity))
      _ = D * ((r : ℝ) + 1) ^ N * ((1 + η) * (1 + η)) ^ M := by rw [mul_pow]; ring
      _ ≤ D * ((r : ℝ) + 1) ^ N * (1 + ε) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq M)
            (mul_nonneg hD0 (by positivity))

/-- 漸近前順序での乗法の打ち消し：`t ≠ 0` で `t x ≲ t y` なら `x ≲ y`。 -/
theorem asympLe_cancel_mul {t x y : R} (ht : t ≠ 0) (h : P.AsympLe (t * x) (t * y)) :
    P.AsympLe x y := by
  obtain ⟨K, hK⟩ := P.asymp.pow_le_of_mul_le ht h
  exact P.asympLe_of_pow_asympLe K hK

/-- 漸近前順序での「ゆとり」の打ち消し：`d ≥ 1` で `k + d + tA ≲ k + tB` なら `A ≲ B`。 -/
theorem asymp_slack {A B : R} (hAB : ¬ P.AsympLe A B) (t : R) (k d : ℕ) (hd : 0 < d)
    (h : P.AsympLe ((k : R) + d + t * A) ((k : R) + t * B)) : False := by
  have hpos : ∀ x, P.asymp.le 0 x := P.asympLe_zero_left
  have h1d : P.asymp.le (1 : R) (d : R) := by simpa using (P.asymp.natCast_le_iff 1 d).2 hd
  have h1 : P.asymp.le ((k : R) + 1 + t * A) ((k : R) + t * B) :=
    P.asymp.le_trans (P.asymp.add_right (t * A) (P.asymp.add_left (k : R) h1d)) h
  by_cases hv : t * B = 0
  · refine P.asymp.no_slack hpos (u := 1) (c := (k : R) + t * A) P.one_ne_zero' ?_
    refine P.asymp.le_trans (P.asymp.le_of_eq (by ring)) (P.asymp.le_trans h1 ?_)
    refine P.asymp.le_trans
      (P.asymp.le_of_eq (show (k : R) + t * B = (k : R) + 0 by rw [hv])) ?_
    exact P.asymp.add_left _ (hpos _)
  have ht : t ≠ 0 := by rintro rfl; exact hv (zero_mul B)
  have hj : ∀ j : ℕ, P.asymp.le ((k : R) + j + j * (t * A)) ((k : R) + j * (t * B)) := by
    intro j
    induction j with
    | zero => exact P.asymp.le_of_eq (by simp)
    | succ j ih =>
      refine P.asymp.le_trans (P.asymp.le_of_eq (by push_cast; ring))
        (P.asymp.le_trans (P.asymp.add_right (1 + t * A) ih) ?_)
      exact P.asymp.le_trans (P.asymp.le_of_eq (by ring))
        (P.asymp.le_trans (P.asymp.add_right ((j : R) * (t * B)) h1)
          (P.asymp.le_of_eq (by push_cast; ring)))
  obtain ⟨R0, hR0⟩ := P.asymp.archimedean (t * A) 1 P.one_ne_zero'
  obtain ⟨r, hr⟩ := P.asymp.archimedean 1 (t * B) hv
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = R0 * k * r + 1 := ⟨_, rfl⟩
  have hnat : R0 * k * r + R0 * j ≤ (R0 + 1) * j := by
    calc R0 * k * r + R0 * j ≤ j + R0 * j := by
          rw [hjdef]; exact Nat.add_le_add_right (Nat.le_succ _) _
      _ = (R0 + 1) * j := by ring
  have key : P.asymp.le ((((R0 + 1) * j : ℕ) : R) * (t * A)) ((((R0 + 1) * j : ℕ) : R) * (t * B)) := by
    refine P.asymp.le_trans (P.asymp.le_of_eq (by push_cast; ring))
      (P.asymp.le_trans (P.asymp.add_left ((R0 : R) * ((j : R) * (t * A)))
        (P.asymp.mul_left (j : R) hR0)) ?_)
    refine P.asymp.le_trans (P.asymp.le_of_eq (by ring))
      (P.asymp.le_trans (P.asymp.mul_left (R0 : R)
        (P.asymp.add_right ((j : R) + (j : R) * (t * A)) (hpos (k : R)))) ?_)
    refine P.asymp.le_trans (P.asymp.le_of_eq (by ring))
      (P.asymp.le_trans (P.asymp.mul_left (R0 : R) (hj j)) ?_)
    refine P.asymp.le_trans (P.asymp.le_of_eq (by ring))
      (P.asymp.le_trans (P.asymp.add_right ((R0 : R) * ((j : R) * (t * B)))
        (P.asymp.mul_left (R0 : R) (P.asymp.mul_left (k : R) hr))) ?_)
    exact P.asymp.le_trans (P.asymp.le_of_eq (by push_cast; ring)) (P.asymp.natCast_mul_le hnat _)
  apply hAB
  refine P.asympLe_cancel_mul (t := (((R0 + 1) * j : ℕ) : R) * t)
    (P.mul_ne_zero_of (P.natCast_ne_zero_of
      (Nat.mul_pos (Nat.succ_pos R0) (by rw [hjdef]; exact Nat.succ_pos _))) ht) ?_
  rw [mul_assoc, mul_assoc]
  exact key

/-- `P.asymp` を延長する Strassen 前順序 `Q` は、さらに全順序の Strassen 前順序に延長できる。 -/
theorem exists_total_extension (Q : StrassenPreorder R) (hQ : P.asymp.Extends Q) :
    ∃ M : StrassenPreorder R, Q.Extends M ∧ ∀ a b, M.le a b ∨ M.le b a := by
  obtain ⟨M, hQM, hmax⟩ := Q.exists_maximal_extension
  exact ⟨M, hQM, M.total_of_maximal (fun x => hQM _ _ (hQ _ _ (P.asympLe_zero_left x))) hmax⟩

theorem rateHom_pos (htot : ∀ a b : R, P.le a b ∨ P.le b a) {a : R} (ha : a ≠ 0) :
    0 < P.rateHom htot a := by
  obtain ⟨r, hr⟩ := P.archimedean 1 a ha
  have h1 := P.rateHom_mem htot _ _ hr
  rw [map_one, map_mul, map_natCast] at h1
  by_contra hneg
  push_neg at hneg
  have : (r : ℝ) * P.rateHom htot a ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hneg
  linarith

/-- 双対定理の難しい向き：すべての `φ ∈ X` で `φ a ≤ φ b` なら `a ≲ b`。 -/
theorem asympLe_of_forall_spectral {a b : R} (h : ∀ φ ∈ P.spectralPoints, φ a ≤ φ b) :
    P.AsympLe a b := by
  by_contra hab
  have hPA : P.Extends P.asymp := fun x y hxy => P.asympLe_of_le hxy
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      rintro rfl
      exact hab (hb ▸ P.asympLe_refl 0)
    obtain ⟨M, hM, htot⟩ := P.exists_total_extension P.asymp (fun _ _ h => h)
    have hφ : M.rateHom htot ∈ P.spectralPoints :=
      fun x y hxy => M.rateHom_mem htot x y (hM x y (hPA x y hxy))
    have h1 := h _ hφ
    rw [hb, map_zero] at h1
    exact absurd h1 (not_le.2 (M.rateHom_pos htot ha))
  · obtain ⟨N, hN⟩ : ∃ N, ¬ P.AsympLe (a ^ N) (((2 : ℕ) : R) * b ^ N) := by
      by_contra hall
      push_neg at hall
      exact hab (P.asympLe_of_pow_asympLe 2 hall)
    have hH := P.asymp_slack hN
    obtain ⟨M, hM, htot⟩ :=
      P.exists_total_extension (P.asymp.extBy _ _ hH) (P.asymp.extends_extBy _ _ hH)
    have hφ : M.rateHom htot ∈ P.spectralPoints := fun x y hxy =>
      M.rateHom_mem htot x y (hM x y (P.asymp.extends_extBy _ _ hH x y (hPA x y hxy)))
    have h2 := M.rateHom_mem htot _ _ (hM _ _ (P.asymp.extBy_le _ _ hH))
    rw [map_mul, map_natCast, map_pow, map_pow] at h2
    have h1 := h _ hφ
    have ha0 : 0 ≤ M.rateHom htot a := by
      rw [rateHom_apply]; exact M.rate_nonneg a
    have hb0 := M.rateHom_pos htot hb
    have h3 : M.rateHom htot a ^ N ≤ M.rateHom htot b ^ N := pow_le_pow_left₀ ha0 h1 N
    have h4 : 0 < M.rateHom htot b ^ N := pow_pos hb0 N
    push_cast at h2
    linarith

/-- Strassen の双対定理：`a ≲ b` ⇔ すべての `φ ∈ X` で `φ a ≤ φ b`。 -/
theorem asympLe_iff {a b : R} : P.AsympLe a b ↔ ∀ φ ∈ P.spectralPoints, φ a ≤ φ b :=
  ⟨fun h _ hφ => P.le_of_asympLe h hφ, P.asympLe_of_forall_spectral⟩

end StrassenPreorder

end Duality

/-! ## 乙の `Base` にあって甲に無い補題（元：TensorStrassen.lean 1608〜1777 行。`F_add_le`・`F_sum_le`・
`delta_nonneg` は甲の同じ主張を使うので除いた） -/

section BaseExtra

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

section Bound

/-- 階数 1 のテンソル `c · ⊗ⱼ v j` は単位テンソルの制限（係数は当事者 `j₀` に載せる）。 -/
theorem rankOne_restricts_unit (j₀ : J) {n : J → ℕ} (c : K) (v : ∀ j, Fin (n j) → K) :
    Restricts (fun i : ∀ j, Fin (n j) => c * ∏ j, v j (i j)) (unitT K) := by
  refine ⟨fun j a _ => (if j = j₀ then c else 1) * v j a, fun i' => ?_⟩
  rw [Fintype.sum_unique]
  simp only [unitT, mul_one, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, if_true]

/-- 成分 `i₀` が 1 のテンソルからは単位テンソルが制限で得られる（`J` が空でもよい）。 -/
theorem unit_restricts_of_entry {n : J → ℕ} (T : Tensor K n) (i₀ : ∀ j, Fin (n j))
    (h : T i₀ = 1) : Restricts (unitT K) T := by
  refine ⟨fun j _ k => if k = i₀ j then 1 else 0, fun i' => ?_⟩
  rw [Fintype.sum_eq_single i₀]
  · simp [unitT, h]
  · intro i hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]

/-- 同じ形の二つのテンソルの和は、その直和の制限（`J` が空でないとき）。 -/
def foldMat (n : J → ℕ) (j : J) : Matrix (Fin (n j)) (Fin (n j + n j)) K :=
  fun x k => (if (k : ℕ) = x then 1 else 0) + (if (k : ℕ) = n j + x then 1 else 0)

theorem restricts_add_dsum [Nonempty J] {n : J → ℕ} (T S : Tensor K n) :
    Restricts (T + S) (dsum T S) := by
  refine ⟨foldMat n, fun i' => ?_⟩
  rw [dsum_eq_pad]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_eq_single (fun j => Fin.castAdd (n j) (i' j))]
    · have hlt : ∀ j, ((Fin.castAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) < n j :=
        fun j => by simp
      rw [Finset.prod_eq_one (fun j _ => by
        have := (i' j).2
        have h0 : n j ≠ 0 := by omega
        simp [foldMat, h0])]
      simp only [padL, one_mul]
      rw [dif_pos hlt]
      rfl
    · intro i hi
      by_cases h : ∀ j, (i j : ℕ) < n j
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have h1 : (i j : ℕ) ≠ i' j := fun e => hj (Fin.ext (by simpa using e))
        have h2 : (i j : ℕ) ≠ n j + i' j := by have := h j; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [foldMat, h1, h2]), zero_mul]
      · simp only [padL]; rw [dif_neg h, mul_zero]
  · rw [Fintype.sum_eq_single (fun j => Fin.natAdd (n j) (i' j))]
    · have hle : ∀ j, n j ≤ ((Fin.natAdd (n j) (i' j) : Fin (n j + n j)) : ℕ) :=
        fun j => by simp
      rw [Finset.prod_eq_one (fun j _ => by
        have := (i' j).2
        have h0 : n j ≠ 0 := by omega
        simp [foldMat, h0, add_comm])]
      simp only [padR, one_mul]
      rw [dif_pos hle]
      congr 1; funext j; apply Fin.ext; simp
    · intro i hi
      by_cases h : ∀ j, n j ≤ (i j : ℕ)
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
        have h1 : (i j : ℕ) ≠ n j + i' j := fun e => hj (Fin.ext (by simp; omega))
        have h2 : (i j : ℕ) ≠ i' j := by have := h j; have := (i' j).2; omega
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [foldMat, h1, h2]), zero_mul]
      · simp only [padR]; rw [dif_neg h, mul_zero]

/-- 成分 `x` だけを取り出したテンソル（`T x` 倍の基底テンソル）。 -/
def pointT {n : J → ℕ} (T : Tensor K n) (x : ∀ j, Fin (n j)) : Tensor K n :=
  fun i => T x * ∏ j, (if i j = x j then (1 : K) else 0)

theorem sum_pointT {n : J → ℕ} (T : Tensor K n) : ∑ x, pointT T x = T := by
  funext i
  rw [Finset.sum_apply, Fintype.sum_eq_single i]
  · simp [pointT]
  · intro x hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    simp only [pointT]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj]), mul_zero]

end Bound

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- スペクトル点があれば当事者の集合は空でない。 -/
theorem nonempty_J (P : SpectralPoint K J) : Nonempty J := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : Restricts (dsum (unitT K) (unitT K)) (unitT K (J := J)) := by
    refine ⟨fun j => isEmptyElim j, fun i' => ?_⟩
    rw [Fintype.sum_unique]
    simp [dsum, unitT]
  have := P.mono _ _ h1
  rw [P.add, P.unit] at this
  linarith


theorem F_rankOne_le {n : J → ℕ} (c : K) (v : ∀ j, Fin (n j) → K) :
    P.F (fun i : ∀ j, Fin (n j) => c * ∏ j, v j (i j)) ≤ 1 := by
  obtain ⟨j₀⟩ := P.nonempty_J
  have := P.mono _ _ (rankOne_restricts_unit j₀ c v)
  rwa [P.unit] at this

/-- 上界: `P.F T` は成分の個数 `∏ j, n j` 以下。 -/
theorem F_le_card {n : J → ℕ} (T : Tensor K n) : P.F T ≤ ∏ j, (n j : ℝ) := by
  calc P.F T = P.F (∑ x, pointT T x) := by rw [sum_pointT]
    _ ≤ ∑ x, P.F (pointT T x) := P.F_sum_le _ _
    _ ≤ ∑ _x : (∀ j, Fin (n j)), (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => P.F_rankOne_le (T x) (fun j a => if a = x j then 1 else 0)
    _ = ∏ j, (n j : ℝ) := by simp [Fintype.card_pi]

/-- GHZ テンソルの値は階数以下。 -/
theorem F_diag_le (S : Finset J) {q : ℕ} (hq : 1 ≤ q) : P.F (diag K S q) ≤ q := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h : diag K (∅ : Finset J) q =
        fun i => (1 : K) * ∏ j, (fun j (_ : Fin (diagShape (∅ : Finset J) q j)) => (1 : K)) j (i j) := by
      funext i; simp [diag]
    rw [h]
    exact (P.F_rankOne_le 1 (fun j (_ : Fin (diagShape (∅ : Finset J) q j)) => (1 : K))).trans
      (Nat.one_le_cast.mpr hq)
  · have h : diag K S q = ∑ s ∈ range q,
        (fun i => (1 : K) * ∏ j, (fun j (a : Fin (diagShape S q j)) => dker (K := K) S s j a) j (i j)) := by
      funext i; rw [diag_eq_sum hS le_rfl i, Finset.sum_apply]; simp
    rw [h]
    refine (P.F_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => P.F_rankOne_le 1
      (fun j (a : Fin (diagShape S q j)) => dker (K := K) S s j a)).trans ?_
    simp

/-- GHZ テンソルの値は 1 以上（`S` が空でもよい）。 -/
theorem F_diag_ge_one' (S : Finset J) {q : ℕ} (hq : 1 ≤ q) : 1 ≤ P.F (diag K S q) := by
  have hpos : ∀ j, 0 < diagShape S q j := fun j => by unfold diagShape; split_ifs <;> omega
  have := P.mono _ _ (unit_restricts_of_entry (diag K S q) (fun j => ⟨0, hpos j⟩)
    (by simp [diag]))
  rwa [P.unit] at this

theorem d_nonneg (a b : J) : 0 ≤ P.d a b :=
  Real.logb_nonneg one_lt_two (P.F_diag_ge_one' _ one_le_two)

theorem d_le_one (a b : J) : P.d a b ≤ 1 := by
  unfold d wire
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one' _ one_le_two))
    (by exact_mod_cast P.F_diag_le _ one_le_two)

theorem delta_le_one (S : Finset J) : P.δ S ≤ 1 := by
  unfold δ
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le one_pos (P.F_diag_ge_one' _ one_le_two))
    (by exact_mod_cast P.F_diag_le _ one_le_two)

end SpectralPoint

end BaseExtra


/-! ## 新規：テンソルの半環・Strassen 前順序・スペクトルの同一視・テンソルの双対定理 -/

section TensorSemiring

open Duality Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-! ### 制限についての補題（新規） -/

/-- 値がすべて 0 のテンソルは何の制限にもなる（零行列、`J` が空でないとき）。 -/
theorem restricts_of_zero [Nonempty J] {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (h : ∀ i, T' i = 0) : Restricts T' T := by
  refine ⟨fun _ => 0, fun i' => ?_⟩
  rw [h]; symm
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨j⟩ := ‹Nonempty J›
  rw [Finset.prod_eq_zero (Finset.mem_univ j) rfl, zero_mul]

theorem dsum_left {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) (i : ∀ j, Fin (n j + m j))
    (h : ∀ j, (i j : ℕ) < n j) : dsum T S i = T (fun j => ⟨i j, h j⟩) := by
  simp only [dsum]; rw [dif_pos h]

theorem dsum_right [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (i : ∀ j, Fin (n j + m j)) (h : ∀ j, n j ≤ (i j : ℕ)) :
    dsum T S i = S (fun j => ⟨(i j : ℕ) - n j, by have := (i j).2; have := h j; omega⟩) := by
  have h' : ¬ ∀ j, (i j : ℕ) < n j := by
    intro h'; obtain ⟨j⟩ := ‹Nonempty J›; have := h j; have := h' j; omega
  simp only [dsum]; rw [dif_neg h', dif_pos h]

theorem dsum_mixed {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) (i : ∀ j, Fin (n j + m j))
    (h1 : ¬ ∀ j, (i j : ℕ) < n j) (h2 : ¬ ∀ j, n j ≤ (i j : ℕ)) : dsum T S i = 0 := by
  simp only [dsum]; rw [dif_neg h1, dif_neg h2]

theorem dsum_castAdd {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) (a : ∀ j, Fin (n j)) :
    dsum T S (fun j => Fin.castAdd (m j) (a j)) = T a := by
  rw [dsum_left T S _ (fun j => by simp)]
  rfl

theorem dsum_natAdd [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (b : ∀ j, Fin (m j)) : dsum T S (fun j => Fin.natAdd (n j) (b j)) = S b := by
  rw [dsum_right T S _ (fun j => by simp)]
  congr 1; funext j; apply Fin.ext; simp

theorem sum_padL {n m : J → ℕ} (T : Tensor K n) (g : (∀ j, Fin (n j + m j)) → K) :
    ∑ i, g i * padL T m i = ∑ k, g (fun j => Fin.castAdd (m j) (k j)) * T k := by
  symm
  refine Fintype.sum_of_injective (fun k j => Fin.castAdd (m j) (k j)) ?_ _ _ ?_ ?_
  · intro a b hab; funext j; exact Fin.castAdd_injective _ _ (congrFun hab j)
  · intro i hi
    have : ¬ ∀ j, (i j : ℕ) < n j := by
      intro h; exact hi ⟨fun j => ⟨i j, h j⟩, funext fun j => Fin.ext rfl⟩
    simp only [padL]; rw [dif_neg this, mul_zero]
  · intro k
    simp only [padL]
    rw [dif_pos (fun j => by simp)]
    rfl

theorem sum_padR {n m : J → ℕ} (S : Tensor K m) (g : (∀ j, Fin (n j + m j)) → K) :
    ∑ i, g i * padR n S i = ∑ k, g (fun j => Fin.natAdd (n j) (k j)) * S k := by
  symm
  refine Fintype.sum_of_injective (fun k j => Fin.natAdd (n j) (k j)) ?_ _ _ ?_ ?_
  · intro a b hab; funext j; exact Fin.natAdd_injective _ _ (congrFun hab j)
  · intro i hi
    have : ¬ ∀ j, n j ≤ (i j : ℕ) := by
      intro h
      exact hi ⟨fun j => ⟨(i j : ℕ) - n j, by have := (i j).2; have := h j; omega⟩,
        funext fun j => Fin.ext (by simp; have := h j; omega)⟩
    simp only [padR]; rw [dif_neg this, mul_zero]
  · intro k
    simp only [padR]
    rw [dif_pos (fun j => by simp)]
    congr 2; funext j; apply Fin.ext; simp

/-- 直和の局所行列（ブロック対角）。 -/
def blockMat {n' n m' m : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K)
    (B : ∀ j, Matrix (Fin (m' j)) (Fin (m j)) K) (j : J) :
    Matrix (Fin (n' j + m' j)) (Fin (n j + m j)) K := fun x k =>
  if hx : (x : ℕ) < n' j then (if hk : (k : ℕ) < n j then A j ⟨x, hx⟩ ⟨k, hk⟩ else 0)
  else (if hk : n j ≤ (k : ℕ) then B j ⟨(x : ℕ) - n' j, by have := x.2; omega⟩
    ⟨(k : ℕ) - n j, by have := k.2; omega⟩ else 0)

theorem blockMat_castAdd {n' n m' m : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K)
    (B : ∀ j, Matrix (Fin (m' j)) (Fin (m j)) K) (j : J) (x : Fin (n' j + m' j)) (k : Fin (n j)) :
    blockMat A B j x (Fin.castAdd (m j) k) = if hx : (x : ℕ) < n' j then A j ⟨x, hx⟩ k else 0 := by
  unfold blockMat
  by_cases hx : (x : ℕ) < n' j
  · simp only [dif_pos hx]; rw [dif_pos (by simp)]; rfl
  · simp only [dif_neg hx]; rw [dif_neg (by have := k.2; simp only [Fin.val_castAdd]; omega)]

theorem blockMat_natAdd {n' n m' m : J → ℕ} (A : ∀ j, Matrix (Fin (n' j)) (Fin (n j)) K)
    (B : ∀ j, Matrix (Fin (m' j)) (Fin (m j)) K) (j : J) (x : Fin (n' j + m' j)) (k : Fin (m j)) :
    blockMat A B j x (Fin.natAdd (n j) k) =
      if hx : (x : ℕ) < n' j then 0 else B j ⟨(x : ℕ) - n' j, by have := x.2; omega⟩ k := by
  unfold blockMat
  by_cases hx : (x : ℕ) < n' j
  · simp only [dif_pos hx]; rw [dif_neg (by simp only [Fin.val_natAdd]; omega)]
  · simp only [dif_neg hx]; rw [dif_pos (by simp only [Fin.val_natAdd]; omega)]
    congr 1; apply Fin.ext; simp

/-- 制限は直和で単調（局所行列のブロック対角、`J` が空でないとき）。 -/
theorem restricts_dsum [Nonempty J] {n' n m' m : J → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    {S' : Tensor K m'} {S : Tensor K m} (hT : Restricts T' T) (hS : Restricts S' S) :
    Restricts (dsum T' S') (dsum T S) := by
  obtain ⟨A, hA⟩ := hT
  obtain ⟨B, hB⟩ := hS
  refine ⟨blockMat A B, fun i' => ?_⟩
  rw [dsum_eq_pad T S]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [sum_padL, sum_padR]
  beta_reduce
  by_cases hL : ∀ j, (i' j : ℕ) < n' j
  · have e1 : ∀ k : ∀ j, Fin (n j), ∏ j, blockMat A B j (i' j) (Fin.castAdd (m j) (k j)) =
        ∏ j, A j ⟨i' j, hL j⟩ (k j) := fun k =>
      Finset.prod_congr rfl fun j _ => by rw [blockMat_castAdd, dif_pos (hL j)]
    have e2 : ∀ k : ∀ j, Fin (m j), ∏ j, blockMat A B j (i' j) (Fin.natAdd (n j) (k j)) = 0 :=
      fun k => by
        obtain ⟨j₀⟩ := ‹Nonempty J›
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [blockMat_natAdd, dif_pos (hL j₀)])
    simp only [e1, e2, zero_mul, Finset.sum_const_zero, add_zero]
    rw [dsum_left _ _ _ hL, hA]
  · by_cases hR : ∀ j, n' j ≤ (i' j : ℕ)
    · have e1 : ∀ k : ∀ j, Fin (n j), ∏ j, blockMat A B j (i' j) (Fin.castAdd (m j) (k j)) = 0 :=
        fun k => by
          obtain ⟨j₀⟩ := ‹Nonempty J›
          exact Finset.prod_eq_zero (Finset.mem_univ j₀)
            (by rw [blockMat_castAdd, dif_neg (by have := hR j₀; omega)])
      have e2 : ∀ k : ∀ j, Fin (m j), ∏ j, blockMat A B j (i' j) (Fin.natAdd (n j) (k j)) =
          ∏ j, B j ⟨(i' j : ℕ) - n' j, by
            have : (i' j : ℕ) < n' j + m' j := (i' j).2; have := hR j; omega⟩ (k j) := fun k =>
        Finset.prod_congr rfl fun j _ => by
          rw [blockMat_natAdd, dif_neg (by have := hR j; omega)]
      simp only [e1, e2, zero_mul, Finset.sum_const_zero, zero_add]
      rw [dsum_right _ _ _ hR, hB]
    · have hL' := hL; have hR' := hR
      push Not at hL' hR'
      obtain ⟨j₁, hj₁⟩ := hL'
      obtain ⟨j₂, hj₂⟩ := hR'
      have e1 : ∀ k : ∀ j, Fin (n j), ∏ j, blockMat A B j (i' j) (Fin.castAdd (m j) (k j)) = 0 :=
        fun k => Finset.prod_eq_zero (Finset.mem_univ j₁)
          (by rw [blockMat_castAdd, dif_neg (by omega)])
      have e2 : ∀ k : ∀ j, Fin (m j), ∏ j, blockMat A B j (i' j) (Fin.natAdd (n j) (k j)) = 0 :=
        fun k => Finset.prod_eq_zero (Finset.mem_univ j₂)
          (by rw [blockMat_natAdd, dif_pos hj₂])
      simp only [e1, e2, zero_mul, Finset.sum_const_zero, add_zero]
      rw [dsum_mixed _ _ _ hL hR]

/-! ### 積の恒等式（添字の付け替え） -/

theorem tprod_comm_restricts {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (tprod T S) (tprod S T) :=
  restricts_of_comp _ _
    (fun j x => finProdFinEquiv ((finProdFinEquiv.symm x).2, (finProdFinEquiv.symm x).1))
    (fun i' => by simp only [tprod, Equiv.symm_apply_apply]; rw [mul_comm])

theorem tprod_assoc_restricts {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (tprod (tprod T S) U) (tprod T (tprod S U)) :=
  restricts_of_comp _ _
    (fun j x => finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1,
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2,
        (finProdFinEquiv.symm x).2)))
    (fun i' => by simp only [tprod, Equiv.symm_apply_apply]; rw [mul_assoc])

theorem tprod_assoc_restricts' {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (tprod T (tprod S U)) (tprod (tprod T S) U) :=
  restricts_of_comp _ _
    (fun j x => finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm x).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).1),
        (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2))
    (fun i' => by simp only [tprod, Equiv.symm_apply_apply]; rw [mul_assoc])

theorem unit_tprod_restricts {n : J → ℕ} (T : Tensor K n) : Restricts (tprod (unitT K) T) T :=
  restricts_of_comp _ _ (fun j x => (finProdFinEquiv.symm x).2)
    (fun i' => by simp only [tprod, unitT, one_mul])

theorem restricts_unit_tprod {n : J → ℕ} (T : Tensor K n) : Restricts T (tprod (unitT K) T) :=
  restricts_of_comp _ _ (fun j x => finProdFinEquiv ((0 : Fin 1), x))
    (fun i' => by simp only [tprod, unitT, one_mul, Equiv.symm_apply_apply])

/-! ### 直和の恒等式 -/

/-- 直和の可換性（片方向。両方向はこれを 2 回使う）。 -/
theorem dsum_comm_restricts [Nonempty J] {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (dsum T S) (dsum S T) := by
  refine restricts_of_comp _ _ (fun j x => ⟨if (x : ℕ) < n j then (x : ℕ) + m j else (x : ℕ) - n j,
    by have := x.2; split_ifs <;> omega⟩) (fun i' => ?_)
  by_cases hL : ∀ j, (i' j : ℕ) < n j
  · rw [dsum_left _ _ _ hL, dsum_right S T]
    · congr 1; funext j; apply Fin.ext; simp [hL j]
    · intro j; simp [hL j]
  · by_cases hR : ∀ j, n j ≤ (i' j : ℕ)
    · rw [dsum_right _ _ _ hR, dsum_left S T]
      · congr 1; funext j; apply Fin.ext; simp [not_lt.mpr (hR j)]
      · intro j; have := (i' j).2; have := hR j; simp [not_lt.mpr (hR j)]; omega
    · rw [dsum_mixed _ _ _ hL hR, dsum_mixed S T]
      · intro h
        have hR' := hR; push Not at hR'
        obtain ⟨j, hj⟩ := hR'
        have := h j; simp [hj] at this
      · intro h
        have hL' := hL; push Not at hL'
        obtain ⟨j, hj⟩ := hL'
        have h1 := h j; have h2 : (i' j : ℕ) < n j + m j := (i' j).2
        simp [not_lt.mpr hj] at h1; omega

/-- 直和の結合性（値の等式）。 -/
theorem dsum_assoc_apply [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) (i : ∀ j, Fin (n j + m j + p j)) :
    dsum (dsum T S) U i =
      dsum T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) := by
  by_cases a1 : ∀ j, (i j : ℕ) < n j
  · have a2 : ∀ j, (i j : ℕ) < n j + m j := fun j => by have := a1 j; omega
    rw [dsum_left _ _ _ a2, dsum_left T S (fun j => ⟨i j, a2 j⟩) (fun j => a1 j),
      dsum_left T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) (fun j => a1 j)]
    all_goals try rfl
  · by_cases a3 : ∀ j, n j ≤ (i j : ℕ)
    · by_cases a2 : ∀ j, (i j : ℕ) < n j + m j
      · rw [dsum_left _ _ _ a2, dsum_right T S (fun j => ⟨i j, a2 j⟩) (fun j => a3 j),
          dsum_right T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) (fun j => a3 j),
          dsum_left S U]
        all_goals first
          | rfl
          | exact fun j => Nat.sub_lt_left_of_lt_add (a3 j) (a2 j)
      · by_cases a4 : ∀ j, n j + m j ≤ (i j : ℕ)
        · rw [dsum_right _ _ _ a4,
            dsum_right T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) (fun j => a3 j),
            dsum_right S U]
          all_goals first
            | exact fun j => by have := a4 j; show m j ≤ (i j : ℕ) - n j; omega
            | (congr 1; funext j; apply Fin.ext; simp only [Fin.val_mk, Fin.val_cast]; omega)
        · have h1 : ¬ ∀ j, (i j : ℕ) - n j < m j := fun h => a2 fun j => by
            have := h j; have := a3 j; omega
          have h2 : ¬ ∀ j, m j ≤ (i j : ℕ) - n j := fun h => a4 fun j => by
            have := h j; have := a3 j; omega
          rw [dsum_mixed _ _ _ a2 a4,
            dsum_right T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) (fun j => a3 j),
            dsum_mixed S U]
          all_goals first
            | exact h1
            | exact h2
    · rw [dsum_mixed T (dsum S U) (fun j => Fin.cast (Nat.add_assoc _ _ _) (i j)) a1 a3]
      by_cases a2 : ∀ j, (i j : ℕ) < n j + m j
      · rw [dsum_left _ _ _ a2, dsum_mixed T S (fun j => ⟨i j, a2 j⟩) a1 a3]
      · have a4 : ¬ ∀ j, n j + m j ≤ (i j : ℕ) := fun h => a3 fun j => by have := h j; omega
        rw [dsum_mixed _ _ _ a2 a4]

theorem dsum_assoc_restricts [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (dsum (dsum T S) U) (dsum T (dsum S U)) :=
  restricts_of_cast _ _ (fun j => Nat.add_assoc _ _ _) (fun i' => dsum_assoc_apply T S U i')

theorem dsum_assoc_restricts' [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (dsum T (dsum S U)) (dsum (dsum T S) U) :=
  restricts_of_cast _ _ (fun j => (Nat.add_assoc _ _ _).symm) (fun i' => by
    rw [dsum_assoc_apply T S U]; rfl)

variable (K J) in
/-- 零テンソル（全当事者の次元 0）。 -/
def zeroT : Tensor K (fun _ : J => 0) := 0

theorem zero_dsum_apply [Nonempty J] {n : J → ℕ} (T : Tensor K n) (i : ∀ j, Fin (0 + n j)) :
    dsum (zeroT K J) T i = T (fun j => Fin.cast (Nat.zero_add _) (i j)) := by
  rw [dsum_right _ _ _ (fun j => Nat.zero_le _)]
  congr 1

theorem zero_dsum_restricts [Nonempty J] {n : J → ℕ} (T : Tensor K n) :
    Restricts (dsum (zeroT K J) T) T :=
  restricts_of_cast _ _ (fun j => Nat.zero_add _) (fun i' => zero_dsum_apply T i')

theorem restricts_zero_dsum [Nonempty J] {n : J → ℕ} (T : Tensor K n) :
    Restricts T (dsum (zeroT K J) T) :=
  restricts_of_cast _ _ (fun j => (Nat.zero_add _).symm) (fun i' => by
    rw [zero_dsum_apply]; rfl)

/-! ### 分配則 -/

/-- 分配則の添字の付け替え（右辺 `n*m + n*p` から左辺 `n*(m+p)` へ）。 -/
def distL (a b c : ℕ) (z : Fin (a * b + a * c)) : Fin (a * (b + c)) :=
  if hz : (z : ℕ) < a * b then
    finProdFinEquiv ((finProdFinEquiv.symm (⟨z, hz⟩ : Fin (a * b))).1,
      Fin.castAdd c (finProdFinEquiv.symm (⟨z, hz⟩ : Fin (a * b))).2)
  else
    finProdFinEquiv ((finProdFinEquiv.symm (⟨(z : ℕ) - a * b,
        Nat.sub_lt_left_of_lt_add (not_lt.mp hz) z.2⟩ : Fin (a * c))).1,
      Fin.natAdd b (finProdFinEquiv.symm (⟨(z : ℕ) - a * b,
        Nat.sub_lt_left_of_lt_add (not_lt.mp hz) z.2⟩ : Fin (a * c))).2)

theorem distL_symm_left {a b c : ℕ} (z : Fin (a * b + a * c)) (hz : (z : ℕ) < a * b) :
    finProdFinEquiv.symm (distL a b c z) =
      ((finProdFinEquiv.symm (⟨z, hz⟩ : Fin (a * b))).1,
        Fin.castAdd c (finProdFinEquiv.symm (⟨z, hz⟩ : Fin (a * b))).2) := by
  rw [distL, dif_pos hz, Equiv.symm_apply_apply]

theorem distL_symm_right {a b c : ℕ} (z : Fin (a * b + a * c)) (hz : ¬ (z : ℕ) < a * b) :
    finProdFinEquiv.symm (distL a b c z) =
      ((finProdFinEquiv.symm (⟨(z : ℕ) - a * b,
        Nat.sub_lt_left_of_lt_add (not_lt.mp hz) z.2⟩ : Fin (a * c))).1,
      Fin.natAdd b (finProdFinEquiv.symm (⟨(z : ℕ) - a * b,
        Nat.sub_lt_left_of_lt_add (not_lt.mp hz) z.2⟩ : Fin (a * c))).2) := by
  rw [distL, dif_neg hz, Equiv.symm_apply_apply]

/-- 分配則の添字の付け替え（左辺 `n*(m+p)` から右辺 `n*m + n*p` へ）。 -/
def distR (a b c : ℕ) (x : Fin (a * (b + c))) : Fin (a * b + a * c) :=
  if h : ((finProdFinEquiv.symm x).2 : ℕ) < b then
    Fin.castAdd (a * c) (finProdFinEquiv ((finProdFinEquiv.symm x).1, ⟨_, h⟩))
  else
    Fin.natAdd (a * b) (finProdFinEquiv ((finProdFinEquiv.symm x).1,
      ⟨((finProdFinEquiv.symm x).2 : ℕ) - b, by have := ((finProdFinEquiv.symm x).2).2; omega⟩))

theorem distR_left {a b c : ℕ} (x : Fin (a * (b + c))) (h : ((finProdFinEquiv.symm x).2 : ℕ) < b) :
    distR a b c x = Fin.castAdd (a * c) (finProdFinEquiv ((finProdFinEquiv.symm x).1, ⟨_, h⟩)) := by
  rw [distR, dif_pos h]

theorem distR_right {a b c : ℕ} (x : Fin (a * (b + c))) (h : ¬ ((finProdFinEquiv.symm x).2 : ℕ) < b) :
    distR a b c x = Fin.natAdd (a * b) (finProdFinEquiv ((finProdFinEquiv.symm x).1,
      ⟨((finProdFinEquiv.symm x).2 : ℕ) - b, by have := ((finProdFinEquiv.symm x).2).2; omega⟩)) := by
  rw [distR, dif_neg h]

theorem distrib_restricts [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (dsum (tprod T S) (tprod T U)) (tprod T (dsum S U)) := by
  refine restricts_of_comp _ _ (fun j z => distL (n j) (m j) (p j) z) (fun i' => ?_)
  by_cases hL : ∀ j, (i' j : ℕ) < n j * m j
  · rw [dsum_left _ _ _ hL]
    have e : (fun j => finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))) = fun j =>
        ((finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).1,
          Fin.castAdd (p j) (finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).2) :=
      funext fun j => distL_symm_left _ (hL j)
    simp only [tprod]
    rw [show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).2) =
      fun j => Fin.castAdd (p j) (finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).2 from
        funext fun j => by rw [distL_symm_left _ (hL j)],
      show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).1) =
      fun j => (finProdFinEquiv.symm (⟨i' j, hL j⟩ : Fin (n j * m j))).1 from
        funext fun j => by rw [distL_symm_left _ (hL j)], dsum_castAdd]
  · by_cases hR : ∀ j, n j * m j ≤ (i' j : ℕ)
    · rw [dsum_right _ _ _ hR]
      have hR' : ∀ j, ¬ (i' j : ℕ) < n j * m j := fun j => not_lt.mpr (hR j)
      simp only [tprod]
      rw [show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).2) =
        fun j => Fin.natAdd (m j) (finProdFinEquiv.symm (⟨(i' j : ℕ) - n j * m j,
          Nat.sub_lt_left_of_lt_add (hR j) (i' j).2⟩ : Fin (n j * p j))).2 from
          funext fun j => by rw [distL_symm_right _ (hR' j)],
        show (fun j => (finProdFinEquiv.symm (distL (n j) (m j) (p j) (i' j))).1) =
        fun j => (finProdFinEquiv.symm (⟨(i' j : ℕ) - n j * m j,
          Nat.sub_lt_left_of_lt_add (hR j) (i' j).2⟩ : Fin (n j * p j))).1 from
          funext fun j => by rw [distL_symm_right _ (hR' j)], dsum_natAdd]
    · rw [dsum_mixed _ _ _ hL hR]
      simp only [tprod]
      rw [dsum_mixed S U, mul_zero]
      · intro h
        have hL' := hL; push Not at hL'
        obtain ⟨j, hj⟩ := hL'
        have := h j
        rw [distL_symm_right _ (not_lt.mpr hj)] at this
        simp at this
      · intro h
        have hR' := hR; push Not at hR'
        obtain ⟨j, hj⟩ := hR'
        have := h j
        rw [distL_symm_left _ hj] at this
        have := ((finProdFinEquiv.symm (⟨i' j, hj⟩ : Fin (n j * m j))).2).2
        simp at *; omega

theorem distrib_restricts' [Nonempty J] {n m p : J → ℕ} (T : Tensor K n) (S : Tensor K m)
    (U : Tensor K p) : Restricts (tprod T (dsum S U)) (dsum (tprod T S) (tprod T U)) := by
  refine restricts_of_comp _ _ (fun j x => distR (n j) (m j) (p j) x) (fun i' => ?_)
  simp only [tprod]
  by_cases hL : ∀ j, ((finProdFinEquiv.symm (i' j)).2 : ℕ) < m j
  · rw [dsum_left _ _ _ hL]
    rw [show (fun j => distR (n j) (m j) (p j) (i' j)) = fun j => Fin.castAdd (n j * p j)
      (finProdFinEquiv ((finProdFinEquiv.symm (i' j)).1, ⟨_, hL j⟩)) from
        funext fun j => distR_left _ (hL j), dsum_castAdd]
    simp only [tprod, Equiv.symm_apply_apply]
  · by_cases hR : ∀ j, m j ≤ ((finProdFinEquiv.symm (i' j)).2 : ℕ)
    · rw [dsum_right _ _ _ hR]
      rw [show (fun j => distR (n j) (m j) (p j) (i' j)) = fun j => Fin.natAdd (n j * m j)
        (finProdFinEquiv ((finProdFinEquiv.symm (i' j)).1,
          ⟨((finProdFinEquiv.symm (i' j)).2 : ℕ) - m j,
            by have := ((finProdFinEquiv.symm (i' j)).2).2; have := hR j; omega⟩)) from
          funext fun j => distR_right _ (not_lt.mpr (hR j)), dsum_natAdd]
      simp only [tprod, Equiv.symm_apply_apply]
    · rw [dsum_mixed _ _ _ hL hR, mul_zero, dsum_mixed]
      · intro h
        have hL' := hL; push Not at hL'
        obtain ⟨j, hj⟩ := hL'
        have := h j
        rw [distR_right _ (not_lt.mpr hj)] at this
        simp at this
      · intro h
        have hR' := hR; push Not at hR'
        obtain ⟨j, hj⟩ := hR'
        have := h j
        rw [distR_left _ hj] at this
        simp only [Fin.val_castAdd] at this
        have := (finProdFinEquiv ((finProdFinEquiv.symm (i' j)).1, (⟨_, hj⟩ : Fin (m j)))).2
        omega

/-! ### 単位テンソルの直和と対角テンソル -/

theorem diagShape_univ (q : ℕ) (j : J) : diagShape (Finset.univ : Finset J) q j = q := by
  simp [diagShape]

theorem diag_univ_succ_apply [Nonempty J] (q : ℕ)
    (i : ∀ j, Fin (diagShape (Finset.univ : Finset J) q j + 1)) :
    dsum (diag K Finset.univ q) (unitT K) i =
      diag K Finset.univ (q + 1) (fun j => Fin.cast (by rw [diagShape_univ, diagShape_univ]) (i j)) := by
  have hs := diagShape_univ (J := J) q
  by_cases a1 : ∀ j, (i j : ℕ) < diagShape Finset.univ q j
  · rw [dsum_left _ _ _ a1]
    rfl
  · by_cases a3 : ∀ j, diagShape Finset.univ q j ≤ (i j : ℕ)
    · rw [dsum_right _ _ _ a3]
      simp only [diag, unitT]
      rw [if_pos]
      intro j _ k _
      have h1 := a3 j; have h2 := a3 k; have h3 := (i j).2; have h4 := (i k).2
      have := hs j; have := hs k
      simp only [Fin.val_cast]; omega
    · rw [dsum_mixed _ _ _ a1 a3]
      simp only [diag]
      rw [if_neg]
      intro hc
      push Not at a1 a3
      obtain ⟨j, hj⟩ := a1
      obtain ⟨k, hk⟩ := a3
      have e := hc j (Finset.mem_univ _) k (Finset.mem_univ _)
      simp only [Fin.val_cast] at e
      have := hs j; have := hs k
      omega

theorem diag_univ_succ_restricts [Nonempty J] (q : ℕ) :
    Restricts (dsum (diag K (Finset.univ : Finset J) q) (unitT K)) (diag K Finset.univ (q + 1)) :=
  restricts_of_cast _ _ (fun j => by rw [diagShape_univ, diagShape_univ]) (fun i' => diag_univ_succ_apply q i')

theorem restricts_diag_univ_succ [Nonempty J] (q : ℕ) :
    Restricts (diag K (Finset.univ : Finset J) (q + 1)) (dsum (diag K Finset.univ q) (unitT K)) :=
  restricts_of_cast _ _ (fun j => by rw [diagShape_univ, diagShape_univ]) (fun i' => by
    rw [diag_univ_succ_apply]; rfl)

theorem diag_univ_zero [Nonempty J] (i : ∀ j, Fin (diagShape (Finset.univ : Finset J) 0 j)) :
    False := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have h := (i j).2
  have := diagShape_univ (J := J) 0 j
  omega

/-! ### 商：テンソルの類 -/

variable (K J) in
/-- 形つきのテンソル（形とテンソルの組）。 -/
abbrev Idx := Σ n : J → ℕ, Tensor K n

/-- 互いに制限。 -/
def Equi (a b : Idx K J) : Prop := Restricts a.2 b.2 ∧ Restricts b.2 a.2

instance idxSetoid : Setoid (Idx K J) where
  r := Equi
  iseqv := ⟨fun _ => ⟨restricts_refl _, restricts_refl _⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨restricts_trans h1.1 h2.1, restricts_trans h2.2 h1.2⟩⟩

variable (K J) in
/-- テンソルの類：「互いに制限」で割った商。 -/
def TClass := Quotient (idxSetoid (K := K) (J := J))

/-- テンソルの類。 -/
def tmk {n : J → ℕ} (T : Tensor K n) : TClass K J := Quotient.mk _ ⟨n, T⟩

theorem mk_eq_of {n m : J → ℕ} {T : Tensor K n} {S : Tensor K m} (h1 : Restricts T S)
    (h2 : Restricts S T) : (tmk T : TClass K J) = tmk S := Quotient.sound ⟨h1, h2⟩

theorem mk_eq_iff {n m : J → ℕ} {T : Tensor K n} {S : Tensor K m} :
    (tmk T : TClass K J) = tmk S ↔ Restricts T S ∧ Restricts S T :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

section Ops

variable [Nontrivial J]

theorem add_wd : ∀ ⦃a₁ a₂ : Idx K J⦄, a₁ ≈ a₂ → ∀ ⦃b₁ b₂ : Idx K J⦄, b₁ ≈ b₂ →
    (⟨_, dsum a₁.2 b₁.2⟩ : Idx K J) ≈ ⟨_, dsum a₂.2 b₂.2⟩ :=
  fun _ _ ha _ _ hb => ⟨restricts_dsum ha.1 hb.1, restricts_dsum ha.2 hb.2⟩

theorem mul_wd : ∀ ⦃a₁ a₂ : Idx K J⦄, a₁ ≈ a₂ → ∀ ⦃b₁ b₂ : Idx K J⦄, b₁ ≈ b₂ →
    (⟨_, tprod a₁.2 b₁.2⟩ : Idx K J) ≈ ⟨_, tprod a₂.2 b₂.2⟩ :=
  fun _ _ ha _ _ hb => ⟨Restricts.tprod ha.1 hb.1, Restricts.tprod ha.2 hb.2⟩

instance : Zero (TClass K J) := ⟨tmk (zeroT K J)⟩
instance : One (TClass K J) := ⟨tmk (unitT K)⟩
instance : Add (TClass K J) := ⟨Quotient.map₂ (fun a b => ⟨_, dsum a.2 b.2⟩) add_wd⟩
instance : Mul (TClass K J) := ⟨Quotient.map₂ (fun a b => ⟨_, tprod a.2 b.2⟩) mul_wd⟩

theorem zero_def : (0 : TClass K J) = tmk (zeroT K J) := rfl
theorem one_def : (1 : TClass K J) = tmk (unitT K) := rfl
theorem mk_add {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    (tmk T + tmk S : TClass K J) = tmk (dsum T S) := rfl
theorem mk_mul {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    (tmk T * tmk S : TClass K J) = tmk (tprod T S) := rfl

/-- 値がすべて 0 のテンソルの類は 0（「形 0 または値 0」の零）。 -/
theorem mk_eq_zero_of {n : J → ℕ} (T : Tensor K n) (h : ∀ i, T i = 0) : (tmk T : TClass K J) = 0 :=
  mk_eq_of (restricts_of_zero _ _ h) (restricts_of_zero _ _ (fun _ => rfl))

theorem tc_add_assoc (a b c : TClass K J) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun a b c =>
    mk_eq_of (dsum_assoc_restricts a.2 b.2 c.2) (dsum_assoc_restricts' a.2 b.2 c.2)

theorem tc_add_comm (a b : TClass K J) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun a b =>
    mk_eq_of (dsum_comm_restricts a.2 b.2) (dsum_comm_restricts b.2 a.2)

theorem tc_zero_add (a : TClass K J) : 0 + a = a :=
  Quotient.inductionOn a fun a => mk_eq_of (zero_dsum_restricts a.2) (restricts_zero_dsum a.2)

theorem tc_mul_assoc (a b c : TClass K J) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun a b c =>
    mk_eq_of (tprod_assoc_restricts a.2 b.2 c.2) (tprod_assoc_restricts' a.2 b.2 c.2)

theorem tc_mul_comm (a b : TClass K J) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun a b =>
    mk_eq_of (tprod_comm_restricts a.2 b.2) (tprod_comm_restricts b.2 a.2)

theorem tc_one_mul (a : TClass K J) : 1 * a = a :=
  Quotient.inductionOn a fun a => mk_eq_of (unit_tprod_restricts a.2) (restricts_unit_tprod a.2)

theorem tc_zero_mul (a : TClass K J) : 0 * a = 0 :=
  Quotient.inductionOn a fun a => mk_eq_zero_of _ (fun i => by simp [tprod, zeroT])

theorem tc_left_distrib (a b c : TClass K J) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun a b c =>
    mk_eq_of (distrib_restricts' a.2 b.2 c.2) (distrib_restricts a.2 b.2 c.2)

/-- テンソルの類の可換半環（和は直和、積はクロネッカー積、0 は零テンソル、1 は単位テンソル）。 -/
instance instCommSemiring : CommSemiring (TClass K J) where
  add_assoc := tc_add_assoc
  zero_add := tc_zero_add
  add_zero a := by rw [tc_add_comm]; exact tc_zero_add a
  add_comm := tc_add_comm
  nsmul := nsmulRec
  left_distrib := tc_left_distrib
  right_distrib a b c := by
    rw [tc_mul_comm, tc_left_distrib, tc_mul_comm c a, tc_mul_comm c b]
  zero_mul := tc_zero_mul
  mul_zero a := by rw [tc_mul_comm]; exact tc_zero_mul a
  mul_assoc := tc_mul_assoc
  one_mul := tc_one_mul
  mul_one a := by rw [tc_mul_comm]; exact tc_one_mul a
  mul_comm := tc_mul_comm

theorem mk_tpow {n : J → ℕ} (T : Tensor K n) (N : ℕ) :
    (tmk (tpow T N) : TClass K J) = tmk T ^ N := by
  induction N with
  | zero => rw [pow_zero]; rfl
  | succ N ih => rw [pow_succ, ← ih]; rfl

/-- 自然数の埋め込みは全員が共有する対角テンソル `diag K univ q`。 -/
theorem natCast_eq_diag (q : ℕ) : ((q : ℕ) : TClass K J) = tmk (diag K Finset.univ q) := by
  induction q with
  | zero =>
    rw [Nat.cast_zero]
    exact (mk_eq_zero_of _ (fun i => (diag_univ_zero i).elim)).symm
  | succ q ih =>
    rw [Nat.cast_succ, ih, one_def, mk_add]
    exact mk_eq_of (diag_univ_succ_restricts q) (restricts_diag_univ_succ q)

/-! ### 順序 -/

/-- 制限から誘導した類の上の関係。 -/
def TLe : TClass K J → TClass K J → Prop :=
  Quotient.lift₂ (fun a b : Idx K J => Restricts a.2 b.2) (fun _ _ _ _ ha hb =>
    propext ⟨fun h => restricts_trans ha.2 (restricts_trans h hb.1),
      fun h => restricts_trans ha.1 (restricts_trans h hb.2)⟩)

theorem tle_mk {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    TLe (tmk T : TClass K J) (tmk S) ↔ Restricts T S := Iff.rfl

theorem tle_refl (a : TClass K J) : TLe a a := Quotient.inductionOn a fun a => restricts_refl a.2

theorem tle_trans {a b c : TClass K J} : TLe a b → TLe b c → TLe a c :=
  Quotient.inductionOn₃ a b c fun _ _ _ h1 h2 => restricts_trans h1 h2

theorem tle_add_right {a b : TClass K J} (c : TClass K J) : TLe a b → TLe (a + c) (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ c h => restricts_dsum h (restricts_refl c.2)

theorem tle_mul_right {a b : TClass K J} (c : TClass K J) : TLe a b → TLe (a * c) (b * c) :=
  Quotient.inductionOn₃ a b c fun _ _ c h => Restricts.tprod h (restricts_refl c.2)

theorem tle_add_left {a b : TClass K J} (c : TClass K J) (h : TLe a b) : TLe (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]; exact tle_add_right c h

theorem zero_tle (a : TClass K J) : TLe 0 a :=
  Quotient.inductionOn a fun _ => restricts_of_zero _ _ (fun _ => rfl)

/-! ### スペクトル点からの準同型 -/

/-- 土台のスペクトル点から作る類の上の半環準同型。 -/
noncomputable def SpectralPoint.toHom (P : SpectralPoint K J) : TClass K J →+* ℝ where
  toFun := Quotient.lift (fun a : Idx K J => P.F a.2)
    (fun _ _ h => le_antisymm (P.mono _ _ h.1) (P.mono _ _ h.2))
  map_one' := P.unit
  map_mul' a b := Quotient.inductionOn₂ a b fun a b => P.mul a.2 b.2
  map_zero' := P.zero _
  map_add' a b := Quotient.inductionOn₂ a b fun a b => P.add a.2 b.2

theorem SpectralPoint.toHom_mk (P : SpectralPoint K J) {n : J → ℕ} (T : Tensor K n) :
    P.toHom (tmk T) = P.F T := rfl

theorem SpectralPoint.toHom_mono (P : SpectralPoint K J) {a b : TClass K J} :
    TLe a b → P.toHom a ≤ P.toHom b :=
  Quotient.inductionOn₂ a b fun a b h => P.mono a.2 b.2 h

theorem natCast_tle_iff (m n : ℕ) : TLe ((m : ℕ) : TClass K J) ((n : ℕ) : TClass K J) ↔ m ≤ n := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne J
    have := (cutRankPoint K {a} ⟨a, by simp⟩ ⟨b, by simp [Ne.symm hab]⟩).toHom_mono h
    rw [map_natCast, map_natCast] at this
    exact_mod_cast this
  · intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add]
    have := tle_add_left ((m : ℕ) : TClass K J) (zero_tle ((k : ℕ) : TClass K J))
    rwa [add_zero] at this

/-- 零でないテンソルは単位テンソルを制限に持つ。 -/
theorem unit_restricts_of_ne {n : J → ℕ} (T : Tensor K n) (i₀ : ∀ j, Fin (n j)) (h : T i₀ ≠ 0) :
    Restricts (unitT K) T :=
  restricts_trans (unit_restricts_of_entry ((T i₀)⁻¹ • T) i₀ (by simp [h]))
    (smul_restricts T _)

theorem mk_sum_tle {ι : Type*} (s : Finset ι) {n : J → ℕ} (f : ι → Tensor K n)
    (hf : ∀ x ∈ s, Restricts (f x) (unitT K)) :
    TLe (tmk (∑ x ∈ s, f x) : TClass K J) ((s.card : ℕ) : TClass K J) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
      mk_eq_zero_of (0 : Tensor K n) (fun _ => rfl)]
    exact tle_refl _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    refine tle_trans (show TLe _ (tmk (f a) + tmk (∑ x ∈ s, f x)) from
      restricts_add_dsum (f a) (∑ x ∈ s, f x)) ?_
    rw [add_comm (((s.card : ℕ) : TClass K J))]
    exact tle_trans (tle_add_right _
        (show TLe (tmk (f a)) (tmk (unitT K)) from hf a (Finset.mem_insert_self a s)))
      (tle_add_left _ (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

/-- どのテンソルも成分の個数以下（成分ごとに分けて単位テンソルの直和で押さえる）。 -/
theorem mk_tle_card {n : J → ℕ} (T : Tensor K n) :
    TLe (tmk T : TClass K J) ((Fintype.card (∀ j, Fin (n j)) : ℕ) : TClass K J) := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  have h := mk_sum_tle (K := K) (J := J) Finset.univ (fun x => pointT T x)
    (fun x _ => rankOne_restricts_unit j₀ (T x) (fun j a => if a = x j then 1 else 0))
  rwa [sum_pointT, Finset.card_univ] at h

theorem ne_zero_iff_exists {n : J → ℕ} (T : Tensor K n) :
    (tmk T : TClass K J) ≠ 0 → ∃ i, T i ≠ 0 := by
  intro h
  by_contra hc
  push Not at hc
  exact h (mk_eq_zero_of T hc)

/-! ### Strassen 前順序 -/

variable (K J) in
/-- 制限から誘導した Strassen 前順序。 -/
noncomputable def strassen : StrassenPreorder (TClass K J) :=
  StrassenPreorder.ofUnitBounds TLe tle_refl tle_trans natCast_tle_iff
    (fun c h => tle_add_right c h) (fun c h => tle_mul_right c h)
    (fun a ha => by
      induction a using Quotient.inductionOn with
      | h a =>
        obtain ⟨i₀, hi₀⟩ := ne_zero_iff_exists a.2 ha
        exact ⟨_, unit_restricts_of_ne a.2 i₀ hi₀, mk_tle_card a.2⟩)

theorem strassen_le_mk {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    (strassen K J).le (tmk T) (tmk S) ↔ Restricts T S := Iff.rfl

/-- 自然数の埋め込みが順序を保ち反映すること（テンソルの言葉）：
`diag K univ m` が `diag K univ n` の制限 ⇔ `m ≤ n`。 -/
theorem diag_univ_restricts_iff (m n : ℕ) :
    Restricts (diag K (Finset.univ : Finset J) m) (diag K Finset.univ n) ↔ m ≤ n := by
  rw [← natCast_tle_iff (K := K) (J := J), natCast_eq_diag, natCast_eq_diag]
  exact Iff.rfl

/-! ### スペクトルの同一視 -/

theorem SpectralPoint.toHom_mem (P : SpectralPoint K J) :
    P.toHom ∈ (strassen K J).spectralPoints := fun _ _ h => P.toHom_mono h

/-- 単調な半環準同型から作る土台のスペクトル点。 -/
noncomputable def ofHom (φ : TClass K J →+* ℝ) (hφ : φ ∈ (strassen K J).spectralPoints) :
    SpectralPoint K J where
  F T := φ (tmk T)
  nonneg T := (strassen K J).spectralPoints_nonneg hφ _
  mono T' T h := hφ _ _ h
  mul T S := map_mul φ (tmk T) (tmk S)
  add T S := map_add φ (tmk T) (tmk S)
  unit := map_one φ
  zero n := by rw [mk_eq_zero_of (0 : Tensor K n) (fun _ => rfl)]; exact map_zero φ

theorem ofHom_F (φ : TClass K J →+* ℝ) (hφ : φ ∈ (strassen K J).spectralPoints)
    {n : J → ℕ} (T : Tensor K n) : (ofHom φ hφ).F T = φ (tmk T) := rfl

/-- 抽象のスペクトル（単調な半環準同型）と土台のスペクトル点の 1 対 1 対応。 -/
noncomputable def spectralEquiv : (strassen K J).spectralPoints ≃ SpectralPoint K J where
  toFun φ := ofHom φ.1 φ.2
  invFun P := ⟨P.toHom, P.toHom_mem⟩
  left_inv φ := by
    apply Subtype.ext
    apply RingHom.ext
    intro a
    induction a using Quotient.inductionOn with
    | h a => rfl
  right_inv P := by cases P; rfl

theorem spectralEquiv_apply (φ : (strassen K J).spectralPoints) {n : J → ℕ} (T : Tensor K n) :
    (spectralEquiv φ).F T = φ.1 (tmk T) := rfl

theorem spectralEquiv_symm_apply (P : SpectralPoint K J) {n : J → ℕ} (T : Tensor K n) :
    (spectralEquiv.symm P).1 (tmk T) = P.F T := rfl

/-! ### テンソルの双対定理 -/

/-- 漸近制限：`T` の `N` 乗が、`S` の `N` 乗と大きさ `x N = 2^{o(N)}` の対角テンソルの積の制限。 -/
def AsympRestricts {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) : Prop :=
  ∃ x : ℕ → ℕ, StrassenPreorder.Subexp x ∧
    ∀ N, Restricts (tpow T N) (tprod (diag K (Finset.univ : Finset J) (x N)) (tpow S N))

theorem asympRestricts_iff_asympLe {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    AsympRestricts T S ↔ (strassen K J).AsympLe (tmk T) (tmk S) := by
  have key : ∀ (x : ℕ → ℕ) (N : ℕ), (strassen K J).le (tmk T ^ N) (((x N : ℕ) : TClass K J) * tmk S ^ N)
      ↔ Restricts (tpow T N) (tprod (diag K (Finset.univ : Finset J) (x N)) (tpow S N)) := by
    intro x N
    rw [← mk_tpow, ← mk_tpow, natCast_eq_diag, mk_mul]
    exact Iff.rfl
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, fun N => (key x N).2 (h N)⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, fun N => (key x N).1 (h N)⟩

/-- テンソルの Strassen 双対定理：漸近制限 ⇔ すべてのスペクトル点で `F T ≤ F S`。 -/
theorem asymp_restricts_iff {n m : J → ℕ} (T : Tensor K n) (S : Tensor K m) :
    AsympRestricts T S ↔ ∀ P : SpectralPoint K J, P.F T ≤ P.F S := by
  rw [asympRestricts_iff_asympLe, StrassenPreorder.asympLe_iff]
  constructor
  · intro h P
    exact h _ P.toHom_mem
  · intro h φ hφ
    exact h (ofHom φ hφ)

end Ops

end TensorSemiring


/-! ## 追記：1 者を足す延長（prices.tex 281–312 行 Theorem "Exact extension" (1) の端点の場合）

原典（prices.tex）:
* 283–287 行：新しい者 `p`、`ι` は古いテンソルに `p` で自明な脚を付ける埋め込み、
  `F'` が `F` を延長するとは古いテンソルすべてで `F'(ι T) = F(T)`。
* 289–295 行 (1)：`a ≠ b` と `λ_a + λ_b = d_F(a,b)`（`λ ≥ 0`）に対し、延長 `F'` で
  `d_{F'}(a,p) = λ_a`、`d_{F'}(p,b) = λ_b` となるものがある。
* 313–392 行：証明（生成元と目標値 `f`、`p` での縮約の上界、Lemma "Strict spectral comparison"
  による同時達成）。
* 73 行：「距離 0 の場所は同一視できる」。

ここで形式化したもの:
* `merge x T'`：新しい者 `none` の脚を古い者 `x` の脚に束ねたテンソル（係数の配列は同じ）。
* `mergePoint P x`：`T' ↦ P(merge x T')` は `Option J` 上の spectral point（新規の構成）。
* `mergePoint_extends`：これは `P` の延長（`Extends`）。`exists_extends`：延長はいつも在る。
* `mergePoint_d_*`：新しい点は `x` と距離 0、他の `y` とは `P.d x y`。
* `exact_extension_endpoint`：原典 (1) の `t = 0`（`λ_a = 0`）と `t = 1`（`λ_b = 0`）の場合。

原典にない限定・届いていない部分（備考）:
* 新しい者の型を `Option J`（新しい者は `none`）に固定した。
* `0 < t < 1` の場合（原典 (1) の一般の分割）は形式化していない。原典の証明（313–392 行）は、
  `p` での縮約の上界（323–331 行）、`C_m` の評価（333–346 行）、有限個の生成元への
  コンパクト性と Lemma "Strict spectral comparison" の適用（353–392 行）を要し、ここでは扱わない。
* 依頼の道（`TClass K J → TClass K (Option J)` を半環の準同型として延長定理を使う）は、
  `ι` が直和を保たない（`ι(T ⊕ S)` と `ι T ⊕ ι S` は新しい者の脚の次元が 1 と 2 で異なり、
  類として一致しない。TensorExtend.lean の `restrict_not_additive` 参照）ので取らなかった。
-/

section MergeExtend

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]


/-! ### 新規：新しい者を古い者 `x` に合流させる -/

theorem diagShape_single_of_eq {x j : J} (h : j = x) (N : ℕ) : diagShape {x} N j = N := by
  subst h; simp [diagShape]

theorem diagShape_single_ne {x j : J} (h : j ≠ x) (N : ℕ) : diagShape {x} N j = 1 := by
  simp [diagShape, h]

/-- 合流後の形：当事者 `j` は古い脚 `n' (some j)` と、`j = x` のときだけ新しい者の脚 `n' none` を持つ。 -/
abbrev mshape (x : J) (n' : Option J → ℕ) : J → ℕ :=
  fun j => n' (some j) * diagShape {x} (n' none) j

/-- 合流後の添字から `Option J` 上の添字への対応。 -/
def mergeIdx (x : J) (n' : Option J → ℕ) (i : ∀ j, Fin (mshape x n' j)) : ∀ o, Fin (n' o)
  | none => Fin.cast (diagShape_single_of_eq rfl _) (finProdFinEquiv.symm (i x)).2
  | some j => (finProdFinEquiv.symm (i j)).1

/-- `mergeIdx` の逆。 -/
def unmergeIdx (x : J) (n' : Option J → ℕ) (k : ∀ o, Fin (n' o)) : ∀ j, Fin (mshape x n' j) :=
  fun j => finProdFinEquiv (k (some j),
    if h : j = x then Fin.cast (diagShape_single_of_eq h _).symm (k none)
    else ⟨0, by rw [diagShape_single_ne h]; omega⟩)

def mergeEquiv (x : J) (n' : Option J → ℕ) : (∀ j, Fin (mshape x n' j)) ≃ (∀ o, Fin (n' o)) where
  toFun := mergeIdx x n'
  invFun := unmergeIdx x n'
  left_inv i := by
    funext j
    apply finProdFinEquiv.symm.injective
    simp only [unmergeIdx, Equiv.symm_apply_apply]
    refine Prod.ext rfl ?_
    by_cases h : j = x
    · subst h
      apply Fin.ext
      simp [mergeIdx]
    · simp only [dif_neg h]
      apply Fin.ext
      have := lt_of_lt_of_eq (finProdFinEquiv.symm (i j)).2.2 (diagShape_single_ne h _)
      show 0 = _
      omega
  right_inv k := by
    funext o
    cases o with
    | none => apply Fin.ext; simp [mergeIdx, unmergeIdx]
    | some j => simp [mergeIdx, unmergeIdx]

/-- 合流：新しい者 `none` の脚を古い者 `x` の脚に束ねる（係数の配列は変えない）。 -/
def merge (x : J) {n' : Option J → ℕ} (T' : Tensor K n') : Tensor K (mshape x n') :=
  fun i => T' (mergeIdx x n' i)

/-- 制限は合流で保たれる（`x` では `A (some x)` と `A none` のクロネッカー積）。 -/
theorem restricts_merge (x : J) {n' m' : Option J → ℕ} {T' : Tensor K n'} {S' : Tensor K m'}
    (h : Restricts T' S') : Restricts (merge x T') (merge x S') := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j a b => A (some j) (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
      (if hj : j = x then A none (Fin.cast (diagShape_single_of_eq hj _) (finProdFinEquiv.symm a).2)
        (Fin.cast (diagShape_single_of_eq hj _) (finProdFinEquiv.symm b).2) else 1), fun i' => ?_⟩
  have hprod : ∀ b : ∀ j, Fin (mshape x m' j),
      (∏ j, (A (some j) (finProdFinEquiv.symm (i' j)).1 (finProdFinEquiv.symm (b j)).1 *
        (if hj : j = x then
          A none (Fin.cast (diagShape_single_of_eq hj _) (finProdFinEquiv.symm (i' j)).2)
            (Fin.cast (diagShape_single_of_eq hj _) (finProdFinEquiv.symm (b j)).2) else 1)))
      = ∏ o, A o (mergeIdx x n' i' o) (mergeIdx x m' b o) := by
    intro b
    rw [Finset.prod_mul_distrib, Fintype.prod_option, Finset.prod_dite_eq',
      if_pos (Finset.mem_univ x), mul_comm]
    rfl
  calc merge x T' i' = ∑ k, (∏ o, A o (mergeIdx x n' i' o) (k o)) * S' k := hA _
    _ = ∑ b, (∏ o, A o (mergeIdx x n' i' o) (mergeIdx x m' b o)) * S' (mergeIdx x m' b) :=
        ((mergeEquiv x m').sum_comp (fun k => (∏ o, A o (mergeIdx x n' i' o) (k o)) * S' k)).symm
    _ = _ := Finset.sum_congr rfl fun b _ => by rw [← hprod b]; rfl

/-- 当事者ごとの添字の全単射による付け替えは、両向きの制限。 -/
theorem restricts_of_equiv' {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (e : ∀ j, Fin (n' j) ≃ Fin (n j)) (h : ∀ i', T' i' = T (fun j => e j (i' j))) :
    Restricts T' T ∧ Restricts T T' :=
  ⟨restricts_of_comp T' T (fun j => e j) h,
   restricts_of_comp T T' (fun j => (e j).symm) (fun i => by rw [h]; simp)⟩

theorem F_eq_of_equiv' (P : SpectralPoint K J) {n' n : J → ℕ} (T' : Tensor K n') (T : Tensor K n)
    (e : ∀ j, Fin (n' j) ≃ Fin (n j)) (h : ∀ i', T' i' = T (fun j => e j (i' j))) :
    P.F T' = P.F T :=
  le_antisymm (P.mono _ _ (restricts_of_equiv' T' T e h).1)
    (P.mono _ _ (restricts_of_equiv' T' T e h).2)

/-! ### 合流と積 -/

/-- 新しい者の脚の積の分解（`j = x` で `Fin (N*M) ≃ Fin N × Fin M`、それ以外は `Fin 1`）。 -/
def wMul (x : J) (N M : ℕ) (j : J) :
    Fin (diagShape {x} (N * M) j) ≃ Fin (diagShape {x} N j) × Fin (diagShape {x} M j) :=
  if h : j = x then
    (finCongr (diagShape_single_of_eq h (N * M))).trans (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (finCongr (diagShape_single_of_eq h N).symm)
        (finCongr (diagShape_single_of_eq h M).symm)))
  else
    (finCongr (diagShape_single_ne h (N * M))).trans ((Equiv.prodUnique (Fin 1) (Fin 1)).symm.trans
      (Equiv.prodCongr (finCongr (diagShape_single_ne h N).symm)
        (finCongr (diagShape_single_ne h M).symm)))

def mulIdxEquiv (x : J) (n' m' : Option J → ℕ) (j : J) :
    Fin (mshape x (fun o => n' o * m' o) j) ≃ Fin (mshape x n' j * mshape x m' j) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr finProdFinEquiv.symm (wMul x (n' none) (m' none) j)).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans
        ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv)))

theorem merge_tprod_apply (x : J) {n' m' : Option J → ℕ} (T' : Tensor K n') (S' : Tensor K m')
    (i : ∀ j, Fin (mshape x (fun o => n' o * m' o) j)) :
    merge x (tprod T' S') i =
      tprod (merge x T') (merge x S') (fun j => mulIdxEquiv x n' m' j (i j)) := by
  simp only [merge, tprod]
  congr 1
  · congr 1
    funext o
    cases o with
    | none =>
      apply Fin.ext
      simp only [mergeIdx, mulIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodProdProdComm_apply, Equiv.symm_apply_apply]
      simp [wMul]
    | some j =>
      simp only [mergeIdx, mulIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodProdProdComm_apply, Equiv.symm_apply_apply]
  · congr 1
    funext o
    cases o with
    | none =>
      apply Fin.ext
      simp only [mergeIdx, mulIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodProdProdComm_apply, Equiv.symm_apply_apply]
      simp [wMul]
    | some j =>
      simp only [mergeIdx, mulIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.prodProdProdComm_apply, Equiv.symm_apply_apply]

theorem F_merge_tprod (P : SpectralPoint K J) (x : J) {n' m' : Option J → ℕ} (T' : Tensor K n')
    (S' : Tensor K m') : P.F (merge x (tprod T' S')) = P.F (merge x T') * P.F (merge x S') := by
  rw [F_eq_of_equiv' P _ _ (mulIdxEquiv x n' m') (merge_tprod_apply x T' S'), P.mul]

/-! ### 合流と直和 -/

def wL (x : J) (N M : ℕ) (j : J) : Fin (diagShape {x} N j) → Fin (diagShape {x} (N + M) j) :=
  if h : j = x then fun w => Fin.cast (diagShape_single_of_eq h (N + M)).symm
      (Fin.castAdd M (Fin.cast (diagShape_single_of_eq h N) w))
  else fun _ => ⟨0, by rw [diagShape_single_ne h]; omega⟩

def wR (x : J) (N M : ℕ) (j : J) : Fin (diagShape {x} M j) → Fin (diagShape {x} (N + M) j) :=
  if h : j = x then fun w => Fin.cast (diagShape_single_of_eq h (N + M)).symm
      (Fin.natAdd N (Fin.cast (diagShape_single_of_eq h M) w))
  else fun _ => ⟨0, by rw [diagShape_single_ne h]; omega⟩

theorem wL_self (x : J) (N M : ℕ) (w : Fin (diagShape {x} N x)) : (wL x N M x w : ℕ) = w := by
  simp [wL]

theorem wR_self (x : J) (N M : ℕ) (w : Fin (diagShape {x} M x)) :
    (wR x N M x w : ℕ) = N + w := by
  simp [wR]

/-- 直和の合流への埋め込み（左の塊は左へ、右の塊は右へ）。 -/
def addIdx (x : J) (n' m' : Option J → ℕ) (j : J) (z : Fin (mshape x n' j + mshape x m' j)) :
    Fin (mshape x (fun o => n' o + m' o) j) :=
  if h : (z : ℕ) < mshape x n' j then
    finProdFinEquiv
      (Fin.castAdd (m' (some j)) (finProdFinEquiv.symm (⟨z, h⟩ : Fin (mshape x n' j))).1,
       wL x (n' none) (m' none) j (finProdFinEquiv.symm (⟨z, h⟩ : Fin (mshape x n' j))).2)
  else
    finProdFinEquiv
      (Fin.natAdd (n' (some j)) (finProdFinEquiv.symm (⟨z - mshape x n' j,
        Nat.sub_lt_left_of_lt_add (not_lt.mp h) z.2⟩ : Fin (mshape x m' j))).1,
       wR x (n' none) (m' none) j (finProdFinEquiv.symm (⟨z - mshape x n' j,
        Nat.sub_lt_left_of_lt_add (not_lt.mp h) z.2⟩ : Fin (mshape x m' j))).2)

theorem addIdx_symm_L (x : J) (n' m' : Option J → ℕ) (j : J)
    (z : Fin (mshape x n' j + mshape x m' j)) (h : (z : ℕ) < mshape x n' j) :
    finProdFinEquiv.symm (addIdx x n' m' j z) =
      (Fin.castAdd (m' (some j)) (finProdFinEquiv.symm (⟨z, h⟩ : Fin (mshape x n' j))).1,
       wL x (n' none) (m' none) j (finProdFinEquiv.symm (⟨z, h⟩ : Fin (mshape x n' j))).2) := by
  rw [addIdx, dif_pos h, Equiv.symm_apply_apply]

theorem addIdx_symm_R (x : J) (n' m' : Option J → ℕ) (j : J)
    (z : Fin (mshape x n' j + mshape x m' j)) (h : mshape x n' j ≤ (z : ℕ)) :
    finProdFinEquiv.symm (addIdx x n' m' j z) =
      (Fin.natAdd (n' (some j)) (finProdFinEquiv.symm (⟨z - mshape x n' j,
        Nat.sub_lt_left_of_lt_add h z.2⟩ : Fin (mshape x m' j))).1,
       wR x (n' none) (m' none) j (finProdFinEquiv.symm (⟨z - mshape x n' j,
        Nat.sub_lt_left_of_lt_add h z.2⟩ : Fin (mshape x m' j))).2) := by
  rw [addIdx, dif_neg (not_lt.mpr h), Equiv.symm_apply_apply]

theorem addCoord_some_L (x : J) (n' m' : Option J → ℕ)
    (z : ∀ j, Fin (mshape x n' j + mshape x m' j)) (j : J) (h : (z j : ℕ) < mshape x n' j) :
    (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) (some j) : ℕ) =
      ((finProdFinEquiv.symm (⟨z j, h⟩ : Fin (mshape x n' j))).1 : ℕ) := by
  show ((finProdFinEquiv.symm (addIdx x n' m' j (z j))).1 : ℕ) = _
  simp only [addIdx_symm_L x n' m' j (z j) h, Fin.coe_castAdd]

theorem addCoord_none_L (x : J) (n' m' : Option J → ℕ)
    (z : ∀ j, Fin (mshape x n' j + mshape x m' j)) (h : (z x : ℕ) < mshape x n' x) :
    (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) none : ℕ) =
      ((finProdFinEquiv.symm (⟨z x, h⟩ : Fin (mshape x n' x))).2 : ℕ) := by
  show ((finProdFinEquiv.symm (addIdx x n' m' x (z x))).2 : ℕ) = _
  simp only [addIdx_symm_L x n' m' x (z x) h, wL_self]

theorem addCoord_some_R (x : J) (n' m' : Option J → ℕ)
    (z : ∀ j, Fin (mshape x n' j + mshape x m' j)) (j : J) (h : mshape x n' j ≤ (z j : ℕ)) :
    (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) (some j) : ℕ) =
      n' (some j) + ((finProdFinEquiv.symm (⟨z j - mshape x n' j,
        Nat.sub_lt_left_of_lt_add h (z j).2⟩ : Fin (mshape x m' j))).1 : ℕ) := by
  show ((finProdFinEquiv.symm (addIdx x n' m' j (z j))).1 : ℕ) = _
  simp only [addIdx_symm_R x n' m' j (z j) h, Fin.coe_natAdd]

theorem addCoord_none_R (x : J) (n' m' : Option J → ℕ)
    (z : ∀ j, Fin (mshape x n' j + mshape x m' j)) (h : mshape x n' x ≤ (z x : ℕ)) :
    (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) none : ℕ) =
      n' none + ((finProdFinEquiv.symm (⟨z x - mshape x n' x,
        Nat.sub_lt_left_of_lt_add h (z x).2⟩ : Fin (mshape x m' x))).2 : ℕ) := by
  show ((finProdFinEquiv.symm (addIdx x n' m' x (z x))).2 : ℕ) = _
  simp only [addIdx_symm_R x n' m' x (z x) h, wR_self]

/-- 合流したものの直和は、直和の合流の制限（局所的な包含）。 -/
theorem dsum_merge_restricts (x : J) {n' m' : Option J → ℕ} (T' : Tensor K n') (S' : Tensor K m') :
    Restricts (dsum (merge x T') (merge x S')) (merge x (dsum T' S')) := by
  refine restricts_of_comp _ _ (addIdx x n' m') (fun z => ?_)
  show dsum (merge x T') (merge x S') z =
    dsum T' S' (mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)))
  set c := mergeIdx x (fun o => n' o + m' o) (fun j => addIdx x n' m' j (z j)) with hc
  by_cases hL : ∀ j, (z j : ℕ) < mshape x n' j
  · have hlt : ∀ o, (c o : ℕ) < n' o := by
      intro o
      cases o with
      | none =>
        rw [hc, addCoord_none_L x n' m' z (hL x)]
        exact lt_of_lt_of_eq (finProdFinEquiv.symm (⟨z x, hL x⟩ : Fin (mshape x n' x))).2.2
          (diagShape_single_of_eq rfl _)
      | some j =>
        rw [hc, addCoord_some_L x n' m' z j (hL j)]
        exact (finProdFinEquiv.symm _).1.2
    simp only [dsum, dif_pos hL, dif_pos hlt]
    show T' (mergeIdx x n' _) = T' _
    congr 1
    funext o
    apply Fin.ext
    cases o with
    | none => show _ = (c none : ℕ); rw [hc, addCoord_none_L x n' m' z (hL x)]; rfl
    | some j => show _ = (c (some j) : ℕ); rw [hc, addCoord_some_L x n' m' z j (hL j)]; rfl
  · by_cases hR : ∀ j, mshape x n' j ≤ (z j : ℕ)
    · have hnlt : ¬ ∀ o, (c o : ℕ) < n' o := fun h => by
        have := h (some x)
        rw [hc, addCoord_some_R x n' m' z x (hR x)] at this
        omega
      have hge : ∀ o, n' o ≤ (c o : ℕ) := by
        intro o
        cases o with
        | none => rw [hc, addCoord_none_R x n' m' z (hR x)]; exact Nat.le_add_right _ _
        | some j => rw [hc, addCoord_some_R x n' m' z j (hR j)]; exact Nat.le_add_right _ _
      simp only [dsum, dif_neg hL, dif_pos hR, dif_neg hnlt, dif_pos hge]
      show S' (mergeIdx x m' _) = S' _
      congr 1
      funext o
      apply Fin.ext
      cases o with
      | none =>
        show _ = (c none : ℕ) - n' none
        rw [hc, addCoord_none_R x n' m' z (hR x), Nat.add_sub_cancel_left]; rfl
      | some j =>
        show _ = (c (some j) : ℕ) - n' (some j)
        rw [hc, addCoord_some_R x n' m' z j (hR j), Nat.add_sub_cancel_left]; rfl
    · obtain ⟨j1, hj1⟩ := not_forall.mp hL
      obtain ⟨j2, hj2⟩ := not_forall.mp hR
      have h1 : ¬ ∀ o, (c o : ℕ) < n' o := fun h => by
        have := h (some j1)
        rw [hc, addCoord_some_R x n' m' z j1 (not_lt.mp hj1)] at this
        omega
      have h2 : ¬ ∀ o, n' o ≤ (c o : ℕ) := fun h => by
        have := h (some j2)
        rw [hc, addCoord_some_L x n' m' z j2 (not_le.mp hj2)] at this
        have := (finProdFinEquiv.symm (⟨z j2, not_le.mp hj2⟩ : Fin (mshape x n' j2))).1.2
        omega
      simp only [dsum, dif_neg hL, dif_neg hR, dif_neg h1, dif_neg h2]

theorem F_merge_dsum (P : SpectralPoint K J) (x : J) {n' m' : Option J → ℕ} (T' : Tensor K n')
    (S' : Tensor K m') : P.F (merge x (dsum T' S')) = P.F (merge x T') + P.F (merge x S') := by
  apply le_antisymm
  · rw [dsum_eq_pad]
    exact (P.F_add_le (merge x (padL T' m')) (merge x (padR n' S'))).trans
      (add_le_add (P.mono _ _ (restricts_merge x (padL_restricts T' m')))
        (P.mono _ _ (restricts_merge x (padR_restricts n' S'))))
  · rw [← P.add]
    exact P.mono _ _ (dsum_merge_restricts x T' S')

theorem F_merge_unit (P : SpectralPoint K J) (x : J) :
    P.F (merge x (unitT K (J := Option J))) = 1 := by
  apply le_antisymm
  · have h := P.mono _ _ (restricts_of_comp (merge x (unitT K (J := Option J))) (unitT K (J := J))
      (fun _ _ => ⟨0, Nat.one_pos⟩) (fun _ => rfl))
    rwa [P.unit] at h
  · have h := P.mono _ _ (unit_restricts_of_entry (merge x (unitT K (J := Option J)))
      (fun j => ⟨0, by simp [diagShape]⟩) rfl)
    rwa [P.unit] at h

/-- 新規の構成：`T' ↦ P(merge x T')` は `Option J` 上の spectral point（新しい者を `x` に置く）。 -/
noncomputable def mergePoint (P : SpectralPoint K J) (x : J) : SpectralPoint K (Option J) where
  F T' := P.F (merge x T')
  nonneg T' := P.nonneg _
  mono T' S' h := P.mono _ _ (restricts_merge x h)
  mul T' S' := F_merge_tprod P x T' S'
  add T' S' := F_merge_dsum P x T' S'
  unit := F_merge_unit P x
  zero n' := P.zero _

/-! ### 延長であること -/

def embedIdxEquiv (x : J) (n : J → ℕ) (j : J) : Fin (mshape x (extShape n) j) ≃ Fin (n j) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _)
    (finCongr (by simp [diagShape, extShape] : diagShape {x} (extShape n none) j = 1))).trans
      (Equiv.prodUnique (Fin (n j)) (Fin 1)))

theorem mergePoint_extends (P : SpectralPoint K J) (x : J) : Extends (mergePoint P x) P := by
  intro n T
  exact F_eq_of_equiv' P (merge x (embed T)) T (embedIdxEquiv x n) (fun i => by
    rfl)

/-- 延長はいつも在る（原典 (1) の距離の条件なしの部分）。 -/
theorem exists_extends (P : SpectralPoint K J) : ∃ P' : SpectralPoint K (Option J), Extends P' P := by
  obtain ⟨x⟩ := P.nonempty_J
  exact ⟨mergePoint P x, mergePoint_extends P x⟩

/-! ### 新しい点の距離 -/

/-- 脚が `x` にしかないテンソルは単位テンソルの制限（階数 1）。 -/
def localVec (x : J) {n : J → ℕ} (hn : ∀ j, j ≠ x → n j = 1) (T : Tensor K n) (j : J)
    (a : Fin (n j)) : K :=
  if h : j = x then
    T (fun j' => if h' : j' = x then Fin.cast (by rw [h', h]) a
      else ⟨0, by rw [hn j' h']; omega⟩)
  else 1

theorem restricts_unit_of_local (x : J) {n : J → ℕ} (hn : ∀ j, j ≠ x → n j = 1)
    (T : Tensor K n) : Restricts T (unitT K) := by
  have key : T = fun i => (1 : K) * ∏ j, localVec x hn T j (i j) := by
    funext i
    rw [one_mul, Finset.prod_eq_single x (fun j _ hj => by simp [localVec, hj])
      (fun h => absurd (Finset.mem_univ x) h)]
    unfold localVec
    rw [dif_pos rfl]
    congr 1
    funext j'
    by_cases h' : j' = x
    · subst h'; simp
    · rw [dif_neg h']
      apply Fin.ext
      have := lt_of_lt_of_eq (i j').2 (hn j' h')
      show (i j' : ℕ) = 0
      omega
  rw [key]
  exact rankOne_restricts_unit x 1 _

theorem pair_cond_iff {α β : Type*} [DecidableEq α] (a b : α) (f : α → β) :
    (∀ u ∈ ({a, b} : Finset α), ∀ v ∈ ({a, b} : Finset α), f u = f v) ↔ f a = f b := by
  constructor
  · intro h; exact h a (by simp) b (by simp)
  · intro h u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl

theorem diagShape_pos {α : Type*} [DecidableEq α] (S : Finset α) {q : ℕ} (hq : 1 ≤ q) (a : α) :
    0 < diagShape S q a := by
  unfold diagShape; split_ifs <;> omega

/-- 新しい者と `x` の間の線は、合流すると `x` だけの脚になり、値は 1。 -/
theorem F_merge_diag_self (P : SpectralPoint K J) (x : J) {q : ℕ} (hq : 1 ≤ q) :
    P.F (merge x (diag K ({some x, none} : Finset (Option J)) q)) = 1 := by
  apply le_antisymm
  · have h := P.mono _ _ (restricts_unit_of_local x (fun j hj => by simp [diagShape, hj])
      (merge x (diag K ({some x, none} : Finset (Option J)) q)))
    rwa [P.unit] at h
  · have h := P.mono _ _ (unit_restricts_of_entry
      (merge x (diag K ({some x, none} : Finset (Option J)) q))
      (fun j => ⟨0, Nat.mul_pos (diagShape_pos _ hq _) (diagShape_pos _ (diagShape_pos _ hq _) _)⟩)
      (by
        simp only [merge, diag]
        refine if_pos ?_
        intro a _ b _
        cases a <;> cases b <;>
          simp [mergeIdx, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]))
    rwa [P.unit] at h

theorem mshape_diag_other {z w : J} (hzw : z ≠ w) (q : ℕ) (j : J) :
    mshape z (diagShape ({none, some w} : Finset (Option J)) q) j =
      diagShape ({z, w} : Finset J) q j := by
  by_cases h1 : j = z
  · subst h1; simp [mshape, diagShape, hzw]
  · by_cases h2 : j = w
    · subst h2; simp [mshape, diagShape, h1]
    · simp [mshape, diagShape, h1, h2]

theorem merge_diag_other_apply {z w : J} (hzw : z ≠ w) (q : ℕ)
    (i : ∀ j, Fin (mshape z (diagShape ({none, some w} : Finset (Option J)) q) j)) :
    merge z (diag K ({none, some w} : Finset (Option J)) q) i =
      diag K ({z, w} : Finset J) q (fun j => finCongr (mshape_diag_other hzw q j) (i j)) := by
  have hz : (mergeIdx z _ i none : ℕ) = (i z : ℕ) := by
    show ((finProdFinEquiv.symm (i z)).2 : ℕ) = _
    rw [finProdFinEquiv_symm_apply, Fin.coe_modNat]
    apply Nat.mod_eq_of_lt
    have h2 : diagShape ({none, some w} : Finset (Option J)) q (some z) = 1 := by
      simp [mshape, diagShape, hzw]
    exact lt_of_lt_of_eq (i z).2 (by simp only [mshape, h2, one_mul])
  have hw : (mergeIdx z _ i (some w) : ℕ) = (i w : ℕ) := by
    show ((finProdFinEquiv.symm (i w)).1 : ℕ) = _
    rw [finProdFinEquiv_symm_apply, Fin.coe_divNat]
    have h2 : diagShape ({z} : Finset J) (diagShape ({none, some w} : Finset (Option J)) q none) w
        = 1 := by simp [diagShape, Ne.symm hzw]
    exact (congrArg (fun d => (i w : ℕ) / d) h2).trans (Nat.div_one _)
  have e1 : (∀ u ∈ ({none, some w} : Finset (Option J)), ∀ v ∈ ({none, some w} : Finset (Option J)),
      ((mergeIdx z _ i u : Fin _) : ℕ) = (mergeIdx z _ i v : ℕ)) ↔ (i z : ℕ) = (i w : ℕ) := by
    rw [pair_cond_iff none (some w) (fun u => ((mergeIdx z _ i u : Fin _) : ℕ)), hz, hw]
  have e2 : (∀ u ∈ ({z, w} : Finset J), ∀ v ∈ ({z, w} : Finset J),
      ((finCongr (mshape_diag_other hzw q u) (i u) : Fin _) : ℕ) =
        ((finCongr (mshape_diag_other hzw q v) (i v) : Fin _) : ℕ)) ↔ (i z : ℕ) = (i w : ℕ) := by
    rw [pair_cond_iff z w (fun u => ((finCongr (mshape_diag_other hzw q u) (i u) : Fin _) : ℕ))]
    simp
  simp only [merge, diag]
  by_cases h : (i z : ℕ) = (i w : ℕ)
  · rw [if_pos (e1.mpr h), if_pos (e2.mpr h)]
  · rw [if_neg (mt e1.mp h), if_neg (mt e2.mp h)]

/-- 新しい者と他の当事者 `w` の線は、合流すると `z` と `w` の線。 -/
theorem F_merge_diag_other (P : SpectralPoint K J) {z w : J} (hzw : z ≠ w) (q : ℕ) :
    P.F (merge z (diag K ({none, some w} : Finset (Option J)) q)) =
      P.F (diag K ({z, w} : Finset J) q) :=
  F_eq_of_equiv' P _ _ (fun j => finCongr (mshape_diag_other hzw q j)) (merge_diag_other_apply hzw q)

theorem d_comm' (P : SpectralPoint K J) (a b : J) : P.d a b = P.d b a := by
  unfold SpectralPoint.d wire
  rw [Finset.pair_comm]

theorem mergePoint_d_new_self (P : SpectralPoint K J) (x : J) :
    (mergePoint P x).d (some x) none = 0 := by
  show Real.logb 2 (P.F (merge x (diag K ({some x, none} : Finset (Option J)) 2))) = 0
  rw [F_merge_diag_self P x one_le_two, Real.logb_one]

theorem mergePoint_d_self_new (P : SpectralPoint K J) (x : J) :
    (mergePoint P x).d none (some x) = 0 := by
  show Real.logb 2 (P.F (merge x (diag K ({none, some x} : Finset (Option J)) 2))) = 0
  rw [Finset.pair_comm, F_merge_diag_self P x one_le_two, Real.logb_one]

theorem mergePoint_d_new_other (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    (mergePoint P x).d none (some y) = P.d x y := by
  show Real.logb 2 (P.F (merge x (diag K ({none, some y} : Finset (Option J)) 2))) =
    Real.logb 2 (P.F (diag K ({x, y} : Finset J) 2))
  rw [F_merge_diag_other P hxy 2]

theorem mergePoint_d_other_new (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    (mergePoint P x).d (some y) none = P.d x y := by
  show Real.logb 2 (P.F (merge x (diag K ({some y, none} : Finset (Option J)) 2))) =
    Real.logb 2 (P.F (diag K ({x, y} : Finset J) 2))
  rw [Finset.pair_comm, F_merge_diag_other P hxy 2]

/-- 原典 Theorem "Exact extension" (1)（prices.tex 293–295 行）の端点の場合：
`λ_a = t · d(a,b)`、`λ_b = (1 - t) · d(a,b)` と書いて `t = 0` または `t = 1`。
`0 < t < 1` は形式化していない（節の冒頭の備考）。 -/
theorem exact_extension_endpoint (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ}
    (ht : t = 0 ∨ t = 1) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y := by
  rcases ht with rfl | rfl
  · exact ⟨mergePoint P x, mergePoint_extends P x,
      by rw [mergePoint_d_new_self]; ring, by rw [mergePoint_d_new_other P hxy]; ring⟩
  · refine ⟨mergePoint P y, mergePoint_extends P y, ?_, ?_⟩
    · rw [mergePoint_d_other_new P (Ne.symm hxy), d_comm' P y x]; ring
    · rw [mergePoint_d_self_new]; ring

end MergeExtend


/-! ## 追記：Theorem "Exact extension" (1) の一般の場合（prices.tex 289–295 行、証明 313–392 行）

計画 PLAN_EXTENSION.md の E1–E12。
* 抽象側（E1–E4）：`exists_finite_gap`（コンパクト性で有限個の生成元と一様な幅 `δ`）、
  `exists_spectral_matching`（定理 A：生成元のモノイド `Γ`、値 `val`、目標 `f`、部分モノイド `B`
  に対し、仮定 H から目標値を同時に達成するスペクトル点が在る）。
* テンソル側（E5–E8）：`restricts_dsum_split`（直和の制限の分解）、`UpB`（上界、`x` か `y` への
  合流 `mergePoint` から）、`LowB`（下界、`wire_join` と全員の対角の埋め込みから）、`ext_hH`（仮定 H）。
* 組み立て（E9–E12）：`exact_extension`。

原典にない限定（備考）：新しい者の型を `Option J`（新しい者は `none`）に固定した。
計画との違い：定理 A の窓は計画 E3 の `8s/4s` ではなく天井関数で取った。計画の `T = 0` の場合分けは
仮定 `hz`（目標 0 なら値 0）で置き換えた。計画にない補題として `ι(diag univ L) ≤ diag univ L`
（`embed_diag_univ_restricts`）が要った。
-/

namespace Duality.StrassenPreorder

variable {R : Type*} [CommSemiring R] (P : StrassenPreorder R)

/-- 一致するスペクトル点が無ければ、有限個の生成元と一様な幅 `δ` で、どのスペクトル点もどれかの
生成元で目標から `1 + δ` 倍以上ずれる（`isCompact_specSet` による）。 -/
theorem exists_finite_gap {Γ : Type*} (val : Γ → R) (f : Γ → ℝ) (hf0 : ∀ γ, 0 ≤ f γ)
    (hz : ∀ γ, f γ = 0 → val γ = 0)
    (hne : ∀ φ ∈ P.spectralPoints, ∃ γ, φ (val γ) ≠ f γ) :
    ∃ (t : Finset Γ) (δ : ℝ), 0 < δ ∧ (∀ γ ∈ t, 0 < f γ) ∧
      ∀ φ ∈ P.spectralPoints, ∃ γ ∈ t,
        (1 + δ) * f γ < φ (val γ) ∨ (1 + δ) * φ (val γ) < f γ := by
  classical
  let U : Γ × ℕ → Set (R → ℝ) := fun p =>
    {h | (1 + 1 / ((p.2 : ℝ) + 1)) * f p.1 < h (val p.1) ∨
      (1 + 1 / ((p.2 : ℝ) + 1)) * h (val p.1) < f p.1}
  have hU : ∀ p, IsOpen (U p) := fun p =>
    (isOpen_lt continuous_const (continuous_apply _)).union
      (isOpen_lt (continuous_const.mul (continuous_apply _)) continuous_const)
  have hcov : P.specSet ⊆ ⋃ p, U p := by
    intro h hh
    obtain ⟨φ, hφ, rfl⟩ := (P.mem_specSet_iff h).1 hh
    obtain ⟨γ, hγ⟩ := hne φ hφ
    have h0 := P.spectralPoints_nonneg hφ (val γ)
    rcases lt_or_gt_of_ne hγ with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt
        (show 0 < (f γ - φ (val γ)) / (φ (val γ) + 1) from div_pos (by linarith) (by linarith))
      refine Set.mem_iUnion.2 ⟨(γ, k), Or.inr ?_⟩
      show (1 + 1 / ((k : ℝ) + 1)) * φ (val γ) < f γ
      have h1 : 1 / ((k : ℝ) + 1) * φ (val γ) ≤
          (f γ - φ (val γ)) / (φ (val γ) + 1) * φ (val γ) :=
        mul_le_mul_of_nonneg_right hk.le h0
      have h2 : (f γ - φ (val γ)) / (φ (val γ) + 1) * φ (val γ) < f γ - φ (val γ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
    · have hfpos : 0 < f γ := by
        rcases (hf0 γ).lt_or_eq with h | h
        · exact h
        · exfalso
          rw [hz γ h.symm, map_zero, ← h] at hgt
          exact lt_irrefl _ hgt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hgt) hfpos)
      refine Set.mem_iUnion.2 ⟨(γ, k), Or.inl ?_⟩
      show (1 + 1 / ((k : ℝ) + 1)) * f γ < φ (val γ)
      rw [lt_div_iff₀ hfpos] at hk
      nlinarith
  obtain ⟨t, ht⟩ := P.isCompact_specSet.elim_finite_subcover U hU hcov
  refine ⟨(t.image Prod.fst).filter (fun γ => 0 < f γ), 1 / (((t.sup Prod.snd : ℕ) : ℝ) + 1),
    by positivity, fun γ hγ => (Finset.mem_filter.1 hγ).2, ?_⟩
  intro φ hφ
  have hmem : (φ : R → ℝ) ∈ P.specSet := (P.mem_specSet_iff _).2 ⟨φ, hφ, rfl⟩
  obtain ⟨p, hp, hpU⟩ := Set.mem_iUnion₂.1 (ht hmem)
  have hk : 1 / (((t.sup Prod.snd : ℕ) : ℝ) + 1) ≤ 1 / ((p.2 : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : p.2 ≤ t.sup Prod.snd := Finset.le_sup (f := Prod.snd) hp
    exact_mod_cast Nat.add_le_add_right this 1
  have h0 := P.spectralPoints_nonneg hφ (val p.1)
  simp only [U, Set.mem_setOf_eq] at hpU
  have hfpos : 0 < f p.1 := by
    rcases (hf0 p.1).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [hz p.1 h.symm, map_zero, ← h] at hpU
      rcases hpU with h1 | h1 <;> simp at h1
  refine ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hp, hfpos⟩, ?_⟩
  rcases hpU with h1 | h1
  · left; nlinarith [mul_le_mul_of_nonneg_right hk hfpos.le]
  · right; nlinarith [mul_le_mul_of_nonneg_right hk h0]

/-- 定理 A（計画 §1.3）：仮定 H（`B` の元 `γ` について、`L·val γ` が `val` の像の和に漸近的に
制限されるなら、目標値でも同じ不等式）の下で、すべての生成元で目標値を取るスペクトル点が在る。 -/
theorem exists_spectral_matching {Γ : Type*} [CommMonoid Γ] (val : Γ →* R) (f : Γ →* ℝ)
    (B : Submonoid Γ) (hf0 : ∀ γ, 0 ≤ f γ) (hz : ∀ γ, f γ = 0 → val γ = 0)
    (hcof : ∀ γ, ∃ γ', 0 < f γ' ∧ γ * γ' ∈ B)
    (hH : ∀ γ ∈ B, ∀ (L : ℕ) (m : MonoidAlgebra ℕ Γ),
      P.AsympLe ((L : R) * val γ) (MonoidAlgebra.lift ℕ R Γ val m) →
        (L : ℝ) * f γ ≤ MonoidAlgebra.lift ℕ ℝ Γ f m) :
    ∃ φ ∈ P.spectralPoints, ∀ γ, φ (val γ) = f γ := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨t, δ, hδ, htpos, hgap⟩ := P.exists_finite_gap val f hf0 hz hne
  obtain ⟨γ', hγ'pos, hγ'B⟩ := hcof (∏ g ∈ t, g)
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (4 * (t.card : ℝ) + 1) (by linarith : (1 : ℝ) < 1 + δ)
  set q : ℝ := (1 + δ) ^ e with hq
  have hq0 : 0 < q := by positivity
  set M : Γ := ((∏ g ∈ t, g) * γ') ^ e with hM
  have hMB : M ∈ B := B.pow_mem hγ'B e
  set Mp : Γ → Γ := fun g => M * g ^ e with hMp
  set Mm : Γ → Γ := fun g => ((∏ g' ∈ t.erase g, g') * γ') ^ e with hMm
  have hMm1 : ∀ g ∈ t, Mm g * g ^ e = M := by
    intro g hg
    simp only [hMm, hM, ← mul_pow]
    congr 1
    rw [mul_right_comm, Finset.prod_erase_mul _ _ hg]
  have hfM : 0 < f M := by
    rw [hM, map_pow, map_mul, map_prod]
    exact pow_pos (mul_pos (Finset.prod_pos htpos) hγ'pos) e
  have hfMp : ∀ g ∈ t, 0 < f (Mp g) := fun g hg => by
    simp only [hMp, map_mul, map_pow]; exact mul_pos hfM (pow_pos (htpos g hg) e)
  have hfMm : ∀ g ∈ t, 0 < f (Mm g) := fun g hg => by
    simp only [hMm, map_mul, map_pow, map_prod]
    exact pow_pos (mul_pos (Finset.prod_pos fun g' hg' => htpos g' (Finset.mem_of_mem_erase hg'))
      hγ'pos) e
  set S : ℝ := ∑ g ∈ t, (f (Mp g) + f (Mm g)) with hS
  set L : ℕ := ⌈2 * S / f M⌉₊ + 1 with hL
  have hLgt : 2 * S < L * f M := by
    have h1 : 2 * S / f M < L := by
      rw [hL]; push_cast; exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
    rwa [div_lt_iff₀ hfM] at h1
  set cc : Γ → ℕ := fun v => ⌈(L : ℝ) * f M / (q * f v)⌉₊ with hcc
  -- 片側：φ の不等式
  have hkey : ∀ v, 0 < f v → ∀ φ ∈ P.spectralPoints,
      φ (val M) * q * f v ≤ φ (val v) * f M → (L : ℝ) * φ (val M) ≤ cc v * φ (val v) := by
    intro v hv φ hφ h
    have h0 := P.spectralPoints_nonneg hφ (val v)
    have hc : (L : ℝ) * f M / (q * f v) ≤ cc v := Nat.le_ceil _
    calc (L : ℝ) * φ (val M) ≤ (L : ℝ) * f M / (q * f v) * φ (val v) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hq0 hv)]
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left h hL0]
      _ ≤ cc v * φ (val v) := mul_le_mul_of_nonneg_right hc h0
  -- f の側
  have hfside : ∀ v, 0 < f v → (cc v : ℝ) * f v ≤ (L : ℝ) * f M / q + f v := by
    intro v hv
    have hc : (cc v : ℝ) < (L : ℝ) * f M / (q * f v) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    calc (cc v : ℝ) * f v ≤ ((L : ℝ) * f M / (q * f v) + 1) * f v :=
          mul_le_mul_of_nonneg_right hc.le hv.le
      _ = (L : ℝ) * f M / q + f v := by
          rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hv.ne']
  set m : MonoidAlgebra ℕ Γ := ∑ g ∈ t, (MonoidAlgebra.single (Mp g) (cc (Mp g)) +
    MonoidAlgebra.single (Mm g) (cc (Mm g))) with hm
  have hliftR : MonoidAlgebra.lift ℕ R Γ val m =
      ∑ g ∈ t, (cc (Mp g) • val (Mp g) + cc (Mm g) • val (Mm g)) := by
    simp [hm, map_sum, MonoidAlgebra.lift_single]
  have hliftF : MonoidAlgebra.lift ℕ ℝ Γ f m =
      ∑ g ∈ t, (cc (Mp g) • f (Mp g) + cc (Mm g) • f (Mm g)) := by
    simp [hm, map_sum, MonoidAlgebra.lift_single]
  have hasymp : P.AsympLe ((L : R) * val M) (MonoidAlgebra.lift ℕ R Γ val m) := by
    rw [P.asympLe_iff]
    intro φ hφ
    rw [hliftR, map_sum, map_mul, map_natCast]
    simp only [map_add, nsmul_eq_mul, map_mul, map_natCast]
    have hnn : ∀ g ∈ t, 0 ≤ (cc (Mp g) : ℝ) * φ (val (Mp g)) + (cc (Mm g) : ℝ) * φ (val (Mm g)) :=
      fun g _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (P.spectralPoints_nonneg hφ _))
        (mul_nonneg (Nat.cast_nonneg _) (P.spectralPoints_nonneg hφ _))
    obtain ⟨g, hg, hcase⟩ := hgap φ hφ
    refine _root_.le_trans ?_ (Finset.single_le_sum hnn hg)
    have hφg := P.spectralPoints_nonneg hφ (val g)
    have hφM := P.spectralPoints_nonneg hφ (val M)
    have hfg := htpos g hg
    rcases hcase with h | h
    · have hpow : q * f g ^ e ≤ φ (val g) ^ e := by
        rw [hq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h.le e
      have hk := hkey (Mp g) (hfMp g hg) φ hφ (by
        simp only [hMp, map_mul, map_pow]
        nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hφM hfM.le)])
      linarith [mul_nonneg (Nat.cast_nonneg (cc (Mm g))) (P.spectralPoints_nonneg hφ (val (Mm g)))]
    · have hpow : q * φ (val g) ^ e ≤ f g ^ e := by
        rw [hq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h.le e
      have hMeq : φ (val M) = φ (val (Mm g)) * φ (val g) ^ e := by
        rw [← hMm1 g hg]; simp only [map_mul, map_pow]
      have hfeq : f M = f (Mm g) * f g ^ e := by
        rw [← hMm1 g hg]; simp only [map_mul, map_pow]
      have hφMm := P.spectralPoints_nonneg hφ (val (Mm g))
      have hk := hkey (Mm g) (hfMm g hg) φ hφ (by
        rw [hMeq, hfeq]
        nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hφMm (hfMm g hg).le)])
      linarith [mul_nonneg (Nat.cast_nonneg (cc (Mp g))) (P.spectralPoints_nonneg hφ (val (Mp g)))]
  have h1 := hH M hMB L m hasymp
  rw [hliftF] at h1
  simp only [nsmul_eq_mul] at h1
  have h2 : ∑ g ∈ t, ((cc (Mp g) : ℝ) * f (Mp g) + (cc (Mm g) : ℝ) * f (Mm g)) ≤
      ∑ g ∈ t, (2 * ((L : ℝ) * f M / q) + (f (Mp g) + f (Mm g))) :=
    Finset.sum_le_sum fun g hg => by
      have := hfside (Mp g) (hfMp g hg)
      have := hfside (Mm g) (hfMm g hg)
      linarith
  rw [Finset.sum_add_distrib (s := t) (f := fun _ => 2 * ((L : ℝ) * f M / q)), Finset.sum_const, nsmul_eq_mul, ← hS] at h2
  have h3 : (t.card : ℝ) * (2 * ((L : ℝ) * f M / q)) ≤ (L : ℝ) * f M / 2 := by
    have e1 : (t.card : ℝ) * (2 * ((L : ℝ) * f M / q)) = 2 * t.card * ((L : ℝ) * f M) / q := by
      ring
    rw [e1, div_le_div_iff₀ hq0 two_pos]
    have hLM : 0 ≤ (L : ℝ) * f M := mul_nonneg (Nat.cast_nonneg _) hfM.le
    nlinarith [mul_le_mul_of_nonneg_left he.le hLM]
  linarith

end Duality.StrassenPreorder


section ExactExtension

open Duality Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-! ### 新規：直和の制限の分解・`ι` の逆向き・対角の埋め込み -/

/-- 直和の制限は、各成分の制限の和に分かれる（計画 E6）。 -/
theorem restricts_dsum_split [Nonempty J] {n' n m : J → ℕ} {Z : Tensor K n'} {X₁ : Tensor K n}
    {X₂ : Tensor K m} (h : Restricts Z (dsum X₁ X₂)) :
    ∃ Z₁ Z₂ : Tensor K n', Z = Z₁ + Z₂ ∧ Restricts Z₁ X₁ ∧ Restricts Z₂ X₂ := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun i' => ∑ k, (∏ j, A j (i' j) (Fin.castAdd (m j) (k j))) * X₁ k,
    fun i' => ∑ k, (∏ j, A j (i' j) (Fin.natAdd (n j) (k j))) * X₂ k, ?_,
    ⟨fun j x k => A j x (Fin.castAdd (m j) k), fun _ => rfl⟩,
    ⟨fun j x k => A j x (Fin.natAdd (n j) k), fun _ => rfl⟩⟩
  funext i'
  rw [hA, dsum_eq_pad]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_padL X₁ _) (sum_padR X₂ _)

/-- `ι` の逆向き（新しい者の脚は `Fin 1` なので添字を戻すだけ）。 -/
def unembed {n : J → ℕ} (Z : Tensor K (extShape n)) : Tensor K n := fun i => Z ((optEquiv n).symm i)

theorem embed_unembed {n : J → ℕ} (Z : Tensor K (extShape n)) : embed (unembed Z) = Z := by
  funext i
  show Z ((optEquiv n).symm (optEquiv n i)) = Z i
  rw [Equiv.symm_apply_apply]

theorem unembed_embed {n : J → ℕ} (Y : Tensor K n) : unembed (embed Y) = Y := rfl

theorem unembed_add {n : J → ℕ} (Z₁ Z₂ : Tensor K (extShape n)) :
    unembed (Z₁ + Z₂) = unembed Z₁ + unembed Z₂ := rfl

/-- 全員の対角は `ι` の下で全員（新しい者を含む）の対角の制限。 -/
theorem embed_diag_univ_restricts [Nonempty J] (L : ℕ) :
    Restricts (embed (diag K (univ : Finset J) L)) (diag K (univ : Finset (Option J)) L) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hsh : ∀ j, extShape (diagShape (univ : Finset J) L) (some j) =
      diagShape (univ : Finset (Option J)) L (some j) := fun j => by simp [extShape, diagShape]
  refine ⟨fun o => match o with
    | none => fun _ _ => 1
    | some j => fun a b => if b = Fin.cast (hsh j) a then 1 else 0, fun i' => ?_⟩
  rw [contract_of_sum (diag K (univ : Finset (Option J)) L) (range L)
    (fun s j k => dker (K := K) (univ : Finset (Option J)) s j k)
    (diag_eq_sum ⟨none, mem_univ _⟩ le_rfl)]
  simp only [embed]
  rw [diag_eq_sum ⟨j₀, mem_univ _⟩ le_rfl]
  refine sum_congr rfl fun s hs => ?_
  have hsL := mem_range.1 hs
  rw [Fintype.prod_option]
  have h1 : ∑ k : Fin (diagShape (univ : Finset (Option J)) L none),
      dker (K := K) (univ : Finset (Option J)) s none k = 1 := by
    have hs' : s < diagShape (univ : Finset (Option J)) L none := by simp [diagShape]; omega
    rw [Fintype.sum_eq_single ⟨s, hs'⟩]
    · simp [dker]
    · intro k hk
      have : (k : ℕ) ≠ s := fun h => hk (Fin.ext h)
      simp [dker, this]
  simp only [one_mul, h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Fintype.prod_congr _ _ fun j => ?_
  simp [dker]

section Ops

variable [Nontrivial J]

/-- `ι` を類の上の乗法的な写像にしたもの（積と単位は保つ。直和は保たない）。 -/
noncomputable def embedHom : TClass K J →* TClass K (Option J) where
  toFun := Quotient.map (fun a : Idx K J => (⟨_, embed a.2⟩ : Idx K (Option J)))
    (fun _ _ h => ⟨Restricts.embed h.1, Restricts.embed h.2⟩)
  map_one' := mk_eq_of embed_unit_restricts unit_embed_restricts
  map_mul' a b := Quotient.inductionOn₂ a b fun a b =>
    mk_eq_of (embed_tprod_restricts a.2 b.2) (tprod_embed_restricts a.2 b.2)

theorem embedHom_mk {n : J → ℕ} (T : Tensor K n) :
    (embedHom (tmk T : TClass K J)) = tmk (embed T) := rfl

variable (K) in
/-- 生成元の値（原典の生成元：古いテンソルの `ι`、新しい線 `x—p`、`p—y`）。 -/
noncomputable def extVal (x y : J) :
    TClass K J × Multiplicative ℕ × Multiplicative ℕ →* TClass K (Option J) where
  toFun γ := embedHom γ.1 * tmk (wire K (some x) none 2) ^ (Multiplicative.toAdd γ.2.1) *
    tmk (wire K none (some y) 2) ^ (Multiplicative.toAdd γ.2.2)
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, pow_add]
    ring

/-- 目標値（`D = P(wire x y 2)`、新しい線の値は `D^t` と `D^(1-t)`）。 -/
noncomputable def extF (P : SpectralPoint K J) (x y : J) (t : ℝ) :
    TClass K J × Multiplicative ℕ × Multiplicative ℕ →* ℝ where
  toFun γ := P.toHom γ.1 * (P.F (wire K x y 2) ^ t) ^ (Multiplicative.toAdd γ.2.1) *
    (P.F (wire K x y 2) ^ (1 - t)) ^ (Multiplicative.toAdd γ.2.2)
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, pow_add]
    ring

theorem extVal_apply (x y : J) (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) :
    extVal K x y γ = embedHom γ.1 * tmk (wire K (some x) none 2) ^ (Multiplicative.toAdd γ.2.1) *
      tmk (wire K none (some y) 2) ^ (Multiplicative.toAdd γ.2.2) := rfl

theorem extF_apply (P : SpectralPoint K J) (x y : J) (t : ℝ)
    (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) :
    extF P x y t γ = P.toHom γ.1 * (P.F (wire K x y 2) ^ t) ^ (Multiplicative.toAdd γ.2.1) *
      (P.F (wire K x y 2) ^ (1 - t)) ^ (Multiplicative.toAdd γ.2.2) := rfl

/-- 線の数が等しい生成元の部分モノイド（原典の `M`、`x—p` と `p—y` が同数）。 -/
def balanced : Submonoid (TClass K J × Multiplicative ℕ × Multiplicative ℕ) where
  carrier := {γ | γ.2.1 = γ.2.2}
  mul_mem' {a b} ha hb := by
    show a.2.1 * b.2.1 = a.2.2 * b.2.2
    rw [show a.2.1 = a.2.2 from ha, show b.2.1 = b.2.2 from hb]
  one_mem' := rfl

theorem rpow_split {D : ℝ} (hD : 1 ≤ D) (t : ℝ) (u v : ℕ) :
    (D ^ t) ^ u * (D ^ (1 - t)) ^ v = D ^ (t * u + (1 - t) * v) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]

/-! ### 上界：`ι Y ≤ a` なら `P(Y) ≤ c` -/

/-- `ι Y` が `a` の制限なら `P(Y) ≤ c`。 -/
def UpB (P : SpectralPoint K J) (a : TClass K (Option J)) (c : ℝ) : Prop :=
  ∀ (n : J → ℕ) (Y : Tensor K n), TLe (tmk (embed Y)) a → P.F Y ≤ c

theorem upB_of_extends {P : SpectralPoint K J} {Q : SpectralPoint K (Option J)} (hQ : Extends Q P)
    (a : TClass K (Option J)) : UpB P a (Q.toHom a) := fun _ Y h => by
  rw [← hQ Y]; exact Q.toHom_mono h

theorem UpB.mono {P : SpectralPoint K J} {a : TClass K (Option J)} {c d : ℝ} (h : UpB P a c)
    (hcd : c ≤ d) : UpB P a d := fun n Y hY => (h n Y hY).trans hcd

theorem UpB.add {P : SpectralPoint K J} {a b : TClass K (Option J)} {c d : ℝ} (ha : UpB P a c)
    (hb : UpB P b d) : UpB P (a + b) (c + d) := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      intro n Y h
      have h' : Restricts (embed Y) (dsum a.2 b.2) := h
      obtain ⟨Z₁, Z₂, hZ, h₁, h₂⟩ := restricts_dsum_split h'
      have hY : Y = unembed Z₁ + unembed Z₂ := by rw [← unembed_add, ← hZ]; rfl
      rw [hY]
      refine (P.F_add_le _ _).trans (add_le_add (ha n _ ?_) (hb n _ ?_))
      · show Restricts (embed (unembed Z₁)) a.2
        rw [embed_unembed]; exact h₁
      · show Restricts (embed (unembed Z₂)) b.2
        rw [embed_unembed]; exact h₂

theorem upB_zero (P : SpectralPoint K J) : UpB P 0 0 := by
  obtain ⟨x⟩ := P.nonempty_J
  have h := upB_of_extends (mergePoint_extends P x) 0
  rwa [map_zero] at h

theorem UpB.nsmul {P : SpectralPoint K J} {a : TClass K (Option J)} {c : ℝ} (h : UpB P a c)
    (k : ℕ) : UpB P (k • a) (k • c) := by
  induction k with
  | zero => rw [zero_smul, zero_smul]; exact upB_zero P
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem toHom_embedHom {P : SpectralPoint K J} {Q : SpectralPoint K (Option J)} (hQ : Extends Q P)
    (g : TClass K J) : Q.toHom (embedHom g) = P.toHom g := by
  induction g using Quotient.inductionOn with
  | h a => exact hQ a.2

/-- 生成元ごとの上界（計画 §1.3 補題 U：`x` か `y` への合流のどちらか）。 -/
theorem upB_val (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) :
    UpB P (extVal K x y γ) (extF P x y t γ) := by
  set D := P.F (wire K x y 2) with hD
  have hD1 : 1 ≤ D := P.F_wire_ge_one x y one_le_two
  have hA0 : 0 ≤ P.toHom γ.1 := (strassen K J).spectralPoints_nonneg P.toHom_mem _
  have hf : extF P x y t γ = P.toHom γ.1 *
      D ^ (t * (Multiplicative.toAdd γ.2.1 : ℕ) + (1 - t) * (Multiplicative.toAdd γ.2.2 : ℕ)) := by
    rw [extF_apply, ← hD]
    rw [mul_assoc, rpow_split hD1]
  set u : ℕ := Multiplicative.toAdd γ.2.1
  set v : ℕ := Multiplicative.toAdd γ.2.2
  rw [hf]
  by_cases huv : u ≤ v
  · -- `y` に合流：`x—p` が `D`、`p—y` が 1
    have h := upB_of_extends (mergePoint_extends P y) (extVal K x y γ)
    have e1 : (mergePoint P y).toHom (tmk (wire K (some x) none 2)) = D := by
      show P.F (merge y (diag K ({some x, none} : Finset (Option J)) 2)) = D
      rw [Finset.pair_comm, F_merge_diag_other P (Ne.symm hxy) 2, hD]
      unfold wire; rw [Finset.pair_comm]
    have e2 : (mergePoint P y).toHom (tmk (wire K none (some y) 2)) = 1 := by
      show P.F (merge y (diag K ({none, some y} : Finset (Option J)) 2)) = 1
      rw [Finset.pair_comm, F_merge_diag_self P y one_le_two]
    have e3 : (mergePoint P y).toHom (extVal K x y γ) = P.toHom γ.1 * D ^ u := by
      rw [extVal_apply]
      rw [map_mul, map_mul, map_pow, map_pow, e1, e2, one_pow, mul_one,
        toHom_embedHom (mergePoint_extends P y)]
    rw [e3] at h
    refine h.mono (mul_le_mul_of_nonneg_left ?_ hA0)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    nlinarith
  · -- `x` に合流：`x—p` が 1、`p—y` が `D`
    have h := upB_of_extends (mergePoint_extends P x) (extVal K x y γ)
    have e1 : (mergePoint P x).toHom (tmk (wire K (some x) none 2)) = 1 := by
      show P.F (merge x (diag K ({some x, none} : Finset (Option J)) 2)) = 1
      rw [F_merge_diag_self P x one_le_two]
    have e2 : (mergePoint P x).toHom (tmk (wire K none (some y) 2)) = D := by
      show P.F (merge x (diag K ({none, some y} : Finset (Option J)) 2)) = D
      rw [F_merge_diag_other P hxy 2, hD]; rfl
    have e3 : (mergePoint P x).toHom (extVal K x y γ) = P.toHom γ.1 * D ^ v := by
      rw [extVal_apply]
      rw [map_mul, map_mul, map_pow, map_pow, e1, e2, one_pow, mul_one,
        toHom_embedHom (mergePoint_extends P x)]
    rw [e3] at h
    refine h.mono (mul_le_mul_of_nonneg_left ?_ hA0)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
    have : (v : ℝ) ≤ u := by exact_mod_cast (le_of_not_ge huv)
    nlinarith

theorem upB_lift (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (m : MonoidAlgebra ℕ (TClass K J × Multiplicative ℕ × Multiplicative ℕ)) :
    UpB P (MonoidAlgebra.lift ℕ _ _ (extVal K x y) m) (MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m) := by
  induction m using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]; exact upB_zero P
  | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
  | single g k =>
    rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
    exact (upB_val P hxy ht0 ht1 g).nsmul k

/-! ### 下界：`ι Y ≤ a` かつ `c ≤ P(Y)` となる `Y` が在る -/

def LowB (P : SpectralPoint K J) (a : TClass K (Option J)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ (n : J → ℕ) (Y : Tensor K n), TLe (tmk (embed Y)) a ∧ c ≤ P.F Y

theorem LowB.mul {P : SpectralPoint K J} {a b : TClass K (Option J)} {c d : ℝ} (ha : LowB P a c)
    (hb : LowB P b d) : LowB P (a * b) (c * d) := by
  obtain ⟨hc, n, Y, hY, hcY⟩ := ha
  obtain ⟨hd, m, Z, hZ, hdZ⟩ := hb
  refine ⟨mul_nonneg hc hd, _, tprod Y Z, ?_, ?_⟩
  · refine tle_trans (show TLe (tmk (embed (tprod Y Z))) (tmk (embed Y) * tmk (embed Z)) from
      embed_tprod_restricts Y Z) ?_
    refine tle_trans (tle_mul_right _ hY) ?_
    rw [mul_comm a, mul_comm a]
    exact tle_mul_right _ hZ
  · rw [P.mul]; exact mul_le_mul hcY hdZ hd (P.nonneg Y)

theorem lowB_one (P : SpectralPoint K J) : LowB P 1 1 :=
  ⟨zero_le_one, _, unitT K, embed_unit_restricts, P.unit.ge⟩

theorem LowB.pow {P : SpectralPoint K J} {a : TClass K (Option J)} {c : ℝ} (h : LowB P a c)
    (N : ℕ) : LowB P (a ^ N) (c ^ N) := by
  induction N with
  | zero => rw [pow_zero, pow_zero]; exact lowB_one P
  | succ N ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem lowB_embed (P : SpectralPoint K J) (g : TClass K J) : LowB P (embedHom g) (P.toHom g) := by
  induction g using Quotient.inductionOn with
  | h a => exact ⟨P.nonneg _, _, a.2, tle_refl _, le_rfl⟩

theorem lowB_wire (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    LowB P (tmk (wire K (some x) none 2) * tmk (wire K none (some y) 2)) (P.F (wire K x y 2)) :=
  ⟨P.nonneg _, _, wire K x y 2, restricts_trans (embed_wire_restricts x y 2)
    (wire_join (Option.some_ne_none x) (Option.some_ne_none y).symm
      (fun h => hxy (Option.some_injective _ h)) 2), le_rfl⟩

theorem lowB_nat (P : SpectralPoint K J) (L : ℕ) : LowB P ((L : ℕ) : TClass K (Option J)) L := by
  refine ⟨Nat.cast_nonneg _, _, diag K (univ : Finset J) L, ?_, ?_⟩
  · rw [natCast_eq_diag]; exact embed_diag_univ_restricts L
  · rw [← P.toHom_mk, ← natCast_eq_diag, map_natCast]

theorem lowB_val (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) (t : ℝ)
    (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) (hγ : γ ∈ balanced) :
    LowB P (extVal K x y γ) (extF P x y t γ) := by
  have hγ' : γ.2.1 = γ.2.2 := hγ
  set D := P.F (wire K x y 2) with hD
  have hD1 : 1 ≤ D := P.F_wire_ge_one x y one_le_two
  have hv : extVal K x y γ = embedHom γ.1 *
      (tmk (wire K (some x) none 2) * tmk (wire K none (some y) 2)) ^
        (Multiplicative.toAdd γ.2.1) := by
    rw [extVal_apply]
    rw [hγ', mul_pow, mul_assoc]
  have hf : extF P x y t γ = P.toHom γ.1 * D ^ (Multiplicative.toAdd γ.2.1) := by
    rw [extF_apply, ← hD]
    rw [mul_assoc, rpow_split hD1, hγ', ← Real.rpow_natCast]
    congr 2; ring
  rw [hv, hf]
  exact (lowB_embed P γ.1).mul ((lowB_wire P hxy).pow _)

theorem lift_extF_nonneg (P : SpectralPoint K J) (x y : J) (t : ℝ)
    (m : MonoidAlgebra ℕ (TClass K J × Multiplicative ℕ × Multiplicative ℕ)) :
    0 ≤ MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m := by
  have hf0 : ∀ γ, 0 ≤ extF P x y t γ := fun γ => by
    have hD1 : 1 ≤ P.F (wire K x y 2) := P.F_wire_ge_one x y one_le_two
    show 0 ≤ P.toHom γ.1 * _ * _
    have := (strassen K J).spectralPoints_nonneg P.toHom_mem γ.1
    positivity
  induction m using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add]; exact add_nonneg ha hb
  | single g k => rw [MonoidAlgebra.lift_single]; exact nsmul_nonneg (hf0 g) k

/-- 計画 §1.3 の仮定 H（下界と上界から、生成元の漸近比較が目標値の比較を与える）。 -/
theorem ext_hH (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ) (hγ : γ ∈ balanced)
    (L : ℕ) (m : MonoidAlgebra ℕ (TClass K J × Multiplicative ℕ × Multiplicative ℕ))
    (h : (strassen K (Option J)).AsympLe ((L : TClass K (Option J)) * extVal K x y γ)
      (MonoidAlgebra.lift ℕ _ _ (extVal K x y) m)) :
    (L : ℝ) * extF P x y t γ ≤ MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m := by
  obtain ⟨xs, hxs, hle⟩ := h
  have hlow := (lowB_nat P L).mul (lowB_val P hxy t γ hγ)
  have h0 := lift_extF_nonneg P x y t m
  apply le_of_pow_le_subexp h0
  intro ε hε
  obtain ⟨C, hC⟩ := hxs ε hε
  refine ⟨C, fun N => ?_⟩
  obtain ⟨-, n, Y, hY, hcY⟩ := hlow.pow N
  have hT : TLe (tmk (embed Y)) (MonoidAlgebra.lift ℕ _ _ (extVal K x y)
      (((xs N : ℕ) : MonoidAlgebra ℕ (TClass K J × Multiplicative ℕ × Multiplicative ℕ)) * m ^ N)) := by
    rw [map_mul, map_pow, map_natCast]; exact tle_trans hY (hle N)
  have hU := upB_lift P hxy ht0 ht1 _ n Y hT
  rw [map_mul, map_pow, map_natCast] at hU
  calc ((L : ℝ) * extF P x y t γ) ^ N ≤ P.F Y := hcY
    _ ≤ (xs N : ℝ) * (MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m) ^ N := hU
    _ ≤ C * (1 + ε) ^ N * (MonoidAlgebra.lift ℕ ℝ _ (extF P x y t) m) ^ N :=
      mul_le_mul_of_nonneg_right (hC N) (pow_nonneg h0 N)

end Ops

/-- 原典 Theorem "Exact extension" (1)（prices.tex 289–295 行）：`x ≠ y`、`0 ≤ t ≤ 1` に対し、
`P` の延長 `P'`（新しい者は `none`）で `d'(x, p) = t·d(x,y)`、`d'(p, y) = (1-t)·d(x,y)` となるもの。
原典 `λ_a = t·d(a,b)`、`λ_b = (1-t)·d(a,b)`（`λ ≥ 0`、`λ_a + λ_b = d(a,b)`）。
`d(x,y) = 0` のときも成り立つ（どの `t` でも両辺 0）。

原典にない限定（備考）：新しい者の型を `Option J`（新しい者は `none`）に固定した。 -/
theorem exact_extension (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y := by
  haveI : Nontrivial J := ⟨⟨x, y, hxy⟩⟩
  set D := P.F (wire K x y 2) with hD
  have hD1 : 1 ≤ D := P.F_wire_ge_one x y one_le_two
  have hDpos : 0 < D := by linarith
  have hA0 : ∀ g : TClass K J, 0 ≤ P.toHom g :=
    fun g => (strassen K J).spectralPoints_nonneg P.toHom_mem g
  have hf0 : ∀ γ, 0 ≤ extF P x y t γ := fun γ => by
    show 0 ≤ P.toHom γ.1 * _ * _
    have := hA0 γ.1
    positivity
  have hz : ∀ γ, extF P x y t γ = 0 → extVal K x y γ = 0 := by
    intro γ hγ
    have hγ' : P.toHom γ.1 * (D ^ t) ^ (Multiplicative.toAdd γ.2.1) *
        (D ^ (1 - t)) ^ (Multiplicative.toAdd γ.2.2) = 0 := hγ
    have hA : P.toHom γ.1 = 0 := by
      rcases mul_eq_zero.1 hγ' with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h (pow_ne_zero _ (Real.rpow_pos_of_pos hDpos _).ne')
      · exact absurd h (pow_ne_zero _ (Real.rpow_pos_of_pos hDpos _).ne')
    have hE : embedHom γ.1 = (0 : TClass K (Option J)) := by
      obtain ⟨g, u, v⟩ := γ
      induction g using Quotient.inductionOn with
      | h a =>
        show tmk (embed a.2) = 0
        refine mk_eq_zero_of _ fun i => ?_
        by_contra hne
        have h1 := P.mono _ _ (unit_restricts_of_ne a.2 _ hne)
        rw [P.unit] at h1
        have h2 : P.F a.2 = 0 := hA
        linarith
    rw [extVal_apply, hE, zero_mul, zero_mul]
  have hcof : ∀ γ : TClass K J × Multiplicative ℕ × Multiplicative ℕ,
      ∃ γ', 0 < extF P x y t γ' ∧ γ * γ' ∈ balanced := by
    intro γ
    refine ⟨(1, γ.2.2, γ.2.1), ?_, ?_⟩
    · rw [extF_apply, map_one, one_mul, ← hD]
      have := Real.rpow_pos_of_pos hDpos t
      have := Real.rpow_pos_of_pos hDpos (1 - t)
      positivity
    · show γ.2.1 * γ.2.2 = γ.2.2 * γ.2.1
      exact mul_comm _ _
  obtain ⟨φ, hφ, hφv⟩ := (strassen K (Option J)).exists_spectral_matching (extVal K x y)
    (extF P x y t) balanced hf0 hz hcof (fun γ hγ L m h => ext_hH P hxy ht0 ht1 γ hγ L m h)
  have hvT : ∀ {n : J → ℕ} (T : Tensor K n),
      extVal K x y (tmk T, 1, 1) = tmk (embed T) := fun T => by
    rw [extVal_apply]
    simp only [toAdd_one, pow_zero, mul_one]
    rfl
  have hfT : ∀ {n : J → ℕ} (T : Tensor K n), extF P x y t (tmk T, 1, 1) = P.F T := fun T => by
    rw [extF_apply]
    simp only [toAdd_one, pow_zero, mul_one]
    rfl
  have hva : extVal K x y (1, Multiplicative.ofAdd 1, 1) = tmk (wire K (some x) none 2) := by
    rw [extVal_apply]
    simp only [map_one, toAdd_ofAdd, toAdd_one, pow_one, pow_zero, one_mul, mul_one]
  have hfa : extF P x y t (1, Multiplicative.ofAdd 1, 1) = D ^ t := by
    rw [extF_apply, ← hD]
    simp only [map_one, toAdd_ofAdd, toAdd_one, pow_one, pow_zero, one_mul, mul_one]
  have hvb : extVal K x y (1, 1, Multiplicative.ofAdd 1) = tmk (wire K none (some y) 2) := by
    rw [extVal_apply]
    simp only [map_one, toAdd_ofAdd, toAdd_one, pow_one, pow_zero, one_mul, mul_one]
  have hfb : extF P x y t (1, 1, Multiplicative.ofAdd 1) = D ^ (1 - t) := by
    rw [extF_apply, ← hD]
    simp only [map_one, toAdd_ofAdd, toAdd_one, pow_one, pow_zero, one_mul, mul_one]
  refine ⟨ofHom φ hφ, fun T => ?_, ?_, ?_⟩
  · show φ (tmk (embed T)) = P.F T
    rw [← hvT, hφv, hfT]
  · show Real.logb 2 (φ (tmk (wire K (some x) none 2))) = t * Real.logb 2 D
    rw [← hva, hφv, hfa, Real.logb_rpow_eq_mul_logb_of_pos hDpos]
  · show Real.logb 2 (φ (tmk (wire K none (some y) 2))) = (1 - t) * Real.logb 2 D
    rw [← hvb, hφv, hfb, Real.logb_rpow_eq_mul_logb_of_pos hDpos]

end ExactExtension

end DIMENTION.SpectralCurvature

/-! # 第 3 部（新規）：測地的な延長

`exact_extension`（どの spectral point にも、`x, y` を比 `t` で分ける新しい者を足した延長が在る）と、
片端の凸性 `Extends.oneIndex_wire`・`busemann_wire`・`interval_point_unique` を合わせる。 -/

namespace DIMENTION.SpectralCurvature

section Geodesic

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- 測地的な延長：J 上の spectral point `P`、`x ≠ y`、`0 ≤ t ≤ 1` に対し、`x` と `y` を
`t : 1 - t` に分ける新しい者 `none` を足した延長 `P'` が在り、新しい者から古い者 `z` への
距離は凸：`d'(z, none) ≤ (1 - t)·d(z, x) + t·d(z, y)`。
原典にない限定：新しい者の型を `Option J`（新しい者は `none`）に固定。凸性は `z ≠ x`・`z ≠ y`
の者についてだけ述べる（`oneIndex_wire` の仮定「者が相異なる」による）。 -/
theorem geodesic_extension (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y ∧
      ∀ z : J, z ≠ x → z ≠ y → P'.d (some z) none ≤ (1 - t) * P.d z x + t * P.d z y := by
  obtain ⟨P', hext, h1, h2⟩ := exact_extension P hxy ht0 ht1
  exact ⟨P', hext, h1, h2, fun z hzx hzy => hext.oneIndex_wire hzx hzy hxy h1 h2⟩

/-- 中点の延長（`geodesic_extension` の `t = 1/2`）。原典にない限定は `geodesic_extension` と同じ。 -/
theorem midpoint_extension (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = P.d x y / 2 ∧ P'.d none (some y) = P.d x y / 2 ∧
      ∀ z : J, z ≠ x → z ≠ y → P'.d (some z) none ≤ (P.d z x + P.d z y) / 2 := by
  obtain ⟨P', h0, h1, h2, h3⟩ :=
    geodesic_extension P hxy (t := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨P', h0, by rw [h1]; ring, by rw [h2]; ring, fun z hzx hzy => ?_⟩
  have := h3 z hzx hzy
  linarith

/-- 延長を 2 回重ねられる：1 回目で `x, y` を比 `t` で分ける者 `none` を足し、2 回目で
`x', y'`（古い者）を同じ比 `t` で分ける者 `none` を足す。
原典にない限定：新しい者の型を `Option J`・`Option (Option J)` に固定。 -/
theorem exists_two_extensions (P : SpectralPoint K J) {x y x' y' : J} (hxy : x ≠ y)
    (hxy' : x' ≠ y') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ (P' : SpectralPoint K (Option J)) (P'' : SpectralPoint K (Option (Option J))),
      Extends P' P ∧ P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y ∧
      Extends P'' P' ∧ P''.d (some (some x')) none = t * P.d x' y' ∧
      P''.d none (some (some y')) = (1 - t) * P.d x' y' := by
  obtain ⟨P', e1, h1, h2⟩ := exact_extension P hxy ht0 ht1
  obtain ⟨P'', e2, h1', h2'⟩ :=
    exact_extension P' (x := some x') (y := some y') (by simpa using hxy') ht0 ht1
  rw [e1.d_some] at h1' h2'
  exact ⟨P', P'', e1, h1, h2, e2, h1', h2'⟩

/-- 一意性：延長を 2 回重ねた `Option (Option J)` の上で、`x, y` を同じ比 `t` で分ける
2 つの新しい者（1 回目の `some none` と 2 回目の `none`）の距離は 0。
一意性は同じ spectral point（ここでは `P''`）の中の 2 点についてだけ言える
（計画 PLAN_EXTENSION.md の「帰結の注意」）。
原典にない限定：新しい者の型を `Option J`・`Option (Option J)` に固定。 -/
theorem geodesic_extension_unique (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {P' : SpectralPoint K (Option J)} (hP' : Extends P' P)
    (h1 : P'.d (some x) none = t * P.d x y) (h2 : P'.d none (some y) = (1 - t) * P.d x y)
    {P'' : SpectralPoint K (Option (Option J))} (hP'' : Extends P'' P')
    (h1' : P''.d (some (some x)) none = t * P.d x y)
    (h2' : P''.d none (some (some y)) = (1 - t) * P.d x y) :
    P''.d (some none) none = 0 :=
  P''.interval_point_unique (A := some (some x)) (B := some (some y)) (C := some none)
    (C' := none) (by simpa using hxy) (by simp) (by simp) (by simp) (by simp) ht0 ht1
    (by simp only [hP''.d_some, hP'.d_some, h1]) (by simp only [hP''.d_some, hP'.d_some, h2])
    (by simp only [hP''.d_some, hP'.d_some, h1']) (by simp only [hP''.d_some, hP'.d_some, h2'])

/-- Busemann 型：延長を 2 回重ね、1 回目で `x, y` を、2 回目で `x', y'` を同じ比 `t` で分ける
者を足すと、足した 2 点の距離は `(1 - t)·d(x, x') + t·d(y, y')` 以下。
原典にない限定：新しい者の型を `Option J`・`Option (Option J)` に固定。 -/
theorem geodesic_extension_busemann (P : SpectralPoint K J) {x y x' y' : J} (hxy : x ≠ y)
    (hxy' : x' ≠ y') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {P' : SpectralPoint K (Option J)} (hP' : Extends P' P)
    (h1 : P'.d (some x) none = t * P.d x y) (h2 : P'.d none (some y) = (1 - t) * P.d x y)
    {P'' : SpectralPoint K (Option (Option J))} (hP'' : Extends P'' P')
    (h1' : P''.d (some (some x')) none = t * P.d x' y')
    (h2' : P''.d none (some (some y')) = (1 - t) * P.d x' y') :
    P''.d (some none) none ≤ (1 - t) * P.d x x' + t * P.d y y' := by
  have h := P''.busemann_wire (A := some (some x)) (B := some (some y)) (C := some none)
    (A' := some (some x')) (B' := some (some y')) (C' := none)
    (by simpa using hxy) (by simp) (by simp) (by simpa using hxy') (by simp) (by simp) ht0 ht1
    (by simp only [hP''.d_some, hP'.d_some, h1]) (by simp only [hP''.d_some, hP'.d_some, h2])
    (by simp only [hP''.d_some, hP'.d_some, h1']) (by simp only [hP''.d_some, hP'.d_some, h2'])
  simpa only [hP''.d_some, hP'.d_some] using h

/-- 切断ランクの点の距離は 0 か 1。 -/
theorem cutRankPoint_d_eq_zero_or_one (C : Finset J) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C)
    (a b : J) :
    (cutRankPoint K C hC hC').d a b = 0 ∨ (cutRankPoint K C hC hC').d a b = 1 := by
  show Real.logb 2 ((cutRank C (wire K a b 2) : ℕ) : ℝ) = 0 ∨
    Real.logb 2 ((cutRank C (wire K a b 2) : ℕ) : ℝ) = 1
  rw [cutRank_wire]
  split_ifs <;> simp

/-- 実体：有理数体の上、2 者 `Fin 2` の切断 `{0}` の切断ランクの点（`d(0, 1) = 1`）に
`midpoint_extension` を当てると、距離 `1/2` を持つ spectral point が得られる。
距離が 0 と 1 以外の値を取る spectral point が在る（切断ランクの点ではない：
`cutRankPoint_d_eq_zero_or_one`）。 -/
theorem exists_spectralPoint_half :
    ∃ P' : SpectralPoint ℚ (Option (Fin 2)),
      P'.d (some 0) none = 1 / 2 ∧ P'.d none (some 1) = 1 / 2 ∧
      ∀ (C : Finset (Option (Fin 2))) (hC : C.Nonempty) (hC' : ∃ j, j ∉ C),
        P' ≠ cutRankPoint ℚ C hC hC' := by
  have hd : (cutRankPoint ℚ ({0} : Finset (Fin 2)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 0 1 = 1 := by
    show Real.logb 2 ((cutRank _ (wire ℚ (0 : Fin 2) 1 2) : ℕ) : ℝ) = 1
    rw [cutRank_wire_sep (by simp) (by decide)]
    simp
  obtain ⟨P', -, h1, h2, -⟩ :=
    midpoint_extension (cutRankPoint ℚ ({0} : Finset (Fin 2)) ⟨0, by simp⟩ ⟨1, by decide⟩)
      (x := 0) (y := 1) (by decide)
  rw [hd] at h1 h2
  refine ⟨P', h1, h2, fun C hC hC' hP => ?_⟩
  rcases cutRankPoint_d_eq_zero_or_one (K := ℚ) C hC hC' (some 0) none with h | h <;>
    · rw [← hP, h1] at h; norm_num at h

end Geodesic

/-!
## A 層：限定なしの凸性・部分集合への正規化・一様な一意性（計画 PLAN_MIDPOINT.md の A1–A8）

* `exists_separated`（写し、元：CrossingFinal.lean）：者の複製。これで `busemann_wire`・
  `interval_point_unique`・`oneIndex_wire`・`d_triangle` から「者が互いに異なる」仮定を外す
  （`spectral_triangle`・`spectral_busemann`・`spectral_interval_unique`・`spectral_oneIndex`）。
* `comap`：者の型の同値 `J₁ ≃ J₂` による spectral point の引き戻し。
* `normalize`：`I ⊕ C` 上の spectral point から、外の者 `C` を次元 1 にして `I` 上の値
  `G(T) = Q.F(ι T)` を取り、`G^{1/e}`（`e = δ(I)`）で加法的にした `I` 上の spectral point
  （原典 prices.tex L87–107 の「部分集合への正規化」、二項定理による上下の評価は計画 §3.3）。
* `uniform_between_four`（計画の補題 U）・`uniform_between`（A8）・`spectral_uniformBetween`。
-/

section MidpointA

open Finset

universe u

variable {K : Type*} [Field K]

section Metric

variable {X : Type*}

/-- 写し（元：CurvatureMetric.lean）。`p` は `a, b` を `t : 1 - t` に分ける区間点。 -/
def IsBetween (d : X → X → ℝ) (t : ℝ) (p a b : X) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ d a p = t * d a b ∧ d p b = (1 - t) * d a b

/-- 写し（元：CurvatureMetric.lean）。(B) 式：同じ比の区間点どうしの距離は端点の距離の凸結合以下。 -/
def Busemann (d : X → X → ℝ) : Prop :=
  ∀ (a b c e p q : X) (t : ℝ), IsBetween d t p a b → IsBetween d t q c e →
    d p q ≤ (1 - t) * d a c + t * d b e

/-- 写し（元：CurvatureMetric.lean）。区間点の一様な一意性。 -/
def UniformBetween (d : X → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ (R t : ℝ) (a b p q : X), d a b ≤ R → IsBetween d t p a b →
    d a q ≤ t * d a b + η * R → d q b ≤ (1 - t) * d a b + η * R → d p q ≤ ε * R

end Metric

/-! ### A1–A3：者の複製で「者が互いに異なる」を外す -/

section Separate

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- 合流した延長でも古い者どうしの距離は変わらない（`a = b` でもよい）。 -/
theorem mergePoint_d_some' (P : SpectralPoint K J) (x a b : J) :
    (mergePoint P x).d (some a) (some b) = P.d a b :=
  Extends.d_some (mergePoint_extends P x) a b

/-- 新しい者と古い者 `y` の距離は `d(x, y)`（`y = x` でもよい）。 -/
theorem mergePoint_d_none_some (P : SpectralPoint K J) (x y : J) :
    (mergePoint P x).d none (some y) = P.d x y := by
  by_cases h : x = y
  · subst h; rw [mergePoint_d_self_new, P.d_self]
  · exact mergePoint_d_new_other P h

end Separate

/-- 写し（元：CrossingFinal.lean）。者の複製：`J` の上の spectral point `P` と者の列
`v : Fin n → J` に対し、合流した延長を `n` 回重ねて、互いに異なる者の列 `g : Fin n → J'` を作る。
`g` どうし、`g` と古い者（`φ` の像）、古い者どうしの距離は、元の `v` と `J` の距離と一致する。
原典に無い限定（備考）：延長の型は `Option` の `n` 重ね（同じ宇宙 `Type u` の中）で、
存在の形で述べた。 -/
theorem exists_separated (n : ℕ) :
    ∀ {J : Type u} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) (v : Fin n → J),
    ∃ (J' : Type u) (_ : Fintype J') (_ : DecidableEq J') (P' : SpectralPoint K J')
      (φ : J → J') (g : Fin n → J'), Function.Injective g ∧
      (∀ a b, P'.d (φ a) (φ b) = P.d a b) ∧ (∀ i b, P'.d (g i) (φ b) = P.d (v i) b) ∧
      (∀ i k, P'.d (g i) (g k) = P.d (v i) (v k)) := by
  induction n with
  | zero =>
    intro J _ _ P v
    exact ⟨J, inferInstance, inferInstance, P, id, Fin.elim0, fun i => Fin.elim0 i,
      fun _ _ => rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro J _ _ P v
    obtain ⟨J', hF, hD, P', φ, g, hg, h1, h2, h3⟩ := ih P (fun i => v i.succ)
    have Dss : ∀ a b : J', (mergePoint P' (φ (v 0))).d (some a) (some b) = P'.d a b :=
      mergePoint_d_some' P' (φ (v 0))
    have Dns : ∀ y : J', (mergePoint P' (φ (v 0))).d none (some y) = P'.d (φ (v 0)) y :=
      mergePoint_d_none_some P' (φ (v 0))
    have Dsn : ∀ y : J', (mergePoint P' (φ (v 0))).d (some y) none = P'.d y (φ (v 0)) :=
      fun y => by rw [SpectralPoint.d_comm, Dns, P'.d_comm]
    refine ⟨Option J', inferInstance, inferInstance, mergePoint P' (φ (v 0)), fun a => some (φ a),
      Fin.cons none (fun i => some (g i)), ?_, ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      exact ⟨by simp, fun a b h => hg (Option.some_injective _ h)⟩
    · intro a b; rw [Dss, h1]
    · intro i b
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [Fin.cons_zero, Dns, h1]
      · rw [Fin.cons_succ, Dss, h2]
    · intro i k
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · rw [Fin.cons_zero, SpectralPoint.d_self, P.d_self]
      · rw [Fin.cons_zero, Fin.cons_succ, Dns, P'.d_comm, h2, P.d_comm]
      · rw [Fin.cons_zero, Fin.cons_succ, Dsn, h2]
      · rw [Fin.cons_succ, Fin.cons_succ, Dss, h3]

section Unrestricted

variable {J : Type u} [Fintype J] [DecidableEq J]

/-- A1：三角不等式（者の重なりを許す）。`d_triangle`（相異なる者）と者の複製から。 -/
theorem spectral_triangle (P : SpectralPoint K J) (a b c : J) : P.d a c ≤ P.d a b + P.d b c := by
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ := exists_separated 3 P ![a, b, c]
  have key := P'.d_triangle (a := g 0) (b := g 1) (c := g 2) (fun h => by simpa using hg h)
    (fun h => by simpa using hg h) (fun h => by simpa using hg h)
  simp only [h3] at key
  exact key

/-- A3：**どの spectral point の線の距離も Busemann 型の不等式を満たす（者の重なりを許す、制限なし）**。
`busemann_wire`（三点組の中で者が相異なる場合）と者の複製 `exists_separated` から。 -/
theorem spectral_busemann (P : SpectralPoint K J) : Busemann P.d := by
  rintro a b c e p q t ⟨ht0, ht1, h1, h2⟩ ⟨-, -, h1', h2'⟩
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ := exists_separated 6 P ![a, b, p, c, e, q]
  have key := P'.busemann_wire (A := g 0) (B := g 1) (C := g 2) (A' := g 3) (B' := g 4)
    (C' := g 5) (fun h => by simpa using hg h) (fun h => by simpa using hg h)
    (fun h => by simpa using hg h) (fun h => by simpa using hg h) (fun h => by simpa using hg h)
    (fun h => by simpa using hg h) ht0 ht1 (by rw [h3, h3]; exact h1) (by rw [h3, h3]; exact h2)
    (by rw [h3, h3]; exact h1') (by rw [h3, h3]; exact h2')
  simp only [h3] at key
  exact key

/-- 区間点の一意性（者の重なりを許す）：同じ対 `a, b` を同じ比 `t` で分ける 2 点の距離は 0。 -/
theorem spectral_interval_unique (P : SpectralPoint K J) {t : ℝ} {a b p q : J}
    (hp : IsBetween P.d t p a b) (hq : IsBetween P.d t q a b) : P.d p q = 0 := by
  have h := spectral_busemann P a b a b p q t hp hq
  rw [P.d_self, P.d_self] at h
  have h0 := P.d_nonneg p q
  linarith

/-- 片端の凸性（原典 Lemma "One index" の線の形、者の重なりを許す）：
`d(a,c) = u·d(a,b)`, `d(c,b) = (1-u)·d(a,b)` なら `d(z,c) ≤ (1-u)·d(z,a) + u·d(z,b)`。
`oneIndex_wire`（`z, a, b, c` が相異なる）と者の複製から。 -/
theorem spectral_oneIndex (P : SpectralPoint K J) {z a b c : J} {u : ℝ}
    (hac : P.d a c = u * P.d a b) (hcb : P.d c b = (1 - u) * P.d a b) :
    P.d z c ≤ (1 - u) * P.d z a + u * P.d z b := by
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ := exists_separated 4 P ![z, a, b, c]
  have key := P'.oneIndex_wire (z := g 0) (A := g 1) (B := g 2) (C := g 3)
    (fun h => by simpa using hg h) (fun h => by simpa using hg h) (fun h => by simpa using hg h)
    (fun h => by simpa using hg h) (fun h => by simpa using hg h) (fun h => by simpa using hg h)
    (u := u) (by rw [h3, h3]; exact hac) (by rw [h3, h3]; exact hcb)
  simp only [h3] at key
  exact key

end Unrestricted

/-! ### 者の型の同値による引き戻し -/

section Comap

variable {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]

/-- 添字の組の付け替え（`J₂` 側の添字の組から `J₁` 側へ）。 -/
def cIdx (e : J₁ ≃ J₂) (n : J₁ → ℕ) : (∀ j₂, Fin (n (e.symm j₂))) ≃ (∀ j₁, Fin (n j₁)) :=
  (Equiv.piCongrLeft' (fun j => Fin (n j)) e).symm

theorem cIdx_apply_symm (e : J₁ ≃ J₂) (n : J₁ → ℕ) (x : ∀ j₂, Fin (n (e.symm j₂))) (j₂ : J₂) :
    cIdx e n x (e.symm j₂) = x j₂ :=
  by unfold cIdx; exact Equiv.piCongrLeft'_symm_apply_apply (fun j => Fin (n j)) e x j₂

theorem val_congr_dep {α : Type*} {n : α → ℕ} (y : ∀ a, Fin (n a)) {a b : α} (h : a = b) :
    (y a : ℕ) = (y b : ℕ) := by
  subst h; rfl

theorem cIdx_val (e : J₁ ≃ J₂) (n : J₁ → ℕ) (x : ∀ j₂, Fin (n (e.symm j₂))) (j₁ : J₁) :
    (cIdx e n x j₁ : ℕ) = (x (e j₁) : ℕ) := by
  rw [← cIdx_apply_symm e n x (e j₁)]
  exact val_congr_dep (cIdx e n x) (e.symm_apply_apply j₁).symm

theorem cIdx_ext (e : J₁ ≃ J₂) {n : J₁ → ℕ} {y y' : ∀ j₁, Fin (n j₁)}
    (h : ∀ j₂, y (e.symm j₂) = y' (e.symm j₂)) : y = y' := by
  funext j₁
  have := h (e j₁)
  rwa [e.symm_apply_apply] at this

theorem cIdx_map (e : J₁ ≃ J₂) {n m : J₁ → ℕ} (f : ∀ j₁, Fin (n j₁) → Fin (m j₁))
    (x : ∀ j₂, Fin (n (e.symm j₂))) :
    cIdx e m (fun j₂ => f (e.symm j₂) (x j₂)) = fun j₁ => f j₁ (cIdx e n x j₁) :=
  cIdx_ext e (fun j₂ => by simp only [cIdx_apply_symm])

/-- テンソルの引き戻し（者 `j₂` の脚は `e.symm j₂` の脚）。 -/
def cpull (e : J₁ ≃ J₂) {n : J₁ → ℕ} (T : Tensor K n) : Tensor K (fun j₂ => n (e.symm j₂)) :=
  fun x => T (cIdx e n x)

theorem Restricts.cpull (e : J₁ ≃ J₂) {n' n : J₁ → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) : Restricts (cpull e T') (cpull e T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun j₂ => A (e.symm j₂), fun x' => ?_⟩
  simp only [DIMENTION.SpectralCurvature.cpull]
  rw [hA]
  symm
  refine Fintype.sum_equiv (cIdx e n) _ _ (fun x => ?_)
  congr 1
  refine Fintype.prod_equiv e.symm _ _ (fun j₂ => ?_)
  simp only [cIdx_apply_symm]

theorem cpull_tprod (e : J₁ ≃ J₂) {n m : J₁ → ℕ} (T : Tensor K n) (S : Tensor K m) :
    cpull e (tprod T S) = tprod (cpull e T) (cpull e S) := by
  funext x
  have h1 := cIdx_map e (n := fun j => n j * m j) (m := n)
    (fun j k => (finProdFinEquiv.symm k).1) x
  have h2 := cIdx_map e (n := fun j => n j * m j) (m := m)
    (fun j k => (finProdFinEquiv.symm k).2) x
  simp only [DIMENTION.SpectralCurvature.cpull, tprod] at h1 h2 ⊢
  rw [h1, h2]

theorem cpull_dsum (e : J₁ ≃ J₂) {n m : J₁ → ℕ} (T : Tensor K n) (S : Tensor K m) :
    cpull e (dsum T S) = dsum (cpull e T) (cpull e S) := by
  funext x
  have c1 : (∀ j₁, (cIdx e (fun j => n j + m j) x j₁ : ℕ) < n j₁) ↔
      (∀ j₂, (x j₂ : ℕ) < n (e.symm j₂)) := by
    refine (e.symm.forall_congr_right
      (q := fun j₁ => (cIdx e (fun j => n j + m j) x j₁ : ℕ) < n j₁)).symm.trans ?_
    simp only [cIdx_apply_symm]
  have c2 : (∀ j₁, n j₁ ≤ (cIdx e (fun j => n j + m j) x j₁ : ℕ)) ↔
      (∀ j₂, n (e.symm j₂) ≤ (x j₂ : ℕ)) := by
    refine (e.symm.forall_congr_right
      (q := fun j₁ => n j₁ ≤ (cIdx e (fun j => n j + m j) x j₁ : ℕ))).symm.trans ?_
    simp only [cIdx_apply_symm]
  simp only [DIMENTION.SpectralCurvature.cpull, dsum]
  by_cases h1 : ∀ j₂, (x j₂ : ℕ) < n (e.symm j₂)
  · rw [dif_pos (c1.2 h1), dif_pos h1]
    congr 1
    exact cIdx_ext e (fun j₂ => Fin.ext (by simp only [cIdx_apply_symm]))
  · rw [dif_neg (mt c1.1 h1), dif_neg h1]
    by_cases h2 : ∀ j₂, n (e.symm j₂) ≤ (x j₂ : ℕ)
    · rw [dif_pos (c2.2 h2), dif_pos h2]
      congr 1
      exact cIdx_ext e (fun j₂ => Fin.ext (by simp only [cIdx_apply_symm]))
    · rw [dif_neg (mt c2.1 h2), dif_neg h2]

/-- 者の型の同値 `e : J₁ ≃ J₂` による spectral point の引き戻し `T ↦ Q.F(e_* T)`。 -/
noncomputable def comap (Q : SpectralPoint K J₂) (e : J₁ ≃ J₂) : SpectralPoint K J₁ where
  F := fun T => Q.F (cpull e T)
  nonneg := fun T => Q.nonneg _
  mono := fun T' T h => Q.mono _ _ (h.cpull e)
  mul := fun T S => by
    show Q.F (cpull e (tprod T S)) = Q.F (cpull e T) * Q.F (cpull e S)
    rw [cpull_tprod]; exact Q.mul _ _
  add := fun T S => by
    show Q.F (cpull e (dsum T S)) = Q.F (cpull e T) + Q.F (cpull e S)
    rw [cpull_dsum]; exact Q.add _ _
  unit := Q.unit
  zero := fun _ => Q.zero _

theorem comap_d (Q : SpectralPoint K J₂) (e : J₁ ≃ J₂) (a b : J₁) :
    (comap Q e).d a b = Q.d (e a) (e b) := by
  have hs : ∀ j₂, diagShape ({a, b} : Finset J₁) 2 (e.symm j₂) =
      diagShape ({e a, e b} : Finset J₂) 2 j₂ := by
    intro j₂
    simp only [diagShape, Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq]
  show Real.logb 2 (Q.F (cpull e (wire K a b 2))) = Real.logb 2 (Q.F (wire K (e a) (e b) 2))
  congr 1
  refine F_eq_of_equiv' Q _ _ (fun j₂ => finCongr (hs j₂)) (fun x => ?_)
  have e1 : (∀ u ∈ ({a, b} : Finset J₁), ∀ v ∈ ({a, b} : Finset J₁),
      ((cIdx e _ x u : Fin _) : ℕ) = (cIdx e _ x v : ℕ)) ↔ (x (e a) : ℕ) = (x (e b) : ℕ) := by
    rw [pair_cond_iff a b (fun u => ((cIdx e _ x u : Fin _) : ℕ)), cIdx_val, cIdx_val]
  have e2 : (∀ u ∈ ({e a, e b} : Finset J₂), ∀ v ∈ ({e a, e b} : Finset J₂),
      ((finCongr (hs u) (x u) : Fin _) : ℕ) = (finCongr (hs v) (x v) : ℕ)) ↔
      (x (e a) : ℕ) = (x (e b) : ℕ) := by
    rw [pair_cond_iff (e a) (e b) (fun u => ((finCongr (hs u) (x u) : Fin _) : ℕ))]
    simp
  simp only [DIMENTION.SpectralCurvature.cpull, wire, diag]
  exact if_congr (e1.trans e2.symm) rfl rfl

end Comap

/-! ### 外の者を次元 1 にした値 `G(T) = Q.F(ι T)`（`I ⊕ C` の上） -/

section SumEmbed

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- `I` の者では `n`、外の者 `C` では次元 1。 -/
def sShape (C : Type*) (n : I → ℕ) : I ⊕ C → ℕ := Sum.elim n (fun _ => 1)

/-- `I` 上のテンソルを `I ⊕ C` 上のテンソルと見る（外の者の脚は次元 1）。 -/
def sEmbed (C : Type*) {n : I → ℕ} (T : Tensor K n) : Tensor K (sShape C n) :=
  fun x => T (fun i => x (Sum.inl i))

/-- `I ⊕ C` 上の添字の組と `I` 上の添字の組の対応（外の者の成分は `Fin 1`）。 -/
def sEquiv (n : I → ℕ) : (∀ o : I ⊕ C, Fin (sShape C n o)) ≃ (∀ i, Fin (n i)) where
  toFun x i := x (Sum.inl i)
  invFun y o := match o with
    | Sum.inl i => y i
    | Sum.inr _ => ⟨0, Nat.one_pos⟩
  left_inv x := by
    funext o
    cases o with
    | inl i => rfl
    | inr c => exact Subsingleton.elim (α := Fin 1) _ _
  right_inv y := rfl

theorem Restricts.sEmbed {n' n : I → ℕ} {T' : Tensor K n'} {T : Tensor K n}
    (h : Restricts T' T) : Restricts (sEmbed C T') (sEmbed C T) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun o => match o with
    | Sum.inl i => A i
    | Sum.inr _ => fun _ _ => 1, fun i' => ?_⟩
  rw [← (sEquiv (C := C) n).symm.sum_comp]
  simp only [DIMENTION.SpectralCurvature.sEmbed, Fintype.prod_sum_type, Finset.prod_const_one,
    mul_one]
  rw [hA]
  rfl

theorem sEmbed_tprod_restricts {n m : I → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (sEmbed C (tprod T S)) (tprod (sEmbed C T) (sEmbed C S)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem tprod_sEmbed_restricts {n m : I → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Restricts (tprod (sEmbed C T) (sEmbed C S)) (sEmbed C (tprod T S)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem sEmbed_unit_restricts :
    Restricts (sEmbed C (unitT K (J := I))) (unitT K (J := I ⊕ C)) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem unit_sEmbed_restricts :
    Restricts (unitT K (J := I ⊕ C)) (sEmbed C (unitT K (J := I))) :=
  restricts_of_cast _ _ (fun o => by cases o <;> rfl) (fun _ => rfl)

theorem sShape_diag (S : Finset I) (q : ℕ) (o : I ⊕ C) :
    sShape C (diagShape S q) o = diagShape (S.map Function.Embedding.inl) q o := by
  cases o <;> simp [sShape, diagShape]

theorem sEmbed_diag_apply (S : Finset I) (q : ℕ) (x : ∀ o : I ⊕ C, Fin (sShape C (diagShape S q) o)) :
    sEmbed C (diag K S q) x =
      diag K (S.map Function.Embedding.inl) q (fun o => finCongr (sShape_diag S q o) (x o)) := by
  have e : (∀ j ∈ S, ∀ k ∈ S, ((x (Sum.inl j) : Fin _) : ℕ) = (x (Sum.inl k) : ℕ)) ↔
      (∀ u ∈ S.map Function.Embedding.inl, ∀ v ∈ S.map Function.Embedding.inl,
        ((finCongr (sShape_diag S q u) (x u) : Fin _) : ℕ) = (finCongr (sShape_diag S q v) (x v) : ℕ)) := by
    simp only [Finset.mem_map, Function.Embedding.inl_apply, finCongr_apply, Fin.val_cast,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp only [DIMENTION.SpectralCurvature.sEmbed, diag]
  exact if_congr e rfl rfl

section Values

variable (Q : SpectralPoint K (I ⊕ C))

theorem F_sEmbed_diag (S : Finset I) (q : ℕ) :
    Q.F (sEmbed C (diag K S q)) = Q.F (diag K (S.map Function.Embedding.inl) q) :=
  F_eq_of_equiv' Q _ _ (fun o => finCongr (sShape_diag S q o))
    (fun x => by rw [sEmbed_diag_apply])

theorem F_sEmbed_wire (a b : I) :
    Q.F (sEmbed C (wire K a b 2)) = Q.F (wire K (Sum.inl a : I ⊕ C) (Sum.inl b) 2) := by
  unfold wire
  rw [F_sEmbed_diag, Finset.map_insert, Finset.map_singleton]
  rfl

theorem F_sEmbed_unit : Q.F (sEmbed C (unitT K (J := I))) = 1 := by
  rw [← Q.unit]
  exact le_antisymm (Q.mono _ _ sEmbed_unit_restricts) (Q.mono _ _ unit_sEmbed_restricts)

theorem F_sEmbed_tprod {n m : I → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Q.F (sEmbed C (tprod T S)) = Q.F (sEmbed C T) * Q.F (sEmbed C S) := by
  rw [← Q.mul]
  exact le_antisymm (Q.mono _ _ (sEmbed_tprod_restricts T S))
    (Q.mono _ _ (tprod_sEmbed_restricts T S))

/-- (g3) 劣加法性 `G(T ⊕ S) ≤ G(T) + G(S)`（`I` が空でないとき）。 -/
theorem F_sEmbed_dsum_le [Nonempty I] {n m : I → ℕ} (T : Tensor K n) (S : Tensor K m) :
    Q.F (sEmbed C (dsum T S)) ≤ Q.F (sEmbed C T) + Q.F (sEmbed C S) := by
  rw [dsum_eq_pad]
  show Q.F (sEmbed C (padL T m) + sEmbed C (padR n S)) ≤ _
  exact (Q.F_add_le _ _).trans (add_le_add (Q.mono _ _ (padL_restricts T m).sEmbed)
    (Q.mono _ _ (padR_restricts n S).sEmbed))

end Values

end SumEmbed

/-! ### 二項定理による加法化（抽象の形） -/

section Binomial

/-- `X^n ≤ (n+1)·Y^n` がすべての `n` で成り立てば `X ≤ Y`（`X, Y ≥ 0`）。 -/
theorem le_of_pow_le_succ_mul {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ n : ℕ, X ^ n ≤ ((n : ℝ) + 1) * Y ^ n) : X ≤ Y := by
  by_contra hlt
  push_neg at hlt
  rcases hY.eq_or_lt with hY0 | hYpos
  · have h1 := h 1
    rw [← hY0] at h1
    norm_num at h1
    linarith
  · have hr : 1 < X / Y := (one_lt_div hYpos).2 hlt
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (Filter.eventually_ge_atTop 1)
    obtain ⟨n, hn, hn1⟩ := hev.exists
    have hpos : 0 < (X / Y) ^ n := pow_pos (by linarith) n
    have h1 : (X / Y) ^ n ≤ (n : ℝ) + 1 := by
      rw [div_pow, div_le_iff₀ (pow_pos hYpos n)]
      exact h n
    rw [pow_one, div_lt_iff₀ hpos] at hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith

/-- 二項定理による加法化：可換半環 `R` の上の乗法的な `g`（非負、`g 0 = 0`、劣加法的、
`g x ≤ g (x + y)`、自然数で `g N = N^e`、`0 < e ≤ 1`）は `g (a + b) = (g a^{1/e} + g b^{1/e})^e`。
（計画 §3.3。`(a+b)^n` を二項定理で展開し、上は劣加法性、下は最大の項で押さえ、`n` 乗根の極限。） -/
theorem binomial_rpow_add {R : Type*} [CommSemiring R] (g : R →* ℝ) {e : ℝ} (he0 : 0 < e)
    (he1 : e ≤ 1) (hzero : g 0 = 0) (hnn : ∀ x, 0 ≤ g x) (hsub : ∀ x y, g (x + y) ≤ g x + g y)
    (hsup : ∀ x y, g x ≤ g (x + y)) (hnat : ∀ N : ℕ, g (N : R) = (N : ℝ) ^ e) (a b : R) :
    g (a + b) = (g a ^ e⁻¹ + g b ^ e⁻¹) ^ e := by
  obtain ⟨α, hαd⟩ : ∃ α, α = g a ^ e⁻¹ := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = g b ^ e⁻¹ := ⟨_, rfl⟩
  rw [← hαd, ← hβd]
  have hα0 : 0 ≤ α := hαd ▸ Real.rpow_nonneg (hnn a) _
  have hβ0 : 0 ≤ β := hβd ▸ Real.rpow_nonneg (hnn b) _
  have hs0 : 0 ≤ α + β := add_nonneg hα0 hβ0
  have ha : g a = α ^ e := by rw [hαd, Real.rpow_inv_rpow (hnn a) he0.ne']
  have hb : g b = β ^ e := by rw [hβd, Real.rpow_inv_rpow (hnn b) he0.ne']
  have hsum_le : ∀ (s : Finset ℕ) (f : ℕ → R), g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (hsub _ _).trans (add_le_add le_rfl ih)
  have hsingle : ∀ (s : Finset ℕ) (f : ℕ → R) (x : ℕ), x ∈ s → g (f x) ≤ g (∑ i ∈ s, f i) := by
    intro s f x hx
    rw [← Finset.add_sum_erase s f hx]
    exact hsup _ _
  have hpc : ∀ x : ℝ, 0 ≤ x → ∀ j : ℕ, (x ^ e) ^ j = (x ^ j) ^ e := by
    intro x hx j
    rw [← Real.rpow_natCast, ← Real.rpow_natCast x, ← Real.rpow_mul hx, ← Real.rpow_mul hx,
      mul_comm]
  have hτ0 : ∀ n j : ℕ, 0 ≤ α ^ j * β ^ (n - j) * (n.choose j : ℝ) := fun n j =>
    mul_nonneg (mul_nonneg (pow_nonneg hα0 _) (pow_nonneg hβ0 _)) (Nat.cast_nonneg _)
  have hterm : ∀ n j : ℕ, g (a ^ j * b ^ (n - j) * (n.choose j : R)) =
      (α ^ j * β ^ (n - j) * (n.choose j : ℝ)) ^ e := by
    intro n j
    rw [map_mul, map_mul, map_pow, map_pow, hnat, ha, hb, hpc α hα0, hpc β hβ0,
      Real.mul_rpow (mul_nonneg (pow_nonneg hα0 _) (pow_nonneg hβ0 _)) (Nat.cast_nonneg _),
      Real.mul_rpow (pow_nonneg hα0 _) (pow_nonneg hβ0 _)]
  have hbin : ∀ n : ℕ, (α + β) ^ n =
      ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j) * (n.choose j : ℝ) := fun n => add_pow α β n
  have hX0 := hnn (a + b)
  have hY0 : 0 ≤ (α + β) ^ e := Real.rpow_nonneg hs0 _
  apply le_antisymm
  · apply le_of_pow_le_succ_mul hX0 hY0
    intro n
    calc g (a + b) ^ n = g ((a + b) ^ n) := (map_pow g _ _).symm
      _ = g (∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) * (n.choose j : R)) := by
          rw [add_pow]
      _ ≤ ∑ j ∈ Finset.range (n + 1), g (a ^ j * b ^ (n - j) * (n.choose j : R)) := hsum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), ((α + β) ^ n) ^ e := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [hterm]
          refine Real.rpow_le_rpow (hτ0 n j) ?_ he0.le
          rw [hbin]
          exact Finset.single_le_sum (fun i _ => hτ0 n i) hj
      _ = ((n : ℝ) + 1) * ((α + β) ^ e) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hpc _ hs0 n]
          push_cast
          ring
  · apply le_of_pow_le_succ_mul hY0 hX0
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
    obtain ⟨j, hj, hjle⟩ := Finset.exists_le_of_sum_le hne
      (f := fun _ => (α + β) ^ n / ((n : ℝ) + 1))
      (g := fun j => α ^ j * β ^ (n - j) * (n.choose j : ℝ)) (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hbin]
        apply le_of_eq
        push_cast
        field_simp)
    have h1 : ((α + β) ^ n / ((n : ℝ) + 1)) ^ e ≤ g (a + b) ^ n := by
      calc ((α + β) ^ n / ((n : ℝ) + 1)) ^ e
          ≤ (α ^ j * β ^ (n - j) * (n.choose j : ℝ)) ^ e :=
            Real.rpow_le_rpow (div_nonneg (pow_nonneg hs0 _) hn1.le) hjle he0.le
        _ = g (a ^ j * b ^ (n - j) * (n.choose j : R)) := (hterm n j).symm
        _ ≤ g ((a + b) ^ n) := by
            rw [add_pow]; exact hsingle _ (fun j => a ^ j * b ^ (n - j) * (n.choose j : R)) j hj
        _ = g (a + b) ^ n := map_pow g _ _
    rw [Real.div_rpow (pow_nonneg hs0 _) hn1.le, ← hpc _ hs0 n,
      div_le_iff₀ (Real.rpow_pos_of_pos hn1 _)] at h1
    have h2 : ((n : ℝ) + 1) ^ e ≤ (n : ℝ) + 1 := by
      calc ((n : ℝ) + 1) ^ e ≤ ((n : ℝ) + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) he1
        _ = (n : ℝ) + 1 := Real.rpow_one _
    calc ((α + β) ^ e) ^ n ≤ g (a + b) ^ n * ((n : ℝ) + 1) ^ e := h1
      _ ≤ g (a + b) ^ n * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hX0 n)
      _ = ((n : ℝ) + 1) * g (a + b) ^ n := by ring

end Binomial

/-! ### A5–A6：部分集合への正規化 -/

section Normalize

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Nontrivial I]

variable (Q : SpectralPoint K (I ⊕ C))

/-- 正規化の定数 `e = δ(I)`（`I` の者全員が共有する値段）。 -/
noncomputable def sE : ℝ := Q.δ (Finset.univ.map Function.Embedding.inl)

/-- テンソルの類の上の `G(T) = Q.F(ι T)`（乗法的、加法的とは限らない：`restrict_not_additive`）。 -/
noncomputable def sG : TClass K I →* ℝ where
  toFun := Quotient.lift (fun a : Idx K I => Q.F (sEmbed C a.2))
    (fun _ _ h => le_antisymm (Q.mono _ _ h.1.sEmbed) (Q.mono _ _ h.2.sEmbed))
  map_one' := F_sEmbed_unit Q
  map_mul' a b := Quotient.inductionOn₂ a b fun a b => F_sEmbed_tprod Q a.2 b.2

theorem sG_mk {n : I → ℕ} (T : Tensor K n) : sG Q (tmk T) = Q.F (sEmbed C T) := rfl

theorem sG_nonneg (x : TClass K I) : 0 ≤ sG Q x :=
  Quotient.inductionOn x fun a => Q.nonneg (sEmbed C a.2)

theorem sG_zero : sG Q 0 = 0 := by
  show Q.F (sEmbed C (zeroT K I)) = 0
  exact Q.zero _

theorem sG_mono {x y : TClass K I} (h : TLe x y) : sG Q x ≤ sG Q y := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b => exact Q.mono _ _ (Restricts.sEmbed (C := C) h)

theorem sG_add_le (x y : TClass K I) : sG Q (x + y) ≤ sG Q x + sG Q y :=
  Quotient.inductionOn₂ x y fun a b => F_sEmbed_dsum_le Q a.2 b.2

theorem sG_le_add (x y : TClass K I) : sG Q x ≤ sG Q (x + y) := by
  apply sG_mono
  have := tle_add_left x (zero_tle y)
  rwa [add_zero] at this

theorem sE_le_one : sE Q ≤ 1 := Q.delta_le_one _

theorem sG_nat (he : 0 < sE Q) (N : ℕ) : sG Q (N : TClass K I) = (N : ℝ) ^ sE Q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, Nat.cast_zero, sG_zero, Real.zero_rpow he.ne']
  · rw [natCast_eq_diag, sG_mk, F_sEmbed_diag]
    have hS : (Finset.univ.map (Function.Embedding.inl : I ↪ I ⊕ C)).Nonempty :=
      Finset.univ_nonempty.map
    exact Q.F_diag_eq_rpow hS hN

theorem sG_add_eq (he : 0 < sE Q) (x y : TClass K I) :
    sG Q (x + y) = (sG Q x ^ (sE Q)⁻¹ + sG Q y ^ (sE Q)⁻¹) ^ sE Q :=
  binomial_rpow_add (sG Q) he (sE_le_one Q) (sG_zero Q) (sG_nonneg Q) (sG_add_le Q) (sG_le_add Q)
    (sG_nat Q he) x y

/-- 加法化した準同型 `φ = G^{1/e}`。 -/
noncomputable def sPhi (he : 0 < sE Q) : TClass K I →+* ℝ where
  toFun x := sG Q x ^ (sE Q)⁻¹
  map_one' := by simp only [map_one, Real.one_rpow]
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (sG_nonneg Q x) (sG_nonneg Q y)
  map_zero' := by
    simp only [sG_zero]
    exact Real.zero_rpow (inv_ne_zero he.ne')
  map_add' x y := by
    rw [sG_add_eq Q he x y, Real.rpow_rpow_inv (add_nonneg (Real.rpow_nonneg (sG_nonneg Q x) _)
      (Real.rpow_nonneg (sG_nonneg Q y) _)) he.ne']

theorem sPhi_mem (he : 0 < sE Q) : sPhi Q he ∈ (strassen K I).spectralPoints :=
  fun _ _ h => Real.rpow_le_rpow (sG_nonneg Q _) (sG_mono Q h) (inv_nonneg.2 he.le)

/-- **A5（部分集合への正規化、原典 prices.tex L87–107）**：`I ⊕ C` 上の spectral point `Q` から、
外の者 `C` を次元 1 にした値 `G(T) = Q.F(ι T)` を `e = δ(I)` で正規化した `G^{1/e}` は
`I` 上の spectral point。
原典に無い限定（備考）：部分集合を `I ⊕ C` の左の成分として与える（一般の有限の者の集合からは
`comap` で同値に沿って移す）。`e > 0` を仮定（`e = 0` なら正規化できない）。`I` は 2 者以上。 -/
noncomputable def normalize (he : 0 < sE Q) : SpectralPoint K I :=
  ofHom (sPhi Q he) (sPhi_mem Q he)

theorem normalize_F (he : 0 < sE Q) {n : I → ℕ} (T : Tensor K n) :
    (normalize Q he).F T = Q.F (sEmbed C T) ^ (sE Q)⁻¹ := rfl

/-- **A6**：正規化した spectral point の線の距離は、元の距離を `e = δ(I)` で割ったもの。 -/
theorem normalize_d (he : 0 < sE Q) (a b : I) :
    (normalize Q he).d a b = Q.d (Sum.inl a) (Sum.inl b) / sE Q := by
  have h1 : 1 ≤ Q.F (wire K (Sum.inl a : I ⊕ C) (Sum.inl b) 2) := Q.F_wire_ge_one _ _ one_le_two
  show Real.logb 2 ((normalize Q he).F (wire K a b 2)) =
    Real.logb 2 (Q.F (wire K (Sum.inl a : I ⊕ C) (Sum.inl b) 2)) / sE Q
  rw [normalize_F, F_sEmbed_wire, Real.logb_rpow_eq_mul_logb_of_pos (by linarith), inv_mul_eq_div]

end Normalize

/-! ### A7：4 者の上の一様な一意性（コンパクト性） -/

section CompactD

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- 写し（元：TensorCompact.lean の `eval`）。スペクトル点を形つきテンソルの上の実数値関数と見る。 -/
def evalF (P : SpectralPoint K J) : Idx K J → ℝ := fun σ => P.F σ.2

/-- 写し（元：TensorCompact.lean の `IsSpec`）。 -/
def IsSpecF (f : Idx K J → ℝ) : Prop :=
  (∀ σ, 0 ≤ f σ) ∧
  (∀ (n' n : J → ℕ) (T' : Tensor K n') (T : Tensor K n), Restricts T' T → f ⟨n', T'⟩ ≤ f ⟨n, T⟩) ∧
  (∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m), f ⟨_, tprod T S⟩ = f ⟨n, T⟩ * f ⟨m, S⟩) ∧
  (∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m), f ⟨_, dsum T S⟩ = f ⟨n, T⟩ + f ⟨m, S⟩) ∧
  f ⟨_, unitT K⟩ = 1 ∧
  (∀ n : J → ℕ, f ⟨n, 0⟩ = 0)

/-- 写し（元：TensorCompact.lean の `ofIsSpec`）。 -/
def ofIsSpecF (f : Idx K J → ℝ) (hf : IsSpecF f) : SpectralPoint K J where
  F := fun {n} T => f ⟨n, T⟩
  nonneg := fun T => hf.1 ⟨_, T⟩
  mono := fun T' T h => hf.2.1 _ _ T' T h
  mul := fun T S => hf.2.2.1 _ _ T S
  add := fun T S => hf.2.2.2.1 _ _ T S
  unit := hf.2.2.2.2.1
  zero := hf.2.2.2.2.2

/-- 写し（元：TensorCompact.lean の `range_eval`）。 -/
theorem range_evalF : Set.range (evalF (K := K) (J := J)) = {f | IsSpecF f} := by
  ext f
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨fun σ => P.nonneg σ.2, fun _ _ T' T h => P.mono T' T h, fun _ _ T S => P.mul T S,
      fun _ _ T S => P.add T S, P.unit, P.zero⟩
  · intro hf
    exact ⟨ofIsSpecF f hf, funext fun σ => rfl⟩

/-- 写し（元：TensorCompact.lean の `isClosed_specSet`）。 -/
theorem isClosed_isSpecF : IsClosed {f : Idx K J → ℝ | IsSpecF f} := by
  have h1 : IsClosed {f : Idx K J → ℝ | ∀ σ, 0 ≤ f σ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun σ => isClosed_le continuous_const (continuous_apply σ)
  have h2 : IsClosed {f : Idx K J → ℝ | ∀ (n' n : J → ℕ) (T' : Tensor K n') (T : Tensor K n),
      Restricts T' T → f ⟨n', T'⟩ ≤ f ⟨n, T⟩} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply _) (continuous_apply _)
  have h3 : IsClosed {f : Idx K J → ℝ | ∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m),
      f ⟨_, tprod T S⟩ = f ⟨n, T⟩ * f ⟨m, S⟩} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  have h4 : IsClosed {f : Idx K J → ℝ | ∀ (n m : J → ℕ) (T : Tensor K n) (S : Tensor K m),
      f ⟨_, dsum T S⟩ = f ⟨n, T⟩ + f ⟨m, S⟩} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  have h5 : IsClosed {f : Idx K J → ℝ | f ⟨_, unitT K⟩ = 1} :=
    isClosed_eq (continuous_apply _) continuous_const
  have h6 : IsClosed {f : Idx K J → ℝ | ∀ n : J → ℕ, f ⟨n, 0⟩ = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- 写し（元：TensorCompact.lean の `isCompact_range_eval`）。 -/
theorem isCompact_range_evalF : IsCompact (Set.range (evalF (K := K) (J := J))) := by
  refine (isCompact_univ_pi fun σ : Idx K J => isCompact_Icc
    (a := (0 : ℝ)) (b := ∏ j, (σ.1 j : ℝ))).of_isClosed_subset ?_ ?_
  · rw [range_evalF]; exact isClosed_isSpecF
  · rintro _ ⟨P, rfl⟩ σ _
    exact ⟨P.nonneg _, P.F_le_card _⟩

/-- 写し（元：TensorCompact.lean の `isCompact_range_dδ` の距離の成分だけ）。
距離の族の取りうる値の集合はコンパクト。 -/
theorem isCompact_range_d : IsCompact (Set.range fun P : SpectralPoint K J =>
    fun p : J × J => P.d p.1 p.2) := by
  have e : (Set.range fun P : SpectralPoint K J => fun p : J × J => P.d p.1 p.2) =
      (fun f : Idx K J → ℝ => fun p : J × J => Real.logb 2 (f ⟨_, wire K p.1 p.2 2⟩)) ''
        Set.range (evalF (K := K) (J := J)) := by
    rw [← Set.range_comp]; rfl
  rw [e]
  refine isCompact_range_evalF.image_of_continuousOn ?_
  have hne : ∀ f ∈ Set.range (evalF (K := K) (J := J)), ∀ p : J × J,
      f ⟨_, wire K p.1 p.2 2⟩ ≠ 0 := by
    rintro _ ⟨P, rfl⟩ p
    exact ne_of_gt (lt_of_lt_of_le one_pos (P.F_diag_ge_one' _ one_le_two))
  simp only [Real.logb]
  refine continuousOn_pi.mpr fun p => ?_
  exact ((continuous_apply _).continuousOn.log fun f hf => hne f hf _).div_const _

end CompactD

/-- **A7（計画の補題 U、4 者に正規化した形）**：`ε > 0` に対し `η > 0` が在って、`Fin 4` 上のどの
spectral point `Q`（者 `0, 1, 2, 3` を `a, b, p, q` と読む）、どの `t ∈ [0,1]` でも、
`p` が `a, b` を比 `t` で分け、`q` がほぼそうなら（誤差 `η`）、`d(p,q) < ε`。
証明：距離の組の集合のコンパクト性（`isCompact_range_d`）で、ずれの最小値が正であることを
`d_triangle` と `interval_point_unique` から示す。 -/
theorem uniform_between_four (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ (Q : SpectralPoint K (Fin 4)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      Q.d 0 2 = t * Q.d 0 1 → Q.d 2 1 = (1 - t) * Q.d 0 1 →
      Q.d 0 3 ≤ t * Q.d 0 1 + η → Q.d 3 1 ≤ (1 - t) * Q.d 0 1 + η → Q.d 2 3 < ε := by
  obtain ⟨D, hDd⟩ : ∃ D : Set (Fin 4 × Fin 4 → ℝ),
      D = Set.range fun Q : SpectralPoint K (Fin 4) => fun p : Fin 4 × Fin 4 => Q.d p.1 p.2 :=
    ⟨_, rfl⟩
  have hDc : IsCompact D := hDd ▸ isCompact_range_d
  obtain ⟨Z, hZd⟩ : ∃ Z : Set ((Fin 4 × Fin 4 → ℝ) × ℝ), Z = (D ×ˢ Set.Icc 0 1) ∩
      ({z | z.1 (0, 2) = z.2 * z.1 (0, 1)} ∩ ({z | z.1 (2, 1) = (1 - z.2) * z.1 (0, 1)} ∩
        {z | ε ≤ z.1 (2, 3)})) := ⟨_, rfl⟩
  have hZc : IsCompact Z := by
    rw [hZd]
    refine (hDc.prod isCompact_Icc).inter_right ?_
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  obtain ⟨f, hfd⟩ : ∃ f : (Fin 4 × Fin 4 → ℝ) × ℝ → ℝ, f = fun z =>
      max (z.1 (0, 3) - z.2 * z.1 (0, 1)) (z.1 (3, 1) - (1 - z.2) * z.1 (0, 1)) := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hfd]
    exact Continuous.max (by fun_prop) (by fun_prop)
  have hmem : ∀ (Q : SpectralPoint K (Fin 4)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      Q.d 0 2 = t * Q.d 0 1 → Q.d 2 1 = (1 - t) * Q.d 0 1 → ε ≤ Q.d 2 3 →
      ((fun p : Fin 4 × Fin 4 => Q.d p.1 p.2), t) ∈ Z := by
    intro Q t ht0 ht1 h1 h2 h3
    rw [hZd, hDd]
    exact ⟨⟨⟨Q, rfl⟩, ht0, ht1⟩, h1, h2, h3⟩
  have hfz : ∀ (Q : SpectralPoint K (Fin 4)) (t : ℝ),
      f ((fun p : Fin 4 × Fin 4 => Q.d p.1 p.2), t) =
        max (Q.d 0 3 - t * Q.d 0 1) (Q.d 3 1 - (1 - t) * Q.d 0 1) := by
    intro Q t; rw [hfd]
  have hpos : ∀ z ∈ Z, 0 < f z := by
    intro z hz
    rw [hZd, hDd] at hz
    obtain ⟨⟨⟨Q, hQ⟩, ht0, ht1⟩, h1, h2, h3⟩ := hz
    obtain ⟨D₀, t⟩ := z
    simp only [Set.mem_setOf_eq] at hQ ht0 ht1 h1 h2 h3
    subst hQ
    rw [hfz]
    by_contra hle
    push_neg at hle
    have hl1 := (max_le_iff.mp hle).1
    have hl2 := (max_le_iff.mp hle).2
    have htri := Q.d_triangle (a := 0) (b := 3) (c := 1) (by decide) (by decide) (by decide)
    have e1 : Q.d 0 3 = t * Q.d 0 1 := by linarith
    have e2 : Q.d 3 1 = (1 - t) * Q.d 0 1 := by linarith
    have h0 := Q.interval_point_unique (A := 0) (B := 1) (C := 2) (C' := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) ht0 ht1 h1 h2 e1 e2
    linarith
  by_cases hne : Z.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hZc.exists_isMinOn hne hfc.continuousOn
    have hm := hpos z₀ hz₀
    refine ⟨f z₀ / 2, by linarith, ?_⟩
    intro Q t ht0 ht1 h1 h2 h3 h4
    by_contra hge
    push_neg at hge
    have hz := hmem Q t ht0 ht1 h1 h2 hge
    have hle := isMinOn_iff.mp hmin _ hz
    rw [hfz] at hle
    have : max (Q.d 0 3 - t * Q.d 0 1) (Q.d 3 1 - (1 - t) * Q.d 0 1) ≤ f z₀ / 2 :=
      max_le (by linarith) (by linarith)
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro Q t ht0 ht1 h1 h2 _ _
    by_contra hge
    push_neg at hge
    exact hne ⟨_, hmem Q t ht0 ht1 h1 h2 hge⟩

/-! ### A8：一様な `UniformBetween`（`η` は者の集合にも spectral point にも依らない） -/

/-- **A8：区間点の一様な一意性**。`ε > 0` に対し `η > 0` が在って（`η` は `ε` と体 `K` だけで決まる）、
どの有限の者の集合 `J`、どの spectral point `P`、どの `a, b, p, q`、`R, t` でも、
`d(a,b) ≤ R`、`p` が `a, b` を比 `t` で分け、`d(a,q) ≤ t·d(a,b) + ηR`、`d(q,b) ≤ (1−t)·d(a,b) + ηR`
なら `d(p,q) ≤ εR`。
証明（計画 §3.4）：背理法。者の複製で `a, b, p, q` を相異なる者にし、同値 `Fin 4 ⊕ C ≃ J'` で
引き戻して `Fin 4` へ正規化（`normalize`、定数 `e = δ{a,b,p,q}`）。`d(p,q) ≤ e ≤ d(a,b) + d(p,q)`
（劣モジュラ性 `delta_submodular'` と `delta_triple_le_tree`）で尺度を直し、補題 U に矛盾。
原典に無い限定（備考）：者の型の宇宙 `Type u` を固定（`exists_separated` の延長が同じ宇宙に入る）。 -/
theorem uniform_between (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ {J : Type u} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) (R t : ℝ) (a b p q : J),
      P.d a b ≤ R → IsBetween P.d t p a b → P.d a q ≤ t * P.d a b + η * R →
      P.d q b ≤ (1 - t) * P.d a b + η * R → P.d p q ≤ ε * R := by
  obtain ⟨η₀, hη₀, hU⟩ := uniform_between_four (K := K) (ε / (1 + ε)) (by positivity)
  refine ⟨η₀ * ε, by positivity, ?_⟩
  intro J _ _ P R t a b p q hR hbet haq hqb
  obtain ⟨ht0, ht1, hap, hpb⟩ := hbet
  by_contra hlt
  push_neg at hlt
  have hR0 : 0 ≤ R := (P.d_nonneg a b).trans hR
  have hpq0 : 0 < P.d p q := lt_of_le_of_lt (mul_nonneg hε.le hR0) hlt
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ := exists_separated 4 P ![a, b, p, q]
  classical
  let e : Fin 4 ⊕ {j : J' // ¬ j ∈ Set.range g} ≃ J' :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range g))
  let Q : SpectralPoint K (Fin 4 ⊕ {j : J' // ¬ j ∈ Set.range g}) := comap P' e
  have hQ : ∀ i k : Fin 4, Q.d (Sum.inl i) (Sum.inl k) = P.d (![a, b, p, q] i) (![a, b, p, q] k) :=
    fun i k => by rw [comap_d]; exact h3 i k
  have dab : Q.d (Sum.inl 0) (Sum.inl 1) = P.d a b := hQ 0 1
  have dap : Q.d (Sum.inl 0) (Sum.inl 2) = P.d a p := hQ 0 2
  have dpb : Q.d (Sum.inl 2) (Sum.inl 1) = P.d p b := hQ 2 1
  have dpq : Q.d (Sum.inl 2) (Sum.inl 3) = P.d p q := hQ 2 3
  have daq : Q.d (Sum.inl 0) (Sum.inl 3) = P.d a q := hQ 0 3
  have dqb : Q.d (Sum.inl 3) (Sum.inl 1) = P.d q b := hQ 3 1
  -- 正規化の定数 `E = δ{a,b,p,q}` の上下の評価
  have hE1 : P.d p q ≤ sE Q := by
    rw [← dpq]
    exact Q.diam_le_delta (Finset.mem_map_of_mem _ (Finset.mem_univ _))
      (Finset.mem_map_of_mem _ (Finset.mem_univ _))
  have hEpos : 0 < sE Q := lt_of_lt_of_le hpq0 hE1
  have hUn : ({Sum.inl 0, Sum.inl 2, Sum.inl 1} ∪ {Sum.inl 2, Sum.inl 3} :
      Finset (Fin 4 ⊕ {j : J' // ¬ j ∈ Set.range g})) =
      Finset.univ.map Function.Embedding.inl := by
    ext x
    rcases x with i | c
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Finset.mem_map, Finset.mem_univ, Function.Embedding.inl_apply, true_and, exists_eq]
      fin_cases i <;> decide
    · simp
  have hIn : ({Sum.inl 0, Sum.inl 2, Sum.inl 1} ∩ {Sum.inl 2, Sum.inl 3} :
      Finset (Fin 4 ⊕ {j : J' // ¬ j ∈ Set.range g})) = {Sum.inl 2} := by
    ext x
    rcases x with i | c
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
      fin_cases i <;> decide
    · simp
  have hsub := Q.delta_submodular' (A := {Sum.inl 0, Sum.inl 2, Sum.inl 1})
    (B := {Sum.inl 2, Sum.inl 3}) (by rw [hIn]; exact Finset.singleton_nonempty _)
  rw [hUn, hIn] at hsub
  have htree := Q.delta_triple_le_tree (a := Sum.inl 0) (b := Sum.inl 2) (c := Sum.inl 1)
    (by simp) (by simp) (by simp)
  have hδ2 := Q.delta_nonneg {Sum.inl 2}
  have hpair : Q.δ {Sum.inl 2, Sum.inl 3} = Q.d (Sum.inl 2) (Sum.inl 3) := Q.delta_pair _ _
  have hE2 : sE Q ≤ R + P.d p q := by
    have : sE Q ≤ P.d a p + P.d p b + P.d p q := by
      unfold sE; rw [← dap, ← dpb, ← dpq]; linarith
    linarith
  have hεE : ε * R ≤ sE Q := by linarith
  -- 正規化して補題 U を当てる
  let N := normalize Q hEpos
  have hN : ∀ i k : Fin 4, N.d i k = Q.d (Sum.inl i) (Sum.inl k) / sE Q :=
    fun i k => normalize_d Q hEpos i k
  have hres := hU N t ht0 ht1
    (by rw [hN, hN, dap, dab, hap]; ring)
    (by rw [hN, hN, dpb, dab, hpb]; ring)
    (by
      rw [hN, hN, daq, dab, div_le_iff₀ hEpos]
      have : (t * (P.d a b / sE Q) + η₀) * sE Q = t * P.d a b + η₀ * sE Q := by
        field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hεE hη₀.le])
    (by
      rw [hN, hN, dqb, dab, div_le_iff₀ hEpos]
      have : ((1 - t) * (P.d a b / sE Q) + η₀) * sE Q = (1 - t) * P.d a b + η₀ * sE Q := by
        field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hεE hη₀.le])
  rw [hN, dpq, div_lt_div_iff₀ hEpos (by positivity)] at hres
  nlinarith [mul_le_mul_of_nonneg_left hE2 hε.le]

/-- **どの spectral point の線の距離も `UniformBetween` を満たす**（`uniform_between` の系。
`η` は `P` にも `J` にも依らずに取れる）。原典に無い限定は `uniform_between` と同じ。 -/
theorem spectral_uniformBetween {J : Type u} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) :
    UniformBetween P.d := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := uniform_between (K := K) ε hε
  exact ⟨η, hη, fun R t a b p q => h P R t a b p q⟩

end MidpointA

end DIMENTION.SpectralCurvature

/-! # 第 2 部：CrossingFinal.lean の固有の部分（土台は第 1 部の定義を使う） -/

namespace DIMENTION.SpectralCurvature

set_option linter.unusedSectionVars false

open Finset

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]


/-! ## 2. 網への制限（計画書 D2） -/

section Network

/-- 5 重の積 `((((W₁ ⊗ W₂) ⊗ W₃) ⊗ W₄) ⊗ W₅)` の局所核から作る行列。目標の添字は値 `x`、
源の添字は 5 つの成分の値。 -/
def kerMat5 {n m₁ m₂ m₃ m₄ m₅ : J → ℕ} (κ : J → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) (j : J) :
    Matrix (Fin (n j)) (Fin (m₁ j * m₂ j * m₃ j * m₄ j * m₅ j)) K :=
  fun x k =>
    κ j x
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm
        (finProdFinEquiv.symm k).1).1).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm
        (finProdFinEquiv.symm k).1).1).1).2
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).2
      (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2
      (finProdFinEquiv.symm k).2

/-- 1 層ずつはがす：積の最後の成分が対角の核 `dker` で決まる和。 -/
theorem peel {d : ℕ} {S : Finset J} {q s : ℕ} (hs : s < q) (j : J) (Φ : Fin d → ℕ → K)
    (G : Fin (d * diagShape S q j) → K)
    (hG : ∀ k, G k = Φ (finProdFinEquiv.symm k).1 ((finProdFinEquiv.symm k).2 : ℕ) *
      dker (K := K) S s j ((finProdFinEquiv.symm k).2 : ℕ)) :
    ∑ k, G k = ∑ y, Φ y (if j ∈ S then s else 0) := by
  rw [sum_finProd]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [hG, Equiv.symm_apply_apply]
  exact sum_dker hs j (Φ y)

/-- 対角の 5 重の積を局所核で縮約すると、共通ラベル `(s₁, …, s₅)` の和になる。 -/
theorem contract_tprod5_diag {n : J → ℕ} {S₁ S₂ S₃ S₄ S₅ : Finset J} (h₁ : S₁.Nonempty)
    (h₂ : S₂.Nonempty) (h₃ : S₃.Nonempty) (h₄ : S₄.Nonempty) (h₅ : S₅.Nonempty)
    (q₁ q₂ q₃ q₄ q₅ : ℕ) (κ : J → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) (i' : ∀ j, Fin (n j)) :
    ∑ i, (∏ j, kerMat5 (n := n) (m₁ := diagShape S₁ q₁) (m₂ := diagShape S₂ q₂)
        (m₃ := diagShape S₃ q₃) (m₄ := diagShape S₄ q₄) (m₅ := diagShape S₅ q₅) κ j (i' j) (i j)) *
        tprod (tprod (tprod (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃)) (diag K S₄ q₄))
          (diag K S₅ q₅) i
      = ∑ s₁ ∈ range q₁, ∑ s₂ ∈ range q₂, ∑ s₃ ∈ range q₃, ∑ s₄ ∈ range q₄, ∑ s₅ ∈ range q₅,
          ∏ j, κ j (i' j) (if j ∈ S₁ then s₁ else 0) (if j ∈ S₂ then s₂ else 0)
            (if j ∈ S₃ then s₃ else 0) (if j ∈ S₄ then s₄ else 0) (if j ∈ S₅ then s₅ else 0) := by
  have e12 := tprod_eq_sum (diag K S₁ q₁) (diag K S₂ q₂) (range q₁) (range q₂)
    (fun s j k => dker (K := K) S₁ s j k) (fun s j k => dker (K := K) S₂ s j k)
    (diag_eq_sum h₁ le_rfl) (diag_eq_sum h₂ le_rfl)
  have e123 := tprod_eq_sum (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃)
    (range q₁ ×ˢ range q₂) (range q₃)
    (fun (p : ℕ × ℕ) j (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j)) =>
      dker (K := K) S₁ p.1 j (finProdFinEquiv.symm k).1 *
        dker (K := K) S₂ p.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₃ s j k) e12 (diag_eq_sum h₃ le_rfl)
  have e1234 := tprod_eq_sum (tprod (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃))
    (diag K S₄ q₄) ((range q₁ ×ˢ range q₂) ×ˢ range q₃) (range q₄)
    (fun (p : (ℕ × ℕ) × ℕ) j
        (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j * diagShape S₃ q₃ j)) =>
      dker (K := K) S₁ p.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 *
        dker (K := K) S₂ p.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₃ p.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₄ s j k) e123 (diag_eq_sum h₄ le_rfl)
  have e12345 := tprod_eq_sum
    (tprod (tprod (tprod (diag K S₁ q₁) (diag K S₂ q₂)) (diag K S₃ q₃)) (diag K S₄ q₄))
    (diag K S₅ q₅) (((range q₁ ×ˢ range q₂) ×ˢ range q₃) ×ˢ range q₄) (range q₅)
    (fun (p : ((ℕ × ℕ) × ℕ) × ℕ) j
        (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j * diagShape S₃ q₃ j *
          diagShape S₄ q₄ j)) =>
      dker (K := K) S₁ p.1.1.1 j
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).1 *
        dker (K := K) S₂ p.1.1.2 j
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).2 *
      dker (K := K) S₃ p.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₄ p.2 j (finProdFinEquiv.symm k).2)
    (fun s j k => dker (K := K) S₅ s j k) e1234 (diag_eq_sum h₅ le_rfl)
  rw [contract_of_sum _ ((((range q₁ ×ˢ range q₂) ×ˢ range q₃) ×ˢ range q₄) ×ˢ range q₅)
    (fun (p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) j
        (k : Fin (diagShape S₁ q₁ j * diagShape S₂ q₂ j * diagShape S₃ q₃ j *
          diagShape S₄ q₄ j * diagShape S₅ q₅ j)) =>
      dker (K := K) S₁ p.1.1.1.1 j (finProdFinEquiv.symm (finProdFinEquiv.symm
          (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).1).1 *
        dker (K := K) S₂ p.1.1.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm
          (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).1).2 *
      dker (K := K) S₃ p.1.1.2 j
        (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1).2 *
      dker (K := K) S₄ p.1.2 j (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 *
      dker (K := K) S₅ p.2 j (finProdFinEquiv.symm k).2) e12345,
    Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun s₁ hs₁ => Finset.sum_congr rfl fun s₂ hs₂ =>
    Finset.sum_congr rfl fun s₃ hs₃ => Finset.sum_congr rfl fun s₄ hs₄ =>
    Finset.sum_congr rfl fun s₅ hs₅ => Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.mem_range] at hs₁ hs₂ hs₃ hs₄ hs₅
  set x := ((i' j : Fin (n j)) : ℕ)
  rw [peel (S := S₅) hs₅ j (fun y z => κ j x
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1).2
      (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 (finProdFinEquiv.symm y).2 z *
      (dker (K := K) S₁ s₁ j
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1).1 *
        dker (K := K) S₂ s₂ j
          (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1).2 *
      dker (K := K) S₃ s₃ j (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 *
      dker (K := K) S₄ s₄ j (finProdFinEquiv.symm y).2)) _ (fun k => by simp only [kerMat5]; ring)]
  rw [peel (S := S₄) hs₄ j (fun y z => κ j x
      (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 (finProdFinEquiv.symm y).2 z
      (if j ∈ S₅ then s₅ else 0) *
      (dker (K := K) S₁ s₁ j (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).1 *
        dker (K := K) S₂ s₂ j (finProdFinEquiv.symm (finProdFinEquiv.symm y).1).2 *
      dker (K := K) S₃ s₃ j (finProdFinEquiv.symm y).2)) _ (fun k => by ring)]
  rw [peel (S := S₃) hs₃ j (fun y z => κ j x
      (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2 z
      (if j ∈ S₄ then s₄ else 0) (if j ∈ S₅ then s₅ else 0) *
      (dker (K := K) S₁ s₁ j (finProdFinEquiv.symm y).1 *
        dker (K := K) S₂ s₂ j (finProdFinEquiv.symm y).2)) _ (fun k => by ring)]
  rw [peel (S := S₂) hs₂ j (fun y z => κ j x y z (if j ∈ S₃ then s₃ else 0)
      (if j ∈ S₄ then s₄ else 0) (if j ∈ S₅ then s₅ else 0) *
      dker (K := K) S₁ s₁ j y) _ (fun k => by ring)]
  exact sum_dker hs₁ j (fun y => κ j x y (if j ∈ S₂ then s₂ else 0) (if j ∈ S₃ then s₃ else 0)
      (if j ∈ S₄ then s₄ else 0) (if j ∈ S₅ then s₅ else 0))

end Network

section Network2

variable (K) in
/-- 網（計画書 §1.2 の 1）：端子 `A₁, A₂` を中心 `C₁` に、端子 `B₁, B₂` を中心 `C₂` に線で結び、
`C₁–C₂` を大きさ `r` の線で結ぶ。 -/
def net (A₁ A₂ B₁ B₂ C₁ C₂ : J) (q₁ q₂ r q₄ q₅ : ℕ) :=
  tprod (tprod (tprod (tprod (wire K A₁ C₁ q₁) (wire K A₂ C₁ q₂)) (wire K C₁ C₂ r))
    (wire K B₁ C₂ q₄)) (wire K B₂ C₂ q₅)

/-- 網から分解されたテンソルを取り出す局所核：端子では恒等、`C₁` で `U`、`C₂` で `V` を縮約。 -/
def netKer (U V : ℕ → ℕ → ℕ → K) (A₁ A₂ B₁ B₂ C₁ C₂ : J) (j : J) (x c₁ c₂ c₃ c₄ c₅ : ℕ) : K :=
  if j = A₁ then (if x = c₁ then 1 else 0)
  else if j = A₂ then (if x = c₂ then 1 else 0)
  else if j = B₁ then (if x = c₄ then 1 else 0)
  else if j = B₂ then (if x = c₅ then 1 else 0)
  else if j = C₁ then U c₁ c₂ c₃
  else if j = C₂ then V c₄ c₅ c₃
  else 1

/-- 6 者の外で 1 になる関数の積。 -/
theorem prod_six {a b c d e f : J} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hcd : c ≠ d)
    (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) (g : J → K)
    (hg : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → j ≠ e → j ≠ f → g j = 1) :
    ∏ j, g j = g a * g b * g c * g d * g e * g f := by
  rw [← Finset.prod_subset (Finset.subset_univ ({a, b, c, d, e, f} : Finset J)) (fun j _ hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact hg j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2)]
  rw [prod_insert (by simp [hab, hac, had, hae, haf]), prod_insert (by simp [hbc, hbd, hbe, hbf]),
    prod_insert (by simp [hcd, hce, hcf]), prod_insert (by simp [hde, hdf]),
    prod_insert (by simp [hef]), prod_singleton]
  ring

theorem sum_delta_one {N k : ℕ} (hk : k < N) (F : ℕ → K) :
    ∑ h ∈ range N, (if k = h then 1 else 0) * F h = F k := by
  rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp
  · intro h _ hh; simp [Ne.symm hh]

/-- D2（計画書 §1.2 の 1）：切断 `{A₁, A₂} | {B₁, B₂}` に沿った大きさ `r` の分解
`T = Σ_{k<r} U(A₁, A₂; k) V(B₁, B₂; k)` を持つテンソルは、網 `net` の制限。
6 者が互いに異なり、端子の局所次元が線の大きさ以下のとき。 -/
theorem factor_restricts {n : J → ℕ} {A₁ A₂ B₁ B₂ C₁ C₂ : J} (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ B₁)
    (h14 : A₁ ≠ B₂) (h15 : A₁ ≠ C₁) (h16 : A₁ ≠ C₂) (h23 : A₂ ≠ B₁) (h24 : A₂ ≠ B₂)
    (h25 : A₂ ≠ C₁) (h26 : A₂ ≠ C₂) (h34 : B₁ ≠ B₂) (h35 : B₁ ≠ C₁) (h36 : B₁ ≠ C₂)
    (h45 : B₂ ≠ C₁) (h46 : B₂ ≠ C₂) (h56 : C₁ ≠ C₂)
    {q₁ q₂ r q₄ q₅ : ℕ} (hn₁ : n A₁ ≤ q₁) (hn₂ : n A₂ ≤ q₂) (hn₄ : n B₁ ≤ q₄) (hn₅ : n B₂ ≤ q₅)
    (U V : ℕ → ℕ → ℕ → K) (T : Tensor K n)
    (hT : ∀ i, T i = ∑ k ∈ range r, U (i A₁) (i A₂) k * V (i B₁) (i B₂) k) :
    Restricts T (net K A₁ A₂ B₁ B₂ C₁ C₂ q₁ q₂ r q₄ q₅) := by
  refine ⟨kerMat5 (n := n) (m₁ := diagShape {A₁, C₁} q₁) (m₂ := diagShape {A₂, C₁} q₂)
    (m₃ := diagShape {C₁, C₂} r) (m₄ := diagShape {B₁, C₂} q₄) (m₅ := diagShape {B₂, C₂} q₅)
    (netKer U V A₁ A₂ B₁ B₂ C₁ C₂), fun i' => ?_⟩
  unfold net wire
  rw [contract_tprod5_diag ⟨A₁, by simp⟩ ⟨A₂, by simp⟩ ⟨C₁, by simp⟩ ⟨B₁, by simp⟩
    ⟨B₂, by simp⟩, hT]
  have x1 : ((i' A₁ : Fin (n A₁)) : ℕ) < q₁ := lt_of_lt_of_le (i' A₁).2 hn₁
  have x2 : ((i' A₂ : Fin (n A₂)) : ℕ) < q₂ := lt_of_lt_of_le (i' A₂).2 hn₂
  have x4 : ((i' B₁ : Fin (n B₁)) : ℕ) < q₄ := lt_of_lt_of_le (i' B₁).2 hn₄
  have x5 : ((i' B₂ : Fin (n B₂)) : ℕ) < q₅ := lt_of_lt_of_le (i' B₂).2 hn₅
  have hP : ∀ s₁ s₂ s₃ s₄ s₅ : ℕ,
      ∏ j, netKer U V A₁ A₂ B₁ B₂ C₁ C₂ j (i' j) (if j ∈ ({A₁, C₁} : Finset J) then s₁ else 0)
        (if j ∈ ({A₂, C₁} : Finset J) then s₂ else 0) (if j ∈ ({C₁, C₂} : Finset J) then s₃ else 0)
        (if j ∈ ({B₁, C₂} : Finset J) then s₄ else 0) (if j ∈ ({B₂, C₂} : Finset J) then s₅ else 0)
      = (if ((i' B₂ : Fin (n B₂)) : ℕ) = s₅ then 1 else 0) *
        ((if ((i' B₁ : Fin (n B₁)) : ℕ) = s₄ then 1 else 0) *
        ((if ((i' A₂ : Fin (n A₂)) : ℕ) = s₂ then 1 else 0) *
        ((if ((i' A₁ : Fin (n A₁)) : ℕ) = s₁ then 1 else 0) * (U s₁ s₂ s₃ * V s₄ s₅ s₃)))) := by
    intro s₁ s₂ s₃ s₄ s₅
    rw [prod_six h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56 _
      (fun j a1 a2 b1 b2 c1 c2 => by simp [netKer, a1, a2, b1, b2, c1, c2])]
    simp only [netKer, if_true, mem_insert, mem_singleton, true_or, or_true, h12, h13, h14, h15,
      h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56, Ne.symm h12, Ne.symm h13,
      Ne.symm h14, Ne.symm h15, Ne.symm h16, Ne.symm h23, Ne.symm h24, Ne.symm h25,
      Ne.symm h26, Ne.symm h34, Ne.symm h35, Ne.symm h36, Ne.symm h45, Ne.symm h46,
      Ne.symm h56, if_false, or_self]
    ring
  simp only [hP, sum_delta_one x5, sum_delta_one x4, ← Finset.mul_sum, sum_delta_one x2,
    sum_delta_one x1]

end Network2

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 線の値の上界（大きさ 0 の線も含む）：`F(E_{ab}(q)) ≤ q^{d(a,b)}`。 -/
theorem F_wire_le (a b : J) (q : ℕ) : P.F (wire K a b q) ≤ (q : ℝ) ^ P.d a b := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 : wire K a b 0 = 0 := by
      funext i
      exfalso
      have := (i a).2
      simp [diagShape] at this
    rw [h0, P.zero]
    exact Real.rpow_nonneg (by norm_num) _
  · exact (P.F_wire_eq_rpow a b hq).le
/-- 網の値の上界（計画書 §1.2 の 2）。 -/
theorem F_net_le (A₁ A₂ B₁ B₂ C₁ C₂ : J) (q₁ q₂ r q₄ q₅ : ℕ) :
    P.F (net K A₁ A₂ B₁ B₂ C₁ C₂ q₁ q₂ r q₄ q₅) ≤
      (q₁ : ℝ) ^ P.d A₁ C₁ * (q₂ : ℝ) ^ P.d A₂ C₁ * (r : ℝ) ^ P.d C₁ C₂ *
        (q₄ : ℝ) ^ P.d B₁ C₂ * (q₅ : ℝ) ^ P.d B₂ C₂ := by
  unfold net
  rw [P.mul, P.mul, P.mul, P.mul]
  have w1 := P.F_wire_le A₁ C₁ q₁
  have w2 := P.F_wire_le A₂ C₁ q₂
  have w3 := P.F_wire_le C₁ C₂ r
  have w4 := P.F_wire_le B₁ C₂ q₄
  have w5 := P.F_wire_le B₂ C₂ q₅
  have n1 := P.nonneg (wire K A₁ C₁ q₁)
  have n2 := P.nonneg (wire K A₂ C₁ q₂)
  have n3 := P.nonneg (wire K C₁ C₂ r)
  have n4 := P.nonneg (wire K B₁ C₂ q₄)
  have n5 := P.nonneg (wire K B₂ C₂ q₅)
  have r2 : (0 : ℝ) ≤ (q₂ : ℝ) ^ P.d A₂ C₁ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have r3 : (0 : ℝ) ≤ (r : ℝ) ^ P.d C₁ C₂ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have r4 : (0 : ℝ) ≤ (q₄ : ℝ) ^ P.d B₁ C₂ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have r5 : (0 : ℝ) ≤ (q₅ : ℝ) ^ P.d B₂ C₂ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul w1 w2 n2 (n1.trans w1)) w3 n3
    (by positivity)) w4 n4 (by positivity)) w5 n5 (by positivity)

end SpectralPoint

/-! ## 3. 有限の交差の不等式（計画書 D3、§1.2 の 1–3） -/

section Finite

variable (K) in
/-- 交差の分解（原典 Theorem "Shifted crossing" の等式 `E_{X+X-}(a) ⊗ E_{Y+Y-}(b) = TP + TM` を、
添字 `(I, I', α, α') ↔ (X+, X-, Y+, Y-)` の成分で書いたもの）。
`TP = Σ_{k<rP} UP[(I,α),k] VP[(I',α'),k]` は切断 `X+Y+ | X-Y-` に沿った大きさ `rP` の分解、
`TM = Σ_{k<rM} UM[(I,α'),k] VM[(I',α),k]` は切断 `X+Y- | X-Y+` に沿った大きさ `rM` の分解。
テンソルだけの主張で、当事者の集合も spectral point も出てこない。 -/
def CrossDecomp (a b rP rM : ℕ) : Prop :=
  ∃ UP VP UM VM : ℕ → ℕ → ℕ → K, ∀ I I' α α' : ℕ, I < a → I' < a → α < b → α' < b →
    (if I = I' ∧ α = α' then (1 : K) else 0) =
      ∑ k ∈ range rP, UP I α k * VP I' α' k + ∑ k ∈ range rM, UM I α' k * VM I' α k

theorem val_fst_of_not_mem {S₁ S₂ : Finset J} {a b : ℕ} {j : J} (h : j ∉ S₂)
    (x : Fin (diagShape S₁ a j * diagShape S₂ b j)) : ((finProdFinEquiv.symm x).1 : ℕ) = x := by
  have e : diagShape S₂ b j = 1 := by simp [diagShape, h]
  show (x : ℕ) / diagShape S₂ b j = x
  exact (congrArg (fun t => (x : ℕ) / t) e).trans (Nat.div_one _)

theorem val_snd_of_not_mem {S₁ S₂ : Finset J} {a b : ℕ} {j : J} (h : j ∉ S₁)
    (x : Fin (diagShape S₁ a j * diagShape S₂ b j)) : ((finProdFinEquiv.symm x).2 : ℕ) = x := by
  have e : diagShape S₁ a j = 1 := by simp [diagShape, h]
  show (x : ℕ) % diagShape S₂ b j = x
  apply Nat.mod_eq_of_lt
  calc (x : ℕ) < diagShape S₁ a j * diagShape S₂ b j := x.2
    _ = diagShape S₂ b j := by rw [e, one_mul]

/-- D3：有限の交差の不等式（計画書 §1.2 の 1–3、極限を取る前）。端子 `X±, Y±` と中心 `p, q` が
互いに異なり、端子と中心 `p', q'` も互いに異なるとき、交差の分解があれば
`a^{d(X+,X-)} b^{d(Y+,Y-)} ≤ a^{d(X+,p)+d(X-,q)} b^{d(Y+,p)+d(Y-,q)} rP^{d(p,q)}
  + a^{d(X+,p')+d(X-,q')} b^{d(Y-,p')+d(Y+,q')} rM^{d(p',q')}`。 -/
theorem crossing_finite (P : SpectralPoint K J) {Xp Xm Yp Ym p q p' q' : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) (hM : [Xp, Xm, Yp, Ym, p', q'].Nodup)
    {a b rP rM : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hD : CrossDecomp K a b rP rM) :
    (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym ≤
      (a : ℝ) ^ (P.d Xp p + P.d Xm q) * (b : ℝ) ^ (P.d Yp p + P.d Ym q) * (rP : ℝ) ^ P.d p q +
      (a : ℝ) ^ (P.d Xp p' + P.d Xm q') * (b : ℝ) ^ (P.d Ym p' + P.d Yp q') *
        (rM : ℝ) ^ P.d p' q' := by
  obtain ⟨UP, VP, UM, VM, hUV⟩ := hD
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hP hM
  obtain ⟨⟨x12, x13, x14, x15, x16⟩, ⟨x23, x24, x25, x26⟩, ⟨x34, x35, x36⟩, ⟨x45, x46⟩,
    ⟨x56, -⟩⟩ := hP
  obtain ⟨⟨-, -, -, y15, y16⟩, ⟨-, -, y25, y26⟩, ⟨-, y35, y36⟩, ⟨y45, y46⟩, ⟨y56, -⟩⟩ := hM
  let TP : Tensor K (fun j => diagShape {Xp, Xm} a j * diagShape {Yp, Ym} b j) :=
    fun i => ∑ k ∈ range rP, UP (i Xp) (i Yp) k * VP (i Xm) (i Ym) k
  let TM : Tensor K (fun j => diagShape {Xp, Xm} a j * diagShape {Yp, Ym} b j) :=
    fun i => ∑ k ∈ range rM, UM (i Xp) (i Ym) k * VM (i Xm) (i Yp) k
  have nXp : diagShape {Xp, Xm} a Xp * diagShape {Yp, Ym} b Xp ≤ a := by
    simp [diagShape, x13, x14]
  have nXm : diagShape {Xp, Xm} a Xm * diagShape {Yp, Ym} b Xm ≤ a := by
    simp [diagShape, x23, x24]
  have nYp : diagShape {Xp, Xm} a Yp * diagShape {Yp, Ym} b Yp ≤ b := by
    simp [diagShape, Ne.symm x13, Ne.symm x23]
  have nYm : diagShape {Xp, Xm} a Ym * diagShape {Yp, Ym} b Ym ≤ b := by
    simp [diagShape, Ne.symm x14, Ne.symm x24]
  have hsplit : tprod (wire K Xp Xm a) (wire K Yp Ym b) = TP + TM := by
    funext i
    have bXp : ((i Xp : Fin _) : ℕ) < a := lt_of_lt_of_le (i Xp).2 nXp
    have bXm : ((i Xm : Fin _) : ℕ) < a := lt_of_lt_of_le (i Xm).2 nXm
    have bYp : ((i Yp : Fin _) : ℕ) < b := lt_of_lt_of_le (i Yp).2 nYp
    have bYm : ((i Ym : Fin _) : ℕ) < b := lt_of_lt_of_le (i Ym).2 nYm
    simp only [tprod, wire_apply, Pi.add_apply, TP, TM]
    rw [val_fst_of_not_mem (S₁ := {Xp, Xm}) (by simp [x13, x14]) (i Xp),
      val_fst_of_not_mem (S₁ := {Xp, Xm}) (by simp [x23, x24]) (i Xm),
      val_snd_of_not_mem (S₂ := {Yp, Ym}) (by simp [Ne.symm x13, Ne.symm x23]) (i Yp),
      val_snd_of_not_mem (S₂ := {Yp, Ym}) (by simp [Ne.symm x14, Ne.symm x24]) (i Ym),
      ← hUV _ _ _ _ bXp bXm bYp bYm]
    by_cases e1 : ((i Xp : Fin _) : ℕ) = i Xm <;> by_cases e2 : ((i Yp : Fin _) : ℕ) = i Ym <;>
      simp [e1, e2]
  have hF : P.F (tprod (wire K Xp Xm a) (wire K Yp Ym b)) =
      (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym := by
    rw [P.mul, P.F_wire_eq_rpow _ _ ha, P.F_wire_eq_rpow _ _ hb]
  have h1 : P.F TP ≤ (a : ℝ) ^ P.d Xp p * (b : ℝ) ^ P.d Yp p * (rP : ℝ) ^ P.d p q *
      (a : ℝ) ^ P.d Xm q * (b : ℝ) ^ P.d Ym q :=
    (P.mono _ _ (factor_restricts x13 x12 x14 x15 x16 (Ne.symm x23) x34 x35 x36 x24 x25 x26
      x45 x46 x56 nXp nYp nXm nYm UP VP TP (fun _ => rfl))).trans (P.F_net_le _ _ _ _ _ _ _ _ _ _ _)
  have h2 : P.F TM ≤ (a : ℝ) ^ P.d Xp p' * (b : ℝ) ^ P.d Ym p' * (rM : ℝ) ^ P.d p' q' *
      (a : ℝ) ^ P.d Xm q' * (b : ℝ) ^ P.d Yp q' :=
    (P.mono _ _ (factor_restricts x14 x12 x13 y15 y16 (Ne.symm x24) (Ne.symm x34) y45 y46 x23
      y25 y26 y35 y36 y56 nXp nYm nXm nYp UM VM TM (fun _ => rfl))).trans
      (P.F_net_le _ _ _ _ _ _ _ _ _ _ _)
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  rw [← hF, hsplit]
  refine (P.F_add_le _ _).trans (add_le_add (h1.trans_eq ?_) (h2.trans_eq ?_)) <;>
    rw [Real.rpow_add ha0, Real.rpow_add hb0] <;> ring

end Finite

/-! ## 4. 極限（計画書 D3–D4、§1.2 の 4–5） -/

section Limit

open Filter Topology

theorem logb_rpow3 {A B R : ℝ} (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) (x y z : ℝ) :
    Real.logb 2 (A ^ x * B ^ y * R ^ z) =
      x * Real.logb 2 A + y * Real.logb 2 B + z * Real.logb 2 R := by
  rw [Real.logb_mul (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hA x)
      (Real.rpow_pos_of_pos hB y)) 1 |>.ne' |> fun h => by simpa using h)
      (Real.rpow_pos_of_pos hR z).ne',
    Real.logb_mul (Real.rpow_pos_of_pos hA x).ne' (Real.rpow_pos_of_pos hB y).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hA, Real.logb_rpow_eq_mul_logb_of_pos hB,
    Real.logb_rpow_eq_mul_logb_of_pos hR]

/-- 有限の交差の不等式の 2 を底とする対数（`Y + Z ≤ 2 max(Y, Z)`）。 -/
theorem log_le_of_rpow {A B R R' : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hR : 1 ≤ R) (hR' : 1 ≤ R')
    {x y e₁ e₂ e₃ f₁ f₂ f₃ : ℝ}
    (h : A ^ x * B ^ y ≤ A ^ e₁ * B ^ e₂ * R ^ e₃ + A ^ f₁ * B ^ f₂ * R' ^ f₃) :
    x * Real.logb 2 A + y * Real.logb 2 B ≤
      1 + max (e₁ * Real.logb 2 A + e₂ * Real.logb 2 B + e₃ * Real.logb 2 R)
        (f₁ * Real.logb 2 A + f₂ * Real.logb 2 B + f₃ * Real.logb 2 R') := by
  have pA : 0 < A := by linarith
  have pB : 0 < B := by linarith
  have pR : 0 < R := by linarith
  have pR' : 0 < R' := by linarith
  have hL : x * Real.logb 2 A + y * Real.logb 2 B = Real.logb 2 (A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ)) := by
    rw [logb_rpow3 pA pB one_pos]; simp
  have hY := logb_rpow3 pA pB pR e₁ e₂ e₃
  have hZ := logb_rpow3 pA pB pR' f₁ f₂ f₃
  have l0 : 0 < A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ) := by
    simp only [Real.rpow_zero, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos pA x) (Real.rpow_pos_of_pos pB y)
  have y0 : 0 < A ^ e₁ * B ^ e₂ * R ^ e₃ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos pA _) (Real.rpow_pos_of_pos pB _))
      (Real.rpow_pos_of_pos pR _)
  have z0 : 0 < A ^ f₁ * B ^ f₂ * R' ^ f₃ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos pA _) (Real.rpow_pos_of_pos pB _))
      (Real.rpow_pos_of_pos pR' _)
  have h' : A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ) ≤
      A ^ e₁ * B ^ e₂ * R ^ e₃ + A ^ f₁ * B ^ f₂ * R' ^ f₃ := by
    simpa only [Real.rpow_zero, mul_one] using h
  rw [hL]
  rcases le_total (A ^ e₁ * B ^ e₂ * R ^ e₃) (A ^ f₁ * B ^ f₂ * R' ^ f₃) with hYZ | hYZ
  · have h2 : A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ) ≤ 2 * (A ^ f₁ * B ^ f₂ * R' ^ f₃) := by linarith
    have := Real.logb_le_logb_of_le one_lt_two l0 h2
    rw [Real.logb_mul two_ne_zero z0.ne', Real.logb_self_eq_one one_lt_two, hZ] at this
    exact this.trans ((add_le_add_iff_left 1).mpr (le_max_right _ _))
  · have h2 : A ^ x * B ^ y * (1 : ℝ) ^ (0 : ℝ) ≤ 2 * (A ^ e₁ * B ^ e₂ * R ^ e₃) := by linarith
    have := Real.logb_le_logb_of_le one_lt_two l0 h2
    rw [Real.logb_mul two_ne_zero y0.ne', Real.logb_self_eq_one one_lt_two, hY] at this
    exact this.trans ((add_le_add_iff_left 1).mpr (le_max_left _ _))

/-- 極限の段（実数だけの主張）：`n` 倍の不等式が十分大きい `n` で成り立ち、`A n / n → t`、
`B n / n → u` なら、極限の不等式が成り立つ。 -/
theorem limit_step {A B : ℕ → ℝ} {t u x y e₁ e₂ f₁ f₂ c₁ c₂ : ℝ}
    (hA : Tendsto (fun n : ℕ => A n / n) atTop (𝓝 t))
    (hB : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 u))
    (h : ∀ᶠ n : ℕ in atTop, x * A n + y * B n ≤
      1 + max (e₁ * A n + e₂ * B n + n * c₁) (f₁ * A n + f₂ * B n + n * c₂)) :
    x * t + y * u ≤ max (e₁ * t + e₂ * u + c₁) (f₁ * t + f₂ * u + c₂) := by
  have key : ∀ᶠ n : ℕ in atTop, x * (A n / n) + y * (B n / n) ≤
      1 / (n : ℝ) + max (e₁ * (A n / n) + e₂ * (B n / n) + c₁)
        (f₁ * (A n / n) + f₂ * (B n / n) + c₂) := by
    filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
    have l : x * (A n / n) + y * (B n / n) = (x * A n + y * B n) / n := by ring
    have e : ∀ p q c : ℝ, p * (A n / n) + q * (B n / n) + c = (p * A n + q * B n + n * c) / n :=
      fun p q c => by field_simp
    rw [l, e, e, max_div_div_right hn0.le, ← add_div]
    exact div_le_div_of_nonneg_right hn hn0.le
  have hr := tendsto_one_div_atTop_nhds_zero_nat.add
    (Tendsto.max (((hA.const_mul e₁).add (hB.const_mul e₂)).add_const c₁)
      (((hA.const_mul f₁).add (hB.const_mul f₂)).add_const c₂))
  rw [zero_add] at hr
  exact le_of_tendsto_of_tendsto ((hA.const_mul x).add (hB.const_mul y)) hr key

variable (K) in
/-- 1 つの `(t, u, δ)` での「ずらした交差」（原典 Theorem "Shifted crossing" の主張を、規模
`Λ_n` の代わりに `n`、階数の代わりに明示の分解で書いたもの）：局所次元 `a n, b n` と切断の大きさ
`r₊ n, r₋ n` の列があって、各 `n` で交差の分解 `CrossDecomp` があり、
`log₂ a n / n → t`、`log₂ b n / n → u`、どの `ε > 0` でも十分大きい `n` で
`log₂ r₊ n ≤ n (√(t²+u²+δ) + ε)`、`log₂ r₋ n ≤ n (√(t²+u²-δ) + ε)`。
テンソルの族だけの主張で、spectral point は出てこない。 -/
def ShiftedAt (t u δ : ℝ) : Prop :=
  ∃ a b rP rM : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ 1 ≤ b n ∧ 1 ≤ rP n ∧ 1 ≤ rM n) ∧
    (∀ n, CrossDecomp K (a n) (b n) (rP n) (rM n)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (a n) / n) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (b n) / n) atTop (𝓝 u) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.logb 2 (rP n) ≤ n * (√(t ^ 2 + u ^ 2 + δ) + ε)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.logb 2 (rM n) ≤ n * (√(t ^ 2 + u ^ 2 - δ) + ε))

/-- D4：1 つの `(t, u, δ)` でずらした交差が成り立てば、どの spectral point の距離も、互いに異なる
当事者についてその `(t, u, δ)` での交差の 8 点不等式を満たす（計画書 §1.2 の 4–5）。 -/
theorem crossingAt_of_shiftedAt (P : SpectralPoint K J) {Xp Xm Yp Ym p q p' q' : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) (hM : [Xp, Xm, Yp, Ym, p', q'].Nodup) {t u δ : ℝ}
    (hS : ShiftedAt K t u δ) :
    t * P.d Xp Xm + u * P.d Yp Ym ≤
      max (t * (P.d Xp p + P.d Xm q) + u * (P.d Yp p + P.d Ym q) +
            √(t ^ 2 + u ^ 2 + δ) * P.d p q)
          (t * (P.d Xp p' + P.d Xm q') + u * (P.d Ym p' + P.d Yp q') +
            √(t ^ 2 + u ^ 2 - δ) * P.d p' q') := by
  obtain ⟨a, b, rP, rM, h1, hD, ha, hb, hrP, hrM⟩ := hS
  set s₁ := √(t ^ 2 + u ^ 2 + δ)
  set s₂ := √(t ^ 2 + u ^ 2 - δ)
  have c₀ := P.d_nonneg p q
  have c₀' := P.d_nonneg p' q'
  have step : ∀ ε > 0, P.d Xp Xm * t + P.d Yp Ym * u ≤
      max ((P.d Xp p + P.d Xm q) * t + (P.d Yp p + P.d Ym q) * u + (s₁ + ε) * P.d p q)
        ((P.d Xp p' + P.d Xm q') * t + (P.d Ym p' + P.d Yp q') * u + (s₂ + ε) * P.d p' q') := by
    intro ε hε
    refine limit_step ha hb ?_
    filter_upwards [hrP ε hε, hrM ε hε] with n e1 e2
    obtain ⟨ha1, hb1, hr1, hr2⟩ := h1 n
    have fin := crossing_finite P hP hM ha1 hb1 (hD n)
    have lg := log_le_of_rpow (Nat.one_le_cast.mpr ha1) (Nat.one_le_cast.mpr hb1)
      (Nat.one_le_cast.mpr hr1) (Nat.one_le_cast.mpr hr2) fin
    refine lg.trans ((add_le_add_iff_left 1).mpr (max_le_max ?_ ?_))
    · have := mul_le_mul_of_nonneg_left e1 c₀
      nlinarith
    · have := mul_le_mul_of_nonneg_left e2 c₀'
      nlinarith
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  set D := P.d p q + P.d p' q'
  have hD1 : 0 < D + 1 := by linarith
  set ε := ε' / (D + 1)
  have hε : 0 < ε := div_pos hε' hD1
  have hεD : ε * (D + 1) = ε' := by simp only [ε]; field_simp
  have k1 : ε * P.d p q ≤ ε' := by
    rw [← hεD]; exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have k2 : ε * P.d p' q' ≤ ε' := by
    rw [← hεD]; exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hs := step ε hε
  refine hs.trans_eq' (by ring) |>.trans (max_le ?_ ?_)
  · have := le_max_left (t * (P.d Xp p + P.d Xm q) + u * (P.d Yp p + P.d Ym q) + s₁ * P.d p q)
      (t * (P.d Xp p' + P.d Xm q') + u * (P.d Ym p' + P.d Yp q') + s₂ * P.d p' q')
    nlinarith
  · have := le_max_right (t * (P.d Xp p + P.d Xm q) + u * (P.d Yp p + P.d Ym q) + s₁ * P.d p q)
      (t * (P.d Xp p' + P.d Xm q') + u * (P.d Ym p' + P.d Yp q') + s₂ * P.d p' q')
    nlinarith

end Limit

/-! ## 5. 交差の不等式（計画書 D4）、自明な領域、実体 -/

section Crossing

open Filter Topology

variable {X : Type*}

/-- 写し（元：CurvatureMetric.lean の `Crossing`）。 -/
def Crossing (d : X → X → ℝ) : Prop :=
  ∀ (Xp Xm Yp Ym p q p' q' : X) (t u δ : ℝ), 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    t * d Xp Xm + u * d Yp Ym ≤
      max (t * (d Xp p + d Xm q) + u * (d Yp p + d Ym q) + √(t ^ 2 + u ^ 2 + δ) * d p q)
          (t * (d Xp p' + d Xm q') + u * (d Ym p' + d Yp q') + √(t ^ 2 + u ^ 2 - δ) * d p' q')

/-- `Crossing` を、端子と中心が互いに異なる配置だけに限ったもの（原典に無い限定：当事者の重なり
（計画書 D1、comapPoint による併合）は未実装のため）。 -/
def CrossingDistinct (d : X → X → ℝ) : Prop :=
  ∀ (Xp Xm Yp Ym p q p' q' : X) (t u δ : ℝ), [Xp, Xm, Yp, Ym, p, q].Nodup →
    [Xp, Xm, Yp, Ym, p', q'].Nodup → 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    t * d Xp Xm + u * d Yp Ym ≤
      max (t * (d Xp p + d Xm q) + u * (d Yp p + d Ym q) + √(t ^ 2 + u ^ 2 + δ) * d p q)
          (t * (d Xp p' + d Xm q') + u * (d Ym p' + d Yp q') + √(t ^ 2 + u ^ 2 - δ) * d p' q')

theorem Crossing.distinct {d : X → X → ℝ} (h : Crossing d) : CrossingDistinct d :=
  fun Xp Xm Yp Ym p q p' q' t u δ _ _ ht hu h1 h2 => h Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2

/-- 自明な領域の代数の核：4 本の三角不等式と `0 ≤ d(p,q), d(p',q')` だけから、`2tu ≤ |δ|` なら
8 点不等式が出る。 -/
theorem crossing_trivial_core {D₁ D₂ a₁ a₂ b₁ b₂ c a₁' a₂' b₁' b₂' c' t u δ : ℝ}
    (k₁ : D₁ ≤ a₁ + c + a₂) (k₂ : D₂ ≤ b₁ + c + b₂) (k₃ : D₁ ≤ a₁' + c' + a₂')
    (k₄ : D₂ ≤ b₂' + c' + b₁') (hc : 0 ≤ c) (hc' : 0 ≤ c') (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : 2 * t * u ≤ |δ|) :
    t * D₁ + u * D₂ ≤
      max (t * (a₁ + a₂) + u * (b₁ + b₂) + √(t ^ 2 + u ^ 2 + δ) * c)
        (t * (a₁' + a₂') + u * (b₁' + b₂') + √(t ^ 2 + u ^ 2 - δ) * c') := by
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ] at h
    have hs : t + u ≤ √(t ^ 2 + u ^ 2 + δ) := Real.le_sqrt_of_sq_le (by nlinarith)
    refine le_max_of_le_left ?_
    nlinarith [mul_le_mul_of_nonneg_left k₁ ht, mul_le_mul_of_nonneg_left k₂ hu,
      mul_le_mul_of_nonneg_right hs hc]
  · rw [abs_of_neg hδ] at h
    have hs : t + u ≤ √(t ^ 2 + u ^ 2 - δ) := Real.le_sqrt_of_sq_le (by nlinarith)
    refine le_max_of_le_right ?_
    nlinarith [mul_le_mul_of_nonneg_left k₃ ht, mul_le_mul_of_nonneg_left k₄ hu,
      mul_le_mul_of_nonneg_right hs hc']

/-- 自明な領域（仮定なし）：どの spectral point の距離も、互いに異なる当事者について、
`2tu ≤ |δ|` なら交差の 8 点不等式を三角不等式だけで満たす。 -/
theorem crossing_trivial_spectral (P : SpectralPoint K J) {Xp Xm Yp Ym p q p' q' : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) (hM : [Xp, Xm, Yp, Ym, p', q'].Nodup) {t u δ : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : 2 * t * u ≤ |δ|) :
    t * P.d Xp Xm + u * P.d Yp Ym ≤
      max (t * (P.d Xp p + P.d Xm q) + u * (P.d Yp p + P.d Ym q) +
            √(t ^ 2 + u ^ 2 + δ) * P.d p q)
          (t * (P.d Xp p' + P.d Xm q') + u * (P.d Ym p' + P.d Yp q') +
            √(t ^ 2 + u ^ 2 - δ) * P.d p' q') := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hP hM
  obtain ⟨⟨x12, x13, x14, x15, x16⟩, ⟨x23, x24, x25, x26⟩, ⟨x34, x35, x36⟩, ⟨x45, x46⟩,
    ⟨x56, -⟩⟩ := hP
  obtain ⟨⟨-, -, -, y15, y16⟩, ⟨-, -, y25, y26⟩, ⟨-, y35, y36⟩, ⟨y45, y46⟩, ⟨y56, -⟩⟩ := hM
  -- `a → b → c → e` の 3 段の三角不等式
  have tri3 : ∀ {a b c e : J}, a ≠ b → b ≠ c → a ≠ c → c ≠ e → b ≠ e → a ≠ e →
      P.d a e ≤ P.d a b + P.d b c + P.d c e := fun hab hbc hac hce hbe hae =>
    (P.d_triangle hab hbe hae).trans (by linarith [P.d_triangle hbc hce hbe])
  have k₁ : P.d Xp Xm ≤ P.d Xp p + P.d p q + P.d Xm q := by
    rw [P.d_comm Xm q]; exact tri3 x15 x56 x16 (Ne.symm x26) (Ne.symm x25) x12
  have k₂ : P.d Yp Ym ≤ P.d Yp p + P.d p q + P.d Ym q := by
    rw [P.d_comm Ym q]; exact tri3 x35 x56 x36 (Ne.symm x46) (Ne.symm x45) x34
  have k₃ : P.d Xp Xm ≤ P.d Xp p' + P.d p' q' + P.d Xm q' := by
    rw [P.d_comm Xm q']; exact tri3 y15 y56 y16 (Ne.symm y26) (Ne.symm y25) x12
  have k₄ : P.d Yp Ym ≤ P.d Yp q' + P.d p' q' + P.d Ym p' := by
    rw [P.d_comm p' q', P.d_comm Ym p']
    exact tri3 y36 (Ne.symm y56) y35 (Ne.symm y45) (Ne.symm y46) x34
  exact crossing_trivial_core k₁ k₂ k₃ k₄ (P.d_nonneg p q) (P.d_nonneg p' q') ht hu h

variable (K) in
/-- ずらした交差（全範囲 `-(t²+u²) < δ < t²+u²`）。
実体待ち：原典 Theorem "Shifted crossing" の構成（計画書 A4/A5/B1/B2 と C1–C4）が Lean で
証明されれば実体になる。この版の明示の分解の形（`CrossDecomp`）での構成が要る。 -/
def ShiftedCrossing : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ShiftedAt K t u δ

variable (K) in
/-- ずらした交差の中身のある範囲 `-2tu < δ < 2tu` だけの版。
実体待ち：`ShiftedCrossing` と同じ（原典 Theorem "Shifted crossing" の構成の Lean 化）。
`ShiftedCrossing K → ShiftedCrossingCore K` は `ShiftedCrossing.core`。 -/
def ShiftedCrossingCore : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(2 * t * u) < δ → δ < 2 * t * u → ShiftedAt K t u δ

theorem ShiftedCrossing.core (h : ShiftedCrossing K) : ShiftedCrossingCore K := by
  intro t u δ ht hu h1 h2
  have hS : 2 * t * u ≤ t ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (t - u)]
  exact h t u δ ht hu (by linarith) (by linarith)

/-- D4（範囲を絞った版）：中身のある範囲だけのずらした交差から、全範囲の交差の不等式が出る
（自明な領域は `crossing_trivial_spectral`）。互いに異なる当事者に限る。 -/
theorem crossing_of_shiftedCore (h : ShiftedCrossingCore K) (P : SpectralPoint K J) :
    CrossingDistinct P.d := by
  intro Xp Xm Yp Ym p q p' q' t u δ hP hM ht hu _ _
  by_cases hδ : 2 * t * u ≤ |δ|
  · exact crossing_trivial_spectral P hP hM ht.le hu.le hδ
  · rw [not_le, abs_lt] at hδ
    exact crossingAt_of_shiftedAt P hP hM (h t u δ ht hu hδ.1 hδ.2)

/-- D4：ずらした交差が成り立てば、どの spectral point の距離も（互いに異なる当事者について）
交差の不等式を満たす。 -/
theorem crossing_of_shifted (h : ShiftedCrossing K) (P : SpectralPoint K J) :
    CrossingDistinct P.d :=
  crossing_of_shiftedCore h.core P

/-! ### 実体：自明な分解 -/

theorem mul_add_eq_iff {b I I' α α' : ℕ} (hα : α < b) (hα' : α' < b) :
    I * b + α = I' * b + α' ↔ I = I' ∧ α = α' := by
  constructor
  · intro h
    have hb : 0 < b := by omega
    have h1 : (α + I * b) / b = (α' + I' * b) / b := by rw [add_comm α, add_comm α', h]
    have h2 : (α + I * b) % b = (α' + I' * b) % b := by rw [add_comm α, add_comm α', h]
    rw [Nat.add_mul_div_right _ _ hb, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hα,
      Nat.div_eq_of_lt hα'] at h1
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hα,
      Nat.mod_eq_of_lt hα'] at h2
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem mul_add_lt {a b I α : ℕ} (hI : I < a) (hα : α < b) : I * b + α < a * b := by
  calc I * b + α < I * b + b := by omega
    _ = (I + 1) * b := by ring
    _ ≤ a * b := Nat.mul_le_mul_right _ (by omega)

variable (K) in
/-- 自明な分解（切断 `X+Y+ | X-Y-` を全部の添字 `ab` で通し、`T₋ = 0`）。 -/
theorem crossDecomp_trivial (a b : ℕ) : CrossDecomp K a b (a * b) 1 := by
  refine ⟨fun I α k => if k = I * b + α then 1 else 0, fun I' α' k => if k = I' * b + α' then 1 else 0,
    fun _ _ _ => 0, fun _ _ _ => 0, fun I I' α α' hI _ hα hα' => ?_⟩
  rw [Finset.sum_eq_single_of_mem (I * b + α) (mem_range.mpr (mul_add_lt hI hα))
    (fun k _ hk => by simp [hk])]
  simp only [if_true, one_mul, mul_zero, sum_const_zero, add_zero]
  exact if_congr (mul_add_eq_iff hα hα').symm rfl rfl

variable (K) in
/-- 自明な分解（鏡像：切断 `X+Y- | X-Y+` を全部の添字 `ab` で通し、`T₊ = 0`）。 -/
theorem crossDecomp_trivial' (a b : ℕ) : CrossDecomp K a b 1 (a * b) := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun I α' k => if k = I * b + α' then 1 else 0,
    fun I' α k => if k = I' * b + α then 1 else 0, fun I I' α α' hI _ hα hα' => ?_⟩
  rw [Finset.sum_eq_single_of_mem (I * b + α') (mem_range.mpr (mul_add_lt hI hα'))
    (fun k _ hk => by simp [hk])]
  simp only [if_true, one_mul, zero_mul, sum_const_zero, zero_add]
  rw [if_congr ((mul_add_eq_iff hα' hα).trans (and_congr_right fun _ => eq_comm)).symm rfl rfl]

/-- 自明な分解での有限の交差の不等式は三角不等式から出るものと同じ形（無矛盾の確認）：
`r₊ = ab`、`r₋ = 1` を `crossing_finite` に入れると第 2 項は `a^{…} b^{…}` だけ、第 1 項は
`a^{d(X+,p)+d(p,q)+d(X-,q)} b^{d(Y+,p)+d(p,q)+d(Y-,q)}` で、これは 3 段の三角不等式
`d(X+,X-) ≤ d(X+,p)+d(p,q)+d(q,X-)` から単独で左辺以上になる。 -/
theorem crossing_finite_trivial (P : SpectralPoint K J) {Xp Xm Yp Ym p q p' q' : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) (hM : [Xp, Xm, Yp, Ym, p', q'].Nodup)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym ≤
      (a : ℝ) ^ (P.d Xp p + P.d Xm q) * (b : ℝ) ^ (P.d Yp p + P.d Ym q) *
          ((a * b : ℕ) : ℝ) ^ P.d p q +
        (a : ℝ) ^ (P.d Xp p' + P.d Xm q') * (b : ℝ) ^ (P.d Ym p' + P.d Yp q') *
          ((1 : ℕ) : ℝ) ^ P.d p' q' :=
  crossing_finite P hP hM ha hb (crossDecomp_trivial K a b)

/-- 上の第 1 項が三角不等式だけで左辺以上であることの確認。 -/
theorem crossing_finite_trivial_by_triangle (P : SpectralPoint K J) {Xp Xm Yp Ym p q : J}
    (hP : [Xp, Xm, Yp, Ym, p, q].Nodup) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym ≤
      (a : ℝ) ^ (P.d Xp p + P.d Xm q) * (b : ℝ) ^ (P.d Yp p + P.d Ym q) *
          ((a * b : ℕ) : ℝ) ^ P.d p q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hP
  obtain ⟨⟨x12, x13, x14, x15, x16⟩, ⟨x23, x24, x25, x26⟩, ⟨x34, x35, x36⟩, ⟨x45, x46⟩,
    ⟨x56, -⟩⟩ := hP
  have tri3 : ∀ {a b c e : J}, a ≠ b → b ≠ c → a ≠ c → c ≠ e → b ≠ e → a ≠ e →
      P.d a e ≤ P.d a b + P.d b c + P.d c e := fun hab hbc hac hce hbe hae =>
    (P.d_triangle hab hbe hae).trans (by linarith [P.d_triangle hbc hce hbe])
  have k₁ : P.d Xp Xm ≤ P.d Xp p + P.d p q + P.d Xm q := by
    rw [P.d_comm Xm q]; exact tri3 x15 x56 x16 (Ne.symm x26) (Ne.symm x25) x12
  have k₂ : P.d Yp Ym ≤ P.d Yp p + P.d p q + P.d Ym q := by
    rw [P.d_comm Ym q]; exact tri3 x35 x56 x36 (Ne.symm x46) (Ne.symm x45) x34
  have hA : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hB : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb
  have pA : (0 : ℝ) < a := by linarith
  have pB : (0 : ℝ) < b := by linarith
  rw [Nat.cast_mul, Real.mul_rpow pA.le pB.le]
  calc (a : ℝ) ^ P.d Xp Xm * (b : ℝ) ^ P.d Yp Ym
      ≤ (a : ℝ) ^ (P.d Xp p + P.d Xm q + P.d p q) * (b : ℝ) ^ (P.d Yp p + P.d Ym q + P.d p q) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA (by linarith))
          (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (Real.rpow_nonneg pB.le _)
          (Real.rpow_nonneg pA.le _)
    _ = _ := by rw [Real.rpow_add pA, Real.rpow_add pB]; ring

/-- 自明な領域の実体：`2tu ≤ δ < t²+u²` なら、`a n = 2^⌊nt⌋`、`b n = 2^⌊nu⌋`、`r₊ = ab`、
`r₋ = 1` の自明な分解が `ShiftedAt` を満たす（仮定なし）。 -/
theorem shiftedAt_trivial {t u δ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (h : 2 * t * u ≤ δ) :
    ShiftedAt K t u δ := by
  have lg : ∀ m : ℕ, Real.logb 2 (((2 ^ m : ℕ) : ℕ) : ℝ) = m := by
    intro m; rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
  have tend : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n : ℕ => Real.logb 2 (((2 ^ ⌊(n : ℝ) * s⌋₊ : ℕ) : ℕ) : ℝ) / n) atTop (𝓝 s) := by
    intro s hs
    simp only [lg]
    have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hs).comp tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp [mul_comm]
  refine ⟨fun n => 2 ^ ⌊(n : ℝ) * t⌋₊, fun n => 2 ^ ⌊(n : ℝ) * u⌋₊,
    fun n => 2 ^ ⌊(n : ℝ) * t⌋₊ * 2 ^ ⌊(n : ℝ) * u⌋₊, fun _ => 1,
    fun n => ⟨Nat.one_le_two_pow, Nat.one_le_two_pow,
      Nat.mul_le_mul Nat.one_le_two_pow Nat.one_le_two_pow, le_rfl⟩,
    fun n => crossDecomp_trivial K _ _, tend t ht, tend u hu, fun ε hε => ?_, fun ε hε => ?_⟩
  · have hs : t + u ≤ √(t ^ 2 + u ^ 2 + δ) := Real.le_sqrt_of_sq_le (by nlinarith)
    refine Eventually.of_forall fun n => ?_
    rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)]
    rw [lg, lg]
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have f1 := Nat.floor_le (mul_nonneg n0 ht)
    have f2 := Nat.floor_le (mul_nonneg n0 hu)
    nlinarith
  · refine Eventually.of_forall fun n => ?_
    simp only [Nat.cast_one, Real.logb_one]
    exact mul_nonneg (Nat.cast_nonneg n) (by positivity)

end Crossing


/-! # 写し（元：ShiftedCrossing.lean の本体全部）。部分名前空間 `Fermi` に入れた。 -/

namespace Fermi


/-! ## 写し（元：CrossingIdentity.lean、L3–L33 の冒頭の説明と L37–L2933 の本体を一字も変えずに写す） -/

section CopyCrossingIdentity
/-!
# 交差の恒等式の代数の部分（有限モード版）

原典: Euclidean geometry in the asymptotic spectrum of tensors, `crossing-appendix.tex`
（以下 X）と `curvature.tex` の Theorem "Shifted crossing"（以下 C、21–38 行）。
定義と証明は自分の言葉で書き直したもので、原典の文面は写していない。

* 模型: `Fin N` の部分集合を基底とする自由加群（X 7–9 行の外積代数を、モード `0, …, N-1` に
  打ち切ったもの）。作用素は `Matrix (Finset (Fin N)) (Finset (Fin N)) R`（`R` は任意の可換環）。
* 生成 `c_i = Lm i`、消滅 `a_i = Dm i`（X 9–10 行）。正準反交換関係の全部（X 10–12 行）：
  `Lm_anticomm`・`Dm_anticomm`・`anticomm`。粒子数の作用素 `numOp` と次数ごとの分解 `numOp_eq_sum`。
* モードを整数で通し番号にした `phi k`（`k ≥ 0` は `c_k`、`k < 0` は `a_{-k-1}`）。
  場 `ψ(z) = Σ (c_i z^i + a_i z^{-i-1})` と割った微分 `ψ_i = ∂^{(i)} ψ`（X 14–20 行）の
  `z^p` の係数は `C(p+i, i) · phi (p+i)`（一般化二項係数、`psiC`）。
* 交差の恒等式 (eq:crossing-field)（X 30–38 行）の `m = |I| = |J| = 1` の場合の
  `[z^{-s-1} w^s]` 係数：`crossing_one`（スカラーの部分は `binom_key`、有限差分で証明）。
* 分解 `T_+ + T_- = C_{ij} · Id`（`Tplus_add_Tminus`）、中間状態のエネルギーの上界
  （`Tplus_factor`・`Tminus_factor`）、`T_+` の階数 `≤ (L+1) · D(E+H+s)`（`Tplus_rank_le`）。
  いずれも `m = 1` の塊（X 97–115 行）。

原典にない限定・言い換え（備考）:
* モードは `N` 個に打ち切る（原典は `i ≥ 0` 全部）。`crossing_one` は打ち切りの誤差項が
  消える条件 `s + j + 1 ≤ N`, `i ≤ s + N` を仮定に置く（この範囲では `N` に依らない厳密な等式。
  範囲外のモードは `phi = 0` で、その項が落ちる）。
* `Tplus_rank_le` は塊 1 つ・切断 `α | β`（`I = {i}`, `J = {j}` を固定）の階数。原典の 4 添字の
  平坦化（塊の和、X 117–126 行）と `C` を単位行列に直す段（X 127–141 行）はこのファイルに無い。
* エネルギーは 2 倍した整数 `e2 S = Σ_{i∈S} (2i+1)` で扱う（原典の `h(I) = Σ (i+1/2)`、X 13 行）。
* `m = 2` は真空成分だけ（`crossing_two_vacuum`）。有限 `N` では高いモードを含む状態で対角成分がずれるので、
  作用素としての等式は定理にしていない。一般の `m` の場と Wick 展開（X 39–74 行）はこのファイルに無い。
* 行列の段は `m = 1` のブロックだけ（`det_binP`・`crossC_one_isUnit`）。状態数は上界 `stateCount_le_exp_sqrt` だけ。
-/

open Finset

variable {R : Type*} [CommRing R] {N : ℕ}

/-! ## 写し（元：ExteriorIdentity.lean） -/

/-- 写し（元：ExteriorIdentity.lean）。基底の符号 `(-1)^{#{k ∈ S | k < i}}`。 -/
def sgn (i : Fin N) (S : Finset (Fin N)) : R := (-1) ^ (S.filter (· < i)).card

/-- 写し（元：ExteriorIdentity.lean）。生成 `c_i`：`e_S ↦ sgn i S · e_{S ∪ {i}}`（`i ∉ S`）。 -/
def Lm (i : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  fun T S => if i ∉ S ∧ T = insert i S then sgn i S else 0

/-- 写し（元：ExteriorIdentity.lean）。消滅 `a_j`：`e_S ↦ sgn j S · e_{S \ {j}}`（`j ∈ S`）。 -/
def Dm (j : Fin N) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  fun T S => if j ∈ S ∧ T = S.erase j then sgn j S else 0

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem mul_Lm (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (i : Fin N) (T S : Finset (Fin N)) :
    (M * Lm i : Matrix _ _ R) T S = if i ∉ S then M T (insert i S) * sgn i S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ S
  · simp [Lm, h]
  · rw [if_pos h, Finset.sum_eq_single (insert i S)]
    · simp [Lm, h]
    · intro U _ hU; simp [Lm, hU]
    · simp

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem mul_Dm (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (j : Fin N) (T S : Finset (Fin N)) :
    (M * Dm j : Matrix _ _ R) T S = if j ∈ S then M T (S.erase j) * sgn j S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j ∈ S
  · rw [if_pos h, Finset.sum_eq_single (S.erase j)]
    · simp [Dm, h]
    · intro U _ hU; simp [Dm, hU]
    · simp
  · simp [Dm, h]

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_mul_self (i : Fin N) (S : Finset (Fin N)) : (sgn i S : R) * sgn i S = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_insert_self (i : Fin N) (S : Finset (Fin N)) : (sgn i (insert i S) : R) = sgn i S := by
  unfold sgn; rw [Finset.filter_insert, if_neg (lt_irrefl i)]

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_erase_self (i : Fin N) (S : Finset (Fin N)) : (sgn i (S.erase i) : R) = sgn i S := by
  unfold sgn
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_insert_ne {i : Fin N} (j : Fin N) {S : Finset (Fin N)} (hi : i ∉ S) :
    (sgn j (insert i S) : R) = (if i < j then -1 else 1) * sgn j S := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hi]), pow_succ]; ring
  · ring

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem sgn_erase_ne {j : Fin N} (i : Fin N) {S : Finset (Fin N)} (hj : j ∈ S) :
    (sgn i (S.erase j) : R) = (if j < i then -1 else 1) * sgn i S := by
  have h := sgn_insert_ne (R := R) i (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at h
  rw [h, ← mul_assoc]
  split_ifs <;> ring

/-- 写し（元：ExteriorIdentity.lean）。反交換関係の成分の形。 -/
theorem anticomm_apply (i j : Fin N) (T S : Finset (Fin N)) :
    (Dm j * Lm i + Lm i * Dm j : Matrix _ _ R) T S = if i = j ∧ T = S then 1 else 0 := by
  rw [Matrix.add_apply, mul_Lm, mul_Dm]
  by_cases hij : i = j
  · subst hij
    by_cases hS : i ∈ S
    · simp only [hS, not_true_eq_false, if_false, if_true, zero_add, true_and]
      unfold Lm
      rw [Finset.insert_erase hS, sgn_erase_self]
      by_cases hT : T = S <;> simp [hT, sgn_mul_self]
    · simp only [hS, not_false_eq_true, if_true, if_false, add_zero, true_and]
      unfold Dm
      rw [Finset.erase_insert hS, sgn_insert_self]
      by_cases hT : T = S <;> simp [hT, sgn_mul_self]
  · simp only [hij, false_and, if_false]
    by_cases hi : i ∈ S
    · simp only [hi, not_true_eq_false, if_false, zero_add]
      split_ifs with hj
      · unfold Lm
        rw [if_neg (by simp [Finset.mem_erase, hi, hij]), zero_mul]
      · rfl
    · by_cases hj : j ∈ S
      · simp only [hi, hj, not_false_eq_true, if_true]
        unfold Lm Dm
        rw [Finset.erase_insert_of_ne hij]
        by_cases hT : T = insert i (S.erase j)
        · rw [if_pos ⟨Finset.mem_insert_of_mem hj, hT⟩,
            if_pos ⟨by simp [Finset.mem_erase, hi], hT⟩, sgn_insert_ne j hi,
            sgn_erase_ne i hj]
          rcases lt_or_gt_of_ne hij with h | h
          · simp [h, not_lt_of_gt h]; ring
          · simp [h, not_lt_of_gt h]; ring
        · rw [if_neg (by tauto), if_neg (by tauto)]; ring
      · simp only [hi, hj, not_false_eq_true, if_true, if_false, add_zero]
        unfold Dm
        rw [if_neg (by simp [Finset.mem_insert, Ne.symm hij, hj]), zero_mul]

/-- 写し（元：ExteriorIdentity.lean）。`a_j c_i + c_i a_j = δ_ij`（X 12 行）。 -/
theorem anticomm (i j : Fin N) :
    (Dm j * Lm i + Lm i * Dm j : Matrix _ _ R) = if i = j then 1 else 0 := by
  ext T S
  rw [anticomm_apply]
  by_cases hij : i = j
  · simp [hij, Matrix.one_apply]
  · simp [hij]

/-- 写し（元：ExteriorIdentity.lean）。 -/
theorem card_degree (b : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = b)).card = N.choose b := by
  have : ((Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = b)) =
      Finset.powersetCard b (Finset.univ : Finset (Fin N)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## 正準反交換関係の残り（X 10–12 行） -/

/-- 消滅は生成の転置。 -/
theorem Dm_eq_transpose (j : Fin N) : (Dm j : Matrix _ _ R) = (Lm j).transpose := by
  ext T S
  simp only [Dm, Lm, Matrix.transpose_apply]
  by_cases h : j ∈ S ∧ T = S.erase j
  · obtain ⟨hj, rfl⟩ := h
    rw [if_pos ⟨hj, rfl⟩, if_pos ⟨Finset.notMem_erase j S, (Finset.insert_erase hj).symm⟩,
      sgn_erase_self]
  · rw [if_neg h, if_neg]
    rintro ⟨hj, rfl⟩
    exact h ⟨Finset.mem_insert_self j T, (Finset.erase_insert hj).symm⟩

/-- `c_i c_j + c_j c_i = 0`（X 10–11 行）。 -/
theorem Lm_anticomm (i j : Fin N) : (Lm i * Lm j + Lm j * Lm i : Matrix _ _ R) = 0 := by
  ext T S
  rw [Matrix.add_apply, mul_Lm, mul_Lm, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    have h0 : (Lm i T (insert i S) : R) = 0 := by
      unfold Lm; rw [if_neg (by simp)]
    simp [h0]
  · by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [hi, hj]
      · simp only [hj, hi, not_false_eq_true, not_true_eq_false, if_true, if_false, add_zero]
        unfold Lm; rw [if_neg (by simp [hi]), zero_mul]
    · by_cases hj : j ∈ S
      · simp only [hj, hi, not_false_eq_true, not_true_eq_false, if_true, if_false, zero_add]
        unfold Lm; rw [if_neg (by simp [hj]), zero_mul]
      · simp only [hj, hi, not_false_eq_true, if_true]
        unfold Lm
        have hi' : i ∉ insert j S := by simp [hi, hij]
        have hj' : j ∉ insert i S := by simp [hj, Ne.symm hij]
        by_cases hT : T = insert i (insert j S)
        · rw [if_pos ⟨hi', hT⟩, if_pos ⟨hj', hT.trans (Finset.insert_comm i j S)⟩,
            sgn_insert_ne i hj, sgn_insert_ne j hi]
          rcases lt_or_gt_of_ne hij with h | h
          · simp [h, not_lt_of_gt h]; ring
          · simp [h, not_lt_of_gt h]; ring
        · rw [if_neg (by tauto), if_neg (fun h => hT (h.2.trans (Finset.insert_comm j i S)))]
          ring

/-- `a_i a_j + a_j a_i = 0`（X 10–11 行）。 -/
theorem Dm_anticomm (i j : Fin N) : (Dm i * Dm j + Dm j * Dm i : Matrix _ _ R) = 0 := by
  rw [Dm_eq_transpose, Dm_eq_transpose, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
    ← Matrix.transpose_add, add_comm, Lm_anticomm, Matrix.transpose_zero]

/-! ## 粒子数の作用素と次数ごとの分解 -/

/-- `c_i a_i` は `i` の占有数（対角）。 -/
theorem Lm_mul_Dm_self (i : Fin N) (T S : Finset (Fin N)) :
    (Lm i * Dm i : Matrix _ _ R) T S = if i ∈ S ∧ T = S then 1 else 0 := by
  rw [mul_Dm]
  by_cases hS : i ∈ S
  · simp only [hS, if_true, true_and]
    unfold Lm
    rw [Finset.insert_erase hS, sgn_erase_self]
    by_cases hT : T = S <;> simp [hT, sgn_mul_self]
  · simp [hS]

/-- 粒子数の作用素 `Σ_i c_i a_i`。 -/
def numOp : Matrix (Finset (Fin N)) (Finset (Fin N)) R := ∑ i, Lm i * Dm i

theorem numOp_apply (T S : Finset (Fin N)) :
    (numOp : Matrix _ _ R) T S = if T = S then (S.card : R) else 0 := by
  rw [numOp, Matrix.sum_apply]
  simp_rw [Lm_mul_Dm_self]
  by_cases hT : T = S
  · simp [hT]
  · simp [hT]

/-- 次数 `b` への射影（対角）。 -/
def degProj (b : ℕ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  Matrix.diagonal fun S => if S.card = b then 1 else 0

theorem card_lt_succ (S : Finset (Fin N)) : S.card < N + 1 := by
  have := Finset.card_le_univ S; simp at this; omega

/-- 次数ごとの分解：射影の和は恒等。 -/
theorem degProj_sum :
    (∑ b ∈ range (N + 1), (degProj b : Matrix (Finset (Fin N)) (Finset (Fin N)) R)) = 1 := by
  ext T S
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hT : T = S
  · subst hT
    simp only [degProj, Matrix.diagonal_apply_eq, if_true]
    rw [Finset.sum_ite_eq, if_pos (mem_range.2 (card_lt_succ T))]
  · simp [degProj, hT]

/-- 粒子数の作用素は `Σ_b b · P_b`。 -/
theorem numOp_eq_sum : (numOp : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
    ∑ b ∈ range (N + 1), (b : R) • degProj b := by
  ext T S
  rw [numOp_apply, Matrix.sum_apply]
  by_cases hT : T = S
  · subst hT
    simp only [Matrix.smul_apply, degProj, Matrix.diagonal_apply_eq, if_true, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (mem_range.2 (card_lt_succ T))]
  · simp [degProj, hT]

/-- 次数の保存：`P_{b+1} c_i = c_i P_b`。 -/
theorem degProj_Lm (b : ℕ) (i : Fin N) :
    (degProj (b + 1) * Lm i : Matrix _ _ R) = Lm i * degProj b := by
  ext T S
  simp only [degProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold Lm
  by_cases h : i ∉ S ∧ T = insert i S
  · obtain ⟨h1, rfl⟩ := h
    simp [h1, Finset.card_insert_of_notMem h1]
  · simp [h]

/-! ## 整数で番号づけたモードとエネルギー -/

/-- 整数で番号づけたモード：`k ≥ 0` は `c_k`、`-N ≤ k < 0` は `a_{-k-1}`、範囲外は 0。
場 `ψ(z) = Σ_i (c_i z^i + a_i z^{-i-1})`（X 15 行）の `z^k` の係数がちょうど `phi k`。 -/
def phi (k : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  if h : 0 ≤ k ∧ k < N then Lm ⟨k.toNat, by omega⟩
  else if h' : k < 0 ∧ -k ≤ N then Dm ⟨(-k - 1).toNat, by omega⟩ else 0

/-- `phi` の反交換関係：`{φ_k, φ_l} = δ_{k+l=-1}`（範囲内のとき）。 -/
theorem phi_anticomm (k l : ℤ) :
    (phi k * phi l + phi l * phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      if k + l = -1 ∧ -(N : ℤ) ≤ k ∧ k < N then 1 else 0 := by
  unfold phi
  by_cases hk : 0 ≤ k ∧ k < N
  · rw [dif_pos hk]
    by_cases hl : 0 ≤ l ∧ l < N
    · rw [dif_pos hl, Lm_anticomm, if_neg (by omega)]
    · rw [dif_neg hl]
      by_cases hl' : l < 0 ∧ -l ≤ N
      · rw [dif_pos hl', add_comm, anticomm]
        by_cases e : k + l = -1
        · rw [if_pos (Fin.ext (by simp; omega)), if_pos ⟨e, by omega, hk.2⟩]
        · rw [if_neg (fun h => e (by
            have := congrArg Fin.val h; simp at this; omega)), if_neg (fun h => e h.1)]
      · rw [dif_neg hl', mul_zero, zero_mul, add_zero, if_neg (by omega)]
  · rw [dif_neg hk]
    by_cases hk' : k < 0 ∧ -k ≤ N
    · rw [dif_pos hk']
      by_cases hl : 0 ≤ l ∧ l < N
      · rw [dif_pos hl, anticomm]
        by_cases e : k + l = -1
        · rw [if_pos (Fin.ext (by simp; omega)), if_pos ⟨e, by omega, by omega⟩]
        · rw [if_neg (fun h => e (by
            have := congrArg Fin.val h; simp at this; omega)), if_neg (fun h => e h.1)]
      · rw [dif_neg hl]
        by_cases hl' : l < 0 ∧ -l ≤ N
        · rw [dif_pos hl', Dm_anticomm, if_neg (by omega)]
        · rw [dif_neg hl', mul_zero, zero_mul, add_zero, if_neg (by omega)]
    · rw [dif_neg hk', zero_mul, mul_zero, add_zero, if_neg (by omega)]

/-- 2 倍したエネルギー `2h(S) = Σ_{i∈S} (2i+1)`（原典 X 13 行の `h(I) = Σ (i + 1/2)`）。 -/
def e2 (S : Finset (Fin N)) : ℤ := ∑ i ∈ S, (2 * (i : ℤ) + 1)

/-- `phi k` はエネルギーを `k + 1/2` だけずらす（X 24–26 行）。 -/
theorem phi_energy {k : ℤ} {T S : Finset (Fin N)} (h : (phi k : Matrix _ _ R) T S ≠ 0) :
    e2 T = e2 S + 2 * k + 1 := by
  unfold phi at h
  split_ifs at h with h1 h2
  · unfold Lm at h
    split_ifs at h with hc
    · rw [hc.2, e2, Finset.sum_insert hc.1, e2]
      simp only; omega
    · exact absurd rfl h
  · unfold Dm at h
    split_ifs at h with hc
    · rw [hc.2, e2, e2, ← Finset.add_sum_erase _ _ hc.1]
      simp only; omega
    · exact absurd rfl h
  · exact absurd rfl h

/-! ## 場の係数 -/

/-- 割った微分 `ψ_i = ∂^{(i)} ψ`（X 16, 19–20 行）の `z^p` の係数：`C(p+i, i) · φ_{p+i}`
（`C` は一般化二項係数 `Ring.choose`、上の引数は任意の整数）。 -/
def psiC (i : ℕ) (p : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ((Ring.choose (p + i) i : ℤ) : R) • phi (p + i)

/-- `[z^p]ψ_i` はエネルギーを `p + i + 1/2` だけずらす（X 23–26 行）。 -/
theorem psiC_energy {i : ℕ} {p : ℤ} {T S : Finset (Fin N)}
    (h : (psiC i p : Matrix _ _ R) T S ≠ 0) : e2 T = e2 S + 2 * (p + i) + 1 := by
  apply phi_energy (R := R)
  intro h0
  apply h
  simp [psiC, Matrix.smul_apply, h0]

/-- 場の係数の反交換関係。 -/
theorem psiC_anticomm (i j : ℕ) (p q : ℤ) :
    (psiC i p * psiC j q + psiC j q * psiC i p : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      if p + i + (q + j) = -1 ∧ -(N : ℤ) ≤ p + i ∧ p + i < N then
        ((Ring.choose (p + i) i * Ring.choose (q + j) j : ℤ) : R) • 1 else 0 := by
  unfold psiC
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((Ring.choose (q + j) j : ℤ) : R),
    ← smul_add, phi_anticomm]
  split_ifs <;> simp

/-! ## 二項係数の恒等式（有限差分） -/

theorem factorial_mul_choose (r : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * Ring.choose r n = (descPochhammer ℤ n).eval r := by
  rw [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

/-- `m = 1` の交差の恒等式のスカラーの部分：
`Σ_{a=0}^{L} (-1)^a C(L,a) C(a-s-1-j, i) C(s-a+j, j) = (-1)^i C(L, i)`（`L = i + j`）。
多項式 `x ↦ C(x-s-1-j, i) C(s+j-x, j)` は次数 `L`、最高次の係数 `(-1)^j/(i! j!)` なので、
`L` 階の差分で決まる。 -/
theorem binom_key (i j : ℕ) (s : ℤ) :
    ∑ a ∈ range (i + j + 1), (-1 : ℤ) ^ a * ((i + j).choose a : ℤ) *
      (Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j) =
      (-1) ^ i * ((i + j).choose i : ℤ) := by
  open Polynomial in
  set L := i + j with hL
  set P : ℤ[X] := (descPochhammer ℤ i).comp (X - C (s + 1 + j)) *
    (descPochhammer ℤ j).comp (-(X - C (s + j))) with hP
  have hd1 : ((descPochhammer ℤ i).comp (X - C (s + 1 + j))).natDegree = i := by
    rw [natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
  have hd2 : ((descPochhammer ℤ j).comp (-(X - C (s + j)))).natDegree = j := by
    rw [natDegree_comp, descPochhammer_natDegree, natDegree_neg, natDegree_X_sub_C, mul_one]
  have hl1 : ((descPochhammer ℤ i).comp (X - C (s + 1 + j))).leadingCoeff = 1 := by
    rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; omega), (monic_descPochhammer ℤ i).leadingCoeff,
      leadingCoeff_X_sub_C, one_pow, one_mul]
  have hl2 : ((descPochhammer ℤ j).comp (-(X - C (s + j)))).leadingCoeff = (-1) ^ j := by
    rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X_sub_C]; omega),
      (monic_descPochhammer ℤ j).leadingCoeff, leadingCoeff_neg, leadingCoeff_X_sub_C,
      descPochhammer_natDegree, one_mul]
  have hne1 : (descPochhammer ℤ i).comp (X - C (s + 1 + j)) ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hl1; exact zero_ne_one hl1
  have hne2 : (descPochhammer ℤ j).comp (-(X - C (s + j))) ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hl2; exact (pow_ne_zero j (by norm_num)) hl2.symm
  have hdeg : P.natDegree = L := by rw [hP, natDegree_mul hne1 hne2, hd1, hd2]
  have hlead : P.leadingCoeff = (-1) ^ j := by rw [hP, leadingCoeff_mul, hl1, hl2, one_mul]
  have hΔ := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial P) 0
  rw [fwdDiff_iter_eq_sum_shift, hdeg, hlead] at hΔ
  simp only [zero_add, smul_eq_mul, Pi.smul_apply, Pi.natCast_apply] at hΔ
  -- hΔ : Σ_k (-1)^(L-k) C(L,k) P(k) = (-1)^j L!
  have hev : ∀ a : ℕ, P.eval ((a : ℕ) • (1 : ℤ)) = ((i.factorial : ℤ) * j.factorial) *
      (Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j) := by
    intro a
    rw [hP, eval_mul, eval_comp, eval_comp, ← factorial_mul_choose, eval_neg, ← factorial_mul_choose]
    simp only [eval_sub, eval_X, eval_C, nsmul_eq_mul, mul_one, neg_sub]
    ring
  simp_rw [hev] at hΔ
  have hsign : ∀ a ∈ range (L + 1), (-1 : ℤ) ^ a = (-1) ^ L * (-1) ^ (L - a) := by
    intro a ha
    have ha' : a ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [← pow_add, show L + (L - a) = a + 2 * (L - a) by omega, pow_add, pow_mul]
    simp
  have hfac : ((L.factorial : ℕ) : ℤ) = (L.choose i : ℤ) * (i.factorial * j.factorial) := by
    have := Nat.choose_mul_factorial_mul_factorial (show i ≤ L by omega)
    rw [show L - i = j by omega] at this
    rw [← this]; push_cast; ring
  have hpos : ((i.factorial : ℤ) * j.factorial) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  rw [Finset.mul_sum]
  calc ∑ a ∈ range (L + 1), (i.factorial * j.factorial : ℤ) * ((-1) ^ a * (L.choose a : ℤ) *
        (Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j))
      = (-1) ^ L * ∑ a ∈ range (L + 1), (-1 : ℤ) ^ (L - a) * (L.choose a : ℤ) *
        ((i.factorial * j.factorial : ℤ) *
          (Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hsign a ha]; ring
    _ = (i.factorial * j.factorial : ℤ) * ((-1) ^ i * (L.choose i : ℤ)) := by
        rw [hΔ, hfac, hL, pow_add]
        have : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
        linear_combination ((-1 : ℤ) ^ i * ((i + j).choose i : ℤ) * (i.factorial * j.factorial)) * this

/-! ## `m = 1` の交差の恒等式（X 30–38 行の `|I| = |J| = 1` の場合） -/

/-- `(z-w)^L (ψ_i(z) ψ_j(w) + ψ_j(w) ψ_i(z))` の `[z^{-s-1} w^s]` 係数。`L = i + j`
（`h = i + 1/2`, `h' = j + 1/2`, `L = h + h' - 1`）。`(z-w)^L = Σ_a (-1)^a C(L,a) z^{L-a} w^a`。
`m = 1` なので `(-1)^{m²} = -1` で、差が和になる。 -/
def crossOne (i j : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range (i + j + 1), (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) •
    (psiC i (a - s - 1 - (i + j)) * psiC j (s - a) + psiC j (s - a) * psiC i (a - s - 1 - (i + j)))

/-- 交差の恒等式（`m = 1`、有限 `N`）：モードの打ち切りが効かない範囲
（`s + j + 1 ≤ N`, `i ≤ s + N`）で、`[z^{-s-1} w^s]` 係数は `C_{ij} · Id`、
`C_{ij} = (-1)^i C(i+j, i)`（X 36–37 行の `m = 1` の場合）。 -/
theorem crossing_one (i j : ℕ) (s : ℤ) (h1 : s + j + 1 ≤ N) (h2 : (i : ℤ) ≤ s + N) :
    (crossOne i j s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (((-1 : ℤ) ^ i * ((i + j).choose i : ℤ) : ℤ) : R) • 1 := by
  unfold crossOne
  have hterm : ∀ a ∈ range (i + j + 1),
      (psiC i (a - s - 1 - (i + j)) * psiC j (s - a) + psiC j (s - a) * psiC i (a - s - 1 - (i + j)) :
        Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      ((Ring.choose ((a : ℤ) - (s + 1 + j)) i * Ring.choose (s + j - a) j : ℤ) : R) • 1 := by
    intro a ha
    have ha' : a ≤ i + j := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [psiC_anticomm, if_pos ⟨by ring, by omega, by omega⟩]
    congr 4 <;> ring
  rw [Finset.sum_congr rfl fun a ha => by rw [hterm a ha], ← binom_key i j s]
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun a _ => by ring

/-! ## 分解 `C_{ij} · Id = T_+ + T_-` と中間状態のエネルギー（X 97–115 行の `m = 1` の塊） -/

/-- `T_+`：1 つ目の積 `ψ_i(z) ψ_j(w)` の部分（β にまず `[w^{s-a}]ψ_j` が作用）。 -/
def Tplus (i j : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range (i + j + 1), (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) •
    (psiC i (a - s - 1 - (i + j)) * psiC j (s - a))

/-- `T_-`：逆順の積 `ψ_j(w) ψ_i(z)` の部分（`m = 1` では `-(-1)^{m²} = +1`）。 -/
def Tminus (i j : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range (i + j + 1), (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) •
    (psiC j (s - a) * psiC i (a - s - 1 - (i + j)))

/-- `T_+ + T_- = C_{ij} · Id`（X 107–109 行の `m = 1` の塊）。 -/
theorem Tplus_add_Tminus (i j : ℕ) (s : ℤ) (h1 : s + j + 1 ≤ N) (h2 : (i : ℤ) ≤ s + N) :
    (Tplus i j s + Tminus i j s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (((-1 : ℤ) ^ i * ((i + j).choose i : ℤ) : ℤ) : R) • 1 := by
  rw [← crossing_one i j s h1 h2, Tplus, Tminus, crossOne, ← Finset.sum_add_distrib]
  simp only [smul_add]

/-- `T_+` の成分は、`a ∈ [0, L]` とエネルギー `≤ E + H + s` の中間状態 `γ` を通る和
（X 103–105, 110–112 行）。入力 `β` のエネルギー `≤ E`、`h' = j + 1/2 ≤ H` を仮定。 -/
theorem Tplus_factor (i j : ℕ) (s E H : ℤ) (hj : 2 * (j : ℤ) + 1 ≤ 2 * H)
    (α β : Finset (Fin N)) (hβ : e2 β ≤ 2 * E) :
    (Tplus i j s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      ∑ a ∈ range (i + j + 1), ∑ γ ∈ univ.filter (fun γ => e2 γ ≤ 2 * (E + H + s)),
        (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) *
          ((psiC i (a - s - 1 - (i + j)) : Matrix _ _ R) α γ * (psiC j (s - a) : Matrix _ _ R) γ β) := by
  rw [Tplus, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  symm
  apply Finset.sum_filter_of_ne
  intro γ _ hne
  have h0 : (psiC j (s - a) : Matrix _ _ R) γ β ≠ 0 := by
    intro h; apply hne; rw [h, mul_zero, mul_zero]
  have := psiC_energy h0
  omega

/-- `T_-` の成分は、`a ∈ [0, L]` とエネルギー `≤ E + H - s` の中間状態 `γ` を通る和
（X 105–107, 112–113 行）。入力 `β` のエネルギー `≤ E`、`h = i + 1/2 ≤ H` を仮定。 -/
theorem Tminus_factor (i j : ℕ) (s E H : ℤ) (hi : 2 * (i : ℤ) + 1 ≤ 2 * H)
    (α β : Finset (Fin N)) (hβ : e2 β ≤ 2 * E) :
    (Tminus i j s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      ∑ a ∈ range (i + j + 1), ∑ γ ∈ univ.filter (fun γ => e2 γ ≤ 2 * (E + H - s)),
        (((-1 : ℤ) ^ a * ((i + j).choose a : ℤ) : ℤ) : R) *
          ((psiC j (s - a) : Matrix _ _ R) α γ *
            (psiC i (a - s - 1 - (i + j)) : Matrix _ _ R) γ β) := by
  rw [Tminus, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ i + j := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  symm
  apply Finset.sum_filter_of_ne
  intro γ _ hne
  have h0 : (psiC i (a - s - 1 - (i + j)) : Matrix _ _ R) γ β ≠ 0 := by
    intro h; apply hne; rw [h, mul_zero, mul_zero]
  have := psiC_energy h0
  omega

/-! ## 階数の上界（X 110–113 行の数え上げ、`m = 1` の塊） -/

/-- 入力をエネルギー `≤ E` の状態に制限した `T_+` は、`(a, γ)`（`0 ≤ a ≤ L`、
`e2 γ ≤ 2(E+H+s)`）を添字とする座標を通って分解するので、階数は `(L+1) · D(E+H+s)` 以下。 -/
theorem Tplus_rank_le {K : Type*} [Field K] (i j : ℕ) (s E H : ℤ)
    (hj : 2 * (j : ℤ) + 1 ≤ 2 * H) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (Tplus i j s : Matrix _ _ K) α β.1).rank ≤
      (i + j + 1) * (univ.filter (fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H + s))).card := by
  let G := {γ : Finset (Fin N) // e2 γ ≤ 2 * (E + H + s)}
  let A : Matrix (Finset (Fin N)) (Fin (i + j + 1) × G) K := fun α ag =>
    (((-1 : ℤ) ^ (ag.1 : ℕ) * ((i + j).choose ag.1 : ℤ) : ℤ) : K) *
      (psiC i (((ag.1 : ℕ) : ℤ) - s - 1 - (i + j)) : Matrix _ _ K) α ag.2.1
  let B : Matrix (Fin (i + j + 1) × G) {β : Finset (Fin N) // e2 β ≤ 2 * E} K := fun ag β =>
    (psiC j (s - ((ag.1 : ℕ) : ℤ)) : Matrix _ _ K) ag.2.1 β.1
  have hAB : (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (Tplus i j s : Matrix _ _ K) α β.1) = A * B := by
    ext α β
    rw [Matrix.of_apply, Tplus_factor i j s E H hj α β.1 β.2, Matrix.mul_apply,
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_subtype (p := fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H + s))
      (univ.filter fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H + s)) (by simp)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [A, B]; ring
  rw [hAB]
  refine (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]


/-- 入力をエネルギー `≤ E` の状態に制限した `T_-` は、`(a, γ)`（`0 ≤ a ≤ L`、
`e2 γ ≤ 2(E+H-s)`）を添字とする座標を通って分解するので、階数は `(L+1) · D(E+H-s)` 以下
（X 112–113 行。塊 1 つで `I, J` を固定しているので、切断 `(I,β) | (J,α)` は行と列の入れ替え
にすぎず、階数は同じ）。 -/
theorem Tminus_rank_le {K : Type*} [Field K] (i j : ℕ) (s E H : ℤ)
    (hi : 2 * (i : ℤ) + 1 ≤ 2 * H) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (Tminus i j s : Matrix _ _ K) α β.1).rank ≤
      (i + j + 1) * (univ.filter (fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H - s))).card := by
  let G := {γ : Finset (Fin N) // e2 γ ≤ 2 * (E + H - s)}
  let A : Matrix (Finset (Fin N)) (Fin (i + j + 1) × G) K := fun α ag =>
    (((-1 : ℤ) ^ (ag.1 : ℕ) * ((i + j).choose ag.1 : ℤ) : ℤ) : K) *
      (psiC j (s - ((ag.1 : ℕ) : ℤ)) : Matrix _ _ K) α ag.2.1
  let B : Matrix (Fin (i + j + 1) × G) {β : Finset (Fin N) // e2 β ≤ 2 * E} K := fun ag β =>
    (psiC i (((ag.1 : ℕ) : ℤ) - s - 1 - (i + j)) : Matrix _ _ K) ag.2.1 β.1
  have hAB : (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (Tminus i j s : Matrix _ _ K) α β.1) = A * B := by
    ext α β
    rw [Matrix.of_apply, Tminus_factor i j s E H hi α β.1 β.2, Matrix.mul_apply,
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_subtype (p := fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H - s))
      (univ.filter fun γ : Finset (Fin N) => e2 γ ≤ 2 * (E + H - s)) (by simp)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [A, B]; ring
  rw [hAB]
  refine (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]

/-! ## 状態数の上界（X 143–169 行の上からの評価の初等版） -/

/-- 状態数：2 倍したエネルギー `e2` が `K` 以下の状態（`Fin N` の部分集合）の個数。
原典の `D(H)`（X 98 行）は `stateCount (2H)`（`N` が十分大きく、打ち切りが効かないとき）。 -/
def stateCount (K : ℤ) : ℕ := (univ.filter (fun S : Finset (Fin N) => e2 S ≤ K)).card

/-- `Σ_{i<n} e^{-l(2i+1)} ≤ 1/l`（`l > 0`）。望遠鏡和
`e^{-l(2i+1)} (e^l - e^{-l}) = e^{-2li} - e^{-2l(i+1)}` と `e^l - e^{-l} ≥ l` による。 -/
theorem sum_exp_odd_le (n : ℕ) {l : ℝ} (hl : 0 < l) :
    ∑ i ∈ range n, Real.exp (-(l * (2 * (i : ℝ) + 1))) ≤ 1 / l := by
  have hD : l ≤ Real.exp l - Real.exp (-l) := by
    have h1 := Real.add_one_le_exp l
    have h2 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hterm : ∀ i : ℕ, Real.exp (-(l * (2 * (i : ℝ) + 1))) * (Real.exp l - Real.exp (-l)) =
      Real.exp (-(2 * l) * (i : ℝ)) - Real.exp (-(2 * l) * ((i + 1 : ℕ) : ℝ)) := by
    intro i
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 1 <;> (congr 1; ring)
  have hsum : (∑ i ∈ range n, Real.exp (-(l * (2 * (i : ℝ) + 1)))) *
      (Real.exp l - Real.exp (-l)) ≤ 1 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => hterm i,
      Finset.sum_range_sub' (fun i : ℕ => Real.exp (-(2 * l) * (i : ℝ))) n]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-(2 * l) * (n : ℝ))]
  have hS : 0 ≤ ∑ i ∈ range n, Real.exp (-(l * (2 * (i : ℝ) + 1))) :=
    Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  rw [le_div_iff₀ hl]
  nlinarith

/-- 母関数による状態数の上界：任意の `l > 0` で `D ≤ e^{lK} ∏_i (1 + e^{-l(2i+1)}) ≤ e^{lK + 1/l}`
（X 159 行の `D(H) ≤ e^{λH} 𝒵(λ)` に当たる。ここでは `ln 𝒵 ≤ 1/l` という粗い評価で、
原典の漸近 `ln 𝒵(λ) ∼ A/λ` は使わない）。`N` に依らない。 -/
theorem stateCount_le_exp (K : ℕ) {l : ℝ} (hl : 0 < l) :
    (stateCount (N := N) K : ℝ) ≤ Real.exp (l * K + 1 / l) := by
  have hcast : ∀ S : Finset (Fin N), ((e2 S : ℤ) : ℝ) = ∑ i ∈ S, (2 * ((i : ℕ) : ℝ) + 1) := by
    intro S; simp [e2]
  calc (stateCount (N := N) K : ℝ)
      = ∑ S ∈ univ.filter (fun S : Finset (Fin N) => e2 S ≤ K), (1 : ℝ) := by
        simp [stateCount]
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin N) => e2 S ≤ K),
          Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS' : (e2 S : ℝ) ≤ K := by exact_mod_cast (mem_filter.1 hS).2
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    _ ≤ ∑ S : Finset (Fin N), Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun S _ _ => by positivity
    _ = Real.exp (l * K) * ∏ i : Fin N, (1 + Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1)))) := by
        rw [← Finset.mul_sum, Finset.prod_one_add, Finset.powerset_univ]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hcast, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ Real.exp (l * K) * Real.exp (∑ i : Fin N, Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1)))) := by
        gcongr
        rw [Real.exp_sum]
        refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
        linarith [Real.add_one_le_exp (Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1))))]
    _ ≤ Real.exp (l * K) * Real.exp (1 / l) := by
        gcongr
        rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (-(l * (2 * (i : ℝ) + 1)))) N]
        exact sum_exp_odd_le N hl
    _ = Real.exp (l * K + 1 / l) := by rw [Real.exp_add]

/-- `D ≤ e^{2√K}`（`K ≥ 1`。`l = 1/√K` と置く）。原典の言葉では `ln D(H) ≤ 2√(2H)`、
すなわち `log₂ D(H) ≤ (2√2 / ln 2) √H`（X 168 行の `log₂ D(H) ∼ c√H` の上側を、定数を粗くして
すべての `H` と `N` で示したもの。下側の評価は無い）。 -/
theorem stateCount_le_exp_sqrt (K : ℕ) (hK : 1 ≤ K) :
    (stateCount (N := N) K : ℝ) ≤ Real.exp (2 * Real.sqrt K) := by
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  have h := stateCount_le_exp (N := N) K (inv_pos.2 hs)
  have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (by positivity)
  have : (Real.sqrt K)⁻¹ * K + 1 / (Real.sqrt K)⁻¹ = 2 * Real.sqrt K := by
    have h1 : (Real.sqrt K)⁻¹ * K = Real.sqrt K := by
      rw [inv_mul_eq_div, div_eq_iff hs.ne', hsq]
    rw [one_div, inv_inv, h1]; ring
  rwa [this] at h

/-! ## `C` を単位行列に直す段（X 127–141 行の `m = 1` の塊） -/

/-- Vandermonde：`Σ_ℓ C(i,ℓ) C(j,ℓ) = C(i+j, i)`（X 130–131 行）。 -/
theorem sum_choose_mul_choose (i j : ℕ) :
    ∑ l ∈ range (i + 1), i.choose l * j.choose l = (i + j).choose i := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hl)
  dsimp only
  rw [show i + 1 - 1 - l = i - l by omega, Nat.choose_symm hl']

/-- `P_{iℓ} = C(i, ℓ)`（`0 ≤ i, ℓ < M`、X 127–128 行）。 -/
def binP (M : ℕ) : Matrix (Fin M) (Fin M) ℤ := fun i l => ((i : ℕ).choose l : ℤ)

/-- `P Pᵀ = [C(i+j, i)]`（X 129–131 行）。 -/
theorem binP_mul_transpose (M : ℕ) :
    binP M * (binP M).transpose = Matrix.of fun i j : Fin M => (((i : ℕ) + j).choose i : ℤ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  simp only [binP, Matrix.transpose_apply]
  rw [Fin.sum_univ_eq_sum_range (fun l => ((i : ℕ).choose l : ℤ) * ((j : ℕ).choose l : ℤ)) M,
    ← Finset.sum_subset (range_subset_range.2 (show (i : ℕ) + 1 ≤ M from i.2))]
  · exact_mod_cast sum_choose_mul_choose i j
  · intro l _ hl
    rw [Nat.choose_eq_zero_of_lt (by simp at hl; omega)]
    simp

/-- `P` は対角が 1 の下三角なので `det P = 1`（X 134–135, 138 行の `m = 1` の場合）。 -/
theorem det_binP (M : ℕ) : (binP M).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [binP]
  · intro i j hij
    have : (i : ℕ) < j := by
      have := OrderDual.toDual_lt_toDual.mp hij; exact this
    simp [binP, Nat.choose_eq_zero_of_lt this]

/-- `m = 1` の塊の `C = [(-1)^i C(i+j, i)]`（X 36 行の `m = 1`）は `ℤ` 上で可逆
（X 138–139 行：`C = (符号の対角) · P Pᵀ`、`det = ±1`）。 -/
theorem crossC_one_isUnit (M : ℕ) :
    IsUnit (Matrix.of fun i j : Fin M => (-1 : ℤ) ^ (i : ℕ) * (((i : ℕ) + j).choose i : ℤ)) := by
  have h : (Matrix.of fun i j : Fin M => (-1 : ℤ) ^ (i : ℕ) * (((i : ℕ) + j).choose i : ℤ)) =
      Matrix.diagonal (fun i : Fin M => (-1 : ℤ) ^ (i : ℕ)) * (binP M * (binP M).transpose) := by
    rw [binP_mul_transpose]
    ext i j
    simp [Matrix.diagonal_mul]
  rw [h, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_binP, Matrix.det_diagonal, mul_one, mul_one]
  exact IsUnit.prod_univ_iff.2 fun i => (isUnit_neg_one (α := ℤ)).pow _
/-! ## `m = 2` の交差の恒等式の真空成分：二項係数の部分 -/

/-- 上側の Vandermonde：`Σ_{t=0}^{T} C(t,a) C(T-t,b) = C(T+1, a+b+1)`。 -/
theorem sum_choose_mul_choose_sub (a b T : ℕ) :
    ∑ t ∈ range (T + 1), t.choose a * (T - t).choose b = (T + 1).choose (a + b + 1) := by
  induction b generalizing T with
  | zero =>
    simp only [Nat.choose_zero_right, mul_one, add_zero]
    induction T with
    | zero =>
      cases a with
      | zero => simp
      | succ a => simp [Nat.choose_eq_zero_of_lt (show 1 < a + 1 + 1 by omega)]
    | succ T ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (T + 1) a]
      ring
  | succ b ihb =>
    induction T with
    | zero => simp [Nat.choose_eq_zero_of_lt]
    | succ T ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hsplit : ∀ t ∈ range (T + 1), t.choose a * (T + 1 - t).choose (b + 1) =
          t.choose a * (T - t).choose b + t.choose a * (T - t).choose (b + 1) := by
        intro t ht
        have ht' : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
        rw [show T + 1 - t = (T - t) + 1 by omega, Nat.choose_succ_succ]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ihb, ih,
        show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, Nat.choose_succ_succ (T + 1) (a + b + 1)]

/-- `C(-1-y, n) = (-1)^n C(y+n, n)`（一般化二項係数の上の引数の符号反転）。 -/
theorem choose_neg_one_sub (y n : ℕ) :
    Ring.choose (-1 - (y : ℤ)) n = (-1) ^ n * ((y + n).choose n : ℤ) := by
  rw [show (-1 - (y : ℤ)) = -((y + 1 : ℕ) : ℤ) by push_cast; ring, Ring.choose_neg,
    show ((y + 1 : ℕ) : ℤ) + n - 1 = ((y + n : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast,
    Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]

/-- `C(x, j) C(-1-x, i) = (-1)^i C(i+j, i) C(x+i, i+j)`。 -/
theorem choose_mul_choose_neg (x i j : ℕ) :
    (x.choose j : ℤ) * Ring.choose (-1 - (x : ℤ)) i =
      (-1) ^ i * (((i + j).choose i : ℤ) * ((x + i).choose (i + j) : ℤ)) := by
  rw [choose_neg_one_sub]
  have := Nat.choose_mul (n := x + i) (k := i + j) (s := i) (by omega)
  rw [show x + i - i = x by omega, show i + j - i = j by omega] at this
  have h' : ((x + i).choose i : ℤ) * (x.choose j : ℤ) =
      ((x + i).choose (i + j) : ℤ) * ((i + j).choose i : ℤ) := by exact_mod_cast this.symm
  linear_combination (-1 : ℤ) ^ i * h'

/-- 上側の Vandermonde のずらした形：`Σ_{x=0}^{R} C(x+i₂, i₂+j₁) C(R-x+i₁, i₁+j₂) = C(R+i₁+i₂+1, L)`。 -/
theorem sum_choose_shift (i₁ i₂ j₁ j₂ R : ℕ) :
    ∑ x ∈ range (R + 1), (x + i₂).choose (i₂ + j₁) * (R - x + i₁).choose (i₁ + j₂) =
      (R + i₁ + i₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) := by
  have hV := sum_choose_mul_choose_sub (i₂ + j₁) (i₁ + j₂) (R + i₁ + i₂)
  rw [show R + i₁ + i₂ + 1 = i₂ + (R + 1) + i₁ by ring, Finset.sum_range_add,
    Finset.sum_range_add] at hV
  rw [show (i₂ + j₁) + (i₁ + j₂) + 1 = i₁ + i₂ + j₁ + j₂ + 1 by ring,
    show i₂ + (R + 1) + i₁ = R + i₁ + i₂ + 1 by ring] at hV
  rw [← hV]
  have h1 : ∑ k ∈ range i₂, k.choose (i₂ + j₁) * (R + i₁ + i₂ - k).choose (i₁ + j₂) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), zero_mul]
  have h3 : ∑ k ∈ range i₁, (i₂ + (R + 1) + k).choose (i₂ + j₁) *
      (R + i₁ + i₂ - (i₂ + (R + 1) + k)).choose (i₁ + j₂) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (n := R + i₁ + i₂ - (i₂ + (R + 1) + k))
        (by simp at hk; omega), mul_zero]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ≤ R := Nat.lt_succ_iff.mp (mem_range.mp hx)
  rw [show R + i₁ + i₂ - (i₂ + x) = R - x + i₁ by omega, add_comm i₂ x]

/-- 2 つの縮約の積を内部の分け方 `x + y = R` で足した値（`m = 2` の真空期待値の和）：
`Σ_x C(x,j₁) C(y,j₂) C(-1-y,i₁) C(-1-x,i₂) = (-1)^{i₁+i₂} C(i₂+j₁,i₂) C(i₁+j₂,i₁) C(R+i₁+i₂+1, L)`、
`L = i₁+i₂+j₁+j₂+1`（X 69–71 行の「全マッチングの極の位数は `L+1`」の係数の形）。 -/
theorem sum_four_choose (i₁ i₂ j₁ j₂ R : ℕ) :
    ∑ x ∈ range (R + 1), ((x.choose j₁ : ℤ) * ((R - x).choose j₂ : ℤ) *
      (Ring.choose (-1 - ((R - x : ℕ) : ℤ)) i₁ * Ring.choose (-1 - (x : ℤ)) i₂)) =
      (-1) ^ (i₁ + i₂) * (((i₂ + j₁).choose i₂ : ℤ) * ((i₁ + j₂).choose i₁ : ℤ)) *
        ((R + i₁ + i₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) : ℤ) := by
  have h := sum_choose_shift i₁ i₂ j₁ j₂ R
  have hz : ((R + i₁ + i₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) : ℤ) =
      ∑ x ∈ range (R + 1), ((x + i₂).choose (i₂ + j₁) : ℤ) * ((R - x + i₁).choose (i₁ + j₂) : ℤ) := by
    rw [← h]; push_cast; rfl
  rw [hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 := choose_mul_choose_neg x i₂ j₁
  have e2 := choose_mul_choose_neg (R - x) i₁ j₂
  rw [pow_add]
  linear_combination ((R - x).choose j₂ * Ring.choose (-1 - ((R - x : ℕ) : ℤ)) i₁ : ℤ) * e1 +
    ((-1) ^ i₂ * (((i₂ + j₁).choose i₂ : ℤ) * ((x + i₂).choose (i₂ + j₁) : ℤ))) * e2
/-! ## `m = 2`：真空成分（空集合 `∅` の行と列）の計算 -/

/-- 消滅 `φ_l`（`l < 0`）は真空 `∅` を 0 に送る。 -/
theorem mul_phi_vac {l : ℤ} (hl : l < 0) (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R)
    (T : Finset (Fin N)) : (M * phi l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) T ∅ = 0 := by
  unfold phi
  rw [dif_neg (by omega)]
  split_ifs with h
  · rw [mul_Dm]; simp
  · simp

/-- 生成 `φ_k`（`k ≥ 0`）は左から真空 `∅` の行に当たると 0。 -/
theorem phi_mul_vac {k : ℤ} (hk : 0 ≤ k) (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R)
    (S : Finset (Fin N)) : (phi k * M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ S = 0 := by
  unfold phi
  split_ifs with h h'
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun U _ => ?_
    simp only [Lm]
    rw [if_neg (fun h => Finset.insert_ne_empty _ _ h.2.symm), zero_mul]
  · omega
  · simp

/-- 真空の 2 点関数 `⟨φ_k φ_l⟩ = [0 ≤ l < N, k + l = -1]`。 -/
def om2 (k l : ℤ) : R := if 0 ≤ l ∧ l < (N : ℤ) ∧ k + l = -1 then 1 else 0

theorem anticomm_cre (k l : ℤ) (hl0 : 0 ≤ l) :
    (phi k * phi l + phi l * phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (om2 (N := N) k l : R) • 1 := by
  rw [phi_anticomm]; unfold om2
  split_ifs <;> first | omega | simp

theorem vac_phi_phi (k l : ℤ) :
    (phi k * phi l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ = om2 (N := N) k l := by
  by_cases hl : l < 0
  · rw [mul_phi_vac hl]; unfold om2; rw [if_neg (by omega)]
  · have h := eq_sub_of_add_eq (anticomm_cre (R := R) (N := N) k l (by omega))
    rw [h, Matrix.sub_apply, Matrix.smul_apply, phi_mul_vac (k := l) (by omega)]
    simp

/-- 4 つの積で、最後の因子を左端へ反交換で運ぶ式。 -/
theorem move_last (a b c d : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (e1 e2 e3 : R)
    (h1 : a * d + d * a = e1 • 1) (h2 : b * d + d * b = e2 • 1) (h3 : c * d + d * c = e3 • 1) :
    a * b * c * d = e3 • (a * b) - e2 • (a * c) + e1 • (b * c) - d * a * b * c := by
  have hc : c * d = e3 • 1 - d * c := eq_sub_of_add_eq h3
  have hb : b * d = e2 • 1 - d * b := eq_sub_of_add_eq h2
  have ha : a * d = e1 • 1 - d * a := eq_sub_of_add_eq h1
  calc a * b * c * d = a * b * (c * d) := by rw [mul_assoc]
    _ = e3 • (a * b) - a * (b * d) * c := by
        rw [hc, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, ← mul_assoc, mul_assoc a b d]
    _ = e3 • (a * b) - (e2 • (a * c) - (a * d) * b * c) := by
        rw [hb, mul_sub, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc, ← mul_assoc]
    _ = _ := by
        rw [ha, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        abel

/-- 真空の 4 点関数（Wick）。 -/
theorem vac_phi4 (k1 k2 k3 k4 : ℤ) :
    (phi k1 * phi k2 * phi k3 * phi k4 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      om2 (N := N) k3 k4 * om2 (N := N) k1 k2 - om2 (N := N) k2 k4 * om2 (N := N) k1 k3 +
        om2 (N := N) k1 k4 * om2 (N := N) k2 k3 := by
  by_cases h4 : k4 < 0
  · rw [mul_phi_vac h4]; simp [om2, show ¬ (0 ≤ k4) by omega]
  · rw [move_last _ _ _ _ _ _ _ (anticomm_cre k1 k4 (by omega)) (anticomm_cre k2 k4 (by omega))
      (anticomm_cre k3 k4 (by omega))]
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, vac_phi_phi, vac_phi_phi, vac_phi_phi, mul_assoc (phi k4 * phi k1),
      mul_assoc (phi k4), phi_mul_vac (k := k4) (by omega)]
    simp only [smul_eq_mul, sub_zero]

/-- 正規積 `:φ_k φ_l:`（X 21–23 行）：消滅（`k < 0`）が生成（`l ≥ 0`）の左にあるときだけ
入れ替えて符号 `-1` を付ける。 -/
def nord (k l : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  if k < 0 ∧ 0 ≤ l then -(phi l * phi k) else phi k * phi l

/-- 正規積 2 つの積の真空成分：左の 2 つが消滅、右の 2 つが生成のときだけ残り、
2 通りの縮約の差になる。 -/
theorem vac_nord_nord (k1 l1 k2 l2 : ℤ) :
    (nord k1 l1 * nord k2 l2 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      if k1 < 0 ∧ l1 < 0 ∧ 0 ≤ k2 ∧ 0 ≤ l2 then
        om2 (N := N) k1 l2 * om2 (N := N) l1 k2 - om2 (N := N) k1 k2 * om2 (N := N) l1 l2
      else 0 := by
  have nA : ∀ k l : ℤ, ¬ (k < 0 ∧ 0 ≤ l) →
      (nord k l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = phi k * phi l :=
    fun k l h => if_neg h
  have nB : ∀ k l : ℤ, k < 0 → 0 ≤ l →
      (nord k l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = -(phi l * phi k) :=
    fun k l h1 h2 => if_pos ⟨h1, h2⟩
  by_cases hl2 : l2 < 0
  · rw [if_neg (by omega), nA k2 l2 (by omega), ← mul_assoc, mul_phi_vac hl2]
  by_cases hk2 : k2 < 0
  · rw [if_neg (by omega), nB k2 l2 hk2 (by omega), mul_neg, ← mul_assoc, Matrix.neg_apply,
      mul_phi_vac hk2, neg_zero]
  rw [nA k2 l2 (by omega)]
  by_cases hk1 : 0 ≤ k1
  · rw [if_neg (by omega), nA k1 l1 (by omega), mul_assoc, phi_mul_vac hk1]
  by_cases hl1 : 0 ≤ l1
  · rw [if_neg (by omega), nB k1 l1 (by omega) hl1, neg_mul, Matrix.neg_apply, mul_assoc,
      phi_mul_vac hl1, neg_zero]
  rw [if_pos ⟨by omega, by omega, by omega, by omega⟩, nA k1 l1 (by omega), ← mul_assoc,
    vac_phi4]
  have h0 : (om2 (N := N) k1 l1 : R) = 0 := by unfold om2; rw [if_neg (by omega)]
  have h0' : (om2 (N := N) k2 l2 : R) = 0 := by unfold om2; rw [if_neg (by omega)]
  rw [h0, h0']; ring
/-- 2 個の場の正規積の係数の重み `C(κ, i₁) C(T-κ, i₂)`（`κ, T-κ` は 2 つの `φ` の添字）。 -/
def cY (i₁ i₂ : ℕ) (T κ : ℤ) : ℤ := Ring.choose κ i₁ * Ring.choose (T - κ) i₂

/-- 添字の和 `T` で書いた `|I| = 2` の場の係数：`Σ_κ C(κ,i₁) C(T-κ,i₂) :φ_κ φ_{T-κ}:`。
`κ = k - N`（`k < 2N`）は `φ` が 0 でない添字 `[-N, N)` を走る。 -/
def Yt (i₁ i₂ : ℕ) (T : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ k ∈ range (2 * N), ((cY i₁ i₂ T ((k : ℤ) - N) : ℤ) : R) •
    nord ((k : ℤ) - N) (T - ((k : ℤ) - N))

/-- `I = {i₁, i₂}` の正規積の場 `Y_I(z) = :ψ_{i₁}(z) ψ_{i₂}(z):`（X 17 行）の `[z^b]` 係数。
`[z^p]ψ_{i₁} = C(p+i₁,i₁) φ_{p+i₁}` と `[z^{b-p}]ψ_{i₂}` の正規積を `p` で足したもので、
`φ` の添字の和は `T = b + i₁ + i₂`。原典は `p` をすべての整数で足すが、範囲外の `φ` は 0。 -/
def Y2 (i₁ i₂ : ℕ) (b : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R := Yt i₁ i₂ (b + i₁ + i₂)

theorem vac_Yt_expand (i₁ i₂ j₁ j₂ : ℕ) (T T' : ℤ) :
    (Yt i₁ i₂ T * Yt j₁ j₂ T' : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ∑ k1 ∈ range (2 * N), ∑ k2 ∈ range (2 * N),
        ((cY i₁ i₂ T ((k1 : ℤ) - N) : ℤ) : R) * ((cY j₁ j₂ T' ((k2 : ℤ) - N) : ℤ) : R) *
          (nord ((k1 : ℤ) - N) (T - ((k1 : ℤ) - N)) * nord ((k2 : ℤ) - N) (T' - ((k2 : ℤ) - N)) :
            Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ := by
  unfold Yt
  rw [Finset.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]

/-- 真空成分の各項：2 つの縮約のどちらかが `κ₁` を決める。 -/
theorem vac_pt (c1 : ℤ → R) (c2 : R) (κ1 κ2 : ℤ) (R' : ℕ) (hN : (R' : ℤ) < N) (hk2 : κ2 < N) :
    c1 κ1 * c2 * (nord κ1 (-2 - R' - κ1) * nord κ2 (R' - κ2) :
      Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      if 0 ≤ κ2 ∧ κ2 ≤ R' then
        (if κ1 = κ2 - R' - 1 then c1 (κ2 - R' - 1) * c2 else 0) -
          (if κ1 = -1 - κ2 then c1 (-1 - κ2) * c2 else 0)
      else 0 := by
  rw [vac_nord_nord]
  unfold om2
  split_ifs <;> first | omega | (subst_vars; ring1) | ring1 | (subst_vars; rename_i h; rw [h]; ring1)

theorem sum_range_ite_eq (A : R) (u : ℤ) (hu1 : -(N : ℤ) ≤ u) (hu2 : u < N) :
    ∑ k ∈ range (2 * N), (if (k : ℤ) - N = u then A else 0) = A := by
  rw [Finset.sum_eq_single_of_mem (u + N).toNat (by simp; omega)]
  · rw [if_pos (by omega)]
  · intro k _ hk
    rw [if_neg]; intro h; apply hk; omega

theorem sum_range_window (g : ℤ → R) (R' : ℕ) (hN : R' < N) :
    ∑ k ∈ range (2 * N), (if 0 ≤ (k : ℤ) - N ∧ (k : ℤ) - N ≤ R' then g ((k : ℤ) - N) else 0) =
      ∑ x ∈ range (R' + 1), g x := by
  rw [← Finset.sum_filter]
  have : (range (2 * N)).filter (fun k : ℕ => 0 ≤ (k : ℤ) - N ∧ (k : ℤ) - N ≤ R') =
      Ico N (N + R' + 1) := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, show N + R' + 1 - N = R' + 1 by omega]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1; push_cast; ring

/-- `m = 2` の真空期待値 `⟨Y_I Y_J⟩`（`Y_J` の添字の和 `R' ≥ 0`、`R' < N`）。 -/
theorem vac_Yt_pos (i₁ i₂ j₁ j₂ R' : ℕ) (hN : R' < N) :
    (Yt i₁ i₂ (-2 - R') * Yt j₁ j₂ R' : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ∑ x ∈ range (R' + 1), (((cY i₁ i₂ (-2 - R') ((x : ℤ) - R' - 1) -
        cY i₁ i₂ (-2 - R') (-1 - x)) * cY j₁ j₂ R' x : ℤ) : R) := by
  rw [vac_Yt_expand, Finset.sum_comm]
  have hin : ∀ k2 ∈ range (2 * N), (∑ k1 ∈ range (2 * N),
      ((cY i₁ i₂ (-2 - R') ((k1 : ℤ) - N) : ℤ) : R) * ((cY j₁ j₂ R' ((k2 : ℤ) - N) : ℤ) : R) *
        (nord ((k1 : ℤ) - N) ((-2 - R') - ((k1 : ℤ) - N)) * nord ((k2 : ℤ) - N) (R' - ((k2 : ℤ) - N)) :
          Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅) =
      if 0 ≤ (k2 : ℤ) - N ∧ (k2 : ℤ) - N ≤ R' then
        (fun κ2 : ℤ => (((cY i₁ i₂ (-2 - R') (κ2 - R' - 1) - cY i₁ i₂ (-2 - R') (-1 - κ2)) *
          cY j₁ j₂ R' κ2 : ℤ) : R)) ((k2 : ℤ) - N) else 0 := by
    intro k2 hk2
    have hk2' : (k2 : ℤ) - N < N := by simp at hk2; omega
    refine Eq.trans (Finset.sum_congr rfl fun k1 _ => vac_pt (fun κ => ((cY i₁ i₂ (-2 - R') κ : ℤ) : R))
      ((cY j₁ j₂ R' ((k2 : ℤ) - N) : ℤ) : R) ((k1 : ℤ) - N) ((k2 : ℤ) - N) R' (by omega) hk2') ?_
    split_ifs with hP
    · rw [Finset.sum_sub_distrib, sum_range_ite_eq _ _ (by omega) (by omega),
        sum_range_ite_eq _ _ (by omega) (by omega)]
      push_cast; ring
    · simp
  rw [Finset.sum_congr rfl hin]
  refine Eq.trans (sum_range_window (fun κ2 : ℤ => (((cY i₁ i₂ (-2 - R') (κ2 - R' - 1) -
    cY i₁ i₂ (-2 - R') (-1 - κ2)) * cY j₁ j₂ R' κ2 : ℤ) : R)) R' hN) ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only

/-- `Y_J` の添字の和が負なら真空期待値は 0。 -/
theorem vac_Yt_neg (i₁ i₂ j₁ j₂ : ℕ) (T T' : ℤ) (hT' : T' < 0) :
    (Yt i₁ i₂ T * Yt j₁ j₂ T' : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ = 0 := by
  rw [vac_Yt_expand]
  refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 _ => ?_
  rw [vac_nord_nord, if_neg (by omega), mul_zero]
/-- `det [C(i+j, i)]`（`I = {i₁, i₂}`, `J = {j₁, j₂}`、X 37 行の行列式）。 -/
def detIJ (i₁ i₂ j₁ j₂ : ℕ) : ℤ :=
  ((i₁ + j₁).choose i₁ : ℤ) * ((i₂ + j₂).choose i₂ : ℤ) -
    ((i₁ + j₂).choose i₁ : ℤ) * ((i₂ + j₁).choose i₂ : ℤ)

/-- `C_{IJ} = (-1)^{C(2,2) + i₁ + i₂} det [C(i+j, i)]`（X 36–37 行の `m = 2`）。 -/
def CIJ2 (i₁ i₂ j₁ j₂ : ℕ) : ℤ := (-1) ^ (1 + i₁ + i₂) * detIJ i₁ i₂ j₁ j₂

/-- 真空期待値の閉じた形：`⟨Y_I Y_J⟩ = C_{IJ} · C(R'+i₁+i₂+1, L)`（`Y_J` の添字の和 `R' ≥ 0`）。 -/
theorem vac_closed (i₁ i₂ j₁ j₂ R' : ℕ) (hN : R' < N) :
    (Yt i₁ i₂ (-2 - R') * Yt j₁ j₂ R' : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((CIJ2 i₁ i₂ j₁ j₂ * ((R' + i₁ + i₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) : ℤ) : ℤ) : R) := by
  rw [vac_Yt_pos _ _ _ _ _ hN, ← Int.cast_sum]
  congr 1
  have hpt : ∀ x ∈ range (R' + 1),
      (cY i₁ i₂ (-2 - R') ((x : ℤ) - R' - 1) - cY i₁ i₂ (-2 - R') (-1 - x)) * cY j₁ j₂ R' x =
        (x.choose j₁ : ℤ) * ((R' - x).choose j₂ : ℤ) *
          (Ring.choose (-1 - ((R' - x : ℕ) : ℤ)) i₁ * Ring.choose (-1 - (x : ℤ)) i₂) -
        (x.choose j₁ : ℤ) * ((R' - x).choose j₂ : ℤ) *
          (Ring.choose (-1 - ((R' - x : ℕ) : ℤ)) i₂ * Ring.choose (-1 - (x : ℤ)) i₁) := by
    intro x hx
    have hx' : x ≤ R' := Nat.lt_succ_iff.mp (mem_range.mp hx)
    unfold cY
    rw [show (x : ℤ) - R' - 1 = -1 - ((R' - x : ℕ) : ℤ) by omega,
      show (-2 - (R' : ℤ)) - (-1 - ((R' - x : ℕ) : ℤ)) = -1 - x by omega,
      show (-2 - (R' : ℤ)) - (-1 - x) = -1 - ((R' - x : ℕ) : ℤ) by omega,
      show (R' : ℤ) - x = ((R' - x : ℕ) : ℤ) by omega]
    simp only [Ring.choose_natCast]
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, sum_four_choose, sum_four_choose,
    show R' + i₂ + i₁ + 1 = R' + i₁ + i₂ + 1 by ring,
    show i₂ + i₁ + j₁ + j₂ + 1 = i₁ + i₂ + j₁ + j₂ + 1 by ring, show i₂ + i₁ = i₁ + i₂ by ring]
  unfold CIJ2 detIJ
  rw [pow_add, pow_add, pow_add]
  ring

/-- 2 つの順序の真空期待値の差：`⟨Y_I(b) Y_J(b')⟩ - ⟨Y_J(b') Y_I(b)⟩ = C_{IJ} C(b'+L, L)`
（`b + b' = -(L+1)`。一般化二項係数なので、`b' ≥ 0` 側と `b' ≤ -L-1` 側が 1 つの多項式で
つながる。X 72–73 行の「`1/(z-w)` の 2 通りの展開の差」の係数の形）。 -/
theorem vac_Y2_sub (i₁ i₂ j₁ j₂ : ℕ) (b b' : ℤ) (hb : b + b' = -((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) + 1))
    (h1 : b' + j₁ + j₂ < N) (h2 : b + i₁ + i₂ < N) :
    (Y2 i₁ i₂ b * Y2 j₁ j₂ b' - Y2 j₁ j₂ b' * Y2 i₁ i₂ b :
      Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((CIJ2 i₁ i₂ j₁ j₂ * Ring.choose (b' + (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) (i₁ + i₂ + j₁ + j₂ + 1) :
        ℤ) : R) := by
  rw [Matrix.sub_apply]
  unfold Y2
  push_cast at hb
  rcases le_or_gt 0 (b' + j₁ + j₂) with hp | hn
  · obtain ⟨R', hR'⟩ := Int.eq_ofNat_of_zero_le hp
    rw [hR', show b + i₁ + i₂ = -2 - (R' : ℤ) by omega, vac_closed _ _ _ _ R' (by omega),
      vac_Yt_neg _ _ _ _ _ _ (by omega), sub_zero,
      show b' + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) = ((R' + i₁ + i₂ + 1 : ℕ) : ℤ) by push_cast; omega,
      Ring.choose_natCast]
  · rcases le_or_gt 0 (b + i₁ + i₂) with hp2 | hn2
    · obtain ⟨R', hR'⟩ := Int.eq_ofNat_of_zero_le hp2
      rw [hR', show b' + j₁ + j₂ = -2 - (R' : ℤ) by omega, vac_closed _ _ _ _ R' (by omega),
        vac_Yt_neg _ _ _ _ _ _ (by omega), zero_sub,
        show b' + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) = -((R' : ℤ) + 1 - i₁ - i₂) by push_cast; omega,
        Ring.choose_neg,
        show (R' : ℤ) + 1 - i₁ - i₂ + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) - 1 =
          ((R' + j₁ + j₂ + 1 : ℕ) : ℤ) by push_cast; ring,
        Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]
      have hs : ∀ a c : ℕ, (a + c).choose a = (c + a).choose c := fun a c => by
        rw [Nat.choose_symm_add, add_comm]
      unfold CIJ2 detIJ
      rw [hs j₁ i₁, hs j₂ i₂, hs j₁ i₂, hs j₂ i₁,
        show j₁ + j₂ + i₁ + i₂ + 1 = i₁ + i₂ + j₁ + j₂ + 1 by ring]
      have hsgn : ((-1 : ℤ) ^ (1 + i₁ + i₂)) * (-1) ^ (i₁ + i₂ + j₁ + j₂ + 1) =
          -(-1) ^ (1 + j₁ + j₂) := by
        rw [← pow_add, show 1 + i₁ + i₂ + (i₁ + i₂ + j₁ + j₂ + 1) = 2 * (i₁ + i₂ + 1) + (j₁ + j₂) by
          ring, pow_add, pow_mul, show 1 + j₁ + j₂ = 1 + (j₁ + j₂) by ring, pow_add]
        simp only [even_two, Even.neg_one_pow, one_pow, one_mul, pow_one]
        ring
      rw [← Int.cast_neg]
      congr 1
      linear_combination (-((((i₁ + j₁).choose i₁ : ℤ) * ((i₂ + j₂).choose i₂ : ℤ) -
        ((i₁ + j₂).choose i₁ : ℤ) * ((i₂ + j₁).choose i₂ : ℤ)) *
          ((R' + j₁ + j₂ + 1).choose (i₁ + i₂ + j₁ + j₂ + 1) : ℤ))) * hsgn
    · rw [vac_Yt_neg _ _ _ _ _ _ hn, vac_Yt_neg _ _ _ _ _ _ hn2, sub_zero,
        show b' + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) = ((i₁ + i₂ : ℕ) : ℤ) by push_cast; omega,
        Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp
/-- `m = 2` の交差の作用素：`(z-w)^L (Y_I(z) Y_J(w) - Y_J(w) Y_I(z))` の `[z^{-s-1} w^s]` 係数
（`m = 2` なので `(-1)^{m²} = 1`、`L = h + h' - 1 = i₁ + i₂ + j₁ + j₂ + 1`、X 28–33 行）。 -/
def crossTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1),
    (((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) : ℤ) : R) •
      (Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) * Y2 j₁ j₂ (s - t) -
        Y2 j₁ j₂ (s - t) * Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)))

/-- 交差の恒等式（`m = |I| = |J| = 2`、有限 `N`）の真空成分：打ち切りが効かない範囲
（`s + j₁ + j₂ < N`, `i₁ + i₂ ≤ s + N`）で、`[z^{-s-1} w^s]` 係数の `(∅, ∅)` 成分は
`C_{IJ} = (-1)^{1+i₁+i₂} det [C(i+j, i)]_{i∈I, j∈J}`（X 30–38 行の `m = 2` の場合）。
原典は作用素としての等式（全成分）を述べる。有限 `N` では高いモードを含む状態で打ち切りの
誤差が残る（数値で確認、`N = 8`）ので、ここで示すのは真空成分だけ。 -/
theorem crossing_two_vacuum (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) (h1 : s + j₁ + j₂ < N)
    (h2 : (i₁ : ℤ) + i₂ ≤ s + N) :
    (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) := by
  unfold crossTwo
  rw [Matrix.sum_apply]
  have hterm : ∀ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1),
      ((((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) : ℤ) : R) •
        (Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) * Y2 j₁ j₂ (s - t) -
          Y2 j₁ j₂ (s - t) * Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ))) :
            Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
        ((((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ)) * (CIJ2 i₁ i₂ j₁ j₂ *
          Ring.choose ((s - t) + (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) (i₁ + i₂ + j₁ + j₂ + 1)) : ℤ) : R) := by
    intro t ht
    have ht' : t ≤ i₁ + i₂ + j₁ + j₂ + 1 := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [Matrix.smul_apply, vac_Y2_sub _ _ _ _ _ _ (by push_cast; ring) (by omega)
      (by push_cast; omega), smul_eq_mul]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Int.cast_sum]
  congr 1
  have key := binom_key 0 (i₁ + i₂ + j₁ + j₂ + 1) s
  simp only [zero_add, Ring.choose_zero_right, one_mul, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one] at key
  calc ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1), (-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) *
        (CIJ2 i₁ i₂ j₁ j₂ * Ring.choose ((s - t) + (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) (i₁ + i₂ + j₁ + j₂ + 1))
      = CIJ2 i₁ i₂ j₁ j₂ * ∑ a ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1), (-1 : ℤ) ^ a *
          ((i₁ + i₂ + j₁ + j₂ + 1).choose a : ℤ) *
            Ring.choose (s + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) - a) (i₁ + i₂ + j₁ + j₂ + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show s - t + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) = s + ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) - t
          by ring]
        ring
    _ = CIJ2 i₁ i₂ j₁ j₂ := by rw [key, mul_one]


/-! ## `m = 2`：低いモードの状態の上での作用素の等式

方針：(1) 交差の作用素はエネルギーを保つので、真空の列は真空成分だけ（`crossTwo_col_vac`）。
(2) 低いモード `b` の生成 `c_b = φ_b` と交差の作用素は可換（`crossTwo_comm`）。交換子
`[Y_I, φ_k]` は `φ` 1 個に比例し（`Yt_comm`）、二重の交換子の係数は `t` の多項式で次数 `< L`、
`L` 階の差分で消える（`gT_alt_sum`）。(3) 低いモードの状態は真空に `c_b` を掛けたものなので、
列ごとに帰納法（`crossing_two_low`）。 -/

/-- 作用素 `M` は 2 倍のエネルギー `e2` を `d` だけずらす（0 でない成分 `(T, S)` で `e2 T = e2 S + d`）。 -/
def Shifts (M : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (d : ℤ) : Prop :=
  ∀ T S, M T S ≠ 0 → e2 T = e2 S + d

theorem Shifts.of_eq {M : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d d' : ℤ} (h : Shifts M d)
    (e : d = d') : Shifts M d' := e ▸ h

theorem Shifts.zero (d : ℤ) : Shifts (0 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) d :=
  fun T S h => (h (Matrix.zero_apply T S)).elim

theorem Shifts.add {A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d : ℤ} (hA : Shifts A d)
    (hB : Shifts B d) : Shifts (A + B) d := by
  intro T S h
  rw [Matrix.add_apply] at h
  by_cases ha : A T S = 0
  · rw [ha, zero_add] at h; exact hB T S h
  · exact hA T S ha

theorem Shifts.neg {A : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d : ℤ} (hA : Shifts A d) :
    Shifts (-A) d := by
  intro T S h; rw [Matrix.neg_apply, neg_ne_zero] at h; exact hA T S h

theorem Shifts.sub {A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d : ℤ} (hA : Shifts A d)
    (hB : Shifts B d) : Shifts (A - B) d := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem Shifts.smul {A : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d : ℤ} (c : R)
    (hA : Shifts A d) : Shifts (c • A) d := by
  intro T S h; rw [Matrix.smul_apply, smul_eq_mul] at h; exact hA T S (right_ne_zero_of_mul h)

theorem Shifts.mul {A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R} {d₁ d₂ : ℤ}
    (hA : Shifts A d₁) (hB : Shifts B d₂) : Shifts (A * B) (d₁ + d₂) := by
  intro T S h
  rw [Matrix.mul_apply] at h
  obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hA T γ (left_ne_zero_of_mul hγ), hB γ S (right_ne_zero_of_mul hγ)]; ring

theorem Shifts.sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Finset (Fin N)) (Finset (Fin N)) R)
    {d : ℤ} (h : ∀ i ∈ s, Shifts (f i) d) : Shifts (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Shifts.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Shifts_phi (k : ℤ) : Shifts (phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (2 * k + 1) :=
  fun _ _ h => by have := phi_energy (R := R) h; omega

theorem Shifts_nord (k l : ℤ) :
    Shifts (nord k l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (2 * (k + l) + 2) := by
  unfold nord
  split_ifs
  · exact ((Shifts_phi l).mul (Shifts_phi k)).neg.of_eq (by ring)
  · exact ((Shifts_phi k).mul (Shifts_phi l)).of_eq (by ring)

theorem Shifts_Yt (i₁ i₂ : ℕ) (T : ℤ) :
    Shifts (Yt i₁ i₂ T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (2 * T + 2) :=
  Shifts.sum _ _ fun _ _ => ((Shifts_nord _ _).smul _).of_eq (by ring)

/-- 交差の作用素はエネルギーを保つ（X 24–26 行：`[z^b]Y_I` は `b + h(I)` だけずらす）。 -/
theorem Shifts_crossTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) :
    Shifts (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) 0 := by
  unfold crossTwo Y2
  refine Shifts.sum _ _ fun t _ => Shifts.smul _ (Shifts.sub ?_ ?_)
  · exact ((Shifts_Yt _ _ _).mul (Shifts_Yt _ _ _)).of_eq (by push_cast; ring)
  · exact ((Shifts_Yt _ _ _).mul (Shifts_Yt _ _ _)).of_eq (by push_cast; ring)

theorem e2_eq_zero {S : Finset (Fin N)} (h : e2 S = 0) : S = ∅ := by
  by_contra hS
  have : 0 < e2 S :=
    Finset.sum_pos (fun i _ => by positivity) (Finset.nonempty_iff_ne_empty.2 hS)
  omega

/-- 真空の列：`X α ∅ = C_{IJ} [α = ∅]`（真空成分とエネルギーの保存から）。 -/
theorem crossTwo_col_vac (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) (h1 : s + j₁ + j₂ < N)
    (h2 : (i₁ : ℤ) + i₂ ≤ s + N) (α : Finset (Fin N)) :
    (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅ =
      if α = ∅ then ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) else 0 := by
  split_ifs with hα
  · subst hα; exact crossing_two_vacuum i₁ i₂ j₁ j₂ s h1 h2
  · by_contra hne
    have := Shifts_crossTwo (R := R) i₁ i₂ j₁ j₂ s α ∅ hne
    have h0 : e2 (∅ : Finset (Fin N)) = 0 := by simp [e2]
    exact hα (e2_eq_zero (by omega))

/-! ### 交換子 `[Y_I, φ_k]` -/

theorem phi_eq_zero_of {k : ℤ} (h : ¬ (-(N : ℤ) ≤ k ∧ k < N)) :
    (phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = 0 := by
  unfold phi; rw [dif_neg (by omega), dif_neg (by omega)]

/-- 反交換子のスカラー `{φ_x, φ_k} = [x + k = -1, -N ≤ x < N]`。 -/
def ac (x k : ℤ) : R := if x + k = -1 ∧ -(N : ℤ) ≤ x ∧ x < N then 1 else 0

theorem phi_ac (x k : ℤ) :
    (phi x * phi k + phi k * phi x : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (ac (N := N) x k : R) • 1 := by
  rw [phi_anticomm]; unfold ac; split_ifs <;> simp

theorem comm_bil (a b c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (e₁ e₂ : R)
    (h1 : a * c + c * a = e₁ • 1) (h2 : b * c + c * b = e₂ • 1) :
    a * b * c - c * (a * b) = e₂ • a - e₁ • b := by
  have hb : b * c = e₂ • 1 - c * b := eq_sub_of_add_eq h2
  have ha : a * c = e₁ • 1 - c * a := eq_sub_of_add_eq h1
  calc a * b * c - c * (a * b) = a * (b * c) - c * (a * b) := by rw [mul_assoc]
    _ = e₂ • a - (a * c) * b - c * (a * b) := by
        rw [hb, mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
    _ = e₂ • a - e₁ • b := by
        rw [ha, sub_mul, smul_mul_assoc, one_mul, mul_assoc]; abel

/-- 正規積と `φ_k` の交換子：`[:φ_κ φ_l:, φ_k] = {φ_l, φ_k} φ_κ - {φ_κ, φ_k} φ_l`。 -/
theorem nord_comm (κ l k : ℤ) :
    (nord κ l * phi k - phi k * nord κ l : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (ac (N := N) l k : R) • phi κ - (ac (N := N) κ k : R) • phi l := by
  unfold nord
  split_ifs
  · have h := comm_bil (phi l) (phi κ) (phi k) _ _ (phi_ac (N := N) (R := R) l k) (phi_ac κ k)
    calc (-(phi l * phi κ) * phi k - phi k * -(phi l * phi κ) :
          Matrix (Finset (Fin N)) (Finset (Fin N)) R)
        = -(phi l * phi κ * phi k - phi k * (phi l * phi κ)) := by
          rw [neg_mul, mul_neg, sub_neg_eq_add]; abel
      _ = _ := by rw [h, neg_sub]
  · exact comm_bil _ _ _ _ _ (phi_ac κ k) (phi_ac l k)

theorem term_comm (i₁ i₂ : ℕ) (T k κ : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    ((cY i₁ i₂ T κ : ℤ) : R) • ((ac (N := N) (T - κ) k : R) •
      (phi κ : Matrix (Finset (Fin N)) (Finset (Fin N)) R) - (ac (N := N) κ k : R) • phi (T - κ)) =
      (if κ = T + 1 + k then ((cY i₁ i₂ T (T + 1 + k) : ℤ) : R) • phi (T + 1 + k) else 0) -
      (if κ = -1 - k then ((cY i₁ i₂ T (-1 - k) : ℤ) : R) • phi (T + 1 + k) else 0) := by
  rw [smul_sub]
  congr 1
  · unfold ac
    split_ifs with h1 h2 <;> first | (exfalso; omega) | (subst h2; simp) | simp
  · unfold ac
    split_ifs with h1 h2 <;>
      first | (exfalso; omega) | (subst h2; rw [show T - (-1 - k) = T + 1 + k by ring]; simp) | simp

theorem sum_window {M : Type*} [AddCommMonoid M] (A : M) (u : ℤ) :
    ∑ k ∈ range (2 * N), (if (k : ℤ) - N = u then A else 0) =
      if -(N : ℤ) ≤ u ∧ u < N then A else 0 := by
  split_ifs with hu
  · rw [Finset.sum_eq_single_of_mem (u + N).toNat (by simp; omega)]
    · rw [if_pos (by omega)]
    · intro k _ hk; rw [if_neg]; intro h; apply hk; omega
  · refine Finset.sum_eq_zero fun k hk => if_neg ?_
    simp at hk; omega

/-- `[Y_I, φ_k]` の係数：`C(T+1+k, i₁) C(-1-k, i₂) - C(-1-k, i₁) C(T+1+k, i₂)`。 -/
def dY (i₁ i₂ : ℕ) (T k : ℤ) : ℤ := cY i₁ i₂ T (T + 1 + k) - cY i₁ i₂ T (-1 - k)

/-- `[Y_I, φ_k] = dY · φ_{T+1+k}`（`T` は `Y_I` の添字の和、`-N ≤ k < N`）。 -/
theorem Yt_comm (i₁ i₂ : ℕ) (T k : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    (Yt i₁ i₂ T * phi k - phi k * Yt i₁ i₂ T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      ((dY i₁ i₂ T k : ℤ) : R) • phi (T + 1 + k) := by
  unfold Yt
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k' ∈ range (2 * N),
      (((cY i₁ i₂ T ((k' : ℤ) - N) : ℤ) : R) • nord ((k' : ℤ) - N) (T - ((k' : ℤ) - N)) * phi k -
        phi k * (((cY i₁ i₂ T ((k' : ℤ) - N) : ℤ) : R) • nord ((k' : ℤ) - N) (T - ((k' : ℤ) - N))) :
          Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      (if (k' : ℤ) - N = T + 1 + k then ((cY i₁ i₂ T (T + 1 + k) : ℤ) : R) • phi (T + 1 + k) else 0) -
      (if (k' : ℤ) - N = -1 - k then ((cY i₁ i₂ T (-1 - k) : ℤ) : R) • phi (T + 1 + k) else 0) := by
    intro k' _
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, nord_comm, term_comm i₁ i₂ T k _ hk1 hk2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_window, sum_window,
    if_pos (show -(N : ℤ) ≤ -1 - k ∧ -1 - k < N from ⟨by omega, by omega⟩)]
  unfold dY
  split_ifs with hu
  · rw [Int.cast_sub, sub_smul]
  · rw [phi_eq_zero_of hu]; simp

theorem comm_comm (A B c c₁ c₂ c₃ : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (dA dB dA' dB' : R)
    (hB : B * c - c * B = dB • c₁) (hA : A * c - c * A = dA • c₂)
    (hA' : A * c₁ - c₁ * A = dA' • c₃) (hB' : B * c₂ - c₂ * B = dB' • c₃) :
    (A * B - B * A) * c - c * (A * B - B * A) = (dB * dA' - dA * dB') • c₃ := by
  calc (A * B - B * A) * c - c * (A * B - B * A)
      = A * (B * c - c * B) - (B * c - c * B) * A -
          (B * (A * c - c * A) - (A * c - c * A) * B) := by noncomm_ring
    _ = dB • (A * c₁ - c₁ * A) - dA • (B * c₂ - c₂ * B) := by
        rw [hB, hA, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_sub, smul_sub]
    _ = _ := by rw [hA', hB', smul_smul, smul_smul, ← sub_smul]

/-- 二重の交換子：`[[Y_I(T), Y_J(T')], φ_k]`（`T + T' = -2`）は `φ_k` に比例する。 -/
theorem Yt_Yt_comm (i₁ i₂ j₁ j₂ : ℕ) (T T' k : ℤ) (hTT : T + T' = -2)
    (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) (hu1 : -(N : ℤ) ≤ T' + 1 + k) (hu2 : T' + 1 + k < N)
    (hv1 : -(N : ℤ) ≤ T + 1 + k) (hv2 : T + 1 + k < N) :
    ((Yt i₁ i₂ T * Yt j₁ j₂ T' - Yt j₁ j₂ T' * Yt i₁ i₂ T) * phi k -
      phi k * (Yt i₁ i₂ T * Yt j₁ j₂ T' - Yt j₁ j₂ T' * Yt i₁ i₂ T) :
        Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      ((dY j₁ j₂ T' k * dY i₁ i₂ T (T' + 1 + k) - dY i₁ i₂ T k * dY j₁ j₂ T' (T + 1 + k) : ℤ) : R) •
        phi k := by
  have hA' := Yt_comm (R := R) i₁ i₂ T (T' + 1 + k) hu1 hu2
  have hB' := Yt_comm (R := R) j₁ j₂ T' (T + 1 + k) hv1 hv2
  rw [show T + 1 + (T' + 1 + k) = k by omega] at hA'
  rw [show T' + 1 + (T + 1 + k) = k by omega] at hB'
  rw [comm_comm _ _ _ _ _ _ _ _ _ _ (Yt_comm j₁ j₂ T' k hk1 hk2) (Yt_comm i₁ i₂ T k hk1 hk2) hA' hB']
  push_cast; rfl

/-! ### 有限差分で消える係数 -/

/-- `g : ℕ → ℚ` は次数 `≤ d` の多項式の値。 -/
def PolyLe (d : ℕ) (g : ℕ → ℚ) : Prop :=
  ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧ ∀ t : ℕ, g t = P.eval (t : ℚ)

theorem PolyLe.mono {d d' : ℕ} {g : ℕ → ℚ} (h : PolyLe d g) (hd : d ≤ d') : PolyLe d' g := by
  obtain ⟨P, h1, h2⟩ := h; exact ⟨P, h1.trans hd, h2⟩

theorem PolyLe.congr {d : ℕ} {f g : ℕ → ℚ} (h : PolyLe d f) (he : ∀ t, f t = g t) : PolyLe d g := by
  obtain ⟨P, h1, h2⟩ := h; exact ⟨P, h1, fun t => by rw [← he, h2]⟩

theorem PolyLe.mul {d₁ d₂ : ℕ} {f g : ℕ → ℚ} (hf : PolyLe d₁ f) (hg : PolyLe d₂ g) :
    PolyLe (d₁ + d₂) (fun t => f t * g t) := by
  obtain ⟨P, hP1, hP2⟩ := hf; obtain ⟨Q, hQ1, hQ2⟩ := hg
  exact ⟨P * Q, Polynomial.natDegree_mul_le.trans (add_le_add hP1 hQ1),
    fun t => by rw [Polynomial.eval_mul, ← hP2, ← hQ2]⟩

theorem PolyLe.sub {d : ℕ} {f g : ℕ → ℚ} (hf : PolyLe d f) (hg : PolyLe d g) :
    PolyLe d (fun t => f t - g t) := by
  obtain ⟨P, hP1, hP2⟩ := hf; obtain ⟨Q, hQ1, hQ2⟩ := hg
  exact ⟨P - Q, (Polynomial.natDegree_sub_le P Q).trans (max_le hP1 hQ1),
    fun t => by rw [Polynomial.eval_sub, ← hP2, ← hQ2]⟩

/-- `t ↦ C(a t + c, n)` は次数 `≤ n` の多項式。 -/
theorem PolyLe.choose (a c : ℤ) (n : ℕ) (f : ℕ → ℤ) (hf : ∀ t : ℕ, f t = a * t + c) :
    PolyLe n (fun t => ((Ring.choose (f t) n : ℤ) : ℚ)) := by
  open Polynomial in
  refine ⟨C ((n.factorial : ℚ)⁻¹) * (descPochhammer ℚ n).comp (C (a : ℚ) * X + C (c : ℚ)), ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [descPochhammer_natDegree]
    calc n * (C (a : ℚ) * X + C (c : ℚ)).natDegree ≤ n * 1 := Nat.mul_le_mul_left _ natDegree_linear_le
      _ = n := mul_one n
  · intro t
    have h := factorial_mul_choose (f t) n
    have h' : (n.factorial : ℚ) * ((Ring.choose (f t) n : ℤ) : ℚ) =
        (descPochhammer ℚ n).eval ((f t : ℤ) : ℚ) := by
      rw [← descPochhammer_eval_cast ℚ n (f t), ← h, Int.cast_mul, Int.cast_natCast]
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X]
    rw [show (a : ℚ) * (t : ℚ) + c = ((f t : ℤ) : ℚ) by rw [hf t]; push_cast; ring, ← h']
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp

/-- 次数 `< L` の多項式の `L` 階の交代和は 0。 -/
theorem PolyLe.diff_zero {d L : ℕ} {g : ℕ → ℚ} (h : PolyLe d g) (hd : d < L) :
    ∑ t ∈ range (L + 1), (-1 : ℚ) ^ t * (L.choose t : ℚ) * g t = 0 := by
  obtain ⟨P, hPd, hP⟩ := h
  have hΔ := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (lt_of_le_of_lt hPd hd)) 0
  rw [fwdDiff_iter_eq_sum_shift] at hΔ
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at hΔ
  have hsum : ∑ t ∈ range (L + 1), (-1 : ℚ) ^ t * (L.choose t : ℚ) * g t =
      (-1) ^ L * ∑ k ∈ range (L + 1), (((-1 : ℤ) ^ (L - k) * L.choose k : ℤ) • P.eval (k : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hsign : (-1 : ℚ) ^ t = (-1) ^ L * (-1) ^ (L - t) := by
      rw [← pow_add, show L + (L - t) = t + 2 * (L - t) by omega, pow_add, pow_mul]
      simp
    rw [hP t, zsmul_eq_mul, hsign]
    push_cast
    ring
  rw [hsum, hΔ, mul_zero]

theorem polyLe_dY (i₁ i₂ : ℕ) (T k : ℕ → ℤ) (a b c e : ℤ) (hT : ∀ t : ℕ, T t = a * t + b)
    (hk : ∀ t : ℕ, k t = c * t + e) :
    PolyLe (i₁ + i₂) (fun t => ((dY i₁ i₂ (T t) (k t) : ℤ) : ℚ)) := by
  have p1 := PolyLe.choose (a + c) (b + 1 + e) i₁ (fun t => T t + 1 + k t)
    (fun t => by simp only [hT, hk]; ring)
  have p2 := PolyLe.choose (-c) (-1 - e) i₂ (fun t => T t - (T t + 1 + k t))
    (fun t => by simp only [hT, hk]; ring)
  have p3 := PolyLe.choose (-c) (-1 - e) i₁ (fun t => -1 - k t) (fun t => by simp only [hk]; ring)
  have p4 := PolyLe.choose (a + c) (b + 1 + e) i₂ (fun t => T t - (-1 - k t))
    (fun t => by simp only [hT, hk]; ring)
  refine ((p1.mul p2).sub (p3.mul p4)).congr fun t => ?_
  simp only [dY, cY, Int.cast_sub, Int.cast_mul]

/-- 交差の作用素の `t` 番目の項：`Y_I` の添字の和。 -/
def Tt (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) (t : ℕ) : ℤ :=
  (t : ℤ) - s - 1 - ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) + i₁ + i₂

/-- 交差の作用素の `t` 番目の項：`Y_J` の添字の和。 -/
def Tpt (j₁ j₂ : ℕ) (s : ℤ) (t : ℕ) : ℤ := s - t + j₁ + j₂

/-- `t` 番目の項と `φ_k` の二重の交換子の係数。 -/
def gT (i₁ i₂ j₁ j₂ : ℕ) (s k : ℤ) (t : ℕ) : ℤ :=
  dY j₁ j₂ (Tpt j₁ j₂ s t) k * dY i₁ i₂ (Tt i₁ i₂ j₁ j₂ s t) (Tpt j₁ j₂ s t + 1 + k) -
    dY i₁ i₂ (Tt i₁ i₂ j₁ j₂ s t) k * dY j₁ j₂ (Tpt j₁ j₂ s t) (Tt i₁ i₂ j₁ j₂ s t + 1 + k)

/-- `gT` は `t` の次数 `≤ i₁+i₂+j₁+j₂ < L` の多項式なので、`L` 階の交代和は 0。 -/
theorem gT_alt_sum (i₁ i₂ j₁ j₂ : ℕ) (s k : ℤ) :
    ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1), (-1 : ℤ) ^ t *
      ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) * gT i₁ i₂ j₁ j₂ s k t = 0 := by
  have q1 := polyLe_dY j₁ j₂ (Tpt j₁ j₂ s) (fun _ => k) (-1) (s + j₁ + j₂) 0 k
    (fun t => by unfold Tpt; ring) (fun t => by ring)
  have q2 := polyLe_dY i₁ i₂ (Tt i₁ i₂ j₁ j₂ s) (fun t => Tpt j₁ j₂ s t + 1 + k) 1
    (-s - 1 - ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) + i₁ + i₂) (-1) (s + j₁ + j₂ + 1 + k)
    (fun t => by unfold Tt; ring) (fun t => by unfold Tpt; ring)
  have q3 := polyLe_dY i₁ i₂ (Tt i₁ i₂ j₁ j₂ s) (fun _ => k) 1
    (-s - 1 - ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) + i₁ + i₂) 0 k
    (fun t => by unfold Tt; ring) (fun t => by ring)
  have q4 := polyLe_dY j₁ j₂ (Tpt j₁ j₂ s) (fun t => Tt i₁ i₂ j₁ j₂ s t + 1 + k) (-1) (s + j₁ + j₂) 1
    (-s - 1 - ((i₁ + i₂ + j₁ + j₂ + 1 : ℕ) : ℤ) + i₁ + i₂ + 1 + k)
    (fun t => by unfold Tpt; ring) (fun t => by unfold Tt; ring)
  have hP : PolyLe (i₁ + i₂ + j₁ + j₂) (fun t => ((gT i₁ i₂ j₁ j₂ s k t : ℤ) : ℚ)) := by
    refine (((q1.mul q2).mono (by omega)).sub ((q3.mul q4).mono (by omega))).congr fun t => ?_
    simp only [gT, Int.cast_sub, Int.cast_mul]
  have := hP.diff_zero (L := i₁ + i₂ + j₁ + j₂ + 1) (by omega)
  have h : ((∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1), (-1 : ℤ) ^ t *
      ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) * gT i₁ i₂ j₁ j₂ s k t : ℤ) : ℚ) = 0 := by
    push_cast; exact this
  exact_mod_cast h

/-- 低いモードの `φ_k`（`0 ≤ k`、`s + j₁ + j₂ + k + 1 < N`、`i₁ + i₂ + k < s + N`）は
`m = 2` の交差の作用素と可換。 -/
theorem crossTwo_comm (i₁ i₂ j₁ j₂ : ℕ) (s k : ℤ) (hk : 0 ≤ k) (h1 : s + j₁ + j₂ + k + 1 < N)
    (h2 : (i₁ : ℤ) + i₂ + k < s + N) :
    (crossTwo i₁ i₂ j₁ j₂ s * phi k - phi k * crossTwo i₁ i₂ j₁ j₂ s :
      Matrix (Finset (Fin N)) (Finset (Fin N)) R) = 0 := by
  unfold crossTwo
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (g := fun t => (((((-1 : ℤ) ^ t *
      ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ)) * gT i₁ i₂ j₁ j₂ s k t : ℤ) : R) •
        (phi k : Matrix (Finset (Fin N)) (Finset (Fin N)) R))) ?_]
  · rw [← Finset.sum_smul, ← Int.cast_sum, gT_alt_sum, Int.cast_zero, zero_smul]
  · intro t ht
    have ht' : t ≤ i₁ + i₂ + j₁ + j₂ + 1 := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub,
      show Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ)) =
        (Yt i₁ i₂ (Tt i₁ i₂ j₁ j₂ s t) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) from rfl,
      show Y2 j₁ j₂ (s - t) = (Yt j₁ j₂ (Tpt j₁ j₂ s t) : Matrix (Finset (Fin N)) (Finset (Fin N)) R)
        from rfl,
      Yt_Yt_comm i₁ i₂ j₁ j₂ _ _ k (by unfold Tt Tpt; push_cast; ring) (by omega) (by omega)
        (by unfold Tpt; omega) (by unfold Tpt; omega) (by unfold Tt; push_cast; omega)
        (by unfold Tt; push_cast; omega),
      smul_smul, ← Int.cast_mul]
    rfl

/-- 交差の恒等式（`m = |I| = |J| = 2`、有限 `N`）を、低いモードの入力の上で作用素として：
入力 `β` のモードがすべて `M` 未満で、`s + j₁ + j₂ + M < N`、`i₁ + i₂ + M ≤ s + N` なら、
`[z^{-s-1} w^s]` 係数の列 `β` は `C_{IJ} e_β`（出力 `α` には制限なし。X 30–38 行の `m = 2`）。
原典にない限定：モードの打ち切り `N` と入力のモードの上界 `M`（原典は無限モードで全成分）。
この範囲の外では、ずれる列が実際にある（`N = 5, 6`、`i, j ≤ 2` の数値で、範囲は多くの場合ちょうど）。 -/
theorem crossing_two_low (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) (M : ℕ)
    (h1 : s + j₁ + j₂ + M < N) (h2 : (i₁ : ℤ) + i₂ + M ≤ s + N)
    (α β : Finset (Fin N)) (hβ : ∀ b ∈ β, (b : ℕ) < M) :
    (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      if α = β then ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) else 0 := by
  induction β using Finset.induction_on generalizing α with
  | empty => exact crossTwo_col_vac i₁ i₂ j₁ j₂ s (by omega) (by omega) α
  | insert b β hb ih =>
    have hb' : (b : ℕ) < M := hβ b (mem_insert_self b β)
    have ih' : ∀ γ, (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) γ β =
        if γ = β then ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) else 0 :=
      fun γ => ih γ (fun x hx => hβ x (mem_insert_of_mem hx))
    have hc := crossTwo_comm (R := R) (N := N) i₁ i₂ j₁ j₂ s ((b : ℕ) : ℤ) (by omega) (by omega)
      (by omega)
    have hphi : (phi ((b : ℕ) : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Lm b := by
      unfold phi
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 1
    rw [hphi] at hc
    have hc' := congrFun (congrFun (sub_eq_zero.1 hc) α) β
    rw [mul_Lm, if_pos hb, Matrix.mul_apply] at hc'
    simp only [ih', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hc'
    calc (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α (insert b β)
        = (crossTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α (insert b β) *
            sgn b β * sgn b β := by rw [mul_assoc, sgn_mul_self, mul_one]
      _ = Lm b α β * ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : R) * sgn b β := by rw [hc']
      _ = _ := by
        unfold Lm
        by_cases hα : α = insert b β
        · rw [if_pos ⟨hb, hα⟩, if_pos hα, mul_comm (sgn b β), mul_assoc, sgn_mul_self, mul_one]
        · rw [if_neg (fun h => hα h.2), if_neg hα, zero_mul, zero_mul]

/-! ## `m = 2`：分解 `C_{IJ} · Id = T_+ + T_-`、階数の上界、状態数の不等式（X 97–126 行） -/

/-- `T_+`（`m = 2`）：`Y_I Y_J` の部分（`β` にまず `[w^{s-t}] Y_J` が作用）。 -/
def TplusTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1),
    ((((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) : ℤ) : R) •
      Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ))) * Y2 j₁ j₂ (s - t)

/-- `T_-`（`m = 2`）：逆順の積 `Y_J Y_I` の部分（`-(-1)^{m²} = -1` の符号つき。
`β` にまず `[z^{t-s-1-L}] Y_I` が作用）。 -/
def TminusTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (i₁ + i₂ + j₁ + j₂ + 1 + 1),
    (-((((-1 : ℤ) ^ t * ((i₁ + i₂ + j₁ + j₂ + 1).choose t : ℤ) : ℤ) : R)) •
      Y2 j₁ j₂ (s - t)) * Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ))

/-- `T_+ + T_- = X`（`X` は `m = 2` の交差の作用素。仮定なし）。 -/
theorem TplusTwo_add_TminusTwo (i₁ i₂ j₁ j₂ : ℕ) (s : ℤ) :
    (TplusTwo i₁ i₂ j₁ j₂ s + TminusTwo i₁ i₂ j₁ j₂ s : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      crossTwo i₁ i₂ j₁ j₂ s := by
  rw [TplusTwo, TminusTwo, crossTwo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mul_assoc, neg_smul, neg_mul, smul_mul_assoc, smul_sub, ← sub_eq_add_neg]

/-- 一般の分解：各 `B t` がエネルギー `≤ E` の入力を `e2 ≤ D` の状態へ送るなら、入力を
`e2 ≤ E` に制限した `Σ_{t<n} A_t B_t` の階数は `n · #{γ : e2 γ ≤ D}` 以下。 -/
theorem rank_sum_mul_le {K : Type*} [Field K] (n : ℕ)
    (A B : ℕ → Matrix (Finset (Fin N)) (Finset (Fin N)) K) (E D : ℤ)
    (hB : ∀ t < n, ∀ γ β : Finset (Fin N), e2 β ≤ E → B t γ β ≠ 0 → e2 γ ≤ D) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ E}) =>
      (∑ t ∈ range n, A t * B t) α β.1).rank ≤ n * stateCount (N := N) D := by
  let G := {γ : Finset (Fin N) // e2 γ ≤ D}
  let A' : Matrix (Finset (Fin N)) (Fin n × G) K := fun α ag => A ag.1 α ag.2.1
  let B' : Matrix (Fin n × G) {β : Finset (Fin N) // e2 β ≤ E} K := fun ag β => B ag.1 ag.2.1 β.1
  have hAB : (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ E}) =>
      (∑ t ∈ range n, A t * B t) α β.1) = A' * B' := by
    ext α β
    rw [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun t => (A t * B t) α β.1)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne (p := fun γ => e2 γ ≤ D)]
    · rw [Finset.sum_subtype (p := fun γ : Finset (Fin N) => e2 γ ≤ D)
        (univ.filter fun γ : Finset (Fin N) => e2 γ ≤ D) (by simp)]
    · intro γ _ hne
      exact hB t t.2 γ β.1 β.2 (right_ne_zero_of_mul hne)
  rw [hAB]
  refine (Matrix.rank_mul_le_left A' B').trans ((Matrix.rank_le_card_width A').trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, stateCount]

/-- 入力を `e2 ≤ 2E` に制限した `T_+`（`m = 2`）の階数は `(L+1) · D(E+H+s)` 以下
（`h(J) = j₁ + j₂ + 1 ≤ H`。X 103–105, 110–112 行）。 -/
theorem TplusTwo_rank_le {K : Type*} [Field K] (i₁ i₂ j₁ j₂ : ℕ) (s E H : ℤ)
    (hJ : (j₁ : ℤ) + j₂ + 1 ≤ H) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (TplusTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1).rank ≤
      (i₁ + i₂ + j₁ + j₂ + 1 + 1) * stateCount (N := N) (2 * (E + H + s)) := by
  refine rank_sum_mul_le _ _ (fun t => Y2 j₁ j₂ (s - t)) _ _ fun t _ γ β hβ hne => ?_
  have := Shifts_Yt (R := K) j₁ j₂ (s - t + j₁ + j₂) γ β hne
  have ht : (0 : ℤ) ≤ t := by positivity
  omega

/-- 入力を `e2 ≤ 2E` に制限した `T_-`（`m = 2`）の階数は `(L+1) · D(E+H-s)` 以下
（`h(I) = i₁ + i₂ + 1 ≤ H`。X 105–107, 112–113 行）。 -/
theorem TminusTwo_rank_le {K : Type*} [Field K] (i₁ i₂ j₁ j₂ : ℕ) (s E H : ℤ)
    (hI : (i₁ : ℤ) + i₂ + 1 ≤ H) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (TminusTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1).rank ≤
      (i₁ + i₂ + j₁ + j₂ + 1 + 1) * stateCount (N := N) (2 * (E + H - s)) := by
  refine rank_sum_mul_le _ _
    (fun t => Y2 i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ))) _ _
    fun t ht γ β hβ hne => ?_
  have := Shifts_Yt (R := K) i₁ i₂ ((t : ℤ) - s - 1 - (i₁ + i₂ + j₁ + j₂ + 1 : ℕ) + i₁ + i₂)
    γ β hne
  push_cast at this
  omega

/-- 行列の階数の劣加法性。 -/
theorem rank_add_le' {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- `e2 β ≤ 2E` の状態のモードは `E` 未満。 -/
theorem mode_lt_of_e2 {β : Finset (Fin N)} {E : ℕ} (hβ : e2 β ≤ 2 * (E : ℤ)) :
    ∀ b ∈ β, (b : ℕ) < E := by
  intro b hb
  have : 2 * ((b : ℕ) : ℤ) + 1 ≤ e2 β :=
    Finset.single_le_sum (f := fun i : Fin N => 2 * (i : ℤ) + 1) (fun i _ => by positivity) hb
  omega

/-- 状態数の不等式（`m = 2`、X 110–126 行の 1 つの塊 `(I, J)` の版）：体 `K` で `C_{IJ} ≠ 0`、
`h(I), h(J) ≤ H`、`s + j₁ + j₂ + E < N`、`i₁ + i₂ + E ≤ s + N` なら
`D(E) ≤ (L+1) (D(E+H+s) + D(E+H-s))`（`D(x) = stateCount (2x)`、`L + 1 = i₁+i₂+j₁+j₂+2`）。
原典にない限定：有限 `N`、塊は 1 つ（原典は `|I|,|J| ≤ 2` の全塊の和を `C ⊗ Id` として使う）。 -/
theorem crossing_two_count {K : Type*} [Field K] (i₁ i₂ j₁ j₂ : ℕ) (s H : ℤ) (E : ℕ)
    (hC : ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : K) ≠ 0) (hI : (i₁ : ℤ) + i₂ + 1 ≤ H)
    (hJ : (j₁ : ℤ) + j₂ + 1 ≤ H) (h1 : s + j₁ + j₂ + E < N) (h2 : (i₁ : ℤ) + i₂ + E ≤ s + N) :
    stateCount (N := N) (2 * E) ≤ (i₁ + i₂ + j₁ + j₂ + 1 + 1) *
      (stateCount (N := N) (2 * (E + H + s)) + stateCount (N := N) (2 * (E + H - s))) := by
  set c : K := ((CIJ2 i₁ i₂ j₁ j₂ : ℤ) : K)
  let X : Matrix (Finset (Fin N)) {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)} K :=
    Matrix.of fun α β => (crossTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1
  have hX : ∀ α β, X α β = if α = β.1 then c else 0 := fun α β =>
    crossing_two_low i₁ i₂ j₁ j₂ s E h1 h2 α β.1 (mode_lt_of_e2 β.2)
  let Q : Matrix {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)} (Finset (Fin N)) K :=
    fun β α => if β.1 = α then c⁻¹ else 0
  have hQX : Q * X = 1 := by
    ext β β'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Q, hX, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : β = β'
    · subst h; rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ hC]
    · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h, mul_zero]
  have hcard : stateCount (N := N) (2 * E) ≤ X.rank := by
    have := Matrix.rank_mul_le_right Q X
    rw [hQX, Matrix.rank_one, Fintype.card_subtype] at this
    exact this
  have hsum : X = (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)}) =>
      (TplusTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1) +
      (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)}) =>
      (TminusTwo i₁ i₂ j₁ j₂ s : Matrix _ _ K) α β.1) := by
    ext α β
    simp only [X, Matrix.of_apply, Matrix.add_apply, ← TplusTwo_add_TminusTwo (R := K)]
  have hp := TplusTwo_rank_le (K := K) (N := N) i₁ i₂ j₁ j₂ s E H hJ
  have hm := TminusTwo_rank_le (K := K) (N := N) i₁ i₂ j₁ j₂ s E H hI
  rw [Nat.mul_add]
  exact hcard.trans ((hsum ▸ rank_add_le' _ _).trans (Nat.add_le_add hp hm))


/-! ## Cauchy–Binet と複合行列（X 131–141 行の一般の `m` の段）

Mathlib には `Matrix.det_mul`（正方行列どうし）はあるが、長方行列の Cauchy–Binet と
複合行列（小行列式の行列）の乗法性は無いので、ここで証明する。 -/

/-- `det (A B)` を `B` の列の選び方 `p` で展開した形。 -/
theorem det_mul_expand {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ p : m → n, (∏ i, B (p i) i) * (A.submatrix id p).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ, Matrix.submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- Cauchy–Binet：`A : m × n`、`B : n × m` で、`det (A B) = Σ_{|K| = m} det A_{·,K} det B_{K,·}`
（`K` は増加順に並べる）。 -/
theorem cauchy_binet {m : ℕ} {n : Type*} [Fintype n] [LinearOrder n]
    (A : Matrix (Fin m) n R) (B : Matrix n (Fin m) R) :
    (A * B).det = ∑ K : {K : Finset n // K.card = m},
      (A.submatrix id (K.1.orderEmbOfFin K.2)).det * (B.submatrix (K.1.orderEmbOfFin K.2) id).det := by
  classical
  rw [det_mul_expand]
  set G : (Fin m → n) → R := fun p => (∏ i, B (p i) i) * (A.submatrix id p).det with hG
  have h0 : ∀ p : Fin m → n, ¬ Function.Injective p → G p = 0 := by
    intro p hp
    simp only [Function.Injective, not_forall] at hp
    obtain ⟨i, j, hij, hne⟩ := hp
    simp only [hG]
    rw [Matrix.det_zero_of_column_eq hne (fun k => by simp [hij]), mul_zero]
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun p _ hp => by
    by_contra h; exact hp (h0 p h))]
  have hK : ∀ K : {K : Finset n // K.card = m},
      (A.submatrix id (K.1.orderEmbOfFin K.2)).det * (B.submatrix (K.1.orderEmbOfFin K.2) id).det =
        ∑ τ : Equiv.Perm (Fin m), G ((K.1.orderEmbOfFin K.2) ∘ τ) := by
    intro K
    rw [Matrix.det_apply' (B.submatrix _ id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hG]
    have : A.submatrix id ((K.1.orderEmbOfFin K.2) ∘ τ) =
        (A.submatrix id (K.1.orderEmbOfFin K.2)).submatrix id τ := by
      ext a b; simp
    rw [this, Matrix.det_permute']
    simp only [Matrix.submatrix_apply, id, Function.comp_apply]
    ring
  rw [Finset.sum_congr rfl fun K _ => hK K, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => (x.1.1.orderEmbOfFin x.1.2) ∘ x.2) ?_ ?_ ?_ ?_
  · intro x _
    simp only [mem_filter, mem_univ, true_and]
    exact (x.1.1.orderEmbOfFin x.1.2).injective.comp x.2.injective
  · rintro ⟨K, τ⟩ _ ⟨K', τ'⟩ _ h
    simp only at h
    have hr : (K.1 : Set n) = K'.1 := by
      rw [← Finset.range_orderEmbOfFin K.1 K.2, ← Finset.range_orderEmbOfFin K'.1 K'.2,
        ← τ.surjective.range_comp, h, τ'.surjective.range_comp]
    have hKK : K = K' := Subtype.ext (Finset.coe_inj.1 hr)
    subst hKK
    have : τ = τ' := by
      ext a
      have := congrFun h a
      simp only [Function.comp_apply] at this
      rw [(K.1.orderEmbOfFin K.2).injective this]
    rw [this]
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    let K : {K : Finset n // K.card = m} :=
      ⟨univ.image p, by rw [Finset.card_image_of_injective _ hp, card_univ, Fintype.card_fin]⟩
    have hmem : ∀ i, p i ∈ Set.range (K.1.orderEmbOfFin K.2) := by
      intro i; rw [Finset.range_orderEmbOfFin]; simp [K]
    let τ0 : Fin m → Fin m := fun i => (hmem i).choose
    have hτ0 : ∀ i, K.1.orderEmbOfFin K.2 (τ0 i) = p i := fun i => (hmem i).choose_spec
    have hinj : Function.Injective τ0 := by
      intro a b hab
      apply hp
      rw [← hτ0 a, ← hτ0 b, hab]
    refine ⟨(K, Equiv.ofBijective τ0 (Finite.injective_iff_bijective.mp hinj)), mem_univ _, ?_⟩
    funext i
    simp [hτ0]
  · intro x _; rfl

/-- `m` 次の複合行列：`(I, J)` 成分は小行列式 `det A_{I,J}`（`I, J` は `m` 元部分集合、増加順）。 -/
def cmpd (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] (A : Matrix n n R) :
    Matrix {K : Finset n // K.card = m} {K : Finset n // K.card = m} R :=
  fun I J => (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

/-- 複合行列の乗法性（Cauchy–Binet）。 -/
theorem cmpd_mul (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] (A B : Matrix n n R) :
    cmpd m (A * B) = cmpd m A * cmpd m B := by
  ext I J
  rw [Matrix.mul_apply]
  have : (A * B).submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) =
      A.submatrix (I.1.orderEmbOfFin I.2) id * B.submatrix id (J.1.orderEmbOfFin J.2) := by
    ext a b; simp [Matrix.mul_apply]
  unfold cmpd
  rw [this, cauchy_binet]
  rfl

theorem cmpd_one (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] :
    cmpd m (1 : Matrix n n R) = 1 := by
  ext I J
  unfold cmpd
  by_cases h : I = J
  · subst h
    rw [Matrix.one_apply_eq]
    rw [show (1 : Matrix n n R).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 from by
      ext a b; simp [Matrix.one_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff], Matrix.det_one]
  · obtain ⟨x, hxI, hxJ⟩ : ∃ x ∈ I.1, x ∉ J.1 := by
      by_contra hc
      push Not at hc
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [I.2, J.2])))
    obtain ⟨k, hk⟩ : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxI
    rw [Matrix.one_apply_ne h]
    apply Matrix.det_eq_zero_of_row_eq_zero k
    intro l
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rw [if_neg]
    intro he
    apply hxJ
    rw [← hk, he]
    exact Finset.orderEmbOfFin_mem J.1 J.2 l

theorem cmpd_transpose (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] (A : Matrix n n R) :
    cmpd m A.transpose = (cmpd m A).transpose := by
  ext I J
  unfold cmpd
  rw [Matrix.transpose_apply, ← Matrix.det_transpose, Matrix.transpose_submatrix,
    Matrix.transpose_transpose]

theorem cmpd_mul_inv (m : ℕ) {n : Type*} [Fintype n] [LinearOrder n] (A : Matrix n n R)
    (hA : IsUnit A.det) : cmpd m A * cmpd m A⁻¹ = 1 := by
  rw [← cmpd_mul, Matrix.mul_nonsing_inv A hA, cmpd_one]

/-- 制限と積の交換：`Q I K ≠ 0` が `D I → D K` を保つなら、`D` への制限は積と交換する。 -/
theorem restrict_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (Q Q' : Matrix ι ι R)
    (D : ι → Prop) [DecidablePred D] (hD : ∀ I K, D I → Q I K ≠ 0 → D K) :
    (Q * Q').submatrix (Subtype.val : {I // D I} → ι) (Subtype.val : {I // D I} → ι) =
      Q.submatrix (Subtype.val : {I // D I} → ι) (Subtype.val : {I // D I} → ι) *
        Q'.submatrix (Subtype.val : {I // D I} → ι) (Subtype.val : {I // D I} → ι) := by
  ext I J
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply]
  rw [← Finset.sum_subtype (univ.filter D) (by simp) (fun K => Q I.1 K * Q' K J.1),
    Finset.sum_filter_of_ne (fun K _ hne => hD I.1 K I.2 (left_ne_zero_of_mul hne))]

/-! ## 一般の `m` の定数の行列 `C = (C_{IJ})` の可逆性（X 36–37, 127–141 行） -/

/-- 一般の `m` の定数 `C_{IJ} = (-1)^{C(m,2) + Σ_{i∈I} i} det [C(i+j, i)]_{i∈I, j∈J}`（X 36–37 行）。
`I, J` はモード `< M` の `m` 元部分集合、行列式は `I, J` を増加順に並べた `m × m` 行列。
`m = 2` では `CIJ2` と同じ約束（`C(2,2) = 1`）。`m = 1` では `(-1)^i C(i+j, i)`（`crossC_one_isUnit`）。 -/
def crossC (m M : ℕ) :
    Matrix {K : Finset (Fin M) // K.card = m} {K : Finset (Fin M) // K.card = m} ℤ :=
  fun I J => (-1) ^ (m.choose 2 + ∑ i ∈ I.1, (i : ℕ)) *
    (Matrix.of fun a b : Fin m => (((I.1.orderEmbOfFin I.2 a : ℕ) +
      (J.1.orderEmbOfFin J.2 b : ℕ)).choose (I.1.orderEmbOfFin I.2 a : ℕ) : ℤ)).det

/-- `C = (行の符号の対角) · P^{[m]} (P^{[m]})ᵀ`（X 131–137 行、`P^{[m]}` は `P = [C(i,ℓ)]` の
`m` 次の複合行列。Cauchy–Binet による）。 -/
theorem crossC_eq (m M : ℕ) : crossC m M =
    Matrix.diagonal (fun I : {K : Finset (Fin M) // K.card = m} =>
      (-1 : ℤ) ^ (m.choose 2 + ∑ i ∈ I.1, (i : ℕ))) *
      (cmpd m (binP M) * (cmpd m (binP M)).transpose) := by
  rw [← cmpd_transpose, ← cmpd_mul, binP_mul_transpose]
  ext I J
  rw [Matrix.diagonal_mul]
  rfl

theorem isUnit_det_cmpd_binP (m M : ℕ) : IsUnit (cmpd m (binP M)).det := by
  have hP : IsUnit (binP M).det := by rw [det_binP]; exact isUnit_one
  have h := congrArg Matrix.det (cmpd_mul_inv m (binP M) hP)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- 一般の `m` の `C`（モード `< M` の `m` 元部分集合すべてを添字とする）は `ℤ` 上で可逆。 -/
theorem crossC_isUnit (m M : ℕ) : IsUnit (crossC m M) := by
  rw [crossC_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  exact (IsUnit.prod_univ_iff.2 fun I => (isUnit_neg_one (α := ℤ)).pow _).mul
    ((isUnit_det_cmpd_binP m M).mul (isUnit_det_cmpd_binP m M))

theorem sum_orderEmb {M m : ℕ} (K : Finset (Fin M)) (h : K.card = m) (f : Fin M → ℤ) :
    ∑ x ∈ K, f x = ∑ i, f (K.orderEmbOfFin h i) := by
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ K h]
  rw [Finset.sum_image (fun a _ b _ hab => (K.orderEmbOfFin h).injective hab)]

/-- `P` は下三角なので、`P^{[m]}` の `(I, K)` 成分が 0 でなければ `K` のエネルギーは `I` 以下
（X 133–136 行の「列のリストは行のリストで成分ごとに抑えられる」の、エネルギーの和の形）。 -/
theorem e2_le_of_cmpd_binP_ne {m M : ℕ} (I K : {K : Finset (Fin M) // K.card = m})
    (h : cmpd m (binP M) I K ≠ 0) : e2 K.1 ≤ e2 I.1 := by
  unfold cmpd at h
  rw [Matrix.det_apply] at h
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hprod : ∏ a, (binP M).submatrix (I.1.orderEmbOfFin I.2) (K.1.orderEmbOfFin K.2) (σ a) a ≠ 0 := by
    intro h0; apply hσ; rw [h0, smul_zero]
  have hle : ∀ a, (K.1.orderEmbOfFin K.2 a : ℕ) ≤ (I.1.orderEmbOfFin I.2 (σ a) : ℕ) := by
    intro a
    have := (Finset.prod_ne_zero_iff.1 hprod) a (mem_univ a)
    simp only [Matrix.submatrix_apply, binP] at this
    by_contra hlt
    exact this (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
  unfold e2
  rw [sum_orderEmb K.1 K.2, sum_orderEmb I.1 I.2,
    ← Equiv.sum_comp σ (fun i => 2 * ((I.1.orderEmbOfFin I.2 i : ℕ) : ℤ) + 1)]
  exact Finset.sum_le_sum fun a _ => by have := hle a; omega

/-- エネルギーで切った塊（X 132–141 行：`2h(I) ≤ E` の `m` 元部分集合だけを添字にする）でも
`C` は `ℤ` 上で可逆。下三角性のため Cauchy–Binet の項は切った範囲の外へ出ない。 -/
theorem crossC_restrict_isUnit (m M : ℕ) (E : ℤ) :
    IsUnit ((crossC m M).submatrix
      (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E} → _)
      (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E} → _)) := by
  classical
  have hD : ∀ I K : {K : Finset (Fin M) // K.card = m}, e2 I.1 ≤ E → cmpd m (binP M) I K ≠ 0 →
      e2 K.1 ≤ E := fun I K hI hne => (e2_le_of_cmpd_binP_ne I K hne).trans hI
  have hP : IsUnit (binP M).det := by rw [det_binP]; exact isUnit_one
  have hQr := restrict_mul (cmpd m (binP M)) (cmpd m (binP M)⁻¹) (fun I => e2 I.1 ≤ E) hD
  rw [cmpd_mul_inv m _ hP, Matrix.submatrix_one _ Subtype.val_injective] at hQr
  have hu : IsUnit ((cmpd m (binP M)).submatrix
      (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E} → _)
      (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E} → _)).det := by
    have h := congrArg Matrix.det hQr
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact IsUnit.of_mul_eq_one _ h.symm
  have hS : ∀ I K : {K : Finset (Fin M) // K.card = m}, e2 I.1 ≤ E →
      (Matrix.diagonal (fun I : {K : Finset (Fin M) // K.card = m} =>
        (-1 : ℤ) ^ (m.choose 2 + ∑ i ∈ I.1, (i : ℕ)))) I K ≠ 0 → e2 K.1 ≤ E := by
    intro I K hI hne
    by_cases h : I = K
    · rw [← h]; exact hI
    · exact absurd (Matrix.diagonal_apply_ne _ h) hne
  have e1 := restrict_mul (Matrix.diagonal (fun I : {K : Finset (Fin M) // K.card = m} =>
      (-1 : ℤ) ^ (m.choose 2 + ∑ i ∈ I.1, (i : ℕ))))
    (cmpd m (binP M) * (cmpd m (binP M)).transpose) (fun I => e2 I.1 ≤ E) hS
  have e3 := restrict_mul (cmpd m (binP M)) (cmpd m (binP M)).transpose (fun I => e2 I.1 ≤ E) hD
  rw [crossC_eq, e1, e3, ← Matrix.transpose_submatrix,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
  exact (IsUnit.prod_univ_iff.2 fun I => (isUnit_neg_one (α := ℤ)).pow _).mul (hu.mul hu)

/-- 平坦化の目標 `C ⊗ Id`（X 120–121 行。`m` を固定し `2h(I) ≤ E'` で切った塊、状態の添字 `β`）は
任意の体で満階数：階数 ＝ 塊の添字の個数 × 状態の個数。原典は `m` も動かして束ねる
（`|I| ≠ |J|` は `C_{IJ} = 0` なので `m` ごとの塊の直和で、各塊がこの形）。 -/
theorem rank_crossC_kron {K : Type*} [Field K] (m M : ℕ) (E' : ℤ) (β : Type*) [Fintype β]
    [DecidableEq β] :
    (Matrix.kronecker (((crossC m M).submatrix
        (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E'} → _)
        (Subtype.val : {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E'} → _)).map
          (Int.cast : ℤ → K)) (1 : Matrix β β K)).rank =
      Fintype.card {I : {K : Finset (Fin M) // K.card = m} // e2 I.1 ≤ E'} * Fintype.card β := by
  have h := (crossC_restrict_isUnit m M E').map (Int.castRingHom K).mapMatrix
  rw [Matrix.isUnit_iff_isUnit_det] at h
  rw [Matrix.rank_of_isUnit, Fintype.card_prod]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.kronecker, Matrix.det_kronecker, Matrix.det_one, one_pow,
    mul_one]
  exact h.pow _

/-! ## 状態数の下界（X 143–169 行の下からの評価の初等版） -/

theorem sum_range_odd (n : ℕ) : ∑ x ∈ range n, (2 * (x : ℤ) + 1) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- モードがすべて `n` 未満の状態は `e2 ≤ n²`。 -/
theorem e2_le_sq (n : ℕ) (S : Finset (Fin N)) (hS : ∀ i ∈ S, (i : ℕ) < n) : e2 S ≤ (n : ℤ) ^ 2 := by
  have h1 : e2 S = ∑ x ∈ S.map Fin.valEmbedding, (2 * (x : ℤ) + 1) := by
    rw [e2, Finset.sum_map]; rfl
  have h2 : S.map Fin.valEmbedding ⊆ range n := by
    intro x hx
    simp only [Finset.mem_map, Fin.valEmbedding_apply] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact mem_range.2 (hS i hi)
  rw [h1, ← sum_range_odd n]
  exact Finset.sum_le_sum_of_subset_of_nonneg h2 (fun x _ _ => by positivity)

theorem stateCount_mono {K K' : ℤ} (h : K ≤ K') :
    stateCount (N := N) K ≤ stateCount (N := N) K' := by
  unfold stateCount
  exact Finset.card_le_card fun S hS => by
    rw [mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.trans h⟩

/-- `n ≤ N` なら `D ≥ 2^n`（`e2 ≤ n²`）：モード `< n` の部分集合はすべて `e2 ≤ n²`。 -/
theorem stateCount_ge_pow (n : ℕ) (hn : n ≤ N) : 2 ^ n ≤ stateCount (N := N) ((n : ℤ) ^ 2) := by
  set A : Finset (Fin N) := (univ : Finset (Fin N)).filter (fun i : Fin N => (i : ℕ) < n) with hAdef
  have hA : A.card = n := by
    have : A = (univ : Finset (Fin n)).map (Fin.castLEEmb hn) := by
      ext i
      simp only [hAdef, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      constructor
      · intro h; exact ⟨⟨i, h⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; simp
    rw [this, card_map, card_univ, Fintype.card_fin]
  have hle : A.powerset.card ≤ stateCount (N := N) ((n : ℤ) ^ 2) := by
    unfold stateCount
    apply Finset.card_le_card
    intro S hS
    rw [mem_powerset] at hS
    rw [mem_filter]
    refine ⟨mem_univ _, e2_le_sq n S fun i hi => ?_⟩
    have := hS hi
    simp only [hAdef, mem_filter, mem_univ, true_and] at this
    exact this
  rwa [Finset.card_powerset, hA] at hle

/-- `D(K) ≥ 2^{⌊√K⌋}`（`⌊√K⌋ ≤ N`）。 -/
theorem stateCount_ge_two_pow_sqrt (K : ℕ) (hK : Nat.sqrt K ≤ N) :
    2 ^ Nat.sqrt K ≤ stateCount (N := N) K :=
  (stateCount_ge_pow _ hK).trans (stateCount_mono (by exact_mod_cast Nat.sqrt_le' K))

/-- 状態数の両側の評価：`2^{√K - 1} ≤ D ≤ e^{2√K}`（`K ≥ 1`、`⌊√K⌋ ≤ N`）。原典の
`log₂ D(H) ∼ c√H`（X 168 行、`c = 2√A / ln 2`、`A = π²/12`）の両側を、定数を粗くして
（下側 `√2`、上側 `2√2 / ln 2`。`D(H) = stateCount (2H)`）有限 `N` で示したもの。
原典の漸近（定数 `c` そのもの）は出していない。 -/
theorem stateCount_sqrt_bounds (K : ℕ) (hK1 : 1 ≤ K) (hK : Nat.sqrt K ≤ N) :
    (2 : ℝ) ^ (Real.sqrt K - 1) ≤ stateCount (N := N) K ∧
      (stateCount (N := N) K : ℝ) ≤ Real.exp (2 * Real.sqrt K) := by
  refine ⟨?_, stateCount_le_exp_sqrt K hK1⟩
  have h := stateCount_ge_two_pow_sqrt (N := N) K hK
  have hs : Real.sqrt K - 1 ≤ ((Nat.sqrt K : ℕ) : ℝ) := by
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := K); linarith
  calc (2 : ℝ) ^ (Real.sqrt K - 1) ≤ (2 : ℝ) ^ (((Nat.sqrt K : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
    _ = (2 : ℝ) ^ (Nat.sqrt K) := Real.rpow_natCast _ _
    _ ≤ stateCount (N := N) K := by exact_mod_cast h

/-! ## 一般の `m` の交差の恒等式について（未形式化）

* 符号の約束は `crossC`（X 36 行の `(-1)^{C(m,2) + Σ_{i∈I} i}`、`det` は `I, J` を増加順）。
  `m = 3` で数値確認した（`N = 7`、`I, J ⊆ {0,1,2,3}` の 16 組、`s = 0, 1`）：正規積
  `Y_I = Σ Π_a C(k_a, i_a) :φ_{k_1} ⋯ φ_{k_m}:`（`:` は生成を左へ移す置換の符号だけを付ける）、
  `L = Σ i + Σ j + m - 1`、反交換子（`(-1)^{m²} = -1`）で、真空の列はちょうど `C_{IJ} e_∅`。
* 作用素としての一般の `m` の等式はこのファイルに無い。`m ≥ 3` では `[Y_I, φ_k]` が `φ` 1 個ではなく
  `m - 1` 個の場の正規積になるので、`m = 2` の `crossTwo_comm` の型の議論は、大きさの違う
  `(I, J)` の局所性（`|I| ≠ |J|` で `(z-w)^L` を掛けると 0）と合わせた帰納法が要る。 -/

/-! ## 一般の `m`：場 `Y_i[T]` と誤差なしの超交換子（計画 `PLAN_CROSSING.md` §2.2、段 A1–A3）

計画の (Yc)・(Xc) を有限 `N` で、誤差なしで示す。場は自然数の**任意の列** `i`（並べ替え・相異を
仮定しない）について再帰で定義する（原典 X 17 行の `Y_I` は増加列 `I` の場合）。原典にない言い換え：
原典は Wick 展開（X 39–74 行）で示すが、ここでは超交換子の帰納法（計画 §2.1 の「真空で決まる」型）。 -/

/-- 超交換子 `[A, B}_m := A B - (-1)^m B A`（`m` は `A` の大きさ）。 -/
def scomm (m : ℕ) (A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) R := A * B - ((-1 : R) ^ m) • (B * A)

/-- 一般の大きさの場の係数 `Y_i[T]`（`i` は自然数の列、`T` は `φ` の添字の和）。
`Y_{()}[T] = [T = 0]`、`Y_{i₀ :: r}[T] = Σ_{κ ∈ [-N, N)} C(κ, i₀) · N_κ`、
`N_κ = φ_κ Y_r[T-κ]`（`κ ≥ 0`、生成は左）、`N_κ = (-1)^{|r|} Y_r[T-κ] φ_κ`（`κ < 0`、消滅は右）。
原典 X 17–23 行の正規積 `Y_I = :Π ψ_i:` の `[z^b]` 係数は `T = b + Σ_{i∈I} i`（`Yg_one_eq_psiC`・`Yg_two_eq_Y2`）。 -/
noncomputable def Yg : List ℕ → ℤ → Matrix (Finset (Fin N)) (Finset (Fin N)) R
  | [], T => if T = 0 then 1 else 0
  | i₀ :: r, T => ∑ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i₀ : ℤ) : R) •
      (if 0 ≤ κ then phi κ * Yg r (T - κ) else ((-1 : R) ^ r.length) • (Yg r (T - κ) * phi κ))

theorem Yg_cons (i₀ : ℕ) (r : List ℕ) (T : ℤ) :
    (Yg (i₀ :: r) T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) =
      ∑ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i₀ : ℤ) : R) •
        (if 0 ≤ κ then phi κ * Yg (R := R) (N := N) r (T - κ) else ((-1 : R) ^ r.length) • (Yg r (T - κ) * phi κ)) := by
  rw [Yg]

/-- (Yc) の右辺：`Σ_{a < |i|} (-1)^{|i|-1-a} C(-1-k, i_a) Y_{i∖a}[T+1+k]`。 -/
noncomputable def dYg (i : List ℕ) (T k : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range i.length, ((-1 : R) ^ (i.length - 1 - a) * ((Ring.choose (-1 - k) (i.getD a 0) : ℤ) : R)) •
    Yg (i.eraseIdx a) (T + 1 + k)

theorem scomm_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → Matrix (Finset (Fin N)) (Finset (Fin N)) R) (c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) :
    scomm m (∑ x ∈ s, f x) c = ∑ x ∈ s, scomm m (f x) c := by
  unfold scomm; rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]

theorem scomm_smul (m : ℕ) (a : R) (A c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) :
    scomm m (a • A) c = a • scomm m A c := by
  unfold scomm; rw [smul_mul_assoc, mul_smul_comm, smul_comm, ← smul_sub]

theorem scomm_cre (m : ℕ) (x Y c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (e : R)
    (h : x * c + c * x = e • 1) :
    scomm (m + 1) (x * Y) c = x * scomm m Y c + ((-1 : R) ^ m * e) • Y := by
  have hx : x * c = e • 1 - c * x := eq_sub_of_add_eq h
  unfold scomm
  rw [show (-1 : R) ^ (m + 1) = -(-1) ^ m by ring, neg_smul, sub_neg_eq_add, mul_sub, mul_smul_comm,
    ← mul_assoc x c Y, hx]
  simp only [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul, mul_assoc]
  abel

theorem scomm_ann (m : ℕ) (x Y c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (e : R)
    (h : x * c + c * x = e • 1) :
    scomm (m + 1) (((-1 : R) ^ m) • (Y * x)) c =
      ((-1 : R) ^ m * e) • Y - ((-1 : R) ^ m) • (scomm m Y c * x) := by
  have hx : x * c = e • 1 - c * x := eq_sub_of_add_eq h
  unfold scomm
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, hx, mul_one]
  module

/-- **(Yc) 誤差なしの超交換子**（計画 §2.2）：`-N ≤ k < N` なら、有限 `N` で誤差なく
`[Y_i[T], φ_k}_{|i|} = Σ_{a < |i|} (-1)^{|i|-1-a} C(-1-k, i_a) Y_{i∖a}[T+1+k]`。
`m = 2` は既存の `Yt_comm`。原典にない限定：モードの打ち切り `N`（`k` の範囲だけを仮定）。 -/
theorem Yg_scomm (i : List ℕ) (T k : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    scomm i.length (Yg i T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (phi k) = dYg i T k := by
  induction i generalizing T with
  | nil =>
    simp only [Yg, dYg, List.length_nil, range_zero, sum_empty, scomm, pow_zero, one_smul]
    split_ifs <;> simp
  | cons i₀ r ih =>
    have hterm : ∀ κ ∈ Ico (-(N : ℤ)) N,
        scomm (r.length + 1) ((((Ring.choose κ i₀ : ℤ) : R)) •
          (if 0 ≤ κ then phi κ * Yg (R := R) (N := N) r (T - κ) else ((-1 : R) ^ r.length) • (Yg r (T - κ) * phi κ)))
          (phi k) =
        (((Ring.choose κ i₀ : ℤ) : R)) • ((if 0 ≤ κ then phi κ * dYg (R := R) (N := N) r (T - κ) k
            else -(((-1 : R) ^ r.length) • (dYg (R := R) (N := N) r (T - κ) k * phi κ))) +
          ((-1 : R) ^ r.length * (ac (N := N) κ k : R)) • Yg r (T - κ)) := by
      intro κ _
      rw [scomm_smul]
      congr 1
      split_ifs with hκ
      · rw [scomm_cre _ _ _ _ _ (phi_ac κ k), ih]
      · rw [scomm_ann _ _ _ _ _ (phi_ac κ k), ih]; abel
    show scomm (r.length + 1) (∑ κ ∈ Ico (-(N : ℤ)) N, _) (phi k) = _
    rw [scomm_sum, Finset.sum_congr rfl hterm]
    simp only [smul_add, Finset.sum_add_distrib]
    have hac : ∑ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i₀ : ℤ) : R) •
        (((-1 : R) ^ r.length * (ac (N := N) κ k : R)) • Yg (R := R) (N := N) r (T - κ)) =
        ((-1 : R) ^ r.length * ((Ring.choose (-1 - k) i₀ : ℤ) : R)) • Yg r (T + 1 + k) := by
      rw [Finset.sum_eq_single (-1 - k)]
      · unfold ac
        rw [if_pos ⟨by ring, by omega, by omega⟩, smul_smul, show T - (-1 - k) = T + 1 + k by ring]
        congr 1; ring
      · intro κ _ hne
        unfold ac; rw [if_neg (fun h => hne (by omega)), mul_zero, zero_smul, smul_zero]
      · intro h; exact absurd (mem_Ico.2 ⟨by omega, by omega⟩) h
    have hκ : ∀ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i₀ : ℤ) : R) •
        (if 0 ≤ κ then phi κ * dYg (R := R) (N := N) r (T - κ) k
          else -(((-1 : R) ^ r.length) • (dYg (R := R) (N := N) r (T - κ) k * phi κ))) =
        ∑ a ∈ range r.length, ((-1 : R) ^ (r.length + 1 - 1 - (a + 1)) *
          ((Ring.choose (-1 - k) (r.getD a 0) : ℤ) : R)) • (((Ring.choose κ i₀ : ℤ) : R) •
          (if 0 ≤ κ then phi κ * Yg (R := R) (N := N) (r.eraseIdx a) (T + 1 + k - κ)
            else ((-1 : R) ^ (r.eraseIdx a).length) • (Yg (r.eraseIdx a) (T + 1 + k - κ) * phi κ))) := by
      intro κ _
      unfold dYg
      split_ifs with h0
      · rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_smul_comm, smul_comm, show r.length + 1 - 1 - (a + 1) = r.length - 1 - a by omega,
          show T - κ + 1 + k = T + 1 + k - κ by ring]
      · rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' : a < r.length := mem_range.1 ha
        rw [List.length_eraseIdx_of_lt ha', show r.length + 1 - 1 - (a + 1) = r.length - 1 - a by omega,
          show T - κ + 1 + k = T + 1 + k - κ by ring]
        obtain ⟨m, hm⟩ : ∃ m, r.length = m + 1 := ⟨r.length - 1, by omega⟩
        rw [hm, show m + 1 - 1 = m by omega, smul_mul_assoc, pow_succ]
        module
    rw [hac, Finset.sum_congr rfl hκ, Finset.sum_comm, dYg, List.length_cons, Finset.sum_range_succ']
    simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [show r.length + 1 - 1 - 0 = r.length by omega]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.smul_sum, Yg_cons]

/-- `m = 1`：`Y_{(i)}[T] = C(T, i) φ_T`。 -/
theorem Yg_single (i : ℕ) (T : ℤ) :
    (Yg [i] T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = ((Ring.choose T i : ℤ) : R) • phi T := by
  simp only [Yg, List.length_nil, pow_zero, one_smul]
  have hterm : ∀ κ ∈ Ico (-(N : ℤ)) N, ((Ring.choose κ i : ℤ) : R) •
      (if 0 ≤ κ then phi κ * (if T - κ = 0 then (1 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) else 0)
        else (if T - κ = 0 then (1 : Matrix (Finset (Fin N)) (Finset (Fin N)) R) else 0) * phi κ) =
      if κ = T then ((Ring.choose T i : ℤ) : R) • phi T else 0 := by
    intro κ _
    by_cases h : κ = T
    · subst h; simp
    · have h' : T - κ ≠ 0 := by omega
      simp [h, h']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [phi_eq_zero_of (fun h' => h (mem_Ico.2 h')), smul_zero]

/-- `m = 1` は既存の `psiC`：`Y_{(i)}[p+i] = [z^p] ψ_i`。 -/
theorem Yg_one_eq_psiC (i : ℕ) (p : ℤ) :
    (Yg [i] (p + i) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = psiC i p := by
  rw [Yg_single]; rfl

theorem sum_range_eq_Ico {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ k ∈ range (2 * N), f ((k : ℤ) - N) = ∑ κ ∈ Ico (-(N : ℤ)) N, f κ := by
  refine Finset.sum_nbij' (fun k => (k : ℤ) - N) (fun κ => (κ + N).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_range] at hk; simp only [mem_Ico]; omega
  · intro κ hκ; simp only [mem_Ico] at hκ; simp only [mem_range]; omega
  · intro k _; show ((k : ℤ) - N + N).toNat = k; omega
  · intro κ hκ; simp only [mem_Ico] at hκ; show (((κ + N).toNat : ℕ) : ℤ) - N = κ; omega
  · intro k _; rfl

/-- `m = 2` は既存の `Yt`（正規積 `nord`）：`Y_{(i₁, i₂)}[T] = Yt i₁ i₂ T`。消滅どうしの順序の違いは
反交換関係で吸収される（`κ, l < 0` なら `φ_κ φ_l = -φ_l φ_κ`）。 -/
theorem Yg_two_eq_Yt (i₁ i₂ : ℕ) (T : ℤ) :
    (Yg [i₁, i₂] T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Yt i₁ i₂ T := by
  rw [Yt, sum_range_eq_Ico (fun κ => ((cY i₁ i₂ T κ : ℤ) : R) • nord κ (T - κ))]
  rw [Yg_cons]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Yg_single]
  simp only [List.length_singleton, pow_one, cY, Int.cast_mul, nord]
  by_cases h0 : 0 ≤ κ
  · rw [if_pos h0, if_neg (by omega), mul_smul_comm]; module
  · rw [if_neg h0]
    by_cases h1 : 0 ≤ T - κ
    · rw [if_pos ⟨by omega, h1⟩, smul_mul_assoc]; module
    · rw [if_neg (by omega)]
      have hac := phi_anticomm (R := R) (N := N) κ (T - κ)
      rw [if_neg (by omega)] at hac
      rw [eq_neg_of_add_eq_zero_left hac, smul_mul_assoc]; module

/-- `m = 2` は既存の `Y2`：`Y_{(i₁, i₂)}[b + i₁ + i₂] = Y2 i₁ i₂ b`。 -/
theorem Yg_two_eq_Y2 (i₁ i₂ : ℕ) (b : ℤ) :
    (Yg [i₁, i₂] (b + i₁ + i₂) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Y2 i₁ i₂ b := by
  rw [Yg_two_eq_Yt]; rfl

/-- 一般の交差の作用素（有限 `N`、`L` と `A, B` は自由）：
`X(i, j; L; A, B) = Σ_{a ≤ L} (-1)^a C(L, a) (Y_i[A+a] Y_j[B-a] - (-1)^{|i||j|} Y_j[B-a] Y_i[A+a])`。
`(z-w)^L (Y_I(z) Y_J(w) - (-1)^{m m'} Y_J(w) Y_I(z))` の係数（X 28–33 行、計画 §2.2 の (Xc)）。 -/
noncomputable def Xg (i j : List ℕ) (L : ℕ) (A B : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ a ∈ range (L + 1), ((((-1 : ℤ) ^ a * (L.choose a : ℤ) : ℤ) : R)) •
    (Yg i (A + a) * Yg j (B - a) - ((-1 : R) ^ (i.length * j.length)) • (Yg j (B - a) * Yg i (A + a)))

/-- 積の超交換子の抽象形（`v² = 1`）：`dA = Ac - u cA`、`dB = Bc - v cB` なら
`(AB - s BA) c - uv c (AB - s BA) = (A dB - su dB A) + v (dA B - sv B dA)`。 -/
theorem scomm_mul_gen (u v s : R) (hv : v * v = 1) (A B c : Matrix (Finset (Fin N)) (Finset (Fin N)) R) :
    (A * B - s • (B * A)) * c - (u * v) • (c * (A * B - s • (B * A))) =
      (A * (B * c - v • (c * B)) - (s * u) • ((B * c - v • (c * B)) * A)) +
        v • ((A * c - u • (c * A)) * B - (s * v) • (B * (A * c - u • (c * A)))) := by
  have key : (A * B - s • (B * A)) * c - (u * v) • (c * (A * B - s • (B * A))) =
      (A * (B * c - v • (c * B)) - (s * u) • ((B * c - v • (c * B)) * A)) +
        v • ((A * c - u • (c * A)) * B - (s * v) • (B * (A * c - u • (c * A)))) +
        (1 - v * v) • ((s * u) • (B * (c * A)) - s • (B * (A * c))) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    module
  rw [key, hv, sub_self, zero_smul, add_zero]

theorem neg_one_sq' (q : ℕ) : (-1 : R) ^ q * (-1) ^ q = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem neg_one_pow_mul_succ (p q : ℕ) : (-1 : R) ^ (p * (q + 1)) * (-1) ^ p = (-1) ^ (p * q) := by
  rw [mul_add, mul_one, pow_add, mul_assoc, neg_one_sq', mul_one]

/-- 2 つの場の積の超交換子（計画 §2.2 の (Xc) の 1 項）。誤差なし。 -/
theorem scomm_YY (i j : List ℕ) (S T k : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    scomm (i.length + j.length) ((Yg i S * Yg j T - ((-1 : R) ^ (i.length * j.length)) • (Yg j T * Yg i S) :
      Matrix (Finset (Fin N)) (Finset (Fin N)) R)) (phi k) =
      ∑ b ∈ range j.length, ((-1 : R) ^ (j.length - 1 - b) * ((Ring.choose (-1 - k) (j.getD b 0) : ℤ) : R)) •
          (Yg i S * Yg (j.eraseIdx b) (T + 1 + k) - ((-1 : R) ^ (i.length * (j.eraseIdx b).length)) •
            (Yg (j.eraseIdx b) (T + 1 + k) * Yg i S)) +
        ((-1 : R) ^ j.length) • ∑ a ∈ range i.length,
          ((-1 : R) ^ (i.length - 1 - a) * ((Ring.choose (-1 - k) (i.getD a 0) : ℤ) : R)) •
            (Yg (i.eraseIdx a) (S + 1 + k) * Yg j T - ((-1 : R) ^ ((i.eraseIdx a).length * j.length)) •
              (Yg j T * Yg (i.eraseIdx a) (S + 1 + k))) := by
  have hP := Yg_scomm (R := R) i S k hk1 hk2
  have hQ := Yg_scomm (R := R) j T k hk1 hk2
  unfold scomm at hP hQ ⊢
  rw [pow_add, scomm_mul_gen _ _ _ (neg_one_sq' _), hP, hQ]
  unfold dYg
  congr 1
  · simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b < j.length := mem_range.1 hb
    obtain ⟨q, hq⟩ : ∃ q, j.length = q + 1 := ⟨j.length - 1, by omega⟩
    rw [List.length_eraseIdx_of_lt hb', hq, show q + 1 - 1 = q by omega, neg_one_pow_mul_succ,
      mul_smul_comm, smul_mul_assoc]
    module
  · congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < i.length := mem_range.1 ha
    obtain ⟨p, hp⟩ : ∃ p, i.length = p + 1 := ⟨i.length - 1, by omega⟩
    rw [List.length_eraseIdx_of_lt ha', hp, show p + 1 - 1 = p by omega,
      show (p + 1) * j.length = j.length * (p + 1) by ring, neg_one_pow_mul_succ,
      show j.length * p = p * j.length by ring,
      mul_smul_comm, smul_mul_assoc]
    module

/-- **(Xc) 交差の作用素の超交換子**（計画 §2.2、誤差なし）：`-N ≤ k < N` なら
`[X(i,j;L;A,B), φ_k}_{|i|+|j|}` は、`j` から 1 つ除いた `X(i, j∖b; L; A, B+1+k)` と、
`i` から 1 つ除いた `X(i∖a, j; L; A+1+k, B)` の整数係数の和。 -/
theorem Xg_scomm (i j : List ℕ) (L : ℕ) (A B k : ℤ) (hk1 : -(N : ℤ) ≤ k) (hk2 : k < N) :
    scomm (i.length + j.length) (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (phi k) =
      ∑ b ∈ range j.length, ((-1 : R) ^ (j.length - 1 - b) * ((Ring.choose (-1 - k) (j.getD b 0) : ℤ) : R)) •
          Xg i (j.eraseIdx b) L A (B + 1 + k) +
        ((-1 : R) ^ j.length) • ∑ a ∈ range i.length,
          ((-1 : R) ^ (i.length - 1 - a) * ((Ring.choose (-1 - k) (i.getD a 0) : ℤ) : R)) •
            Xg (i.eraseIdx a) j L (A + 1 + k) B := by
  unfold Xg
  rw [scomm_sum]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := range j.length), Finset.sum_comm (s := range i.length),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [scomm_smul, scomm_YY _ _ _ _ _ hk1 hk2, smul_add]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show B - (t : ℤ) + 1 + k = B + 1 + k - t by ring]
    module
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show A + (t : ℤ) + 1 + k = A + 1 + k + t by ring]
    module

/-! ## 一般の `m`：真空期待値（計画 §2.3 の (V1)、段 A4） -/

/-- `Q(W, x) = [x ≥ 0] · multichoose W x`（`W` 個から重複を許して `x` 個。`W = 0` は `[x = 0]`）。 -/
def Qm (W : ℕ) (x : ℤ) : ℤ := if 0 ≤ x then (Nat.multichoose W x.toNat : ℤ) else 0

/-- 真空期待値の定数（`j` の先頭で展開する再帰の行列式）：`K(i, ()) = [i = ()]`、
`K(i, j₀ :: r) = Σ_a (-1)^{|i|-1-a} (-1)^{i_a} C(i_a + j₀, i_a) K(i∖a, r)`。
`|i| ≠ |j|` なら 0（`Kg_length_ne`）、`|i| = |j|` なら符号つきの行列式（`Kg_det`）。 -/
def Kg : List ℕ → List ℕ → ℤ
  | i, [] => if i = [] then 1 else 0
  | i, j₀ :: r => ∑ a ∈ range i.length, (-1) ^ (i.length - 1 - a) * (-1) ^ (i.getD a 0) *
      ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) * Kg (i.eraseIdx a) r

theorem sum_eraseIdx_add : ∀ (l : List ℕ) (a : ℕ), a < l.length →
    (l.eraseIdx a).sum + l.getD a 0 = l.sum
  | [], a, h => absurd h (by simp)
  | x :: l, 0, _ => by simp [add_comm]
  | x :: l, a + 1, h => by
    simp only [List.eraseIdx_cons_succ, List.sum_cons, List.getD_cons_succ]
    have := sum_eraseIdx_add l a (by simp at h; omega)
    omega

/-- `Σ_{x ≤ n} C(x+i, i+j) · multichoose W (n-x) = [j ≤ n] multichoose (W+i+j+1) (n-j)`。 -/
theorem sum_choose_multichoose (i j W n : ℕ) :
    ∑ x ∈ range (n + 1), (x + i).choose (i + j) * Nat.multichoose W (n - x) =
      if j ≤ n then Nat.multichoose (W + i + j + 1) (n - j) else 0 := by
  rcases W with _ | w
  · rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, Nat.multichoose_zero_right, mul_one]
      split_ifs with h
      · have e : n + i = (n - j) + (i + j) := by omega
        rw [Nat.multichoose_eq, show 0 + i + j + 1 + (n - j) - 1 = n + i by omega,
          Nat.choose_symm_of_eq_add e]
      · exact Nat.choose_eq_zero_of_lt (by omega)
    · intro x hx hne
      have hx' : x ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hx)
      obtain ⟨d, hd⟩ : ∃ d, n - x = d + 1 := ⟨n - x - 1, by omega⟩
      rw [hd, Nat.multichoose_zero_succ, mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self n)) h
  · have h := sum_choose_shift w i j 0 n
    have hs : ∀ x ∈ range (n + 1), (x + i).choose (i + j) * Nat.multichoose (w + 1) (n - x) =
        (x + i).choose (i + j) * (n - x + w).choose (w + 0) := by
      intro x hx
      have hx' : x ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [Nat.multichoose_eq, add_zero, Nat.choose_symm_of_eq_add (n := w + 1 + (n - x) - 1)
        (a := n - x) (b := w) (by omega), show w + 1 + (n - x) - 1 = n - x + w by omega]
    rw [Finset.sum_congr rfl hs, h]
    split_ifs with hj
    · have e : n + w + i + 1 = (n - j) + (w + i + j + 0 + 1) := by omega
      rw [Nat.multichoose_eq, show w + 1 + i + j + 1 + (n - j) - 1 = n + w + i + 1 by omega,
        Nat.choose_symm_of_eq_add e]
    · exact Nat.choose_eq_zero_of_lt (by omega)

/-- 真空期待値の畳み込み：`n < N₀` なら
`Σ_{κ ∈ [-N₀, N₀), κ ≥ 0} C(κ, j) C(-1-κ, i) Q(W, n-κ) = (-1)^i C(i+j, i) Q(W+i+j+1, n-j)`。 -/
theorem conv_Qm (i j W N₀ : ℕ) (n : ℤ) (hn : n < N₀) :
    ∑ κ ∈ Ico (-(N₀ : ℤ)) N₀, (if 0 ≤ κ then Ring.choose κ j * Ring.choose (-1 - κ) i * Qm W (n - κ)
      else 0) = (-1) ^ i * ((i + j).choose i : ℤ) * Qm (W + i + j + 1) (n - j) := by
  by_cases hn0 : n < 0
  · rw [Finset.sum_eq_zero, Qm, if_neg (by omega), mul_zero]
    intro κ _
    split_ifs with h
    · rw [Qm, if_neg (by omega), mul_zero]
    · rfl
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' := ⟨n.toNat, by omega⟩
  have hsub : (range (n' + 1)).map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩ ⊆ Ico (-(N₀ : ℤ)) N₀ := by
    intro κ hκ
    simp only [Finset.mem_map, mem_range, Function.Embedding.coeFn_mk] at hκ
    obtain ⟨x, hx, rfl⟩ := hκ
    simp only [mem_Ico]; omega
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · have hterm : ∀ x ∈ range (n' + 1),
        (if 0 ≤ ((x : ℕ) : ℤ) then Ring.choose ((x : ℕ) : ℤ) j * Ring.choose (-1 - ((x : ℕ) : ℤ)) i *
          Qm W ((n' : ℤ) - (x : ℕ)) else 0) =
        (-1) ^ i * ((i + j).choose i : ℤ) * (((x + i).choose (i + j) * Nat.multichoose W (n' - x) : ℕ) : ℤ) := by
      intro x hx
      have hx' : x ≤ n' := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [if_pos (by positivity), Ring.choose_natCast, choose_mul_choose_neg, Qm, if_pos (by omega),
        show ((n' : ℤ) - (x : ℕ)).toNat = n' - x by omega]
      push_cast; ring
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, sum_choose_multichoose]
    unfold Qm
    split_ifs with h1 h2 h2
    · rw [show ((n' : ℤ) - (j : ℤ)).toNat = n' - j by omega]
    · omega
    · omega
    · rfl
  · intro κ _ hκ
    split_ifs with h0
    · have : ¬ (κ ≤ n') := by
        intro h; apply hκ
        simp only [Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
        exact ⟨κ.toNat, by omega, by omega⟩
      rw [Qm, if_neg (by omega), mul_zero]
    · rfl

/-- 長さ 1 以上の場の真空成分は 0（生成は左、消滅は右にあるので）。 -/
theorem Yg_vac (i₀ : ℕ) (r : List ℕ) (T : ℤ) :
    (Yg (i₀ :: r) T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ = 0 := by
  rw [Yg_cons, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun κ _ => ?_
  rw [Matrix.smul_apply]
  split_ifs with h
  · rw [phi_mul_vac h, smul_zero]
  · rw [Matrix.smul_apply, mul_phi_vac (by omega), smul_zero, smul_zero]

/-- **(V1) 2 つの場の積の真空期待値**（計画 §2.3、有限 `N` で誤差なし）：`B < N` なら
`⟨Y_i[A] Y_j[B]⟩ = [A + B = -|j|] K(i, j) Q(Σi + Σj + |j|, B - Σj)`（`A` には条件なし）。 -/
theorem Yg_mul_Yg_vac (j i : List ℕ) (A B : ℤ) (hB : B < N) :
    (Yg i A * Yg j B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((if A + B = -(j.length : ℤ) then Kg i j * Qm (i.sum + j.sum + j.length) (B - j.sum) else 0 : ℤ) : R) := by
  induction j generalizing i A B with
  | nil =>
    simp only [Yg, List.length_nil, List.sum_nil, Nat.cast_zero, neg_zero, add_zero, sub_zero, Kg]
    by_cases hB0 : B = 0
    · subst hB0
      rw [if_pos rfl, mul_one, add_zero]
      cases i with
      | nil =>
        simp only [Yg, List.sum_nil, if_true]
        by_cases hA : A = 0
        · subst hA; simp [Qm]
        · simp [hA]
      | cons i₀ r => rw [Yg_vac]; simp
    · rw [if_neg hB0, mul_zero, Matrix.zero_apply]
      split_ifs with h1 h2
      · subst h2
        simp only [List.sum_nil, Qm, mul_ite, mul_one, mul_zero]
        split_ifs with h3
        · obtain ⟨d, hd⟩ : ∃ d : ℕ, B.toNat = d + 1 := ⟨B.toNat - 1, by omega⟩
          rw [hd, Nat.multichoose_zero_succ]; simp
        · simp
      · simp
      · simp
  | cons j₀ r ih =>
    rw [Yg_cons, Finset.mul_sum, Matrix.sum_apply]
    by_cases hAB : A + B = -((r.length : ℤ) + 1)
    · have hterm : ∀ κ ∈ Ico (-(N : ℤ)) N,
          (Yg i A * (((Ring.choose κ j₀ : ℤ) : R) • (if 0 ≤ κ then phi κ * Yg r (B - κ)
            else ((-1 : R) ^ r.length) • (Yg r (B - κ) * phi κ))) :
            Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
          ((∑ a ∈ range i.length, ((-1) ^ (i.length - 1 - a) * Kg (i.eraseIdx a) r) *
            (if 0 ≤ κ then Ring.choose κ j₀ * Ring.choose (-1 - κ) (i.getD a 0) *
              Qm ((i.eraseIdx a).sum + r.sum + r.length) ((B - r.sum) - κ) else 0) : ℤ) : R) := by
        intro κ hκ
        have hκ' := mem_Ico.1 hκ
        rw [mul_smul_comm, Matrix.smul_apply]
        split_ifs with h0
        · have hc := Yg_scomm (R := R) i A κ hκ'.1 hκ'.2
          unfold scomm at hc
          rw [← mul_assoc, eq_add_of_sub_eq hc, add_mul, Matrix.add_apply, smul_mul_assoc, mul_assoc,
            Matrix.smul_apply, phi_mul_vac h0, smul_zero, add_zero, dYg, Finset.sum_mul, Matrix.sum_apply,
            Finset.smul_sum, Int.cast_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_mul_assoc, Matrix.smul_apply, ih _ _ _ (by omega),
            if_pos (by push_cast at hAB ⊢; omega), smul_eq_mul, smul_eq_mul,
            show B - κ - (r.sum : ℤ) = B - r.sum - κ by ring]
          push_cast
          ring
        · rw [mul_smul_comm, Matrix.smul_apply, ← mul_assoc, mul_phi_vac (by omega), smul_zero,
            smul_zero]
          simp
      rw [Finset.sum_congr rfl hterm, ← Int.cast_sum, Finset.sum_comm]
      congr 1
      rw [if_pos (by simp only [List.length_cons]; push_cast; omega), Kg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a < i.length := mem_range.1 ha
      rw [← Finset.mul_sum, conv_Qm _ _ _ _ _ (by have h0 : (0 : ℤ) ≤ r.sum := Nat.cast_nonneg _; omega)]
      have hs := sum_eraseIdx_add i a ha'
      rw [show (i.eraseIdx a).sum + r.sum + r.length + i.getD a 0 + j₀ + 1 =
          i.sum + (j₀ :: r).sum + (j₀ :: r).length by simp only [List.sum_cons, List.length_cons]; omega,
        show B - (r.sum : ℤ) - (j₀ : ℤ) = B - ((j₀ :: r).sum : ℕ) by simp only [List.sum_cons]; push_cast; ring]
      ring
    · rw [if_neg (by simp only [List.length_cons]; push_cast; omega), Int.cast_zero]
      refine Finset.sum_eq_zero fun κ hκ => ?_
      have hκ' := mem_Ico.1 hκ
      rw [mul_smul_comm, Matrix.smul_apply]
      split_ifs with h0
      · have hc := Yg_scomm (R := R) i A κ hκ'.1 hκ'.2
        unfold scomm at hc
        rw [← mul_assoc, eq_add_of_sub_eq hc, add_mul, Matrix.add_apply, smul_mul_assoc, mul_assoc,
          Matrix.smul_apply, phi_mul_vac h0, smul_zero, add_zero, dYg, Finset.sum_mul, Matrix.sum_apply]
        rw [Finset.sum_eq_zero, smul_zero]
        intro a _
        rw [smul_mul_assoc, Matrix.smul_apply, ih _ _ _ (by omega), if_neg (by omega)]
        simp
      · rw [mul_smul_comm, Matrix.smul_apply, ← mul_assoc, mul_phi_vac (by omega), smul_zero,
          smul_zero]

/-! ## 一般の `m`：定数 `K(i, j)` と行列式、交差の作用素の真空成分（計画 §2.3 の (V2)） -/

/-- `|i| ≠ |j|` なら `K(i, j) = 0`。 -/
theorem Kg_length_ne : ∀ (j i : List ℕ), i.length ≠ j.length → Kg i j = 0
  | [], i, h => by
    rw [Kg, if_neg]
    rintro rfl; exact h rfl
  | j₀ :: r, i, h => by
    rw [Kg]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha' : a < i.length := mem_range.1 ha
    rw [Kg_length_ne r (i.eraseIdx a) (by rw [List.length_eraseIdx_of_lt ha']; simp at h; omega),
      mul_zero]

theorem getD_eraseIdx : ∀ (l : List ℕ) (a b : ℕ),
    (l.eraseIdx a).getD b 0 = if b < a then l.getD b 0 else l.getD (b + 1) 0
  | [], a, b => by simp
  | x :: l, 0, b => by simp
  | x :: l, a + 1, 0 => by simp
  | x :: l, a + 1, b + 1 => by
    simp only [List.eraseIdx_cons_succ, List.getD_cons_succ, getD_eraseIdx l a b]
    split_ifs <;> first | rfl | omega

theorem val_succAbove' {n : ℕ} (a : Fin (n + 1)) (b : Fin n) :
    ((a.succAbove b : Fin (n + 1)) : ℕ) = if (b : ℕ) < (a : ℕ) then (b : ℕ) else (b : ℕ) + 1 := by
  by_cases h : b.castSucc < a
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h),
      if_neg (fun h' => h (by simpa [Fin.lt_def] using h'))]; rfl

/-- **`K` は符号つきの行列式**：`|i| = |j| = n` なら
`K(i, j) = (-1)^{C(n,2) + Σi} det [C(i_a + j_b, i_a)]_{a,b < n}`（原典 X 36–37 行の `C_{IJ}` の形）。 -/
theorem Kg_det : ∀ (n : ℕ) (j i : List ℕ), j.length = n → i.length = n →
    Kg i j = (-1) ^ (n.choose 2 + i.sum) *
      (Matrix.of fun a b : Fin n => ((i.getD a 0 + j.getD b 0).choose (i.getD a 0) : ℤ)).det
  | 0, j, i, hj, hi => by
    rw [List.length_eq_zero_iff] at hj hi
    subst hj hi
    simp [Kg]
  | n + 1, [], i, hj, _ => by simp at hj
  | n + 1, j₀ :: r, i, hj, hi => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hj
    rw [Matrix.det_succ_column_zero, Kg, hi]
    have hsub : ∀ a : Fin (n + 1),
        (Matrix.of fun a b : Fin (n + 1) => ((i.getD a 0 + (j₀ :: r).getD b 0).choose (i.getD a 0) : ℤ)).submatrix
          a.succAbove Fin.succ =
        Matrix.of fun b c : Fin n => (((i.eraseIdx a).getD b 0 + r.getD c 0).choose ((i.eraseIdx a).getD b 0) : ℤ) := by
      intro a
      ext b c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, List.getD_cons_succ,
        val_succAbove', getD_eraseIdx]
      split_ifs <;> rfl
    have hIH : ∀ a : Fin (n + 1),
        (Matrix.of fun b c : Fin n => (((i.eraseIdx a).getD b 0 + r.getD c 0).choose ((i.eraseIdx a).getD b 0) : ℤ)).det =
          (-1) ^ (n.choose 2 + (i.eraseIdx a).sum) * Kg (i.eraseIdx a) r := by
      intro a
      rw [Kg_det n r (i.eraseIdx a) hj (by rw [List.length_eraseIdx_of_lt (by omega)]; omega), ← mul_assoc,
        neg_one_sq', one_mul]
    simp only [hsub, hIH, Matrix.of_apply, Fin.val_zero, List.getD_cons_zero]
    rw [Fin.sum_univ_eq_sum_range (fun a => (-1 : ℤ) ^ a * ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) *
      ((-1) ^ (n.choose 2 + (i.eraseIdx a).sum) * Kg (i.eraseIdx a) r)) (n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < n + 1 := mem_range.1 ha
    have hs := sum_eraseIdx_add i a (by omega)
    have e : (n + 1).choose 2 + i.sum + (a + (n.choose 2 + (i.eraseIdx a).sum)) =
        (n + 1 - 1 - a + i.getD a 0) + 2 * (n.choose 2 + (i.eraseIdx a).sum + a) := by
      have hc : (n + 1).choose 2 = n + n.choose 2 := by
        have := Nat.choose_succ_succ n 1
        simpa using this
      omega
    calc (-1 : ℤ) ^ (n + 1 - 1 - a) * (-1) ^ i.getD a 0 * ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) *
          Kg (i.eraseIdx a) r
        = (-1) ^ ((n + 1 - 1 - a + i.getD a 0) + 2 * (n.choose 2 + (i.eraseIdx a).sum + a)) *
            ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) * Kg (i.eraseIdx a) r := by
          rw [pow_add, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1) ^ ((n + 1).choose 2 + i.sum + (a + (n.choose 2 + (i.eraseIdx a).sum))) *
            ((i.getD a 0 + j₀).choose (i.getD a 0) : ℤ) * Kg (i.eraseIdx a) r := by rw [e]
      _ = _ := by rw [pow_add, pow_add]; ring

/-- `K` の転置：`|i| = |j|` なら `K(j, i) = (-1)^{Σi + Σj} K(i, j)`（行列式の転置不変性から）。 -/
theorem Kg_swap (i j : List ℕ) (h : i.length = j.length) :
    Kg j i = (-1) ^ (i.sum + j.sum) * Kg i j := by
  rw [Kg_det j.length i j (by rw [h]) rfl, Kg_det j.length j i rfl h]
  have ht : (Matrix.of fun a b : Fin j.length => ((j.getD a 0 + i.getD b 0).choose (j.getD a 0) : ℤ)) =
      (Matrix.of fun a b : Fin j.length => ((i.getD a 0 + j.getD b 0).choose (i.getD a 0) : ℤ)).transpose := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [add_comm (j.getD a 0), Nat.choose_symm_add]
  rw [ht, Matrix.det_transpose, ← mul_assoc, ← pow_add,
    show i.sum + j.sum + (j.length.choose 2 + i.sum) = (j.length.choose 2 + j.sum) + 2 * i.sum by ring,
    pow_add (-1 : ℤ) (j.length.choose 2 + j.sum) (2 * i.sum), pow_mul, neg_one_sq, one_pow, mul_one]

/-- `Q(0, y) = [y = 0]`。 -/
theorem Qm_zero_left (y : ℤ) : Qm 0 y = if y = 0 then 1 else 0 := by
  unfold Qm
  split_ifs with h1 h2 h2
  · subst h2; simp
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, y.toNat = d + 1 := ⟨y.toNat - 1, by omega⟩
    rw [hd, Nat.multichoose_zero_succ, Nat.cast_zero]
  · omega
  · rfl

/-- `Q(L+1, x) + (-1)^L Q(L+1, -x-L-1) = C(x+L, L)`（`x` の 3 つの範囲で確かめる）。 -/
theorem Qm_add_Qm (L : ℕ) (x : ℤ) :
    Qm (L + 1) x + (-1) ^ L * Qm (L + 1) (-x - L - 1) = Ring.choose (x + L) L := by
  unfold Qm
  by_cases h1 : 0 ≤ x
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n := ⟨x.toNat, by omega⟩
    rw [if_pos h1, if_neg (by omega), mul_zero, add_zero, Int.toNat_natCast, Nat.multichoose_eq,
      show L + 1 + n - 1 = n + L by omega, Nat.choose_symm_add, show (n : ℤ) + L = ((n + L : ℕ) : ℤ) by push_cast; ring,
      Ring.choose_natCast]
  · by_cases h2 : -(L : ℤ) ≤ x
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, x + L = n := ⟨(x + L).toNat, by omega⟩
      rw [if_neg h1, if_neg (by omega), mul_zero, add_zero, hn, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · obtain ⟨y, hy⟩ : ∃ y : ℕ, -x - L - 1 = y := ⟨(-x - L - 1).toNat, by omega⟩
      rw [if_neg h1, if_pos (by omega), zero_add, hy, Int.toNat_natCast, Nat.multichoose_eq,
        show x + L = -1 - (y : ℤ) by omega, choose_neg_one_sub, show L + 1 + y - 1 = y + L by omega,
        Nat.choose_symm_add]

/-- `L` 階の交代和：`L₀ ≤ L` なら `Σ_{t ≤ L} (-1)^t C(L,t) C(x - t + L₀, L₀) = [L = L₀]`。 -/
theorem alt_sum_choose (L L₀ : ℕ) (x : ℤ) (h : L₀ ≤ L) :
    ∑ t ∈ range (L + 1), (-1 : ℤ) ^ t * (L.choose t : ℤ) * Ring.choose (x - t + L₀) L₀ =
      if L = L₀ then 1 else 0 := by
  split_ifs with hL
  · subst hL
    have key := binom_key 0 L x
    simp only [zero_add, Ring.choose_zero_right, one_mul, pow_zero, Nat.choose_zero_right,
      Nat.cast_one] at key
    refine (Finset.sum_congr rfl fun t _ => ?_).trans key
    rw [show x - (t : ℤ) + L = x + L - t by ring]
  · have hp := PolyLe.choose (-1) (x + L₀) L₀ (fun t => x - t + L₀) (fun t => by ring)
    have hz := PolyLe.diff_zero (L := L) hp (lt_of_le_of_ne h (Ne.symm hL))
    have : ((∑ t ∈ range (L + 1), (-1 : ℤ) ^ t * (L.choose t : ℤ) * Ring.choose (x - t + L₀) L₀ : ℤ) : ℚ) = 0 := by
      push_cast; exact hz
    exact_mod_cast this

/-- **(V2) 交差の作用素の真空成分**（計画 §2.3、有限 `N` で誤差なし）：`B < N`、`A + L < N`、
`Λ = Σi + Σj + min(|i|,|j|) ≤ L + 1`、`L + 1 = Λ → |i| = |j|` なら
`⟨X(i, j; L; A, B)⟩ = [L + 1 = Λ ∧ A + B = -|i|] K(i, j)`。 -/
theorem Xg_vac (i j : List ℕ) (L : ℕ) (A B : ℤ) (hB : B < N) (hA : A + L < N)
    (hΛ : i.sum + j.sum + min i.length j.length ≤ L + 1)
    (hcrit : L + 1 = i.sum + j.sum + min i.length j.length → i.length = j.length) :
    (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
      ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ) then Kg i j else 0 : ℤ) : R) := by
  unfold Xg
  rw [Matrix.sum_apply]
  by_cases hlen : i.length = j.length
  · by_cases hAB : A + B = -(i.length : ℤ)
    · have hterm : ∀ t ∈ range (L + 1),
          (((((-1 : ℤ) ^ t * (L.choose t : ℤ) : ℤ) : R)) •
            (Yg i (A + t) * Yg j (B - t) - ((-1 : R) ^ (i.length * j.length)) • (Yg j (B - t) * Yg i (A + t))) :
            Matrix (Finset (Fin N)) (Finset (Fin N)) R) ∅ ∅ =
          (((-1 : ℤ) ^ t * (L.choose t : ℤ) * (Kg i j * (Qm (i.sum + j.sum + j.length) (B - j.sum - t) -
            (-1) ^ (j.length + i.sum + j.sum) * Qm (i.sum + j.sum + j.length) (t - (B - j.sum) - (i.sum + j.sum + j.length)))) : ℤ) : R) := by
        intro t ht
        have ht' : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ht)
        rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Yg_mul_Yg_vac _ _ _ _ (by omega),
          Yg_mul_Yg_vac _ _ _ _ (by omega), if_pos (by rw [← hlen]; omega), if_pos (by rw [hlen] at hAB; omega),
          Kg_swap i j hlen, hlen, smul_eq_mul, smul_eq_mul]
        have e1 : (-1 : R) ^ (j.length * j.length) = (-1) ^ j.length := by
          rcases Nat.even_or_odd j.length with he | ho
          · rw [he.neg_one_pow, (he.mul_right _).neg_one_pow]
          · rw [ho.neg_one_pow, (ho.mul ho).neg_one_pow]
        rw [e1, show A + (t : ℤ) - (i.sum : ℕ) = t - (B - j.sum) - (i.sum + j.sum + j.length : ℕ) by
          push_cast; rw [hlen] at hAB; omega,
          show j.sum + i.sum + j.length = i.sum + j.sum + j.length by ring,
          show B - (t : ℤ) - (j.sum : ℕ) = B - j.sum - t by ring]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Int.cast_sum]
      congr 1
      rcases Nat.eq_zero_or_pos j.length with h0 | hpos
      · have hj : j = [] := List.length_eq_zero_iff.1 h0
        have hi : i = [] := List.length_eq_zero_iff.1 (hlen.trans h0)
        subst hj hi
        simp only [List.sum_nil, List.length_nil, add_zero, min_self, Nat.cast_zero, neg_zero]
        rw [if_neg (by omega)]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [Qm_zero_left, Qm_zero_left]
        split_ifs <;> first | omega | simp
      · obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, i.sum + j.sum + j.length = L₀ + 1 := ⟨i.sum + j.sum + j.length - 1, by omega⟩
        have hsum : ∀ t ∈ range (L + 1), (-1 : ℤ) ^ t * (L.choose t : ℤ) * (Kg i j *
            (Qm (i.sum + j.sum + j.length) (B - j.sum - t) - (-1) ^ (j.length + i.sum + j.sum) *
              Qm (i.sum + j.sum + j.length) (t - (B - j.sum) - (i.sum + j.sum + j.length)))) =
            Kg i j * ((-1 : ℤ) ^ t * (L.choose t : ℤ) * Ring.choose ((B - j.sum) - t + L₀) L₀) := by
          intro t _
          rw [show (t : ℤ) - (B - j.sum) - ((i.sum : ℤ) + j.sum + j.length) = -(B - j.sum - t) - L₀ - 1 by
            omega, hL₀, ← Qm_add_Qm L₀ (B - j.sum - t)]
          have e2 : -((-1 : ℤ) ^ (j.length + i.sum + j.sum)) = (-1) ^ L₀ := by
            rw [show j.length + i.sum + j.sum = L₀ + 1 by omega, pow_succ]; ring
          linear_combination (-1 : ℤ) ^ t * (L.choose t : ℤ) * Kg i j * Qm (L₀ + 1) (-(B - ↑j.sum - ↑t) - ↑L₀ - 1) * e2
        rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, alt_sum_choose L L₀ _ (by rw [hlen, min_self] at hΛ; omega)]
        rw [hlen, min_self]
        by_cases hc : L + 1 = i.sum + j.sum + j.length
        · rw [if_pos (by omega), if_pos ⟨hc, by rw [hlen] at hAB; exact hAB⟩, mul_one]
        · rw [if_neg (by omega), if_neg (fun h => hc h.1), mul_zero]
    · rw [if_neg (fun h => hAB h.2), Int.cast_zero]
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht' : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Yg_mul_Yg_vac _ _ _ _ (by omega),
        Yg_mul_Yg_vac _ _ _ _ (by omega), if_neg (by rw [← hlen]; omega), if_neg (by omega)]
      simp
  · rw [if_neg (fun h => hlen (hcrit h.1)), Int.cast_zero]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' : t ≤ L := Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Yg_mul_Yg_vac _ _ _ _ (by omega),
      Yg_mul_Yg_vac _ _ _ _ (by omega), Kg_length_ne j i hlen, Kg_length_ne i j (Ne.symm hlen)]
    simp

/-! ## 一般の `m`：低いモードの状態の上での作用素の等式（計画 §2.4 の定理 T、段 A5） -/

/-- 消滅を左から掛けた成分：`(a_a Y)(T, S) = [a ∉ T] sgn(a, T ∪ {a}) Y(T ∪ {a}, S)`。 -/
theorem Dm_mul (a : Fin N) (Y : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (T S : Finset (Fin N)) :
    (Dm a * Y : Matrix _ _ R) T S = if a ∉ T then sgn a (insert a T) * Y (insert a T) S else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : a ∈ T
  · rw [if_neg (not_not.2 h)]
    refine Finset.sum_eq_zero fun U _ => ?_
    unfold Dm
    rw [if_neg, zero_mul]
    rintro ⟨_, rfl⟩
    exact Finset.notMem_erase a U h
  · rw [if_pos h, Finset.sum_eq_single (insert a T)]
    · unfold Dm
      rw [if_pos ⟨Finset.mem_insert_self a T, (Finset.erase_insert h).symm⟩]
    · intro U _ hU
      unfold Dm
      rw [if_neg, zero_mul]
      rintro ⟨hU1, rfl⟩
      exact hU (Finset.insert_erase hU1).symm
    · simp

theorem phi_neg (a : Fin N) : (phi (-1 - ((a : ℕ) : ℤ)) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Dm a := by
  unfold phi
  rw [dif_neg (by omega), dif_pos ⟨by omega, by omega⟩]
  congr 1
  ext
  simp only
  omega

theorem phi_pos (b : Fin N) : (phi ((b : ℕ) : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Lm b := by
  unfold phi
  rw [dif_pos ⟨by omega, by omega⟩]
  congr 1

/-- 定理 T の本体：`[X, φ_k}` の成分が（`k + 1 ≤ M` の範囲で、低いモードの列で）0 なら、
`X` は低いモードの列の上で `λ · Id`（真空の列は (V2)、それ以外は列の帰納法）。 -/
theorem Xg_low_core (i j : List ℕ) (L : ℕ) (A B : ℤ) (M : ℕ) (hB : B < N) (hA : A + L < N)
    (hΛ : i.sum + j.sum + min i.length j.length ≤ L + 1)
    (hcrit : L + 1 = i.sum + j.sum + min i.length j.length → i.length = j.length)
    (hsmall : ∀ k : ℤ, -(N : ℤ) ≤ k → k < N → k + 1 ≤ M → ∀ α β : Finset (Fin N),
      (∀ b ∈ β, (b : ℕ) < M) →
      (scomm (i.length + j.length) (Xg i j L A B) (phi k) : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β = 0)
    (α β : Finset (Fin N)) (hβ : ∀ b ∈ β, (b : ℕ) < M) :
    (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      if α = β then ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ)
        then Kg i j else 0 : ℤ) : R) else 0 := by
  have hcol : ∀ α : Finset (Fin N), (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅ =
      if α = ∅ then ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ)
        then Kg i j else 0 : ℤ) : R) else 0 := by
    intro α
    by_cases hα : α = ∅
    · subst hα
      rw [if_pos rfl, Xg_vac _ _ _ _ _ hB hA hΛ hcrit]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hα
      rw [if_neg hα]
      have hs := hsmall (-1 - ((a : ℕ) : ℤ)) (by omega) (by omega) (by omega) (α.erase a) ∅ (by simp)
      unfold scomm at hs
      rw [Matrix.sub_apply, mul_phi_vac (by omega), zero_sub, neg_eq_zero, Matrix.smul_apply,
        smul_eq_mul, phi_neg, Dm_mul, if_pos (Finset.notMem_erase a α), Finset.insert_erase ha] at hs
      calc (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅
          = (((-1 : R) ^ (i.length + j.length) * (-1) ^ (i.length + j.length)) * (sgn a α * sgn a α)) *
              (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅ := by
            rw [neg_one_sq', sgn_mul_self, one_mul, one_mul]
        _ = ((-1 : R) ^ (i.length + j.length) * sgn a α) * ((-1 : R) ^ (i.length + j.length) *
              (sgn a α * (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α ∅)) := by ring
        _ = 0 := by rw [hs, mul_zero]
  have hlam : ((-1 : R) ^ (i.length + j.length)) * ((if L + 1 = i.sum + j.sum + min i.length j.length ∧
      A + B = -(i.length : ℤ) then Kg i j else 0 : ℤ) : R) =
      ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ) then Kg i j else 0 : ℤ) : R) := by
    split_ifs with h
    · rw [← hcrit h.1, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [Int.cast_zero, mul_zero]
  induction β using Finset.induction_on generalizing α with
  | empty => exact hcol α
  | insert b β hb ih =>
    have hb' : (b : ℕ) < M := hβ b (mem_insert_self b β)
    have ih' : ∀ γ, (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) γ β =
        if γ = β then ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ)
          then Kg i j else 0 : ℤ) : R) else 0 :=
      fun γ => ih γ (fun x hx => hβ x (mem_insert_of_mem hx))
    have hs := hsmall ((b : ℕ) : ℤ) (by omega) (by omega) (by omega) α β
      (fun x hx => hβ x (mem_insert_of_mem hx))
    unfold scomm at hs
    rw [phi_pos, Matrix.sub_apply, mul_Lm, if_pos hb, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul] at hs
    simp only [ih', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
    calc (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α (insert b β)
        = (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α (insert b β) *
            sgn b β * sgn b β := by rw [mul_assoc, sgn_mul_self, mul_one]
      _ = (-1 : R) ^ (i.length + j.length) * (Lm b α β * ((if L + 1 = i.sum + j.sum + min i.length j.length ∧
            A + B = -(i.length : ℤ) then Kg i j else 0 : ℤ) : R)) * sgn b β := by rw [sub_eq_zero.1 hs]
      _ = _ := by
        rw [mul_left_comm, hlam]
        unfold Lm
        by_cases hα : α = insert b β
        · rw [if_pos ⟨hb, hα⟩, if_pos hα, mul_comm (sgn b β), mul_assoc, sgn_mul_self, mul_one]
        · rw [if_neg (fun h => hα h.2), if_neg hα, zero_mul, zero_mul]

/-- **定理 T（一般の `m`、有限 `N`）**：`n = |i| + |j|`、`Λ = Σi + Σj + min(|i|, |j|) ≤ L + 1`、
`L + 1 = Λ → |i| = |j|`、`B + n(M+1) < N`、`A + L + n(M+1) < N` なら、入力 `β` のモードが
すべて `M` 未満のとき `X(i, j; L; A, B) e_β = λ e_β`、`λ = [L + 1 = Λ ∧ A + B = -|i|] K(i, j)`
（出力 `α` には制限なし）。`m + m'` の帰納法：`[X, φ_k}` は小さい対の `X` の和（`Xg_scomm`）で、
小さい対はいつも `L + 1 > Λ'`（`λ' = 0`）。原典にない限定：有限 `N`、入力のモードの上界 `M`、
打ち切りの十分条件 `n(M+1)`（最良とは限らない）。 -/
theorem Xg_low (n : ℕ) : ∀ (i j : List ℕ) (L : ℕ) (A B : ℤ) (M : ℕ), i.length + j.length = n →
    B + ((n * (M + 1) : ℕ) : ℤ) < N → A + L + ((n * (M + 1) : ℕ) : ℤ) < N →
    i.sum + j.sum + min i.length j.length ≤ L + 1 →
    (L + 1 = i.sum + j.sum + min i.length j.length → i.length = j.length) →
    ∀ α β : Finset (Fin N), (∀ b ∈ β, (b : ℕ) < M) →
    (Xg i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      if α = β then ((if L + 1 = i.sum + j.sum + min i.length j.length ∧ A + B = -(i.length : ℤ)
        then Kg i j else 0 : ℤ) : R) else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i j L A B M hn hB hA hΛ hcrit α β hβ
  have hD : (0 : ℤ) ≤ ((n * (M + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
  refine Xg_low_core i j L A B M (by linarith) (by linarith) hΛ hcrit ?_ α β hβ
  intro k hk1 hk2 hkM α' β' hβ'
  rw [Xg_scomm _ _ _ _ _ _ hk1 hk2, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
    Finset.sum_eq_zero, Finset.sum_eq_zero, smul_zero, add_zero]
  · intro a ha
    have ha' : a < i.length := mem_range.1 ha
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmul : (((n' + 1) * (M + 1) : ℕ) : ℤ) = ((n' * (M + 1) : ℕ) : ℤ) + M + 1 := by push_cast; ring
    have hs := sum_eraseIdx_add i a ha'
    have hlen := List.length_eraseIdx_of_lt ha'
    have hstrict : (i.eraseIdx a).sum + j.sum + min (i.eraseIdx a).length j.length < L + 1 := by
      by_cases hl : i.length = j.length
      · rw [hlen]; omega
      · have : L + 1 ≠ i.sum + j.sum + min i.length j.length := fun h => hl (hcrit h)
        rw [hlen]; omega
    rw [Matrix.smul_apply, ih n' (by omega) (i.eraseIdx a) j L (A + 1 + k) B M (by omega)
      (by push_cast at hB hA ⊢; linarith) (by push_cast at hB hA ⊢; linarith) hstrict.le (fun h => absurd h.symm hstrict.ne) α' β' hβ']
    simp [hstrict.ne']
  · intro b hb
    have hb' : b < j.length := mem_range.1 hb
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmul : (((n' + 1) * (M + 1) : ℕ) : ℤ) = ((n' * (M + 1) : ℕ) : ℤ) + M + 1 := by push_cast; ring
    have hs := sum_eraseIdx_add j b hb'
    have hlen := List.length_eraseIdx_of_lt hb'
    have hstrict : i.sum + (j.eraseIdx b).sum + min i.length (j.eraseIdx b).length < L + 1 := by
      by_cases hl : i.length = j.length
      · rw [hlen]; omega
      · have : L + 1 ≠ i.sum + j.sum + min i.length j.length := fun h => hl (hcrit h)
        rw [hlen]; omega
    rw [Matrix.smul_apply, ih n' (by omega) i (j.eraseIdx b) L A (B + 1 + k) M (by omega)
      (by push_cast at hB hA ⊢; linarith) (by push_cast at hB hA ⊢; linarith) hstrict.le (fun h => absurd h.symm hstrict.ne) α' β' hβ']
    simp [hstrict.ne']

/-- `m` 元部分集合 `I`（モード `< M`）のモードを増加順に並べた列。 -/
def modeList {m M : ℕ} (I : {K : Finset (Fin M) // K.card = m}) : List ℕ :=
  List.ofFn fun a : Fin m => ((I.1.orderEmbOfFin I.2 a : Fin M) : ℕ)

theorem modeList_length {m M : ℕ} (I : {K : Finset (Fin M) // K.card = m}) : (modeList I).length = m := by
  simp [modeList]

theorem modeList_getD {m M : ℕ} (I : {K : Finset (Fin M) // K.card = m}) (a : Fin m) :
    (modeList I).getD a 0 = ((I.1.orderEmbOfFin I.2 a : Fin M) : ℕ) := by
  simp [modeList, List.getD_eq_getElem?_getD]

theorem modeList_sum {m M : ℕ} (I : {K : Finset (Fin M) // K.card = m}) :
    (modeList I).sum = ∑ x ∈ I.1, (x : ℕ) := by
  rw [modeList, List.sum_ofFn]
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ I.1 I.2]
  rw [Finset.sum_image (fun a _ b _ hab => (I.1.orderEmbOfFin I.2).injective hab)]

/-- `K(i_I, j_J) = C_{IJ}`（`crossC`、原典 X 36–37 行の定数）。 -/
theorem Kg_modeList {m M : ℕ} (I J : {K : Finset (Fin M) // K.card = m}) :
    Kg (modeList I) (modeList J) = crossC m M I J := by
  rw [Kg_det m _ _ (modeList_length J) (modeList_length I), crossC, modeList_sum]
  simp only [modeList_getD]

/-- **一般の `m` の交差の恒等式（低いモードの状態の上、有限 `N` で誤差なし）**：
`I, J` をモード `< M` の `m` 元部分集合、`i, j` をその増加列、`L + 1 = Σi + Σj + m`、`A + B = -m`、
`B + 2m(M+1) < N`、`A + L + 2m(M+1) < N` とすると、入力 `β` のモードがすべて `M` 未満なら
`X(i, j; L; A, B) e_β = C_{IJ} e_β`（`crossing_two_low` の一般化、定数は `crossC`）。
原典にない限定：有限 `N`、入力のモードの上界 `M`、打ち切りの十分条件 `2m(M+1)`（最良とは限らない）。
`m = 0` では `L + 1 = 0` となり仮定が満たされない（空の主張）。 -/
theorem crossing_low_gen (m M : ℕ) (I J : {K : Finset (Fin M) // K.card = m}) (L : ℕ) (A B : ℤ)
    (hL : L + 1 = ∑ x ∈ I.1, (x : ℕ) + ∑ x ∈ J.1, (x : ℕ) + m) (hAB : A + B = -(m : ℤ))
    (hB : B + ((2 * m * (M + 1) : ℕ) : ℤ) < N) (hA : A + L + ((2 * m * (M + 1) : ℕ) : ℤ) < N)
    (α β : Finset (Fin N)) (hβ : ∀ b ∈ β, (b : ℕ) < M) :
    (Xg (modeList I) (modeList J) L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) α β =
      if α = β then ((crossC m M I J : ℤ) : R) else 0 := by
  have hΛ : (modeList I).sum + (modeList J).sum + min (modeList I).length (modeList J).length = L + 1 := by
    rw [modeList_sum, modeList_sum, modeList_length, modeList_length, min_self, hL]
  rw [Xg_low (2 * m) _ _ L A B M (by rw [modeList_length, modeList_length]; ring) hB hA hΛ.le
    (fun _ => by rw [modeList_length, modeList_length]) α β hβ,
    if_pos (show L + 1 = (modeList I).sum + (modeList J).sum + min (modeList I).length (modeList J).length ∧
      A + B = -((modeList I).length : ℤ) from ⟨hΛ.symm, by rw [modeList_length]; exact hAB⟩), Kg_modeList]

/-! ## 一般の `m`：1 つの塊の分解と状態数の不等式（段 B2、`crossing_two_count` の一般化） -/

/-- `[w^T] Y_i` は 2 倍のエネルギーを `2T + |i|` だけずらす（X 24–26 行）。 -/
theorem Shifts_Yg : ∀ (i : List ℕ) (T : ℤ),
    Shifts (Yg i T : Matrix (Finset (Fin N)) (Finset (Fin N)) R) (2 * T + i.length)
  | [], T => by
    rw [Yg]
    split_ifs with h
    · subst h
      intro A B hAB
      rw [Matrix.one_apply] at hAB
      split_ifs at hAB with h'
      · subst h'; simp
      · exact absurd rfl hAB
    · exact Shifts.zero _
  | i₀ :: r, T => by
    rw [Yg_cons]
    refine Shifts.sum _ _ fun κ _ => Shifts.smul _ ?_
    split_ifs
    · exact ((Shifts_phi κ).mul (Shifts_Yg r (T - κ))).of_eq (by simp only [List.length_cons]; push_cast; ring)
    · exact (((Shifts_Yg r (T - κ)).mul (Shifts_phi κ)).smul _).of_eq
        (by simp only [List.length_cons]; push_cast; ring)

/-- `T_+`（一般の `m`）：`Y_i Y_j` の部分。 -/
noncomputable def TplusG (i j : List ℕ) (L : ℕ) (A B : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (L + 1), ((((-1 : ℤ) ^ t * (L.choose t : ℤ) : ℤ) : R) • Yg (R := R) (N := N) i (A + t)) *
    Yg (R := R) (N := N) j (B - t)

/-- `T_-`（一般の `m`）：逆順の積 `Y_j Y_i` の部分（符号 `-(-1)^{|i||j|}` つき）。 -/
noncomputable def TminusG (i j : List ℕ) (L : ℕ) (A B : ℤ) : Matrix (Finset (Fin N)) (Finset (Fin N)) R :=
  ∑ t ∈ range (L + 1), (-((((-1 : ℤ) ^ t * (L.choose t : ℤ) : ℤ) : R) * (-1 : R) ^ (i.length * j.length)) •
    Yg (R := R) (N := N) j (B - t)) * Yg (R := R) (N := N) i (A + t)

/-- `T_+ + T_- = X`（仮定なし）。 -/
theorem TplusG_add_TminusG (i j : List ℕ) (L : ℕ) (A B : ℤ) :
    (TplusG i j L A B + TminusG i j L A B : Matrix (Finset (Fin N)) (Finset (Fin N)) R) = Xg i j L A B := by
  rw [TplusG, TminusG, Xg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]

/-- 入力を `e2 ≤ 2E` に制限した `T_+` の階数は `(L+1) · D(2E + 2B + |j|)` 以下。 -/
theorem TplusG_rank_le {K : Type*} [Field K] (i j : List ℕ) (L : ℕ) (A B E : ℤ) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (TplusG i j L A B : Matrix _ _ K) α β.1).rank ≤
      (L + 1) * stateCount (N := N) (2 * E + 2 * B + j.length) := by
  refine rank_sum_mul_le _ _ (fun t => Yg j (B - t)) _ _ fun t _ γ β hβ hne => ?_
  have := Shifts_Yg (R := K) (N := N) j (B - t) γ β hne
  have ht : (0 : ℤ) ≤ t := by positivity
  omega

/-- 入力を `e2 ≤ 2E` に制限した `T_-` の階数は `(L+1) · D(2E + 2(A+L) + |i|)` 以下。 -/
theorem TminusG_rank_le {K : Type*} [Field K] (i j : List ℕ) (L : ℕ) (A B E : ℤ) :
    (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * E}) =>
      (TminusG i j L A B : Matrix _ _ K) α β.1).rank ≤
      (L + 1) * stateCount (N := N) (2 * E + 2 * (A + L) + i.length) := by
  refine rank_sum_mul_le _ _ (fun t => Yg i (A + t)) _ _ fun t ht γ β hβ hne => ?_
  have := Shifts_Yg (R := K) (N := N) i (A + t) γ β hne
  have ht' : t ≤ L := Nat.lt_succ_iff.mp ht
  omega

/-- **状態数の不等式（一般の `m`、1 つの塊）**：体 `K` で `C_{IJ} ≠ 0`（`crossC`）、
`crossing_low_gen` の仮定（`M = E`）のもとで
`D(2E) ≤ (L+1) (D(2E + 2B + m) + D(2E + 2(A+L) + m))`（`D = stateCount`、`L + 1 = Σi + Σj + m`）。
原典にない限定：有限 `N`、塊は 1 つ（原典は全塊の和を `C ⊗ Id` として使う）、打ち切りの十分条件 `2m(E+1)`。 -/
theorem crossing_count_gen {K : Type*} [Field K] (m : ℕ) (E : ℕ)
    (I J : {S : Finset (Fin E) // S.card = m}) (L : ℕ) (A B : ℤ)
    (hC : ((crossC m E I J : ℤ) : K) ≠ 0)
    (hL : L + 1 = ∑ x ∈ I.1, (x : ℕ) + ∑ x ∈ J.1, (x : ℕ) + m) (hAB : A + B = -(m : ℤ))
    (hB : B + ((2 * m * (E + 1) : ℕ) : ℤ) < N) (hA : A + L + ((2 * m * (E + 1) : ℕ) : ℤ) < N) :
    stateCount (N := N) (2 * E) ≤ (L + 1) *
      (stateCount (N := N) (2 * E + 2 * B + m) + stateCount (N := N) (2 * E + 2 * (A + L) + m)) := by
  set c : K := ((crossC m E I J : ℤ) : K)
  let X : Matrix (Finset (Fin N)) {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)} K :=
    Matrix.of fun α β => (Xg (modeList I) (modeList J) L A B : Matrix _ _ K) α β.1
  have hX : ∀ α β, X α β = if α = β.1 then c else 0 := fun α β =>
    crossing_low_gen m E I J L A B hL hAB hB hA α β.1 (mode_lt_of_e2 β.2)
  let Q : Matrix {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)} (Finset (Fin N)) K :=
    fun β α => if β.1 = α then c⁻¹ else 0
  have hQX : Q * X = 1 := by
    ext β β'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Q, hX, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : β = β'
    · subst h; rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ hC]
    · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h, mul_zero]
  have hcard : stateCount (N := N) (2 * E) ≤ X.rank := by
    have := Matrix.rank_mul_le_right Q X
    rw [hQX, Matrix.rank_one, Fintype.card_subtype] at this
    exact this
  have hsum : X = (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)}) =>
      (TplusG (modeList I) (modeList J) L A B : Matrix _ _ K) α β.1) +
      (Matrix.of fun (α : Finset (Fin N)) (β : {β : Finset (Fin N) // e2 β ≤ 2 * (E : ℤ)}) =>
      (TminusG (modeList I) (modeList J) L A B : Matrix _ _ K) α β.1) := by
    ext α β
    simp only [X, Matrix.of_apply, Matrix.add_apply, ← TplusG_add_TminusG (R := K)]
  have hp := TplusG_rank_le (K := K) (N := N) (modeList I) (modeList J) L A B E
  have hm := TminusG_rank_le (K := K) (N := N) (modeList I) (modeList J) L A B E
  rw [modeList_length] at hp hm
  rw [Nat.mul_add]
  exact hcard.trans ((hsum ▸ rank_add_le' _ _).trans (Nat.add_le_add hp hm))
end CopyCrossingIdentity

/-! ## 写し（元：StateCountLimit.lean、L3–L18 の冒頭の説明と L22–L650 の本体を一字も変えずに写す。
`e2`・`stateCount` の写しが上と重なるので、名前空間 `SCL` に入れる） -/

namespace SCL
/-!
# 状態数の漸近：`log D(K) / √K` の極限の存在

出典：`crossing-appendix.tex` 143–174 行（状態数の数え上げと、最後のパラメータ選び）。
証明の道：`PLAN_CROSSING.md` §4.2（母関数の評価 (Z1) を 3 つの `λ` で使う。原典の平均・分散・
Chebyshev の不等式は使わない）。

## 記号の対応と、原典に無い限定
* エネルギーは 2 倍して整数にする：`K = 2H`。原典の `h(I) = Σ (i+1/2)` に対し `2 h(I) = Σ (2i+1)`。
  原典の `D(H)` そのもの（`H` は実数）は `srcD H`。`D K` は相異なる正の奇数の有限集合で和が `K` 以下の
  ものの個数で、`srcD H = D ⌊2H⌋₊`（`srcD_eq`、`H ≥ 0`）。
* 母関数の変数も 2 倍の目盛り：ここの `Z l` は原典の `𝒵(2l)`。`A = ½ ∫₀^∞ ln(1+e^{-x}) dx` は原典の
  `A` の半分（置換すれば `∫₀^∞ ln(1+e^{-2x}) dx`）。`A` の値（原典の側で `π²/12`）は求めていない。
* 下界は原典（Chebyshev）と別の証明。
* 2^{o(n)} の因子（原典の `poly(H+1)`）はここでは扱わない。
-/
open Finset Filter Topology MeasureTheory

variable {N : ℕ}

/-! ## 写し（元：CrossingIdentity.lean） -/

/-- 写し（元：CrossingIdentity.lean）。状態 `S` のエネルギーの 2 倍 `Σ_{i∈S} (2i+1)`。 -/
def e2 (S : Finset (Fin N)) : ℤ := ∑ i ∈ S, (2 * (i : ℤ) + 1)

/-- 写し（元：CrossingIdentity.lean）。状態数：2 倍したエネルギー `e2` が `K` 以下の状態
（`Fin N` の部分集合）の個数。 -/
def stateCount (K : ℤ) : ℕ := (univ.filter (fun S : Finset (Fin N) => e2 S ≤ K)).card

/-! ## `N` に依らない状態数 -/

/-- 相異なる正の奇数の有限集合で、和が `K` 以下のものの個数。 -/
noncomputable def D (K : ℕ) : ℕ :=
  {T : Finset ℕ | (∀ t ∈ T, Odd t) ∧ ∑ t ∈ T, t ≤ K}.ncard

/-- 原典の `D(H)`（98 行）：エネルギー `h(I) = Σ_{i∈I} (i+1/2)` が `H` 以下の状態
（`ℕ` の有限部分集合）の個数。`H < 0` では 0。 -/
noncomputable def srcD (H : ℝ) : ℕ :=
  {I : Finset ℕ | ∑ i ∈ I, ((i : ℝ) + 1 / 2) ≤ H}.ncard

/-- モード `i` を奇数 `2i+1` へ送る埋め込み。 -/
def oddEmb : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun a b h => by simpa using h⟩

/-- `D K` はモードの有限集合で数えても同じ。 -/
theorem D_eq_modes (K : ℕ) : D K = {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K}.ncard := by
  have h : {T : Finset ℕ | (∀ t ∈ T, Odd t) ∧ ∑ t ∈ T, t ≤ K} =
      (fun I : Finset ℕ => I.map oddEmb) '' {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K} := by
    ext T
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hodd, hsum⟩
      have hT : (T.image (fun t => t / 2)).map oddEmb = T := by
        ext t
        simp only [Finset.mem_map, mem_image, oddEmb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
          have := hodd s hs
          rwa [Nat.two_mul_div_two_add_one_of_odd this]
        · intro ht
          exact ⟨_, ⟨t, ht, rfl⟩, Nat.two_mul_div_two_add_one_of_odd (hodd t ht)⟩
      refine ⟨_, ?_, hT⟩
      calc _ = ∑ t ∈ (T.image (fun t => t / 2)).map oddEmb, t := by rw [sum_map]; rfl
        _ ≤ K := by rw [hT]; exact hsum
    · rintro ⟨I, hI, rfl⟩
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 ht
        exact ⟨i, rfl⟩
      · rw [sum_map]; exact hI
  rw [D, h, Set.ncard_image_of_injective _ (Finset.map_injective oddEmb)]

/-- `K ≤ 2N` なら打ち切りは効かない：`D K = stateCount K`（`Fin N` で数えたもの）。 -/
theorem D_eq_stateCount (K : ℕ) (hN : K ≤ 2 * N) : D K = stateCount (N := N) K := by
  have h : {I : Finset ℕ | ∑ i ∈ I, (2 * i + 1) ≤ K} =
      (fun S : Finset (Fin N) => S.map Fin.valEmbedding) ''
        ((univ.filter (fun S : Finset (Fin N) => e2 S ≤ K) : Finset (Finset (Fin N))) :
          Set (Finset (Fin N))) := by
    have key : ∀ S : Finset (Fin N),
        e2 S = ((∑ i ∈ S.map Fin.valEmbedding, (2 * i + 1) : ℕ) : ℤ) := by
      intro S; rw [sum_map]; simp [e2]
    ext I
    simp only [Set.mem_setOf_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · intro hI
      have hlt : ∀ i ∈ I, i < N := fun i hi => by
        have : 2 * i + 1 ≤ ∑ i ∈ I, (2 * i + 1) := single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hi
        omega
      have hS : (univ.filter (fun i : Fin N => (i : ℕ) ∈ I)).map Fin.valEmbedding = I := by
        ext i
        simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
        exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi => ⟨⟨i, hlt i hi⟩, hi, rfl⟩⟩
      refine ⟨_, ?_, hS⟩
      rw [key, hS]; exact_mod_cast hI
    · rintro ⟨S, hS, rfl⟩
      rw [key] at hS; exact_mod_cast hS
  rw [D_eq_modes, h, Set.ncard_image_of_injective _ (Finset.map_injective _), Set.ncard_coe_finset]
  rfl

/-- 原典の `D(H)` と `D` の関係（`H ≥ 0`）。 -/
theorem srcD_eq {H : ℝ} (hH : 0 ≤ H) : srcD H = D ⌊2 * H⌋₊ := by
  rw [D_eq_modes, srcD]
  congr 1
  ext I
  simp only [Set.mem_setOf_eq]
  rw [Nat.le_floor_iff (by positivity)]
  have : ((∑ i ∈ I, (2 * i + 1) : ℕ) : ℝ) = 2 * ∑ i ∈ I, ((i : ℝ) + 1 / 2) := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  constructor <;> intro h <;> linarith

theorem one_le_D (K : ℕ) : 1 ≤ D K := by
  rw [D_eq_stateCount (N := K) K (by omega), stateCount, Nat.one_le_iff_ne_zero, Ne, card_eq_zero,
    ← Ne, ← nonempty_iff_ne_empty]
  exact ⟨∅, by simp [e2]⟩

/-! ## 母関数の評価 (Z1) -/

/-- `g(x) = ln(1 + e^{-x})`。 -/
noncomputable def g (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

theorem g_pos (x : ℝ) : 0 < g x := Real.log_pos (by linarith [Real.exp_pos (-x)])

theorem g_antitone : Antitone g := fun x y h => by
  unfold g
  apply Real.log_le_log (by positivity)
  gcongr

theorem g_continuous : Continuous g := by
  unfold g
  exact Continuous.log (by fun_prop) fun x => by positivity

theorem g_le_exp (x : ℝ) : g x ≤ Real.exp (-x) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  unfold g; linarith

theorem g_le_log_two {x : ℝ} (hx : 0 ≤ x) : g x ≤ Real.log 2 := by
  have h := g_antitone hx
  have h0 : g 0 = Real.log 2 := by simp [g]; norm_num
  rwa [h0] at h

theorem g_integrableOn : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_neg_Ioi 0)
    g_continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (g_pos x).le]
  exact g_le_exp x

/-- `A = ½ ∫₀^∞ ln(1+e^{-x}) dx`（原典の `A` の半分。値は求めない）。 -/
noncomputable def A : ℝ := (∫ x in Set.Ioi (0 : ℝ), g x) / 2

theorem A_pos : 0 < A := by
  have : 0 < ∫ x in Set.Ioi (0 : ℝ), g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (g_pos x).le) g_integrableOn]
    have : Function.support g = Set.univ := by
      ext x; simp [(g_pos x).ne']
    rw [this, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  unfold A; linarith

/-- モード `< n` の母関数の対数 `Σ_{i<n} ln(1 + e^{-l(2i+1)})`。 -/
noncomputable def zeta (n : ℕ) (l : ℝ) : ℝ := ∑ i ∈ range n, g (l * (2 * (i : ℝ) + 1))

theorem shifted_antitone {l : ℝ} (hl : 0 < l) : Antitone fun t : ℝ => g (l * (2 * t + 1)) :=
  fun a b h => g_antitone (by gcongr)

theorem shifted_integral {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∫ t in (0 : ℝ)..0 + n, g (l * (2 * t + 1)) =
      (2 * l)⁻¹ * ∫ x in l..2 * l * n + l, g x := by
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := (n : ℝ)) g
    (show (2 * l) ≠ 0 by positivity) l
  rw [mul_zero, zero_add, smul_eq_mul] at h
  rw [← h, zero_add]
  congr 1
  ext t
  congr 1
  ring

/-- (Z1) の上側。打ち切り `n` に依らない。 -/
theorem zeta_le (n : ℕ) {l : ℝ} (hl : 0 < l) : zeta n l ≤ A / l + Real.log 2 := by
  have h1 : zeta n l ≤ zeta (n + 1) l := by
    unfold zeta; rw [sum_range_succ]; linarith [g_pos (l * (2 * (n : ℝ) + 1))]
  have h2 : zeta (n + 1) l ≤ (∫ t in (0 : ℝ)..0 + n, g (l * (2 * t + 1))) + Real.log 2 := by
    unfold zeta
    rw [sum_range_succ']
    have := ((shifted_antitone hl).antitoneOn (Set.Icc (0 : ℝ) (0 + n))).sum_le_integral
    simp only [zero_add] at this
    have h0 : g (l * (2 * ((0 : ℕ) : ℝ) + 1)) ≤ Real.log 2 := g_le_log_two (by positivity)
    simp only [zero_add]
    linarith
  have h3 : ∫ x in l..2 * l * n + l, g x ≤ ∫ x in Set.Ioi (0 : ℝ), g x := by
    rw [intervalIntegral.integral_of_le (by nlinarith [mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) n)])]
    exact setIntegral_mono_set g_integrableOn (ae_of_all _ fun x => (g_pos x).le)
      (Filter.Eventually.of_forall fun x hx => lt_trans hl hx.1)
  rw [shifted_integral hl] at h2
  have h4 : (2 * l)⁻¹ * ∫ x in l..2 * l * n + l, g x ≤ A / l := by
    calc _ ≤ (2 * l)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x := by gcongr
      _ = A / l := by unfold A; field_simp
  linarith

/-- 有限の打ち切りでの (Z1) の下側（積分の区間つき）。 -/
theorem le_zeta (n : ℕ) {l : ℝ} (hl : 0 < l) :
    (2 * l)⁻¹ * (∫ x in (0 : ℝ)..2 * l * n + l, g x) - Real.log 2 / 2 ≤ zeta n l := by
  have h1 := ((shifted_antitone hl).antitoneOn (Set.Icc (0 : ℝ) (0 + n))).integral_le_sum
  rw [shifted_integral hl] at h1
  simp only [zero_add] at h1
  have h2 : ∫ x in (0 : ℝ)..l, g x ≤ l * Real.log 2 := by
    have := intervalIntegral.integral_mono_on hl.le (g_continuous.intervalIntegrable 0 l)
      (intervalIntegrable_const (μ := volume) (c := Real.log 2)) (fun x hx => g_le_log_two hx.1)
    simpa using this
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (g_continuous.intervalIntegrable (μ := volume) 0 l)
    (g_continuous.intervalIntegrable (μ := volume) l (2 * l * n + l))
  rw [← h3, mul_add]
  have h4 : (2 * l)⁻¹ * ∫ x in (0 : ℝ)..l, g x ≤ Real.log 2 / 2 := by
    calc _ ≤ (2 * l)⁻¹ * (l * Real.log 2) := by gcongr
      _ = Real.log 2 / 2 := by field_simp
  unfold zeta
  linarith

theorem tendsto_lower {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => (2 * l)⁻¹ * (∫ x in (0 : ℝ)..2 * l * n + l, g x) - Real.log 2 / 2) atTop
      (𝓝 (A / l - Real.log 2 / 2)) := by
  have hb : Tendsto (fun n : ℕ => 2 * l * (n : ℝ) + l) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have h := ((intervalIntegral_tendsto_integral_Ioi 0 g_integrableOn hb).const_mul
    (2 * l)⁻¹).sub_const (Real.log 2 / 2)
  have e : (2 * l)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x = A / l := by unfold A; field_simp
  rwa [e] at h

/-- 打ち切り `n` が大きければ (Z1) の下側が成り立つ。 -/
theorem eventually_le_zeta {l : ℝ} (hl : 0 < l) :
    ∀ᶠ n in atTop, A / l - Real.log 2 ≤ zeta n l := by
  have hlog := Real.log_pos (one_lt_two (α := ℝ))
  filter_upwards [(tendsto_lower hl).eventually (lt_mem_nhds
    (show A / l - Real.log 2 < A / l - Real.log 2 / 2 by linarith))] with n hn
  exact hn.le.trans (le_zeta n hl)

theorem summable_g {l : ℝ} (hl : 0 < l) : Summable fun i : ℕ => g (l * (2 * (i : ℝ) + 1)) :=
  summable_of_sum_range_le (fun _ => (g_pos _).le) (fun n => zeta_le n hl)

/-- 母関数 `𝒵(l) = ∏_{i≥0} (1 + e^{-l(2i+1)})`（原典 147 行の `𝒵(2l)`）。 -/
noncomputable def Z (l : ℝ) : ℝ := ∏' i : ℕ, (1 + Real.exp (-(l * (2 * (i : ℝ) + 1))))

theorem log_Z {l : ℝ} (hl : 0 < l) :
    Real.log (Z l) = ∑' i : ℕ, g (l * (2 * (i : ℝ) + 1)) := by
  rw [Z, ← Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl), Real.log_exp]
  rfl

/-- 母関数は状態の和：`𝒵(l) = Σ_I e^{-l Σ_{i∈I}(2i+1)}`（`I` は `ℕ` の有限部分集合の全体）。 -/
theorem Z_eq_tsum {l : ℝ} (hl : 0 < l) :
    Z l = ∑' I : Finset ℕ, Real.exp (-(l * ∑ i ∈ I, (2 * (i : ℝ) + 1))) := by
  have hs : Summable fun i : ℕ => Real.exp (-(l * (2 * (i : ℝ) + 1))) := by
    have h := (Real.summable_exp_nat_mul_iff (a := -(2 * l))).2 (by linarith)
    refine (h.mul_left (Real.exp (-l))).congr fun i => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hp := summable_finsetProd_of_summable_nonneg (fun i => (Real.exp_pos _).le) hs
  rw [Z, tprod_one_add hp]
  refine tsum_congr fun I => ?_
  rw [← Real.exp_sum, sum_neg_distrib, mul_sum]

/-- **(Z1)** `|ln 𝒵(l) − A/l| ≤ ln 2`（すべての `l > 0`）。 -/
theorem abs_log_Z_sub_le {l : ℝ} (hl : 0 < l) : |Real.log (Z l) - A / l| ≤ Real.log 2 := by
  have hlog := Real.log_pos (one_lt_two (α := ℝ))
  have ht : Tendsto (fun n => zeta n l) atTop (𝓝 (Real.log (Z l))) := by
    rw [log_Z hl]; exact (summable_g hl).hasSum.tendsto_sum_nat
  have h1 := le_of_tendsto' ht fun n => zeta_le n hl
  have h2 := ge_of_tendsto ht (eventually_le_zeta hl)
  rw [abs_le]; constructor <;> linarith

/-! ## 有限の打ち切りでの状態の和 -/

/-- `Σ_{S ⊆ Fin N} e^{-l e2(S)} = e^{zeta N l}`。 -/
theorem sum_states (l : ℝ) :
    ∑ S : Finset (Fin N), Real.exp (-(l * (e2 S : ℝ))) = Real.exp (zeta N l) := by
  have hcast : ∀ S : Finset (Fin N), ((e2 S : ℤ) : ℝ) = ∑ i ∈ S, (2 * ((i : ℕ) : ℝ) + 1) := by
    intro S; simp [e2]
  have h : Real.exp (zeta N l) = ∏ i : Fin N, (1 + Real.exp (-(l * (2 * ((i : ℕ) : ℝ) + 1)))) := by
    rw [zeta, Real.exp_sum,
      ← Fin.prod_univ_eq_prod_range (fun i => Real.exp (g (l * (2 * (i : ℝ) + 1)))) N]
    exact prod_congr rfl fun i _ => by rw [g, Real.exp_log (by positivity)]
  rw [h, Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hcast, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- `D(K) ≤ e^{lK} 𝒵(l)`（原典 159 行の形そのまま）。 -/
theorem D_le_exp_mul_Z (K : ℕ) {l : ℝ} (hl : 0 < l) : (D K : ℝ) ≤ Real.exp (l * K) * Z l := by
  have hZ : Real.exp (∑' i : ℕ, g (l * (2 * (i : ℝ) + 1))) = Z l :=
    Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl)
  rw [← hZ, ← Real.exp_add]
  rw [D_eq_stateCount (N := K) K (by omega)]
  calc (stateCount (N := K) K : ℝ)
      = ∑ S ∈ univ.filter (fun S : Finset (Fin K) => e2 S ≤ K), (1 : ℝ) := by simp [stateCount]
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin K) => e2 S ≤ K),
          Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hS' : (e2 S : ℝ) ≤ K := by exact_mod_cast (mem_filter.1 hS).2
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
    _ ≤ ∑ S : Finset (Fin K), Real.exp (l * K) * Real.exp (-(l * (e2 S : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => by positivity
    _ = Real.exp (l * K + zeta K l) := by rw [← mul_sum, sum_states, Real.exp_add]
    _ ≤ _ := by
        gcongr
        exact (summable_g hl).sum_le_tsum _ fun i _ => (g_pos _).le

/-- (Z2)：`D(K) ≤ e^{lK + A/l + ln 2}`。 -/
theorem D_le_exp (K : ℕ) {l : ℝ} (hl : 0 < l) :
    (D K : ℝ) ≤ Real.exp (l * K + (A / l + Real.log 2)) := by
  have hZ : 0 < Z l := by
    rw [Z, ← Real.rexp_tsum_eq_tprod (fun i => by positivity) (summable_g hl)]
    exact Real.exp_pos _
  refine (D_le_exp_mul_Z K hl).trans ?_
  rw [Real.exp_add]
  gcongr
  rw [← Real.log_le_iff_le_exp hZ]
  linarith [(abs_le.1 (abs_log_Z_sub_le hl)).2]

/-- 3 つの傾き `l, l/(1-η), l/(1+η)` による分割（低い側・高い側・窓）。
`h₀ = (1-η)² A/l²`、`K = (1+η)² A/l²`。 -/
theorem three_tilts (K : ℕ) (hN : K ≤ 2 * N) {l h₀ m₁ m₂ : ℝ} (hl : 0 < l) (h1 : l ≤ m₁)
    (h2 : m₂ ≤ l) :
    Real.exp (zeta N l) ≤ Real.exp ((m₁ - l) * h₀ + zeta N m₁) +
      Real.exp (-((l - m₂) * K) + zeta N m₂) + Real.exp (-(l * h₀)) * D K := by
  have hD : (D K : ℝ) = ∑ S : Finset (Fin N), if e2 S ≤ K then (1 : ℝ) else 0 := by
    rw [D_eq_stateCount (N := N) K hN, stateCount]; simp
  rw [hD, Real.exp_add, Real.exp_add, ← sum_states, ← sum_states, ← sum_states, mul_sum, mul_sum,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  have p1 := Real.exp_pos ((m₁ - l) * h₀ + -(m₁ * (e2 S : ℝ)))
  have p2 := Real.exp_pos (-((l - m₂) * K) + -(m₂ * (e2 S : ℝ)))
  have p3 := Real.exp_pos (-(l * h₀))
  by_cases hK : e2 S ≤ K
  · rw [if_pos hK, mul_one]
    by_cases h0 : (e2 S : ℝ) ≤ h₀
    · have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp ((m₁ - l) * h₀ + -(m₁ * (e2 S : ℝ))) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    · have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp (-(l * h₀)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
  · rw [if_neg hK, mul_zero]
    have hK' : (K : ℝ) ≤ e2 S := by exact_mod_cast (not_le.1 hK).le
    have : Real.exp (-(l * (e2 S : ℝ))) ≤ Real.exp (-((l - m₂) * K) + -(m₂ * (e2 S : ℝ))) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith

/-- (Z3)：`l² K = (1+η)² A` で `η² A/l ≥ 4 ln 2` なら
`ln D(K) ≥ (1 + (1-η)²) A/l − 2 ln 2`。 -/
theorem log_D_ge (K : ℕ) {l η : ℝ} (hl : 0 < l) (h0 : 0 < η) (h1 : η < 1)
    (hK : l * K = (1 + η) ^ 2 * (A / l)) (hbig : 4 * Real.log 2 ≤ η ^ 2 * (A / l)) :
    (1 + (1 - η) ^ 2) * (A / l) - 2 * Real.log 2 ≤ Real.log (D K) := by
  have hη : 0 < 1 - η := by linarith
  have hη' : 0 < 1 + η := by linarith
  obtain ⟨N, hzN, hKN⟩ := ((eventually_le_zeta hl).and (eventually_ge_atTop K)).exists
  set X := A / l with hX
  have hm₁ : 0 < l / (1 - η) := by positivity
  have hm₂ : 0 < l / (1 + η) := by positivity
  have h3 := three_tilts (N := N) K (by omega) (h₀ := (1 - η) ^ 2 * X / l) (m₁ := l / (1 - η))
    (m₂ := l / (1 + η)) hl ((le_div_iff₀ hη).2 (by nlinarith)) ((div_le_iff₀ hη').2 (by nlinarith))
  have hz₁ : zeta N (l / (1 - η)) ≤ (1 - η) * X + Real.log 2 := by
    have := zeta_le N hm₁
    have e : A / (l / (1 - η)) = (1 - η) * X := by rw [hX]; field_simp
    rwa [e] at this
  have hz₂ : zeta N (l / (1 + η)) ≤ (1 + η) * X + Real.log 2 := by
    have := zeta_le N hm₂
    have e : A / (l / (1 + η)) = (1 + η) * X := by rw [hX]; field_simp
    rwa [e] at this
  have e1 : (l / (1 - η) - l) * ((1 - η) ^ 2 * X / l) = η * (1 - η) * X := by
    field_simp; ring
  have e2' : (l - l / (1 + η)) * K = η * (1 + η) * X := by
    have : (l - l / (1 + η)) * K = η / (1 + η) * (l * K) := by field_simp; ring
    rw [this, hK]; field_simp
  have e3 : l * ((1 - η) ^ 2 * X / l) = (1 - η) ^ 2 * X := by field_simp
  rw [e1, e2', e3] at h3
  have hlog4 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log two_pos]; norm_num
  have hlog2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  -- 低い側・高い側はそれぞれ全体の 1/4 以下
  have q1 : Real.exp (η * (1 - η) * X + zeta N (l / (1 - η))) ≤
      1 / 4 * Real.exp (X - Real.log 2) := by
    rw [← hlog4, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have q2 : Real.exp (-(η * (1 + η) * X) + zeta N (l / (1 + η))) ≤
      1 / 4 * Real.exp (X - Real.log 2) := by
    rw [← hlog4, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have q3 : Real.exp (X - Real.log 2) ≤ Real.exp (zeta N l) := Real.exp_le_exp.2 hzN
  have q4 : Real.exp (X - Real.log 2) * Real.exp (-Real.log 2) ≤
      Real.exp (-((1 - η) ^ 2 * X)) * D K := by rw [hlog2]; linarith
  have hDpos : (0 : ℝ) < D K := by exact_mod_cast one_le_D K
  have q5 := Real.log_le_log (by positivity) q4
  rw [← Real.exp_add, Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hDpos.ne', Real.log_exp] at q5
  linarith

/-! ## 両側の評価と極限 -/

/-- 上界：`ln D(K) ≤ 2√A √K + ln 2`（`K ≥ 1`）。 -/
theorem log_D_le_sqrt (K : ℕ) (hK : 1 ≤ K) :
    Real.log (D K) ≤ 2 * Real.sqrt A * Real.sqrt K + Real.log 2 := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  have hr2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt A_pos.le
  have hs2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
  have h := Real.log_le_log (by exact_mod_cast one_le_D K)
    (D_le_exp K (show 0 < Real.sqrt A / Real.sqrt K by positivity))
  rw [Real.log_exp] at h
  have e1 : Real.sqrt A / Real.sqrt K * K = Real.sqrt A * Real.sqrt K := by
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc, hs2]
  have e2' : A / (Real.sqrt A / Real.sqrt K) = Real.sqrt A * Real.sqrt K := by
    rw [div_div_eq_mul_div, div_eq_iff hr.ne']
    nlinarith
  rw [e1, e2'] at h
  linarith

/-- 下界：`0 < η < 1` と `η² √A √K ≥ 4(1+η) ln 2` で
`ln D(K) ≥ (2 − 4η) √A √K − 2 ln 2`。 -/
theorem log_D_ge_sqrt (K : ℕ) (hK : 1 ≤ K) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (hbig : 4 * (1 + η) * Real.log 2 ≤ η ^ 2 * (Real.sqrt A * Real.sqrt K)) :
    (2 - 4 * η) * (Real.sqrt A * Real.sqrt K) - 2 * Real.log 2 ≤ Real.log (D K) := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
  have hr2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt A_pos.le
  have hs2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
  have hη' : 0 < 1 + η := by linarith
  set r := Real.sqrt A
  set s := Real.sqrt K
  have hl : 0 < (1 + η) * r / s := by positivity
  have eX : A / ((1 + η) * r / s) = r * s / (1 + η) := by
    rw [← hr2]; field_simp
  have h := log_D_ge K hl h0 h1 (by rw [eX, ← hs2]; field_simp)
    (by rw [eX, ← mul_div_assoc, le_div_iff₀ hη']; linarith)
  rw [eX] at h
  have : (2 - 4 * η) * (r * s) ≤ (1 + (1 - η) ^ 2) * (r * s / (1 + η)) := by
    rw [← mul_div_assoc, le_div_iff₀ hη']
    nlinarith [mul_pos hr hs, mul_nonneg (sq_nonneg η) (mul_pos hr hs).le]
  linarith

theorem tendsto_sqrt_natCast : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- **極限の形**：`ln D(K) / √K → 2√A`。 -/
theorem tendsto_log_D :
    Tendsto (fun K : ℕ => Real.log (D K) / Real.sqrt K) atTop (𝓝 (2 * Real.sqrt A)) := by
  have hr : 0 < Real.sqrt A := Real.sqrt_pos.2 A_pos
  have hinv : ∀ C : ℝ, Tendsto (fun K : ℕ => C / Real.sqrt K) atTop (𝓝 0) := fun C =>
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- 下側：`η` を小さく取る
    obtain ⟨η, h0, h1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ a < (2 - 4 * η) * Real.sqrt A := by
      refine ⟨min (1 / 2) ((2 * Real.sqrt A - a) / (8 * Real.sqrt A)), ?_, ?_, ?_⟩
      · exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      · exact (min_le_left _ _).trans_lt (by norm_num)
      · have h := min_le_right (1 / 2 : ℝ) ((2 * Real.sqrt A - a) / (8 * Real.sqrt A))
        rw [le_div_iff₀ (by positivity)] at h
        nlinarith
    have ht : Tendsto (fun K : ℕ => (2 - 4 * η) * Real.sqrt A - 2 * Real.log 2 / Real.sqrt K) atTop
        (𝓝 ((2 - 4 * η) * Real.sqrt A)) := by
      simpa using tendsto_const_nhds.sub (hinv (2 * Real.log 2))
    filter_upwards [ht.eventually (lt_mem_nhds hη), eventually_ge_atTop 1,
      (tendsto_sqrt_natCast.const_mul_atTop (show 0 < η ^ 2 * Real.sqrt A by positivity)).eventually
        (eventually_ge_atTop (4 * (1 + η) * Real.log 2))] with K h2 hK h3
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
    refine h2.trans_le ?_
    rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    have := log_D_ge_sqrt K hK h0 h1 (by linarith)
    linarith
  · have ht : Tendsto (fun K : ℕ => 2 * Real.sqrt A + Real.log 2 / Real.sqrt K) atTop
        (𝓝 (2 * Real.sqrt A)) := by
      simpa using tendsto_const_nhds.add (hinv (Real.log 2))
    filter_upwards [ht.eventually (gt_mem_nhds ha), eventually_ge_atTop 1] with K h2 hK
    have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK)
    refine lt_of_le_of_lt ?_ h2
    rw [div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
    exact log_D_le_sqrt K hK

/-- **目標 1**：`ln D(K) / √K` は正の極限を持つ。 -/
theorem exists_limit : ∃ c > 0, Tendsto (fun K : ℕ => Real.log (D K) / Real.sqrt K) atTop (𝓝 c) :=
  ⟨2 * Real.sqrt A, by have := Real.sqrt_pos.2 A_pos; positivity, tendsto_log_D⟩

/-- 打ち切り `N(K)` つきの版：`K ≤ 2 N(K)` なら有限の状態数 `stateCount` でも同じ極限。 -/
theorem tendsto_log_stateCount (N : ℕ → ℕ) (hN : ∀ K, K ≤ 2 * N K) :
    Tendsto (fun K : ℕ => Real.log (stateCount (N := N K) K) / Real.sqrt K) atTop
      (𝓝 (2 * Real.sqrt A)) :=
  tendsto_log_D.congr fun K => by rw [D_eq_stateCount (N := N K) K (hN K)]

/-! ## 原典の形（168–174 行） -/

/-- 原典の定数 `c = 2√A_原典 / ln 2`（168 行）。ここの `A` は原典の半分なので `2√(2A) / ln 2`。 -/
noncomputable def c : ℝ := 2 * Real.sqrt (2 * A) / Real.log 2

theorem c_pos : 0 < c := by
  have := Real.sqrt_pos.2 (show 0 < 2 * A by linarith [A_pos])
  have := Real.log_pos (one_lt_two (α := ℝ))
  unfold c; positivity

/-- `c` は原典の式そのまま：`c = 2 √(∫₀^∞ ln(1+e^{-x}) dx) / ln 2`。 -/
theorem c_eq : c = 2 * Real.sqrt (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x))) /
    Real.log 2 := by
  have : 2 * A = ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x)) := by
    unfold A; rw [mul_div_cancel₀ _ (two_ne_zero)]; rfl
  rw [c, this]

/-- 原典 168 行：`log₂ D(H) ∼ c √H`（`H` は実数のまま `→ ∞`）。 -/
theorem tendsto_logb_srcD :
    Tendsto (fun H : ℝ => Real.logb 2 (srcD H) / Real.sqrt H) atTop (𝓝 c) := by
  have hfl : Tendsto (fun H : ℝ => ⌊2 * H⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have h1 := tendsto_log_D.comp hfl
  have h2 : Tendsto (fun H : ℝ => Real.sqrt ((⌊2 * H⌋₊ : ℝ) / H)) atTop (𝓝 (Real.sqrt 2)) :=
    (Real.continuous_sqrt.tendsto 2).comp (tendsto_nat_floor_mul_div_atTop (by norm_num))
  have h3 := (h1.mul h2).div_const (Real.log 2)
  have e : 2 * Real.sqrt A * Real.sqrt 2 / Real.log 2 = c := by
    rw [c, Real.sqrt_mul (by norm_num)]; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hf : 0 < (⌊2 * H⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_pos.2 (by linarith)
  have hs := Real.sqrt_pos.2 hf
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.2 (by linarith)
  simp only [Function.comp]
  rw [srcD_eq (by linarith), Real.logb, Real.sqrt_div hf.le]
  field_simp

/-- 同じことを `o(√H)` で：`log₂ D(H) − c√H = o(√H)`。 -/
theorem logb_srcD_isLittleO :
    (fun H : ℝ => Real.logb 2 (srcD H) - c * Real.sqrt H) =o[atTop] fun H : ℝ => Real.sqrt H := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with H hH h
    exact absurd h (Real.sqrt_pos.2 hH).ne')]
  have h := tendsto_logb_srcD.sub_const c
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  have := Real.sqrt_pos.2 hH
  field_simp

/-- エネルギーの上界が `x_n / n² → a > 0` なら `log₂ D(x_n) / n → c √a`。 -/
theorem tendsto_logb_srcD_of_sq {x : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : Tendsto (fun n : ℕ => x n / (n : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => Real.logb 2 (srcD (x n)) / n) atTop (𝓝 (c * Real.sqrt a)) := by
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hxt : Tendsto x atTop atTop := by
    refine (hx.pos_mul_atTop ha hsq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  refine ((tendsto_logb_srcD.comp hxt).mul ((Real.continuous_sqrt.tendsto a).comp hx)).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hxt.eventually (eventually_gt_atTop 0)] with n hn hxn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.sqrt_pos.2 hxn
  simp only [Function.comp]
  rw [Real.sqrt_div hxn.le, Real.sqrt_sq hn'.le]
  field_simp

/-- `D(x_n) − 1`（空でない状態の個数。原典 172 行の `d_X`）でも同じ極限。 -/
theorem tendsto_logb_srcD_sub_one {x : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun n : ℕ => Real.logb 2 (srcD (x n)) / n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => Real.logb 2 ((srcD (x n) : ℝ) - 1) / n) atTop (𝓝 b) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlow := h.sub hinv
  rw [sub_zero] at hlow
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (2 : ℝ) ≤ srcD (x n) := by
    filter_upwards [eventually_gt_atTop 0, hlow.eventually (lt_mem_nhds hb)] with n hn h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨hn, ?_⟩
    rw [← sub_div, lt_div_iff₀ hn', zero_mul, sub_pos] at h1
    by_contra hlt
    have hlt' : srcD (x n) < 2 := by exact_mod_cast not_le.1 hlt
    interval_cases hd : srcD (x n) <;> norm_num at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h ?_ ?_
  · filter_upwards [hev] with n ⟨hn, h2⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← sub_div]
    gcongr
    have : Real.logb 2 ((srcD (x n) : ℝ) / 2) ≤ Real.logb 2 ((srcD (x n) : ℝ) - 1) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    rwa [Real.logb_div (by linarith) two_ne_zero, Real.logb_self_eq_one one_lt_two] at this
  · filter_upwards [hev] with n ⟨hn, h2⟩
    gcongr
    · exact one_lt_two
    · linarith
    · linarith

/-- **原典の最後のパラメータ選び**（170–174 行）。`H = (nt/c)²`、`E = (nu/c)²`、`s = ⌊δn²/c²⌋` と
置くと、`log₂ d_X / n → t`（`d_X = D(H) − 1`）、`log₂ d_Y / n → u`（`d_Y = D(E)`）、
`log₂ D(E+H±s) / n → √(t²+u²±δ)`。
限定：`t, u > 0`、`|δ| < t² + u²`（2 つのずらしたエネルギーが `n → ∞` で正になる条件、原典 171 行）。
原典の `poly(H+1)` の因子はここに含めていない。 -/
theorem source_parameters {t u δ : ℝ} (ht : 0 < t) (hu : 0 < u) (hδ : |δ| < t ^ 2 + u ^ 2) :
    Tendsto (fun n : ℕ => Real.logb 2 ((srcD ((n * t / c) ^ 2) : ℝ) - 1) / n) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (srcD ((n * u / c) ^ 2)) / n) atTop (𝓝 u) ∧
    Tendsto (fun n : ℕ => Real.logb 2
      (srcD ((n * u / c) ^ 2 + (n * t / c) ^ 2 + ⌊δ * n ^ 2 / c ^ 2⌋)) / n) atTop
      (𝓝 (Real.sqrt (t ^ 2 + u ^ 2 + δ))) ∧
    Tendsto (fun n : ℕ => Real.logb 2
      (srcD ((n * u / c) ^ 2 + (n * t / c) ^ 2 - ⌊δ * n ^ 2 / c ^ 2⌋)) / n) atTop
      (𝓝 (Real.sqrt (t ^ 2 + u ^ 2 - δ))) := by
  have hc := c_pos
  obtain ⟨hδ1, hδ2⟩ := abs_lt.1 hδ
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hone : ∀ v : ℝ, Tendsto (fun n : ℕ => ((n : ℝ) * v / c) ^ 2 / (n : ℝ) ^ 2) atTop
      (𝓝 (v ^ 2 / c ^ 2)) := fun v => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hs : Tendsto (fun n : ℕ => ((⌊δ * (n : ℝ) ^ 2 / c ^ 2⌋ : ℤ) : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (δ / c ^ 2)) := by
    have hlow : Tendsto (fun n : ℕ => δ / c ^ 2 - 1 / (n : ℝ) ^ 2) atTop (𝓝 (δ / c ^ 2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hsq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      have := Int.sub_one_lt_floor (δ * (n : ℝ) ^ 2 / c ^ 2)
      have e : δ / c ^ 2 * (n : ℝ) ^ 2 = δ * (n : ℝ) ^ 2 / c ^ 2 := by ring
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      have := Int.floor_le (δ * (n : ℝ) ^ 2 / c ^ 2)
      have e : δ / c ^ 2 * (n : ℝ) ^ 2 = δ * (n : ℝ) ^ 2 / c ^ 2 := by ring
      linarith
  have hval : ∀ v : ℝ, c * Real.sqrt (v / c ^ 2) = Real.sqrt v := fun v => by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc.le]; field_simp
  have one : ∀ v : ℝ, 0 < v →
      Tendsto (fun n : ℕ => Real.logb 2 (srcD ((n * v / c) ^ 2)) / n) atTop (𝓝 v) := fun v hv => by
    have := tendsto_logb_srcD_of_sq (by positivity) (hone v)
    rwa [hval, Real.sqrt_sq hv.le] at this
  refine ⟨tendsto_logb_srcD_sub_one ht (one t ht), one u hu, ?_, ?_⟩
  · rw [← hval (t ^ 2 + u ^ 2 + δ)]
    refine tendsto_logb_srcD_of_sq (div_pos (by linarith) (by positivity)) ?_
    have := ((hone u).add (hone t)).add hs
    refine (this.congr fun n => by ring).trans (le_of_eq ?_)
    congr 1; ring
  · rw [← hval (t ^ 2 + u ^ 2 - δ)]
    refine tendsto_logb_srcD_of_sq (div_pos (by linarith) (by positivity)) ?_
    have := ((hone u).add (hone t)).sub hs
    refine (this.congr fun n => by ring).trans (le_of_eq ?_)
    congr 1; ring

end SCL

/-! ## 写し（元：TensorCrossing.lean の L895–L905、L1061–L1074、L1207–L1224。定義は一字も変えない） -/

section CopyTensorCrossing
open Finset Filter Topology
variable {K : Type*} [Field K]

variable (K) in
/-- 交差の分解（原典 Theorem "Shifted crossing" の等式 `E_{X+X-}(a) ⊗ E_{Y+Y-}(b) = TP + TM` を、
添字 `(I, I', α, α') ↔ (X+, X-, Y+, Y-)` の成分で書いたもの）。
`TP = Σ_{k<rP} UP[(I,α),k] VP[(I',α'),k]` は切断 `X+Y+ | X-Y-` に沿った大きさ `rP` の分解、
`TM = Σ_{k<rM} UM[(I,α'),k] VM[(I',α),k]` は切断 `X+Y- | X-Y+` に沿った大きさ `rM` の分解。
テンソルだけの主張で、当事者の集合も spectral point も出てこない。 -/
def CrossDecomp (a b rP rM : ℕ) : Prop :=
  ∃ UP VP UM VM : ℕ → ℕ → ℕ → K, ∀ I I' α α' : ℕ, I < a → I' < a → α < b → α' < b →
    (if I = I' ∧ α = α' then (1 : K) else 0) =
      ∑ k ∈ range rP, UP I α k * VP I' α' k + ∑ k ∈ range rM, UM I α' k * VM I' α k


variable (K) in
/-- 1 つの `(t, u, δ)` での「ずらした交差」（原典 Theorem "Shifted crossing" の主張を、規模
`Λ_n` の代わりに `n`、階数の代わりに明示の分解で書いたもの）：局所次元 `a n, b n` と切断の大きさ
`r₊ n, r₋ n` の列があって、各 `n` で交差の分解 `CrossDecomp` があり、
`log₂ a n / n → t`、`log₂ b n / n → u`、どの `ε > 0` でも十分大きい `n` で
`log₂ r₊ n ≤ n (√(t²+u²+δ) + ε)`、`log₂ r₋ n ≤ n (√(t²+u²-δ) + ε)`。
テンソルの族だけの主張で、spectral point は出てこない。 -/
def ShiftedAt (t u δ : ℝ) : Prop :=
  ∃ a b rP rM : ℕ → ℕ, (∀ n, 1 ≤ a n ∧ 1 ≤ b n ∧ 1 ≤ rP n ∧ 1 ≤ rM n) ∧
    (∀ n, CrossDecomp K (a n) (b n) (rP n) (rM n)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (a n) / n) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (b n) / n) atTop (𝓝 u) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.logb 2 (rP n) ≤ n * (√(t ^ 2 + u ^ 2 + δ) + ε)) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.logb 2 (rM n) ≤ n * (√(t ^ 2 + u ^ 2 - δ) + ε))

variable (K) in
/-- ずらした交差（全範囲 `-(t²+u²) < δ < t²+u²`）。
実体待ち：原典 Theorem "Shifted crossing" の構成（計画書 A4/A5/B1/B2 と C1–C4）が Lean で
証明されれば実体になる。この版の明示の分解の形（`CrossDecomp`）での構成が要る。 -/
def ShiftedCrossing : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ShiftedAt K t u δ

variable (K) in
/-- ずらした交差の中身のある範囲 `-2tu < δ < 2tu` だけの版。
実体待ち：`ShiftedCrossing` と同じ（原典 Theorem "Shifted crossing" の構成の Lean 化）。
`ShiftedCrossing K → ShiftedCrossingCore K` は `ShiftedCrossing.core`。 -/
def ShiftedCrossingCore : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(2 * t * u) < δ → δ < 2 * t * u → ShiftedAt K t u δ

theorem ShiftedCrossing.core (h : ShiftedCrossing K) : ShiftedCrossingCore K := by
  intro t u δ ht hu h1 h2
  have hS : 2 * t * u ≤ t ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (t - u)]
  exact h t u δ ht hu (by linarith) (by linarith)

end CopyTensorCrossing

/-! ## 新しい部分：有限の `H, E, s` での明示の分解（計画書 §2.5 の段 B1） -/

section FiniteDecomp
open Finset

/-- `e2 S = 2 Σ S + |S|`。 -/
theorem e2_eq_sum {N : ℕ} (S : Finset (Fin N)) :
    e2 S = 2 * ((∑ x ∈ S, (x : ℕ) : ℕ) : ℤ) + S.card := by
  unfold e2; push_cast; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

/-- 増加列（`modeList` を基数の証明 `rfl` で取ったもの）。 -/
def ml {M : ℕ} (S : Finset (Fin M)) : List ℕ :=
  modeList (⟨S, rfl⟩ : {K : Finset (Fin M) // K.card = S.card})

theorem modeList_eq_ml {M m : ℕ} (S : Finset (Fin M)) (h : S.card = m) :
    modeList (⟨S, h⟩ : {K : Finset (Fin M) // K.card = m}) = ml S := by subst h; rfl

theorem ml_length {M : ℕ} (S : Finset (Fin M)) : (ml S).length = S.card := modeList_length _

/-- `C` を制限する塊の添字（`crossC_restrict_isUnit` と同じ型）。 -/
abbrev Blk (m M : ℕ) (P : ℤ) := {J : {K : Finset (Fin M) // K.card = m} // e2 J.1 ≤ P}

/-- 制限した `C` を体 `K` へ写したもの。 -/
noncomputable def Cmat (K : Type*) [Field K] (m M : ℕ) (P : ℤ) : Matrix (Blk m M P) (Blk m M P) K :=
  ((crossC m M).submatrix Subtype.val Subtype.val).map (Int.cast : ℤ → K)

/-- 制限した `C` の逆（計画書 §2.5 の `C̃⁻¹`）。 -/
noncomputable def Cinv (K : Type*) [Field K] (m M : ℕ) (P : ℤ) : Matrix (Blk m M P) (Blk m M P) K :=
  (Cmat K m M P)⁻¹

/-- `C̃⁻¹ C̃ = 1`（どの体でも：制限した `crossC` は `ℤ` 上で可逆、`crossC_restrict_isUnit`）。 -/
theorem Cinv_mul {K : Type*} [Field K] (m M : ℕ) (P : ℤ) : Cinv K m M P * Cmat K m M P = 1 := by
  apply Matrix.nonsing_inv_mul
  have h := ((Matrix.isUnit_iff_isUnit_det _).mp (crossC_restrict_isUnit m M P)).map
    (Int.castRingHom K)
  rw [RingHom.map_det] at h
  exact h

/-- 二項係数つきの符号 `(-1)^t C(L, t)`。 -/
def cf (K : Type*) [Field K] (L t : ℕ) : K := (((-1 : ℤ) ^ t * (L.choose t : ℤ) : ℤ) : K)

theorem cf_eq_zero {K : Type*} [Field K] {L t : ℕ} (h : L < t) : cf K L t = 0 := by
  simp [cf, Nat.choose_eq_zero_of_lt h]

/-- 和 `Σ_{t ≤ L} (c_t X_t) Y_t` の成分を、`t < T0` と中間状態 `γ`（`e2 γ ≤ G`）の和に書き直す。 -/
theorem entry_sum_restrict {K : Type*} [Field K] {N : ℕ} (L T0 : ℕ) (hT : L + 1 ≤ T0) (c : ℕ → K)
    (X Y : ℕ → Matrix (Finset (Fin N)) (Finset (Fin N)) K) (G : ℤ) (α β : Finset (Fin N))
    (hY : ∀ t ≤ L, ∀ γ, Y t γ β ≠ 0 → e2 γ ≤ G) (hc : ∀ t, L < t → c t = 0) :
    (∑ t ∈ range (L + 1), (c t • X t) * Y t) α β =
      ∑ t : Fin T0, ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G}, c t * (X t α γ.1 * Y t γ.1 β) := by
  rw [Matrix.sum_apply, Fin.sum_univ_eq_sum_range
      (fun t => ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G}, c t * (X t α γ.1 * Y t γ.1 β)) T0,
    ← Finset.sum_subset (Finset.range_subset_range.mpr hT) (fun t _ ht => by
      rw [Finset.mem_range, not_lt] at ht
      rw [hc t (by omega)]; simp)]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [Matrix.mul_apply,
    ← Finset.sum_filter_of_ne (p := fun γ => e2 γ ≤ G)
      (fun γ _ hne => hY t (by omega) γ (right_ne_zero_of_mul hne)),
    Finset.sum_subtype (univ.filter fun γ : Finset (Fin N) => e2 γ ≤ G) (p := fun γ => e2 γ ≤ G)
      (fun γ => by simp)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- `T_+` の成分を `t < T0` と `e2 γ ≤ G` の和に書く。 -/
theorem TplusG_entry {K : Type*} [Field K] {N : ℕ} (i j : List ℕ) (L T0 : ℕ) (A B G : ℤ)
    (hT : L + 1 ≤ T0) (α β : Finset (Fin N))
    (hY : ∀ t ≤ L, ∀ γ, (Yg j (B - t) : Matrix _ _ K) γ β ≠ 0 → e2 γ ≤ G) :
    (TplusG i j L A B : Matrix _ _ K) α β =
      ∑ t : Fin T0, ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G},
        cf K L t * ((Yg i (A + t) : Matrix _ _ K) α γ.1 * (Yg j (B - t) : Matrix _ _ K) γ.1 β) :=
  entry_sum_restrict L T0 hT (cf K L) (fun t => Yg i (A + t)) (fun t => Yg j (B - t)) G α β hY
    (fun _ ht => cf_eq_zero ht)

/-- `T_-` の成分を `t < T0` と `e2 γ ≤ G` の和に書く。 -/
theorem TminusG_entry {K : Type*} [Field K] {N : ℕ} (i j : List ℕ) (L T0 : ℕ) (A B G : ℤ)
    (hT : L + 1 ≤ T0) (α β : Finset (Fin N))
    (hY : ∀ t ≤ L, ∀ γ, (Yg i (A + t) : Matrix _ _ K) γ β ≠ 0 → e2 γ ≤ G) :
    (TminusG i j L A B : Matrix _ _ K) α β =
      ∑ t : Fin T0, ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G},
        -(cf K L t * (-1 : K) ^ (i.length * j.length)) *
          ((Yg j (B - t) : Matrix _ _ K) α γ.1 * (Yg i (A + t) : Matrix _ _ K) γ.1 β) :=
  entry_sum_restrict L T0 hT (fun t => -(cf K L t * (-1 : K) ^ (i.length * j.length)))
    (fun t => Yg j (B - t)) (fun t => Yg i (A + t)) G α β hY
    (fun _ ht => by simp [cf_eq_zero ht])

/-- 3 重和の入れ替え。 -/
theorem sum_swap3 {K : Type*} [Field K] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (a : ι → K) (b : ι → κ → μ → K) (v : κ → μ → K) :
    ∑ k, ∑ l, (∑ i, a i * b i k l) * v k l = ∑ i, a i * ∑ k, ∑ l, b i k l * v k l := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc _ = ∑ k, ∑ i, ∑ l, a i * (b i k l * v k l) := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-! ### 添字の型への書き直し -/

/-- 有限型の添字で書いた分解を `ℕ` の添字へ移すための延長（範囲外は 0）。 -/
noncomputable def ext3 {K : Type*} [Field K] {X Y ι : Type*} {a b r : ℕ} (eX : Fin a ≃ X)
    (eY : Fin b ≃ Y) (eι : Fin r ≃ ι) (F : X → Y → ι → K) : ℕ → ℕ → ℕ → K := fun i j k =>
  if h : i < a ∧ j < b ∧ k < r then F (eX ⟨i, h.1⟩) (eY ⟨j, h.2.1⟩) (eι ⟨k, h.2.2⟩) else 0

theorem sum_ext3 {K : Type*} [Field K] {X Y ι : Type*} [Fintype ι] {a b r : ℕ} (eX : Fin a ≃ X)
    (eY : Fin b ≃ Y) (eι : Fin r ≃ ι) (F G : X → Y → ι → K) {i j i' j' : ℕ} (hi : i < a)
    (hj : j < b) (hi' : i' < a) (hj' : j' < b) :
    ∑ k ∈ range r, ext3 eX eY eι F i j k * ext3 eX eY eι G i' j' k =
      ∑ k : ι, F (eX ⟨i, hi⟩) (eY ⟨j, hj⟩) k * G (eX ⟨i', hi'⟩) (eY ⟨j', hj'⟩) k := by
  rw [Finset.sum_range, ← Equiv.sum_comp eι]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ext3, dif_pos (And.intro hi (And.intro hj k.2)), dif_pos (And.intro hi' (And.intro hj' k.2))]

/-- 有限型の添字で書いた分解から `CrossDecomp` を得る。 -/
theorem crossDecomp_of_fintype {K : Type*} [Field K] {X Y ιP ιM : Type*} [Fintype X] [Fintype Y]
    [Fintype ιP] [Fintype ιM] [DecidableEq X] [DecidableEq Y]
    (UP VP : X → Y → ιP → K) (UM VM : X → Y → ιM → K)
    (h : ∀ I I' α α', (if I = I' ∧ α = α' then (1 : K) else 0) =
      ∑ k, UP I α k * VP I' α' k + ∑ k, UM I α' k * VM I' α k) :
    CrossDecomp K (Fintype.card X) (Fintype.card Y) (Fintype.card ιP) (Fintype.card ιM) := by
  let eX := (Fintype.equivFin X).symm
  let eY := (Fintype.equivFin Y).symm
  let eP := (Fintype.equivFin ιP).symm
  let eM := (Fintype.equivFin ιM).symm
  refine ⟨ext3 eX eY eP UP, ext3 eX eY eP VP, ext3 eX eY eM UM, ext3 eX eY eM VM,
    fun I I' α α' hI hI' hα hα' => ?_⟩
  rw [sum_ext3 eX eY eP UP VP hI hα hI' hα', sum_ext3 eX eY eM UM VM hI hα' hI' hα,
    ← h (eX ⟨I, hI⟩) (eX ⟨I', hI'⟩) (eY ⟨α, hα⟩) (eY ⟨α', hα'⟩)]
  simp only [Equiv.apply_eq_iff_eq, Fin.mk.injEq]

/-- 分解の大きさは大きくしてよい（0 で埋める）。 -/
theorem CrossDecomp.mono {K : Type*} [Field K] {a b r r' R R' : ℕ} (hd : CrossDecomp K a b r r')
    (hr : r ≤ R) (hr' : r' ≤ R') : CrossDecomp K a b R R' := by
  obtain ⟨UP, VP, UM, VM, h⟩ := hd
  refine ⟨UP, fun i j k => if k < r then VP i j k else 0, UM, fun i j k => if k < r' then VM i j k else 0,
    fun I I' α α' hI hI' hα hα' => ?_⟩
  rw [h I I' α α' hI hI' hα hα']
  congr 1
  · rw [← Finset.sum_subset (Finset.range_subset_range.mpr hr)
      (f := fun k => UP I α k * (if k < r then VP I' α' k else 0))
      (fun k _ hk => by rw [Finset.mem_range] at hk; simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; simp [hk]
  · rw [← Finset.sum_subset (Finset.range_subset_range.mpr hr')
      (f := fun k => UM I α' k * (if k < r' then VM I' α k else 0))
      (fun k _ hk => by rw [Finset.mem_range] at hk; simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; simp [hk]

/-- `1 × 1` の自明な分解。 -/
theorem crossDecomp_one {K : Type*} [Field K] : CrossDecomp K 1 1 1 1 := by
  refine ⟨fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ _ => 0,
    fun I I' α α' hI hI' hα hα' => ?_⟩
  obtain rfl : I = 0 := by omega
  obtain rfl : I' = 0 := by omega
  obtain rfl : α = 0 := by omega
  obtain rfl : α' = 0 := by omega
  simp

/-! ### 段 B1 の分解（計画書 §2.5）

`M = P + Q`、`I` 側は `Fin (P+Q)` の空でない状態で `e2 ≤ P`、`α` 側は `Fin N` の状態で `e2 ≤ Q`。
中間の添字は `(m', σ', t, γ)`：`m'` は塊の大きさ、`σ' = Σ I'`、`t` は `T_±` の和の添字、
`γ` は中間状態（`T_+` では `e2 γ ≤ Q + P + 2s`、`T_-` では `e2 γ ≤ Q + P - 2s`）。 -/

/-- `I` 側の添字：モード `< P+Q` の空でない状態で `e2 ≤ P`。 -/
abbrev XIdx (P Q : ℕ) := {I : Finset (Fin (P + Q)) // I ≠ ∅ ∧ e2 I ≤ (P : ℤ)}

/-- `α` 側の添字：`e2 ≤ Q` の状態。 -/
abbrev YIdx (N Q : ℕ) := {α : Finset (Fin N) // e2 α ≤ (Q : ℤ)}

/-- 中間の添字 `((m', σ'), (t, γ))`。 -/
abbrev Mid (N P : ℕ) (G : ℤ) :=
  (Fin (P + 1) × Fin (P + 1)) × (Fin (P + 1) × {γ : Finset (Fin N) // e2 γ ≤ G})

/-- `L = ΣJ + σ + m - 1`。 -/
def Lv {M : ℕ} (J : Finset (Fin M)) (σ m : ℕ) : ℕ := (∑ x ∈ J, (x : ℕ)) + σ + m - 1

/-- `A = -s - σ - m`。 -/
def Av (s : ℤ) (σ m : ℕ) : ℤ := -s - σ - m

/-- `B = s + σ`。 -/
def Bv (s : ℤ) (σ : ℕ) : ℤ := s + σ

/-- `U₊[(I,α),(m',σ',t,γ)] = [|I| = m'] Σ_J C̃⁻¹_{IJ} (-1)^t C(L_J,t) Y_J[A+t]_{αγ}`。 -/
noncomputable def UPf (K : Type*) [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ) (I : XIdx P Q) (α : YIdx N Q)
    (k : Mid N P (Q + P + 2 * s)) : K :=
  if I.1.card = (k.1.1 : ℕ) then
    ∑ J : Blk I.1.card (P + Q) P, Cinv K I.1.card (P + Q) P ⟨⟨I.1, rfl⟩, I.2.2⟩ J *
      (cf K (Lv J.1.1 k.1.2 I.1.card) k.2.1 *
        (Yg (modeList J.1) (Av s k.1.2 I.1.card + (k.2.1 : ℕ)) : Matrix _ _ K) α.1 k.2.2.1)
  else 0

/-- `V₊[(I',α'),(m',σ',t,γ)] = [|I'| = m', ΣI' = σ'] Y_{I'}[B-t]_{γα'}`。 -/
noncomputable def VPf (K : Type*) [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ) (I' : XIdx P Q) (α' : YIdx N Q)
    (k : Mid N P (Q + P + 2 * s)) : K :=
  if I'.1.card = (k.1.1 : ℕ) ∧ (∑ x ∈ I'.1, (x : ℕ)) = (k.1.2 : ℕ) then
    (Yg (ml I'.1) (Bv s k.1.2 - (k.2.1 : ℕ)) : Matrix _ _ K) k.2.2.1 α'.1
  else 0

/-- `U₋[(I,α'),(m',σ',t,γ)] = [|I| = m'] Σ_J C̃⁻¹_{IJ} (-(-1)^t C(L_J,t) (-1)^{m m}) Y_J[A+t]_{γα'}`。 -/
noncomputable def UMf (K : Type*) [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ) (I : XIdx P Q) (α' : YIdx N Q)
    (k : Mid N P (Q + P - 2 * s)) : K :=
  if I.1.card = (k.1.1 : ℕ) then
    ∑ J : Blk I.1.card (P + Q) P, Cinv K I.1.card (P + Q) P ⟨⟨I.1, rfl⟩, I.2.2⟩ J *
      (-(cf K (Lv J.1.1 k.1.2 I.1.card) k.2.1 * (-1 : K) ^ (I.1.card * I.1.card)) *
        (Yg (modeList J.1) (Av s k.1.2 I.1.card + (k.2.1 : ℕ)) : Matrix _ _ K) k.2.2.1 α'.1)
  else 0

/-- `V₋[(I',α),(m',σ',t,γ)] = [|I'| = m', ΣI' = σ'] Y_{I'}[B-t]_{αγ}`。 -/
noncomputable def VMf (K : Type*) [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ) (I' : XIdx P Q) (α : YIdx N Q)
    (k : Mid N P (Q + P - 2 * s)) : K :=
  if I'.1.card = (k.1.1 : ℕ) ∧ (∑ x ∈ I'.1, (x : ℕ)) = (k.1.2 : ℕ) then
    (Yg (ml I'.1) (Bv s k.1.2 - (k.2.1 : ℕ)) : Matrix _ _ K) α.1 k.2.2.1
  else 0

/-- **段 B1 の恒等式（有限の `P, Q, s`、添字の型で）**：
`δ_{II'} δ_{αα'} = Σ_k U₊[(I,α),k] V₊[(I',α'),k] + Σ_k U₋[(I,α'),k] V₋[(I',α),k]`。
`C̃⁻¹ X = Id` を `X = T₊ + T₋` に分けて中間状態で書いたもの。 -/
theorem typed_decomp {K : Type*} [Field K] {N : ℕ} (P Q : ℕ) (s : ℤ)
    (hN : (P : ℤ) + 2 * P * (P + Q + 1) + |s| < N) (I I' : XIdx P Q) (α α' : YIdx N Q) :
    (if I = I' ∧ α = α' then (1 : K) else 0) =
      ∑ k, UPf K P Q s I α k * VPf K P Q s I' α' k +
        ∑ k, UMf K P Q s I α' k * VMf K P Q s I' α k := by
  have hI := e2_eq_sum I.1
  have hI' := e2_eq_sum I'.1
  have hIP := I.2.2
  have hI'P := I'.2.2
  have hα := α.2
  have hα' := α'.2
  have hm1 : 1 ≤ I.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr I.2.1)
  by_cases hc : I.1.card = I'.1.card
  swap
  · rw [if_neg (fun h => hc (by rw [h.1]))]
    symm
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro k _
      unfold UMf VMf
      by_cases h1 : I.1.card = (k.1.1 : ℕ)
      · rw [if_neg (fun h : I'.1.card = (k.1.1 : ℕ) ∧ _ => hc (h1.trans h.1.symm)), mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro k _
      unfold UPf VPf
      by_cases h1 : I.1.card = (k.1.1 : ℕ)
      · rw [if_neg (fun h : I'.1.card = (k.1.1 : ℕ) ∧ _ => hc (h1.trans h.1.symm)), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hmP : I'.1.card < P + 1 := by omega
  have hσP : (∑ x ∈ I'.1, (x : ℕ)) < P + 1 := by omega
  let p₀ : Fin (P + 1) × Fin (P + 1) := (⟨I'.1.card, hmP⟩, ⟨∑ x ∈ I'.1, (x : ℕ), hσP⟩)
  have collapse : ∀ {G : ℤ} (F : Mid N P G → K), (∀ k : Mid N P G, k.1 ≠ p₀ → F k = 0) →
      ∑ k, F k = ∑ t : Fin (P + 1), ∑ γ : {γ : Finset (Fin N) // e2 γ ≤ G}, F (p₀, (t, γ)) := by
    intro G F hF
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single p₀
      (fun p hp => Finset.sum_eq_zero fun q _ => hF (p, q) hp), Fintype.sum_prod_type]
  have hP0 : ∀ k : Mid N P (Q + P + 2 * s), k.1 ≠ p₀ →
      UPf K P Q s I α k * VPf K P Q s I' α' k = 0 := by
    intro k hk
    unfold VPf
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hk (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
  have hM0 : ∀ k : Mid N P (Q + P - 2 * s), k.1 ≠ p₀ →
      UMf K P Q s I α' k * VMf K P Q s I' α k = 0 := by
    intro k hk
    unfold VMf
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hk (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
  rw [collapse _ hP0, collapse _ hM0]
  simp only [UPf, VPf, UMf, VMf, p₀, if_pos hc, and_self, if_true]
  rw [sum_swap3, sum_swap3, ← Finset.sum_add_distrib]
  have hβ : ∀ b ∈ α'.1, (b : ℕ) < P + Q := mode_lt_of_e2 (by push_cast; omega)
  have hW : ((2 * I.1.card * (P + Q + 1) : ℕ) : ℤ) ≤ 2 * P * (P + Q + 1) := by
    have : 2 * I.1.card * (P + Q + 1) ≤ 2 * P * (P + Q + 1) := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this
  have habs := le_abs_self s
  have habs' := neg_abs_le s
  have hc0 : (0 : ℤ) ≤ I'.1.card := by positivity
  let y : Blk I.1.card (P + Q) P := ⟨⟨I'.1, hc.symm⟩, I'.2.2⟩
  symm
  refine (Finset.sum_congr rfl (g := fun J => Cinv K I.1.card (P + Q) P ⟨⟨I.1, rfl⟩, I.2.2⟩ J *
      Cmat K I.1.card (P + Q) P J y * (if α = α' then 1 else 0)) fun J _ => ?_).trans ?_
  · rw [← mul_add, mul_assoc]
    congr 1
    have hJ := e2_eq_sum J.1.1
    have hJP := J.2
    have hJm := J.1.2
    have hJ0 : (0 : ℤ) ≤ J.1.1.card := by positivity
    have hT : Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card + 1 ≤ P + 1 := by unfold Lv; omega
    have hL : Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card + 1 =
        ∑ x ∈ J.1.1, (x : ℕ) + ∑ x ∈ I'.1, (x : ℕ) + I.1.card := by unfold Lv; omega
    have hLz : ((Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card : ℕ) : ℤ) =
        ((∑ x ∈ J.1.1, (x : ℕ) : ℕ) : ℤ) + ((∑ x ∈ I'.1, (x : ℕ) : ℕ) : ℤ) + I.1.card - 1 := by
      unfold Lv; omega
    have hAB : Av s (∑ x ∈ I'.1, (x : ℕ)) I.1.card + Bv s (∑ x ∈ I'.1, (x : ℕ)) = -(I.1.card : ℤ) := by
      unfold Av Bv; ring
    have hB : Bv s (∑ x ∈ I'.1, (x : ℕ)) + ((2 * I.1.card * (P + Q + 1) : ℕ) : ℤ) < N := by
      unfold Bv; linarith
    have hA : Av s (∑ x ∈ I'.1, (x : ℕ)) I.1.card + (Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card : ℕ) +
        ((2 * I.1.card * (P + Q + 1) : ℕ) : ℤ) < N := by
      unfold Av; rw [hLz]; linarith
    have hY1 : ∀ t ≤ Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card, ∀ γ,
        (Yg (ml I'.1) (Bv s (∑ x ∈ I'.1, (x : ℕ)) - t) : Matrix _ _ K) γ α'.1 ≠ 0 →
          e2 γ ≤ (Q : ℤ) + P + 2 * s := fun t _ γ hne => by
      have h := Shifts_Yg (R := K) (N := N) (ml I'.1) _ γ α'.1 hne
      rw [ml_length] at h; unfold Bv at h; omega
    have hY2 : ∀ t ≤ Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card, ∀ γ,
        (Yg (modeList J.1) (Av s (∑ x ∈ I'.1, (x : ℕ)) I.1.card + t) : Matrix _ _ K) γ α'.1 ≠ 0 →
          e2 γ ≤ (Q : ℤ) + P - 2 * s := fun t ht γ hne => by
      have h := Shifts_Yg (R := K) (N := N) (modeList J.1) _ γ α'.1 hne
      rw [modeList_length] at h; unfold Av at h; unfold Lv at ht; omega
    have hX := crossing_low_gen (R := K) (N := N) I.1.card (P + Q) J.1 ⟨I'.1, hc.symm⟩
      (Lv J.1.1 (∑ x ∈ I'.1, (x : ℕ)) I.1.card) (Av s (∑ x ∈ I'.1, (x : ℕ)) I.1.card)
      (Bv s (∑ x ∈ I'.1, (x : ℕ))) hL hAB hB hA α.1 α'.1 hβ
    have hexp : (modeList J.1).length * (ml I'.1).length = I.1.card * I.1.card := by
      rw [modeList_length, ml_length, ← hc]
    rw [← TplusG_add_TminusG, Matrix.add_apply, modeList_eq_ml I'.1 hc.symm,
      TplusG_entry (modeList J.1) (ml I'.1) _ (P + 1) _ _ ((Q : ℤ) + P + 2 * s) hT α.1 α'.1 hY1,
      TminusG_entry (modeList J.1) (ml I'.1) _ (P + 1) _ _ ((Q : ℤ) + P - 2 * s) hT α.1 α'.1 hY2,
      hexp] at hX
    have hC : Cmat K I.1.card (P + Q) P J y * (if α = α' then 1 else 0) =
        if α.1 = α'.1 then ((crossC I.1.card (P + Q) J.1 ⟨I'.1, hc.symm⟩ : ℤ) : K) else 0 := by
      by_cases h : α = α'
      · rw [if_pos h, if_pos (congrArg Subtype.val h), mul_one]; rfl
      · rw [if_neg h, if_neg (fun e => h (Subtype.ext e)), mul_zero]
    rw [hC, ← hX]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun γ _ => by ring
  · beta_reduce
    rw [← Finset.sum_mul, ← Matrix.mul_apply, Cinv_mul, Matrix.one_apply]
    by_cases h1 : I = I'
    · subst h1; simp [y]
    · have hxy : ¬ ((⟨⟨I.1, rfl⟩, I.2.2⟩ : Blk I.1.card (P + Q) P) = y) := fun h =>
        h1 (Subtype.ext (congrArg (fun z : Blk I.1.card (P + Q) P => z.1.1) h))
      rw [if_neg hxy, if_neg (show ¬ (I = I' ∧ α = α') from fun h => h1 h.1), zero_mul]

theorem card_Mid (N P : ℕ) (G : ℤ) :
    Fintype.card (Mid N P G) = (P + 1) * (P + 1) * ((P + 1) * stateCount (N := N) G) := by
  simp only [Mid, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, stateCount]

/-- **有限の `P, Q, s` での交差の分解（どの体でも）**：`(P:ℤ) + 2P(P+Q+1) + |s| < N` なら
`CrossDecomp K (#X) (#Y) ((P+1)³ D_N(Q+P+2s)) ((P+1)³ D_N(Q+P-2s))`
（`#X` は `XIdx P Q`、`#Y` は `YIdx N Q` の個数、`D_N = stateCount`）。 -/
theorem crossDecomp_finite (K : Type*) [Field K] (P Q : ℕ) (s : ℤ) (N : ℕ)
    (hN : (P : ℤ) + 2 * P * (P + Q + 1) + |s| < N) :
    CrossDecomp K (Fintype.card (XIdx P Q)) (Fintype.card (YIdx N Q))
      ((P + 1) * (P + 1) * ((P + 1) * stateCount (N := N) ((Q : ℤ) + P + 2 * s)))
      ((P + 1) * (P + 1) * ((P + 1) * stateCount (N := N) ((Q : ℤ) + P - 2 * s))) := by
  rw [← card_Mid N P ((Q : ℤ) + P + 2 * s), ← card_Mid N P ((Q : ℤ) + P - 2 * s)]
  exact crossDecomp_of_fintype (UPf K P Q s) (VPf K P Q s) (UMf K P Q s) (VMf K P Q s)
    (typed_decomp P Q s hN)

/-- `#X = D(P) - 1`（空でない状態の個数）。 -/
theorem card_XIdx (P Q : ℕ) (h : P ≤ 2 * (P + Q)) : Fintype.card (XIdx P Q) = SCL.D P - 1 := by
  have hf : (univ.filter fun I : Finset (Fin (P + Q)) => I ≠ ∅ ∧ e2 I ≤ (P : ℤ)) =
      (univ.filter fun I : Finset (Fin (P + Q)) => e2 I ≤ (P : ℤ)).erase ∅ := by
    ext I; simp [Finset.mem_erase]
  have h0 : (∅ : Finset (Fin (P + Q))) ∈ univ.filter fun I : Finset (Fin (P + Q)) => e2 I ≤ (P : ℤ) := by
    simp [e2]
  rw [Fintype.card_subtype, hf, Finset.card_erase_of_mem h0, SCL.D_eq_stateCount (N := P + Q) P h]
  rfl

/-- `#Y = D(Q)`。 -/
theorem card_YIdx (N Q : ℕ) (h : Q ≤ 2 * N) : Fintype.card (YIdx N Q) = SCL.D Q := by
  rw [Fintype.card_subtype, SCL.D_eq_stateCount (N := N) Q h]
  rfl

/-- `z ≤ x` なら `D_N(z) ≤ D(⌊x⌋₊)`（`⌊x⌋₊ ≤ 2N`）。 -/
theorem stateCount_le_D (N : ℕ) (z : ℤ) (x : ℝ) (hz : (z : ℝ) ≤ x) (hx : ⌊x⌋₊ ≤ 2 * N) :
    stateCount (N := N) z ≤ SCL.D ⌊x⌋₊ := by
  have h1 : (z : ℝ) < ((⌊x⌋₊ : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Nat.lt_floor_add_one x]
  have h2 : z < (⌊x⌋₊ : ℤ) + 1 := by exact_mod_cast h1
  rw [SCL.D_eq_stateCount (N := N) _ hx]
  exact stateCount_mono (by omega)

end FiniteDecomp

/-! ## 新しい部分：極限（原典 170–174 行のパラメータ選び） -/

section Limit
open Filter Topology

/-- `P_n = ⌊2 (n t / c)²⌋₊`（2 倍のエネルギーの上界、`H = (nt/c)²`）。 -/
noncomputable def Pn (t : ℝ) (n : ℕ) : ℕ := ⌊2 * ((n : ℝ) * t / SCL.c) ^ 2⌋₊

/-- `s_n = ⌊δ n² / c²⌋`。 -/
noncomputable def sn (δ : ℝ) (n : ℕ) : ℤ := ⌊δ * (n : ℝ) ^ 2 / SCL.c ^ 2⌋

/-- 打ち切り `N_n`。 -/
noncomputable def Nn (t u δ : ℝ) (n : ℕ) : ℕ :=
  Pn t n + 2 * Pn t n * (Pn t n + Pn u n + 1) + (sn δ n).natAbs + Pn u n + 2

/-- `E + H + s`。 -/
noncomputable def yP (t u δ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * u / SCL.c) ^ 2 + ((n : ℝ) * t / SCL.c) ^ 2 + (sn δ n : ℝ)

/-- `E + H - s`。 -/
noncomputable def yM (t u δ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * u / SCL.c) ^ 2 + ((n : ℝ) * t / SCL.c) ^ 2 - (sn δ n : ℝ)

/-- `a_n`（`P_n ≥ 1` なら `#X = D(H) - 1`、そうでなければ 1）。 -/
noncomputable def aS (t u : ℝ) (n : ℕ) : ℕ :=
  if 1 ≤ Pn t n then Fintype.card (XIdx (Pn t n) (Pn u n)) else 1

/-- `b_n`（`P_n ≥ 1` なら `#Y = D(E)`、そうでなければ 1）。 -/
noncomputable def bS (t u δ : ℝ) (n : ℕ) : ℕ :=
  if 1 ≤ Pn t n then Fintype.card (YIdx (Nn t u δ n) (Pn u n)) else 1

/-- `r₊_n = (P_n+1)³ D(⌊2(E+H+s)⌋₊)`。 -/
noncomputable def rPS (t u δ : ℝ) (n : ℕ) : ℕ := (Pn t n + 1) ^ 3 * SCL.D ⌊2 * yP t u δ n⌋₊

/-- `r₋_n = (P_n+1)³ D(⌊2(E+H-s)⌋₊)`。 -/
noncomputable def rMS (t u δ : ℝ) (n : ℕ) : ℕ := (Pn t n + 1) ^ 3 * SCL.D ⌊2 * yM t u δ n⌋₊

theorem Pn_le (t : ℝ) (n : ℕ) : (Pn t n : ℝ) ≤ 2 * ((n : ℝ) * t / SCL.c) ^ 2 :=
  Nat.floor_le (by positivity)

theorem Pn_lt (t : ℝ) (n : ℕ) : 2 * ((n : ℝ) * t / SCL.c) ^ 2 < Pn t n + 1 :=
  Nat.lt_floor_add_one _

theorem floor_yP_le (t u δ : ℝ) (n : ℕ) : ⌊2 * yP t u δ n⌋₊ ≤ 2 * Nn t u δ n := by
  apply Nat.floor_le_of_le
  have h1 := Pn_lt t n
  have h2 := Pn_lt u n
  have h3 : ((sn δ n : ℤ) : ℝ) ≤ ((sn δ n).natAbs : ℝ) := by
    have h : ((sn δ n : ℤ) : ℝ) ≤ (((sn δ n).natAbs : ℤ) : ℝ) := Int.cast_le.mpr Int.le_natAbs
    rwa [Int.cast_natCast] at h
  have h4 : (0 : ℝ) ≤ (2 * Pn t n * (Pn t n + Pn u n + 1) : ℕ) := Nat.cast_nonneg _
  unfold yP Nn
  push_cast at h4 ⊢
  linarith

theorem floor_yM_le (t u δ : ℝ) (n : ℕ) : ⌊2 * yM t u δ n⌋₊ ≤ 2 * Nn t u δ n := by
  apply Nat.floor_le_of_le
  have h1 := Pn_lt t n
  have h2 := Pn_lt u n
  have h3 : -((sn δ n : ℤ) : ℝ) ≤ ((sn δ n).natAbs : ℝ) := by
    have := Int.le_natAbs (a := -sn δ n); rw [Int.natAbs_neg] at this
    have h : ((-sn δ n : ℤ) : ℝ) ≤ (((sn δ n).natAbs : ℤ) : ℝ) := Int.cast_le.mpr this
    rwa [Int.cast_natCast, Int.cast_neg] at h
  have h4 : (0 : ℝ) ≤ (2 * Pn t n * (Pn t n + Pn u n + 1) : ℕ) := Nat.cast_nonneg _
  unfold yM Nn
  push_cast at h4 ⊢
  linarith

/-- 各 `n` での分解。 -/
theorem crossDecomp_n (K : Type*) [Field K] (t u δ : ℝ) (n : ℕ) :
    CrossDecomp K (aS t u n) (bS t u δ n) (rPS t u δ n) (rMS t u δ n) := by
  have hDP := SCL.one_le_D ⌊2 * yP t u δ n⌋₊
  have hDM := SCL.one_le_D ⌊2 * yM t u δ n⌋₊
  have hpow : 1 ≤ (Pn t n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  unfold aS bS
  split_ifs with hP
  · have hN : (Pn t n : ℤ) + 2 * Pn t n * (Pn t n + Pn u n + 1) + |sn δ n| < Nn t u δ n := by
      unfold Nn; push_cast; linarith
    refine (crossDecomp_finite K (Pn t n) (Pn u n) (sn δ n) (Nn t u δ n) hN).mono ?_ ?_
    · have hz := stateCount_le_D (Nn t u δ n) ((Pn u n : ℤ) + Pn t n + 2 * sn δ n) (2 * yP t u δ n)
        (by have := Pn_le t n; have := Pn_le u n; unfold yP; push_cast; linarith) (floor_yP_le t u δ n)
      unfold rPS
      calc _ = (Pn t n + 1) ^ 3 * stateCount (N := Nn t u δ n) ((Pn u n : ℤ) + Pn t n + 2 * sn δ n) := by
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ hz
    · have hz := stateCount_le_D (Nn t u δ n) ((Pn u n : ℤ) + Pn t n - 2 * sn δ n) (2 * yM t u δ n)
        (by have := Pn_le t n; have := Pn_le u n; unfold yM; push_cast; linarith) (floor_yM_le t u δ n)
      unfold rMS
      calc _ = (Pn t n + 1) ^ 3 * stateCount (N := Nn t u δ n) ((Pn u n : ℤ) + Pn t n - 2 * sn δ n) := by
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ hz
  · exact crossDecomp_one.mono (by unfold rPS; nlinarith) (by unfold rMS; nlinarith)

/-- 多項式の因子：`3 log₂ (P_n + 1) / n → 0`。 -/
theorem tendsto_logb_Pn (t : ℝ) :
    Tendsto (fun n : ℕ => 3 * Real.logb 2 ((Pn t n : ℝ) + 1) / n) atTop (𝓝 0) := by
  set κ : ℝ := 2 * (t / SCL.c) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hlog1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr fun n => ?_
    simp
  have hU : Tendsto (fun n : ℕ => 3 / Real.log 2 *
      (Real.log (κ + 1) / n + 2 * (Real.log ((n : ℝ) + 1) / n))) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (Real.log (κ + 1))).add
      (hlog1.const_mul 2)).const_mul (3 / Real.log 2)
    rw [show (3 / Real.log 2 * (0 + 2 * 0) : ℝ) = 0 by ring] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards with n
    have h1 : (1 : ℝ) ≤ (Pn t n : ℝ) + 1 := by
      have := (Nat.cast_nonneg (Pn t n) : (0 : ℝ) ≤ _); linarith
    have := Real.logb_nonneg one_lt_two h1
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hP := Pn_le t n
    have hle : (Pn t n : ℝ) + 1 ≤ (κ + 1) * ((n : ℝ) + 1) ^ 2 := by
      have e : 2 * ((n : ℝ) * t / SCL.c) ^ 2 = κ * (n : ℝ) ^ 2 := by rw [hκ]; ring
      nlinarith [mul_nonneg hκ0 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1), sq_nonneg (n : ℝ)]
    have hlog : Real.log ((Pn t n : ℝ) + 1) ≤ Real.log (κ + 1) + 2 * Real.log ((n : ℝ) + 1) := by
      have := Real.log_le_log (by positivity) hle
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    have e1 : 3 * Real.logb 2 ((Pn t n : ℝ) + 1) / n =
        3 / Real.log 2 / n * Real.log ((Pn t n : ℝ) + 1) := by
      rw [Real.logb]; ring
    have e2 : 3 / Real.log 2 * (Real.log (κ + 1) / n + 2 * (Real.log ((n : ℝ) + 1) / n)) =
        3 / Real.log 2 / n * (Real.log (κ + 1) + 2 * Real.log ((n : ℝ) + 1)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hlog (by have := Real.log_pos one_lt_two; positivity)

/-- **ずらした交差（1 つの `(t, u, δ)`、`|δ| < t² + u²`、どの体でも）**。 -/
theorem shiftedAt (K : Type*) [Field K] {t u δ : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hδ : |δ| < t ^ 2 + u ^ 2) : ShiftedAt K t u δ := by
  obtain ⟨sa, sb, sp, sm⟩ := SCL.source_parameters ht hu hδ
  obtain ⟨hδ1, hδ2⟩ := abs_lt.mp hδ
  have hc := SCL.c_pos
  have hPev : ∀ᶠ n : ℕ in atTop, 1 ≤ Pn t n := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) * t / SCL.c) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos ht hc)).congr fun n => by ring
    have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * t / SCL.c) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp h0).const_mul_atTop two_pos
    filter_upwards [h1.eventually_ge_atTop 1] with n hn
    unfold Pn
    exact (Nat.one_le_floor_iff _).mpr hn
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  refine ⟨aS t u, bS t u δ, rPS t u δ, rMS t u δ, fun n => ⟨?_, ?_, ?_, ?_⟩, crossDecomp_n K t u δ,
    ?_, ?_, ?_, ?_⟩
  · unfold aS
    split_ifs with hP
    · exact Fintype.card_pos_iff.mpr ⟨⟨{⟨0, by omega⟩}, Finset.singleton_ne_empty _,
        by simp [e2]; exact_mod_cast hP⟩⟩
    · exact le_rfl
  · unfold bS
    split_ifs
    · exact Fintype.card_pos_iff.mpr ⟨⟨∅, by simp [e2]⟩⟩
    · exact le_rfl
  · unfold rPS
    nlinarith [SCL.one_le_D ⌊2 * yP t u δ n⌋₊, Nat.one_le_pow 3 (Pn t n + 1) (Nat.succ_pos _)]
  · unfold rMS
    nlinarith [SCL.one_le_D ⌊2 * yM t u δ n⌋₊, Nat.one_le_pow 3 (Pn t n + 1) (Nat.succ_pos _)]
  · refine sa.congr' ?_
    filter_upwards [hPev] with n hn
    unfold aS
    rw [if_pos hn, card_XIdx _ _ (by omega), Nat.cast_sub (SCL.one_le_D _), Nat.cast_one,
      SCL.srcD_eq (by positivity)]
    rfl
  · refine sb.congr' ?_
    filter_upwards [hPev] with n hn
    unfold bS
    rw [if_pos hn, card_YIdx _ _ (by unfold Nn; generalize 2 * Pn t n * (Pn t n + Pn u n + 1) = w; omega),
      SCL.srcD_eq (by positivity)]
    rfl
  · intro ε hε
    have hsum := sp.add (tendsto_logb_Pn t)
    rw [add_zero] at hsum
    have hk : 0 < (u ^ 2 + t ^ 2 + δ) / SCL.c ^ 2 := div_pos (by linarith) (by positivity)
    have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ((u ^ 2 + t ^ 2 + δ) / SCL.c ^ 2) + -1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (hsq.atTop_mul_const hk)
    filter_upwards [hsum.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      hy.eventually_ge_atTop 0, eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hyP : 0 ≤ yP t u δ n := by
      unfold yP sn
      have := Int.sub_one_lt_floor (δ * (n : ℝ) ^ 2 / SCL.c ^ 2)
      have e : ((n : ℝ) * u / SCL.c) ^ 2 + ((n : ℝ) * t / SCL.c) ^ 2 + δ * (n : ℝ) ^ 2 / SCL.c ^ 2 - 1 =
          (n : ℝ) ^ 2 * ((u ^ 2 + t ^ 2 + δ) / SCL.c ^ 2) + -1 := by ring
      linarith
    have hD : (SCL.D ⌊2 * yP t u δ n⌋₊ : ℝ) = SCL.srcD (yP t u δ n) := by rw [SCL.srcD_eq hyP]
    have hD0 : (SCL.D ⌊2 * yP t u δ n⌋₊ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := SCL.one_le_D ⌊2 * yP t u δ n⌋₊; omega)
    have hlog : Real.logb 2 (rPS t u δ n : ℝ) =
        3 * Real.logb 2 ((Pn t n : ℝ) + 1) + Real.logb 2 (SCL.srcD (yP t u δ n) : ℝ) := by
      unfold rPS
      push_cast
      rw [Real.logb_mul (by positivity) hD0, Real.logb_pow, hD]
      norm_num
    have h1' : Real.logb 2 (SCL.srcD (yP t u δ n) : ℝ) / n + 3 * Real.logb 2 ((Pn t n : ℝ) + 1) / n <
        Real.sqrt (t ^ 2 + u ^ 2 + δ) + ε := h1
    rw [← add_div, div_lt_iff₀ hn'] at h1'
    rw [hlog]
    linarith
  · intro ε hε
    have hsum := sm.add (tendsto_logb_Pn t)
    rw [add_zero] at hsum
    have hk : 0 < (u ^ 2 + t ^ 2 - δ) / SCL.c ^ 2 := div_pos (by linarith) (by positivity)
    filter_upwards [hsum.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      eventually_gt_atTop 0] with n h1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hyM : 0 ≤ yM t u δ n := by
      unfold yM sn
      have := Int.floor_le (δ * (n : ℝ) ^ 2 / SCL.c ^ 2)
      have h0 : 0 ≤ (n : ℝ) ^ 2 * ((u ^ 2 + t ^ 2 - δ) / SCL.c ^ 2) := mul_nonneg (sq_nonneg _) hk.le
      have e : ((n : ℝ) * u / SCL.c) ^ 2 + ((n : ℝ) * t / SCL.c) ^ 2 - δ * (n : ℝ) ^ 2 / SCL.c ^ 2 =
          (n : ℝ) ^ 2 * ((u ^ 2 + t ^ 2 - δ) / SCL.c ^ 2) := by ring
      linarith
    have hD : (SCL.D ⌊2 * yM t u δ n⌋₊ : ℝ) = SCL.srcD (yM t u δ n) := by rw [SCL.srcD_eq hyM]
    have hD0 : (SCL.D ⌊2 * yM t u δ n⌋₊ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := SCL.one_le_D ⌊2 * yM t u δ n⌋₊; omega)
    have hlog : Real.logb 2 (rMS t u δ n : ℝ) =
        3 * Real.logb 2 ((Pn t n : ℝ) + 1) + Real.logb 2 (SCL.srcD (yM t u δ n) : ℝ) := by
      unfold rMS
      push_cast
      rw [Real.logb_mul (by positivity) hD0, Real.logb_pow, hD]
      norm_num
    have h1' : Real.logb 2 (SCL.srcD (yM t u δ n) : ℝ) / n + 3 * Real.logb 2 ((Pn t n : ℝ) + 1) / n <
        Real.sqrt (t ^ 2 + u ^ 2 - δ) + ε := h1
    rw [← add_div, div_lt_iff₀ hn'] at h1'
    rw [hlog]
    linarith

/-- **ずらした交差（全範囲、どの体でも）**：`ShiftedCrossing K` の実体。 -/
theorem shiftedCrossing (K : Type*) [Field K] : ShiftedCrossing K :=
  fun _ _ _ ht hu h1 h2 => shiftedAt K ht hu (abs_lt.mpr ⟨h1, h2⟩)

/-- **ずらした交差（中身のある範囲 `-2tu < δ < 2tu`、どの体でも）**：`ShiftedCrossingCore K` の実体。 -/
theorem shiftedCrossingCore (K : Type*) [Field K] : ShiftedCrossingCore K :=
  (shiftedCrossing K).core

end Limit


end Fermi

/-! # 結び：分解の列の存在（`Fermi.shiftedCrossingCore`）と `crossing_of_shiftedCore` をつなぐ -/

/-- `Fermi` の側に写した `ShiftedCrossingCore` は、こちらの定義と同じ式。 -/
theorem shiftedCrossingCore_final (K : Type*) [Field K] : ShiftedCrossingCore K := by
  intro t u δ ht hu h1 h2
  obtain ⟨a, b, rP, rM, h0, hD, ha, hb, hP, hM⟩ := Fermi.shiftedCrossingCore K t u δ ht hu h1 h2
  exact ⟨a, b, rP, rM, h0, fun n => hD n, ha, hb, hP, hM⟩

/-- **どの spectral point の線の距離も、交差の 8 点の不等式を満たす**（者が互いに異なる場合）。
原典に無い限定：`CrossingDistinct`（6 者ずつが互いに異なる）。 -/
theorem spectral_crossing {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) : CrossingDistinct P.d :=
  crossing_of_shiftedCore (shiftedCrossingCore_final K) P

/-! # 重なりの解消：者の複製（計画書 PLAN_CROSSING.md §1 の comapPoint の道を、合流した延長の繰り返しで実現） -/

/-! ## 写し（元：TensorGeodesic.lean。定義・証明は一字も変えず写した） -/
universe uJ in
/-- 重なりの解消：互いに異なる者についての交差の不等式（`CrossingDistinct`）がすべての
spectral point で成り立てば、重なりを許す交差の不等式（`Crossing`）も成り立つ。
8 者を `exists_separated` で互いに異なる複製に分け、複製の上で `CrossingDistinct` を使う
（複製どうしの距離は元の者の距離と一致し、同じ者の複製どうしは距離 0）。 -/
theorem crossing_all_of_distinct
    (hsc : ∀ {J : Type uJ} [Fintype J] [DecidableEq J] (P : SpectralPoint K J), CrossingDistinct P.d)
    {J : Type uJ} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) : Crossing P.d := by
  intro Xp Xm Yp Ym p q p' q' t u δ ht hu h1 h2
  obtain ⟨J', hF, hD, P', φ, g, hg, -, -, h3⟩ :=
    exists_separated 8 P ![Xp, Xm, Yp, Ym, p, q, p', q']
  have n1 : [g 0, g 1, g 2, g 3, g 4, g 5].Nodup :=
    List.Nodup.map hg (show ([0, 1, 2, 3, 4, 5] : List (Fin 8)).Nodup by decide)
  have n2 : [g 0, g 1, g 2, g 3, g 6, g 7].Nodup :=
    List.Nodup.map hg (show ([0, 1, 2, 3, 6, 7] : List (Fin 8)).Nodup by decide)
  have key := hsc P' (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) t u δ n1 n2 ht hu h1 h2
  simp only [h3] at key
  exact key

/-- **どの spectral point の線の距離も、交差の 8 点の不等式を満たす（者の重なりを許す、制限なし）**。
`spectral_crossing`（互いに異なる者）と `crossing_all_of_distinct`（者の複製による重なりの解消）から。 -/
theorem spectral_crossing_all {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) : Crossing P.d :=
  crossing_all_of_distinct (fun P => spectral_crossing P) P

/-! # 第 3 部（新規）：まとめ -/

section Summary

/-- **距離の公理のまとめ**：どの spectral point の線の距離も擬距離で、凸性（Busemann）・
交差の不等式（`Crossing`）・区間点の一様な一意性（`UniformBetween`）を満たす。 -/
theorem spectral_metric_axioms (P : SpectralPoint K J) :
    (∀ a, P.d a a = 0) ∧ (∀ a b, P.d a b = P.d b a) ∧ (∀ a b, 0 ≤ P.d a b) ∧
      (∀ a b c, P.d a c ≤ P.d a b + P.d b c) ∧ Busemann P.d ∧ Crossing P.d ∧
      UniformBetween P.d :=
  ⟨fun a => P.d_self a, fun a b => P.d_comm a b, fun a b => P.d_nonneg a b,
    fun a b c => spectral_triangle P a b c, spectral_busemann P, spectral_crossing_all P,
    spectral_uniformBetween P⟩

/-- **延長のまとめ**（`exact_extension` の言い直し）：相異なる `x, y` と `t ∈ [0,1]` に対し、
新しい者 `none` を `x, y` を `t : 1 - t` に分ける位置に置いた延長が在る。古い者どうしの距離は
`Extends.d_some` により変わらない。原典に無い限定：新しい者の型を `Option J` に固定。 -/
theorem spectral_between (P : SpectralPoint K J) {x y : J} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      P'.d (some x) none = t * P.d x y ∧ P'.d none (some y) = (1 - t) * P.d x y :=
  exact_extension P hxy ht0 ht1

/-- `Extends.d_some`・`exists_extends` が同じ名前空間で使えることの確認。 -/
example (P : SpectralPoint K J) : ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
    ∀ a b, P'.d (some a) (some b) = P.d a b := by
  obtain ⟨P', h⟩ := exists_extends P
  exact ⟨P', h, h.d_some⟩

/-- **`uniform_between` の一様な形**（者の型を `Type` に固定）：`η` は `ε` と体 `K` だけで決まり、
者の集合にも spectral point にも依らない。 -/
theorem all_uniformBetween : ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
    ∀ (J : Type) [Fintype J] [DecidableEq J] (P : SpectralPoint K J) (R t : ℝ) (a b p q : J),
      P.d a b ≤ R → IsBetween P.d t p a b → P.d a q ≤ t * P.d a b + η * R →
      P.d q b ≤ (1 - t) * P.d a b + η * R → P.d p q ≤ ε * R := by
  intro ε hε
  obtain ⟨η, hη, h⟩ : ∃ η : ℝ, 0 < η ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (P : SpectralPoint K J) (R t : ℝ) (a b p q : J),
        P.d a b ≤ R → IsBetween P.d t p a b → P.d a q ≤ t * P.d a b + η * R →
        P.d q b ≤ (1 - t) * P.d a b + η * R → P.d p q ≤ ε * R :=
    uniform_between (K := K) ε hε
  exact ⟨η, hη, fun J _ _ P R t a b p q => h P R t a b p q⟩

/-- どの有限の者の集合（`Type`）の上の spectral point の線の距離も Busemann の凸性を満たす。 -/
theorem all_busemann : ∀ (J : Type) [Fintype J] [DecidableEq J] (P : SpectralPoint K J),
    Busemann P.d :=
  fun _ _ _ P => spectral_busemann P

/-- どの有限の者の集合（`Type`）の上の spectral point の線の距離も交差の不等式を満たす。 -/
theorem all_crossing : ∀ (J : Type) [Fintype J] [DecidableEq J] (P : SpectralPoint K J),
    Crossing P.d :=
  fun _ _ _ P => spectral_crossing_all P

end Summary


/-! # 結び：テンソルの値段を「系」として入れ、曲率の定理を出す -/

section Final

open DIMENTION.SpectralCurvature.Metric

/-- テンソルの値段（spectral point）の系。者の型は `Type` の有限型、値段は `SpectralPoint K J`、
距離は線の距離 `P.d`、延長は `Extends`。 -/
noncomputable def tensorSys (K : Type) [Field K] : Metric.Tw.Sys where
  Obj J _ _ := SpectralPoint K J
  dist P a b := P.d a b
  dist_self P a := P.d_self a
  dist_comm P a b := P.d_comm a b
  dist_nonneg P a b := P.d_nonneg a b
  dist_triangle P a b c _ _ _ := spectral_triangle P a b c
  Ext P' P := Extends P' P
  ext_dist h a b := h.d_some a b
  exists_ext P := exists_extends P
  between P _ _ hxy _ ht0 ht1 := spectral_between P hxy ht0 ht1

theorem tensorSys_allBusemann (K : Type) [Field K] : (tensorSys K).AllBusemann := by
  intro J _ _ P
  exact all_busemann (K := K) J P

theorem tensorSys_allCrossing (K : Type) [Field K] : (tensorSys K).AllCrossing := by
  intro J _ _ P
  exact all_crossing (K := K) J P

theorem tensorSys_allUniformBetween (K : Type) [Field K] : (tensorSys K).AllUniformBetween := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := all_uniformBetween (K := K) ε hε
  exact ⟨η, hη, fun J _ _ P R t a b p q h1 h2 h3 h4 => h J P R t a b p q h1 h2 h3 h4⟩

/-- **曲率の定理（原典 Theorem "Curvature" に当たる主張）**：
どの体 `K`（`Type` の中）の上の、どの spectral point `P`（有限個の者 `J`）についても、
`J` の者を線の距離 `P.d` のまま等長に含む完備な距離空間 `M` で、
`HasMid`（どの 2 点にも、すべての `z` で `2·d(z,m)² + d(x,y)²/2 ≤ d(z,x)² + d(z,y)²` を満たす点 `m` が在る）、
四点不等式 `Quad`、すべての比の区間の点の存在を満たすものが在る。
`M` は、延長（2 者の間に有理数の比で者を足す）を可算回くり返した塔の合併の完備化。

原典に無い限定：者の型と体の宇宙を `Type` に固定。`M` の点は、`J` の者と、延長で足した者と、
その極限であって、`M` の全部の点が一つの有限の者の集合の者であるわけではない。 -/
theorem spectral_curvature (K : Type) [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompleteSpace M) (j : J → M),
      (∀ a b, dist (j a) (j b) = P.d a b) ∧ Metric.HasMid M ∧ Metric.Quad M ∧
      (∀ (a b : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, Metric.IsBetween dist t p a b) :=
  Metric.exists_complete_hasMid_of_sys (tensorSys K) P (tensorSys_allBusemann K)
    (tensorSys_allCrossing K) (tensorSys_allUniformBetween K)

/-- 実体：有理数体の上、2 者の切断ランクの点から作った空間。2 者の距離は 1。 -/
theorem spectral_curvature_witness :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompleteSpace M) (j : Fin 2 → M),
      dist (j 0) (j 1) = 1 ∧ Metric.HasMid M := by
  have hd : (cutRankPoint ℚ ({0} : Finset (Fin 2)) ⟨0, by simp⟩ ⟨1, by decide⟩).d 0 1 = 1 := by
    show Real.logb 2 ((cutRank _ (wire ℚ (0 : Fin 2) 1 2) : ℕ) : ℝ) = 1
    rw [cutRank_wire_sep (by simp) (by decide)]
    simp
  obtain ⟨M, i1, i2, j, hj, hm, -, -⟩ := spectral_curvature ℚ
    (cutRankPoint ℚ ({0} : Finset (Fin 2)) ⟨0, by simp⟩ ⟨1, by decide⟩)
  exact ⟨M, i1, i2, j, by rw [hj, hd], hm⟩

end Final


/-! # 追記：行列の掛け算の指数の双対による特徴づけ（`perimeter_le_omega_delta` の逆向き）

`perimeter_le_omega_delta`（`OmegaLE τ → ∀ P, 周長 ≤ τ·δ`）の逆向きを双対定理 `asymp_restricts_iff`
で示し、同値 `omegaLE_iff` にする。`OmegaLE` は既存の定義のまま使う（言い直していない）。

筋：周長 `≤ τ·δ` がすべての点で成り立てば、底 `q`（`q^{ε/4} ≥ 2`）と `r = ⌈q^τ⌉` について
`F(MM q) = q^{周長} ≤ r^δ = F(diag r)` がすべての点で成り立ち（`F_MM_le_F_diag`）、双対定理で
`MM q` は `diag r` に漸近的に制限される。`MM (q^N)` は `MM q` の `N` 乗の制限（`MM_pow_restricts`）、
`diag r` の `N` 乗は `diag (r^N)` の制限（`tpow_diag_restricts`）、全員が共有する対角テンソル
`diag univ x` は者がちょうど `{a, b, z}` なら `diag {a, b, z} x`。`q^N ≤ q' < q^{N+1}` で挟み、
`MM` の単調性（`MM_restricts_le`）で全ての大きい `q'` に延ばす（`omegaLE_of_perimeter`）。

原典に無い限定（備考）：
* 逆向き（`omegaLE_of_perimeter` とそれを使う定理）は、者の全体がちょうど `{a, b, z}`
  （`huniv : {a, b, z} = univ`）で `a ≠ b` の場合に限る（`J = Fin 3` は `omegaLE_iff_fin3`）。
  者が 4 人以上だと、双対定理が返す `diag univ x` の外の者の脚を `diag {a, b, z}` に戻せない
  （`diag {a, b, z}` は `diag univ` の制限だが逆は無い）。一般の `J` で同値が成り立つかは示していない。
* `perimRatio` は `δ = 0` のとき Lean の約束で `0`（そのとき周長も 0：`perimeter_le_three_delta`）。
-/
section OmegaDual

/-- 4 つの積の入れ替え：`(A ⊗ B) ⊗ (C ⊗ D)` は `(A ⊗ C) ⊗ (B ⊗ D)` の制限。 -/
theorem tprod_interchange_restricts {n₁ n₂ n₃ n₄ : J → ℕ} (A : Tensor K n₁) (B : Tensor K n₂)
    (C : Tensor K n₃) (D : Tensor K n₄) :
    Restricts (tprod (tprod A B) (tprod C D)) (tprod (tprod A C) (tprod B D)) := by
  refine restricts_trans (tprod_assoc_restricts A B (tprod C D)) ?_
  refine restricts_trans (Restricts.tprod (restricts_refl A) (tprod_assoc_restricts' B C D)) ?_
  refine restricts_trans (Restricts.tprod (restricts_refl A)
    (Restricts.tprod (tprod_comm_restricts B C) (restricts_refl D))) ?_
  refine restricts_trans (Restricts.tprod (restricts_refl A) (tprod_assoc_restricts C B D)) ?_
  exact tprod_assoc_restricts' A C (tprod B D)

/-- 三角形の線の積：`MM (p q)` は `MM p ⊗ MM q` の制限。 -/
theorem MM_mul_restricts (a b z : J) (p q : ℕ) :
    Restricts (MM K a b z (p * q)) (tprod (MM K a b z p) (MM K a b z q)) := by
  unfold MM
  have hw : ∀ x y : J, Restricts (wire K x y (p * q)) (tprod (wire K x y p) (wire K x y q)) :=
    fun x y => diag_mul_restricts_s {x, y} p q
  refine restricts_trans (Restricts.tprod (Restricts.tprod (hw a b) (hw b z)) (hw z a)) ?_
  refine restricts_trans (Restricts.tprod
    (tprod_interchange_restricts (wire K a b p) (wire K a b q) (wire K b z p) (wire K b z q))
    (restricts_refl _)) ?_
  exact tprod_interchange_restricts _ _ _ _

/-- `MM 1` は単位テンソルの制限。 -/
theorem MM_one_restricts (a b z : J) : Restricts (MM K a b z 1) (unitT (J := J) K) :=
  restricts_of_select _ _ (fun _ _ => ⟨0, Nat.one_pos⟩) fun i => by
    simp only [MM, tprod, wire, diag_one_apply, mul_one, unitT]

/-- 三角形の線の冪：`MM (q^N)` は `MM q` の `N` 乗の制限。 -/
theorem MM_pow_restricts (a b z : J) (q N : ℕ) :
    Restricts (MM K a b z (q ^ N)) (tpow (MM K a b z q) N) := by
  induction N with
  | zero => rw [pow_zero]; exact MM_one_restricts a b z
  | succ N ih =>
    rw [pow_succ]
    exact restricts_trans (MM_mul_restricts a b z (q ^ N) q) (Restricts.tprod ih (restricts_refl _))

/-- 対角テンソルの冪：`diag S r` の `N` 乗は `diag S (r^N)` の制限。 -/
theorem tpow_diag_restricts (S : Finset J) (r N : ℕ) :
    Restricts (tpow (diag K S r) N) (diag K S (r ^ N)) := by
  induction N with
  | zero =>
    rw [pow_zero]
    exact restricts_of_select _ _ (fun j _ => ⟨0, by rw [diagShape_one]; exact Nat.one_pos⟩)
      fun i => by rw [diag_one_apply]; rfl
  | succ N ih =>
    rw [pow_succ]
    exact restricts_trans (Restricts.tprod ih (restricts_refl _)) (tprod_diag_restricts S (r ^ N) r)

/-- 三角形の線の単調性：`q' ≤ q` なら `MM q'` は `MM q` の制限。 -/
theorem MM_restricts_le (a b z : J) {q' q : ℕ} (h : q' ≤ q) :
    Restricts (MM K a b z q') (MM K a b z q) := by
  unfold MM
  exact Restricts.tprod (Restricts.tprod (diag_restricts_le ⟨a, by simp⟩ h)
    (diag_restricts_le ⟨b, by simp⟩ h)) (diag_restricts_le ⟨z, by simp⟩ h)

namespace SpectralPoint

variable (P : SpectralPoint K J)

/-- 周長 `≤ τ·δ` なら、`q ≥ 1`・`r ≥ 1`・`q^τ ≤ r` で `F(MM q) ≤ F(diag {a, b, z} r)`。 -/
theorem F_MM_le_F_diag {a b z : J} {τ : ℝ}
    (h : P.d a b + P.d b z + P.d z a ≤ τ * P.δ {a, b, z}) {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q : ℝ) ^ τ ≤ r) : P.F (MM K a b z q) ≤ P.F (diag K {a, b, z} r) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by linarith
  rw [P.F_MM a b z hq, P.F_diag_eq_rpow ⟨a, by simp⟩ hr]
  calc (q : ℝ) ^ (P.d a b + P.d b z + P.d z a) ≤ (q : ℝ) ^ (τ * P.δ {a, b, z}) :=
        Real.rpow_le_rpow_of_exponent_le hq1 h
    _ = ((q : ℝ) ^ τ) ^ P.δ {a, b, z} := Real.rpow_mul hq0 _ _
    _ ≤ (r : ℝ) ^ P.δ {a, b, z} :=
        Real.rpow_le_rpow (Real.rpow_nonneg hq0 _) hqr (P.delta_nonneg _)

/-- 周長 `≤ 3·δ`（各辺 `≤ δ`）。 -/
theorem perimeter_le_three_delta (a b z : J) :
    P.d a b + P.d b z + P.d z a ≤ 3 * P.δ {a, b, z} := by
  have h1 := P.diam_le_delta (S := {a, b, z}) (a := a) (b := b) (by simp) (by simp)
  have h2 := P.diam_le_delta (S := {a, b, z}) (a := b) (b := z) (by simp) (by simp)
  have h3 := P.diam_le_delta (S := {a, b, z}) (a := z) (b := a) (by simp) (by simp)
  linarith

/-- 3 者の周長と共有の値段の比 `周長 / δ({a, b, z})`（`δ = 0` なら `0`）。 -/
noncomputable def perimRatio (a b z : J) : ℝ :=
  (P.d a b + P.d b z + P.d z a) / P.δ {a, b, z}

end SpectralPoint

/-- すべての点で周長 `≤ τ·δ` なら `2 ≤ τ`（`two_le_of_omegaLE` と同じ切断ランクの点）。 -/
theorem two_le_of_perimeter {a b z : J} (hab : a ≠ b) {τ : ℝ}
    (h : ∀ P : SpectralPoint K J, P.d a b + P.d b z + P.d z a ≤ τ * P.δ {a, b, z}) : 2 ≤ τ := by
  let P := cutRankPoint K {a} ⟨a, by simp⟩ ⟨b, by simp [Ne.symm hab]⟩
  have hd : P.d a b = 1 := by
    show Real.logb 2 ((cutRank {a} (wire K a b 2) : ℕ) : ℝ) = 1
    rw [cutRank_wire_sep (by simp) (by simp [Ne.symm hab])]
    simp
  have hD : 1 ≤ P.δ {a, b, z} := by
    have := P.delta_mono' (S' := {a, b}) (S := {a, b, z})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    rwa [P.delta_pair, hd] at this
  have h1 := h P
  have h2 := P.two_delta_le_perimeter a b z
  by_contra hlt
  have hlt' : τ < 2 := not_le.mp hlt
  nlinarith

/-- 底の選び方：`η > 0` なら `q ≥ 2` で `q^η ≥ 2` となる自然数 `q` がある。 -/
theorem exists_base_rpow_ge_two {η : ℝ} (hη : 0 < η) : ∃ q : ℕ, 2 ≤ q ∧ (2 : ℝ) ≤ (q : ℝ) ^ η := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / η)
  have hk1 : 1 ≤ k := by
    have h0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    have : 0 < k := by exact_mod_cast h0
    omega
  refine ⟨2 ^ k, ?_, ?_⟩
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  · have hkη : 1 ≤ (k : ℝ) * η := by
      calc (1 : ℝ) = 1 / η * η := by field_simp
        _ ≤ k * η := by gcongr
    have e : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by push_cast; rw [Real.rpow_natCast]
    rw [e, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ ((k : ℝ) * η) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hkη

/-- 双対定理からの冪の制限：すべての点で `F(MM q) ≤ F(diag {a, b, z} r)` なら、
`2^{o(N)}` の `x` があって、すべての `N` で `MM (q^N)` は `diag {a, b, z} (x N · r^N)` の制限
（者の全体がちょうど `{a, b, z}`）。 -/
theorem MM_pow_restricts_diag_of_spectral {a b z : J} (hab : a ≠ b)
    (huniv : ({a, b, z} : Finset J) = Finset.univ) {q r : ℕ}
    (h : ∀ P : SpectralPoint K J, P.F (MM K a b z q) ≤ P.F (diag K {a, b, z} r)) :
    ∃ x : ℕ → ℕ, (∀ θ : ℝ, 0 < θ → ∃ C : ℝ, ∀ N, (x N : ℝ) ≤ C * (1 + θ) ^ N) ∧
      ∀ N, Restricts (MM K a b z (q ^ N)) (diag K {a, b, z} (x N * r ^ N)) := by
  haveI : Nontrivial J := ⟨⟨a, b, hab⟩⟩
  obtain ⟨x, hx, hres⟩ := (asymp_restricts_iff (MM K a b z q) (diag K {a, b, z} r)).mpr h
  rw [huniv] at hres
  refine ⟨x, hx, fun N => ?_⟩
  have h1 := restricts_trans (MM_pow_restricts a b z q N) (hres N)
  have h2 := restricts_trans h1
    (Restricts.tprod (restricts_refl _) (tpow_diag_restricts Finset.univ r N))
  have h3 := restricts_trans h2 (tprod_diag_restricts Finset.univ (x N) (r ^ N))
  rw [huniv]
  exact h3

/-- **逆向き**：者がちょうど `{a, b, z}`（`a ≠ b`）のとき、すべての spectral point で
周長 `≤ τ·δ({a, b, z})` なら `OmegaLE τ`。 -/
theorem omegaLE_of_perimeter {a b z : J} (hab : a ≠ b)
    (huniv : ({a, b, z} : Finset J) = Finset.univ) {τ : ℝ}
    (h : ∀ P : SpectralPoint K J, P.d a b + P.d b z + P.d z a ≤ τ * P.δ {a, b, z}) :
    OmegaLE K a b z τ := by
  have hτ : 0 ≤ τ := by linarith [two_le_of_perimeter hab h]
  intro ε hε
  have hη : 0 < ε / 4 := by positivity
  obtain ⟨q, hq2, hQη⟩ := exists_base_rpow_ge_two hη
  have hq1 : 1 ≤ q := by omega
  have hQ1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQ0 : (0 : ℝ) < q := by linarith
  have hQτ : (1 : ℝ) ≤ (q : ℝ) ^ τ := Real.one_le_rpow hQ1 hτ
  obtain ⟨r, hr1, hqr, hrle⟩ : ∃ r : ℕ, 1 ≤ r ∧ (q : ℝ) ^ τ ≤ r ∧
      (r : ℝ) ≤ (q : ℝ) ^ (τ + ε / 4) := by
    refine ⟨⌈(q : ℝ) ^ τ⌉₊, Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith)), Nat.le_ceil _, ?_⟩
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (q : ℝ) ^ τ)).le
    have h2 := mul_le_mul_of_nonneg_left hQη (by linarith : (0 : ℝ) ≤ (q : ℝ) ^ τ)
    rw [Real.rpow_add hQ0]
    linarith
  obtain ⟨x, hx, hres⟩ := MM_pow_restricts_diag_of_spectral hab huniv
    (fun P => P.F_MM_le_F_diag (h P) hq1 hr1 hqr)
  obtain ⟨C, hC⟩ := hx 1 one_pos
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    rw [pow_zero, mul_one] at h0
    exact le_trans (Nat.cast_nonneg _) h0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = τ + ε / 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hbound : ∀ N, ((x N * r ^ N : ℕ) : ℝ) ≤ C * ((q : ℝ) ^ A) ^ N := by
    intro N
    have e : (q : ℝ) ^ A = (q : ℝ) ^ (ε / 4) * (q : ℝ) ^ (τ + ε / 4) := by
      rw [hA, ← Real.rpow_add hQ0]; congr 1; ring
    push_cast
    rw [e, mul_pow, ← mul_assoc]
    have hxN : (x N : ℝ) ≤ C * ((q : ℝ) ^ (ε / 4)) ^ N :=
      (hC N).trans (by
        rw [show (1 : ℝ) + 1 = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hQη N) hC0)
    have hrN : (r : ℝ) ^ N ≤ ((q : ℝ) ^ (τ + ε / 4)) ^ N :=
      pow_le_pow_left₀ (by positivity) hrle N
    exact mul_le_mul hxN hrN (by positivity) (mul_nonneg hC0 (by positivity))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C * (q : ℝ) ^ A := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg hC0 (by positivity)
  refine ⟨⌈M ^ (1 / (ε / 2))⌉₊ + 1, fun q' hq' => ?_⟩
  have hq'1 : 1 ≤ q' := by omega
  have hq'R : (1 : ℝ) ≤ q' := by exact_mod_cast hq'1
  have hq'0 : (0 : ℝ) < q' := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.log q q' := ⟨_, rfl⟩
  have hlt : q' < q ^ (N + 1) := by rw [hN]; exact Nat.lt_pow_succ_log_self (by omega) q'
  have hle : q ^ N ≤ q' := by rw [hN]; exact Nat.pow_log_le_self q (by omega)
  refine ⟨x (N + 1) * r ^ (N + 1), ?_,
    restricts_trans (MM_restricts_le a b z hlt.le) (hres (N + 1))⟩
  have hMle : M ≤ (q' : ℝ) ^ (ε / 2) := by
    have h1 : M ^ (1 / (ε / 2)) ≤ (q' : ℝ) := by
      have h3 := Nat.le_ceil (M ^ (1 / (ε / 2)))
      have h2 : ((⌈M ^ (1 / (ε / 2))⌉₊ : ℕ) : ℝ) ≤ q' := by
        exact_mod_cast (by omega : ⌈M ^ (1 / (ε / 2))⌉₊ ≤ q')
      linarith
    calc M = (M ^ (1 / (ε / 2))) ^ (ε / 2) := by
          rw [← Real.rpow_mul hM0, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ (q' : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) h1 (by positivity)
  have hN' : ((q : ℝ) ^ N) ≤ q' := by exact_mod_cast hle
  have epow : ((q : ℝ) ^ A) ^ N = ((q : ℝ) ^ N) ^ A := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ A) N, ← Real.rpow_mul hQ0.le,
      ← Real.rpow_natCast (q : ℝ) N, ← Real.rpow_mul hQ0.le, mul_comm]
  calc ((x (N + 1) * r ^ (N + 1) : ℕ) : ℝ) ≤ C * ((q : ℝ) ^ A) ^ (N + 1) := hbound (N + 1)
    _ = M * (((q : ℝ) ^ N) ^ A) := by rw [hM, pow_succ, epow]; ring
    _ ≤ M * ((q' : ℝ) ^ A) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN' hA0) hM0
    _ ≤ (q' : ℝ) ^ (ε / 2) * (q' : ℝ) ^ A := mul_le_mul_of_nonneg_right hMle (by positivity)
    _ = (q' : ℝ) ^ (τ + ε) := by rw [← Real.rpow_add hq'0, hA]; congr 1; ring

/-- **3 者の同値**：者の全体がちょうど `{a, b, z}`（`a ≠ b`）のとき、
`OmegaLE τ ⇔ すべての spectral point で 周長 ≤ τ·δ({a, b, z})`。 -/
theorem omegaLE_iff {a b z : J} (hab : a ≠ b) (huniv : ({a, b, z} : Finset J) = Finset.univ)
    {τ : ℝ} :
    OmegaLE K a b z τ ↔
      ∀ P : SpectralPoint K J, P.d a b + P.d b z + P.d z a ≤ τ * P.δ {a, b, z} :=
  ⟨fun hω P => P.perimeter_le_omega_delta hω, omegaLE_of_perimeter hab huniv⟩

/-- `J = Fin 3` の場合の同値。 -/
theorem omegaLE_iff_fin3 {τ : ℝ} :
    OmegaLE K (0 : Fin 3) 1 2 τ ↔
      ∀ P : SpectralPoint K (Fin 3), P.d 0 1 + P.d 1 2 + P.d 2 0 ≤ τ * P.δ {0, 1, 2} :=
  omegaLE_iff (by decide) (by decide)

/-- **ω = 2 の言い換え**：者の全体がちょうど `{a, b, z}` のとき、`OmegaLE 2` ⇔ どの spectral point でも
3 者の共有の値段は周長の半分（`2·δ({a, b, z}) = 周長`）。 -/
theorem omegaLE_two_iff {a b z : J} (hab : a ≠ b) (huniv : ({a, b, z} : Finset J) = Finset.univ) :
    OmegaLE K a b z 2 ↔
      ∀ P : SpectralPoint K J, P.d a b + P.d b z + P.d z a = 2 * P.δ {a, b, z} := by
  rw [omegaLE_iff hab huniv]
  exact ⟨fun h P => le_antisymm (h P) (P.two_delta_le_perimeter a b z), fun h P => (h P).le⟩

/-- 比の形：`OmegaLE τ ⇔ すべての点で 周長/δ ≤ τ`（者の全体がちょうど `{a, b, z}`）。 -/
theorem omegaLE_iff_ratio {a b z : J} (hab : a ≠ b)
    (huniv : ({a, b, z} : Finset J) = Finset.univ) {τ : ℝ} :
    OmegaLE K a b z τ ↔ ∀ P : SpectralPoint K J, P.perimRatio a b z ≤ τ := by
  rw [omegaLE_iff hab huniv]
  constructor
  · intro h P
    have h2 := two_le_of_perimeter hab h
    rcases (P.delta_nonneg {a, b, z}).eq_or_lt with h0 | hpos
    · rw [SpectralPoint.perimRatio, ← h0, div_zero]; linarith
    · rw [SpectralPoint.perimRatio, div_le_iff₀ hpos]; exact h P
  · intro h P
    rcases (P.delta_nonneg {a, b, z}).eq_or_lt with h0 | hpos
    · have h3 := P.perimeter_le_three_delta a b z
      rw [← h0] at h3 ⊢
      linarith
    · have := h P
      rwa [SpectralPoint.perimRatio, div_le_iff₀ hpos] at this

/-- **ω の特徴づけ**：者の全体がちょうど `{a, b, z}`（`a ≠ b`）のとき、
`inf {τ | OmegaLE τ} = sup_P 周長/δ({a, b, z})`。 -/
theorem omega_eq_sSup_ratio {a b z : J} (hab : a ≠ b)
    (huniv : ({a, b, z} : Finset J) = Finset.univ) :
    sInf {τ : ℝ | OmegaLE K a b z τ} =
      sSup (Set.range fun P : SpectralPoint K J => P.perimRatio a b z) := by
  have hset : {τ : ℝ | OmegaLE K a b z τ} =
      upperBounds (Set.range fun P : SpectralPoint K J => P.perimRatio a b z) := by
    ext τ
    simp only [Set.mem_setOf_eq, mem_upperBounds, Set.forall_mem_range]
    exact omegaLE_iff_ratio hab huniv
  rw [hset]
  refine csInf_upperBounds_eq_csSup ?_ ?_
  · refine ⟨3, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact (omegaLE_iff_ratio hab huniv).mp (omegaLE_three a b z) P
  · exact ⟨_, ⟨cutRankPoint K {a} ⟨a, by simp⟩ ⟨b, by simp [Ne.symm hab]⟩, rfl⟩⟩

/-- **本の 5 点の除外の十分条件**（距離だけの算術）：ある実数 `x, z` で `6√2·x + z > 9` かつ、
すべての spectral point で
`x·(d(a₁,a₂) + d(a₂,a₃) + d(a₃,a₁)) + z·d(p,q) ≤ Σᵢ (d(aᵢ,p) + d(aᵢ,q))` なら、
本の 5 点の距離（先端どうし `2h`、先端と背 `√(h² + s²)`、背どうし `2s`、`s = h√2/4`、`h > 0`）を持つ
spectral point は無い。本の距離を代入すると左辺 `= 6h·x + (h√2/2)·z`、右辺 `= 6·(3h√2/4) = 9h√2/2`
で、`√2` を掛けると `h·(6√2·x + z) ≤ 9h` となり矛盾する。

仮定の読み：K_{3,2}（先端 3 者と背 2 者を結ぶ 6 本の線）から三角形（指数 `x`）と背の線（指数 `z`）への
線の束の変換の率の条件。**この仮定を満たす `x, z` が在るかは未解決**（在れば本の配置は spectral point で
実現されない）。仮定は与えられた点 `P` に対してだけ使う。者の相異なりは使わない。 -/
theorem book_excluded_of_rate {a₁ a₂ a₃ p q : J} {x z : ℝ}
    (hxz : 9 < 6 * Real.sqrt 2 * x + z)
    (hrate : ∀ P : SpectralPoint K J,
      x * (P.d a₁ a₂ + P.d a₂ a₃ + P.d a₃ a₁) + z * P.d p q ≤
        P.d a₁ p + P.d a₁ q + P.d a₂ p + P.d a₂ q + P.d a₃ p + P.d a₃ q)
    (P : SpectralPoint K J) {h : ℝ} (hh : 0 < h)
    (d12 : P.d a₁ a₂ = 2 * h) (d23 : P.d a₂ a₃ = 2 * h) (d31 : P.d a₃ a₁ = 2 * h)
    (d1p : P.d a₁ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d2p : P.d a₂ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d3p : P.d a₃ p = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d1q : P.d a₁ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d2q : P.d a₂ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (d3q : P.d a₃ q = Real.sqrt (h ^ 2 + (h * Real.sqrt 2 / 4) ^ 2))
    (dpq : P.d p q = 2 * (h * Real.sqrt 2 / 4)) : False := by
  have hr := hrate P
  rw [d12, d23, d31, d1p, d1q, d2p, d2q, d3p, d3q, dpq] at hr
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : h ^ 2 + (h * t / 4) ^ 2 = (3 * h * t / 4) ^ 2 := by
    linear_combination (-(h ^ 2) / 2) * ht2
  rw [hsq, Real.sqrt_sq (by positivity)] at hr
  have h1 := mul_le_mul_of_nonneg_left hr ht0.le
  have e : h * (6 * t * x + z - 9) = t * (x * (6 * h) + z * (h * t / 2)) - t * (9 * h * t / 2) := by
    linear_combination (9 * h / 2 - z * h / 2) * ht2
  have hpos : 0 < h * (6 * t * x + z - 9) := mul_pos hh (by linarith)
  nlinarith [h1, e, hpos]

end OmegaDual

section BookCone

/-- 重みつきの CN 不等式を満たす点：どの `z` でも
`d(z,m)² ≤ (1−t)·d(z,x)² + t·d(z,y)² − t(1−t)·d(x,y)²`。 -/
def CNPt {M : Type*} [MetricSpace M] (m x y : M) (t : ℝ) : Prop :=
  ∀ z : M, dist z m ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra H
  push_neg at H
  have : b ^ 2 < a ^ 2 := by nlinarith
  linarith

/-- CN 点から端点までの距離は比どおり。 -/
theorem CNPt.dist_eq {M : Type*} [MetricSpace M] {m x y : M} {t : ℝ} (h : CNPt m x y t)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist x m = t * dist x y ∧ dist m y = (1 - t) * dist x y := by
  have hD := dist_nonneg (x := x) (y := y)
  have h1 := h x
  have h2 := h y
  simp only [dist_self, dist_comm y x] at h1 h2
  have h1' : dist x m ≤ t * dist x y :=
    le_of_sq_le_sq_nonneg (by positivity) (by nlinarith)
  have h2' : dist m y ≤ (1 - t) * dist x y := by
    rw [dist_comm]
    exact le_of_sq_le_sq_nonneg (by nlinarith) (by nlinarith)
  have h3 := dist_triangle x m y
  constructor <;> linarith

/-- 2 つの CN 点の中点（`IsMid`）は、比の平均の CN 点。 -/
theorem CNPt.mid {M : Type*} [MetricSpace M] {x y ma mb m : M} {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb1 : b ≤ 1) (hA : CNPt ma x y a) (hB : CNPt mb x y b)
    (hm : Metric.IsMid m ma mb) : CNPt m x y ((a + b) / 2) := by
  intro z
  have hD := dist_nonneg (x := x) (y := y)
  obtain ⟨hA1, -⟩ := hA.dist_eq ha0 (hab.trans hb1)
  obtain ⟨hB1, -⟩ := hB.dist_eq (ha0.trans hab) hb1
  have hsep : (b - a) * dist x y ≤ dist ma mb := by
    have := dist_triangle x ma mb
    nlinarith
  have hsq : ((b - a) * dist x y) ^ 2 ≤ dist ma mb ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hD) hsep 2
  have h1 := hm z
  have h2 := hA z
  have h3 := hB z
  nlinarith

/-- 2 進有理数の比の CN 点は在る（中点の繰り返し）。 -/
theorem exists_cnPt_dyadic {M : Type*} [MetricSpace M] (hM : Metric.HasMid M) (x y : M) :
    ∀ n k : ℕ, k ≤ 2 ^ n → ∃ m : M, CNPt m x y ((k : ℝ) / 2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [pow_zero] at hk
    interval_cases k
    · exact ⟨x, fun z => by simp⟩
    · exact ⟨y, fun z => by simp⟩
  | succ n ih =>
    intro k hk
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · obtain ⟨m, hm⟩ := ih j (by rw [pow_succ] at hk; omega)
      refine ⟨m, ?_⟩
      have e : ((2 * j : ℕ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
        push_cast; rw [pow_succ]; field_simp
      rw [e]; exact hm
    · have hj : j < 2 ^ n := by rw [pow_succ] at hk; omega
      obtain ⟨ma, ha⟩ := ih j hj.le
      obtain ⟨mb, hb⟩ := ih (j + 1) hj
      obtain ⟨m, hm⟩ := hM ma mb
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      have hjR : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast hj
      have key := CNPt.mid (by positivity) (by gcongr; push_cast; linarith)
        (by rw [div_le_one hpos]; exact hjR) ha hb hm
      refine ⟨m, ?_⟩
      have e : ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1) =
          ((j : ℝ) / 2 ^ n + ((j + 1 : ℕ) : ℝ) / 2 ^ n) / 2 := by
        push_cast; rw [pow_succ]; field_simp; ring
      rw [e]; exact key

/-- どの `t ∈ [0,1]` と `n` にも、`t − 2⁻ⁿ ≤ s ≤ t` の 2 進有理数 `s` の CN 点が在る。 -/
theorem exists_cnPt_near {M : Type*} [MetricSpace M] (hM : Metric.HasMid M) (x y : M) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    ∃ (s : ℝ) (mn : M), 0 ≤ s ∧ s ≤ t ∧ t - s ≤ (1 / 2) ^ n ∧ CNPt mn x y s := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hk1 : (⌊t * 2 ^ n⌋₊ : ℝ) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
  have hk2 : t * 2 ^ n < ⌊t * 2 ^ n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hk : ⌊t * 2 ^ n⌋₊ ≤ 2 ^ n := by
    have : (⌊t * 2 ^ n⌋₊ : ℝ) ≤ 2 ^ n := le_trans hk1 (by nlinarith)
    exact_mod_cast this
  obtain ⟨mn, hmn⟩ := exists_cnPt_dyadic hM x y n _ hk
  refine ⟨_, mn, by positivity, ?_, ?_, hmn⟩
  · rw [div_le_iff₀ hpos]; exact hk1
  · have : t - (1 / 2) ^ n ≤ (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n := by
      rw [le_div_iff₀ hpos, sub_mul, one_div_pow, div_mul_cancel₀ _ hpos.ne']; linarith
    linarith

/-- 実数の段（`cnPt_of_between` の近似の一歩）。 -/
theorem cn_approx_real {a b X Y D s t : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) (hε1 : t - s ≤ 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : b ≤ a + (t - s) * D) (haX : a ≤ X + D)
    (ha : a ^ 2 ≤ (1 - s) * X ^ 2 + s * Y ^ 2 - s * (1 - s) * D ^ 2) :
    b ^ 2 ≤ (1 - t) * X ^ 2 + t * Y ^ 2 - t * (1 - t) * D ^ 2 +
      (X ^ 2 + 4 * D ^ 2 + 2 * D * X) * (t - s) := by
  have hε0 : 0 ≤ t - s := by linarith
  have hεD : 0 ≤ (t - s) * D := mul_nonneg hε0 hD
  have hsq : b ^ 2 ≤ (a + (t - s) * D) ^ 2 := pow_le_pow_left₀ hb0 hab 2
  have hcross : a * ((t - s) * D) ≤ (X + D) * ((t - s) * D) :=
    mul_le_mul_of_nonneg_right haX hεD
  have hεε : (t - s) * (t - s) ≤ (t - s) * 1 := mul_le_mul_of_nonneg_left hε1 hε0
  have hεsq : (t - s) * (t - s) * D ^ 2 ≤ (t - s) * D ^ 2 := by
    have := mul_le_mul_of_nonneg_right hεε (sq_nonneg D)
    linarith
  have hY2 : 0 ≤ (t - s) * Y ^ 2 := mul_nonneg hε0 (sq_nonneg Y)
  have hst2 : (t - s) * D ^ 2 * (1 - s - t) ≤ (t - s) * D ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hε0 (sq_nonneg D))
  nlinarith

/-- **重みつきの CN 不等式**：`HasMid` な距離空間で、`x, y` を比 `t ∈ [0,1]` で分ける位置の
どの点 `m`（`d(x,m) = t·d(x,y)`、`d(m,y) = (1−t)·d(x,y)`）も CN 点。
2 進有理数の比の CN 点 `mₙ` で近づけ、`d(m, mₙ) ≤ (t − tₙ)·d(x,y)` で挟む（完備性は使わない）。 -/
theorem cnPt_of_between {M : Type*} [MetricSpace M] (hM : Metric.HasMid M) {x y m : M} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : dist x m = t * dist x y)
    (h2 : dist m y = (1 - t) * dist x y) : CNPt m x y t := by
  intro z
  have hD : 0 ≤ dist x y := dist_nonneg
  have hC0 : 0 ≤ dist z x ^ 2 + 4 * dist x y ^ 2 + 2 * dist x y * dist z x := by positivity
  have key : ∀ n : ℕ, dist z m ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 +
        (dist z x ^ 2 + 4 * dist x y ^ 2 + 2 * dist x y * dist z x) * (1 / 2) ^ n := by
    intro n
    obtain ⟨s, mn, hs0, hst, hε, hmn⟩ := exists_cnPt_near hM x y ht0 ht1 n
    have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨hxmn, -⟩ := hmn.dist_eq hs0 (hst.trans ht1)
    have hmm := hmn m
    rw [dist_comm m x, h1, h2] at hmm
    have hmm' : dist m mn ≤ (t - s) * dist x y := by
      refine le_of_sq_le_sq_nonneg (mul_nonneg (by linarith) hD) ?_
      have e : (1 - s) * (t * dist x y) ^ 2 + s * ((1 - t) * dist x y) ^ 2 -
          s * (1 - s) * dist x y ^ 2 = ((t - s) * dist x y) ^ 2 := by ring
      linarith
    have hzmn : dist z mn ≤ dist z x + dist x y := by
      have := dist_triangle z x mn
      have : s * dist x y ≤ dist x y := by nlinarith
      linarith
    have hzm : dist z m ≤ dist z mn + (t - s) * dist x y := by
      have := dist_triangle z mn m
      rw [dist_comm mn m] at this
      linarith
    have h := cn_approx_real hD dist_nonneg dist_nonneg hs0 hst ht1 (hε.trans hhalf)
      dist_nonneg dist_nonneg hzm hzmn (hmn z)
    have := mul_le_mul_of_nonneg_left hε hC0
    linarith
  by_contra H
  push_neg at H
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < (dist z m ^ 2 - ((1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2)) /
      ((dist z x ^ 2 + 4 * dist x y ^ 2 + 2 * dist x y * dist z x) + 1) by
        apply div_pos <;> linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h3 := key n
  rw [lt_div_iff₀ (by linarith)] at hn
  have hp : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  nlinarith

/-- **spectral point の中の重みつき CN 不等式**：`m` が `x, y` を比 `t ∈ [0,1]` で分ける位置
（`d(x,m) = t·d(x,y)`、`d(m,y) = (1−t)·d(x,y)`）なら、どの者 `z` でも
`d(z,m)² ≤ (1−t)·d(z,x)² + t·d(z,y)² − t(1−t)·d(x,y)²`。
`spectral_curvature` の空間 `M`（`HasMid`）に等長に載せて `cnPt_of_between` を当てる。
原典に無い限定：体と者の型の宇宙を `Type` に固定（`spectral_curvature` と同じ）。 -/
theorem spectral_cn {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {x y m : J} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : P.d x m = t * P.d x y) (h2 : P.d m y = (1 - t) * P.d x y) (z : J) :
    P.d z m ^ 2 ≤ (1 - t) * P.d z x ^ 2 + t * P.d z y ^ 2 - t * (1 - t) * P.d x y ^ 2 := by
  obtain ⟨M, _, _, j, hj, hmid, -, -⟩ := spectral_curvature K P
  have := cnPt_of_between hmid (x := j x) (y := j y) (m := j m) ht0 ht1
    (by rw [hj, hj]; exact h1) (by rw [hj, hj]; exact h2) (j z)
  simpa only [hj] using this

/-- **spectral point の中の二乗の中点不等式**：`m` が `x, y` の中点
（`d(x,m) = d(m,y) = d(x,y)/2`）なら `2·d(z,m)² + d(x,y)²/2 ≤ d(z,x)² + d(z,y)²`。
原典に無い限定は `spectral_cn` と同じ。 -/
theorem spectral_midpoint_sq {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {x y m : J} (h1 : P.d x m = P.d x y / 2)
    (h2 : P.d m y = P.d x y / 2) (z : J) :
    2 * P.d z m ^ 2 + P.d x y ^ 2 / 2 ≤ P.d z x ^ 2 + P.d z y ^ 2 := by
  have := spectral_cn P (x := x) (y := y) (m := m) (t := 1 / 2) (by norm_num) (by norm_num)
    (by rw [h1]; ring) (by rw [h2]; ring) z
  linarith

end BookCone


section BookCone2

variable {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]

/-- 区間の点への距離の上界：`m` が `c, e`（`d(c,e) = L`）を比 `u` で分け、
`d(z,c) = A`、`d(z,e) = √(A² + L²)` なら `d(z,m)² ≤ A² + (uL)²`。 -/
theorem cn_leg_up (P : SpectralPoint K J) {c e m z : J} {A L u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hce : P.d c e = L) (h1 : P.d c m = u * L) (h2 : P.d m e = (1 - u) * L)
    (hzc : P.d z c = A) (hze : P.d z e = Real.sqrt (A ^ 2 + L ^ 2)) :
    P.d z m ^ 2 ≤ A ^ 2 + (u * L) ^ 2 := by
  have h := spectral_cn P (x := c) (y := e) (m := m) hu0 hu1 (by rw [hce]; exact h1)
    (by rw [hce]; exact h2) z
  rw [hzc, hze, hce, Real.sq_sqrt (by positivity)] at h
  have e : (1 - u) * A ^ 2 + u * (A ^ 2 + L ^ 2) - u * (1 - u) * L ^ 2 = A ^ 2 + (u * L) ^ 2 := by
    ring
  linarith

/-- 中点からの挟み撃ち：`c` が `x, y`（`d(x,y) = 2r`）の中点で `d(z,c) = A`、
`d(z,x)² ≤ A² + r²`、`d(z,y)² ≤ A² + r²` なら両方等号。 -/
theorem cn_mid_low (P : SpectralPoint K J) {x y c z : J} {A r : ℝ}
    (hxc : P.d x c = r) (hcy : P.d c y = r) (hxy : P.d x y = 2 * r) (hzc : P.d z c = A)
    (hx : P.d z x ^ 2 ≤ A ^ 2 + r ^ 2) (hy : P.d z y ^ 2 ≤ A ^ 2 + r ^ 2) :
    P.d z x = Real.sqrt (A ^ 2 + r ^ 2) ∧ P.d z y = Real.sqrt (A ^ 2 + r ^ 2) := by
  have h := spectral_midpoint_sq P (x := x) (y := y) (m := c) (by rw [hxc, hxy]; ring)
    (by rw [hcy, hxy]; ring) z
  rw [hzc, hxy] at h
  have ex : P.d z x ^ 2 = A ^ 2 + r ^ 2 := by nlinarith
  have ey : P.d z y ^ 2 = A ^ 2 + r ^ 2 := by nlinarith
  constructor
  · rw [← ex, Real.sqrt_sq (P.d_nonneg _ _)]
  · rw [← ey, Real.sqrt_sq (P.d_nonneg _ _)]

/-- 先端から中心までの距離：`d(a,p) = d(a,q) = √(h² + s²)`、`d(p,q) = 2s`、`c` が `p, q` の中点なら
`d(a,c) ≤ h`。 -/
theorem book_tip_center_le (P : SpectralPoint K J) {a p q c : J} {h s : ℝ} (hh : 0 ≤ h)
    (hap : P.d a p = Real.sqrt (h ^ 2 + s ^ 2)) (haq : P.d a q = Real.sqrt (h ^ 2 + s ^ 2))
    (hpq : P.d p q = 2 * s) (hpc : P.d p c = s) (hcq : P.d c q = s) : P.d a c ≤ h := by
  have hm := spectral_midpoint_sq P (x := p) (y := q) (m := c) (by rw [hpc, hpq]; ring)
    (by rw [hcq, hpq]; ring) a
  rw [hap, haq, hpq, Real.sq_sqrt (by positivity)] at hm
  exact le_of_sq_le_sq_nonneg hh (by nlinarith)

/-- 2 つが `≤ h` で和が `≥ 2h` なら両方 `= h`。 -/
theorem eq_of_two_le {x y h : ℝ} (hx : x ≤ h) (hy : y ≤ h) (hxy : 2 * h ≤ x + y) :
    x = h ∧ y = h := ⟨by linarith, by linarith⟩

/-- **本の 5 点の等号の剛性と錐（計画 定理 C の spectral point 版）**。
`a₁ a₂ a₃ p q` が Book5(h, s)（`h > 0`、`s ≥ 0`）の距離を持ち、`c` が `p, q` の中点、
`p'`（`q'`）が `c` から `p`（`q`）へ距離 `s'` の区間の点、`bᵢ` が `c` から `aᵢ` へ距離 `h'` の区間の点
（`0 < h' ≤ h`、`0 ≤ s' ≤ s`）なら：`d(aᵢ, c) = h`（c は三脚の中心）、`d(aᵢ, p') = d(aᵢ, q') = √(h² + s'²)`、
そして `b₁ b₂ b₃ p' q'` は Book5(h', s')。証明は重みつきの CN 不等式（`spectral_cn`）の挟み撃ちだけ。
者の相異なりは使わない。原典に無い限定：体と者の型の宇宙を `Type` に固定（`spectral_cn` と同じ）。 -/
theorem book5_cone_dist (P : SpectralPoint K J) {a₁ a₂ a₃ p q c p' q' b₁ b₂ b₃ : J}
    {h s h' s' : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hh'0 : 0 < h') (hh' : h' ≤ h) (hs'0 : 0 ≤ s')
    (hs' : s' ≤ s)
    (d12 : P.d a₁ a₂ = 2 * h) (d13 : P.d a₁ a₃ = 2 * h) (d23 : P.d a₂ a₃ = 2 * h)
    (d1p : P.d a₁ p = Real.sqrt (h ^ 2 + s ^ 2)) (d2p : P.d a₂ p = Real.sqrt (h ^ 2 + s ^ 2))
    (d3p : P.d a₃ p = Real.sqrt (h ^ 2 + s ^ 2)) (d1q : P.d a₁ q = Real.sqrt (h ^ 2 + s ^ 2))
    (d2q : P.d a₂ q = Real.sqrt (h ^ 2 + s ^ 2)) (d3q : P.d a₃ q = Real.sqrt (h ^ 2 + s ^ 2))
    (dpq : P.d p q = 2 * s)
    (dpc : P.d p c = s) (dcq : P.d c q = s)
    (dcp' : P.d c p' = s') (dp'p : P.d p' p = s - s')
    (dcq' : P.d c q' = s') (dq'q : P.d q' q = s - s')
    (dcb₁ : P.d c b₁ = h') (db₁a : P.d b₁ a₁ = h - h')
    (dcb₂ : P.d c b₂ = h') (db₂a : P.d b₂ a₂ = h - h')
    (dcb₃ : P.d c b₃ = h') (db₃a : P.d b₃ a₃ = h - h') :
    (P.d a₁ c = h ∧ P.d a₂ c = h ∧ P.d a₃ c = h) ∧
    (P.d a₁ p' = Real.sqrt (h ^ 2 + s' ^ 2) ∧ P.d a₂ p' = Real.sqrt (h ^ 2 + s' ^ 2) ∧
      P.d a₃ p' = Real.sqrt (h ^ 2 + s' ^ 2) ∧ P.d a₁ q' = Real.sqrt (h ^ 2 + s' ^ 2) ∧
      P.d a₂ q' = Real.sqrt (h ^ 2 + s' ^ 2) ∧ P.d a₃ q' = Real.sqrt (h ^ 2 + s' ^ 2)) ∧
    (P.d b₁ b₂ = 2 * h' ∧ P.d b₁ b₃ = 2 * h' ∧ P.d b₂ b₃ = 2 * h' ∧
      P.d b₁ p' = Real.sqrt (h' ^ 2 + s' ^ 2) ∧ P.d b₂ p' = Real.sqrt (h' ^ 2 + s' ^ 2) ∧
      P.d b₃ p' = Real.sqrt (h' ^ 2 + s' ^ 2) ∧ P.d b₁ q' = Real.sqrt (h' ^ 2 + s' ^ 2) ∧
      P.d b₂ q' = Real.sqrt (h' ^ 2 + s' ^ 2) ∧ P.d b₃ q' = Real.sqrt (h' ^ 2 + s' ^ 2) ∧
      P.d p' q' = 2 * s') := by
  have dc := P.d_comm
  -- (1) 中心
  have e1 := book_tip_center_le P hh.le d1p d1q dpq dpc dcq
  have e2 := book_tip_center_le P hh.le d2p d2q dpq dpc dcq
  have e3 := book_tip_center_le P hh.le d3p d3q dpq dpc dcq
  have t12 : 2 * h ≤ P.d a₁ c + P.d a₂ c := by
    have := spectral_triangle P a₁ c a₂; rw [d12, dc c a₂] at this; linarith
  have t13 : 2 * h ≤ P.d a₁ c + P.d a₃ c := by
    have := spectral_triangle P a₁ c a₃; rw [d13, dc c a₃] at this; linarith
  have c1 := (eq_of_two_le e1 e2 t12).1
  have c2 := (eq_of_two_le e1 e2 t12).2
  have c3 := (eq_of_two_le e1 e3 t13).2
  -- (2) 背の点
  have dp'q' : P.d p' q' = 2 * s' := by
    have u := spectral_triangle P p' c q'
    rw [dc p' c, dcp', dcq'] at u
    have l1 := spectral_triangle P p p' q
    have l2 := spectral_triangle P p' q' q
    rw [dpq, dc p p', dp'p] at l1
    rw [dq'q] at l2
    linarith
  -- 比 u = s'/s
  set u := s' / s with hu
  have hus : u * s = s' := by
    rcases hs.eq_or_lt with h0 | h0
    · subst h0
      have : s' = 0 := le_antisymm hs' hs'0
      rw [this]; simp
    · rw [hu, div_mul_cancel₀ _ h0.ne']
  have hu0 : 0 ≤ u := div_nonneg hs'0 hs
  have hu1 : u ≤ 1 := by
    rcases hs.eq_or_lt with h0 | h0
    · rw [hu, ← h0, div_zero]; norm_num
    · rw [hu, div_le_one h0]; exact hs'
  have dcp : P.d c p = s := by rw [dc, dpc]
  have dcq0 : P.d c q = s := dcq
  have up : ∀ a : J, P.d a c = h → P.d a p = Real.sqrt (h ^ 2 + s ^ 2) →
      P.d a p' ^ 2 ≤ h ^ 2 + s' ^ 2 := by
    intro a hac hap
    have := cn_leg_up P (c := c) (e := p) (m := p') (z := a) hu0 hu1 dcp
      (by rw [dcp', hus]) (by rw [dp'p, ← hus]; ring) hac hap
    rwa [hus] at this
  have uq : ∀ a : J, P.d a c = h → P.d a q = Real.sqrt (h ^ 2 + s ^ 2) →
      P.d a q' ^ 2 ≤ h ^ 2 + s' ^ 2 := by
    intro a hac haq
    have := cn_leg_up P (c := c) (e := q) (m := q') (z := a) hu0 hu1 dcq0
      (by rw [dcq', hus]) (by rw [dq'q, ← hus]; ring) hac haq
    rwa [hus] at this
  have dp'c : P.d p' c = s' := by rw [dc, dcp']
  have back : ∀ a : J, P.d a c = h → P.d a p = Real.sqrt (h ^ 2 + s ^ 2) →
      P.d a q = Real.sqrt (h ^ 2 + s ^ 2) →
      P.d a p' = Real.sqrt (h ^ 2 + s' ^ 2) ∧ P.d a q' = Real.sqrt (h ^ 2 + s' ^ 2) :=
    fun a hac hap haq => cn_mid_low P dp'c dcq' dp'q' hac (up a hac hap) (uq a hac haq)
  obtain ⟨x1, y1⟩ := back a₁ c1 d1p d1q
  obtain ⟨x2, y2⟩ := back a₂ c2 d2p d2q
  obtain ⟨x3, y3⟩ := back a₃ c3 d3p d3q
  refine ⟨⟨c1, c2, c3⟩, ⟨x1, x2, x3, y1, y2, y3⟩, ?_⟩
  -- (3) 先端を縮める
  have bb : ∀ {ai aj bi bj : J}, P.d ai aj = 2 * h → P.d c bi = h' → P.d bi ai = h - h' →
      P.d c bj = h' → P.d bj aj = h - h' → P.d bi bj = 2 * h' := by
    intro ai aj bi bj hij hbi hbia hbj hbja
    have u1 := spectral_triangle P bi c bj
    rw [dc bi c, hbi, hbj] at u1
    have l1 := spectral_triangle P ai bi aj
    have l2 := spectral_triangle P bi bj aj
    rw [hij, dc ai bi, hbia] at l1
    rw [hbja] at l2
    linarith
  set v := h' / h with hv
  have hvh : v * h = h' := by rw [hv, div_mul_cancel₀ _ hh.ne']
  have hv0 : 0 ≤ v := div_nonneg hh'0.le hh.le
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hh]; exact hh'
  have tipup : ∀ {ai bi z : J}, P.d ai c = h → P.d c bi = h' → P.d bi ai = h - h' →
      P.d z c = s' → P.d z ai = Real.sqrt (s' ^ 2 + h ^ 2) → P.d z bi ^ 2 ≤ h' ^ 2 + s' ^ 2 := by
    intro ai bi z hac hbi hbia hzc hza
    have := cn_leg_up P (c := c) (e := ai) (m := bi) (z := z) hv0 hv1 (by rw [dc, hac])
      (by rw [hbi, hvh]) (by rw [hbia, ← hvh]; ring) hzc hza
    rw [hvh] at this; linarith
  have flip : ∀ {a z : J}, P.d a z = Real.sqrt (h ^ 2 + s' ^ 2) →
      P.d z a = Real.sqrt (s' ^ 2 + h ^ 2) := by
    intro a z haz; rw [dc, haz, add_comm]
  have dq'c : P.d q' c = s' := by rw [dc, dcq']
  have tip : ∀ {ai bi : J}, P.d ai c = h → P.d c bi = h' → P.d bi ai = h - h' →
      P.d ai p' = Real.sqrt (h ^ 2 + s' ^ 2) → P.d ai q' = Real.sqrt (h ^ 2 + s' ^ 2) →
      P.d bi p' = Real.sqrt (h' ^ 2 + s' ^ 2) ∧ P.d bi q' = Real.sqrt (h' ^ 2 + s' ^ 2) := by
    intro ai bi hac hbi hbia hap haq
    have hbc : P.d bi c = h' := by rw [dc, hbi]
    have u1 := tipup hac hbi hbia dp'c (flip hap)
    have u2 := tipup hac hbi hbia dq'c (flip haq)
    rw [dc p' bi] at u1
    rw [dc q' bi] at u2
    exact cn_mid_low P dp'c dcq' dp'q' hbc u1 u2
  obtain ⟨z1, w1⟩ := tip c1 dcb₁ db₁a x1 y1
  obtain ⟨z2, w2⟩ := tip c2 dcb₂ db₂a x2 y2
  obtain ⟨z3, w3⟩ := tip c3 dcb₃ db₃a x3 y3
  exact ⟨bb d12 dcb₁ db₁a dcb₂ db₂a, bb d13 dcb₁ db₁a dcb₃ db₃a, bb d23 dcb₂ db₂a dcb₃ db₃a,
    z1, z2, z3, w1, w2, w3, dp'q'⟩

end BookCone2



section BookCone3

/-- 本の 5 点 Book5(h, s)：先端どうし `2h`、先端と背 `√(h² + s²)`、背どうし `2s`。 -/
def Book5 (P : SpectralPoint K J) (a₁ a₂ a₃ p q : J) (h s : ℝ) : Prop :=
  P.d a₁ a₂ = 2 * h ∧ P.d a₁ a₃ = 2 * h ∧ P.d a₂ a₃ = 2 * h ∧
  P.d a₁ p = Real.sqrt (h ^ 2 + s ^ 2) ∧ P.d a₂ p = Real.sqrt (h ^ 2 + s ^ 2) ∧
  P.d a₃ p = Real.sqrt (h ^ 2 + s ^ 2) ∧ P.d a₁ q = Real.sqrt (h ^ 2 + s ^ 2) ∧
  P.d a₂ q = Real.sqrt (h ^ 2 + s ^ 2) ∧ P.d a₃ q = Real.sqrt (h ^ 2 + s ^ 2) ∧
  P.d p q = 2 * s

/-- 5 者が互いに異なる。 -/
def Distinct5 (a₁ a₂ a₃ p q : J) : Prop :=
  a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ p ∧ a₁ ≠ q ∧ a₂ ≠ a₃ ∧ a₂ ≠ p ∧ a₂ ≠ q ∧ a₃ ≠ p ∧ a₃ ≠ q ∧ p ≠ q

/-- 本の 5 点の背の中点は三脚の中心：`c` が `p, q` の中点なら `d(aᵢ, c) = h`。
原典に無い限定：体と者の型の宇宙を `Type` に固定。 -/
theorem book5_center {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ p q c : J} {h s : ℝ} (hh : 0 < h)
    (hB : Book5 P a₁ a₂ a₃ p q h s) (dpc : P.d p c = s) (dcq : P.d c q = s) :
    P.d a₁ c = h ∧ P.d a₂ c = h ∧ P.d a₃ c = h := by
  obtain ⟨d12, d13, d23, d1p, d2p, d3p, d1q, d2q, d3q, dpq⟩ := hB
  have e1 := book_tip_center_le P hh.le d1p d1q dpq dpc dcq
  have e2 := book_tip_center_le P hh.le d2p d2q dpq dpc dcq
  have e3 := book_tip_center_le P hh.le d3p d3q dpq dpc dcq
  have t12 : 2 * h ≤ P.d a₁ c + P.d a₂ c := by
    have := spectral_triangle P a₁ c a₂; rw [d12, P.d_comm c a₂] at this; linarith
  have t13 : 2 * h ≤ P.d a₁ c + P.d a₃ c := by
    have := spectral_triangle P a₁ c a₃; rw [d13, P.d_comm c a₃] at this; linarith
  exact ⟨(eq_of_two_le e1 e2 t12).1, (eq_of_two_le e1 e2 t12).2, (eq_of_two_le e1 e3 t13).2⟩

/-- **錐の定理（計画 定理 D）**：`P` の 5 者 `a₁ a₂ a₃ p q`（`p ≠ q`）が Book5(h, s)（`h > 0`、`s ≥ 0`）なら、
どの `0 < h' ≤ h`、`0 ≤ s' ≤ s` にも、者を 6 人足した延長 `P'` が在って、古い者どうしの距離は `P` のまま、
新しい互いに異なる 5 者 `b₁ b₂ b₃ p' q'` が Book5(h', s')。
新しい者は順に `c`（`p, q` の中点）、`p'`・`q'`（`c` から `p`・`q` へ距離 `s'`）、`bᵢ`（`c` から `aᵢ` へ距離 `h'`）で、
`geodesic_extension` を 6 回当て、`book5_cone_dist` で距離を確定する。
原典に無い限定：者の型は `Option` の 6 重の入れ子（`geodesic_extension` と同じ）、体と者の型の宇宙は `Type`
（`spectral_curvature` と同じ）。比 `s'/s`・`h'/h` は実数で、有理数への限定は無い。 -/
theorem book5_cone {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J} (hpq : p ≠ q) {h s h' s' : ℝ}
    (hh : 0 < h) (hs : 0 ≤ s) (hh'0 : 0 < h') (hh' : h' ≤ h) (hs'0 : 0 ≤ s') (hs' : s' ≤ s)
    (hB : Book5 P a₁ a₂ a₃ p q h s) :
    ∃ (J' : Type) (_ : Fintype J') (_ : DecidableEq J') (P' : SpectralPoint K J') (ι : J → J')
      (b₁ b₂ b₃ p' q' : J'), (∀ x y, P'.d (ι x) (ι y) = P.d x y) ∧
      Distinct5 b₁ b₂ b₃ p' q' ∧ Book5 P' b₁ b₂ b₃ p' q' h' s' := by
  have hB' := hB
  obtain ⟨d12, d13, d23, d1p, d2p, d3p, d1q, d2q, d3q, dpq⟩ := hB
  obtain ⟨P1, e1, k1, k2, -⟩ := geodesic_extension P hpq (t := 1 / 2) (by norm_num) (by norm_num)
  have c1p : P1.d (some p) none = s := by rw [k1, dpq]; ring
  have c1q : P1.d none (some q) = s := by rw [k2, dpq]; ring
  have c1p' : P1.d none (some p) = s := by rw [P1.d_comm, c1p]
  have hB1 : Book5 P1 (some a₁) (some a₂) (some a₃) (some p) (some q) h s := by
    simp only [Book5, e1.d_some]; exact hB'
  obtain ⟨g1, g2, g3⟩ := book5_center P1 hh hB1 c1p c1q
  rw [P1.d_comm] at g1 g2 g3
  -- 比
  set u := s' / s with hu
  have hus : u * s = s' := by
    rcases hs.eq_or_lt with h0 | h0
    · subst h0
      have : s' = 0 := le_antisymm hs' hs'0
      rw [this]; simp
    · rw [hu, div_mul_cancel₀ _ h0.ne']
  have hu0 : 0 ≤ u := div_nonneg hs'0 hs
  have hu1 : u ≤ 1 := by
    rcases hs.eq_or_lt with h0 | h0
    · rw [hu, ← h0, div_zero]; norm_num
    · rw [hu, div_le_one h0]; exact hs'
  set v := h' / h with hv
  have hvh : v * h = h' := by rw [hv, div_mul_cancel₀ _ hh.ne']
  have hv0 : 0 ≤ v := div_nonneg hh'0.le hh.le
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hh]; exact hh'
  obtain ⟨P2, e2, k3, k4, -⟩ :=
    geodesic_extension P1 (x := none) (y := some p) (by simp) hu0 hu1
  obtain ⟨P3, e3, k5, k6, -⟩ :=
    geodesic_extension P2 (x := some none) (y := some (some q)) (by simp) hu0 hu1
  obtain ⟨P4, e4, k7, k8, -⟩ :=
    geodesic_extension P3 (x := some (some none)) (y := some (some (some a₁))) (by simp) hv0 hv1
  obtain ⟨P5, e5, k9, k10, -⟩ :=
    geodesic_extension P4 (x := some (some (some none))) (y := some (some (some (some a₂))))
      (by simp) hv0 hv1
  obtain ⟨P6, e6, k11, k12, -⟩ :=
    geodesic_extension P5 (x := some (some (some (some none))))
      (y := some (some (some (some (some a₃))))) (by simp) hv0 hv1
  simp only [e1.d_some, e2.d_some, e3.d_some, e4.d_some, e5.d_some] at k5 k6 k7 k8 k9 k10 k11 k12
  rw [c1p'] at k3 k4
  rw [c1q] at k5 k6
  rw [g1] at k7 k8
  rw [g2] at k9 k10
  rw [g3] at k11 k12
  have key := book5_cone_dist P6 (a₁ := some (some (some (some (some (some a₁))))))
    (a₂ := some (some (some (some (some (some a₂))))))
    (a₃ := some (some (some (some (some (some a₃))))))
    (p := some (some (some (some (some (some p))))))
    (q := some (some (some (some (some (some q))))))
    (c := some (some (some (some (some none)))))
    (p' := some (some (some (some none)))) (q' := some (some (some none)))
    (b₁ := some (some none)) (b₂ := some none) (b₃ := none)
    hh hs hh'0 hh' hs'0 hs'
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d12)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d13)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d23)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d1p)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d2p)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d3p)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d1q)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d2q)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d3q)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact dpq)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some]; exact c1p)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some]; exact c1q)
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some]; rw [k3, hus])
    (by simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some]; rw [k4, ← hus]; ring)
    (by simp only [e6.d_some, e5.d_some, e4.d_some]; rw [k5, hus])
    (by simp only [e6.d_some, e5.d_some, e4.d_some]; rw [k6, ← hus]; ring)
    (by simp only [e6.d_some, e5.d_some]; rw [k7, hvh])
    (by simp only [e6.d_some, e5.d_some]; rw [k8, ← hvh]; ring)
    (by simp only [e6.d_some]; rw [k9, hvh])
    (by simp only [e6.d_some]; rw [k10, ← hvh]; ring)
    (by rw [k11, hvh])
    (by rw [k12, ← hvh]; ring)
  refine ⟨_, inferInstance, inferInstance, P6, fun x => some (some (some (some (some (some x))))),
    some (some none), some none, none, some (some (some (some none))), some (some (some none)),
    fun x y => ?_, ?_, key.2.2⟩
  · simp only [e6.d_some, e5.d_some, e4.d_some, e3.d_some, e2.d_some, e1.d_some]
  · simp [Distinct5]

end BookCone3



section BookCone4

/-- 者の付け替え `comap` の下の共有の値段：`(comap Q e).δ S = Q.δ (e S)`。 -/
theorem comap_delta {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    (Q : SpectralPoint K J₂) (e : J₁ ≃ J₂) (S : Finset J₁) :
    (comap Q e).δ S = Q.δ (S.map e.toEmbedding) := by
  have hs : ∀ j₂, diagShape S 2 (e.symm j₂) = diagShape (S.map e.toEmbedding) 2 j₂ := by
    intro j₂
    simp only [diagShape, Finset.mem_map_equiv]
  show Real.logb 2 (Q.F (cpull e (diag K S 2))) =
    Real.logb 2 (Q.F (diag K (S.map e.toEmbedding) 2))
  congr 1
  refine F_eq_of_equiv' Q _ _ (fun j₂ => finCongr (hs j₂)) (fun x => ?_)
  simp only [DIMENTION.SpectralCurvature.cpull, diag]
  refine if_congr ?_ rfl rfl
  constructor
  · intro H u hu v hv
    rw [Finset.mem_map_equiv] at hu hv
    have := H _ hu _ hv
    rw [cIdx_val, cIdx_val, e.apply_symm_apply, e.apply_symm_apply] at this
    simpa using this
  · intro H u hu v hv
    rw [cIdx_val, cIdx_val]
    have := H (e u) (Finset.mem_map_of_mem _ hu) (e v) (Finset.mem_map_of_mem _ hv)
    simpa using this

/-- 正規化した spectral point の共有の値段は、元の値段を `e = δ(I)` で割ったもの（`S` は空でない）。 -/
theorem normalize_delta {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [Nontrivial I] (Q : SpectralPoint K (I ⊕ C)) (he : 0 < sE Q) {S : Finset I}
    (hS : S.Nonempty) :
    (normalize Q he).δ S = Q.δ (S.map Function.Embedding.inl) / sE Q := by
  have h1 : 0 < Q.F (diag K (S.map Function.Embedding.inl) 2) := by
    rw [Q.F_diag_eq_rpow (hS.map) (by norm_num)]; positivity
  show Real.logb 2 ((normalize Q he).F (diag K S 2)) =
    Real.logb 2 (Q.F (diag K (S.map Function.Embedding.inl) 2)) / sE Q
  rw [normalize_F, F_sEmbed_diag, Real.logb_rpow_eq_mul_logb_of_pos h1, inv_mul_eq_div]

/-- 3 者を `Fin 3` の左の成分に置く者の型の同値 `Fin 3 ⊕ (外の者) ≃ J`。 -/
noncomputable def fin3SumEquiv {a b z : J} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    Fin 3 ⊕ {j : J // j ∉ ({a, b, z} : Finset J)} ≃ J :=
  Equiv.ofBijective (Sum.elim ![a, b, z] Subtype.val) (by
    constructor
    · rintro (i | ⟨c, hc⟩) (j | ⟨c', hc'⟩) hij
      · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · exfalso; apply hc'
        fin_cases i <;> simp_all
      · exfalso; apply hc
        fin_cases j <;> simp_all
      · simp only [Sum.elim_inr] at hij
        subst hij; rfl
    · intro j
      by_cases hj : j ∈ ({a, b, z} : Finset J)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact ⟨Sum.inl 0, rfl⟩
        · exact ⟨Sum.inl 1, rfl⟩
        · exact ⟨Sum.inl 2, rfl⟩
      · exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

/-- **`OmegaLE` を任意の 3 者へ運ぶ**：`Fin 3` の上の `OmegaLE K 0 1 2 τ` が成り立てば、
どの有限の者の集合 `J`、どの spectral point `Q`、どの互いに異なる 3 者 `a b z` でも
周長 `≤ τ·δ({a, b, z})`。`Fin 3 ⊕ (外の者)` へ `comap` で付け替え、3 者へ `normalize` して
`omegaLE_iff_fin3` を当てる（`δ = 0` なら周長 `≤ 3δ = 0`）。 -/
theorem perimeter_le_of_fin3 {τ : ℝ} (hω : OmegaLE K (0 : Fin 3) 1 2 τ) (Q : SpectralPoint K J)
    {a b z : J} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    Q.d a b + Q.d b z + Q.d z a ≤ τ * Q.δ {a, b, z} := by
  have hτ : 2 ≤ τ := two_le_of_omegaLE (by decide) hω
  rcases (Q.delta_nonneg {a, b, z}).eq_or_lt with h0 | hpos
  · have h3 := Q.perimeter_le_three_delta a b z
    rw [← h0] at h3 ⊢
    linarith
  set f := fin3SumEquiv hab haz hbz with hf
  set Q' := comap Q f with hQ'
  have hfa : f (Sum.inl 0) = a := rfl
  have hfb : f (Sum.inl 1) = b := rfl
  have hfz : f (Sum.inl 2) = z := rfl
  have hset : ((Finset.univ : Finset (Fin 3)).map Function.Embedding.inl).map f.toEmbedding =
      ({a, b, z} : Finset J) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, ⟨i, hi⟩, hx⟩
      rw [← hx, ← hi]
      fin_cases i
      · exact Or.inl hfa
      · exact Or.inr (Or.inl hfb)
      · exact Or.inr (Or.inr hfz)
    · intro hj
      rcases hj with hj | hj | hj
      · exact ⟨Sum.inl 0, ⟨0, rfl⟩, by rw [hj]; exact hfa⟩
      · exact ⟨Sum.inl 1, ⟨1, rfl⟩, by rw [hj]; exact hfb⟩
      · exact ⟨Sum.inl 2, ⟨2, rfl⟩, by rw [hj]; exact hfz⟩
  have hsE : sE Q' = Q.δ {a, b, z} := by
    show Q'.δ _ = _
    rw [hQ', comap_delta, hset]
  have he : 0 < sE Q' := by rw [hsE]; exact hpos
  have key := (omegaLE_iff_fin3 (K := K)).mp hω (normalize Q' he)
  rw [normalize_d, normalize_d, normalize_d, normalize_delta Q' he ⟨0, by simp⟩] at key
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [huniv] at key
  have e1 : Q'.δ ((Finset.univ : Finset (Fin 3)).map Function.Embedding.inl) = sE Q' := rfl
  rw [e1, div_self he.ne', mul_one, hQ', comap_d, comap_d, comap_d, hfa, hfb, hfz] at key
  rw [← add_div, ← add_div, div_le_iff₀ he, hsE] at key
  exact key

/-- `omega_of_book_spectral` の算術を、`OmegaLE` の代わりに周長の不等式 `周長 ≤ τ·δ` から行う形。 -/
theorem three_div_sqrt_two_le_of_perim (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J}
    (hD : Distinct5 a₁ a₂ a₃ p q) {τ : ℝ}
    (hper : P.d a₁ a₂ + P.d a₂ a₃ + P.d a₃ a₁ ≤ τ * P.δ {a₁, a₂, a₃}) {h : ℝ} (hh : 0 < h)
    (hB : Book5 P a₁ a₂ a₃ p q h (h * Real.sqrt 2 / 4)) : 3 / Real.sqrt 2 ≤ τ := by
  obtain ⟨h12, h13, h1p, h1q, h23, h2p, h2q, h3p, h3q, hpq⟩ := hD
  obtain ⟨d12, d13, d23, d1p, d2p, d3p, d1q, d2q, d3q, dpq⟩ := hB
  rw [P.d_comm a₃ a₁, d12, d23, d13] at hper
  have h5 := spectral_five_point' P h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq
  rw [d1p, d2p, d3p, d1q, d2q, d3q, dpq] at h5
  have hD := P.delta_nonneg {a₁, a₂, a₃}
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : h ^ 2 + (h * t / 4) ^ 2 = (3 * h * t / 4) ^ 2 := by
    linear_combination (-(h ^ 2) / 2) * ht2
  rw [hsq, Real.sqrt_sq (by positivity)] at h5
  have hb : P.δ {a₁, a₂, a₃} ≤ 2 * h * t := by nlinarith
  rw [div_le_iff₀ ht0]
  rcases le_or_gt 0 τ with hτ | hτ
  · have := mul_le_mul_of_nonneg_left hb hτ
    nlinarith
  · have := mul_nonpos_of_nonpos_of_nonneg hτ.le hD
    linarith

/-- **薄い本でも ω ≥ 3/√2（計画 系 F）**：体 `K` の上で、spectral point `P` の 5 者 `a₁ a₂ a₃ p q`
（`p ≠ q`）が Book5(h, s)（`h > 0`、`s > 0`、比 `s/h` は任意）の距離を持ち、`Fin 3` の上で
`OmegaLE K 0 1 2 τ`（行列の掛け算の指数 `≤ τ`）なら `3/√2 ≤ τ`。
`h' = min(h, 2√2·s)`、`s' = h'√2/4`（`h' ≤ h`、`s' ≤ s`）として錐の定理 `book5_cone` で Book5(h', s') を
延長の中に作り、`perimeter_le_of_fin3` で新しい先端に `OmegaLE` を運んで 5 点の不等式を当てる。
原典に無い限定：体と者の型の宇宙を `Type` に固定（`spectral_curvature` と同じ）。
`OmegaLE` は `Fin 3` の上の形で仮定する（`omegaLE_iff_fin3` と同じ者の集合）。 -/
theorem omega_of_thin_book {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J} (hpq : p ≠ q) {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hB : Book5 P a₁ a₂ a₃ p q h s) {τ : ℝ} (hω : OmegaLE K (0 : Fin 3) 1 2 τ) :
    3 / Real.sqrt 2 ≤ τ := by
  have ht0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set h' := min h (2 * Real.sqrt 2 * s) with hh'def
  have hh'0 : 0 < h' := lt_min hh (by positivity)
  have hh'h : h' ≤ h := min_le_left _ _
  have hh's : h' ≤ 2 * Real.sqrt 2 * s := min_le_right _ _
  have hs'0 : 0 ≤ h' * Real.sqrt 2 / 4 := by positivity
  have hs's : h' * Real.sqrt 2 / 4 ≤ s := by
    have := mul_le_mul_of_nonneg_right hh's ht0.le
    have e : 2 * Real.sqrt 2 * s * Real.sqrt 2 = 4 * s := by
      rw [show 2 * Real.sqrt 2 * s * Real.sqrt 2 = 2 * s * (Real.sqrt 2 * Real.sqrt 2) by ring, ht2]
      ring
    linarith
  obtain ⟨J', _, _, P', -, b₁, b₂, b₃, p', q', -, hD, hB'⟩ :=
    book5_cone P hpq hh hs.le hh'0 hh'h hs'0 hs's hB
  have hD' := hD
  obtain ⟨h12, h13, -, -, h23, -, -, -, -, -⟩ := hD'
  have hper := perimeter_le_of_fin3 hω P' h12 h13 h23
  rw [P'.d_comm b₃ b₁] at hper
  rw [P'.d_comm b₁ b₃] at hper
  exact three_div_sqrt_two_le_of_perim P' hD hper hh'0 hB'

/-- **二分法（計画 系 E）**：spectral point `P` が Book5(h, s)（`h > 0`、`s > 0`、`p ≠ q`）を持てば、
どの比 `σ ≥ 0` にも、延長の中に比 `σ` の本 Book5(h', σh')（`h' > 0`）が在る。
原典に無い限定：体と者の型の宇宙を `Type` に固定、延長の者の型は `Option` の 6 重の入れ子。 -/
theorem book5_dichotomy {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J} (hpq : p ≠ q) {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hB : Book5 P a₁ a₂ a₃ p q h s) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ (J' : Type) (_ : Fintype J') (_ : DecidableEq J') (P' : SpectralPoint K J')
      (b₁ b₂ b₃ p' q' : J') (h' : ℝ), 0 < h' ∧ Distinct5 b₁ b₂ b₃ p' q' ∧
      Book5 P' b₁ b₂ b₃ p' q' h' (σ * h') := by
  rcases hσ.eq_or_lt with h0 | hσ0
  · subst h0
    obtain ⟨J', i1, i2, P', -, b₁, b₂, b₃, p', q', -, hD, hB'⟩ :=
      book5_cone P hpq hh hs.le hh le_rfl le_rfl hs.le hB
    exact ⟨J', i1, i2, P', b₁, b₂, b₃, p', q', h, hh, hD, by rw [zero_mul]; exact hB'⟩
  · set h' := min h (s / σ) with hh'def
    have hh'0 : 0 < h' := lt_min hh (by positivity)
    have hs' : σ * h' ≤ s := by
      have := mul_le_mul_of_nonneg_left (min_le_right h (s / σ)) hσ0.le
      rwa [mul_div_cancel₀ _ hσ0.ne'] at this
    obtain ⟨J', i1, i2, P', -, b₁, b₂, b₃, p', q', -, hD, hB'⟩ :=
      book5_cone P hpq hh hs.le hh'0 (min_le_left _ _) (by positivity) hs' hB
    exact ⟨J', i1, i2, P', b₁, b₂, b₃, p', q', h', hh'0, hD, hB'⟩

end BookCone4



section BookCone5

/-- `cn_leg_up` の不等式版：`d(z,e)² ≤ A² + L²` からも `d(z,m)² ≤ A² + (uL)²`。 -/
theorem cn_leg_up' {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {c e m z : J} {A L u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hce : P.d c e = L) (h1 : P.d c m = u * L) (h2 : P.d m e = (1 - u) * L)
    (hzc : P.d z c = A) (hze : P.d z e ^ 2 ≤ A ^ 2 + L ^ 2) :
    P.d z m ^ 2 ≤ A ^ 2 + (u * L) ^ 2 := by
  have h := spectral_cn P (x := c) (y := e) (m := m) hu0 hu1 (by rw [hce]; exact h1)
    (by rw [hce]; exact h2) z
  rw [hzc, hce] at h
  have := mul_le_mul_of_nonneg_left hze hu0
  have e : (1 - u) * A ^ 2 + u * (A ^ 2 + L ^ 2) - u * (1 - u) * L ^ 2 = A ^ 2 + (u * L) ^ 2 := by
    ring
  linarith

/-- **半分の本の錐（計画 命題 H、上界の形）**：三脚 `a₁ a₂ a₃`（中心 `c`、`d(aᵢ,aⱼ) = 2h`、`d(aᵢ,c) = h`）と
`d(c,p) = s`、`d(aᵢ,p)² ≤ h² + s²` の点 `p`、`c` から `p` へ距離 `s'` の区間の点 `p'`、`c` から `aᵢ` へ
距離 `h'` の区間の点 `bᵢ`（`0 < h' ≤ h`、`0 ≤ s' ≤ s`、`s > 0`）について、`d(bᵢ,bⱼ) = 2h'`、
`d(bᵢ,p')² ≤ h'² + s'²`。原典に無い限定：体と者の型の宇宙を `Type` に固定。 -/
theorem halfbook_cone_dist {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ c p p' b₁ b₂ b₃ : J} {h s h' s' : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hh'0 : 0 < h') (hh' : h' ≤ h) (hs'0 : 0 ≤ s') (hs' : s' ≤ s)
    (d12 : P.d a₁ a₂ = 2 * h) (d13 : P.d a₁ a₃ = 2 * h) (d23 : P.d a₂ a₃ = 2 * h)
    (d1c : P.d a₁ c = h) (d2c : P.d a₂ c = h) (d3c : P.d a₃ c = h) (dcp : P.d c p = s)
    (d1p : P.d a₁ p ^ 2 ≤ h ^ 2 + s ^ 2) (d2p : P.d a₂ p ^ 2 ≤ h ^ 2 + s ^ 2)
    (d3p : P.d a₃ p ^ 2 ≤ h ^ 2 + s ^ 2)
    (dcp' : P.d c p' = s') (dp'p : P.d p' p = s - s')
    (dcb₁ : P.d c b₁ = h') (db₁a : P.d b₁ a₁ = h - h')
    (dcb₂ : P.d c b₂ = h') (db₂a : P.d b₂ a₂ = h - h')
    (dcb₃ : P.d c b₃ = h') (db₃a : P.d b₃ a₃ = h - h') :
    P.d b₁ b₂ = 2 * h' ∧ P.d b₁ b₃ = 2 * h' ∧ P.d b₂ b₃ = 2 * h' ∧
      P.d b₁ p' ^ 2 ≤ h' ^ 2 + s' ^ 2 ∧ P.d b₂ p' ^ 2 ≤ h' ^ 2 + s' ^ 2 ∧
      P.d b₃ p' ^ 2 ≤ h' ^ 2 + s' ^ 2 := by
  have dc := P.d_comm
  have bb : ∀ {ai aj bi bj : J}, P.d ai aj = 2 * h → P.d c bi = h' → P.d bi ai = h - h' →
      P.d c bj = h' → P.d bj aj = h - h' → P.d bi bj = 2 * h' := by
    intro ai aj bi bj hij hbi hbia hbj hbja
    have u1 := spectral_triangle P bi c bj
    rw [dc bi c, hbi, hbj] at u1
    have l1 := spectral_triangle P ai bi aj
    have l2 := spectral_triangle P bi bj aj
    rw [hij, dc ai bi, hbia] at l1
    rw [hbja] at l2
    linarith
  set u := s' / s with hu
  have hus : u * s = s' := by rw [hu, div_mul_cancel₀ _ hs.ne']
  have hu0 : 0 ≤ u := div_nonneg hs'0 hs.le
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hs]; exact hs'
  set v := h' / h with hv
  have hvh : v * h = h' := by rw [hv, div_mul_cancel₀ _ hh.ne']
  have hv0 : 0 ≤ v := div_nonneg hh'0.le hh.le
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hh]; exact hh'
  have hp'c : P.d p' c = s' := by rw [dc, dcp']
  have up : ∀ {a : J}, P.d a c = h → P.d a p ^ 2 ≤ h ^ 2 + s ^ 2 →
      P.d p' a ^ 2 ≤ s' ^ 2 + h ^ 2 := by
    intro a hac hap
    have := cn_leg_up' P (c := c) (e := p) (m := p') (z := a) hu0 hu1 dcp
      (by rw [dcp', hus]) (by rw [dp'p, ← hus]; ring) hac hap
    rw [hus, dc] at this; linarith
  have tip : ∀ {a b : J}, P.d a c = h → P.d a p ^ 2 ≤ h ^ 2 + s ^ 2 → P.d c b = h' →
      P.d b a = h - h' → P.d b p' ^ 2 ≤ h' ^ 2 + s' ^ 2 := by
    intro a b hac hap hcb hba
    have := cn_leg_up' P (c := c) (e := a) (m := b) (z := p') hv0 hv1 (by rw [dc, hac])
      (by rw [hcb, hvh]) (by rw [hba, ← hvh]; ring) hp'c (up hac hap)
    rw [hvh, dc] at this; linarith
  exact ⟨bb d12 dcb₁ db₁a dcb₂ db₂a, bb d13 dcb₁ db₁a dcb₃ db₃a, bb d23 dcb₂ db₂a dcb₃ db₃a,
    tip d1c d1p dcb₁ db₁a, tip d2c d2p dcb₂ db₂a, tip d3c d3p dcb₃ db₃a⟩

/-- 半分の本の算術：5 点の不等式・先端と背の上界・周長の不等式から `12(3 − 2√2) ≤ τ`。 -/
theorem halfbook_arith {δ τ h' x₁ x₂ x₃ : ℝ} (hh' : 0 < h') (hδ : 0 ≤ δ) (hτ : 2 ≤ τ)
    (h5 : 2 * δ + h' * Real.sqrt 2 / 4 ≤ (x₁ + h') + (x₂ + h') + (x₃ + h'))
    (z1 : x₁ ^ 2 ≤ h' ^ 2 + (h' * Real.sqrt 2 / 4) ^ 2)
    (z2 : x₂ ^ 2 ≤ h' ^ 2 + (h' * Real.sqrt 2 / 4) ^ 2)
    (z3 : x₃ ^ 2 ≤ h' ^ 2 + (h' * Real.sqrt 2 / 4) ^ 2)
    (hper : 2 * h' + 2 * h' + 2 * h' ≤ τ * δ) : 12 * (3 - 2 * Real.sqrt 2) ≤ τ := by
  set t := Real.sqrt 2 with ht
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have hR : h' ^ 2 + (h' * t / 4) ^ 2 = (3 * h' * t / 4) ^ 2 := by
    linear_combination (-(h' ^ 2) / 2) * ht2
  have hR0 : 0 ≤ 3 * h' * t / 4 := by positivity
  have w1 := le_of_sq_le_sq_nonneg hR0 (hR ▸ z1)
  have w2 := le_of_sq_le_sq_nonneg hR0 (hR ▸ z2)
  have w3 := le_of_sq_le_sq_nonneg hR0 (hR ▸ z3)
  have hb : 2 * δ ≤ (3 + 2 * t) * h' := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have h6 : 12 * h' ≤ τ * ((3 + 2 * t) * h') := by
    have := mul_le_mul_of_nonneg_left hb hτ0
    linarith
  have h7 : 12 ≤ τ * (3 + 2 * t) := by
    have e : τ * ((3 + 2 * t) * h') = (τ * (3 + 2 * t)) * h' := by ring
    rw [e] at h6
    exact le_of_mul_le_mul_right (by linarith) hh'
  have hpos : 0 ≤ 3 - 2 * t := by nlinarith
  have := mul_le_mul_of_nonneg_left h7 hpos
  have e2 : (3 - 2 * t) * (τ * (3 + 2 * t)) = τ := by
    linear_combination (-4 * τ) * ht2
  linarith

/-- **半分の本から ω ≥ 12(3 − 2√2)（計画 系 I）**：spectral point `P` に三脚 `a₁ a₂ a₃`
（中心 `c`：`d(aᵢ,aⱼ) = 2h`、`d(aᵢ,c) = h`、`h > 0`）と、`d(c,p) = s > 0`、どの先端からも
`d(aᵢ,p)² ≤ h² + s²` の者 `p` が在り、`Fin 3` の上で `OmegaLE K 0 1 2 τ` なら `12(3 − 2√2) ≤ τ`（≈ 2.0589）。
`h' = min(h, 2√2·s)`、`s' = h'√2/4` に縮め（`halfbook_cone_dist`）、5 点の不等式を (b₁ b₂ b₃; p', c) に当てる。
計画の命題 G（`d(aᵢ,p)` の等号）は使わない（上界だけで足りる）。
原典に無い限定：体と者の型の宇宙を `Type` に固定、延長の者の型は `Option` の 4 重の入れ子。 -/
theorem omega_of_halfbook {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ c p : J} {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (d12 : P.d a₁ a₂ = 2 * h) (d13 : P.d a₁ a₃ = 2 * h) (d23 : P.d a₂ a₃ = 2 * h)
    (d1c : P.d a₁ c = h) (d2c : P.d a₂ c = h) (d3c : P.d a₃ c = h) (dcp : P.d c p = s)
    (d1p : P.d a₁ p ^ 2 ≤ h ^ 2 + s ^ 2) (d2p : P.d a₂ p ^ 2 ≤ h ^ 2 + s ^ 2)
    (d3p : P.d a₃ p ^ 2 ≤ h ^ 2 + s ^ 2) {τ : ℝ} (hω : OmegaLE K (0 : Fin 3) 1 2 τ) :
    12 * (3 - 2 * Real.sqrt 2) ≤ τ := by
  have ht0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcp : c ≠ p := by
    intro e; rw [e, P.d_self] at dcp; linarith
  have hca : ∀ {a : J}, P.d a c = h → c ≠ a := by
    intro a hac e; rw [e, P.d_self] at hac; linarith
  set h' := min h (2 * Real.sqrt 2 * s) with hh'def
  set s' := h' * Real.sqrt 2 / 4 with hs'def
  have hh'0 : 0 < h' := lt_min hh (by positivity)
  have hh'h : h' ≤ h := min_le_left _ _
  have hh's : h' ≤ 2 * Real.sqrt 2 * s := min_le_right _ _
  have hs'0 : 0 ≤ s' := by positivity
  have hs's : s' ≤ s := by
    have := mul_le_mul_of_nonneg_right hh's ht0.le
    have e : 2 * Real.sqrt 2 * s * Real.sqrt 2 = 4 * s := by
      rw [show 2 * Real.sqrt 2 * s * Real.sqrt 2 = 2 * s * (Real.sqrt 2 * Real.sqrt 2) by ring, ht2]
      ring
    rw [hs'def]; linarith
  set u := s' / s with hu
  have hus : u * s = s' := by rw [hu, div_mul_cancel₀ _ hs.ne']
  have hu0 : 0 ≤ u := div_nonneg hs'0 hs.le
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hs]; exact hs's
  set v := h' / h with hv
  have hvh : v * h = h' := by rw [hv, div_mul_cancel₀ _ hh.ne']
  have hv0 : 0 ≤ v := div_nonneg hh'0.le hh.le
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hh]; exact hh'h
  obtain ⟨P1, e1, k1, k2, -⟩ := geodesic_extension P hcp hu0 hu1
  obtain ⟨P2, e2, k3, k4, -⟩ :=
    geodesic_extension P1 (x := some c) (y := some a₁) (by simpa using hca d1c) hv0 hv1
  obtain ⟨P3, e3, k5, k6, -⟩ :=
    geodesic_extension P2 (x := some (some c)) (y := some (some a₂)) (by simpa using hca d2c)
      hv0 hv1
  obtain ⟨P4, e4, k7, k8, -⟩ :=
    geodesic_extension P3 (x := some (some (some c))) (y := some (some (some a₃)))
      (by simpa using hca d3c) hv0 hv1
  simp only [e1.d_some, e2.d_some, e3.d_some] at k3 k4 k5 k6 k7 k8
  rw [dcp] at k1 k2
  rw [P.d_comm c a₁, d1c] at k3 k4
  rw [P.d_comm c a₂, d2c] at k5 k6
  rw [P.d_comm c a₃, d3c] at k7 k8
  have key := halfbook_cone_dist P4 (a₁ := some (some (some (some a₁))))
    (a₂ := some (some (some (some a₂)))) (a₃ := some (some (some (some a₃))))
    (c := some (some (some (some c)))) (p := some (some (some (some p))))
    (p' := some (some (some none))) (b₁ := some (some none)) (b₂ := some none) (b₃ := none)
    hh hs hh'0 hh'h hs'0 hs's
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d12)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d13)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d23)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d1c)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d2c)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d3c)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact dcp)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d1p)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d2p)
    (by simp only [e4.d_some, e3.d_some, e2.d_some, e1.d_some]; exact d3p)
    (by simp only [e4.d_some, e3.d_some, e2.d_some]; rw [k1, hus])
    (by simp only [e4.d_some, e3.d_some, e2.d_some]; rw [k2, ← hus]; ring)
    (by simp only [e4.d_some, e3.d_some]; rw [k3, hvh])
    (by simp only [e4.d_some, e3.d_some]; rw [k4, ← hvh]; ring)
    (by simp only [e4.d_some]; rw [k5, hvh])
    (by simp only [e4.d_some]; rw [k6, ← hvh]; ring)
    (by rw [k7, hvh])
    (by rw [k8, ← hvh]; ring)
  obtain ⟨b12, b13, b23, z1, z2, z3⟩ := key
  -- 新しい 5 者 (b₁ b₂ b₃; p', c)
  set B₁ : Option (Option (Option (Option J))) := some (some none)
  set B₂ : Option (Option (Option (Option J))) := some none
  set B₃ : Option (Option (Option (Option J))) := none
  set Pp : Option (Option (Option (Option J))) := some (some (some none))
  set Cc : Option (Option (Option (Option J))) := some (some (some (some c)))
  have dB1c : P4.d B₁ Cc = h' := by
    simp only [B₁, Cc, e4.d_some, e3.d_some]; rw [P2.d_comm, k3, hvh]
  have dB2c : P4.d B₂ Cc = h' := by
    simp only [B₂, Cc, e4.d_some]; rw [P3.d_comm, k5, hvh]
  have dB3c : P4.d B₃ Cc = h' := by
    rw [P4.d_comm, k7, hvh]
  have dPc : P4.d Pp Cc = s' := by
    simp only [Pp, Cc, e4.d_some, e3.d_some, e2.d_some]; rw [P1.d_comm, k1, hus]
  have h5 := spectral_five_point' P4 (a₁ := B₁) (a₂ := B₂) (a₃ := B₃) (p := Pp) (q := Cc)
    (by simp [B₁, B₂]) (by simp [B₁, B₃]) (by simp [B₁, Pp]) (by simp [B₁, Cc])
    (by simp [B₂, B₃]) (by simp [B₂, Pp]) (by simp [B₂, Cc]) (by simp [B₃, Pp])
    (by simp [B₃, Cc]) (by simp [Pp, Cc])
  rw [dB1c, dB2c, dB3c, dPc] at h5
  have hper := perimeter_le_of_fin3 hω P4 (a := B₁) (b := B₂) (z := B₃) (by simp [B₁, B₂])
    (by simp [B₁, B₃]) (by simp [B₂, B₃])
  rw [P4.d_comm B₃ B₁, b12, b23, b13] at hper
  exact halfbook_arith hh'0 (P4.delta_nonneg _) (two_le_of_omegaLE (by decide) hω) h5 z1 z2 z3
    hper

end BookCone5



/-! # 追記：K_{3,2} の 5 点の不等式を、どの spectral point にも／三角形と背の線の取り出し

`KThreeTwo.lean` の `tangent_point`・`region_R1`（`HasCN` な距離空間の 5 点の不等式）を、
`spectral_curvature` の空間 `M` に当てて、どの spectral point の線の距離 `P.d` にも移す。
さらに双対定理 `asymp_restricts_iff` で、三角形の 3 本の線と背の線のテンソルが、6 本の線の束に
漸近的に制限されることを示す。

`namespace K32` の中は **写し（元：`DIMENTION/KThreeTwo.lean`）**。`KThreeTwo.lean` は import
できないので、`tangent_point`・`region_R1` と、それが依存する定義・補題を証明ごと書き写した
（定義は一字も変えていない。`Foot` などの使わない部分は写していない）。
-/

namespace K32

section Copy

variable {X : Type*} [MetricSpace X]

/-- 写し（元：`DyadicCN.lean`）。`p` は `x` から `y` へ割合 `t` の点で、CAT(0) の比較不等式を満たす。 -/
def CN (p x y : X) (t : ℝ) : Prop :=
  ∀ z : X, dist z p ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

/-- どの 2 点とどの比 `t ∈ [0,1]` にも `CN` を満たす点がある（区間の点の存在＋重みつき CN）。 -/
def HasCN (M : Type*) [MetricSpace M] : Prop :=
  ∀ (x y : M) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ c : M, CN c x y t

private lemma le_of_sq_le' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- (a)(b)(c)：3x + z ≤ 3 なら、どの距離空間でも成立（三角不等式だけ）。 -/
theorem tri_region (a₁ a₂ a₃ p q : X) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : 3 * x + z ≤ 3) :
    x * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + z * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  have t1 := dist_triangle a₁ p a₂
  have t2 := dist_triangle a₁ q a₂
  have t3 := dist_triangle a₂ p a₃
  have t4 := dist_triangle a₂ q a₃
  have t5 := dist_triangle a₃ p a₁
  have t6 := dist_triangle a₃ q a₁
  have s1 : dist p q ≤ dist a₁ p + dist a₁ q := by
    have := dist_triangle p a₁ q; rw [dist_comm p a₁] at this; linarith
  have s2 : dist p q ≤ dist a₂ p + dist a₂ q := by
    have := dist_triangle p a₂ q; rw [dist_comm p a₂] at this; linarith
  have s3 : dist p q ≤ dist a₃ p + dist a₃ q := by
    have := dist_triangle p a₃ q; rw [dist_comm p a₃] at this; linarith
  simp only [dist_comm p] at t1 t3 t5
  simp only [dist_comm q] at t2 t4 t6
  set S := (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q)
  have hP : dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁ ≤ S := by linarith
  have hD : 3 * dist p q ≤ S := by linarith
  have hS : 0 ≤ S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hP hx, mul_le_mul_of_nonneg_left hD hz]

/-- 平面のベクトル (a, b) の長さ。 -/
noncomputable def len (a b : ℝ) : ℝ := √(a ^ 2 + b ^ 2)

lemma len_nonneg (a b : ℝ) : 0 ≤ len a b := Real.sqrt_nonneg _

lemma len_sq (a b : ℝ) : len a b ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)

/-- コーシー・シュワルツ。 -/
lemma dot_le_len {w₁ w₂ : ℝ} (a b : ℝ) (h : w₁ ^ 2 + w₂ ^ 2 ≤ 1) :
    w₁ * a + w₂ * b ≤ len a b := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (w₁ * b - w₂ * a),
    mul_nonneg (sub_nonneg.2 h) (by positivity : 0 ≤ a ^ 2 + b ^ 2)]

/-- 向きの単位ベクトル（長さ 0 なら (0, 1)）。 -/
lemma len_unit (a b : ℝ) : ∃ t f : ℝ, t ^ 2 + f ^ 2 = 1 ∧ a = len a b * t ∧ b = len a b * f ∧
    (0 ≤ b → 0 ≤ f) := by
  have hs := len_sq a b
  rcases eq_or_lt_of_le (len_nonneg a b) with h | h
  · rw [← h] at hs
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨0, 1, by norm_num, by rw [← h, ha]; ring, by rw [← h, hb]; ring, fun _ => zero_le_one⟩
  · refine ⟨a / len a b, b / len a b, ?_, by field_simp, by field_simp, fun hb => by positivity⟩
    rw [div_pow, div_pow, ← add_div, ← hs, div_self (by positivity)]

lemma len_tri (a b c d : ℝ) : len (a + b) (c + d) ≤ len a c + len b d := by
  obtain ⟨t, f, h1, h2, h3, -⟩ := len_unit (a + b) (c + d)
  have e : len (a + b) (c + d) = (t * a + f * c) + (t * b + f * d) := by
    linear_combination (-len (a + b) (c + d)) * h1 - t * h2 - f * h3
  rw [e]
  exact add_le_add (dot_le_len a c h1.le) (dot_le_len b d h1.le)

lemma len_smul {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) : len (k * a) (k * b) = k * len a b := by
  unfold len
  rw [show (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

lemma len_neg (a b : ℝ) : len (-a) b = len a b := by unfold len; rw [neg_sq]

lemma len_convex {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (a b h : ℝ) :
    len ((1 - l) * a + l * b) h ≤ (1 - l) * len a h + l * len b h := by
  have := len_tri ((1 - l) * a) (l * b) ((1 - l) * h) (l * h)
  rw [len_smul (by linarith), len_smul h0, show (1 - l) * h + l * h = h by ring] at this
  exact this

lemma len_mono {a b : ℝ} (h : ℝ) (hab : a ^ 2 ≤ b ^ 2) : len a h ≤ len b h :=
  Real.sqrt_le_sqrt (by linarith)

lemma len_strict {a b : ℝ} (h : ℝ) (hab : a ^ 2 < b ^ 2) : len a h < len b h :=
  Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- 四辺形の不等式：x ≤ x'、τ ≤ L なら len(x−τ) − len(x'−τ) ≤ len(x−L) − len(x'−L)。 -/
lemma len_quad {x x' τ L : ℝ} (h : ℝ) (hx : x < x') (hτ : τ ≤ L) :
    len (x - τ) h + len (x' - L) h ≤ len (x - L) h + len (x' - τ) h := by
  have hd : 0 < x' - x + (L - τ) := by linarith
  set l := (L - τ) / (x' - x + (L - τ)) with hl
  have l0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have l1 : l ≤ 1 := (div_le_one hd).2 (by linarith)
  have e : l * (x' - x + (L - τ)) = L - τ := div_mul_cancel₀ _ hd.ne'
  have a1 := len_convex l0 l1 (x - L) (x' - τ) h
  have a2 := len_convex (sub_nonneg.2 l1) (by linarith : 1 - l ≤ 1) (x - L) (x' - τ) h
  rw [show (1 - l) * (x - L) + l * (x' - τ) = x - τ by linear_combination e] at a1
  rw [show (1 - (1 - l)) * (x - L) + (1 - l) * (x' - τ) = x' - L by linear_combination -e] at a2
  linarith

/-- 補題 3(a)：1 点の証明書のベクトルの長さは 1 以下。 -/
lemma cert {c s k l a b a' b' : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hkl : k ^ 2 + l ^ 2 = 1)
    (he : a ^ 2 + b ^ 2 = 1) (he' : a' ^ 2 + b' ^ 2 = 1) :
    (c * (a + a') / 2 + (s * k * (b + b') + l * (a' - a)) / 2) ^ 2 +
      (c * (b + b') / 2 + (-(s * k * (a + a')) + l * (b' - b)) / 2) ^ 2 ≤ 1 := by
  obtain ⟨g, hg⟩ : ∃ g, g = a * a' + b * b' := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b * a' - a * b' := ⟨_, rfl⟩
  have hgq : g ^ 2 + q ^ 2 = 1 := by
    rw [hg, hq]; linear_combination (a' ^ 2 + b' ^ 2) * he + he'
  have g1 : g ≤ 1 := by nlinarith [sq_nonneg q]
  have g2 : -1 ≤ g := by nlinarith [sq_nonneg q]
  have key : 2 * (s * k * l * q) ≤ k ^ 2 * (1 - g) + l ^ 2 * s ^ 2 * (1 + g) := by
    refine abs_le_of_sq_le_sq' ?_ ?_ |>.2
    · have := sq_nonneg (k ^ 2 * (1 - g) - l ^ 2 * s ^ 2 * (1 + g))
      have e : q ^ 2 = (1 - g) * (1 + g) := by linear_combination hgq
      have : (2 * (s * k * l * q)) ^ 2 = 4 * (s * k * l) ^ 2 * ((1 - g) * (1 + g)) := by
        rw [← e]; ring
      nlinarith
    · have : 0 ≤ 1 - g := by linarith
      have : 0 ≤ 1 + g := by linarith
      positivity
  have ex : (c * (a + a') / 2 + (s * k * (b + b') + l * (a' - a)) / 2) ^ 2 +
      (c * (b + b') / 2 + (-(s * k * (a + a')) + l * (b' - b)) / 2) ^ 2 =
      (c ^ 2 + s ^ 2 * k ^ 2) * (1 + g) / 2 + l ^ 2 * (1 - g) / 2 + s * k * l * q := by
    rw [hg, hq]
    linear_combination ((c ^ 2 + s ^ 2 * k ^ 2 + l ^ 2) / 4 - c * l / 2 - s * k * l * 0) * he +
      ((c ^ 2 + s ^ 2 * k ^ 2 + l ^ 2) / 4 + c * l / 2) * he'
  rw [ex]
  have h1 : c ^ 2 = 1 - s ^ 2 := by linarith
  have h2 : l ^ 2 = 1 - k ^ 2 := by linarith
  rw [h2] at key ⊢
  rw [h1]
  nlinarith

/-- 1 点の評価：w = c(e+e')/2 + δ、w' = c(e+e')/2 − δ での下からの評価。 -/
lemma cert_point {c s k l a b a' b' : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hkl : k ^ 2 + l ^ 2 = 1)
    (he : a ^ 2 + b ^ 2 = 1) (he' : a' ^ 2 + b' ^ 2 = 1) (x h L : ℝ) :
    c * ((a + a') * x + (b + b') * h) - L * (c * (a + a') / 2) +
        L * ((s * k * (b + b') + l * (a' - a)) / 2) ≤ len x h + len (x - L) h := by
  have h1 := dot_le_len x h (cert hcs hkl he he')
  have h2 := dot_le_len (x - L) h
    (cert (k := -k) (l := -l) hcs (by rw [neg_sq, neg_sq]; exact hkl) he he')
  nlinarith

/-- `mirror_bound` の、傾きが対 (1,2) で最大（f₁₂ が最小）の場合。 -/
private lemma mirror_aux {x₁ h₁ x₂ h₂ x₃ h₃ L s c r₁ r₂ r₃ t₁ f₁ t₂ f₂ t₃ f₃ : ℝ}
    (hL : 0 ≤ L) (hs0 : 0 < s) (hs1 : s ≤ 1 / 3) (hcs : c ^ 2 + s ^ 2 = 1)
    (u₁ : t₁ ^ 2 + f₁ ^ 2 = 1) (u₂ : t₂ ^ 2 + f₂ ^ 2 = 1) (u₃ : t₃ ^ 2 + f₃ ^ 2 = 1)
    (a₁ : x₁ - x₂ = r₁ * t₁) (b₁ : h₁ + h₂ = r₁ * f₁)
    (a₂ : x₁ - x₃ = r₂ * t₂) (b₂ : h₁ + h₃ = r₂ * f₂)
    (a₃ : x₂ - x₃ = r₃ * t₃) (b₃ : h₂ + h₃ = r₃ * f₃)
    (f0 : 0 ≤ f₁) (f12 : f₁ ≤ f₂) (f13 : f₁ ≤ f₃) :
    c * (r₁ + r₂ + r₃) + 3 * s * L ≤
      (len x₁ h₁ + len (x₁ - L) h₁) + (len x₂ h₂ + len (x₂ - L) h₂) +
        (len x₃ h₃ + len (x₃ - L) h₃) := by
  obtain ⟨N, hN0, hN⟩ : ∃ N, 0 ≤ N ∧ N ^ 2 = (3 * s * f₁) ^ 2 + t₁ ^ 2 :=
    ⟨len (3 * s * f₁) t₁, len_nonneg _ _, len_sq _ _⟩
  have hN3 : 3 * s ≤ N := by
    refine le_of_sq_le' hN0 ?_
    rw [hN]
    have : 0 ≤ (1 - 9 * s ^ 2) * t₁ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    nlinarith
  have hNpos : 0 < N := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 3 * s * f₁ / N := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = t₁ / N := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; positivity
  have hkl : k ^ 2 + l ^ 2 = 1 := by
    rw [hk, hl, div_pow, div_pow, ← add_div, ← hN, div_self (by positivity)]
  have hsum : 3 * s * f₁ * k + l * t₁ = N := by
    rw [hk, hl]; field_simp; linarith
  have hδ : 3 * s ≤ s * k * (f₁ + f₂ + f₃) + l * t₁ := by
    have : 0 ≤ s * k * ((f₂ - f₁) + (f₃ - f₁)) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hkl' : k ^ 2 + (-l) ^ 2 = 1 := by rw [neg_sq]; exact hkl
  have v₁ : (-t₁) ^ 2 + f₁ ^ 2 = 1 := by rw [neg_sq]; exact u₁
  have v₂ : (-t₂) ^ 2 + f₂ ^ 2 = 1 := by rw [neg_sq]; exact u₂
  have v₃ : (-t₃) ^ 2 + f₃ ^ 2 = 1 := by rw [neg_sq]; exact u₃
  have P1 := cert_point hcs hkl' u₁ u₂ x₁ h₁ L
  have P2 := cert_point hcs hkl v₁ u₃ x₂ h₂ L
  have P3 := cert_point hcs hkl v₂ v₃ x₃ h₃ L
  have key : c * (r₁ + r₂ + r₃) + L * (s * k * (f₁ + f₂ + f₃) + l * t₁) =
      (c * ((t₁ + t₂) * x₁ + (f₁ + f₂) * h₁) - L * (c * (t₁ + t₂) / 2) +
        L * ((s * k * (f₁ + f₂) + -l * (t₂ - t₁)) / 2)) +
      (c * ((-t₁ + t₃) * x₂ + (f₁ + f₃) * h₂) - L * (c * (-t₁ + t₃) / 2) +
        L * ((s * k * (f₁ + f₃) + l * (t₃ - -t₁)) / 2)) +
      (c * ((-t₂ + -t₃) * x₃ + (f₂ + f₃) * h₃) - L * (c * (-t₂ + -t₃) / 2) +
        L * ((s * k * (f₂ + f₃) + l * (-t₃ - -t₂)) / 2)) := by
    linear_combination (-c * r₁) * u₁ - c * r₂ * u₂ - c * r₃ * u₃ - c * t₁ * a₁ - c * f₁ * b₁ -
      c * t₂ * a₂ - c * f₂ * b₂ - c * t₃ * a₃ - c * f₃ * b₃
  have := mul_le_mul_of_nonneg_left hδ hL
  linarith

/-- **鏡像の距離での不等式**（補題 2・3(a)・5。`PROOF_I.md` §7 の「全部の対が (内)」の計算。
接地点が線分の内側という条件は、鏡像の距離で書けば要らない）。 -/
theorem mirror_bound {x₁ h₁ x₂ h₂ x₃ h₃ L s c : ℝ} (H₁ : 0 ≤ h₁) (H₂ : 0 ≤ h₂) (H₃ : 0 ≤ h₃)
    (hL : 0 ≤ L) (hs0 : 0 < s) (hs1 : s ≤ 1 / 3) (hcs : c ^ 2 + s ^ 2 = 1) :
    c * (len (x₁ - x₂) (h₁ + h₂) + len (x₁ - x₃) (h₁ + h₃) + len (x₂ - x₃) (h₂ + h₃)) +
        3 * s * L ≤
      (len x₁ h₁ + len (x₁ - L) h₁) + (len x₂ h₂ + len (x₂ - L) h₂) +
        (len x₃ h₃ + len (x₃ - L) h₃) := by
  obtain ⟨t₁, f₁, u₁, a₁, b₁, g₁⟩ := len_unit (x₁ - x₂) (h₁ + h₂)
  obtain ⟨t₂, f₂, u₂, a₂, b₂, g₂⟩ := len_unit (x₁ - x₃) (h₁ + h₃)
  obtain ⟨t₃, f₃, u₃, a₃, b₃, g₃⟩ := len_unit (x₂ - x₃) (h₂ + h₃)
  have G₁ := g₁ (by positivity)
  have G₂ := g₂ (by positivity)
  have G₃ := g₃ (by positivity)
  generalize len (x₁ - x₂) (h₁ + h₂) = r₁ at *
  generalize len (x₁ - x₃) (h₁ + h₃) = r₂ at *
  generalize len (x₂ - x₃) (h₂ + h₃) = r₃ at *
  have v₁ : (-t₁) ^ 2 + f₁ ^ 2 = 1 := by rw [neg_sq]; exact u₁
  have v₂ : (-t₂) ^ 2 + f₂ ^ 2 = 1 := by rw [neg_sq]; exact u₂
  have v₃ : (-t₃) ^ 2 + f₃ ^ 2 = 1 := by rw [neg_sq]; exact u₃
  by_cases c1 : f₁ ≤ f₂ ∧ f₁ ≤ f₃
  · exact mirror_aux hL hs0 hs1 hcs u₁ u₂ u₃ a₁ b₁ a₂ b₂ a₃ b₃ G₁ c1.1 c1.2
  by_cases c2 : f₂ ≤ f₁ ∧ f₂ ≤ f₃
  · -- 並べ替え (1,3,2)
    have := mirror_aux hL hs0 hs1 hcs u₂ u₁ v₃ a₂ b₂ a₁ b₁
      (by linarith : x₃ - x₂ = r₃ * -t₃) (by linarith : h₃ + h₂ = r₃ * f₃) G₂ c2.1 c2.2
    linarith
  · -- 並べ替え (2,3,1)
    have c3 : f₃ ≤ f₁ ∧ f₃ ≤ f₂ := by
      rw [not_and_or, not_le, not_le] at c1 c2
      constructor <;> rcases c1 with h | h <;> rcases c2 with h' | h' <;> linarith
    have := mirror_aux hL hs0 hs1 hcs u₃ v₁ v₂ a₃ b₃
      (by linarith : x₂ - x₁ = r₁ * -t₁) (by linarith : h₂ + h₁ = r₁ * f₁)
      (by linarith : x₃ - x₁ = r₂ * -t₂) (by linarith : h₃ + h₁ = r₂ * f₂) G₃ c3.1 c3.2
    linarith

/-- 鏡像の直線が底辺を切る点の重み（h = k = 0 のときは 1/2）。 -/
noncomputable def wt (h k : ℝ) : ℝ := if h + k = 0 then 1 / 2 else k / (h + k)

lemma wt_spec {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    0 ≤ wt h k ∧ wt h k ≤ 1 ∧ wt h k * h = (1 - wt h k) * k := by
  unfold wt
  split_ifs with H
  · have : h = 0 := by linarith
    have : k = 0 := by linarith
    subst_vars; norm_num
  · have : 0 < h + k := lt_of_le_of_ne (by positivity) (Ne.symm H)
    refine ⟨by positivity, (div_le_one this).2 (by linarith), ?_⟩
    field_simp; ring

lemma wt_comm (h k : ℝ) : wt k h = 1 - wt h k := by
  unfold wt
  rw [add_comm k h]
  split_ifs with H
  · norm_num
  · field_simp; ring

/-- 接地点（鏡像の直線が底辺を切る点を [0, L] に切り詰めたもの）。 -/
noncomputable def gnd (L h k x y : ℝ) : ℝ := max 0 (min L (wt h k * x + (1 - wt h k) * y))

/-- 接地点を経由する距離（[0, L] の上の点を経由する距離の最小：`rho_le`）。 -/
noncomputable def rho (L h k x y : ℝ) : ℝ :=
  len (x - gnd L h k x y) h + len (y - gnd L h k x y) k

lemma gnd_mem {L : ℝ} (hL : 0 ≤ L) (h k x y : ℝ) : 0 ≤ gnd L h k x y ∧ gnd L h k x y ≤ L :=
  ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩

lemma rho_comm (L h k x y : ℝ) : rho L k h y x = rho L h k x y := by
  have : gnd L k h y x = gnd L h k x y := by
    unfold gnd; rw [wt_comm h k]; congr 2; ring
  unfold rho; rw [this, add_comm]

lemma rho_reflect {L : ℝ} (hL : 0 ≤ L) (h k x y : ℝ) :
    rho L h k (L - x) (L - y) = rho L h k x y := by
  have : gnd L h k (L - x) (L - y) = L - gnd L h k x y := by
    unfold gnd
    rw [show wt h k * (L - x) + (1 - wt h k) * (L - y) =
      L - (wt h k * x + (1 - wt h k) * y) by ring]
    generalize wt h k * x + (1 - wt h k) * y = m
    rcases le_total m 0 with h0 | h0
    · rw [min_eq_left (by linarith), max_eq_right hL, min_eq_right (by linarith),
        max_eq_left h0, sub_zero]
    · rcases le_total L m with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h1,
          max_eq_right hL, sub_self]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h1,
          max_eq_right h0]
  unfold rho
  rw [this, show L - x - (L - gnd L h k x y) = -(x - gnd L h k x y) by ring,
    show L - y - (L - gnd L h k x y) = -(y - gnd L h k x y) by ring, len_neg, len_neg]

/-- 直線の上の鏡像の点を経由する距離は、鏡像の距離に等しい。 -/
lemma mirror_eq {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (x y : ℝ) :
    len (x - (wt h k * x + (1 - wt h k) * y)) h + len (y - (wt h k * x + (1 - wt h k) * y)) k =
      len (x - y) (h + k) := by
  obtain ⟨w0, w1, w⟩ := wt_spec hh hk
  generalize wt h k = θ at *
  have e1 : len (x - (θ * x + (1 - θ) * y)) h = (1 - θ) * len (x - y) (h + k) := by
    rw [← len_smul (by linarith)]; congr 1
    · ring
    · linarith
  have e2 : len (y - (θ * x + (1 - θ) * y)) k = θ * len (x - y) (h + k) := by
    rw [← len_smul w0, ← len_neg]; congr 1
    · ring
    · linarith
  rw [e1, e2]; ring

lemma mirror_le (h k x y τ : ℝ) : len (x - y) (h + k) ≤ len (x - τ) h + len (y - τ) k := by
  have := len_tri (x - τ) (-(y - τ)) h k
  rwa [len_neg, show x - τ + -(y - τ) = x - y by ring] at this

/-- 接地点が切り詰められていなければ、`rho` は鏡像の距離。 -/
lemma rho_inner {L h k x y : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (h0 : 0 ≤ wt h k * x + (1 - wt h k) * y) (h1 : wt h k * x + (1 - wt h k) * y ≤ L) :
    rho L h k x y = len (x - y) (h + k) := by
  have : gnd L h k x y = wt h k * x + (1 - wt h k) * y := by
    unfold gnd; rw [min_eq_right h1, max_eq_right h0]
  unfold rho; rw [this]; exact mirror_eq hh hk x y

/-- 左の端点で止まるとき。 -/
lemma rho_left {L h k x y : ℝ} (hL : 0 ≤ L) (h0 : wt h k * x + (1 - wt h k) * y ≤ 0) :
    rho L h k x y = len x h + len y k := by
  have : gnd L h k x y = 0 := by
    unfold gnd; rw [min_eq_right (by linarith), max_eq_left h0]
  unfold rho; rw [this, sub_zero, sub_zero]

private lemma rho_le_left {L h k x y τ : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hτ : 0 ≤ τ) (h0 : wt h k * x + (1 - wt h k) * y < 0) :
    rho L h k x y ≤ len (x - τ) h + len (y - τ) k := by
  rw [rho_left hL h0.le]
  have M := mirror_eq hh hk x y
  have M' := mirror_le h k x y τ
  generalize wt h k * x + (1 - wt h k) * y = m at *
  have hd : 0 < τ - m := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = -m / (τ - m) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) hd.le
  have l1 : l ≤ 1 := by rw [hl]; exact (div_le_one hd).2 (by linarith)
  have e : l * (τ - m) = -m := by rw [hl]; exact div_mul_cancel₀ _ hd.ne'
  have a1 := len_convex l0 l1 (x - m) (x - τ) h
  have a2 := len_convex l0 l1 (y - m) (y - τ) k
  rw [show (1 - l) * (x - m) + l * (x - τ) = x by linear_combination -e] at a1
  rw [show (1 - l) * (y - m) + l * (y - τ) = y by linear_combination -e] at a2
  nlinarith

/-- `rho` は、[0, L] の上のどの点を経由する距離よりも大きくない。 -/
lemma rho_le {L h k x y τ : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ L) :
    rho L h k x y ≤ len (x - τ) h + len (y - τ) k := by
  have hL : 0 ≤ L := hτ0.trans hτ1
  by_cases h0 : wt h k * x + (1 - wt h k) * y < 0
  · exact rho_le_left hL hh hk hτ0 h0
  by_cases h1 : L < wt h k * x + (1 - wt h k) * y
  · have := rho_le_left (x := L - x) (y := L - y) (τ := L - τ) hL hh hk (by linarith)
      (by nlinarith)
    rw [rho_reflect hL, show L - x - (L - τ) = -(x - τ) by ring,
      show L - y - (L - τ) = -(y - τ) by ring, len_neg, len_neg] at this
    exact this
  · rw [rho_inner hh hk (not_lt.1 h0) (not_lt.1 h1)]
    exact mirror_le h k x y τ

/-- 差（右辺 − 左辺）のうち、1 点の横座標 x に関わる部分。 -/
noncomputable def phi (L c h k l x y z : ℝ) : ℝ :=
  len x h + len (x - L) h - c * rho L h k x y - c * rho L h l x z

/-- 左の端点で止まる対があり x < 0 なら、x を右へ動かして差を真に減らせる。 -/
lemma step_left {L c h k l x y : ℝ} (z : ℝ) (hL : 0 < L) (c0 : 0 ≤ c) (c1 : c < 1)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ l) (hx : x < 0)
    (hm : wt h k * x + (1 - wt h k) * y < 0) :
    ∃ x', x < x' ∧ x' ≤ 0 ∧ phi L c h k l x' y z < phi L c h k l x y z := by
  obtain ⟨w0, w1, -⟩ := wt_spec hh hk
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε, 0 < ε ∧ ε ≤ -x ∧ ε ≤ -(wt h k * x + (1 - wt h k) * y) :=
    ⟨min (-x) (-(wt h k * x + (1 - wt h k) * y)), lt_min (by linarith) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  refine ⟨x + ε, by linarith, by linarith, ?_⟩
  have hm' : wt h k * (x + ε) + (1 - wt h k) * y ≤ 0 := by nlinarith
  unfold phi
  rw [rho_left hL.le hm.le, rho_left hL.le hm']
  obtain ⟨g0, g1⟩ := gnd_mem hL.le h l (x + ε) z
  have R := rho_le (x := x) (y := z) hh hl g0 g1
  have R' : rho L h l (x + ε) z =
    len (x + ε - gnd L h l (x + ε) z) h + len (z - gnd L h l (x + ε) z) l := rfl
  have Q := len_quad h (by linarith : x < x + ε) g1
  have A : len (x + ε) h ≤ len x h := len_mono h (by nlinarith)
  have B : len (x + ε - L) h < len (x - L) h := len_strict h (by nlinarith)
  have C : rho L h l x z - rho L h l (x + ε) z ≤ len (x - L) h - len (x + ε - L) h := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left C c0,
    mul_nonneg (sub_nonneg.2 c1.le) (sub_nonneg.2 A), mul_pos (sub_pos.2 c1) (sub_pos.2 B)]

lemma phi_reflect {L : ℝ} (hL : 0 ≤ L) (c h k l x y z : ℝ) :
    phi L c h k l (L - x) (L - y) (L - z) = phi L c h k l x y z := by
  unfold phi
  rw [rho_reflect hL, rho_reflect hL, show L - x - L = -x by ring, len_neg,
    show L - x = -(x - L) by ring, len_neg]
  ring

lemma step_right {L c h k l x y : ℝ} (z : ℝ) (hL : 0 < L) (c0 : 0 ≤ c) (c1 : c < 1)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ l) (hx : L < x)
    (hm : L < wt h k * x + (1 - wt h k) * y) :
    ∃ x', x' < x ∧ L ≤ x' ∧ phi L c h k l x' y z < phi L c h k l x y z := by
  obtain ⟨x', h1, h2, h3⟩ := step_left (x := L - x) (y := L - y) (L - z) hL c0 c1 hh hk hl
    (by linarith) (by nlinarith)
  refine ⟨L - x', by linarith, by linarith, ?_⟩
  rw [phi_reflect hL.le] at h3
  rw [← phi_reflect hL.le, sub_sub_cancel]
  exact h3

/-- 1 点ずつ動かしても差が減らない配置では、端点止まりの対は無い（`rho` ＝鏡像の距離）。 -/
lemma pair_inner {L c h k l l' x y z z' R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (c0 : 0 ≤ c) (c1 : c < 1) (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (hx : x ∈ Set.Icc (-R) (L + R)) (hy : y ∈ Set.Icc (-R) (L + R))
    (m₁ : ∀ x' ∈ Set.Icc (-R) (L + R), phi L c h k l x y z ≤ phi L c h k l x' y z)
    (m₂ : ∀ y' ∈ Set.Icc (-R) (L + R), phi L c k h l' y x z' ≤ phi L c k h l' y' x z') :
    rho L h k x y = len (x - y) (h + k) := by
  obtain ⟨w0, w1, -⟩ := wt_spec hh hk
  have E : wt k h * y + (1 - wt k h) * x = wt h k * x + (1 - wt h k) * y := by
    rw [wt_comm h k]; ring
  apply rho_inner hh hk
  · by_contra H
    push Not at H
    by_cases h0 : x < 0
    · obtain ⟨x', i1, i2, i3⟩ := step_left z hL c0 c1 hh hk hl h0 H
      exact absurd (m₁ x' ⟨by linarith [hx.1], by linarith⟩) (not_le.2 i3)
    · have h0' : y < 0 := by
        by_contra hy0
        exact absurd (add_nonneg (mul_nonneg w0 (not_lt.1 h0))
          (mul_nonneg (sub_nonneg.2 w1) (not_lt.1 hy0))) (not_le.2 H)
      obtain ⟨y', i1, i2, i3⟩ := step_left z' hL c0 c1 hk hh hl' h0' (E ▸ H)
      exact absurd (m₂ y' ⟨by linarith [hy.1], by linarith⟩) (not_le.2 i3)
  · by_contra H
    push Not at H
    by_cases h0 : L < x
    · obtain ⟨x', i1, i2, i3⟩ := step_right z hL c0 c1 hh hk hl h0 H
      exact absurd (m₁ x' ⟨by linarith, by linarith [hx.2]⟩) (not_le.2 i3)
    · have h0' : L < y := by
        by_contra hy0
        nlinarith [mul_nonneg w0 (sub_nonneg.2 (not_lt.1 h0)),
          mul_nonneg (sub_nonneg.2 w1) (sub_nonneg.2 (not_lt.1 hy0))]
      obtain ⟨y', i1, i2, i3⟩ := step_right z' hL c0 c1 hk hh hl' h0' (E ▸ H)
      exact absurd (m₂ y' ⟨by linarith, by linarith [hy.2]⟩) (not_le.2 i3)

lemma rho_continuous (L h k : ℝ) : Continuous fun v : ℝ × ℝ => rho L h k v.1 v.2 := by
  unfold rho gnd len
  fun_prop

/-- **平面の不等式 (I')、弧の sin φ ≤ 1/3 の部分**（端点止まりを含む全部の配置）。 -/
theorem plane_bound {h₁ h₂ h₃ L s c : ℝ} (x₁ x₂ x₃ : ℝ)
    (H₁ : 0 ≤ h₁) (H₂ : 0 ≤ h₂) (H₃ : 0 ≤ h₃)
    (hL : 0 < L) (hs0 : 0 < s) (hs1 : s ≤ 1 / 3) (c0 : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) :
    c * (rho L h₁ h₂ x₁ x₂ + rho L h₁ h₃ x₁ x₃ + rho L h₂ h₃ x₂ x₃) + 3 * s * L ≤
      (len x₁ h₁ + len (x₁ - L) h₁) + (len x₂ h₂ + len (x₂ - L) h₂) +
        (len x₃ h₃ + len (x₃ - L) h₃) := by
  have c1 : c < 1 := by nlinarith
  obtain ⟨R, hR⟩ : ∃ R, R = |x₁| + |x₂| + |x₃| := ⟨_, rfl⟩
  have p₁ := abs_nonneg x₁
  have p₂ := abs_nonneg x₂
  have p₃ := abs_nonneg x₃
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have M₁ : x₁ ∈ Set.Icc (-R) (L + R) :=
    ⟨by linarith [neg_abs_le x₁], by linarith [le_abs_self x₁]⟩
  have M₂ : x₂ ∈ Set.Icc (-R) (L + R) :=
    ⟨by linarith [neg_abs_le x₂], by linarith [le_abs_self x₂]⟩
  have M₃ : x₃ ∈ Set.Icc (-R) (L + R) :=
    ⟨by linarith [neg_abs_le x₃], by linarith [le_abs_self x₃]⟩
  let G : ℝ × ℝ × ℝ → ℝ := fun v =>
    (len v.1 h₁ + len (v.1 - L) h₁) + (len v.2.1 h₂ + len (v.2.1 - L) h₂) +
        (len v.2.2 h₃ + len (v.2.2 - L) h₃) -
      c * (rho L h₁ h₂ v.1 v.2.1 + rho L h₁ h₃ v.1 v.2.2 + rho L h₂ h₃ v.2.1 v.2.2)
  have hG : Continuous G := by
    have r1 : Continuous fun v : ℝ × ℝ × ℝ => rho L h₁ h₂ v.1 v.2.1 :=
      (rho_continuous L h₁ h₂).comp (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ => (v.1, v.2.1))
    have r2 : Continuous fun v : ℝ × ℝ × ℝ => rho L h₁ h₃ v.1 v.2.2 :=
      (rho_continuous L h₁ h₃).comp (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ => (v.1, v.2.2))
    have r3 : Continuous fun v : ℝ × ℝ × ℝ => rho L h₂ h₃ v.2.1 v.2.2 :=
      (rho_continuous L h₂ h₃).comp
        (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ => (v.2.1, v.2.2))
    refine Continuous.sub ?_ (continuous_const.mul ((r1.add r2).add r3))
    unfold len
    fun_prop
  obtain ⟨⟨y₁, y₂, y₃⟩, ⟨N₁, N₂, N₃⟩, hmin⟩ :=
    ((isCompact_Icc (a := -R) (b := L + R)).prod
      ((isCompact_Icc (a := -R) (b := L + R)).prod
        (isCompact_Icc (a := -R) (b := L + R)))).exists_isMinOn
      ⟨(x₁, x₂, x₃), M₁, M₂, M₃⟩ hG.continuousOn
  dsimp only at N₁ N₂ N₃
  have hmin' : ∀ v₁ ∈ Set.Icc (-R) (L + R), ∀ v₂ ∈ Set.Icc (-R) (L + R),
      ∀ v₃ ∈ Set.Icc (-R) (L + R), G (y₁, y₂, y₃) ≤ G (v₁, v₂, v₃) :=
    fun v₁ a v₂ b v₃ d => hmin (a := (v₁, v₂, v₃)) ⟨a, b, d⟩
  dsimp only [G] at hmin'
  have q₁ : ∀ v ∈ Set.Icc (-R) (L + R),
      phi L c h₁ h₂ h₃ y₁ y₂ y₃ ≤ phi L c h₁ h₂ h₃ v y₂ y₃ := by
    intro v hv; have := hmin' v hv y₂ N₂ y₃ N₃; unfold phi; linarith
  have q₂ : ∀ v ∈ Set.Icc (-R) (L + R),
      phi L c h₂ h₁ h₃ y₂ y₁ y₃ ≤ phi L c h₂ h₁ h₃ v y₁ y₃ := by
    intro v hv; have := hmin' y₁ N₁ v hv y₃ N₃; unfold phi
    rw [rho_comm L h₁ h₂ y₁ y₂, rho_comm L h₁ h₂ y₁ v]; linarith
  have q₃ : ∀ v ∈ Set.Icc (-R) (L + R),
      phi L c h₃ h₁ h₂ y₃ y₁ y₂ ≤ phi L c h₃ h₁ h₂ v y₁ y₂ := by
    intro v hv; have := hmin' y₁ N₁ y₂ N₂ v hv; unfold phi
    rw [rho_comm L h₁ h₃ y₁ y₃, rho_comm L h₁ h₃ y₁ v, rho_comm L h₂ h₃ y₂ y₃,
      rho_comm L h₂ h₃ y₂ v]; linarith
  have swap : ∀ h k l x y z, phi L c h k l x y z = phi L c h l k x z y := by
    intros; unfold phi; ring
  have e12 := pair_inner hL hR0 c0 c1 H₁ H₂ H₃ H₃ N₁ N₂ q₁ q₂
  have e13 := pair_inner hL hR0 c0 c1 H₁ H₃ H₂ H₂ N₁ N₃
    (fun v hv => by rw [swap, swap _ _ _ v]; exact q₁ v hv) q₃
  have e23 := pair_inner hL hR0 c0 c1 H₂ H₃ H₁ H₁ N₂ N₃
    (fun v hv => by rw [swap, swap _ _ _ v]; exact q₂ v hv)
    (fun v hv => by rw [swap, swap _ _ _ v]; exact q₃ v hv)
  have fin := mirror_bound (x₁ := y₁) (x₂ := y₂) (x₃ := y₃) H₁ H₂ H₃ hL.le hs0 hs1 hcs
  have := hmin' x₁ M₁ x₂ M₂ x₃ M₃
  rw [e12, e13, e23] at this
  linarith

/-- 比較三角形の座標：p = (0,0)、q = (L,0)、a = (x,h)。 -/
lemma exists_coord (a : X) {p q : X} (hD : 0 < dist p q) :
    ∃ x h : ℝ, 0 ≤ h ∧ len x h = dist a p ∧ len (x - dist p q) h = dist a q := by
  have t1 := dist_triangle a p q
  have t2 := dist_triangle a q p
  have t3 := dist_triangle p a q
  rw [dist_comm q p] at t2
  rw [dist_comm p a] at t3
  have u0 : 0 ≤ dist a p := dist_nonneg
  have v0 : 0 ≤ dist a q := dist_nonneg
  generalize dist a p = u at *
  generalize dist a q = v at *
  generalize dist p q = L at *
  obtain ⟨x, hx⟩ : ∃ x, x = (u ^ 2 - v ^ 2 + L ^ 2) / (2 * L) := ⟨_, rfl⟩
  have e : x * (2 * L) = u ^ 2 - v ^ 2 + L ^ 2 := by
    rw [hx]; exact div_mul_cancel₀ _ (by positivity)
  have b1 : x ≤ u := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * L)
    nlinarith
  have b2 : -u ≤ x := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * L)
    nlinarith
  have hn : 0 ≤ u ^ 2 - x ^ 2 := by nlinarith
  refine ⟨x, √(u ^ 2 - x ^ 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · unfold len
    rw [Real.sq_sqrt hn, show x ^ 2 + (u ^ 2 - x ^ 2) = u ^ 2 by ring, Real.sqrt_sq u0]
  · unfold len
    rw [Real.sq_sqrt hn, show (x - L) ^ 2 + (u ^ 2 - x ^ 2) = v ^ 2 by linear_combination -e,
      Real.sqrt_sq v0]

/-- 平面への還元：dist a b ≤ `rho`。使うのは接地点の比での `CN` と三角不等式だけ。 -/
lemma dist_le_rho {M : Type*} [MetricSpace M] (hM : HasCN M) {a b p q : M} (hD : 0 < dist p q)
    {x h y k : ℝ} (a1 : len x h = dist a p) (a2 : len (x - dist p q) h = dist a q)
    (b1 : len y k = dist b p) (b2 : len (y - dist p q) k = dist b q) :
    dist a b ≤ rho (dist p q) h k x y := by
  obtain ⟨g0, g1⟩ := gnd_mem hD.le h k x y
  unfold rho
  generalize gnd (dist p q) h k x y = g at *
  obtain ⟨o, ho⟩ := hM p q (g / dist p q) (by positivity) ((div_le_one hD).2 g1)
  have hg : g / dist p q * dist p q = g := div_mul_cancel₀ _ hD.ne'
  have aux : ∀ (d : M) (x h : ℝ), len x h = dist d p → len (x - dist p q) h = dist d q →
      dist d o ≤ len (x - g) h := by
    intro d x h e1 e2
    have h1 := ho d
    rw [← e1, ← e2, len_sq, len_sq] at h1
    refine le_of_sq_le' (len_nonneg _ _) ?_
    rw [len_sq]
    generalize g / dist p q = t at *
    rw [← hg]
    nlinarith
  have := dist_triangle a o b
  rw [dist_comm o b] at this
  linarith [aux a x h a1 a2, aux b y k b1 b2]

/-- **楕円の弧 (c, 3s)、0 ≤ s ≤ 1/3**（`PROOF_I.md` 定理 1）：一般の 5 点、対称性の仮定なし。 -/
theorem arc_bound {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (c s : ℝ) (c0 : 0 ≤ c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) (hcs : c ^ 2 + s ^ 2 = 1) :
    c * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + 3 * s * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  have c1 : c ≤ 1 := by nlinarith
  rcases eq_or_lt_of_le hs0 with hs | hs
  · have := tri_region a₁ a₂ a₃ p q c 0 c0 le_rfl (by linarith)
    rw [← hs]; linarith
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p q) with hD | hD
  · have := tri_region a₁ a₂ a₃ p q c 0 c0 le_rfl (by linarith)
    rw [← hD] at this ⊢; linarith
  obtain ⟨x₁, h₁, H₁, A₁, B₁⟩ := exists_coord a₁ hD
  obtain ⟨x₂, h₂, H₂, A₂, B₂⟩ := exists_coord a₂ hD
  obtain ⟨x₃, h₃, H₃, A₃, B₃⟩ := exists_coord a₃ hD
  have P := plane_bound x₁ x₂ x₃ H₁ H₂ H₃ hD hs hs1 c0 hcs
  have R12 := dist_le_rho hM hD A₁ B₁ A₂ B₂
  have R13 := dist_le_rho hM hD A₁ B₁ A₃ B₃
  have R23 := dist_le_rho hM hD A₂ B₂ A₃ B₃
  rw [A₁, B₁, A₂, B₂, A₃, B₃] at P
  rw [dist_comm a₁ a₃] at R13
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add R12 R13) R23) c0
  linarith

/-- **接点 (2√2/3, 1)、一般の 5 点**（分母を払った形。`symmetric_tangent` から対称性の仮定を
外したもの）。 -/
theorem tangent_point {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M) :
    2 * √2 * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + 3 * dist p q ≤
      3 * ((dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h := arc_bound hM a₁ a₂ a₃ p q (2 * √2 / 3) (1 / 3) (by positivity) (by norm_num) le_rfl
    (by nlinarith)
  linarith

/-- **範囲 R₁ の全体、一般の 5 点**（`PROOF_I.md` 系 2）。R₁ は (0,0)・(1,0)・(0,3) と
弧 (cos φ, 3 sin φ)、sin φ ≤ 1/3 の凸包。記録の主張の範囲 x² + z²/9 ≤ 1、2x + z ≤ 3 のうち、
接点と (0,3) を結ぶ弦の外側（1 < z の薄い部分）は、ここでは証明していない。 -/
theorem region_R1 {M : Type*} [MetricSpace M] (hM : HasCN M) (a₁ a₂ a₃ p q : M)
    (x z : ℝ) (_hx : 0 ≤ x) (hz : 0 ≤ z) (hell : x ^ 2 + z ^ 2 / 9 ≤ 1)
    (hch : 3 * x + √2 * z ≤ 3 * √2) :
    x * (dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁) + z * dist p q ≤
      (dist a₁ p + dist a₁ q) + (dist a₂ p + dist a₂ q) + (dist a₃ p + dist a₃ q) := by
  have hP : 0 ≤ dist a₁ a₂ + dist a₂ a₃ + dist a₃ a₁ := by positivity
  rcases le_total z 1 with h1 | h1
  · have hn : 0 ≤ 1 - (z / 3) ^ 2 := by nlinarith
    have hc := Real.sq_sqrt hn
    have hxc : x ≤ √(1 - (z / 3) ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h := arc_bound hM a₁ a₂ a₃ p q (√(1 - (z / 3) ^ 2)) (z / 3) (Real.sqrt_nonneg _)
      (by positivity) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right hxc hP
    linarith
  · have hz3 : z ≤ 3 := by nlinarith [sq_nonneg x]
    have h := tangent_point hM a₁ a₂ a₃ p q
    have h' := tri_region a₁ a₂ a₃ p q 0 3 le_rfl (by norm_num) (by norm_num)
    have hxc : x ≤ √2 * (3 - z) / 3 := by linarith
    have := mul_le_mul_of_nonneg_right hxc hP
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (3 - z) / 6),
      mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ (z - 1) / 2)]

end Copy

end K32

section K32Spectral

/-- `spectral_curvature` の空間 `M` は `K32.HasCN`（どの 2 点・どの比 `t ∈ [0,1]` にも `CN` を満たす点）。
区間の点 `c`（`spectral_curvature` の 4 つめの成分）を取り、`cnPt_of_between` で重みつき CN にする。
原典に無い限定：体と者の型の宇宙を `Type` に固定（`spectral_curvature` と同じ）。 -/
theorem spectral_hasCN (K : Type) [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) :
    ∃ (M : Type) (_ : MetricSpace M) (j : J → M),
      (∀ a b, dist (j a) (j b) = P.d a b) ∧ K32.HasCN M := by
  obtain ⟨M, iM, -, j, hj, hmid, -, hbet⟩ := spectral_curvature K P
  refine ⟨M, iM, j, hj, fun x y t ht0 ht1 => ?_⟩
  obtain ⟨c, -, -, h1, h2⟩ := hbet x y t ht0 ht1
  exact ⟨c, cnPt_of_between hmid ht0 ht1 h1 h2⟩

/-- **K_{3,2} の 5 点の不等式（接点 (2√2/3, 1)）を、どの spectral point にも**：
どの 5 者 `a₁ a₂ a₃ p q`（重なってもよい）でも
`2√2·(d(a₁,a₂) + d(a₂,a₃) + d(a₃,a₁)) + 3·d(p,q) ≤ 3·Σᵢ (d(aᵢ,p) + d(aᵢ,q))`。
三角不等式だけからは出ない（三角不等式から出るのは `K32.tri_region` の 3x + z ≤ 3 の範囲）。
`spectral_hasCN` の `M` に `K32.tangent_point` を当て、等長な埋め込みで `P.d` に戻す。
原典に無い限定：体と者の型の宇宙を `Type` に固定。 -/
theorem spectral_tangent_point {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) (a₁ a₂ a₃ p q : J) :
    2 * √2 * (P.d a₁ a₂ + P.d a₂ a₃ + P.d a₃ a₁) + 3 * P.d p q ≤
      3 * ((P.d a₁ p + P.d a₁ q) + (P.d a₂ p + P.d a₂ q) + (P.d a₃ p + P.d a₃ q)) := by
  obtain ⟨M, _, j, hj, hM⟩ := spectral_hasCN K P
  have := K32.tangent_point hM (j a₁) (j a₂) (j a₃) (j p) (j q)
  simpa only [hj] using this

/-- **範囲 R₁ の全体を、どの spectral point にも**：`0 ≤ x`、`0 ≤ z`、`x² + z²/9 ≤ 1`、
`3x + √2·z ≤ 3√2` なら、どの 5 者でも `x·周長 + z·d(p,q) ≤ Σᵢ (d(aᵢ,p) + d(aᵢ,q))`。
`K32.region_R1` を `spectral_hasCN` の `M` に当てたもの。原典に無い限定：宇宙を `Type` に固定。 -/
theorem spectral_region_R1 {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) (a₁ a₂ a₃ p q : J) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hell : x ^ 2 + z ^ 2 / 9 ≤ 1) (hch : 3 * x + √2 * z ≤ 3 * √2) :
    x * (P.d a₁ a₂ + P.d a₂ a₃ + P.d a₃ a₁) + z * P.d p q ≤
      (P.d a₁ p + P.d a₁ q) + (P.d a₂ p + P.d a₂ q) + (P.d a₃ p + P.d a₃ q) := by
  obtain ⟨M, _, j, hj, hM⟩ := spectral_hasCN K P
  have := K32.region_R1 hM (j a₁) (j a₂) (j a₃) (j p) (j q) x z hx hz hell hch
  simpa only [hj] using this

variable (K) in
/-- 三角形の 3 本の線（各大きさ `m`）と背の線（大きさ `k`）：
`(E_{a₁a₂}(m) ⊗ E_{a₂a₃}(m) ⊗ E_{a₃a₁}(m)) ⊗ E_{pq}(k)`。 -/
def k32Tgt (a₁ a₂ a₃ p q : J) (m k : ℕ) :=
  tprod (tprod (tprod (wire K a₁ a₂ m) (wire K a₂ a₃ m)) (wire K a₃ a₁ m)) (wire K p q k)

variable (K) in
/-- K_{3,2} の 6 本の線の束（各大きさ `n`）：`⊗_{i=1,2,3} (E_{aᵢp}(n) ⊗ E_{aᵢq}(n))`。 -/
def k32Bundle (a₁ a₂ a₃ p q : J) (n : ℕ) :=
  tprod (tprod (tprod (wire K a₁ p n) (wire K a₁ q n)) (tprod (wire K a₂ p n) (wire K a₂ q n)))
    (tprod (wire K a₃ p n) (wire K a₃ q n))

/-- 値：`F(k32Tgt m k) = m^{周長}·k^{d(p,q)}`（`m, k ≥ 1`）。 -/
theorem SpectralPoint.F_k32Tgt (P : SpectralPoint K J) (a₁ a₂ a₃ p q : J) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    P.F (k32Tgt K a₁ a₂ a₃ p q m k) =
      (m : ℝ) ^ (P.d a₁ a₂ + P.d a₂ a₃ + P.d a₃ a₁) * (k : ℝ) ^ P.d p q := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [k32Tgt, P.mul, P.F_wire_eq_rpow _ _ hm, P.F_wire_eq_rpow _ _ hk,
    Real.rpow_add hm0]

/-- 値：`F(k32Bundle n) = n^{6 本の和}`（`n ≥ 1`）。 -/
theorem SpectralPoint.F_k32Bundle (P : SpectralPoint K J) (a₁ a₂ a₃ p q : J) {n : ℕ}
    (hn : 1 ≤ n) :
    P.F (k32Bundle K a₁ a₂ a₃ p q n) =
      (n : ℝ) ^ ((P.d a₁ p + P.d a₁ q) + (P.d a₂ p + P.d a₂ q) + (P.d a₃ p + P.d a₃ q)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [k32Bundle, P.mul, P.F_wire_eq_rpow _ _ hn, Real.rpow_add hn0]

/-- **K_{3,2} の取り出し（テンソルの定理）**：者 `a₁ a₂ a₃ p q`（重なってもよい）、`n ≥ 2`、`m, k ≥ 1` で、
`(x, z) := (log_n m, log_n k)` が範囲 R₁（`x² + z²/9 ≤ 1`、`3x + √2·z ≤ 3√2`。`x, z ≥ 0` は自動）に入るなら、
三角形の 3 本の線（大きさ `m`）と背の線（大きさ `k`）は、6 本の線の束（大きさ `n`）に漸近的に制限される。

筋：どの spectral point でも `F(Tgt) = m^{周長}·k^{d(p,q)} = n^{x·周長 + z·d(p,q)}`、
`F(束) = n^{Σ}`、`spectral_region_R1` で指数を比べ、双対定理 `asymp_restricts_iff` で漸近制限にする。

`AsympRestricts` の意味（定義どおり）：ある列 `x_N`（`Subexp`：指数より遅く増える）があって、
すべての `N` で `Tgt` の `N` 乗が、**全員が共有する対角テンソル `diag univ (x_N)`（触媒）** と
束の `N` 乗の積の制限。触媒を外した形は示していない。

流れとの比較（注記。Lean では示していない）：線を割って付け替えるだけ（流れ）で作れるのは
`3x + z ≤ 3`（距離の側では `K32.tri_region` に当たる）までと見込まれる。この定理は `z = 1` で
`x = 2√2/3 ≈ 0.943 > 2/3` まで届く（`k32_extraction_tangent`）。「流れで作れるのは 3x + z ≤ 3 まで」は
Lean では示していない。

原典に無い限定：体と者の型の宇宙を `Type` に固定、`[Nontrivial J]`（双対定理の仮定）。
者が互いに異なることは仮定していない（重なっても成り立つ）。 -/
theorem k32_extraction {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    [Nontrivial J] (a₁ a₂ a₃ p q : J) {n m k : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hell : Real.logb n m ^ 2 + Real.logb n k ^ 2 / 9 ≤ 1)
    (hch : 3 * Real.logb n m + √2 * Real.logb n k ≤ 3 * √2) :
    AsympRestricts (k32Tgt K a₁ a₂ a₃ p q m k) (k32Bundle K a₁ a₂ a₃ p q n) := by
  rw [asymp_restricts_iff]
  intro P
  rw [P.F_k32Tgt _ _ _ _ _ hm hk, P.F_k32Bundle _ _ _ _ _ (by omega)]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 ≤ Real.logb n m := Real.logb_nonneg hn1 hm1
  have hz : 0 ≤ Real.logb n k := Real.logb_nonneg hn1 hk1
  have hR := spectral_region_R1 P a₁ a₂ a₃ p q _ _ hx hz hell hch
  have em : (m : ℝ) = (n : ℝ) ^ Real.logb n m :=
    (Real.rpow_logb hn0 hn1.ne' (by linarith)).symm
  have ek : (k : ℝ) = (n : ℝ) ^ Real.logb n k :=
    (Real.rpow_logb hn0 hn1.ne' (by linarith)).symm
  calc (m : ℝ) ^ (P.d a₁ a₂ + P.d a₂ a₃ + P.d a₃ a₁) * (k : ℝ) ^ P.d p q
      = (n : ℝ) ^ (Real.logb n m * (P.d a₁ a₂ + P.d a₂ a₃ + P.d a₃ a₁) +
          Real.logb n k * P.d p q) := by
        rw [Real.rpow_add hn0, Real.rpow_mul hn0.le, Real.rpow_mul hn0.le, ← em, ← ek]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1.le hR

/-- **接点の系**：`n ≥ 2`、`1 ≤ m`、`1 ≤ k ≤ n`、`m ≤ n^{2√2/3}` なら取り出せる
（`(x, z) ≤ (2√2/3, 1)` は R₁ に入る：`x² + z²/9 ≤ 8/9 + 1/9`、`3x + √2 z ≤ 2√2 + √2`）。
限定と触媒の注記は `k32_extraction` と同じ。 -/
theorem k32_extraction_tangent {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    [Nontrivial J] (a₁ a₂ a₃ p q : J) {n m k : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hmn : (m : ℝ) ≤ (n : ℝ) ^ (2 * √2 / 3)) :
    AsympRestricts (k32Tgt K a₁ a₂ a₃ p q m k) (k32Bundle K a₁ a₂ a₃ p q n) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : Real.logb n m ≤ 2 * √2 / 3 := (Real.logb_le_iff_le_rpow hn1 hm0).2 hmn
  have hz : Real.logb n k ≤ 1 :=
    (Real.logb_le_iff_le_rpow hn1 hk0).2 (by rw [Real.rpow_one]; exact_mod_cast hkn)
  have hx0 : 0 ≤ Real.logb n m := Real.logb_nonneg hn1 (by exact_mod_cast hm)
  have hz0 : 0 ≤ Real.logb n k := Real.logb_nonneg hn1 (by exact_mod_cast hk)
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  refine k32_extraction a₁ a₂ a₃ p q hn hm hk ?_ ?_
  · have h1 : Real.logb n m ^ 2 ≤ (2 * √2 / 3) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    have h2 : Real.logb n k ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hz hs0]

/-- **もっとも単純な系（背の線を同じ大きさで取り出す）**：`n ≥ 2`、`1 ≤ m ≤ n^{2√2/3}` なら
`k32Tgt m n` は `k32Bundle n` に漸近的に制限される。限定と触媒の注記は `k32_extraction` と同じ。 -/
theorem k32_extraction_same {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    [Nontrivial J] (a₁ a₂ a₃ p q : J) {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hmn : (m : ℝ) ≤ (n : ℝ) ^ (2 * √2 / 3)) :
    AsympRestricts (k32Tgt K a₁ a₂ a₃ p q m n) (k32Bundle K a₁ a₂ a₃ p q n) :=
  k32_extraction_tangent a₁ a₂ a₃ p q hn hm (by omega) le_rfl hmn

/-! ### 冪を取らない形 -/

/-- 線の冪：`E(q^N)` は `E(q)` の `N` 乗の制限。 -/
theorem wire_pow_restricts_tpow (x y : J) (q N : ℕ) :
    Restricts (wire K x y (q ^ N)) (tpow (wire K x y q) N) := by
  induction N with
  | zero =>
    rw [pow_zero]
    exact restricts_of_select _ _ (fun _ _ => ⟨0, Nat.one_pos⟩) fun i => by
      simp only [wire, diag_one_apply]; rfl
  | succ N ih =>
    rw [pow_succ]
    exact restricts_trans (diag_mul_restricts_s {x, y} (q ^ N) q)
      (Restricts.tprod ih (restricts_refl _))

/-- 線の冪の逆：`E(q)` の `N` 乗は `E(q^N)` の制限。 -/
theorem tpow_wire_restricts (x y : J) (q N : ℕ) :
    Restricts (tpow (wire K x y q) N) (wire K x y (q ^ N)) :=
  tpow_diag_restricts {x, y} q N

/-- 積の冪：`(A ⊗ B)^N` は `A^N ⊗ B^N` の制限。 -/
theorem tpow_tprod_restricts {n m : J → ℕ} (A : Tensor K n) (B : Tensor K m) (N : ℕ) :
    Restricts (tpow (tprod A B) N) (tprod (tpow A N) (tpow B N)) := by
  induction N with
  | zero => exact restricts_unit_tprod (unitT K)
  | succ N ih =>
    exact restricts_trans (Restricts.tprod ih (restricts_refl _))
      (tprod_interchange_restricts _ _ _ _)

/-- 積の冪の逆：`A^N ⊗ B^N` は `(A ⊗ B)^N` の制限。 -/
theorem tprod_tpow_restricts {n m : J → ℕ} (A : Tensor K n) (B : Tensor K m) (N : ℕ) :
    Restricts (tprod (tpow A N) (tpow B N)) (tpow (tprod A B) N) := by
  induction N with
  | zero => exact unit_tprod_restricts (unitT K)
  | succ N ih =>
    exact restricts_trans (tprod_interchange_restricts _ _ _ _)
      (Restricts.tprod ih (restricts_refl _))

/-- `k32Tgt (m^N) (k^N)` は `k32Tgt m k` の `N` 乗の制限。 -/
theorem k32Tgt_pow_restricts (a₁ a₂ a₃ p q : J) (m k N : ℕ) :
    Restricts (k32Tgt K a₁ a₂ a₃ p q (m ^ N) (k ^ N)) (tpow (k32Tgt K a₁ a₂ a₃ p q m k) N) := by
  unfold k32Tgt
  refine restricts_trans (Restricts.tprod (Restricts.tprod (Restricts.tprod
    (wire_pow_restricts_tpow _ _ _ N) (wire_pow_restricts_tpow _ _ _ N))
    (wire_pow_restricts_tpow _ _ _ N)) (wire_pow_restricts_tpow _ _ _ N)) ?_
  refine restricts_trans (Restricts.tprod (Restricts.tprod (tprod_tpow_restricts _ _ N)
    (restricts_refl _)) (restricts_refl _)) ?_
  refine restricts_trans (Restricts.tprod (tprod_tpow_restricts _ _ N) (restricts_refl _)) ?_
  exact tprod_tpow_restricts _ _ N

/-- `k32Bundle n` の `N` 乗は `k32Bundle (n^N)` の制限。 -/
theorem k32Bundle_tpow_restricts (a₁ a₂ a₃ p q : J) (n N : ℕ) :
    Restricts (tpow (k32Bundle K a₁ a₂ a₃ p q n) N) (k32Bundle K a₁ a₂ a₃ p q (n ^ N)) := by
  unfold k32Bundle
  have hpair : ∀ a : J, Restricts (tpow (tprod (wire K a p n) (wire K a q n)) N)
      (tprod (wire K a p (n ^ N)) (wire K a q (n ^ N))) := fun a =>
    restricts_trans (tpow_tprod_restricts _ _ N)
      (Restricts.tprod (tpow_wire_restricts _ _ _ N) (tpow_wire_restricts _ _ _ N))
  refine restricts_trans (tpow_tprod_restricts _ _ N) (Restricts.tprod ?_ (hpair a₃))
  exact restricts_trans (tpow_tprod_restricts _ _ N) (Restricts.tprod (hpair a₁) (hpair a₂))

/-- **K_{3,2} の取り出し、冪を取らない形**：`k32_extraction` の条件のもとで、ある列 `x_N`
（`Subexp`：指数より遅く増える）があって、すべての `N` で、三角形の 3 本の線（大きさ `m^N`）と
背の線（大きさ `k^N`）のテンソルが、6 本の線の束（大きさ `n^N`）と、全員が共有する対角テンソル
`diag univ (x_N)`（触媒）の積の制限になる。限定と注記は `k32_extraction` と同じ。 -/
theorem k32_extraction_unpowered {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    [Nontrivial J] (a₁ a₂ a₃ p q : J) {n m k : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hell : Real.logb n m ^ 2 + Real.logb n k ^ 2 / 9 ≤ 1)
    (hch : 3 * Real.logb n m + √2 * Real.logb n k ≤ 3 * √2) :
    ∃ x : ℕ → ℕ, Duality.StrassenPreorder.Subexp x ∧ ∀ N,
      Restricts (k32Tgt K a₁ a₂ a₃ p q (m ^ N) (k ^ N))
        (tprod (diag K (Finset.univ : Finset J) (x N)) (k32Bundle K a₁ a₂ a₃ p q (n ^ N))) := by
  obtain ⟨x, hx, h⟩ := k32_extraction (K := K) a₁ a₂ a₃ p q hn hm hk hell hch
  refine ⟨x, hx, fun N => ?_⟩
  exact restricts_trans (k32Tgt_pow_restricts a₁ a₂ a₃ p q m k N)
    (restricts_trans (h N) (Restricts.tprod (restricts_refl _)
      (k32Bundle_tpow_restricts a₁ a₂ a₃ p q n N)))

end K32Spectral

/-! ## 木でない 4 点（PLAN_REALIZE.md §5.1 の R0・R1）

`PLAN_REALIZE.md` の記号で (P1)〜(P6) の含意のうち、**ここで証明したのは R0（(P3) ⇒ (P4) ⇒ (P1)、
(P2) の最小形 ⇒ (P1)）と R1（3 者の検定）だけ**。表：

| 含意 | ここでの状態 |
|---|---|
| (P3) ⇒ (P6)、(P4) ⇒ ω ≥ 12(3−2√2) | 既存（`omega_of_thin_book`・`omega_of_halfbook`） |
| (P3) ⇒ (P1) | **証明済**（`nonTree_of_book5`） |
| (P3) ⇒ (P4) | **証明済**（`halfbook_of_book5`、延長で背の中点を足す） |
| (P4) ⇒ (P1) | **証明済**（`nonTree_of_halfbook`） |
| 単位正方形（(P2) の最小形）⇒ (P1) | **証明済**（`nonTree_of_euclid_square`） |
| 3 者の検定 ⇒ (P1) | **証明済**（`nonTree_of_F_gt_gromov`） |
| (P1) ⇒ (P2)（相手の (甲)） | **未証明**（相手の主張文 `spectralPlane_of_fourPointDefect`） |
| (P2) ⇒ (P3)（相手の (乙)） | **未証明**（相手の主張文 `exists_book_prices_of_flat`） |
| (P1) そのもの（相手の (丙)） | **未証明**（相手は外の計算量の下界からの背理法） |

とくに「木でない 4 点から本が出る」（逆向き、相手の (甲)(乙)）は**ここでは証明していない**。 -/

section NonTree

open Finset OneIndex

/-- **木でない 4 点**：4 者 `a b z w` が木の四点条件を真に破る。
`max (d(a,z) + d(b,w)) (d(a,w) + d(b,z)) < d(a,b) + d(z,w)`。 -/
def NonTree4 {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) (a b z w : J) : Prop :=
  max (P.d a z + P.d b w) (P.d a w + P.d b z) < P.d a b + P.d z w

/-- 木の四点条件（`CrossingTree.lean` の `FourPoint` を関数 `d` の述語として書いたもの）。 -/
def FourPointD {J : Type*} (d : J → J → ℝ) : Prop :=
  ∀ a b c e : J, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

theorem not_fourPoint_of_nonTree4 {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    {P : SpectralPoint K J} {a b z w : J} (h : NonTree4 P a b z w) : ¬ FourPointD P.d :=
  fun hfp => absurd (hfp a b z w) (not_le.mpr h)

/-- 三脚の足の長さ（Gromov 積）：`gromov P a b c = (d(a,b) + d(a,c) − d(b,c))/2`。 -/
noncomputable def gromov {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) (a b c : J) : ℝ := (P.d a b + P.d a c - P.d b c) / 2

theorem gromov_nonneg {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) (a b c : J) : 0 ≤ gromov P a b c := by
  have := spectral_triangle P b a c
  have h1 := P.d_comm b a
  unfold gromov; linarith

/-- 半分の本：三脚（先端 `a₁ a₂ a₃`、中心 `c`）と、`d(c,p) = s`、`d(aᵢ,p)² ≤ h² + s²` の者 `p`。
`omega_of_halfbook` の仮定の束と同じ形。 -/
def HalfBook {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) (a₁ a₂ a₃ c p : J) (h s : ℝ) : Prop :=
  P.d a₁ a₂ = 2 * h ∧ P.d a₁ a₃ = 2 * h ∧ P.d a₂ a₃ = 2 * h ∧
  P.d a₁ c = h ∧ P.d a₂ c = h ∧ P.d a₃ c = h ∧ P.d c p = s ∧
  P.d a₁ p ^ 2 ≤ h ^ 2 + s ^ 2 ∧ P.d a₂ p ^ 2 ≤ h ^ 2 + s ^ 2 ∧ P.d a₃ p ^ 2 ≤ h ^ 2 + s ^ 2

/-! ### R0：本から木でない 4 点 -/

/-- **R0-1（(P3) ⇒ (P1)）**：Book5(h, s)（`h > 0`、`s > 0`）なら 4 者 `a₁ a₂ p q` が木でない。
選んだ 4 点は「先端 2 つ」対「背 2 つ」：`d(a₁,a₂) + d(p,q) = 2h + 2s`、
`d(a₁,p) + d(a₂,q) = d(a₁,q) + d(a₂,p) = 2√(h² + s²) < 2h + 2s`。 -/
theorem nonTree_of_book5 {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J} {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hB : Book5 P a₁ a₂ a₃ p q h s) : NonTree4 P a₁ a₂ p q := by
  obtain ⟨d12, -, -, d1p, d2p, -, d1q, d2q, -, dpq⟩ := hB
  have hr : Real.sqrt (h ^ 2 + s ^ 2) < h + s := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  unfold NonTree4
  rw [d12, dpq, d1p, d2q, d1q, d2p, max_self]
  linarith

/-- **R0-2（(P4) ⇒ (P1)）**：半分の本（`h > 0`、`s > 0`）なら 4 者 `a₁ a₂ c p` が木でない。
選んだ 4 点は「先端 2 つ」対「中心と `p`」：`d(a₁,a₂) + d(c,p) = 2h + s`、
`d(a₁,c) + d(a₂,p) = h + d(a₂,p) < h + (h + s)`（`d(aᵢ,p) ≤ √(h²+s²) < h + s` による）。 -/
theorem nonTree_of_halfbook {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ c p : J} {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hH : HalfBook P a₁ a₂ a₃ c p h s) : NonTree4 P a₁ a₂ c p := by
  obtain ⟨d12, -, -, d1c, d2c, -, dcp, d1p, d2p, -⟩ := hH
  have lt : ∀ x : ℝ, x ^ 2 ≤ h ^ 2 + s ^ 2 → x < h + s := by
    intro x hx
    by_contra hc
    push_neg at hc
    nlinarith [mul_le_mul hc hc (by linarith) (by linarith)]
  unfold NonTree4
  rw [d12, dcp, d1c, d2c]
  have := lt _ d1p
  have := lt _ d2p
  exact max_lt (by linarith) (by linarith)

/-- **R0-3（(P3) ⇒ (P4)）**：Book5(h, s)（`h > 0`、`s > 0`）なら、背の中点 `none` を足した延長
`P'`（`midpoint_extension`）で半分の本になる。中心の距離 `d(aᵢ, none) = h` は `book5_center`。
原典に無い限定：新しい者の型を `Option J` に固定、体と者の型の宇宙は `Type`（`book5_center` と同じ）。 -/
theorem halfbook_of_book5 {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J} {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hB : Book5 P a₁ a₂ a₃ p q h s) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      HalfBook P' (some a₁) (some a₂) (some a₃) none (some p) h s := by
  have hB' := hB
  obtain ⟨d12, d13, d23, d1p, d2p, d3p, d1q, d2q, d3q, dpq⟩ := hB
  have hpq : p ≠ q := by
    intro e; rw [e, P.d_self] at dpq; linarith
  obtain ⟨P1, e1, k1, k2, -⟩ := geodesic_extension P hpq (t := 1 / 2) (by norm_num) (by norm_num)
  have c1p : P1.d (some p) none = s := by rw [k1, dpq]; ring
  have c1q : P1.d none (some q) = s := by rw [k2, dpq]; ring
  have hB1 : Book5 P1 (some a₁) (some a₂) (some a₃) (some p) (some q) h s := by
    simp only [Book5, e1.d_some]; exact hB'
  obtain ⟨g1, g2, g3⟩ := book5_center P1 hh hB1 c1p c1q
  have hsq : Real.sqrt (h ^ 2 + s ^ 2) ^ 2 = h ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨P1, e1, ?_⟩
  refine ⟨by rw [e1.d_some]; exact d12, by rw [e1.d_some]; exact d13, by rw [e1.d_some]; exact d23,
    g1, g2, g3, by rw [P1.d_comm]; exact c1p, ?_, ?_, ?_⟩ <;>
  · rw [e1.d_some]; first | rw [d1p] | rw [d2p] | rw [d3p]
    exact hsq.le

/-- **R0-4（まとめ、`realize_chain`）**：本の 5 点（`h > 0`、`s > 0`）⇒ 半分の本 ⇒ 木でない 4 点。
含意の表は節の冒頭の docstring。原典に無い限定は `halfbook_of_book5` と同じ。 -/
theorem realize_chain {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ p q : J} {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hB : Book5 P a₁ a₂ a₃ p q h s) :
    NonTree4 P a₁ a₂ p q ∧ ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      HalfBook P' (some a₁) (some a₂) (some a₃) none (some p) h s ∧
      NonTree4 P' (some a₁) (some a₂) none (some p) := by
  refine ⟨nonTree_of_book5 P hh hs hB, ?_⟩
  obtain ⟨P', hext, hH⟩ := halfbook_of_book5 P hh hs hB
  exact ⟨P', hext, hH, nonTree_of_halfbook P' hh hs hH⟩

/-- **R0-5（長方形）**：`d(a,z) = d(b,w) = x`、`d(a,w) = d(b,z) = y` の 4 者で、
対角線の和が `2·max(x, y)` を真に超えるなら木でない（PLAN_REALIZE.md §3.3 の「(P1) の最小の形」）。 -/
theorem nonTree_of_rect {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a b z w : J} {x y : ℝ}
    (daz : P.d a z = x) (dbw : P.d b w = x) (daw : P.d a w = y) (dbz : P.d b z = y)
    (hdiag : 2 * max x y < P.d a b + P.d z w) : NonTree4 P a b z w := by
  unfold NonTree4
  rw [daz, dbw, daw, dbz]
  have h1 := le_max_left x y
  have h2 := le_max_right x y
  exact max_lt (by linarith) (by linarith)

/-- **R0-6（辺 1 の正方形）**：辺の 4 本が `1` で、対角線の和が `2` を真に超える 4 者は木でない。 -/
theorem nonTree_of_square {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a b z w : J}
    (daz : P.d a z = 1) (dbw : P.d b w = 1) (daw : P.d a w = 1) (dbz : P.d b z = 1)
    (hdiag : 2 < P.d a b + P.d z w) : NonTree4 P a b z w :=
  nonTree_of_rect P daz dbw daw dbz (by rw [max_self]; linarith)

/-- **R0-7（(P2) の最小形 ⇒ (P1)）**：4 者の距離が Euclid の平面の単位正方形の距離の `r` 倍
（`r > 0`、`a = (0,0)`、`b = (1,1)`、`z = (1,0)`、`w = (0,1)`）なら木でない。
辺は `r`、対角線は `r√2` で、`2r√2 > 2r`。
PLAN_REALIZE.md §0 の訂正のとおり、(P2) は 4 点以上でないと空虚（3 点ではいつでも木）。 -/
theorem nonTree_of_euclid_square {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a b z w : J} {r : ℝ} (hr : 0 < r)
    (f : J → EuclideanSpace ℝ (Fin 2))
    (hf : ∀ u ∈ ({a, b, z, w} : Finset J), ∀ v ∈ ({a, b, z, w} : Finset J),
      P.d u v = r * dist (f u) (f v))
    (fa : f a = !₂[0, 0]) (fb : f b = !₂[1, 1]) (fz : f z = !₂[1, 0]) (fw : f w = !₂[0, 1]) :
    NonTree4 P a b z w := by
  have dist_eq : ∀ x₁ x₂ y₁ y₂ : ℝ, dist (!₂[x₁, x₂]) (!₂[y₁, y₂]) =
      Real.sqrt ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := by
    intro x₁ x₂ y₁ y₂
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have s2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have m : ∀ {u : J}, u = a ∨ u = b ∨ u = z ∨ u = w → u ∈ ({a, b, z, w} : Finset J) := by
    intro u hu; simp only [mem_insert, mem_singleton]; exact hu
  refine nonTree_of_rect P (x := r) (y := r) ?_ ?_ ?_ ?_ ?_
  · rw [hf a (m (by simp)) z (m (by simp)), fa, fz, dist_eq]; norm_num
  · rw [hf b (m (by simp)) w (m (by simp)), fb, fw, dist_eq]; norm_num
  · rw [hf a (m (by simp)) w (m (by simp)), fa, fw, dist_eq]; norm_num
  · rw [hf b (m (by simp)) z (m (by simp)), fb, fz, dist_eq]; norm_num
  · rw [hf a (m (by simp)) b (m (by simp)), hf z (m (by simp)) w (m (by simp)), fa, fb, fz, fw,
      dist_eq, dist_eq, max_self]
    norm_num
    nlinarith

/-! ### R1：3 者の検定（テンソルの値段から木でない 4 点）

`F_place_move`（印の添字を者から者へ動かす評価）を 3 回当てて、3 者の上のテンソルの値段を
「中心までの距離」で抑える。中心が在れば `F(t) ≤ ∏ mᵢ^{aᵢ}`（`F_le_of_tripod_center`）。
対偶で、`F(t)` がそれを超えるなら中心は無く、延長で足した点が木でない 4 点を作る
（`nonTree_of_F_gt_gromov`）。 -/

/-- 者 `X` の脚を「印の添字」として取り出したテンソル（`X` の脚の大きさが印の大きさ）。 -/
def legOut {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J] {n : J → ℕ}
    (T : Tensor K n) (X : J) : MTensor K (Function.update n X 1) (n X) :=
  fun o k => T (fun j => if h : j = X then Fin.cast (congrArg n h.symm) k
    else Fin.cast (Function.update_of_ne h 1 n) (o j))

theorem place_legOut_restricts {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    {n : J → ℕ} (T : Tensor K n) (X : J) : Restricts (place (legOut T X) X) T := by
  refine restricts_of_comp _ _ (fun j x => ⟨((finProdFinEquiv.symm x).1 : ℕ) +
      ((finProdFinEquiv.symm x).2 : ℕ), ?_⟩) (fun i' => ?_)
  · generalize finProdFinEquiv.symm x = y
    have h1 := y.1.2
    have h2 := y.2.2
    by_cases hj : j = X
    · subst hj; simp [diagShape] at h1 h2 ⊢; omega
    · simp [diagShape, hj] at h1 h2 ⊢; omega
  · simp only [place, legOut]
    congr 1
    funext j
    apply Fin.ext
    by_cases hj : j = X
    · subst hj
      have h1 := (finProdFinEquiv.symm (i' j)).1.2
      simp at h1
      simp [h1]
    · have h2 : ((finProdFinEquiv.symm (i' j)).2 : ℕ) = 0 :=
        val_zero_of_not_mem (S := {X}) (by simpa using hj) _
      simp [hj, diagShape]
      exact h2

theorem restricts_place_legOut {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    {n : J → ℕ} (T : Tensor K n) (X : J) : Restricts T (place (legOut T X) X) := by
  refine restricts_of_comp _ _ (fun j k => finProdFinEquiv
      (⟨if j = X then 0 else (k : ℕ), ?_⟩, ⟨if j = X then (k : ℕ) else 0, ?_⟩)) (fun i' => ?_)
  · by_cases hj : j = X
    · subst hj; simp
    · simp [hj]
  · by_cases hj : j = X
    · subst hj; simp [diagShape]
    · simp [hj, diagShape]
  · simp only [place, legOut]
    congr 1
    funext j
    apply Fin.ext
    by_cases hj : j = X
    · subst hj; simp
    · simp [hj]

/-- 者 `X` の脚を者 `Y` へ動かす評価：`F(T) ≤ (n X)^{d(X,Y)} · F(T の X の脚を Y に置いたもの)`。 -/
theorem F_le_legMove {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {n : J → ℕ} (T : Tensor K n) {X Y : J} (hXY : X ≠ Y)
    (hX : 1 ≤ n X) :
    P.F T ≤ (n X : ℝ) ^ P.d X Y * P.F (place (legOut T X) Y) := by
  have e : P.F T = P.F (place (legOut T X) X) :=
    le_antisymm (P.mono _ _ (restricts_place_legOut T X)) (P.mono _ _ (place_legOut_restricts T X))
  rw [e]; exact P.F_place_move hXY hX _

theorem legMove_shape_ne {J : Type*} [DecidableEq J] (n : J → ℕ) {X Y j : J} (hjX : j ≠ X)
    (hjY : j ≠ Y) : Function.update n X 1 j * diagShape ({Y} : Finset J) (n X) j = n j := by
  simp [diagShape, hjX, hjY]

theorem legMove_shape_one {J : Type*} [DecidableEq J] (n : J → ℕ) {X Y j : J}
    (hjY : j ≠ Y) (h : j = X ∨ n j = 1) :
    Function.update n X 1 j * diagShape ({Y} : Finset J) (n X) j = 1 := by
  by_cases hjX : j = X
  · subst hjX; simp [diagShape, hjY]
  · rcases h with h | h
    · exact absurd h hjX
    · simp [diagShape, hjX, hjY, h]

/-- **3 者の上のテンソルの値段を、1 点 `o` までの距離で抑える**：脚が `a₁, a₂, a₃` にしか無い
テンソル `T`（形 `m₁ × m₂ × m₃`）について `F(T) ≤ m₁^{d(a₁,o)} m₂^{d(a₂,o)} m₃^{d(a₃,o)}`。
3 本の脚を順に `o` へ動かし（`F_le_legMove`）、全部の脚が `o` に乗ったテンソルは
`o` だけが非自明なので値段 `≤ 1`（`restricts_unit_of_local`）。
原典に無い限定：`a₁ a₂ a₃ o` は相異なる（`F_place_move` の仮定による）。 -/
theorem F_le_tripod {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ o : J} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1o : a₁ ≠ o) (h2o : a₂ ≠ o) (h3o : a₃ ≠ o)
    {n : J → ℕ} (T : Tensor K n) (hn : ∀ j, j ≠ a₁ → j ≠ a₂ → j ≠ a₃ → n j = 1)
    (h1 : 1 ≤ n a₁) (h2 : 1 ≤ n a₂) (h3 : 1 ≤ n a₃) :
    P.F T ≤ (n a₁ : ℝ) ^ P.d a₁ o * (n a₂ : ℝ) ^ P.d a₂ o * (n a₃ : ℝ) ^ P.d a₃ o := by
  have s12 := legMove_shape_ne n (X := a₁) (Y := o) h12.symm h2o
  have s13 := legMove_shape_ne n (X := a₁) (Y := o) h13.symm h3o
  set T₁ := place (legOut T a₁) o with hT₁
  set T₂ := place (legOut T₁ a₂) o with hT₂
  set T₃ := place (legOut T₂ a₃) o with hT₃
  have k1 := F_le_legMove P T h1o h1
  have k2 := F_le_legMove P T₁ h2o (by simp only [s12]; exact h2)
  have k3 := F_le_legMove P T₂ h3o (by
    simp only [legMove_shape_ne _ h23.symm h3o, s13]; exact h3)
  simp only [s12] at k2
  simp only [legMove_shape_ne _ h23.symm h3o, s13] at k3
  have k4 : P.F T₃ ≤ 1 := by
    have := P.mono _ _ (restricts_unit_of_local o (fun j hj => by
      refine legMove_shape_one _ hj ?_
      by_cases j3 : j = a₃
      · exact Or.inl j3
      · refine Or.inr (legMove_shape_one _ hj ?_)
        by_cases j2 : j = a₂
        · exact Or.inl j2
        · refine Or.inr (legMove_shape_one _ hj ?_)
          by_cases j1 : j = a₁
          · exact Or.inl j1
          · exact Or.inr (hn j j1 j2 j3)) T₃)
    rwa [P.unit] at this
  have p1 : (0 : ℝ) ≤ (n a₁ : ℝ) ^ P.d a₁ o := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have p2 : (0 : ℝ) ≤ (n a₂ : ℝ) ^ P.d a₂ o := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have p3 : (0 : ℝ) ≤ (n a₃ : ℝ) ^ P.d a₃ o := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc P.F T ≤ (n a₁ : ℝ) ^ P.d a₁ o * P.F T₁ := k1
    _ ≤ (n a₁ : ℝ) ^ P.d a₁ o * ((n a₂ : ℝ) ^ P.d a₂ o * P.F T₂) :=
        mul_le_mul_of_nonneg_left k2 p1
    _ ≤ (n a₁ : ℝ) ^ P.d a₁ o * ((n a₂ : ℝ) ^ P.d a₂ o * ((n a₃ : ℝ) ^ P.d a₃ o * P.F T₃)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 p2) p1
    _ ≤ (n a₁ : ℝ) ^ P.d a₁ o * ((n a₂ : ℝ) ^ P.d a₂ o * ((n a₃ : ℝ) ^ P.d a₃ o * 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left k4 p3) p2) p1
    _ = _ := by ring

/-- **R1 の前半（単独で意味のある形）**：3 者 `a₁ a₂ a₃` に「木の中の三脚」の中心 `o`
（`d(aᵢ, o)` が Gromov 積に等しい）が在れば、3 者の上のどのテンソル `T`（形 `m₁ × m₂ × m₃`）も
`F(T) ≤ m₁^{a₁} m₂^{a₂} m₃^{a₃}`。 -/
theorem F_le_of_tripod_center {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ o : J} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1o : a₁ ≠ o) (h2o : a₂ ≠ o) (h3o : a₃ ≠ o)
    (c1 : P.d a₁ o = gromov P a₁ a₂ a₃) (c2 : P.d a₂ o = gromov P a₂ a₁ a₃)
    (c3 : P.d a₃ o = gromov P a₃ a₁ a₂)
    {n : J → ℕ} (T : Tensor K n) (hn : ∀ j, j ≠ a₁ → j ≠ a₂ → j ≠ a₃ → n j = 1)
    (h1 : 1 ≤ n a₁) (h2 : 1 ≤ n a₂) (h3 : 1 ≤ n a₃) :
    P.F T ≤ (n a₁ : ℝ) ^ gromov P a₁ a₂ a₃ * (n a₂ : ℝ) ^ gromov P a₂ a₁ a₃ *
      (n a₃ : ℝ) ^ gromov P a₃ a₁ a₂ := by
  have := F_le_tripod P h12 h13 h23 h1o h2o h3o T hn h1 h2 h3
  rwa [c1, c2, c3] at this

/-- **R1（3 者の検定、PLAN_REALIZE.md §3.3）**：3 者 `a₁ a₂ a₃`（相異なる）の上のテンソル `T`
（形 `m₁ × m₂ × m₃`、`mᵢ ≥ 1`）で `∏ mᵢ^{aᵢ} < F(T)`（`aᵢ` は Gromov 積）なら、
者を 1 人足した延長 `P'` の中に木でない 4 点 `a₁ a₂ a₃ o` が在る。

証明：`o` を `[a₁, a₂]` の上の比 `a₁/d(a₁,a₂)` の点として `geodesic_extension` で足すと
`d(a₁,o) = a₁`、`d(o,a₂) = a₂`。三角不等式から `d(a₃,o) ≥ a₃`。もし等号なら `F_le_tripod` で
`F(T) ≤ ∏ mᵢ^{aᵢ}` となって仮定に反するので `d(a₃,o) > a₃`。すると
`d(a₁,a₂) + d(a₃,o) = a₁ + a₂ + d(a₃,o) > a₁ + a₂ + a₃`、
他の 2 組はどちらもちょうど `a₁ + a₂ + a₃`。

PLAN_REALIZE.md §3.3 からの訂正：計画は「中心に当たる点を延長で足せる」としか書いていないが、
`geodesic_extension` の凸性が与える上界は `a₃ + 2a₁a₂/(a₁+a₂)` で、`a₃` には届かない
（紙の計算）。そこでここでは「中心が在る（距離が Gromov 積に等しい）」を仮定にはせず、
上の対偶の形（等号なら矛盾）で進めた。結論は計画のとおり。

原典に無い限定：新しい者の型を `Option J` に固定、体と者の型の宇宙を `Type` に固定。 -/
theorem nonTree_of_F_gt_gromov {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ : J} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    {n : J → ℕ} (T : Tensor K n) (hn : ∀ j, j ≠ a₁ → j ≠ a₂ → j ≠ a₃ → n j = 1)
    (h1 : 1 ≤ n a₁) (h2 : 1 ≤ n a₂) (h3 : 1 ≤ n a₃)
    (hgt : (n a₁ : ℝ) ^ gromov P a₁ a₂ a₃ * (n a₂ : ℝ) ^ gromov P a₂ a₁ a₃ *
      (n a₃ : ℝ) ^ gromov P a₃ a₁ a₂ < P.F T) :
    ∃ P' : SpectralPoint K (Option J), Extends P' P ∧
      NonTree4 P' (some a₁) (some a₂) (some a₃) none := by
  obtain ⟨g₁, hg₁⟩ : ∃ x : ℝ, x = gromov P a₁ a₂ a₃ := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ x : ℝ, x = gromov P a₂ a₁ a₃ := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ x : ℝ, x = gromov P a₃ a₁ a₂ := ⟨_, rfl⟩
  rw [← hg₁, ← hg₂, ← hg₃] at hgt
  have e12 : P.d a₁ a₂ = g₁ + g₂ := by
    have := P.d_comm a₂ a₁; have := P.d_comm a₂ a₃; have := P.d_comm a₁ a₃
    rw [hg₁, hg₂]; unfold gromov; linarith
  have e13 : P.d a₁ a₃ = g₁ + g₃ := by
    have := P.d_comm a₃ a₁; have := P.d_comm a₃ a₂; have := P.d_comm a₁ a₂
    rw [hg₁, hg₃]; unfold gromov; linarith
  have e23 : P.d a₂ a₃ = g₂ + g₃ := by
    have := P.d_comm a₃ a₂; have := P.d_comm a₃ a₁; have := P.d_comm a₂ a₁
    rw [hg₂, hg₃]; unfold gromov; linarith
  have hg1 : 0 ≤ g₁ := hg₁ ▸ gromov_nonneg P a₁ a₂ a₃
  have hg2 : 0 ≤ g₂ := hg₂ ▸ gromov_nonneg P a₂ a₁ a₃
  have hg3 : 0 ≤ g₃ := hg₃ ▸ gromov_nonneg P a₃ a₁ a₂
  obtain ⟨t, ht⟩ : ∃ x : ℝ, x = g₁ / P.d a₁ a₂ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg hg1 (P.d_nonneg _ _)
  have ht1 : t ≤ 1 := by
    rcases (P.d_nonneg a₁ a₂).eq_or_lt with h0 | h0
    · rw [ht, ← h0, div_zero]; norm_num
    · rw [ht, div_le_one h0]; linarith
  have htd : t * P.d a₁ a₂ = g₁ := by
    rcases (P.d_nonneg a₁ a₂).eq_or_lt with h0 | h0
    · have : g₁ = 0 := by rw [← h0] at e12; linarith
      rw [this, ← h0]; ring
    · rw [ht, div_mul_cancel₀ _ h0.ne']
  obtain ⟨P', hext, k1, k2, -⟩ := geodesic_extension P h12 ht0 ht1
  rw [htd] at k1
  have k2' : P'.d none (some a₂) = g₂ := by
    have hte : t * (g₁ + g₂) = g₁ := by rw [← e12]; exact htd
    rw [k2, e12, show (1 - t) * (g₁ + g₂) = (g₁ + g₂) - t * (g₁ + g₂) by ring, hte]; ring
  refine ⟨P', hext, ?_⟩
  have tri : g₃ ≤ P'.d (some a₃) none := by
    have h := spectral_triangle P' (some a₁) none (some a₃)
    rw [hext.d_some, e13, k1, P'.d_comm none (some a₃)] at h
    linarith
  have hne : P'.d (some a₃) none ≠ g₃ := by
    intro heq
    have hb := F_le_tripod P' (a₁ := some a₁) (a₂ := some a₂) (a₃ := some a₃) (o := none)
      (by simpa using h12) (by simpa using h13) (by simpa using h23) (by simp) (by simp) (by simp)
      (embed T) (fun j hj1 hj2 hj3 => by
        cases j with
        | none => rfl
        | some k =>
          exact hn k (by simpa using hj1) (by simpa using hj2) (by simpa using hj3)) h1 h2 h3
    rw [hext T] at hb
    simp only [extShape] at hb
    rw [k1, show P'.d (some a₂) none = g₂ by rw [P'.d_comm]; exact k2', heq] at hb
    exact absurd hb (not_le.mpr hgt)
  have hlt : g₃ < P'.d (some a₃) none := lt_of_le_of_ne tri (Ne.symm hne)
  unfold NonTree4
  rw [hext.d_some, hext.d_some, hext.d_some, e13, e12, e23,
    show P'.d (some a₂) none = g₂ by rw [P'.d_comm]; exact k2', k1]
  exact max_lt (by linarith) (by linarith)

/-- **R1 の対偶**：どの延長も木の四点条件を満たすなら、3 者の上のどのテンソルも形の上界
`∏ mᵢ^{aᵢ}` を超えない。 -/
theorem F_le_gromov_of_no_nonTree {K : Type} [Field K] {J : Type} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) {a₁ a₂ a₃ : J} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    {n : J → ℕ} (T : Tensor K n) (hn : ∀ j, j ≠ a₁ → j ≠ a₂ → j ≠ a₃ → n j = 1)
    (h1 : 1 ≤ n a₁) (h2 : 1 ≤ n a₂) (h3 : 1 ≤ n a₃)
    (hfp : ∀ P' : SpectralPoint K (Option J), Extends P' P → FourPointD P'.d) :
    P.F T ≤ (n a₁ : ℝ) ^ gromov P a₁ a₂ a₃ * (n a₂ : ℝ) ^ gromov P a₂ a₁ a₃ *
      (n a₃ : ℝ) ^ gromov P a₃ a₁ a₂ := by
  by_contra hc
  push_neg at hc
  obtain ⟨P', hext, hnt⟩ := nonTree_of_F_gt_gromov P h12 h13 h23 T hn h1 h2 h3 hc
  exact not_fourPoint_of_nonTree4 hnt (hfp P' hext)

/-- **系（GHZ、大きさ 2）**：中心が在る 3 者では `δ{a₁,a₂,a₃} ≤ a₁ + a₂ + a₃ = 周長/2`。
これは既存の `two_delta_le_perimeter`（`2δ ≤ 周長`、中心の仮定なしで成り立つ）と同じ主張で、
新しい不等式ではない。別のテンソルで新しい不等式が出るかの検討は `F_MM_eq_gromov_bound` を参照
（行列の掛け算では等号になり、新しい情報は出ない）。 -/
theorem delta_le_gromov_sum_of_center {K : Type*} [Field K] {J : Type*} [Fintype J]
    [DecidableEq J] (P : SpectralPoint K J) {a₁ a₂ a₃ o : J} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃)
    (h23 : a₂ ≠ a₃) (h1o : a₁ ≠ o) (h2o : a₂ ≠ o) (h3o : a₃ ≠ o)
    (c1 : P.d a₁ o = gromov P a₁ a₂ a₃) (c2 : P.d a₂ o = gromov P a₂ a₁ a₃)
    (c3 : P.d a₃ o = gromov P a₃ a₁ a₂) :
    P.δ {a₁, a₂, a₃} ≤ gromov P a₁ a₂ a₃ + gromov P a₂ a₁ a₃ + gromov P a₃ a₁ a₂ := by
  have hb := F_le_of_tripod_center P h12 h13 h23 h1o h2o h3o c1 c2 c3
    (diag K ({a₁, a₂, a₃} : Finset J) 2)
    (fun j hj1 hj2 hj3 => by simp [diagShape, hj1, hj2, hj3])
    (by simp [diagShape]) (by simp [diagShape]) (by simp [diagShape])
  rw [P.F_diag_eq_rpow ⟨a₁, by simp⟩ one_le_two] at hb
  simp only [diagShape, if_pos (show a₁ ∈ ({a₁, a₂, a₃} : Finset J) by simp),
    if_pos (show a₂ ∈ ({a₁, a₂, a₃} : Finset J) by simp),
    if_pos (show a₃ ∈ ({a₁, a₂, a₃} : Finset J) by simp)] at hb
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)] at hb
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < (2:ℕ))).1 (by exact_mod_cast hb)

/-- **系（行列の掛け算）**：三角形の 3 本の線（大きさ `q`）の値段は、形の上界 `∏ (q²)^{aᵢ}` に
ちょうど一致する（`F(MM) = q^{周長}` と `周長 = 2(a₁+a₂+a₃)` による。中心の有無によらず等号）。
したがって R1 の検定は行列の掛け算のテンソルでは発動しない。 -/
theorem F_MM_eq_gromov_bound {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (P : SpectralPoint K J) (a₁ a₂ a₃ : J) {q : ℕ} (hq : 1 ≤ q) :
    P.F (MM K a₁ a₂ a₃ q) = ((q : ℝ) ^ 2) ^ gromov P a₁ a₂ a₃ *
      ((q : ℝ) ^ 2) ^ gromov P a₂ a₁ a₃ * ((q : ℝ) ^ 2) ^ gromov P a₃ a₁ a₂ := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq : ((q : ℝ) ^ 2) = (q : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [P.F_MM a₁ a₂ a₃ hq, hsq, ← Real.rpow_mul hq0, ← Real.rpow_mul hq0, ← Real.rpow_mul hq0,
    ← Real.rpow_add hqp, ← Real.rpow_add hqp]
  congr 1
  have c1 := P.d_comm a₂ a₁
  have c2 := P.d_comm a₃ a₂
  have c3 := P.d_comm a₃ a₁
  unfold gromov; linarith

end NonTree

end DIMENTION.SpectralCurvature
