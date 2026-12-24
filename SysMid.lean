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

namespace DIMENTION.SysMid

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

end DIMENTION.SysMid
