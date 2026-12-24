import Mathlib

/-!
# 格子の 1/3〜2/3 の切断は境界の辺が `r^{k-1}` 本以上（最良の定数 1）

出典：B. Bollobás, I. Leader, "Edge-isoperimetric inequalities in the grid",
Combinatorica 11 (1991) 299–314（格子の辺等周不等式）。ここでは、そのうち体積が全体の
1/3 より多く 2/3 以下の場合だけを、次元についての帰納法で証明する。証明は原典のものではない。

主張（`iso_third`）：`[r]^k` の頂点集合 `C` が `r^k < 3|C| ≤ 2 r^k` なら `r^{k-1} ≤ |∂C|`。
一枚の切り口（板 `Slab`）で等号になるので、定数 1 はこれ以上良くできない
（`slab_boundary`・`iso_third_sharp` で示した）。

証明の筋（`GridIsoperimetric.lean` の道の議論とは別）：
* `phi L v = min(L, 3v, 3(L-v))`（台形の関数）について `phi (r^k) |C| ≤ r |∂C|` を `k` の帰納法で
  示す（`phi_le_mul_edgeBoundaryK`）。体積の仮定は要らない。
* 帰納の段：`C` を座標 0 で `r` 枚に切る。境界辺は「各枚の中の境界辺」と「座標 0 方向の境界辺」に
  分かれ、後者は（最大の枚の点の数）−（最小の枚の点の数）以上ある（`sum_slice_add_le`）。
* 残りは一変数の不等式 `phi_mean_le`：`phi` の平均での値は、`phi` の値の平均に最大と最小の差を
  足したもの以下。

原典にない限定：
* 体積の範囲を `(N/3, 2N/3]`（`N = r^k`）に固定。原典は任意の体積。
* `0 < r` を仮定する（`iso_third`）。
* 境界の辺は、`C` の点 `u` から `C` の外の点 `v` への隣接の有序対 `(u, v)` として数える。
-/

open Finset

namespace DIMENTION.GridIso2

/-! ## `GridIsoperimetric.lean` からの写し（定義と 1 次元の補題） -/

/-- `[r]^k` の格子の頂点（写し）。 -/
abbrev W (k r : ℕ) := Fin k → Fin r

/-- `[r]^k` の格子の隣接：ある座標 `i` だけが 1 違い、他の座標は等しい（写し）。 -/
def AdjK {k r : ℕ} (u v : W k r) : Prop :=
  ∃ i, (∀ j, j ≠ i → u j = v j) ∧ ((u i).val + 1 = (v i).val ∨ (v i).val + 1 = (u i).val)

instance {k r : ℕ} (u v : W k r) : Decidable (AdjK u v) := by unfold AdjK; infer_instance

/-- `[r]^k` の辺境界：`u ∈ C`、`v ∉ C` で隣り合う有序対 `(u, v)`（写し）。 -/
def edgeBoundaryK {k r : ℕ} (C : Finset (W k r)) : Finset (W k r × W k r) :=
  univ.filter (fun e => AdjK e.1 e.2 ∧ e.1 ∈ C ∧ e.2 ∉ C)

/-- 1 次元の段差（写し）。 -/
lemma exists_step (q : ℕ → Prop) :
    ∀ n a, q a → ¬ q (a + n) → ∃ j, a ≤ j ∧ j < a + n ∧ q j ∧ ¬ q (j + 1) := by
  intro n
  induction n with
  | zero => intro a h1 h2; exact absurd h1 h2
  | succ n ih =>
    intro a h1 h2
    by_cases h : q (a + n)
    · exact ⟨a + n, by omega, by omega, h, h2⟩
    · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ih a h1 h
      exact ⟨j, hj1, by omega, hj3, hj4⟩

/-- 一本の線の上で `p` が真の点と偽の点があれば、隣り合う真・偽の組がある（写し）。 -/
lemma exists_adjacent_change {r : ℕ} (p : Fin r → Prop) {a b : Fin r}
    (ha : p a) (hb : ¬ p b) :
    ∃ j k : Fin r, (j.val + 1 = k.val ∨ k.val + 1 = j.val) ∧ p j ∧ ¬ p k := by
  let q : ℕ → Prop := fun n => ∃ h : n < r, p ⟨n, h⟩
  have hqa : q a.val := ⟨a.isLt, ha⟩
  have hqb : ¬ q b.val := fun ⟨h, hp⟩ => hb hp
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · obtain ⟨j, -, hj2, ⟨hjr, hj3⟩, hj4⟩ :=
      exists_step q (b.val - a.val) a.val hqa (by rwa [Nat.add_sub_cancel' hab.le])
    have hj1r : j + 1 < r := by omega
    exact ⟨⟨j, hjr⟩, ⟨j + 1, hj1r⟩, Or.inl rfl, hj3, fun hp => hj4 ⟨hj1r, hp⟩⟩
  · exact absurd (Fin.ext hab ▸ ha) hb
  · obtain ⟨j, -, hj2, hj3, hj4⟩ :=
      exists_step (fun n => ¬ q n) (a.val - b.val) b.val hqb
        (by rw [Nat.add_sub_cancel' hab.le]; exact not_not.mpr hqa)
    obtain ⟨hj1r, hp⟩ := not_not.mp hj4
    have hjr : j < r := by omega
    exact ⟨⟨j + 1, hj1r⟩, ⟨j, hjr⟩, Or.inr rfl, hp, fun hp' => hj3 ⟨hjr, hp'⟩⟩

/-! ## 台形の関数 `phi` の一変数の不等式 -/

/-- 台形の関数 `min(L, 3v, 3(L-v))`。 -/
noncomputable def phi (L v : ℝ) : ℝ := min L (min (3 * v) (3 * (L - v)))

lemma phi_le₁ (L v : ℝ) : phi L v ≤ L := min_le_left _ _
lemma phi_le₂ (L v : ℝ) : phi L v ≤ 3 * v := (min_le_right _ _).trans (min_le_left _ _)
lemma phi_le₃ (L v : ℝ) : phi L v ≤ 3 * (L - v) := (min_le_right _ _).trans (min_le_right _ _)

/-- `phi` の値は三つの式のどれかで、そのときその式が最小。 -/
lemma phi_cases (L v : ℝ) :
    (phi L v = L ∧ L ≤ 3 * v ∧ 3 * v ≤ 2 * L) ∨ (phi L v = 3 * v ∧ 3 * v ≤ L ∧ 2 * v ≤ L) ∨
      (phi L v = 3 * (L - v) ∧ 2 * L ≤ 3 * v ∧ L ≤ 2 * v) := by
  unfold phi
  rcases min_cases L (min (3 * v) (3 * (L - v))) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  rcases min_cases (3 * v) (3 * (L - v)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at h h' <;> rw [g, h]
  · exact Or.inl ⟨rfl, by linarith, by linarith⟩
  · exact Or.inl ⟨rfl, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)

/-- `phi` は凹：弦より上にある。 -/
lemma phi_chord (L : ℝ) {a b v : ℝ} (hav : a ≤ v) (hvb : v ≤ b) :
    (b - v) * phi L a + (v - a) * phi L b ≤ (b - a) * phi L v := by
  have p : 0 ≤ b - v := by linarith
  have q : 0 ≤ v - a := by linarith
  rcases phi_cases L v with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> rw [h]
  · nlinarith [mul_le_mul_of_nonneg_left (phi_le₁ L a) p, mul_le_mul_of_nonneg_left (phi_le₁ L b) q]
  · nlinarith [mul_le_mul_of_nonneg_left (phi_le₂ L a) p, mul_le_mul_of_nonneg_left (phi_le₂ L b) q]
  · nlinarith [mul_le_mul_of_nonneg_left (phi_le₃ L a) p, mul_le_mul_of_nonneg_left (phi_le₃ L b) q]

/-- 弦からの浮きは幅以下（両端が 0 と L のとき、`v = L/3, 2L/3` で等号）。 -/
lemma phi_dev (L : ℝ) {a b v : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) (hav : a ≤ v) (hvb : v ≤ b) :
    (b - a) * phi L v ≤ (b - v) * phi L a + (v - a) * phi L b + (b - a) ^ 2 := by
  have p : 0 ≤ b - v := by linarith
  have q : 0 ≤ v - a := by linarith
  have d : 0 ≤ b - a := by linarith
  have k1 := mul_le_mul_of_nonneg_left (phi_le₁ L v) d
  have k2 := mul_le_mul_of_nonneg_left (phi_le₂ L v) d
  have k3 := mul_le_mul_of_nonneg_left (phi_le₃ L v) d
  rcases phi_cases L a with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;>
  rcases phi_cases L b with ⟨g, g1, g2⟩ | ⟨g, g1, g2⟩ | ⟨g, g1, g2⟩ <;> rw [h, g]
  · nlinarith
  · -- `b ≤ L/3 ≤ a`
    nlinarith [mul_nonneg q (sub_nonneg.2 h1), mul_nonneg q (sub_nonneg.2 g1),
      mul_nonneg q d, mul_nonneg p d]
  · -- 右の角 `2L/3`
    rcases le_total (3 * v) (2 * L) with hv | hv
    · nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 g1),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 g1), sq_nonneg ((2 * L - 3 * a) - (3 * b - 2 * L))]
    · nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 h2),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 g1), sq_nonneg ((2 * L - 3 * a) - (3 * b - 2 * L))]
  · -- 左の角 `L/3`
    rcases le_total (3 * v) L with hv | hv
    · nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 g1),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 g1), sq_nonneg ((L - 3 * a) - (3 * b - L))]
    · nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 h1),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 g1), sq_nonneg ((L - 3 * a) - (3 * b - L))]
  · nlinarith
  · -- 両方の角をまたぐ
    have hL : 0 ≤ L := by linarith
    -- `v = L/3` での評価
    have e1 : (b - L / 3) * (L - 3 * a) + (L / 3 - a) * (3 * b - 2 * L) ≤ (b - a) ^ 2 := by
      nlinarith [sq_nonneg ((b - L / 3) - 2 * (L / 3 - a)), mul_nonneg ha (sub_nonneg.2 h1)]
    -- `v = 2L/3` での評価
    have e2 : (b - 2 * L / 3) * (L - 3 * a) + (2 * L / 3 - a) * (3 * b - 2 * L) ≤ (b - a) ^ 2 := by
      nlinarith [sq_nonneg ((2 * L / 3 - a) - 2 * (b - 2 * L / 3)),
        mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 g1)]
    rcases le_total (3 * v) L with hv | hv
    · nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 g2)]
    · rcases le_total (3 * v) (2 * L) with hv' | hv'
      · rcases le_total (a + b) L with hs | hs
        · nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hs)]
        · nlinarith [mul_nonneg (sub_nonneg.2 hv') (sub_nonneg.2 hs)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hv') (sub_nonneg.2 h2)]
  · have : a = b := by linarith
    subst this; nlinarith
  · have : a = b := by linarith
    subst this; nlinarith
  · nlinarith

/-- 平均での `phi` の値の評価（`r` 倍した形）。`a` は最小値、`b` は最大値。 -/
lemma phi_mean_le {r : ℕ} (L : ℝ) (n : Fin r → ℝ) (i₀ i₁ : Fin r)
    (h0 : ∀ i, n i₀ ≤ n i) (h1 : ∀ i, n i ≤ n i₁) (ha : 0 ≤ n i₀) (hb : n i₁ ≤ L) :
    phi (r * L) (∑ i, n i) ≤ ∑ i, phi L (n i) + r * (n i₁ - n i₀) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast i₀.pos
  -- 平均 `μ`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, ∑ i, n i = r * μ := ⟨(∑ i, n i) / r, by field_simp⟩
  have hscale : phi (r * L) (r * μ) = r * phi L μ := by
    unfold phi
    rw [mul_min_of_nonneg _ _ hr.le, mul_min_of_nonneg _ _ hr.le]
    congr 2 <;> ring
  have hlo : n i₀ ≤ μ := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => h0 i)
    rw [hμ] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left this hr
  have hhi : μ ≤ n i₁ := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => h1 i)
    rw [hμ] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left this hr
  rw [hμ, hscale]
  rcases (h0 i₁).eq_or_lt with he | hlt
  · have hall : ∀ i, n i = μ := fun i => by linarith [h0 i, h1 i]
    simp only [hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  · have hd : 0 < n i₁ - n i₀ := by linarith
    have hsum := Finset.sum_le_sum
      (fun i (_ : i ∈ (univ : Finset (Fin r))) => phi_chord L (h0 i) (h1 i))
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_sub_distrib, hμ]
      at hsum
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hdev := mul_le_mul_of_nonneg_left (phi_dev L ha hb hlo hhi) hr.le
    refine le_of_mul_le_mul_left ?_ hd
    nlinarith

/-! ## 座標 0 での切り分け -/

/-- 座標 0 が `i` の枚。 -/
def slice {k r : ℕ} (C : Finset (W (k + 1) r)) (i : Fin r) : Finset (W k r) :=
  univ.filter (fun x => (Fin.cons i x : W (k + 1) r) ∈ C)

lemma mem_slice {k r : ℕ} {C : Finset (W (k + 1) r)} {i : Fin r} {x : W k r} :
    x ∈ slice C i ↔ (Fin.cons i x : W (k + 1) r) ∈ C := by simp [slice]

lemma card_eq_sum_slice {k r : ℕ} (C : Finset (W (k + 1) r)) :
    C.card = ∑ i, (slice C i).card := by
  rw [← card_sigma]
  refine card_bij' (fun x _ => ⟨x 0, Fin.tail x⟩) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, mem_univ, true_and, mem_slice, Fin.cons_self_tail]
    exact hx
  · rintro ⟨i, x⟩ hx
    simpa [mem_slice] using hx
  · intro x _; exact Fin.cons_self_tail x
  · rintro ⟨i, x⟩ _; simp

/-- 境界辺は「各枚の中」と「座標 0 方向」に分かれ、後者は二つの枚の点の数の差以上ある。 -/
lemma sum_slice_add_le {k r : ℕ} (C : Finset (W (k + 1) r)) (i₀ i₁ : Fin r) :
    ∑ i, (edgeBoundaryK (slice C i)).card + ((slice C i₁).card - (slice C i₀).card)
      ≤ (edgeBoundaryK C).card := by
  rw [← card_filter_add_card_filter_not (s := edgeBoundaryK C) (fun e => e.1 0 = e.2 0)]
  refine add_le_add ?_ ?_
  · rw [← card_sigma]
    refine card_le_card_of_injOn
      (fun p => ((Fin.cons p.1 p.2.1 : W (k + 1) r), (Fin.cons p.1 p.2.2 : W (k + 1) r))) ?_ ?_
    · rintro ⟨i, u, v⟩ h
      simp only [mem_coe, mem_sigma, mem_univ, true_and, edgeBoundaryK, mem_filter, mem_slice] at h
      simp only [mem_coe, edgeBoundaryK, mem_filter, mem_univ, true_and, Fin.cons_zero, and_true]
      obtain ⟨⟨t, ht, ht'⟩, hu, hv⟩ := h
      refine ⟨⟨t.succ, fun j => ?_, by simpa using ht'⟩, hu, hv⟩
      refine Fin.cases (fun _ => by simp) (fun j hj => ?_) j
      simpa using ht j (fun h => hj (by rw [h]))
    · rintro ⟨i, u, v⟩ _ ⟨i', u', v'⟩ _ h
      simp only [Prod.mk.injEq, Fin.cons_inj] at h
      obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h
      rfl
  · refine (le_card_sdiff _ _).trans ?_
    refine (card_le_card ?_).trans (card_image_le (f := fun e => (Fin.tail e.1 : W k r)))
    intro x hx
    rw [mem_sdiff, mem_slice, mem_slice] at hx
    obtain ⟨j, l, hjl, hj, hl⟩ :=
      exists_adjacent_change (fun j => (Fin.cons j x : W (k + 1) r) ∈ C) hx.1 hx.2
    refine mem_image.2 ⟨((Fin.cons j x : W (k + 1) r), (Fin.cons l x : W (k + 1) r)), ?_, by simp⟩
    simp only [edgeBoundaryK, mem_filter, mem_univ, true_and, Fin.cons_zero]
    refine ⟨⟨⟨0, fun m => ?_, by simpa using hjl⟩, hj, hl⟩, fun h => by rw [h] at hjl; omega⟩
    exact Fin.cases (fun h => absurd rfl h) (fun m _ => by simp) m

/-! ## 主定理 -/

/-- 体積の仮定なしの形：`min(r^k, 3|C|, 3(r^k - |C|)) ≤ r |∂C|`。 -/
theorem phi_le_mul_edgeBoundaryK (r : ℕ) : ∀ (k : ℕ) (C : Finset (W k r)),
    phi ((r : ℝ) ^ k) C.card ≤ r * (edgeBoundaryK C).card := by
  intro k
  induction k with
  | zero =>
    intro C
    have hc : C.card ≤ 1 := by simpa using card_le_univ C
    have h0 : (0 : ℝ) ≤ r * (edgeBoundaryK C).card := by positivity
    refine le_trans ?_ h0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h
    · simp [h, phi]
    · simp [h, phi]
  | succ k ih =>
    intro C
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      simpa using phi_le₁ (((0 : ℕ) : ℝ) ^ (k + 1)) C.card
    · haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      obtain ⟨i₀, h0⟩ := Finite.exists_min (fun i => (slice C i).card)
      obtain ⟨i₁, h1⟩ := Finite.exists_max (fun i => (slice C i).card)
      have hle : (slice C i₁).card ≤ r ^ k := by simpa using card_le_univ (slice C i₁)
      have hm := phi_mean_le ((r : ℝ) ^ k) (fun i => ((slice C i).card : ℝ)) i₀ i₁
        (fun i => by exact_mod_cast h0 i) (fun i => by exact_mod_cast h1 i)
        (by positivity) (by exact_mod_cast hle)
      have hs := sum_slice_add_le C i₀ i₁
      have hs' : ∑ i, ((edgeBoundaryK (slice C i)).card : ℝ)
          + (((slice C i₁).card : ℝ) - (slice C i₀).card) ≤ (edgeBoundaryK C).card := by
        rw [← Nat.cast_sub (h0 i₁)]; exact_mod_cast hs
      have hi := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => ih (slice C i))
      rw [← mul_sum] at hi
      rw [card_eq_sum_slice C, pow_succ', Nat.cast_sum]
      have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) r)
      linarith

/-- **主定理**：`[r]^k` の頂点集合 `C` が全体の 1/3 より多く 2/3 以下なら、境界の辺は
`r^{k-1}` 本以上（定数 `a/b = 1/1`）。 -/
theorem iso_third (k r : ℕ) (hr : 0 < r) (C : Finset (W k r))
    (h₁ : r ^ k < 3 * C.card) (h₂ : 3 * C.card ≤ 2 * r ^ k) :
    r ^ (k - 1) ≤ (edgeBoundaryK C).card := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp at h₁ h₂; omega
  · have h := phi_le_mul_edgeBoundaryK r k C
    have h₁' : (r : ℝ) ^ k < 3 * C.card := by exact_mod_cast h₁
    have h₂' : 3 * (C.card : ℝ) ≤ 2 * (r : ℝ) ^ k := by exact_mod_cast h₂
    have he : phi ((r : ℝ) ^ k) C.card = (r : ℝ) ^ k :=
      min_eq_left (le_min h₁'.le (by linarith))
    rw [he] at h
    have h' : r ^ k ≤ r * (edgeBoundaryK C).card := by exact_mod_cast h
    have hpow : r ^ k = r * r ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow] at h'
    exact Nat.le_of_mul_le_mul_left h' hr

/-- 系：3 次元では境界の辺は `r^2` 本以上。 -/
theorem iso_third_three (r : ℕ) (hr : 0 < r) (C : Finset (W 3 r))
    (h₁ : r ^ 3 < 3 * C.card) (h₂ : 3 * C.card ≤ 2 * r ^ 3) :
    r ^ 2 ≤ (edgeBoundaryK C).card := iso_third 3 r hr C h₁ h₂

/-- 系：2 次元では境界の辺は `r` 本以上。 -/
theorem iso_third_two (r : ℕ) (hr : 0 < r) (C : Finset (W 2 r))
    (h₁ : r ^ 2 < 3 * C.card) (h₂ : 3 * C.card ≤ 2 * r ^ 2) :
    r ≤ (edgeBoundaryK C).card := by simpa using iso_third 2 r hr C h₁ h₂

/-! ## 等号の例（板）と、任意の体積での形 -/

/-- 板：座標 0 が `m` 未満の点の集合。 -/
def Slab (k r m : ℕ) : Finset (W (k + 1) r) := univ.filter (fun u => (u 0).val < m)

/-- 板の点の数は `m * r^k`。 -/
theorem slab_card (k r m : ℕ) (hm : m ≤ r) : (Slab k r m).card = m * r ^ k := by
  have hs : ∀ i : Fin r, (slice (Slab k r m) i).card = if i.val < m then r ^ k else 0 := by
    intro i
    by_cases h : i.val < m <;> simp [slice, Slab, h]
  have hc : (univ.filter (fun i : Fin r => i.val < m)).card = m := by
    rw [← card_map Fin.valEmbedding]
    have : (univ.filter (fun i : Fin r => i.val < m)).map Fin.valEmbedding = range m := by
      ext a
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun ha => ⟨⟨a, by omega⟩, ha, rfl⟩⟩
    rw [this, card_range]
  rw [card_eq_sum_slice, sum_congr rfl (fun i _ => hs i), ← sum_filter, sum_const, hc, smul_eq_mul]

/-- 板の辺境界は一枚の切り口で、`r^k` 本。 -/
theorem slab_boundary (k r m : ℕ) (hm0 : 0 < m) (hm : m < r) :
    (edgeBoundaryK (Slab k r m)).card = r ^ k := by
  have he : edgeBoundaryK (Slab k r m) = (univ : Finset (W k r)).image
      (fun x => ((Fin.cons ⟨m - 1, by omega⟩ x : W (k + 1) r),
        (Fin.cons ⟨m, hm⟩ x : W (k + 1) r))) := by
    ext ⟨u, v⟩
    simp only [edgeBoundaryK, Slab, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, hi, hi'⟩, hu, hv⟩
      have h0 : i = 0 := by
        by_contra h
        rw [hi 0 (Ne.symm h)] at hu
        exact hv hu
      subst h0
      refine ⟨Fin.tail u, ?_, ?_⟩
      · rw [← Fin.cons_self_tail u]
        congr 1
        exact Fin.ext (by simp only; omega)
      · rw [← Fin.cons_self_tail v]
        congr 1
        · exact Fin.ext (by simp only; omega)
        · funext j
          exact hi j.succ (Fin.succ_ne_zero j)
    · rintro ⟨x, rfl, rfl⟩
      refine ⟨⟨0, fun j => ?_, Or.inl ?_⟩, ?_, ?_⟩
      · exact Fin.cases (fun h => absurd rfl h) (fun j _ => by simp) j
      · simp only [Fin.cons_zero]; omega
      · simp only [Fin.cons_zero]; omega
      · simp only [Fin.cons_zero]; omega
  rw [he, card_image_of_injective]
  · simp
  · intro x y h
    simp only [Prod.mk.injEq, Fin.cons_inj] at h
    exact h.1.2

/-- `iso_third` の下界は `r ≥ 2` で達成される（定数 1 は最良）。 -/
theorem iso_third_sharp : ∀ k : ℕ, ∀ r : ℕ, 2 ≤ r → ∃ C : Finset (W (k + 1) r),
    r ^ (k + 1) < 3 * C.card ∧ 3 * C.card ≤ 2 * r ^ (k + 1) ∧
      (edgeBoundaryK C).card = r ^ k := by
  intro k r hr
  have hp : 0 < r ^ k := by positivity
  have h1 : r < 3 * (r / 3 + 1) := by omega
  have h2 : 3 * (r / 3 + 1) ≤ 2 * r := by omega
  refine ⟨Slab k r (r / 3 + 1), ?_, ?_, slab_boundary k r _ (by omega) (by omega)⟩
  · rw [slab_card k r _ (by omega), pow_succ', ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h1 hp
  · rw [slab_card k r _ (by omega), pow_succ', ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ h2

/-- 任意の体積での形（自然数）：`min(r^k, 3|C|, 3(r^k - |C|)) ≤ r |∂C|`。 -/
theorem iso_general (k r : ℕ) (C : Finset (W k r)) :
    min (r ^ k) (min (3 * C.card) (3 * (r ^ k - C.card))) ≤ r * (edgeBoundaryK C).card := by
  have hc : C.card ≤ r ^ k := by simpa using card_le_univ C
  have h := phi_le_mul_edgeBoundaryK r k C
  unfold phi at h
  rw [← Nat.cast_pow, ← Nat.cast_sub hc] at h
  exact_mod_cast h

/-- 小さい集合（全体の 1/3 以下）では、境界は点の数に比例して増える。 -/
theorem iso_small (k r : ℕ) (C : Finset (W k r)) (h : 3 * C.card ≤ r ^ k) :
    3 * C.card ≤ r * (edgeBoundaryK C).card := by
  have hg := iso_general k r C
  rwa [min_eq_left (by omega : 3 * C.card ≤ 3 * (r ^ k - C.card)), min_eq_right h] at hg

end DIMENTION.GridIso2
