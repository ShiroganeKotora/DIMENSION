import Mathlib

/-!
# 格子の半分ほどの切断は境界の辺が r 程度（Bollobás–Leader 1991 の弱い形）

出典：B. Bollobás, I. Leader, "Edge-isoperimetric inequalities in the grid",
Combinatorica 11 (1991) 299–314。そこでは格子 `[r]^d` の辺等周不等式が最適な定数で
示されている。ここではその **弱い形**（2 次元・定数 1/4）だけを証明する。

主張（`card_le_four_mul_edgeBoundary`）：`r × r` の格子グラフ（頂点 `Fin r × Fin r`、
上下左右の隣どうしを辺とする）で、頂点集合 `C` が `r²/4 ≤ |C| ≤ 3r²/4` を満たせば、
`C` と補集合を結ぶ辺の本数 `|∂C|` について `r ≤ 4 |∂C|`。

証明の筋：
* `C` に丸ごと入る行と、`C` を一点も含まない行が両方あれば、すべての列が混ざるので、
  各列に境界の辺が 1 本ずつあり `|∂C| ≥ r`。
* `C` を一点も含まない行が無ければ、補集合の点はすべて混ざった行にあるので
  `r²/4 ≤ |Cᶜ| ≤ (混ざった行の数)·r`、混ざった行の数 ≥ r/4 で、各行に境界の辺がある。
  丸ごと入る行が無い場合も `C` について同様。

k 次元版（`three_mul_pow_pred_le_sixteen_mul_edgeBoundaryK`）：`[r]^k`（頂点 `Fin k → Fin r`、
一つの座標だけが 1 違う点どうしを辺とする）で `r ≥ 1`、`r^k/4 ≤ |C| ≤ 3r^k/4` なら
`3 r^{k-1} ≤ 16 |∂C|`（`c_k = 3/16`、`k` によらない）。`r` の仮定なしの形は
`three_mul_pow_le_sixteen_mul_edgeBoundaryK`（`3 r^k ≤ 16 r |∂C|`）。証明は道の議論
（`card_mul_card_compl_le`：`|C|·|Cᶜ| ≤ |∂C|·r^k·r`）で、2 次元の定理は使っていない。

原典にない限定：
* 次元は任意の `k` だが、定数は最適ではない（2 次元版 `r ≤ 4|∂C|`、k 次元版 `3r^{k-1} ≤ 16|∂C|`。
  原典では最適な定数）。体積の範囲は `[N/4, 3N/4]`（`N = r^k`）に固定。
* k 次元版の `r^{k-1}` の形は `0 < r` を仮定する（`k = 1, r = 0` では空集合が体積条件を満たし、
  `3 ≤ 0` となって成り立たないため）。
* 2 次元の型 `V r = Fin r × Fin r` と k 次元の型 `W 2 r = Fin 2 → Fin r` は別の型で、
  両者の同一視（2 次元版が k 次元版の特別な場合であること）はここでは示していない。
* 境界の辺は、`C` の点 `u` から `C` の外の点 `v` への隣接の有序対 `(u, v)` として数える
  （向きが `C` 側から決まるので、無向の境界辺 1 本を 1 回ずつ数えることになる）。
-/

open Finset

namespace GridIsoperimetric

/-- `r × r` の格子の頂点。 -/
abbrev V (r : ℕ) := Fin r × Fin r

/-- 格子グラフの隣接：同じ行で列が 1 違う、または同じ列で行が 1 違う。 -/
def Adj {r : ℕ} (u v : V r) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

instance {r : ℕ} (u v : V r) : Decidable (Adj u v) := by unfold Adj; infer_instance

/-- 辺境界：`u ∈ C`、`v ∉ C` で隣り合う有序対 `(u, v)`（無向の境界辺と一対一）。 -/
def edgeBoundary {r : ℕ} (C : Finset (V r)) : Finset (V r × V r) :=
  univ.filter (fun e => Adj e.1 e.2 ∧ e.1 ∈ C ∧ e.2 ∉ C)

/-- 1 次元の段差：`q a` かつ `¬ q (a+n)` なら、途中に `q j ∧ ¬ q (j+1)` がある。 -/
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

/-- 一本の線（`Fin r`）上で `p` が真の点と偽の点があれば、隣り合う真・偽の組がある。 -/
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

/-- 混ざった行には、その行の中の境界辺がある。 -/
lemma exists_boundary_in_row {r : ℕ} (C : Finset (V r)) (i : Fin r) {j₁ j₂ : Fin r}
    (h₁ : (i, j₁) ∈ C) (h₂ : (i, j₂) ∉ C) :
    ∃ e ∈ edgeBoundary C, e.1.1 = i := by
  obtain ⟨j, k, hjk, hj, hk⟩ := exists_adjacent_change (fun j => (i, j) ∈ C) h₁ h₂
  refine ⟨((i, j), (i, k)), ?_, rfl⟩
  simp only [edgeBoundary, mem_filter, mem_univ, true_and, Adj]
  exact ⟨by simp [hjk], hj, hk⟩

/-- 混ざった列には、その列の中の境界辺がある。 -/
lemma exists_boundary_in_col {r : ℕ} (C : Finset (V r)) (j : Fin r) {i₁ i₂ : Fin r}
    (h₁ : (i₁, j) ∈ C) (h₂ : (i₂, j) ∉ C) :
    ∃ e ∈ edgeBoundary C, e.1.2 = j := by
  obtain ⟨i, k, hik, hi, hk⟩ := exists_adjacent_change (fun i => (i, j) ∈ C) h₁ h₂
  refine ⟨((i, j), (k, j)), ?_, rfl⟩
  simp only [edgeBoundary, mem_filter, mem_univ, true_and, Adj]
  exact ⟨by simp [hik], hi, hk⟩

/-- 混ざった行（`C` の点と `C` の外の点を両方含む行）。 -/
def mixedRows {r : ℕ} (C : Finset (V r)) : Finset (Fin r) :=
  univ.filter (fun i => (∃ j, (i, j) ∈ C) ∧ ∃ j, (i, j) ∉ C)

lemma card_mixedRows_le {r : ℕ} (C : Finset (V r)) :
    (mixedRows C).card ≤ (edgeBoundary C).card := by
  refine le_trans (card_le_card ?_) (card_image_le (f := fun e : V r × V r => e.1.1))
  intro i hi
  simp only [mixedRows, mem_filter, mem_univ, true_and] at hi
  obtain ⟨⟨j₁, h₁⟩, ⟨j₂, h₂⟩⟩ := hi
  obtain ⟨e, he, rfl⟩ := exists_boundary_in_row C i h₁ h₂
  exact mem_image_of_mem _ he

/-- 体積が `r²/4` 以上 `3r²/4` 以下の頂点集合は、境界の辺が `r/4` 本以上。 -/
theorem card_le_four_mul_edgeBoundary (r : ℕ) (C : Finset (V r))
    (h₁ : r ^ 2 ≤ 4 * C.card) (h₂ : 4 * C.card ≤ 3 * r ^ 2) :
    r ≤ 4 * (edgeBoundary C).card := by
  have hcard : Fintype.card (V r) = r * r := by simp
  have hM := card_mixedRows_le C
  -- 混ざった行の数 `m` について `r * r ≤ 4 * m * r` なら結論が出る
  have finish : r * r ≤ 4 * (mixedRows C).card * r → r ≤ 4 * (edgeBoundary C).card := by
    intro h
    rcases Nat.eq_zero_or_pos r with hr | hr
    · omega
    · have := Nat.le_of_mul_le_mul_right h hr
      omega
  by_cases hfull : ∃ i, ∀ j, (i, j) ∈ C
  · by_cases hemp : ∃ i, ∀ j, (i, j) ∉ C
    · -- すべての列が混ざる
      obtain ⟨i₁, hi₁⟩ := hfull
      obtain ⟨i₂, hi₂⟩ := hemp
      have hsub : (univ : Finset (Fin r)) ⊆ (edgeBoundary C).image (fun e => e.1.2) := by
        intro j _
        obtain ⟨e, he, rfl⟩ := exists_boundary_in_col C j (hi₁ j) (hi₂ j)
        exact mem_image_of_mem _ he
      have := (card_le_card hsub).trans card_image_le
      simp only [card_univ, Fintype.card_fin] at this
      omega
    · -- どの行も `C` の点を含む：補集合は混ざった行に入る
      push Not at hemp
      have hsub : Cᶜ ⊆ (mixedRows C) ×ˢ (univ : Finset (Fin r)) := by
        rintro ⟨i, j⟩ hx
        rw [mem_compl] at hx
        simp only [mem_product, mixedRows, mem_filter, mem_univ, true_and, and_true]
        exact ⟨hemp i, j, hx⟩
      have hc := card_le_card hsub
      rw [card_product, card_univ, Fintype.card_fin] at hc
      have hadd := card_compl_add_card C
      rw [hcard] at hadd
      apply finish
      nlinarith
  · -- どの行も `C` の外の点を含む：`C` は混ざった行に入る
    push Not at hfull
    have hsub : C ⊆ (mixedRows C) ×ˢ (univ : Finset (Fin r)) := by
      rintro ⟨i, j⟩ hx
      simp only [mem_product, mixedRows, mem_filter, mem_univ, true_and, and_true]
      exact ⟨⟨j, hx⟩, hfull i⟩
    have hc := card_le_card hsub
    rw [card_product, card_univ, Fintype.card_fin] at hc
    apply finish
    nlinarith

/-! ## k 次元の格子 `[r]^k`

頂点は `Fin k → Fin r`、ちょうど一つの座標が 1 違い他の座標が等しい点どうしを辺とする。
`x ∈ C`、`y ∉ C` の組ごとに「座標 0, 1, …, k-1 の順に x の値を y の値へ取り替える」道を取り、
道の上の境界辺 1 本と、その辺から `(x, y)` を復元するための `r^k · r` 通りの情報を対応させる
（単射）。これで `|C|·|Cᶜ| ≤ |∂C| · r^{k+1}` が出て、体積の範囲から `3 r^{k-1} ≤ 16 |∂C|`。 -/

/-- `[r]^k` の格子の頂点。 -/
abbrev W (k r : ℕ) := Fin k → Fin r

/-- `[r]^k` の格子の隣接：ある座標 `i` だけが 1 違い、他の座標は等しい。 -/
def AdjK {k r : ℕ} (u v : W k r) : Prop :=
  ∃ i, (∀ j, j ≠ i → u j = v j) ∧ ((u i).val + 1 = (v i).val ∨ (v i).val + 1 = (u i).val)

instance {k r : ℕ} (u v : W k r) : Decidable (AdjK u v) := by unfold AdjK; infer_instance

/-- `[r]^k` の辺境界：`u ∈ C`、`v ∉ C` で隣り合う有序対 `(u, v)`。 -/
def edgeBoundaryK {k r : ℕ} (C : Finset (W k r)) : Finset (W k r × W k r) :=
  univ.filter (fun e => AdjK e.1 e.2 ∧ e.1 ∈ C ∧ e.2 ∉ C)

/-- 中間点：座標 `j < n` は `y`、それ以外は `x`。 -/
def hyb {k r : ℕ} (x y : W k r) (n : ℕ) : W k r := fun j => if j.val < n then y j else x j

/-- `x ∈ C`、`y ∉ C` なら、ある `t` で、中間点 `hyb x y t` を通る方向 `t` の線の上に
隣り合う `C` の点と `C` の外の点がある。 -/
lemma exists_crossing {k r : ℕ} (C : Finset (W k r)) {x y : W k r} (hx : x ∈ C) (hy : y ∉ C) :
    ∃ t : Fin k, ∃ a b : Fin r, (a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧
      Function.update (hyb x y t.val) t a ∈ C ∧ Function.update (hyb x y t.val) t b ∉ C := by
  have h0 : hyb x y 0 = x := by funext j; simp [hyb]
  have hk : hyb x y k = y := by funext j; simp [hyb, j.isLt]
  obtain ⟨n, -, hn, hq, hq'⟩ := exists_step (fun n => hyb x y n ∈ C) k 0
    (by simpa [h0] using hx) (by simpa [hk] using hy)
  have hnk : n < k := by omega
  set t : Fin k := ⟨n, hnk⟩ with ht
  have e1 : Function.update (hyb x y n) t (x t) = hyb x y n := by
    funext j
    by_cases hj : j = t
    · subst hj; simp [hyb, ht]
    · rw [Function.update_of_ne hj]
  have e2 : Function.update (hyb x y n) t (y t) = hyb x y (n + 1) := by
    funext j
    by_cases hj : j = t
    · subst hj; simp [hyb, ht]
    · rw [Function.update_of_ne hj]
      have : j.val ≠ n := fun h => hj (Fin.ext h)
      simp only [hyb]
      split_ifs <;> first | rfl | omega
  obtain ⟨a, b, hab, ha, hb⟩ :=
    exists_adjacent_change (fun a => Function.update (hyb x y n) t a ∈ C) (a := x t) (b := y t)
      (by simp only [e1]; exact hq) (by simp only [e2]; exact hq')
  exact ⟨t, a, b, hab, ha, hb⟩

/-- 道の議論：`|C| · |Cᶜ| ≤ |∂C| · r^k · r`。 -/
lemma card_mul_card_compl_le {k r : ℕ} (C : Finset (W k r)) :
    C.card * Cᶜ.card ≤ (edgeBoundaryK C).card * (r ^ k * r) := by
  have key : ∀ p : (C ×ˢ Cᶜ : Finset (W k r × W k r)), ∃ t : Fin k, ∃ a b : Fin r,
      (a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧
      Function.update (hyb p.1.1 p.1.2 t.val) t a ∈ C ∧
      Function.update (hyb p.1.1 p.1.2 t.val) t b ∉ C := by
    rintro ⟨⟨x, y⟩, hp⟩
    rw [mem_product, mem_compl] at hp
    exact exists_crossing C hp.1 hp.2
  choose t a b hab ha hb using key
  let E : {p // p ∈ C ×ˢ Cᶜ} → {e // e ∈ edgeBoundaryK C} :=
    fun p => ⟨(Function.update (hyb p.1.1 p.1.2 (t p).val) (t p) (a p),
      Function.update (hyb p.1.1 p.1.2 (t p).val) (t p) (b p)), by
      simp only [edgeBoundaryK, mem_filter, mem_univ, true_and]
      refine ⟨⟨t p, fun j hj => ?_, ?_⟩, ha p, hb p⟩
      · simp [Function.update_of_ne hj]
      · simpa using hab p⟩
  let f : {p // p ∈ C ×ˢ Cᶜ} → {e // e ∈ edgeBoundaryK C} × (W k r × Fin r) :=
    fun p => (E p, (fun j => if j.val ≤ (t p).val then p.1.1 j else p.1.2 j, p.1.2 (t p)))
  have hf : Function.Injective f := by
    intro p q h
    have h1 := congrArg (fun z => z.1.1.1) h
    have h2 := congrArg (fun z => z.1.1.2) h
    have h3 := congrArg (fun z => z.2.1) h
    have h4 := congrArg (fun z => z.2.2) h
    simp only [f, E] at h1 h2 h3 h4
    have htq : t p = t q := by
      by_contra hne
      have e1 := congrFun h1 (t p)
      have e2 := congrFun h2 (t p)
      rw [Function.update_self, Function.update_of_ne hne] at e1 e2
      have := hab p
      rw [e1, e2] at this
      omega
    rw [htq] at h1 h2 h3 h4
    apply Subtype.ext
    apply Prod.ext
    · funext j
      by_cases hle : j.val ≤ (t q).val
      · have := congrFun h3 j
        simpa [hle] using this
      · have hne : j ≠ t q := fun h => hle (h ▸ le_refl _)
        have := congrFun h1 j
        rw [Function.update_of_ne hne, Function.update_of_ne hne] at this
        have hlt : ¬ j.val < (t q).val := by omega
        simpa [hyb, hlt] using this
    · funext j
      rcases lt_trichotomy j.val (t q).val with hlt | heq | hgt
      · have hne : j ≠ t q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        have := congrFun h1 j
        rw [Function.update_of_ne hne, Function.update_of_ne hne] at this
        simpa [hyb, hlt] using this
      · have : j = t q := Fin.ext heq
        subst this
        exact h4
      · have := congrFun h3 j
        have hle : ¬ j.val ≤ (t q).val := by omega
        simpa [hle] using this
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    card_product] at this
  exact this

/-- `[r]^k` の格子で体積が `r^k/4` 以上 `3r^k/4` 以下なら `3 r^k ≤ 16 r |∂C|`
（`r` についての仮定なしの形）。 -/
theorem three_mul_pow_le_sixteen_mul_edgeBoundaryK (k r : ℕ) (C : Finset (W k r))
    (h₁ : r ^ k ≤ 4 * C.card) (h₂ : 4 * C.card ≤ 3 * r ^ k) :
    3 * r ^ k ≤ 16 * r * (edgeBoundaryK C).card := by
  have hE := card_mul_card_compl_le C
  have hadd := card_compl_add_card C
  have hcard : Fintype.card (W k r) = r ^ k := by simp
  rw [hcard] at hadd
  set N := r ^ k
  set B := (edgeBoundaryK C).card
  set c := C.card
  have hc' : Cᶜ.card = N - c := by omega
  rw [hc'] at hE
  have h3 : 3 * N * N ≤ 16 * (c * (N - c)) := by
    obtain ⟨d, hd⟩ : ∃ d, N = c + d := ⟨N - c, by omega⟩
    rw [hd, Nat.add_sub_cancel_left]
    rw [hd] at h₁ h₂
    nlinarith
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hN]; omega
  · have : 3 * N * N ≤ (16 * r * B) * N := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hN

/-- **k 次元版**：`r ≥ 1` の `[r]^k` の格子で `r^k/4 ≤ |C| ≤ 3r^k/4` なら、
境界の辺（`C` 側から数えた有序対）は `(3/16) · r^{k-1}` 本以上（`c_k = 3/16`、`k` によらない）。 -/
theorem three_mul_pow_pred_le_sixteen_mul_edgeBoundaryK (k r : ℕ) (hr : 0 < r)
    (C : Finset (W k r)) (h₁ : r ^ k ≤ 4 * C.card) (h₂ : 4 * C.card ≤ 3 * r ^ k) :
    3 * r ^ (k - 1) ≤ 16 * (edgeBoundaryK C).card := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp at h₁ h₂; omega
  · have hmain := three_mul_pow_le_sixteen_mul_edgeBoundaryK k r C h₁ h₂
    have hpow : r ^ k = r * r ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow] at hmain
    have : r * (3 * r ^ (k - 1)) ≤ r * (16 * (edgeBoundaryK C).card) := by
      calc r * (3 * r ^ (k - 1)) = 3 * (r * r ^ (k - 1)) := by ring
        _ ≤ 16 * r * (edgeBoundaryK C).card := hmain
        _ = r * (16 * (edgeBoundaryK C).card) := by ring
    exact Nat.le_of_mul_le_mul_left this hr

end GridIsoperimetric
