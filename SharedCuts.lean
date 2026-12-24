import Mathlib

/-!
# SharedCuts

仮定の束 `Shared d δ` を満たす実体を、切断（点集合の 2 分割）の非負結合として作る。

* 切断 1 つ（`shared_cut`）、非負倍（`shared_smul`）、和（`shared_add`）、有限和（`shared_sum`）。
* 星型の木 `ι × ℝ≥0`（足 `ι` は有限）：`star_cut_sum`、`shared_star`。
* 直線：`line_cut_sum`、`shared_line_of_cuts`。
* 切断の非負結合で書けることの障害：`not_cut_sum_of_pentagonal`。

`Shared` は `DIMENTION/OmegaBound.lean` の同名の定義の写し（import できないため書き写した）。
-/

namespace DIMENTION.SharedCuts

open scoped NNReal

section Basic

variable {X : Type*} [DecidableEq X]

/-- 仮定の束（`DIMENTION.OmegaBound.Shared` の写し）。 -/
structure Shared (d : X → X → ℝ) (δ : Finset X → ℝ) : Prop where
  mono : ∀ S T : Finset X, S ⊆ T → δ S ≤ δ T
  submod : ∀ A B : Finset X, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B
  two : ∀ a b : X, a ≠ b → δ {a, b} = d a b
  three : ∀ a b z : X, a ≠ b → b ≠ z → a ≠ z → 2 * δ {a, b, z} ≤ d a b + d b z + d z a
  symm : ∀ a b : X, d a b = d b a

open Classical in
/-- `a` と `b` の一方だけが `C` に入るとき 1、そうでなければ 0。 -/
noncomputable def sep {X : Type*} (C : Set X) (a b : X) : ℝ :=
  if Xor (a ∈ C) (b ∈ C) then 1 else 0

open Classical in
/-- `S` が `C` に入る点と入らない点の両方を含むとき 1、そうでなければ 0。 -/
noncomputable def split {X : Type*} (C : Set X) (S : Finset X) : ℝ :=
  if (∃ x ∈ S, x ∈ C) ∧ (∃ y ∈ S, y ∉ C) then 1 else 0

/-- 2 点集合の `split` は `sep`（`a = b` でもよい）。 -/
theorem split_pair (C : Set X) (a b : X) : split C {a, b} = sep C a b := by
  unfold split sep
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [ha, hb, Xor]

/-- 命題 4 つの指示関数の不等式（劣モジュラ性の場合分け）。 -/
theorem ite_add_le {U I P Q : Prop} [Decidable U] [Decidable I] [Decidable P] [Decidable Q]
    (hU : U → P ∨ Q) (hI : I → P ∧ Q) :
    (if U then (1 : ℝ) else 0) + (if I then 1 else 0) ≤
      (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hi : I <;> by_cases hu : U <;> by_cases hp : P <;> by_cases hq : Q <;>
    simp only [hi, hu, hp, hq, if_true, if_false] <;> first | (exfalso; tauto) | norm_num

/-- 切断 1 つは `Shared`。 -/
theorem shared_cut (C : Set X) : Shared (sep C) (split C) where
  mono := by
    intro S T h
    unfold split
    split_ifs with h1 h2
    · exact le_refl _
    · obtain ⟨⟨x, hx, hxC⟩, ⟨y, hy, hyC⟩⟩ := h1
      exact absurd ⟨⟨x, h hx, hxC⟩, ⟨y, h hy, hyC⟩⟩ h2
    · exact zero_le_one
    · exact le_refl _
  submod := by
    rintro A B ⟨z, hz⟩
    have hzA := (Finset.mem_inter.mp hz).1
    have hzB := (Finset.mem_inter.mp hz).2
    -- 交わりが分かれれば A も B も分かれる
    have hI : ((∃ x ∈ A ∩ B, x ∈ C) ∧ (∃ y ∈ A ∩ B, y ∉ C)) →
        ((∃ x ∈ A, x ∈ C) ∧ (∃ y ∈ A, y ∉ C)) ∧ ((∃ x ∈ B, x ∈ C) ∧ (∃ y ∈ B, y ∉ C)) := by
      rintro ⟨⟨x, hx, hxC⟩, ⟨y, hy, hyC⟩⟩
      rw [Finset.mem_inter] at hx hy
      exact ⟨⟨⟨x, hx.1, hxC⟩, ⟨y, hy.1, hyC⟩⟩, ⟨⟨x, hx.2, hxC⟩, ⟨y, hy.2, hyC⟩⟩⟩
    -- 合併が分かれれば A か B が分かれる（共有点 z を使う）
    have hU : ((∃ x ∈ A ∪ B, x ∈ C) ∧ (∃ y ∈ A ∪ B, y ∉ C)) →
        ((∃ x ∈ A, x ∈ C) ∧ (∃ y ∈ A, y ∉ C)) ∨ ((∃ x ∈ B, x ∈ C) ∧ (∃ y ∈ B, y ∉ C)) := by
      rintro ⟨⟨x, hx, hxC⟩, ⟨y, hy, hyC⟩⟩
      rw [Finset.mem_union] at hx hy
      by_cases hzC : z ∈ C
      · rcases hy with hy | hy
        · exact Or.inl ⟨⟨z, hzA, hzC⟩, ⟨y, hy, hyC⟩⟩
        · exact Or.inr ⟨⟨z, hzB, hzC⟩, ⟨y, hy, hyC⟩⟩
      · rcases hx with hx | hx
        · exact Or.inl ⟨⟨x, hx, hxC⟩, ⟨z, hzA, hzC⟩⟩
        · exact Or.inr ⟨⟨x, hx, hxC⟩, ⟨z, hzB, hzC⟩⟩
    unfold split
    classical
    convert ite_add_le hU hI
  two := fun a b _ => split_pair C a b
  three := by
    intro a b z _ _ _
    unfold split sep
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> by_cases hz : z ∈ C <;>
      simp [ha, hb, hz, Xor] <;> norm_num
  symm := by
    intro a b
    unfold sep
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [ha, hb, Xor]

/-- 非負倍。 -/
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

/-- 和。 -/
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

/-- 零。 -/
theorem shared_zero : Shared (fun _ _ : X => (0 : ℝ)) (fun _ => 0) := by
  constructor <;> intros <;> simp

/-- 切断の有限個の非負結合（添字は `Finset`）。 -/
theorem shared_sum_finset {κ : Type*} (s : Finset κ) (C : κ → Set X) (w : κ → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) :
    Shared (fun a b => ∑ k ∈ s, w k * sep (C k) a b) (fun S => ∑ k ∈ s, w k * split (C k) S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (shared_zero (X := X))
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact shared_add (shared_smul (shared_cut (C k)) (w k) (hw k (Finset.mem_insert_self _ _)))
      (ih fun j hj => hw j (Finset.mem_insert_of_mem hj))

/-- 切断の有限個の非負結合（添字は有限型）。 -/
theorem shared_sum {κ : Type*} [Fintype κ] (C : κ → Set X) (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    Shared (fun a b => ∑ k, w k * sep (C k) a b) (fun S => ∑ k, w k * split (C k) S) :=
  shared_sum_finset Finset.univ C w fun k _ => hw k

/-- `Shared` は有限集合ごとに確かめればよい。 -/
theorem shared_of_local {d : X → X → ℝ} {δ : Finset X → ℝ}
    (h : ∀ T : Finset X, ∃ (d' : X → X → ℝ) (δ' : Finset X → ℝ), Shared d' δ' ∧
      (∀ a ∈ T, ∀ b ∈ T, d a b = d' a b) ∧ ∀ S ⊆ T, δ S = δ' S) : Shared d δ where
  mono := by
    intro S T hST
    obtain ⟨d', δ', hs, -, h2⟩ := h T
    rw [h2 S hST, h2 T subset_rfl]
    exact hs.mono S T hST
  submod := by
    intro A B hI
    obtain ⟨d', δ', hs, -, h2⟩ := h (A ∪ B)
    rw [h2 _ subset_rfl, h2 _ (Finset.inter_subset_left.trans Finset.subset_union_left),
      h2 _ Finset.subset_union_left, h2 _ Finset.subset_union_right]
    exact hs.submod A B hI
  two := by
    intro a b hab
    obtain ⟨d', δ', hs, h1, h2⟩ := h {a, b}
    rw [h2 _ subset_rfl, h1 a (by simp) b (by simp)]
    exact hs.two a b hab
  three := by
    intro a b z hab hbz haz
    obtain ⟨d', δ', hs, h1, h2⟩ := h {a, b, z}
    rw [h2 _ subset_rfl, h1 a (by simp) b (by simp), h1 b (by simp) z (by simp),
      h1 z (by simp) a (by simp)]
    exact hs.three a b z hab hbz haz
  symm := by
    intro a b
    obtain ⟨d', δ', hs, h1, -⟩ := h {a, b}
    rw [h1 a (by simp) b (by simp), h1 b (by simp) a (by simp)]
    exact hs.symm a b

end Basic

/-! ## しきい値の重み -/

/-- 有限集合 `R ⊂ ℝ` の隣り合う点の隙間を重みにすると、`s < t ≤ r` の重みの和は `r - s`。 -/
theorem exists_gap (R : Finset ℝ) : ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧
    ∀ s ∈ R, ∀ r ∈ R, s ≤ r → ∑ t ∈ R, w t * (if s < t ∧ t ≤ r then 1 else 0) = r - s := by
  induction R using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, fun _ => le_refl _, by simp⟩
  | insert m R hm ih =>
    obtain ⟨w, hw, h⟩ := ih
    have hmR : m ∉ R := fun hh => lt_irrefl _ (hm m hh)
    rcases R.eq_empty_or_nonempty with rfl | hR
    · refine ⟨fun _ => 0, fun _ => le_refl _, ?_⟩
      intro s hs r hr _
      simp at hs hr
      simp [hs, hr]
    · have hM := R.max'_mem hR
      set M := R.max' hR with hMdef
      have hle : ∀ t ∈ R, t ≤ M := fun t ht => R.le_max' t ht
      refine ⟨fun t => if t = m then m - M else w t, ?_, ?_⟩
      · intro t
        dsimp only
        split_ifs
        · linarith [hm M hM]
        · exact hw t
      · intro s hs r hr hsr
        rw [Finset.sum_insert hmR]
        beta_reduce
        have hsum : ∑ t ∈ R, (if t = m then m - M else w t) * (if s < t ∧ t ≤ r then 1 else 0)
            = ∑ t ∈ R, w t * (if s < t ∧ t ≤ r then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [if_neg (fun e : t = m => hmR (e ▸ ht))]
        rw [hsum, if_pos rfl]
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · rcases Finset.mem_insert.mp hs with rfl | hs
          · rw [if_neg (fun hh => lt_irrefl _ hh.1), Finset.sum_eq_zero]
            · ring
            · intro t ht
              rw [if_neg (fun hh => absurd (hm t ht) (not_lt.mpr hh.1.le)), mul_zero]
          · rw [if_pos ⟨hm s hs, le_refl _⟩]
            have : ∑ t ∈ R, w t * (if s < t ∧ t ≤ r then (1 : ℝ) else 0)
                = ∑ t ∈ R, w t * (if s < t ∧ t ≤ M then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              simp only [(hm t ht).le, hle t ht]
            rw [this, h s hs M hM (hle s hs)]
            ring
        · have hs' : s ∈ R := by
            rcases Finset.mem_insert.mp hs with rfl | hs
            · exact absurd (hm r hr') (not_lt.mpr hsr)
            · exact hs
          rw [if_neg (fun hh => absurd (hm r hr') (not_lt.mpr hh.2)), h s hs' r hr' hsr]
          ring

/-! ## 直線 -/

/-- 直線の上の点集合の幅（最大 − 最小、空集合では 0）。`OmegaBound.shared_line` の `δ` と同じ式。 -/
noncomputable def width (S : Finset ℝ) : ℝ :=
  if h : S.Nonempty then S.max' h - S.min' h else 0

theorem width_pair (a b : ℝ) : width {a, b} = |a - b| := by
  have hS : ({a, b} : Finset ℝ).Nonempty := ⟨a, by simp⟩
  rw [width, dif_pos hS, Finset.max'_eq_sup', Finset.min'_eq_inf']
  simp [Finset.sup'_insert, Finset.inf'_insert, max_sub_min_eq_abs, abs_sub_comm]

/-- 有限集合 `R` の上で、直線の距離と幅は、しきい値の切断 `{x | t ≤ x}`（`t ∈ R`）の非負結合。 -/
theorem line_cut_sum (R : Finset ℝ) : ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧
    (∀ a ∈ R, ∀ b ∈ R, |a - b| = ∑ t ∈ R, w t * sep {x : ℝ | t ≤ x} a b) ∧
    ∀ S ⊆ R, width S = ∑ t ∈ R, w t * split {x : ℝ | t ≤ x} S := by
  obtain ⟨w, hw, h⟩ := exists_gap R
  have key : ∀ S ⊆ R, width S = ∑ t ∈ R, w t * split {x : ℝ | t ≤ x} S := by
    intro S hSR
    by_cases hS : S.Nonempty
    · rw [width, dif_pos hS, ← h _ (hSR (S.min'_mem hS)) _ (hSR (S.max'_mem hS))
        (S.min'_le _ (S.max'_mem hS))]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold split
      congr 1
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨_, S.max'_mem hS, h2⟩, ⟨_, S.min'_mem hS, not_le.mpr h1⟩⟩
      · rintro ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyt⟩⟩
        exact ⟨(S.min'_le y hy).trans_lt (not_le.mp hyt), le_trans hxt (S.le_max' x hx)⟩
    · rw [width, dif_neg hS, Finset.not_nonempty_iff_eq_empty.mp hS]
      simp [split]
  refine ⟨w, hw, ?_, key⟩
  intro a ha b hb
  rw [← width_pair, key {a, b} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)]
  simp only [split_pair]

/-- `OmegaBound.shared_line` と同じ主張を切断の非負結合から出し直したもの。 -/
theorem shared_line_of_cuts : Shared (fun a b : ℝ => |a - b|) width := by
  refine shared_of_local fun T => ?_
  obtain ⟨w, hw, h1, h2⟩ := line_cut_sum T
  exact ⟨_, _, shared_sum_finset T (fun t => {x : ℝ | t ≤ x}) w (fun k _ => hw k), h1, h2⟩

/-! ## 星型の木 -/

section Star

variable {ι : Type*} [DecidableEq ι]

/-- 星型の木の距離。点は `(足, 半径)`。半径 0 の点どうしは距離 0（すべて中心を表す）。 -/
noncomputable def starDist (a b : ι × ℝ≥0) : ℝ :=
  if a.1 = b.1 then |(a.2 : ℝ) - b.2| else a.2 + b.2

/-- `S` の点が足 `i` の上で届く最大の半径（足 `i` に点が無ければ 0）。 -/
noncomputable def reach (S : Finset (ι × ℝ≥0)) (i : ι) : ℝ≥0 :=
  S.sup fun x => if x.1 = i then x.2 else 0

variable [Fintype ι]

open Classical in
/-- `S` の張る部分木の全長。全点が 1 本の足に乗るなら半径の最大 − 最小（空なら 0）、
2 本以上の足にまたがるなら、足ごとに届く最大の半径の和。 -/
noncomputable def starLen (S : Finset (ι × ℝ≥0)) : ℝ :=
  if ∃ i, ∀ x ∈ S, x.1 = i then
    if h : S.Nonempty then ((S.sup' h Prod.snd : ℝ≥0) : ℝ) - (S.inf' h Prod.snd : ℝ≥0) else 0
  else ∑ i, (reach S i : ℝ)

/-- 足 `i` の半径 `t` のところで木を切る切断（外側の部分）。 -/
def legCut (i : ι) (t : ℝ) : Set (ι × ℝ≥0) := {x | x.1 = i ∧ t ≤ x.2}

theorem starLen_pair (a b : ι × ℝ≥0) : starLen {a, b} = starDist a b := by
  unfold starLen starDist
  by_cases hab : a.1 = b.1
  · have hS : ({a, b} : Finset (ι × ℝ≥0)).Nonempty := ⟨a, by simp⟩
    rw [if_pos ⟨b.1, by simp [hab]⟩, if_pos hab, dif_pos hS]
    simp [Finset.sup'_insert, Finset.inf'_insert, max_sub_min_eq_abs, abs_sub_comm]
  · rw [if_neg, if_neg hab]
    · have : ∀ i, (reach {a, b} i : ℝ)
          = (if a.1 = i then (a.2 : ℝ) else 0) + (if b.1 = i then (b.2 : ℝ) else 0) := by
        intro i
        unfold reach
        by_cases h1 : a.1 = i <;> by_cases h2 : b.1 = i
        · exact absurd (h1.trans h2.symm) hab
        all_goals simp [h1, h2]
      simp [this, Finset.sum_add_distrib]
    · rintro ⟨i, hi⟩
      exact hab ((hi a (by simp)).trans (hi b (by simp)).symm)

/-- 半径が有限集合 `R` に入る点の上で、星型の木の距離と部分木の全長は、
切断 `legCut i t`（`i` は足、`t ∈ insert 0 R`）の同じ重みでの非負結合。 -/
theorem star_cut_sum (R : Finset ℝ) : ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧
    (∀ a b : ι × ℝ≥0, (a.2 : ℝ) ∈ R → (b.2 : ℝ) ∈ R →
      starDist a b = ∑ k ∈ (Finset.univ : Finset ι) ×ˢ insert 0 R,
        w k.2 * sep (legCut k.1 k.2) a b) ∧
    ∀ S : Finset (ι × ℝ≥0), (∀ x ∈ S, (x.2 : ℝ) ∈ R) →
      starLen S = ∑ k ∈ (Finset.univ : Finset ι) ×ˢ insert 0 R,
        w k.2 * split (legCut k.1 k.2) S := by
  obtain ⟨w, hw, h⟩ := exists_gap (insert 0 R)
  have key : ∀ S : Finset (ι × ℝ≥0), (∀ x ∈ S, (x.2 : ℝ) ∈ R) →
      starLen S = ∑ k ∈ (Finset.univ : Finset ι) ×ˢ insert 0 R,
        (if k.2 ≤ 0 then 0 else w k.2) * split (legCut k.1 k.2) S := by
    intro S hSR
    rw [Finset.sum_product]
    unfold starLen
    by_cases hleg : ∃ i, ∀ x ∈ S, x.1 = i
    · rw [if_pos hleg]
      obtain ⟨j, hj⟩ := hleg
      by_cases hS : S.Nonempty
      · rw [dif_pos hS]
        obtain ⟨u, hu, hu'⟩ := S.exists_mem_eq_sup' hS Prod.snd
        obtain ⟨v, hv, hv'⟩ := S.exists_mem_eq_inf' hS Prod.snd
        have hmax : ∀ x ∈ S, (x.2 : ℝ) ≤ u.2 := fun x hx => by
          have := S.le_sup' Prod.snd hx
          rw [hu'] at this
          exact_mod_cast this
        have hmin : ∀ x ∈ S, (v.2 : ℝ) ≤ x.2 := fun x hx => by
          have := S.inf'_le Prod.snd hx
          rw [hv'] at this
          exact_mod_cast this
        rw [hu', hv', Finset.sum_eq_single j]
        · rw [← h _ (Finset.mem_insert_of_mem (hSR v hv)) _ (Finset.mem_insert_of_mem (hSR u hu))
            (hmax v hv)]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t ≤ 0
          · rw [if_neg (fun hh => absurd (v.2.2 : (0 : ℝ) ≤ v.2) (not_le.mpr (hh.1.trans_le ht))),
              if_pos ht]
            ring
          · rw [if_neg ht]
            unfold split
            congr 1
            classical
            refine if_congr ?_ rfl rfl
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨⟨u, hu, hj u hu, h2⟩, ⟨v, hv, fun hh => absurd hh.2 (not_le.mpr h1)⟩⟩
            · rintro ⟨⟨x, hx, -, hxt⟩, ⟨y, hy, hyt⟩⟩
              refine ⟨(hmin y hy).trans_lt ?_, le_trans hxt (hmax x hx)⟩
              by_contra hh
              exact hyt ⟨hj y hy, not_lt.mp hh⟩
        · intro i _ hij
          refine Finset.sum_eq_zero fun t _ => ?_
          have h0 : split (legCut i t) S = 0 := by
            refine if_neg ?_
            rintro ⟨⟨x, hx, hxi, -⟩, -⟩
            exact hij (hxi.symm.trans (hj x hx))
          rw [h0, mul_zero]
        · intro hh
          exact absurd (Finset.mem_univ j) hh
      · rw [dif_neg hS, Finset.not_nonempty_iff_eq_empty.mp hS]
        simp [split]
    · rw [if_neg hleg]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : ∀ x ∈ S, x.1 = i → (x.2 : ℝ) ≤ reach S i := fun x hx hxi => by
        have := Finset.le_sup (f := fun x : ι × ℝ≥0 => if x.1 = i then x.2 else 0) hx
        simp only [hxi, if_true] at this
        exact_mod_cast this
      have hSne : S.Nonempty := by
        by_contra hh
        rw [Finset.not_nonempty_iff_eq_empty] at hh
        exact hleg ⟨i, by simp [hh]⟩
      have hatt : reach S i = 0 ∨ ∃ x ∈ S, x.1 = i ∧ reach S i = x.2 := by
        obtain ⟨x, hx, hx'⟩ := S.exists_mem_eq_sup hSne
          (fun x : ι × ℝ≥0 => if x.1 = i then x.2 else 0)
        by_cases hxi : x.1 = i
        · exact Or.inr ⟨x, hx, hxi, by rw [reach, hx', if_pos hxi]⟩
        · exact Or.inl (by rw [reach, hx', if_neg hxi])
      have hmem : (reach S i : ℝ) ∈ insert (0 : ℝ) R := by
        rcases hatt with h0 | ⟨x, hx, -, h0⟩
        · simp [h0]
        · rw [h0]
          exact Finset.mem_insert_of_mem (hSR x hx)
      have h0 := h 0 (Finset.mem_insert_self _ _) _ hmem (reach S i).2
      rw [sub_zero] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t ≤ 0
      · rw [if_neg (fun hh => absurd ht (not_le.mpr hh.1)), if_pos ht]
        ring
      · rw [if_neg ht]
        unfold split
        congr 1
        classical
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ⟨h1, h2⟩
          constructor
          · rcases hatt with h3 | ⟨x, hx, hxi, h3⟩
            · rw [h3] at h2
              exact absurd h2 ht
            · exact ⟨x, hx, hxi, by rw [← h3]; exact h2⟩
          · by_contra hh
            push Not at hh
            exact hleg ⟨i, fun x hx => (hh x hx).1⟩
        · rintro ⟨⟨x, hx, hxi, hxt⟩, -⟩
          exact ⟨not_le.mp ht, le_trans hxt (hle x hx hxi)⟩
  refine ⟨fun t => if t ≤ 0 then 0 else w t, ?_, ?_, key⟩
  · intro t
    dsimp only
    split_ifs
    · exact le_refl _
    · exact hw t
  · intro a b ha hb
    rw [← starLen_pair, key {a, b}
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)]
    simp only [split_pair]

/-- 実体 1：星型の木（足は有限本、半径は任意の非負実数）の全体の上で、距離と部分木の全長は
`Shared`。 -/
theorem shared_star : Shared (starDist (ι := ι)) starLen := by
  refine shared_of_local fun T => ?_
  obtain ⟨w, hw, h1, h2⟩ := star_cut_sum (ι := ι) (T.image fun x => (x.2 : ℝ))
  have hm : ∀ x ∈ T, (x.2 : ℝ) ∈ T.image fun x => (x.2 : ℝ) := fun x hx =>
    Finset.mem_image_of_mem (fun x : ι × ℝ≥0 => (x.2 : ℝ)) hx
  exact ⟨_, _, shared_sum_finset _ (fun k : ι × ℝ => legCut k.1 k.2) (fun k => w k.2)
    (fun k _ => hw k.2), fun a ha b hb => h1 a b (hm a ha) (hm b hb),
    fun S hS => h2 S fun x hx => hm x (hS hx)⟩

/-- 異なる 3 本の足の上の 3 点の張る部分木の全長は半径の和。 -/
theorem starLen_three {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s t : ℝ≥0) :
    starLen {(i, r), (j, s), (k, t)} = r + s + t := by
  unfold starLen
  rw [if_neg]
  · have : ∀ l, (reach {(i, r), (j, s), (k, t)} l : ℝ)
        = (if i = l then (r : ℝ) else 0) + (if j = l then (s : ℝ) else 0)
          + (if k = l then (t : ℝ) else 0) := by
      intro l
      unfold reach
      by_cases h1 : i = l
      · subst h1
        simp [hij.symm, hik.symm]
      · by_cases h2 : j = l
        · subst h2
          simp [hij, hjk.symm]
        · by_cases h3 : k = l <;> simp [h1, h2, h3]
    simp [this, Finset.sum_add_distrib]
  · rintro ⟨l, hl⟩
    exact hij ((hl (i, r) (by simp)).trans (hl (j, s) (by simp)).symm)

/-- 異なる 3 本の足の上の 3 点では、3 点の条項が等号になる。 -/
theorem star_three_eq {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s t : ℝ≥0) :
    2 * starLen {(i, r), (j, s), (k, t)} =
      starDist (i, r) (j, s) + starDist (j, s) (k, t) + starDist (k, t) (i, r) := by
  rw [starLen_three hij hjk hik]
  simp only [starDist, if_neg hij, if_neg hjk, if_neg hik.symm]
  ring

end Star

/-- 三脚（足 3 本、先端の半径 `h`、中心は `(0, 0)`）の値：先端どうし `2h`、先端と中心 `h`、
先端 2 つの部分木 `2h`、先端 3 つの部分木 `3h`、3 点の条項は等号。 -/
theorem tripod_values (h : ℝ≥0) :
    (∀ i j : Fin 3, i ≠ j → starDist (i, h) (j, h) = 2 * h) ∧
    (∀ i : Fin 3, starDist (i, h) ((0 : Fin 3), 0) = h) ∧
    (∀ i j : Fin 3, i ≠ j → starLen {(i, h), (j, h)} = 2 * h) ∧
    starLen {((0 : Fin 3), h), ((1 : Fin 3), h), ((2 : Fin 3), h)} = 3 * h ∧
    2 * starLen {((0 : Fin 3), h), ((1 : Fin 3), h), ((2 : Fin 3), h)} =
      starDist ((0 : Fin 3), h) ((1 : Fin 3), h) + starDist ((1 : Fin 3), h) ((2 : Fin 3), h)
        + starDist ((2 : Fin 3), h) ((0 : Fin 3), h) := by
  have h1 : ∀ i j : Fin 3, i ≠ j → starDist (i, h) (j, h) = 2 * h := by
    intro i j hij
    simp only [starDist, if_neg hij]
    ring
  refine ⟨h1, ?_, ?_, ?_, star_three_eq (by decide) (by decide) (by decide) h h h⟩
  · intro i
    unfold starDist
    split_ifs <;> simp
  · intro i j hij
    rw [starLen_pair, h1 i j hij]
  · rw [starLen_three (by decide) (by decide) (by decide)]
    ring

/-! ## 5 点の不等式（pentagonal） -/

section Pentagonal

variable {X : Type*}

/-- 切断 1 つについての 5 点の不等式（点の重複は許す）。 -/
theorem pentagonal_cut (C : Set X) (a₁ a₂ a₃ p q : X) :
    sep C a₁ a₂ + sep C a₂ a₃ + sep C a₃ a₁ + sep C p q ≤
      (sep C a₁ p + sep C a₁ q) + (sep C a₂ p + sep C a₂ q) + (sep C a₃ p + sep C a₃ q) := by
  unfold sep
  by_cases h1 : a₁ ∈ C <;> by_cases h2 : a₂ ∈ C <;> by_cases h3 : a₃ ∈ C <;>
    by_cases hp : p ∈ C <;> by_cases hq : q ∈ C <;>
    simp only [h1, h2, h3, hp, hq, Xor] <;> norm_num

/-- 切断の非負結合は 5 点の不等式を満たす。 -/
theorem pentagonal_of_cut_sum {κ : Type*} (s : Finset κ) (C : κ → Set X) (w : κ → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) {d : X → X → ℝ} (hd : ∀ a b, d a b = ∑ k ∈ s, w k * sep (C k) a b)
    (a₁ a₂ a₃ p q : X) :
    d a₁ a₂ + d a₂ a₃ + d a₃ a₁ + d p q ≤
      (d a₁ p + d a₁ q) + (d a₂ p + d a₂ q) + (d a₃ p + d a₃ q) := by
  simp only [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have := mul_le_mul_of_nonneg_left (pentagonal_cut (C k) a₁ a₂ a₃ p q) (hw k hk)
  linarith

/-- 5 点の不等式を破る `d` は、切断の有限個の非負結合では書けない。 -/
theorem not_cut_sum_of_pentagonal {d : X → X → ℝ} {a₁ a₂ a₃ p q : X}
    (hviol : (d a₁ p + d a₁ q) + (d a₂ p + d a₂ q) + (d a₃ p + d a₃ q) <
      d a₁ a₂ + d a₂ a₃ + d a₃ a₁ + d p q)
    {κ : Type*} (s : Finset κ) (C : κ → Set X) (w : κ → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) :
    ¬ ∀ a b, d a b = ∑ k ∈ s, w k * sep (C k) a b := fun hd =>
  absurd (pentagonal_of_cut_sum s C w hw hd a₁ a₂ a₃ p q) (not_le.mpr hviol)

end Pentagonal

end DIMENTION.SharedCuts
