import Mathlib

/-!
# 少ない並べ方の族（README (vii)・(ix) の (c)）・1 次元の族を Lean で組み上げる

主定理 `oneDim_family`：d ≥ 25 なら、並べ方の族 P で |P| ≤ 2^d のものがあって、
|a_v| ≤ 1・Σ a = 0 のどの a : Fin d → ℝ にも、途中和がすべて 9 以下の並べ方 σ ∈ P がある。
目標の形（∃ K ≤ 10, ∃ d0, …）は `oneDim_family_exists`（K = 9、d0 = 25）。

筋：
* 網 `gridNet d`：a_v を 1/d 刻みに切り捨てた点 k/d（k_v ∈ [−d, d]）のうち |Σ b| ≤ 1 のもの。
  大きさは (2d+1)^d 以下（`card_gridNet_le`）、総和 0 の a から 1/d 以内（`exists_near_gridNet`）。
* 各網点 b で、中心化 b − (Σ b)/d を 1 + 1/d で割ったものに `oneDim_core`（K = 6、割合 (2/3)^d）
  を使い、定数 6(1 + 1/d) + 1 で割合 (2/3)^d（`gridNet_good`）。
* 数の補題 2d²·3^d < 4^d（d ≥ 25、`two_sq_mul_three_pow_lt`）と log(2d+1) ≤ 2d から
  log |網| < (2/3)^d·2^d（`log_card_gridNet_lt`）。
* `few_orders_of_net` に q = (2/3)^d、m = 2^d、ε = 1/d を入れて、定数 6(1 + 1/d) + 2 ≤ 9。

原典にない限定：1 次元（a_v ∈ ℝ）だけ。d ≥ 25 だけ（d < 25 は扱わない）。K = 9（最良の値ではない。
網の大きさを log(2d+1) ≤ 2d で粗く評価しているので d0 も粗い）。ノルムは ℝ の絶対値。

写し：次はほかのファイルの定理の写し（同じ名前・同じ証明）。元のファイルは import しない
（単独の検査環境でコンパイルするため）。
* FewOrders.lean（`DIMENTION.FewOrders`）から：`exists_good_fraction`・`exists_cover_pow`・
  `exists_cover`・`prefixSum`・`GoodOrder`・`prefixSum_perturb`・`goodOrder_perturb`・
  `few_orders_of_net`。
* FewOrdersK.lean（`DIMENTION.FewOrdersK`）から：`arrangements`・`mem_arrangements`・
  `sum_of_mem_arrangements`・`GoodList`・`goodCount`・`one_le_goodCount_empty`・`goodCount_step`・
  `potential_count`・`sum_filter_lt_eq_take`・`goodCount_univ_le`・`count_of_potential`・`tent`・
  `tent_sub_ge`・`tent_avg`・`oneDim_count`・`oneDim_core`。FewOrdersK.lean の `prefixSum`・
  `GoodOrder` はそれ自体 FewOrders.lean の写しなので、ここでは一つにまとめた（同じ定義）。
既知との照合：網による被覆と貪欲法は FewOrders.lean、1 次元の割合は FewOrdersK.lean の
写しをそのまま使い、新しいのは明示的な網とその大きさの評価だけ（標準的な格子の数え上げ）。
-/

namespace DIMENTION.FewOrders1DFamily

open Finset

/-! ## 写し（元：FewOrders.lean） -/

section copyFewOrders

open Classical in
/-- 写し（元：FewOrders.lean の同名の定理）：平均の議論：U のどの点にも良い σ が q·|α| 個以上あれば、U の q 以上を一度に覆う σ がある。 -/
theorem exists_good_fraction {α X : Type*} [Fintype α] [Nonempty α] (good : α → X → Prop)
    (U : Finset X) (q : ℝ)
    (h : ∀ x ∈ U, q * Fintype.card α ≤ ((univ.filter fun σ => good σ x).card : ℝ)) :
    ∃ σ : α, q * U.card ≤ ((U.filter fun x => good σ x).card : ℝ) := by
  have e1 : ∑ σ : α, ((U.filter fun x => good σ x).card : ℝ)
      = ∑ x ∈ U, ((univ.filter fun σ => good σ x).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hsum : ∑ _σ : α, q * (U.card : ℝ) ≤ ∑ σ : α, ((U.filter fun x => good σ x).card : ℝ) := by
    rw [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card α : ℝ) * (q * U.card) = ∑ _x ∈ U, q * Fintype.card α := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨σ, hσ⟩

open Classical in
/-- 写し（元：FewOrders.lean の同名の定理）：貪欲な被覆：m 個選んだあとで覆えずに残る点は (1 − q)^m·|S| 以下。 -/
theorem exists_cover_pow {α X : Type*} [Fintype α] [Nonempty α] (good : α → X → Prop)
    (S : Finset X) (q : ℝ) (hq1 : q ≤ 1)
    (h : ∀ x ∈ S, q * Fintype.card α ≤ ((univ.filter fun σ => good σ x).card : ℝ)) (m : ℕ) :
    ∃ F : Finset α, F.card ≤ m ∧
      ((S.filter fun x => ∀ σ ∈ F, ¬ good σ x).card : ℝ) ≤ (1 - q) ^ m * S.card := by
  induction m with
  | zero => exact ⟨∅, by simp, by rw [pow_zero, one_mul]; exact_mod_cast Finset.card_filter_le S _⟩
  | succ m ih =>
    obtain ⟨F, hF, hU⟩ := ih
    set U := S.filter fun x => ∀ σ ∈ F, ¬ good σ x with hUdef
    obtain ⟨σ, hσ⟩ := exists_good_fraction good U q (fun x hx => h x (Finset.mem_filter.1 hx).1)
    refine ⟨insert σ F, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    have hsub : (S.filter fun x => ∀ τ ∈ insert σ F, ¬ good τ x)
        = U.filter fun x => ¬ good σ x := by
      ext x
      simp only [hUdef, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [hsub]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun x => good σ x)
    have hc : ((U.filter fun x => ¬ good σ x).card : ℝ)
        = U.card - (U.filter fun x => good σ x).card := by
      rw [← hsplit]; push_cast; ring
    rw [hc, pow_succ]
    calc (U.card : ℝ) - (U.filter fun x => good σ x).card ≤ (1 - q) * U.card := by linarith
      _ ≤ (1 - q) * ((1 - q) ^ m * S.card) := mul_le_mul_of_nonneg_left hU (by linarith)
      _ = _ := by ring

open Classical in
/-- 写し（元：FewOrders.lean の同名の定理）：被覆の補題：log |S| < q m なら、m 個以下の σ で S の全点が覆える。 -/
theorem exists_cover {α X : Type*} [Fintype α] [Nonempty α] (good : α → X → Prop)
    (S : Finset X) (q : ℝ) (hq1 : q ≤ 1)
    (h : ∀ x ∈ S, q * Fintype.card α ≤ ((univ.filter fun σ => good σ x).card : ℝ))
    (m : ℕ) (hm : Real.log S.card < q * m) :
    ∃ F : Finset α, F.card ≤ m ∧ ∀ x ∈ S, ∃ σ ∈ F, good σ x := by
  obtain ⟨F, hF, hU⟩ := exists_cover_pow good S q hq1 h m
  refine ⟨F, hF, ?_⟩
  have hlt : (1 - q) ^ m * (S.card : ℝ) < 1 := by
    have hp : (1 - q) ^ m ≤ Real.exp (-(q * m)) := by
      have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
      calc (1 - q) ^ m ≤ Real.exp (-q) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp (-(q * m)) := by rw [← Real.exp_nat_mul]; ring_nf
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp
    · have hc : (S.card : ℝ) < Real.exp (q * m) := by
        have := Real.exp_lt_exp.2 hm
        rwa [Real.exp_log (by exact_mod_cast hpos)] at this
      calc (1 - q) ^ m * (S.card : ℝ) ≤ Real.exp (-(q * m)) * S.card :=
            mul_le_mul_of_nonneg_right hp (by positivity)
        _ < Real.exp (-(q * m)) * Real.exp (q * m) :=
            mul_lt_mul_of_pos_left hc (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; simp
  have h0 : (S.filter fun x => ∀ σ ∈ F, ¬ good σ x).card = 0 := by
    have : ((S.filter fun x => ∀ σ ∈ F, ¬ good σ x).card : ℝ) < 1 := lt_of_le_of_lt hU hlt
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  intro x hx
  by_contra hne
  push Not at hne
  have : x ∈ S.filter fun x => ∀ σ ∈ F, ¬ good σ x := Finset.mem_filter.2 ⟨hx, hne⟩
  rw [Finset.card_eq_zero.1 h0] at this
  simp at this

variable {E : Type*} [SeminormedAddCommGroup E]

/-- 写し（元：FewOrders.lean の同名の定理）：並べ方 σ（位置 i に頂点 σ i を置く）の先頭 j 個の和。 -/
def prefixSum {d : ℕ} (a : Fin d → E) (σ : Equiv.Perm (Fin d)) (j : ℕ) : E :=
  ∑ i ∈ univ.filter (fun i : Fin d => i.val < j), a (σ i)

/-- 写し（元：FewOrders.lean の同名の定理）：並べ方 σ の途中和がすべて B 以下。 -/
def GoodOrder {d : ℕ} (a : Fin d → E) (σ : Equiv.Perm (Fin d)) (B : ℝ) : Prop :=
  ∀ j : ℕ, ‖prefixSum a σ j‖ ≤ B

/-- 写し（元：FewOrders.lean の同名の定理）：割り当てを各頂点 ε 以内で動かすと、途中和は d ε 以内しか動かない。 -/
theorem prefixSum_perturb {d : ℕ} (a b : Fin d → E) (ε : ℝ) (hε : 0 ≤ ε)
    (hab : ∀ v, ‖a v - b v‖ ≤ ε) (σ : Equiv.Perm (Fin d)) (j : ℕ) :
    ‖prefixSum a σ j‖ ≤ ‖prefixSum b σ j‖ + d * ε := by
  have h1 : ‖prefixSum a σ j - prefixSum b σ j‖ ≤ d * ε := by
    unfold prefixSum
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ε (fun i _ => hab _)).trans ?_
    rw [nsmul_eq_mul]
    have : ((univ.filter fun i : Fin d => i.val < j).card : ℝ) ≤ d := by
      have := Finset.card_filter_le (univ : Finset (Fin d)) (fun i : Fin d => i.val < j)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this hε
  have := norm_sub_norm_le (prefixSum a σ j) (prefixSum b σ j)
  linarith

/-- 写し（元：FewOrders.lean の同名の定理）：網の点で良い並べ方は、近い割り当てでも（定数を d ε 増やして）良い。 -/
theorem goodOrder_perturb {d : ℕ} (a b : Fin d → E) (ε B : ℝ) (hε : 0 ≤ ε)
    (hab : ∀ v, ‖a v - b v‖ ≤ ε) (σ : Equiv.Perm (Fin d)) (hb : GoodOrder b σ B) :
    GoodOrder a σ (B + d * ε) := fun j =>
  (prefixSum_perturb a b ε hε hab σ j).trans (by linarith [hb j])

open Classical in
/-- 写し（元：FewOrders.lean の同名の定理）：乱択＋網の還元：網 N の各点で良い並べ方（定数 B）の割合が q 以上で、log |N| < q m なら、
m 個以下の並べ方の族 Π があって、N の点から ε 以内のどの割り当てにも、途中和がすべて B + d ε
以下の並べ方が Π の中にある。 -/
theorem few_orders_of_net {d : ℕ} (N : Finset (Fin d → E)) (ε B q : ℝ) (hε : 0 ≤ ε)
    (hq1 : q ≤ 1)
    (hgood : ∀ b ∈ N, q * Fintype.card (Equiv.Perm (Fin d))
      ≤ ((univ.filter fun σ => GoodOrder b σ B).card : ℝ))
    (m : ℕ) (hm : Real.log N.card < q * m) :
    ∃ P : Finset (Equiv.Perm (Fin d)), P.card ≤ m ∧
      ∀ a : Fin d → E, (∃ b ∈ N, ∀ v, ‖a v - b v‖ ≤ ε) →
        ∃ σ ∈ P, GoodOrder a σ (B + d * ε) := by
  obtain ⟨P, hP, hcov⟩ :=
    exists_cover (fun σ b => GoodOrder b σ B) N q hq1 hgood m hm
  refine ⟨P, hP, fun a ⟨b, hb, hab⟩ => ?_⟩
  obtain ⟨σ, hσ, hgb⟩ := hcov b hb
  exact ⟨σ, hσ, goodOrder_perturb a b ε B hε hab σ hgb⟩

end copyFewOrders

/-! ## 写し（元：FewOrdersK.lean） -/

section lists

variable {V : Type*} [DecidableEq V] {E : Type*} [SeminormedAddCommGroup E]

/-- 写し（元：FewOrdersK.lean の同名の定理）：R の並べ方（R の元をちょうど一度ずつ並べた並び）全体。 -/
def arrangements (R : Finset V) : Finset (List V) := ⟨R.val.lists, Multiset.lists_nodup_finset R⟩

omit [DecidableEq V] in
theorem mem_arrangements {R : Finset V} {l : List V} :
    l ∈ arrangements R ↔ R.val = (l : Multiset V) :=
  Multiset.mem_lists_iff _ _

omit [DecidableEq V] in
theorem sum_of_mem_arrangements (a : V → E) {R : Finset V} {l : List V}
    (h : l ∈ arrangements R) : (l.map a).sum = ∑ x ∈ R, a x := by
  rw [mem_arrangements] at h
  rw [Finset.sum_eq_multiset_sum, h, Multiset.map_coe, Multiset.sum_coe]

/-- 写し（元：FewOrdersK.lean の同名の定理）：並び l の途中和がすべて B 以下。 -/
def GoodList (a : V → E) (B : ℝ) (l : List V) : Prop :=
  ∀ j : ℕ, ‖((l.take j).map a).sum‖ ≤ B

open Classical in
/-- 写し（元：FewOrdersK.lean の同名の定理）：R の並べ方のうち、途中和がすべて B 以下のものの個数。 -/
noncomputable def goodCount (a : V → E) (B : ℝ) (R : Finset V) : ℕ :=
  ((arrangements R).filter (GoodList a B)).card

omit [DecidableEq V] in
open Classical in
theorem one_le_goodCount_empty (a : V → E) (B : ℝ) (hB : 0 ≤ B) : 1 ≤ goodCount a B ∅ := by
  unfold goodCount
  apply Finset.one_le_card.2
  refine ⟨[], Finset.mem_filter.2 ⟨mem_arrangements.2 rfl, fun j => ?_⟩⟩
  simpa using hB

open Classical in
/-- 写し（元：FewOrdersK.lean の同名の定理）：後ろから一つ外す：‖Σ_R a‖ ≤ B なら、R の良い並べ方は、最後の頂点 v ごとに
R ∖ v の良い並べ方の後ろに v を付けたものを含む。 -/
theorem goodCount_step (a : V → E) (B : ℝ) (R : Finset V) (hR : ‖∑ x ∈ R, a x‖ ≤ B) :
    ∑ v ∈ R, goodCount a B (R.erase v) ≤ goodCount a B R := by
  unfold goodCount
  set T : V → Finset (List V) := fun v =>
    ((arrangements (R.erase v)).filter (GoodList a B)).image (fun l => l ++ [v]) with hT
  have hdisj : (R : Set V).PairwiseDisjoint T := by
    intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    simp only [hT, Finset.mem_image] at hl hl'
    obtain ⟨l1, -, rfl⟩ := hl
    obtain ⟨l2, -, h2⟩ := hl'
    have := congrArg List.getLast? h2
    simp only [List.getLast?_concat, Option.some.injEq] at this
    exact hvw this.symm
  have hcard : ∀ v, (T v).card = ((arrangements (R.erase v)).filter (GoodList a B)).card :=
    fun v => Finset.card_image_of_injective _ (fun l1 l2 h => List.append_cancel_right h)
  have hsub : R.biUnion T ⊆ (arrangements R).filter (GoodList a B) := by
    intro l hl
    simp only [Finset.mem_biUnion, hT, Finset.mem_image, Finset.mem_filter] at hl
    obtain ⟨v, hv, l0, ⟨hl0, hg⟩, rfl⟩ := hl
    have hmem : l0 ++ [v] ∈ arrangements R := by
      rw [mem_arrangements] at hl0 ⊢
      have : ((l0 ++ [v] : List V) : Multiset V) = v ::ₘ (l0 : Multiset V) := by
        rw [Multiset.coe_eq_coe.2 (List.perm_append_singleton v l0)]; rfl
      rw [this, ← hl0, Finset.erase_val, Multiset.cons_erase (show v ∈ R.val from hv)]
    refine Finset.mem_filter.2 ⟨hmem, fun j => ?_⟩
    by_cases hj : j ≤ l0.length
    · rw [List.take_append_of_le_length hj]; exact hg j
    · rw [List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega),
        sum_of_mem_arrangements a hmem]
      exact hR
  calc ∑ v ∈ R, ((arrangements (R.erase v)).filter (GoodList a B)).card
      = ∑ v ∈ R, (T v).card := Finset.sum_congr rfl (fun v _ => (hcard v).symm)
    _ = (R.biUnion T).card := (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- 写し（元：FewOrdersK.lean の同名の定理）：数え上げの骨組み：Φ が 3 条件を満たせば、R の良い並べ方は c^|R|·|R|!·Φ R 個以上。 -/
theorem potential_count (a : V → E) (B c : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c) (Φ : Finset V → ℝ)
    (h0 : Φ ∅ ≤ 1) (hout : ∀ R : Finset V, B < ‖∑ x ∈ R, a x‖ → Φ R ≤ 0)
    (hstep : ∀ R : Finset V, R.Nonempty → ‖∑ x ∈ R, a x‖ ≤ B →
      c * R.card * Φ R ≤ ∑ v ∈ R, Φ (R.erase v)) (R : Finset V) :
    c ^ R.card * R.card.factorial * Φ R ≤ goodCount a B R := by
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
      exact h0.trans (by exact_mod_cast one_le_goodCount_empty a B hB)
    by_cases hS : ‖∑ x ∈ R, a x‖ ≤ B
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hne)
      have hpos : 0 ≤ c ^ m * (m.factorial : ℝ) := by positivity
      calc c ^ R.card * R.card.factorial * Φ R
          = c ^ m * m.factorial * (c * R.card * Φ R) := by
            rw [hm, Nat.factorial_succ, pow_succ]; push_cast; ring
        _ ≤ c ^ m * m.factorial * ∑ v ∈ R, Φ (R.erase v) :=
            mul_le_mul_of_nonneg_left (hstep R hne hS) hpos
        _ = ∑ v ∈ R, c ^ m * m.factorial * Φ (R.erase v) := Finset.mul_sum _ _ _
        _ ≤ ∑ v ∈ R, (goodCount a B (R.erase v) : ℝ) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have := ih (R.erase v) (Finset.erase_ssubset hv)
            rwa [Finset.card_erase_of_mem hv, hm, Nat.succ_sub_one] at this
        _ ≤ goodCount a B R := by exact_mod_cast goodCount_step a B R hS
    · push Not at hS
      have h1 : c ^ R.card * R.card.factorial * Φ R ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (hout R hS)
      exact h1.trans (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem sum_filter_lt_eq_take {d : ℕ} (f : Fin d → E) (j : ℕ) :
    ∑ i ∈ univ.filter (fun i : Fin d => i.val < j), f i = ((List.ofFn f).take j).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < d
    · have hs : univ.filter (fun i : Fin d => i.val < j + 1)
          = insert ⟨j, hj⟩ (univ.filter (fun i : Fin d => i.val < j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hs, Finset.sum_insert (by simp), ih, List.sum_take_succ _ _ (by simpa using hj)]
      simp only [List.getElem_ofFn]; exact add_comm _ _
    · have h1 : univ.filter (fun i : Fin d => i.val < j + 1)
          = univ.filter (fun i : Fin d => i.val < j) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h1, ih, List.take_of_length_le (by simp; omega),
        List.take_of_length_le (by simp; omega)]

omit [DecidableEq V] in
open Classical in
/-- 写し（元：FewOrdersK.lean の同名の定理）：並べ方（並び）から置換へ：全体の良い並べ方の個数は、良い置換の個数以下。 -/
theorem goodCount_univ_le {d : ℕ} (a : Fin d → E) (B : ℝ) :
    goodCount a B (univ : Finset (Fin d))
      ≤ (univ.filter fun σ : Equiv.Perm (Fin d) => GoodOrder a σ B).card := by
  unfold goodCount
  have hsub : (arrangements (univ : Finset (Fin d))).filter (GoodList a B) ⊆
      (univ.filter fun σ : Equiv.Perm (Fin d) => GoodOrder a σ B).image
        (fun σ : Equiv.Perm (Fin d) => List.ofFn (⇑σ)) := by
    intro l hl
    rw [Finset.mem_filter, mem_arrangements] at hl
    obtain ⟨hl, hg⟩ := hl
    have hnd : l.Nodup := by rw [← Multiset.coe_nodup, ← hl]; exact univ.nodup
    have hlen : l.length = d := by
      have := congrArg Multiset.card hl
      simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin, Multiset.coe_card] at this
      omega
    let f : Fin d → Fin d := fun i => l.get (Fin.cast hlen.symm i)
    have hf : Function.Injective f := fun i j h => by
      have := (hnd.get_inj_iff).1 h
      ext; simpa [Fin.ext_iff] using this
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
    have hσ : List.ofFn σ = l := by
      apply List.ext_get (by simp [hlen])
      intro n h1 h2
      simp [σ, f]
      rfl
    refine Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩, hσ⟩
    have := hg j
    rw [← hσ, List.map_take, List.map_ofFn] at this
    unfold prefixSum
    rw [sum_filter_lt_eq_take (fun i => a (σ i)) j]
    exact this
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

open Classical in
/-- 写し（元：FewOrdersK.lean の同名の定理）：数え上げの骨組み（置換の形）：Φ が 3 条件を満たせば、
c^d·|Perm (Fin d)|·Φ(全体) ≤ 良い並べ方の個数。`few_orders_of_net` の hgood の形
（q = c^d·Φ(全体)）。 -/
theorem count_of_potential {d : ℕ} (a : Fin d → E) (B c : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (Φ : Finset (Fin d) → ℝ) (h0 : Φ ∅ ≤ 1)
    (hout : ∀ R : Finset (Fin d), B < ‖∑ x ∈ R, a x‖ → Φ R ≤ 0)
    (hstep : ∀ R : Finset (Fin d), R.Nonempty → ‖∑ x ∈ R, a x‖ ≤ B →
      c * R.card * Φ R ≤ ∑ v ∈ R, Φ (R.erase v)) :
    c ^ d * Φ univ * Fintype.card (Equiv.Perm (Fin d))
      ≤ ((univ.filter fun σ : Equiv.Perm (Fin d) => GoodOrder a σ B).card : ℝ) := by
  have h1 := potential_count a B c hB hc Φ h0 hout hstep univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [Fintype.card_perm, Fintype.card_fin]
  calc c ^ d * Φ univ * (d.factorial : ℝ) = c ^ d * d.factorial * Φ univ := by ring
    _ ≤ goodCount a B univ := h1
    _ ≤ _ := by exact_mod_cast goodCount_univ_le a B

end lists

section oneDim

/-- 写し（元：FewOrdersK.lean の同名の定理）：台形の関数 φ(x) = min(1, (K − |x|)/w)。 -/
noncomputable def tent (K w x : ℝ) : ℝ := min 1 ((K - |x|) / w)

theorem tent_sub_ge (K w x y : ℝ) (hw : 0 < w) (hy : |y| ≤ 1) :
    tent K w x - 1 / w ≤ tent K w (x - y) := by
  unfold tent
  have h1 : |x - y| ≤ |x| + 1 :=
    abs_le.2 ⟨by linarith [neg_abs_le x, (abs_le.1 hy).2], by linarith [le_abs_self x, (abs_le.1 hy).1]⟩
  have hw' : 0 < 1 / w := by positivity
  refine le_min (by linarith [min_le_left 1 ((K - |x|) / w)]) ?_
  have h2 := min_le_right 1 ((K - |x|) / w)
  have h3 : (K - |x|) / w - 1 / w ≤ (K - |x - y|) / w := by
    rw [div_sub_div_same]; exact div_le_div_of_nonneg_right (by linarith) hw.le
  linarith

/-- 写し（元：FewOrdersK.lean の同名の定理）：1 段の不等式（1 次元）：|b_u| ≤ 1、x = Σ b_u、|x| ≤ K なら
Σ_u φ(x − b_u) ≥ ((w−2)/(w−1))·|s|·φ(x)。 -/
theorem tent_avg {ι : Type*} (s : Finset ι) (b : ι → ℝ) (K w : ℝ) (hw : 2 < w) (hK : w + 2 ≤ K)
    (hb : ∀ u ∈ s, |b u| ≤ 1) (hx : |∑ u ∈ s, b u| ≤ K) :
    (w - 2) / (w - 1) * s.card * tent K w (∑ u ∈ s, b u)
      ≤ ∑ u ∈ s, tent K w (∑ u ∈ s, b u - b u) := by
  set x := ∑ u ∈ s, b u with hxdef
  have hw0 : 0 < w := by linarith
  have hw1 : 0 < w - 1 := by linarith
  have hc0 : 0 ≤ (w - 2) / (w - 1) := div_nonneg (by linarith) hw1.le
  have hc1 : (w - 2) / (w - 1) ≤ 1 := (div_le_one hw1).2 (by linarith)
  by_cases hbig : (w - 1) / w ≤ tent K w x
  · -- 台の縁：各項が φ(x) − 1/w ≥ c·φ(x)
    have hterm : ∀ u ∈ s, (w - 2) / (w - 1) * tent K w x ≤ tent K w (x - b u) := by
      intro u hu
      refine le_trans ?_ (tent_sub_ge K w x (b u) hw0 (hb u hu))
      have e1 : (w - 2) / (w - 1) * tent K w x = tent K w x - tent K w x / (w - 1) := by
        field_simp; ring
      have e2 : 1 / w ≤ tent K w x / (w - 1) := by
        rw [div_le_div_iff₀ hw0 hw1]
        have := (div_le_iff₀ hw0).1 hbig
        linarith
      linarith
    calc (w - 2) / (w - 1) * s.card * tent K w x
        = ∑ _u ∈ s, (w - 2) / (w - 1) * tent K w x := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  · -- 斜面：φ は一次式で、平均 x/|s| は内向き
    push Not at hbig
    have hlt : (K - |x|) / w < (w - 1) / w := by
      unfold tent at hbig
      rcases min_choice 1 ((K - |x|) / w) with h | h
      · rw [h] at hbig
        have : (w - 1) / w < 1 := (div_lt_one hw0).2 (by linarith)
        linarith
      · rwa [h] at hbig
    have hlt' : K - |x| < w - 1 := by
      have := (div_lt_div_iff_of_pos_right hw0).1 hlt; linarith
    have htent : tent K w x = (K - |x|) / w := by
      unfold tent; exact min_eq_right (by
        have : (w - 1) / w < 1 := (div_lt_one hw0).2 (by linarith)
        linarith)
    have hK0 : 0 ≤ (K - |x|) / w := div_nonneg (by linarith) hw0.le
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hlt' htent hK0
      have hterm : ∀ u ∈ s, (K - x) / w + b u / w ≤ tent K w (x - b u) := by
        intro u hu
        have hbu := abs_le.1 (hb u hu)
        have hpos : 0 ≤ x - b u := by linarith
        unfold tent
        rw [abs_of_nonneg hpos]
        refine le_of_eq (Eq.symm ?_)
        rw [min_eq_right ((div_le_one hw0).2 (by linarith))]
        ring
      calc (w - 2) / (w - 1) * s.card * tent K w x
          ≤ 1 * s.card * tent K w x := by
            rw [htent]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg _)) hK0
        _ ≤ ∑ u ∈ s, ((K - x) / w + b u / w) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
              ← hxdef, htent]
            have : 0 ≤ x / w := div_nonneg hx0 hw0.le
            linarith
        _ ≤ _ := Finset.sum_le_sum hterm
    · rw [abs_of_neg hx0] at hlt' htent hK0
      have hterm : ∀ u ∈ s, (K + x) / w - b u / w ≤ tent K w (x - b u) := by
        intro u hu
        have hbu := abs_le.1 (hb u hu)
        have hneg : x - b u < 0 := by linarith
        unfold tent
        rw [abs_of_neg hneg]
        refine le_of_eq (Eq.symm ?_)
        rw [min_eq_right ((div_le_one hw0).2 (by linarith))]
        ring
      calc (w - 2) / (w - 1) * s.card * tent K w x
          ≤ 1 * s.card * tent K w x := by
            rw [htent]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg _)) hK0
        _ ≤ ∑ u ∈ s, ((K + x) / w - b u / w) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
              ← hxdef, htent]
            have : x / w < 0 := div_neg_of_neg_of_pos hx0 hw0
            have e : K - -x = K + x := by ring
            rw [e]
            linarith
        _ ≤ _ := Finset.sum_le_sum hterm

open Classical in
/-- 写し（元：FewOrdersK.lean の同名の定理）：1 次元の核心の補題：|a_v| ≤ 1・総和 0、w > 2、K ≥ w + 2 なら、途中和がすべて K 以下の
並べ方は ((w−2)/(w−1))^d·d! 個以上（一様な並べ方での確率 ≥ ((w−2)/(w−1))^d）。 -/
theorem oneDim_count {d : ℕ} (a : Fin d → ℝ) (ha : ∀ v, |a v| ≤ 1) (hsum : ∑ v, a v = 0)
    (K w : ℝ) (hw : 2 < w) (hK : w + 2 ≤ K) :
    ((w - 2) / (w - 1)) ^ d * Fintype.card (Equiv.Perm (Fin d))
      ≤ ((univ.filter fun σ : Equiv.Perm (Fin d) => GoodOrder a σ K).card : ℝ) := by
  have hw0 : 0 < w := by linarith
  have hw1 : 0 < w - 1 := by linarith
  have h := count_of_potential a K ((w - 2) / (w - 1)) (by linarith)
    (div_nonneg (by linarith) hw1.le) (fun R => tent K w (∑ x ∈ R, a x))
    (by simp only [Finset.sum_empty]; exact min_le_left _ _)
    (fun R hR => by
      rw [Real.norm_eq_abs] at hR
      unfold tent
      refine (min_le_right _ _).trans ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hw0.le)
    (fun R _ hR => by
      rw [Real.norm_eq_abs] at hR
      have e : ∀ v ∈ R, tent K w (∑ x ∈ R.erase v, a x) = tent K w (∑ x ∈ R, a x - a v) :=
        fun v hv => by rw [Finset.sum_erase_eq_sub hv]
      rw [Finset.sum_congr rfl e]
      exact tent_avg R a K w hw hK (fun u _ => ha u) hR)
  have h1 : tent K w (∑ x ∈ (univ : Finset (Fin d)), a x) = 1 := by
    rw [hsum]; unfold tent
    simp only [abs_zero, sub_zero]
    exact min_eq_left ((one_le_div hw0).2 (by linarith))
  rw [h1, mul_one] at h
  exact h

open Classical in
/-- 写し（元：FewOrdersK.lean の同名の定理）：例：K = 6（w = 4）で確率 ≥ (2/3)^d。θ = 2/3 > 1/2。 -/
theorem oneDim_core {d : ℕ} (a : Fin d → ℝ) (ha : ∀ v, |a v| ≤ 1) (hsum : ∑ v, a v = 0) :
    (2 / 3 : ℝ) ^ d * Fintype.card (Equiv.Perm (Fin d))
      ≤ ((univ.filter fun σ : Equiv.Perm (Fin d) => GoodOrder a σ 6).card : ℝ) := by
  have := oneDim_count a ha hsum 6 4 (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

end oneDim

/-! ## 新しい部分：明示的な網と 1 次元の族 -/

section family

open Classical

/-- GoodOrder の定数の単調性。 -/
theorem goodOrder_mono {d : ℕ} {a : Fin d → ℝ} {σ : Equiv.Perm (Fin d)} {B B' : ℝ}
    (h : GoodOrder a σ B) (hB : B ≤ B') : GoodOrder a σ B' := fun j => (h j).trans hB

/-- 途中和は定数倍と交換する。 -/
theorem prefixSum_mul {d : ℕ} (c : ℝ) (a : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) (j : ℕ) :
    prefixSum (fun v => c * a v) σ j = c * prefixSum a σ j := by
  unfold prefixSum; rw [Finset.mul_sum]

/-- 刻み 1/d の格子点 k/d（k_v ∈ [−d, d] の整数）のうち、総和の絶対値が 1 以下のものの網。 -/
noncomputable def gridNet (d : ℕ) : Finset (Fin d → ℝ) :=
  ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-(d : ℤ)) d).image
    (fun k : Fin d → ℤ => fun v => (k v : ℝ) / d)).filter (fun b => |∑ v, b v| ≤ 1)

/-- 網の大きさ：(2d+1)^d 以下。 -/
theorem card_gridNet_le (d : ℕ) : (gridNet d).card ≤ (2 * d + 1) ^ d := by
  unfold gridNet
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  apply le_of_eq; congr 1; omega

/-- 網の点は |b_v| ≤ 1、|Σ b| ≤ 1。 -/
theorem mem_gridNet {d : ℕ} (hd : 0 < d) {b : Fin d → ℝ} (hb : b ∈ gridNet d) :
    (∀ v, |b v| ≤ 1) ∧ |∑ v, b v| ≤ 1 := by
  unfold gridNet at hb
  rw [Finset.mem_filter, Finset.mem_image] at hb
  obtain ⟨⟨k, hk, rfl⟩, hs⟩ := hb
  refine ⟨fun v => ?_, hs⟩
  have hkv := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk v)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (-(d : ℝ)) ≤ k v := by exact_mod_cast hkv.1
  have h2 : (k v : ℝ) ≤ d := by exact_mod_cast hkv.2
  rw [abs_div, abs_of_pos hd', div_le_one hd', abs_le]
  exact ⟨h1, h2⟩

/-- 丸め：|a_v| ≤ 1・Σ a = 0 なら、a_v を 1/d 刻みに切り捨てた点は網にあり、各頂点で 1/d 以内。 -/
theorem exists_near_gridNet {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) (ha : ∀ v, |a v| ≤ 1)
    (hsum : ∑ v, a v = 0) : ∃ b ∈ gridNet d, ∀ v, ‖a v - b v‖ ≤ 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : ∀ v, 0 ≤ a v - (⌊(d : ℝ) * a v⌋ : ℝ) / d := by
    intro v
    have := Int.floor_le ((d : ℝ) * a v)
    rw [sub_nonneg, div_le_iff₀ hd']
    linarith [mul_comm (d : ℝ) (a v)]
  have hhi : ∀ v, a v - (⌊(d : ℝ) * a v⌋ : ℝ) / d ≤ 1 / d := by
    intro v
    have := Int.lt_floor_add_one ((d : ℝ) * a v)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hd']
    linarith [mul_comm (d : ℝ) (a v)]
  have hmem : (fun v => (⌊(d : ℝ) * a v⌋ : ℝ) / d) ∈ gridNet d := by
    unfold gridNet
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨fun v => ⌊(d : ℝ) * a v⌋, ?_, rfl⟩, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro v
      have hav := abs_le.1 (ha v)
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]; push_cast; nlinarith
      · have h1 := Int.floor_le ((d : ℝ) * a v)
        have h2 : ((⌊(d : ℝ) * a v⌋ : ℤ) : ℝ) ≤ d := by nlinarith
        exact_mod_cast h2
    · have hS0 : 0 ≤ ∑ v, (a v - (⌊(d : ℝ) * a v⌋ : ℝ) / d) :=
        Finset.sum_nonneg fun v _ => hlo v
      have hS1 : ∑ v, (a v - (⌊(d : ℝ) * a v⌋ : ℝ) / d) ≤ 1 := by
        calc _ ≤ ∑ _v : Fin d, (1 / d : ℝ) := Finset.sum_le_sum fun v _ => hhi v
          _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
      have e : ∑ v, (⌊(d : ℝ) * a v⌋ : ℝ) / d
          = - ∑ v, (a v - (⌊(d : ℝ) * a v⌋ : ℝ) / d) := by
        rw [Finset.sum_sub_distrib, hsum]; ring
      rw [e, abs_le]
      constructor <;> linarith
  refine ⟨_, hmem, fun v => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hlo v)]
  exact hhi v

/-- 網の各点での割合：中心化 b − (Σ b)/d を 1 + 1/d で割ったものに `oneDim_core` を使い、
戻すと定数は 6·(1 + 1/d)、中心化を外すと d·(1/d) 増える。 -/
theorem gridNet_good {d : ℕ} (hd : 0 < d) {b : Fin d → ℝ} (hb : b ∈ gridNet d) :
    (2 / 3 : ℝ) ^ d * Fintype.card (Equiv.Perm (Fin d))
      ≤ ((univ.filter fun σ => GoodOrder b σ (6 * (1 + 1 / d) + d * (1 / d))).card : ℝ) := by
  obtain ⟨hb1, hs⟩ := mem_gridNet hd hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc0 : (0 : ℝ) < 1 + 1 / d := by positivity
  have h1 : |(∑ v, b v) / d| ≤ 1 / d := by
    rw [abs_div, abs_of_pos hd']; exact div_le_div_of_nonneg_right hs hd'.le
  let b'' : Fin d → ℝ := fun v => (b v - (∑ v, b v) / d) / (1 + 1 / d)
  have hb''1 : ∀ v, |b'' v| ≤ 1 := by
    intro v
    show |(b v - (∑ v, b v) / d) / (1 + 1 / d)| ≤ 1
    rw [abs_div, abs_of_pos hc0, div_le_one hc0]
    have h2 := abs_le.1 (hb1 v)
    have h3 := abs_le.1 h1
    rw [abs_le]; constructor <;> linarith
  have hb''0 : ∑ v, b'' v = 0 := by
    show ∑ v, (b v - (∑ v, b v) / d) / (1 + 1 / d) = 0
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have e : (d : ℝ) * ((∑ v, b v) / d) = ∑ v, b v := by field_simp
    rw [e, sub_self, zero_div]
  refine (oneDim_core b'' hb''1 hb''0).trans ?_
  have hsub : (univ.filter fun σ => GoodOrder b'' σ 6)
      ⊆ (univ.filter fun σ => GoodOrder b σ (6 * (1 + 1 / d) + d * (1 / d))) := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hg' : GoodOrder (fun v => (1 + 1 / (d : ℝ)) * b'' v) σ (6 * (1 + 1 / d)) := by
      intro j
      rw [prefixSum_mul, norm_mul, Real.norm_eq_abs, abs_of_pos hc0, mul_comm 6]
      exact mul_le_mul_of_nonneg_left (hσ.2 j) hc0.le
    refine goodOrder_perturb b (fun v => (1 + 1 / (d : ℝ)) * b'' v) (1 / d) (6 * (1 + 1 / d))
      (by positivity) ?_ σ hg'
    intro v
    have e : (1 + 1 / (d : ℝ)) * b'' v = b v - (∑ v, b v) / d := by
      show (1 + 1 / (d : ℝ)) * ((b v - (∑ v, b v) / d) / (1 + 1 / d)) = _
      field_simp
    rw [e, Real.norm_eq_abs, show b v - (b v - (∑ v, b v) / d) = (∑ v, b v) / d by ring]
    exact h1
  exact_mod_cast Finset.card_le_card hsub

/-- 数の補題：d ≥ 25 なら 2 d²·3^d < 4^d。 -/
theorem two_sq_mul_three_pow_lt (d : ℕ) (hd : 25 ≤ d) : 2 * d ^ 2 * 3 ^ d < 4 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 3 * (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    calc 2 * (n + 1) ^ 2 * 3 ^ (n + 1) = (3 * (n + 1) ^ 2) * (2 * 3 ^ n) := by ring
      _ ≤ (4 * n ^ 2) * (2 * 3 ^ n) := Nat.mul_le_mul_right _ h1
      _ = 4 * (2 * n ^ 2 * 3 ^ n) := by ring
      _ < 4 * 4 ^ n := by linarith
      _ = 4 ^ (n + 1) := by ring

/-- 網の大きさの評価：d ≥ 25 なら log |網| < (2/3)^d·2^d。 -/
theorem log_card_gridNet_lt {d : ℕ} (hd : 25 ≤ d) :
    Real.log (gridNet d).card < (2 / 3 : ℝ) ^ d * ((2 ^ d : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < 3 ^ d := by positivity
  have hnum : (2 * (d : ℝ) ^ 2 * 3 ^ d : ℝ) < 4 ^ d := by
    exact_mod_cast two_sq_mul_three_pow_lt d hd
  have hq : (2 / 3 : ℝ) ^ d * ((2 ^ d : ℕ) : ℝ) = 4 ^ d / 3 ^ d := by
    push_cast
    rw [div_pow, div_mul_eq_mul_div, ← mul_pow]; norm_num
  rw [hq, lt_div_iff₀ hpos]
  have hlog : Real.log (gridNet d).card ≤ 2 * (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (gridNet d).card with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; positivity
    · have hc : ((gridNet d).card : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) ^ d := by
        exact_mod_cast card_gridNet_le d
      calc Real.log (gridNet d).card ≤ Real.log (((2 * d + 1 : ℕ) : ℝ) ^ d) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = d * Real.log ((2 * d + 1 : ℕ) : ℝ) := Real.log_pow _ _
        _ ≤ d * (2 * d) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            have := Real.log_le_sub_one_of_pos
              (show (0 : ℝ) < ((2 * d + 1 : ℕ) : ℝ) by positivity)
            push_cast at this ⊢; linarith
        _ = 2 * (d : ℝ) ^ 2 := by ring
  calc Real.log (gridNet d).card * 3 ^ d ≤ 2 * (d : ℝ) ^ 2 * 3 ^ d :=
        mul_le_mul_of_nonneg_right hlog hpos.le
    _ < 4 ^ d := hnum

/-- 主定理（1 次元の少ない並べ方の族）：d ≥ 25 なら、2^d 個以下の並べ方の族 P があって、
|a_v| ≤ 1・Σ a = 0 のどの a にも、途中和がすべて 9 以下の並べ方が P の中にある。 -/
theorem oneDim_family (d : ℕ) (hd : 25 ≤ d) :
    ∃ P : Finset (Equiv.Perm (Fin d)), P.card ≤ 2 ^ d ∧
      ∀ a : Fin d → ℝ, (∀ v, |a v| ≤ 1) → ∑ v, a v = 0 → ∃ σ ∈ P, GoodOrder a σ 9 := by
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨P, hP, hcov⟩ := few_orders_of_net (gridNet d) (1 / d)
    (6 * (1 + 1 / d) + d * (1 / d)) ((2 / 3 : ℝ) ^ d) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (fun b hb => gridNet_good hd0 hb) (2 ^ d)
    (log_card_gridNet_lt hd)
  refine ⟨P, hP, fun a ha hsum => ?_⟩
  obtain ⟨σ, hσ, hg⟩ := hcov a (exists_near_gridNet hd0 a ha hsum)
  refine ⟨σ, hσ, goodOrder_mono hg ?_⟩
  have h25 : (25 : ℝ) ≤ d := by exact_mod_cast hd
  have h6 : 6 / (d : ℝ) ≤ 1 := by rw [div_le_one hd']; linarith
  have e : (d : ℝ) * (1 / d) = 1 := by field_simp
  rw [e, show 6 * (1 + 1 / (d : ℝ)) = 6 + 6 / d by ring]
  linarith

/-- 目標の形：K = 9（≤ 10）、d0 = 25。 -/
theorem oneDim_family_exists : ∃ K : ℝ, K ≤ 10 ∧ ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d →
    ∃ P : Finset (Equiv.Perm (Fin d)), P.card ≤ 2 ^ d ∧
      ∀ a : Fin d → ℝ, (∀ v, |a v| ≤ 1) → ∑ v, a v = 0 → ∃ σ ∈ P, GoodOrder a σ K :=
  ⟨9, by norm_num, 25, oneDim_family⟩

end family

end DIMENTION.FewOrders1DFamily
